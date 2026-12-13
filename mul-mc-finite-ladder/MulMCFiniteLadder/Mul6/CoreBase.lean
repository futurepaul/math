module

public import MulMCFiniteLadder.Foundation.ClosureEngine

/-!
# Bit-Parallel Tier-1 Engine Core Base (Sections 1, 2, 3.1, 3.2)

Supplies `OneSlackSealed`, Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`), general alternating
quadratic forms, exact `deg_2 / deg_3 / deg_4` ANF formulas, `4×4` & `6×6` Pfaffian rank bounds,
the RREF dual-annihilator spanning lemma, `Tier1Cert` / `SigTrie` checkers, and bit-level bridge
lemmas. Split cleanly from `Mul6.Core` to keep every file well under 10,000 lines.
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

/-! ## Section 1: Basic `ZMod 2` / `polySubspace` Utilities, `OneSlackSealed`, & Theorem 33.1 -/

theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

theorem f2fun_add_self {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self (f x)

theorem f2fun_mul_self {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self (f x)

theorem boolToZ2_inj {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem monomialEvalZ2_singleton {d : ℕ} (k : Fin d) (x : Fin d → Bool) :
    monomialEvalZ2 ({k} : Finset (Fin d)) x = boolToZ2 (x k) := by
  simp [monomialEvalZ2]

theorem monomialEvalZ2_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (x : Fin d → Bool) :
    monomialEvalZ2 ({a, b} : Finset (Fin d)) x = boolToZ2 (x a) * boolToZ2 (x b) := by
  simp [monomialEvalZ2, hab]

theorem monomialEvalZ2_mul {d : ℕ} (S T : Finset (Fin d)) :
    monomialEvalZ2 S * monomialEvalZ2 T = monomialEvalZ2 (S ∪ T) := by
  funext x
  exact monomialEvalZ2_union S T x

theorem polySubspace_mono {d a b : ℕ} (hab : a ≤ b) :
    polySubspace d a ≤ polySubspace d b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hab)

theorem polySubspace_mul_mem {d a b : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) :
    f * g ∈ polySubspace d (a + b) := by
  refine Submodule.span_induction (p := fun u _ => u * g ∈ polySubspace d (a + b)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨A, hA, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => monomialEvalZ2 A * v ∈ polySubspace d (a + b)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨B, hB, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB))
    · simp
    · intro v₁ v₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro r v _ hv; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  · simp
  · intro u₁ u₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

theorem polySubspace_one_eq_affineSubspace (d : ℕ) :
    polySubspace d 1 = affineSubspace d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      have h1f : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
        funext x; simp [monomialEvalZ2]
      rw [h1f]; exact one_mem_affineSubspace d
    · rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
      have hk : monomialEvalZ2 ({k} : Finset (Fin d)) = fun x => boolToZ2 (x k) := by
        funext x; exact monomialEvalZ2_singleton k x
      rw [hk]; exact coord_mem_affineSubspace d k
  · exact affineSubspace_le_polySubspace (by decide)

theorem mem_polySubspace_iff_f2Degree_le {d k : ℕ} (f : F2Fun d) :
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

theorem mem_polySubspace_of_anfCoeffAt_eq_zero {d k : ℕ} {f : F2Fun d}
    (h : ∀ S : Finset (Fin d), k < S.card → anfCoeffAt S f = 0) :
    f ∈ polySubspace d k := by
  rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
  intro S hne
  by_contra hgt
  have hlt : k < S.card := by omega
  have hz := h S hlt
  rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
  exact hne hz

theorem anfCoeffAt_monomialEvalZ2 {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if T = S then 1 else 0 := by
  change ∑ x ∈ f2Cube S, monomialEvalZ2 T x = if T = S then 1 else 0
  exact f2MonomialCoeff_monomial T S

theorem linForm_mem_affineSubspace {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ affineSubspace d := by
  have heq : linForm w = ∑ k : Fin d, w k • (fun x : Fin d → Bool => boolToZ2 (x k)) := by
    funext x; simp [linForm]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coord_mem_affineSubspace d k)

theorem constFun_mem_affineSubspace {d : ℕ} (c : ZMod 2) :
    constFun (d := d) c ∈ affineSubspace d := by
  have heq : constFun (d := d) c = c • (1 : F2Fun d) := by funext x; simp [constFun]
  rw [heq]
  exact Submodule.smul_mem _ _ (one_mem_affineSubspace d)

theorem affineSubspace_eq_const_add_linForm {d : ℕ} {f : F2Fun d}
    (hf : f ∈ affineSubspace d) :
    ∃ (c : ZMod 2) (w : Fin d → ZMod 2), f = constFun c + linForm w := by
  refine Submodule.span_induction (p := fun u _ => ∃ c w, u = constFun c + linForm w)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · exact ⟨1, 0, by funext x; simp [affineBasis, constFun, linForm]⟩
    · intro k
      refine ⟨0, Pi.single k 1, ?_⟩
      funext x
      simp only [affineBasis, Pi.add_apply, constFun, linForm, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
  · exact ⟨0, 0, by funext x; simp [constFun, linForm]⟩
  · rintro u v _ _ ⟨cu, wu, rfl⟩ ⟨cv, wv, rfl⟩
    exact ⟨cu + cv, wu + wv, by
      funext x; simp [constFun, linForm, add_mul, Finset.sum_add_distrib]; ring⟩
  · rintro r u _ ⟨cu, wu, rfl⟩
    exact ⟨r * cu, r • wu, by
      funext x; simp [constFun, linForm, mul_add, Finset.mul_sum, mul_assoc]⟩

theorem linForm_eq_sum {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w = ∑ k : Fin d, w k • monomialEvalZ2 ({k} : Finset (Fin d)) := by
  funext x
  simp [linForm, monomialEvalZ2_singleton]

/-! ### 1.1 Affine Maps, Ring Homomorphism Pullback, `OneSlackSealed`, & Theorem 33.1 -/

/-- An `𝔽₂`-affine map `φ : (Fin d' → Bool) → (Fin d → Bool)`: every output coordinate is affine. -/
def IsAffineMap {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) : Prop :=
  ∀ i : Fin d, (fun y : Fin d' → Bool => boolToZ2 (φ y i)) ∈ affineSubspace d'

/-- Pointwise pullback along `φ` as a ring homomorphism `F2Fun d →+* F2Fun d'`. -/
def pullbackRingHom {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    F2Fun d →+* F2Fun d' where
  toFun := fun f y => f (φ y)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Pointwise pullback along `φ` as a `ZMod 2`-linear map `F2Fun d →ₗ[ZMod 2] F2Fun d'`. -/
def pullbackLin {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    F2Fun d →ₗ[ZMod 2] F2Fun d' where
  toFun := fun f y => f (φ y)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp] theorem pullbackLin_apply {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool))
    (f : F2Fun d) (y : Fin d' → Bool) :
    pullbackLin φ f y = f (φ y) := rfl

@[simp] theorem pullbackLin_mul {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool))
    (f g : F2Fun d) :
    pullbackLin φ (f * g) = pullbackLin φ f * pullbackLin φ g := rfl

@[simp] theorem pullbackLin_one {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    pullbackLin φ (1 : F2Fun d) = (1 : F2Fun d') := rfl

theorem pullbackLin_mem_polySubspace {d' d k : ℕ} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {f : F2Fun d} (hf : f ∈ polySubspace d k) :
    pullbackLin φ f ∈ polySubspace d' k := by
  refine Submodule.span_induction
    (p := fun u _ => pullbackLin φ u ∈ polySubspace d' k) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have hprod : ∀ (T : Finset (Fin d)),
        pullbackLin φ (monomialEvalZ2 T) ∈ polySubspace d' T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          have h1 : pullbackLin φ (monomialEvalZ2 (∅ : Finset (Fin d))) =
              monomialEvalZ2 (∅ : Finset (Fin d')) := by
            funext y; simp [monomialEvalZ2]
          rw [h1]; exact monomialEvalZ2_mem_polySubspace le_rfl
      | @insert a s ha ih =>
          have hstep : pullbackLin φ (monomialEvalZ2 (insert a s)) =
              (fun y => boolToZ2 (φ y a)) * pullbackLin φ (monomialEvalZ2 s) := by
            funext y; simp [monomialEvalZ2, Finset.prod_insert ha]
          rw [hstep, Finset.card_insert_of_notMem ha, add_comm]
          have ha1 : (fun y => boolToZ2 (φ y a)) ∈ polySubspace d' 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact hφ a
          exact polySubspace_mul_mem ha1 ih
    exact polySubspace_mono hS (hprod S)
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

theorem pullbackLin_mem_affineSubspace {d' d : ℕ} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {f : F2Fun d} (hf : f ∈ affineSubspace d) :
    pullbackLin φ f ∈ affineSubspace d' := by
  rw [← polySubspace_one_eq_affineSubspace] at hf ⊢
  exact pullbackLin_mem_polySubspace hφ hf

theorem pullbackLin_ambientSubspace_le {d' d r₁ : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ)
    (F : (Fin d → Bool) → Fin r₁ → Bool) :
    Submodule.map (pullbackLin φ) (ambientSubspace F) ≤ ambientSubspace (fun y => F (φ y)) := by
  rw [Submodule.map_le_iff_le_comap]
  apply sup_le
  · intro f hf
    exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ hf)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)

theorem pullbackLin_rk2Closure_le {d' d : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ)
    {A : Submodule (ZMod 2) (F2Fun d)} {A' : Submodule (ZMod 2) (F2Fun d')}
    (hA : Submodule.map (pullbackLin φ) A ≤ A') :
    Submodule.map (pullbackLin φ) (rk2Closure A) ≤ rk2Closure A' := by
  rw [Submodule.map_le_iff_le_comap]
  apply sup_le
  · intro f hf
    exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ hf)
  · apply Submodule.span_le.mpr
    rintro f ⟨hfA, a, b, ha, hb, rfl⟩
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    refine ⟨hA ⟨a * b, hfA, rfl⟩, pullbackLin φ a, pullbackLin φ b,
      pullbackLin_mem_affineSubspace hφ ha, pullbackLin_mem_affineSubspace hφ hb, rfl⟩

/-- **1-Slack Closure Sealing Predicate (`OneSlackSealed`):**
A quadratic ambient subspace `A ≤ polySubspace d 2` containing `affineSubspace d` is 1-slack sealed
if `¬ A ≤ rk2Closure A` and EVERY 1-slack escape product `u * v ∉ A` (`u, v ∈ rk2Closure A`) admits
a proper multiplicatively closed trap `W` inside `A ⊔ span {u * v}`. -/
def OneSlackSealed {d : ℕ} (A : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  affineSubspace d ≤ A ∧
  A ≤ polySubspace d 2 ∧
  ¬ A ≤ rk2Closure A ∧
  ∀ u ∈ rk2Closure A, ∀ v ∈ rk2Closure A, u * v ∉ A →
    ∃ W : Submodule (ZMod 2) (F2Fun d),
      rk2Closure A ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (A ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ A ≤ W

/-- `OneSlackSealed` is invariant under any `𝔽₂`-affine bijection `e : (Fin d' → Bool) ≃ (Fin d → Bool)`. -/
theorem oneSlackSealed_of_affineEquiv {d' d : ℕ}
    (e : (Fin d' → Bool) ≃ (Fin d → Bool))
    (he : IsAffineMap e) (he_inv : IsAffineMap e.symm)
    {A : Submodule (ZMod 2) (F2Fun d)} {A' : Submodule (ZMod 2) (F2Fun d')}
    (hA_eq : A' = Submodule.map (pullbackLin e) A)
    (hSeal : OneSlackSealed A) :
    OneSlackSealed A' := by
  obtain ⟨hAff, hP2, hProp, hOne⟩ := hSeal
  have hcomp_l : ∀ f : F2Fun d, pullbackLin e.symm (pullbackLin e f) = f := fun f => by
    funext x; simp
  have hcomp_r : ∀ g : F2Fun d', pullbackLin e (pullbackLin e.symm g) = g := fun g => by
    funext y; simp
  have hmap_inv : Submodule.map (pullbackLin e.symm) A' = A := by
    rw [hA_eq]
    ext f
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; rwa [hcomp_l]
    · intro hf; exact ⟨pullbackLin e f, ⟨f, hf, rfl⟩, hcomp_l f⟩
  have hAff' : affineSubspace d' ≤ A' := by
    intro f hf
    rw [hA_eq]
    exact ⟨pullbackLin e.symm f, hAff (pullbackLin_mem_affineSubspace he_inv hf), hcomp_r f⟩
  have hP2' : A' ≤ polySubspace d' 2 := by
    rw [hA_eq]
    rintro _ ⟨f, hf, rfl⟩
    exact pullbackLin_mem_polySubspace he (hP2 hf)
  have hrk2_eq : rk2Closure A' = Submodule.map (pullbackLin e) (rk2Closure A) := by
    apply le_antisymm
    · intro f hf
      have h1 : pullbackLin e.symm f ∈ rk2Closure A :=
        pullbackLin_rk2Closure_le he_inv (le_of_eq hmap_inv) ⟨f, hf, rfl⟩
      exact ⟨pullbackLin e.symm f, h1, hcomp_r f⟩
    · exact pullbackLin_rk2Closure_le he (le_of_eq hA_eq.symm)
  have hProp' : ¬ A' ≤ rk2Closure A' := by
    intro hle
    apply hProp
    intro f hf
    have h1 : pullbackLin e f ∈ rk2Closure A' := hle (by rw [hA_eq]; exact ⟨f, hf, rfl⟩)
    rw [hrk2_eq] at h1
    rcases h1 with ⟨g, hg, hge⟩
    have : g = f := by
      have := congrArg (pullbackLin e.symm) hge
      rwa [hcomp_l, hcomp_l] at this
    exact this ▸ hg
  refine ⟨hAff', hP2', hProp', ?_⟩
  intro u hu v hv huv_not
  rw [hrk2_eq] at hu hv
  rcases hu with ⟨u₀, hu₀, rfl⟩
  rcases hv with ⟨v₀, hv₀, rfl⟩
  have huv₀_not : u₀ * v₀ ∉ A := by
    intro hmem
    apply huv_not
    rw [hA_eq]
    exact ⟨u₀ * v₀, hmem, rfl⟩
  obtain ⟨W₀, hVW₀, hW₀Cl, hW₀Prop⟩ := hOne u₀ hu₀ v₀ hv₀ huv₀_not
  refine ⟨Submodule.map (pullbackLin e) W₀, ?_, ?_, ?_⟩
  · apply sup_le
    · rw [hrk2_eq]
      exact Submodule.map_mono (le_sup_left.trans hVW₀)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨u₀ * v₀, hVW₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), rfl⟩
  · intro x hx y hy hxy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    have hxy₀ : x₀ * y₀ ∈ A ⊔ Submodule.span (ZMod 2) {u₀ * v₀} := by
      rcases Submodule.mem_sup.mp hxy with ⟨a', ha', s', hs', heq⟩
      rw [hA_eq] at ha'
      rcases ha' with ⟨a₀, ha₀, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs' with ⟨c, rfl⟩
      have hback : x₀ * y₀ = a₀ + c • (u₀ * v₀) := by
        have := congrArg (pullbackLin e.symm) heq
        simpa [map_add, map_smul, hcomp_l] using this.symm
      rw [hback]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ha₀)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
    exact ⟨x₀ * y₀, hW₀Cl x₀ hx₀ y₀ hy₀ hxy₀, rfl⟩
  · intro hle
    apply hW₀Prop
    intro f hf
    have h1 : pullbackLin e f ∈ Submodule.map (pullbackLin e) W₀ :=
      hle (by rw [hA_eq]; exact ⟨f, hf, rfl⟩)
    rcases h1 with ⟨g, hg, hge⟩
    have : g = f := by
      have := congrArg (pullbackLin e.symm) hge
      rwa [hcomp_l, hcomp_l] at this
    exact this ▸ hg

private theorem finrank_span_range_le_core {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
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

private theorem finrank_mcProgramWireSpace_le_core {d g : ℕ} (P : MCProgram d g) :
    Module.finrank (ZMod 2) (mcProgramWireSpace P) ≤ d + 1 + g := by
  unfold mcProgramWireSpace
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace d)
    (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P)))
  have h2 := affineSubspace_finrank_le d
  have h3 := finrank_span_range_le_core (mcProgramGateFuns P)
  omega

private theorem ambientSubspace_le_wireSpace_core {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    ambientSubspace F ≤ mcProgramWireSpace C.program := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have heq : boolFunToZ2 (fun x => F x j) = boolFunToZ2 (fun x => C.eval x j) := by
    funext x; simp [boolFunToZ2, congrFun (hC x) j]
  dsimp only
  rw [heq]
  exact mcCircuit_outputs_mem_wireSpace C j

private theorem finrank_sup_span_singleton_core {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V]
    (A : Submodule (ZMod 2) V) {g : V} (hg : g ∉ A) :
    Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) A + 1 := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    apply le_antisymm _ bot_le
    intro x ⟨hxA, hxg⟩
    rcases Submodule.mem_span_singleton.mp hxg with ⟨c, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hxA
      exact absurd hxA hg
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g}) = 1 :=
    finrank_span_singleton hg0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {g})
  rw [hinf, finrank_bot, add_zero, hspan] at hsum
  exact hsum

private theorem exists_extra_generator_of_codim_le_one {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    {A B : Submodule (ZMod 2) V} (hAB : A ≤ B)
    (hdim : Module.finrank (ZMod 2) B ≤ Module.finrank (ZMod 2) A + 1) :
    ∃ h : V, B ≤ A ⊔ Submodule.span (ZMod 2) {h} := by
  by_cases hEq : B ≤ A
  · exact ⟨0, hEq.trans le_sup_left⟩
  · obtain ⟨h, hhB, hhA⟩ := IsConcreteLE.not_le_iff_exists.mp hEq
    refine ⟨h, ?_⟩
    have hle : A ⊔ Submodule.span (ZMod 2) {h} ≤ B := by
      apply sup_le hAB
      rw [Submodule.span_singleton_le_iff_mem]
      exact hhB
    have hrk := finrank_sup_span_singleton_core A hhA
    have hEq2 : A ⊔ Submodule.span (ZMod 2) {h} = B :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    exact le_of_eq hEq2.symm

private theorem sup_span_singleton_eq_of_mem_not_mem {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {A : Submodule (ZMod 2) V} {h z : V}
    (hz : z ∈ A ⊔ Submodule.span (ZMod 2) {h}) (hzA : z ∉ A) :
    A ⊔ Submodule.span (ZMod 2) {h} = A ⊔ Submodule.span (ZMod 2) {z} := by
  rcases Submodule.mem_sup.mp hz with ⟨a, ha, s, hs, rfl⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
  rcases z2_eq_zero_or_one c with rfl | rfl
  · exfalso; apply hzA; simpa using ha
  · rw [one_smul]
    have h_eq : h = a + (a + h) := by
      have haa : a + a = 0 := by
        have h2 : (2 : ZMod 2) = 0 := by decide
        have := two_smul (ZMod 2) a
        rw [h2, zero_smul] at this
        exact this.symm
      rw [← add_assoc, haa, zero_add]
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [Submodule.span_singleton_le_iff_mem]
      have hmem : a + (a + h) ∈ A ⊔ Submodule.span (ZMod 2) {a + h} :=
        Submodule.add_mem _ (Submodule.mem_sup_left ha)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (a + h)))
      rwa [← h_eq] at hmem
    · apply sup_le le_sup_left
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ha)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h))

/-- **Theorem 33.1 (Homomorphism Drop-by-1 Theorem — Arbitrary Depth & Arbitrary Feedback):**
Let `F : (Fin d → Bool) → Fin r₁ → Bool` be a quadratic map (`ambientSubspace F ≤ polySubspace d 2`)
with `finrank (ambientSubspace F) = d + 1 + r₁` and `¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F)`.
If for EVERY candidate first escape gate `g₁ = u₁ * v₁ ∉ ambientSubspace F` (`u₁, v₁ ∈ rk2Closure (ambientSubspace F)`)
there exists an `𝔽₂`-affine map `φ : (Fin d' → Bool) → (Fin d → Bool)` such that:
1. **Absorption:** `pullbackLin φ (u₁ * v₁) ∈ rk2Closure (ambientSubspace (fun y => F (φ y)))`, and
2. **1-Slack Sealing:** `OneSlackSealed (ambientSubspace (fun y => F (φ y)))`,
then EVERY unrestricted `MCCircuit d r₁` computing `F` satisfies **`r₁ + 3 ≤ C.mcSize`**! -/
theorem mc_ge_of_homomorphism_drop_by_one {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hDrop : ∀ u₁ ∈ rk2Closure (ambientSubspace F), ∀ v₁ ∈ rk2Closure (ambientSubspace F),
      u₁ * v₁ ∉ ambientSubspace F →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin d → Bool)),
        IsAffineMap φ ∧
        pullbackLin φ (u₁ * v₁) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) ∧
        OneSlackSealed (ambientSubspace (fun y => F (φ y))))
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 3 ≤ C.mcSize := by
  by_contra hlt
  have hsz : C.mcSize ≤ r₁ + 2 := by omega
  let A : Submodule (ZMod 2) (F2Fun d) := ambientSubspace F
  let Vstar : Submodule (ZMod 2) (F2Fun d) := rk2Closure A
  have hAff : affineSubspace d ≤ Vstar := le_sup_left
  have hClosed : IsMulClosedIn A Vstar := rk2Closure_isMulClosedIn le_sup_left hP2
  have hA_le : A ≤ mcProgramWireSpace C.program := ambientSubspace_le_wireSpace_core F C hC
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + C.mcSize :=
    finrank_mcProgramWireSpace_le_core C.program
  -- At least one gate must lie outside `Vstar`.
  have hex : ∃ k : ℕ, ∃ hk : k < C.mcSize, mcProgramGateFuns C.program ⟨k, hk⟩ ∉ Vstar := by
    by_contra hall
    push Not at hall
    have hW_le : mcProgramWireSpace C.program ≤ Vstar := by
      apply sup_le hAff
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact hall t.val t.isLt
    exact hProper (hA_le.trans hW_le)
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hnotV⟩ := Nat.find_spec hex
  have hmin : ∀ s : Fin C.mcSize, s.val < k₀ → mcProgramGateFuns C.program s ∈ Vstar := by
    intro s hs
    by_contra hns
    exact Nat.find_min hex hs ⟨s.isLt, hns⟩
  let t₀ : Fin C.mcSize := ⟨k₀, hk₀⟩
  let g₁ : F2Fun d := mcProgramGateFuns C.program t₀
  obtain ⟨u₁, v₁, hu₁, hv₁, hprod₁⟩ := mcProgram_gate_is_prod_earlier C.program t₀
  have hpre₁ : affineSubspace d ⊔
      Submodule.span (ZMod 2)
        (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₀.val}) ≤ Vstar := by
    apply sup_le hAff
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hmin s hs
  have hu₁V : u₁ ∈ Vstar := hpre₁ hu₁
  have hv₁V : v₁ ∈ Vstar := hpre₁ hv₁
  have hg₁_not_A : g₁ ∉ A := by
    intro hgA
    have : g₁ ∈ Vstar := by
      rw [show g₁ = u₁ * v₁ from hprod₁]
      exact hClosed u₁ hu₁V v₁ hv₁V (by rwa [← hprod₁])
    exact hnotV this
  -- Codimension of `A ⊔ span {g₁}` in `mcProgramWireSpace C.program` is at most 1.
  have hAg₁_le : A ⊔ Submodule.span (ZMod 2) {g₁} ≤ mcProgramWireSpace C.program := by
    apply sup_le hA_le
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨t₀, rfl⟩)
  have hAg₁_rk : Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g₁}) = d + 1 + r₁ + 1 := by
    rw [finrank_sup_span_singleton_core A hg₁_not_A, hIndep]
  obtain ⟨h, hWire_le⟩ := exists_extra_generator_of_codim_le_one hAg₁_le (by omega)
  -- Apply the drop-by-1 hypothesis to `g₁ = u₁ * v₁`.
  have hu₁v₁_not_A : u₁ * v₁ ∉ A := by rwa [← hprod₁]
  obtain ⟨d', φ, hφ, hAbsorb, hSeal⟩ := hDrop u₁ hu₁V v₁ hv₁V hu₁v₁_not_A
  obtain ⟨hAffK, hP2K, hPropK, hOneK⟩ := hSeal
  let AK : Submodule (ZMod 2) (F2Fun d') := ambientSubspace (fun y => F (φ y))
  let VK : Submodule (ZMod 2) (F2Fun d') := rk2Closure AK
  have hClosedK : IsMulClosedIn AK VK := rk2Closure_isMulClosedIn hAffK hP2K
  have hVK_le_AK : VK ≤ AK := by
    apply sup_le hAffK
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, _⟩
    exact hfA
  -- Define restricted wire subspace `U := affineSubspace d' ⊔ map (pullbackLin φ) (mcProgramWireSpace C.program)`.
  let U : Submodule (ZMod 2) (F2Fun d') :=
    affineSubspace d' ⊔ Submodule.map (pullbackLin φ) (mcProgramWireSpace C.program)
  have hAK_le_U : AK ≤ U := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hjA : boolFunToZ2 (fun x => F x j) ∈ A :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    exact Submodule.mem_sup_right ⟨boolFunToZ2 (fun x => F x j), hA_le hjA, rfl⟩
  have hU_le : U ≤ AK ⊔ Submodule.span (ZMod 2) {pullbackLin φ h} := by
    apply sup_le (hAffK.trans le_sup_left)
    rw [Submodule.map_le_iff_le_comap]
    refine hWire_le.trans (sup_le (sup_le ?_ ?_) ?_)
    · intro f hfA
      exact Submodule.mem_sup_left (pullbackLin_ambientSubspace_le hφ F ⟨f, hfA, rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem]
      change pullbackLin φ g₁ ∈ AK ⊔ Submodule.span (ZMod 2) {pullbackLin φ h}
      rw [show g₁ = u₁ * v₁ from hprod₁]
      exact Submodule.mem_sup_left (hVK_le_AK hAbsorb)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- At least one restricted gate `pullbackLin φ (mcProgramGateFuns C.program t)` must exit `VK`.
  have hexK : ∃ k : ℕ, ∃ hk : k < C.mcSize,
      pullbackLin φ (mcProgramGateFuns C.program ⟨k, hk⟩) ∉ VK := by
    by_contra hall
    push Not at hall
    have hU_le_VK : U ≤ VK := by
      apply sup_le le_sup_left
      rw [Submodule.map_le_iff_le_comap]
      apply sup_le
      · intro f hf; exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ hf)
      · apply Submodule.span_le.mpr
        rintro _ ⟨t, rfl⟩
        exact hall t.val t.isLt
    exact hPropK (hAK_le_U.trans hU_le_VK)
  let k₁ : ℕ := Nat.find hexK
  obtain ⟨hk₁, hnotVK⟩ := Nat.find_spec hexK
  have hminK : ∀ s : Fin C.mcSize, s.val < k₁ →
      pullbackLin φ (mcProgramGateFuns C.program s) ∈ VK := by
    intro s hs
    by_contra hns
    exact Nat.find_min hexK hs ⟨s.isLt, hns⟩
  let t₁ : Fin C.mcSize := ⟨k₁, hk₁⟩
  let z₁ : F2Fun d' := pullbackLin φ (mcProgramGateFuns C.program t₁)
  obtain ⟨L₁, R₁, hL₁, hR₁, hprod₂⟩ := mcProgram_gate_is_prod_earlier C.program t₁
  have hpre₂ : ∀ f ∈ affineSubspace d ⊔
      Submodule.span (ZMod 2)
        (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₁.val}),
      pullbackLin φ f ∈ VK := by
    intro f hf
    have hle : Submodule.map (pullbackLin φ) (affineSubspace d ⊔
        Submodule.span (ZMod 2)
          (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₁.val})) ≤ VK := by
      rw [Submodule.map_le_iff_le_comap]
      apply sup_le
      · intro a ha; exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ ha)
      · apply Submodule.span_le.mpr
        rintro _ ⟨s, hs, rfl⟩
        exact hminK s hs
    exact hle ⟨f, hf, rfl⟩
  have hL₁K : pullbackLin φ L₁ ∈ VK := hpre₂ L₁ hL₁
  have hR₁K : pullbackLin φ R₁ ∈ VK := hpre₂ R₁ hR₁
  have hz₁_eq : z₁ = pullbackLin φ L₁ * pullbackLin φ R₁ := by
    change pullbackLin φ (mcProgramGateFuns C.program t₁) = _
    rw [hprod₂]; rfl
  have hz₁_not_AK : z₁ ∉ AK := by
    intro hzA
    apply hnotVK
    change z₁ ∈ VK
    rw [hz₁_eq] at hzA ⊢
    exact hClosedK _ hL₁K _ hR₁K hzA
  have hz₁_mem_U : z₁ ∈ U :=
    Submodule.mem_sup_right ⟨mcProgramGateFuns C.program t₁,
      Submodule.mem_sup_right (Submodule.subset_span ⟨t₁, rfl⟩), rfl⟩
  have hAmb_eq : AK ⊔ Submodule.span (ZMod 2) {pullbackLin φ h} =
      AK ⊔ Submodule.span (ZMod 2) {z₁} :=
    sup_span_singleton_eq_of_mem_not_mem (hU_le hz₁_mem_U) hz₁_not_AK
  have hU_le_z₁ : U ≤ AK ⊔ Submodule.span (ZMod 2) {z₁} := hAmb_eq ▸ hU_le
  -- Apply `OneSlackSealed` to `pullbackLin φ L₁ * pullbackLin φ R₁`.
  have hLR_not_AK : pullbackLin φ L₁ * pullbackLin φ R₁ ∉ AK := by rwa [← hz₁_eq]
  obtain ⟨WK, hVW_K, hWK_cl, hWK_prop⟩ := hOneK _ hL₁K _ hR₁K hLR_not_AK
  rw [← hz₁_eq] at hVW_K hWK_cl
  have hAff_WK : affineSubspace d' ≤ WK :=
    (le_sup_left : affineSubspace d' ≤ VK).trans (le_sup_left.trans hVW_K)
  -- Strong induction: every restricted gate lies in `WK`.
  have hall_WK : ∀ t : Fin C.mcSize, pullbackLin φ (mcProgramGateFuns C.program t) ∈ WK := by
    intro t
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | ind k ih =>
        obtain ⟨u, v, hu, hv, hp⟩ := mcProgram_gate_is_prod_earlier C.program t
        have hpre : ∀ f ∈ affineSubspace d ⊔
            Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t.val}),
            pullbackLin φ f ∈ WK := by
          intro f hf
          have hle : Submodule.map (pullbackLin φ) (affineSubspace d ⊔
              Submodule.span (ZMod 2)
                (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t.val})) ≤ WK := by
            rw [Submodule.map_le_iff_le_comap]
            apply sup_le
            · intro a ha; exact hAff_WK (pullbackLin_mem_affineSubspace hφ ha)
            · apply Submodule.span_le.mpr
              rintro _ ⟨s, hs, rfl⟩
              exact ih s.val (by rw [← ht]; exact hs) s rfl
          exact hle ⟨f, hf, rfl⟩
        have hmem_amb : pullbackLin φ (mcProgramGateFuns C.program t) ∈
            AK ⊔ Submodule.span (ZMod 2) {z₁} :=
          hU_le_z₁ (Submodule.mem_sup_right ⟨mcProgramGateFuns C.program t,
            Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩), rfl⟩)
        rw [hp, pullbackLin_mul] at hmem_amb ⊢
        exact hWK_cl _ (hpre u hu) _ (hpre v hv) hmem_amb
  have hU_le_WK : U ≤ WK := by
    apply sup_le hAff_WK
    rw [Submodule.map_le_iff_le_comap]
    apply sup_le
    · intro a ha; exact hAff_WK (pullbackLin_mem_affineSubspace hφ ha)
    · apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact hall_WK t
  exact hWK_prop (hAK_le_U.trans hU_le_WK)

/-- Full-`B₂` nonlinear-gate transfer of Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`). -/
theorem b2_nonlinear_ge_of_homomorphism_drop_by_one {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hDrop : ∀ u₁ ∈ rk2Closure (ambientSubspace F), ∀ v₁ ∈ rk2Closure (ambientSubspace F),
      u₁ * v₁ ∉ ambientSubspace F →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin d → Bool)),
        IsAffineMap φ ∧
        pullbackLin φ (u₁ * v₁) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) ∧
        OneSlackSealed (ambientSubspace (fun y => F (φ y))))
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 3 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_homomorphism_drop_by_one F hP2 hProper hIndep hDrop M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ## Section 2: General Alternating Quadratic Forms, Universal ANF Formulas, Pfaffians, & RREF Duality -/

/-- An alternating `d × d` matrix over `ZMod 2` (`S i i = 0` and `S i j = S j i`). -/
def IsAltMat {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) : Prop :=
  (∀ i : Fin d, S i i = 0) ∧ (∀ i j : Fin d, S i j = S j i)

/-- Pure-quadratic Boolean function `∑_{i < j} S_{i,j} x_i x_j` attached to a `d × d` matrix `S`. -/
def quadFunOfAlt {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) : F2Fun d :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i.val < j.val then S i j • monomialEvalZ2 ({i, j} : Finset (Fin d)) else 0

theorem quadFunOfAlt_zero {d : ℕ} : quadFunOfAlt (0 : Matrix (Fin d) (Fin d) (ZMod 2)) = 0 := by
  unfold quadFunOfAlt
  simp

theorem quadFunOfAlt_add {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)) :
    quadFunOfAlt (S₁ + S₂) = quadFunOfAlt S₁ + quadFunOfAlt S₂ := by
  unfold quadFunOfAlt
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [add_smul]

theorem quadFunOfAlt_smul {d : ℕ} (c : ZMod 2) (S : Matrix (Fin d) (Fin d) (ZMod 2)) :
    quadFunOfAlt (c • S) = c • quadFunOfAlt S := by
  unfold quadFunOfAlt
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [smul_smul]

theorem quadFunOfAlt_mem_polySubspace {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) :
    quadFunOfAlt S ∈ polySubspace d 2 := by
  unfold quadFunOfAlt
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace Finset.card_le_two)
  · exact Submodule.zero_mem _

theorem altMat_smul {d : ℕ} (c : ZMod 2) (f : F2Fun d) : altMat (c • f) = c • altMat f := by
  ext i j; simp [altMat]

theorem altMat_eq_zero_of_affine {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d) :
    altMat a = 0 := by
  ext i j; exact parallelogramFunctional_eq_zero_of_affine i j ha

theorem altMat_isAltMat {d : ℕ} (f : F2Fun d) : IsAltMat (altMat f) := by
  constructor
  · intro i
    simp only [altMat, Matrix.of_apply, parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hbv : basisVec2 i i = fun _ => false := by
      funext k; simp [basisVec2]
    rw [hbv]
    have h1 := z2_add_self (f (fun _ => false))
    have h2 := z2_add_self (f (basisVec i))
    calc f (fun _ => false) + f (basisVec i) + f (basisVec i) + f (fun _ => false)
        = (f (fun _ => false) + f (fun _ => false)) + (f (basisVec i) + f (basisVec i)) := by ring
      _ = 0 := by rw [h1, h2, add_zero]
  · intro i j
    simp only [altMat, Matrix.of_apply, parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hbv : basisVec2 i j = basisVec2 j i := by
      funext k; simp [basisVec2, Bool.xor_comm]
    rw [hbv]; ring

theorem parallelogramFunctional_eq_anfCoeffAt {d : ℕ} {i j : Fin d} (hij : i ≠ j) (f : F2Fun d) :
    parallelogramFunctional i j f = anfCoeffAt ({i, j} : Finset (Fin d)) f := by
  change f (fun _ => false) + f (basisVec i) + f (basisVec j) + f (basisVec2 i j) =
    ∑ x ∈ f2Cube ({i, j} : Finset (Fin d)), f x
  have hcube : f2Cube ({i, j} : Finset (Fin d)) =
      {fun _ => false, basisVec i, basisVec j, basisVec2 i j} := by
    ext x
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      cases hxi : x i <;> cases hxj : x j
      · left; funext k
        by_cases hki : k = i
        · subst hki; exact hxi
        · by_cases hkj : k = j
          · subst hkj; exact hxj
          · exact hx k (by simp [hki, hkj])
      · right; right; left; funext k
        by_cases hki : k = i
        · subst hki; simp [basisVec, hij, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec, hxj]
          · simp [basisVec, hkj, hx k (by simp [hki, hkj])]
      · right; left; funext k
        by_cases hki : k = i
        · subst hki; simp [basisVec, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec, hij.symm, hxj]
          · simp [basisVec, hki, hx k (by simp [hki, hkj])]
      · right; right; right; funext k
        by_cases hki : k = i
        · subst hki; simp [basisVec2, hij, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec2, hij.symm, hxj]
          · simp [basisVec2, hki, hkj, hx k (by simp [hki, hkj])]
    · rintro (rfl | rfl | rfl | rfl) k hk
      · rfl
      · simp [basisVec, show k ≠ i from fun h => hk (by simp [h])]
      · simp [basisVec, show k ≠ j from fun h => hk (by simp [h])]
      · simp [basisVec2, show k ≠ i from fun h => hk (by simp [h]),
          show k ≠ j from fun h => hk (by simp [h])]
  rw [hcube]
  have h0i : (fun _ : Fin d => false) ≠ basisVec i := fun h => by
    have := congrFun h i; simp [basisVec] at this
  have h0j : (fun _ : Fin d => false) ≠ basisVec j := fun h => by
    have := congrFun h j; simp [basisVec] at this
  have h0ij : (fun _ : Fin d => false) ≠ basisVec2 i j := fun h => by
    have := congrFun h i; simp [basisVec2, hij] at this
  have hij_v : basisVec i ≠ basisVec j := fun h => by
    have := congrFun h i; simp [basisVec, hij] at this
  have hi_ij : basisVec i ≠ basisVec2 i j := fun h => by
    have := congrFun h j; simp [basisVec, basisVec2, hij.symm] at this
  have hj_ij : basisVec j ≠ basisVec2 i j := fun h => by
    have := congrFun h i; simp [basisVec, basisVec2, hij] at this
  rw [Finset.sum_insert (by simp [h0i, h0j, h0ij]),
      Finset.sum_insert (by simp [hij_v, hi_ij]),
      Finset.sum_insert (by simp [hj_ij]),
      Finset.sum_singleton]
  ring

theorem altMat_quadFunOfAlt {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S) :
    altMat (quadFunOfAlt S) = S := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [(altMat_isAltMat _).1 a, hS.1 a]
  · simp only [altMat, Matrix.of_apply, parallelogramFunctional_eq_anfCoeffAt hab,
      quadFunOfAlt, map_sum]
    have hlt_or_gt : a.val < b.val ∨ b.val < a.val :=
      lt_or_gt_of_ne (fun h => hab (Fin.ext h))
    rcases hlt_or_gt with hlt | hgt
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hlt, anfCoeffAt_monomialEvalZ2]
        · intro j _ hjb
          split_ifs with hij
          · rw [map_smul, anfCoeffAt_monomialEvalZ2]
            have hne : ({a, j} : Finset (Fin d)) ≠ {a, b} := by
              intro heq
              have hmem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · omega
              · exact hjb rfl
            simp [hne]
          · simp
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · rw [map_smul, anfCoeffAt_monomialEvalZ2]
          have hne : ({i, j} : Finset (Fin d)) ≠ {a, b} := by
            intro heq
            have hi_mem : i ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            have hj_mem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
            rcases hi_mem with rfl | rfl
            · exact hia rfl
            · rcases hj_mem with rfl | rfl <;> omega
          simp [hne]
        · simp
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [hS.2 a b]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [hgt, anfCoeffAt_monomialEvalZ2, Finset.pair_comm]
        · intro j _ hja
          split_ifs with hij
          · rw [map_smul, anfCoeffAt_monomialEvalZ2]
            have hne : ({b, j} : Finset (Fin d)) ≠ {a, b} := by
              intro heq
              have hmem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact hja rfl
              · omega
            simp [hne]
          · simp
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro i _ hib
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · rw [map_smul, anfCoeffAt_monomialEvalZ2]
          have hne : ({i, j} : Finset (Fin d)) ≠ {a, b} := by
            intro heq
            have hi_mem : i ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            have hj_mem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
            rcases hi_mem with rfl | rfl
            · rcases hj_mem with rfl | rfl <;> omega
            · exact hib rfl
          simp [hne]
        · simp
      · intro h; exact absurd (Finset.mem_univ b) h

theorem eq_quadFunOfAlt_add_affine {d : ℕ} {f : F2Fun d} (hf : f ∈ polySubspace d 2) :
    ∃ a : F2Fun d, a ∈ affineSubspace d ∧ f = quadFunOfAlt (altMat f) + a := by
  let a : F2Fun d := f + quadFunOfAlt (altMat f)
  have ha2 : a ∈ polySubspace d 2 := Submodule.add_mem _ hf (quadFunOfAlt_mem_polySubspace _)
  have ha1 : a ∈ polySubspace d 1 := by
    refine mem_polySubspace_of_anfCoeffAt_eq_zero fun S hS => ?_
    by_cases hcard : S.card = 2
    · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
      rw [← parallelogramFunctional_eq_anfCoeffAt hij]
      change altMat a i j = 0
      simp only [a, altMat_add, altMat_quadFunOfAlt (altMat_isAltMat f), Matrix.add_apply]
      exact z2_add_self _
    · exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) ha2
  rw [polySubspace_one_eq_affineSubspace] at ha1
  refine ⟨a, ha1, ?_⟩
  simp only [a]
  rw [add_comm f, ← add_assoc, f2fun_add_self, zero_add]

theorem mem_affineSubspace_of_poly4_anf_zero {d : ℕ} {f : F2Fun d}
    (hf : f ∈ polySubspace d 4)
    (h4 : ∀ a b c e : Fin d, a.val < b.val → b.val < c.val → c.val < e.val →
      anfCoeffAt ({a, b, c, e} : Finset (Fin d)) f = 0)
    (h3 : ∀ a b c : Fin d, a.val < b.val → b.val < c.val →
      anfCoeffAt ({a, b, c} : Finset (Fin d)) f = 0)
    (h2 : ∀ a b : Fin d, a.val < b.val → altMat f a b = 0) :
    f ∈ affineSubspace d := by
  rw [← polySubspace_one_eq_affineSubspace]
  refine mem_polySubspace_of_anfCoeffAt_eq_zero fun S hS => ?_
  by_cases hgt4 : 4 < S.card
  · exact anfCoeffAt_eq_zero_of_mem_polySubspace hgt4 hf
  · have hcases : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hcases with hc2 | hc3 | hc4
    · have hl_len : (S.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort]; exact hc2
      have hl_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      match hm : S.sort (· ≤ ·) with
      | [a, b] =>
          rw [hm] at hl_sorted hl_nd
          have hle : a ≤ b := (List.pairwise_cons.mp hl_sorted).1 b (by simp)
          have hne : a ≠ b := by
            have := (List.nodup_cons.mp hl_nd).1; exact fun h => this (by simp [h])
          have hab : a.val < b.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
          have hS_eq : S = {a, b} := by
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), hm]; simp
          rw [hS_eq, ← parallelogramFunctional_eq_anfCoeffAt hne]
          exact h2 a b hab
      | [] | [_] | _ :: _ :: _ :: _ => rw [hm] at hl_len; simp at hl_len
    · have hl_len : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort]; exact hc3
      have hl_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      match hm : S.sort (· ≤ ·) with
      | [a, b, c] =>
          rw [hm] at hl_sorted hl_nd
          have hle1 : a ≤ b := (List.pairwise_cons.mp hl_sorted).1 b (by simp)
          have hne1 : a ≠ b := fun h => (List.nodup_cons.mp hl_nd).1 (by simp [h])
          have hab : a.val < b.val := lt_of_le_of_ne hle1 (fun h => hne1 (Fin.ext h))
          have hle2 : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).1 c (by simp)
          have hne2 : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hl_nd).2).1 (by simp [h])
          have hbc : b.val < c.val := lt_of_le_of_ne hle2 (fun h => hne2 (Fin.ext h))
          have hS_eq : S = {a, b, c} := by
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), hm]; simp
          rw [hS_eq]; exact h3 a b c hab hbc
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rw [hm] at hl_len; simp at hl_len
    · have hl_len : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort]; exact hc4
      have hl_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      match hm : S.sort (· ≤ ·) with
      | [a, b, c, e] =>
          rw [hm] at hl_sorted hl_nd
          have hle1 : a ≤ b := (List.pairwise_cons.mp hl_sorted).1 b (by simp)
          have hne1 : a ≠ b := fun h => (List.nodup_cons.mp hl_nd).1 (by simp [h])
          have hab : a.val < b.val := lt_of_le_of_ne hle1 (fun h => hne1 (Fin.ext h))
          have hp2 := (List.pairwise_cons.mp hl_sorted).2
          have hnd2 := (List.nodup_cons.mp hl_nd).2
          have hle2 : b ≤ c := (List.pairwise_cons.mp hp2).1 c (by simp)
          have hne2 : b ≠ c := fun h => (List.nodup_cons.mp hnd2).1 (by simp [h])
          have hbc : b.val < c.val := lt_of_le_of_ne hle2 (fun h => hne2 (Fin.ext h))
          have hp3 := (List.pairwise_cons.mp hp2).2
          have hnd3 := (List.nodup_cons.mp hnd2).2
          have hle3 : c ≤ e := (List.pairwise_cons.mp hp3).1 e (by simp)
          have hne3 : c ≠ e := fun h => (List.nodup_cons.mp hnd3).1 (by simp [h])
          have hce : c.val < e.val := lt_of_le_of_ne hle3 (fun h => hne3 (Fin.ext h))
          have hS_eq : S = {a, b, c, e} := by
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), hm]; simp
          rw [hS_eq]; exact h4 a b c e hab hbc hce
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hm] at hl_len; simp at hl_len

/-! ### 2.1 Universal Exact ANF Formulas for `quad * quad`, `quad * lin`, and `lin * lin` -/

/-- Exact alternating wedge matrix `(u ∧ v)_{i,j} = u_i v_j + u_j v_i`. -/
def wedgeMat {d : ℕ} (u v : Fin d → ZMod 2) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => u i * v j + u j * v i

theorem wedgeMat_isAltMat {d : ℕ} (u v : Fin d → ZMod 2) : IsAltMat (wedgeMat u v) := by
  constructor
  · intro i; simp [wedgeMat, z2_add_self]
  · intro i j; simp [wedgeMat]; ring

/-- Pointwise Hadamard product `i ↦ u i * v i` (exact linear diagonal residue of `linForm u * linForm v`). -/
def hadamardVec {d : ℕ} (u v : Fin d → ZMod 2) : Fin d → ZMod 2 := fun i => u i * v i

/-- **Exact Linear × Linear Decomposition:**
`linForm u * linForm v = quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v)`. -/
theorem linForm_mul_linForm_eq {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm u * linForm v = quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v) := by
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, linForm, quadFunOfAlt, wedgeMat, hadamardVec,
    Matrix.of_apply, Finset.sum_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ i : Fin d,
      (∑ j : Fin d, (u i * boolToZ2 (x i)) * (v j * boolToZ2 (x j))) =
      u i * v i * boolToZ2 (x i) +
      (∑ j : Fin d, if i.val < j.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (∑ j : Fin d, if j.val < i.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) := by
    intro i
    have hdiag : (u i * boolToZ2 (x i)) * (v i * boolToZ2 (x i)) = u i * v i * boolToZ2 (x i) := by
      calc (u i * boolToZ2 (x i)) * (v i * boolToZ2 (x i))
          = u i * v i * (boolToZ2 (x i) * boolToZ2 (x i)) := by ring
        _ = u i * v i * boolToZ2 (x i) := by rw [z2_mul_self]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hlt_gt : (∑ j : Fin d,
        ((if i.val < j.val then u i * v j * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
         (if j.val < i.val then u i * v j * (boolToZ2 (x i) * boolToZ2 (x j)) else 0))) =
        ∑ j : Fin d, if j ≠ i then (u i * boolToZ2 (x i)) * (v j * boolToZ2 (x j)) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst hij; simp
      · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h.symm)) with h1 | h2
        · have hnot : ¬ j.val < i.val := by omega
          simp [h1, hnot, hij]; ring
        · have hnot : ¬ i.val < j.val := by omega
          simp [h2, hnot, hij]; ring
    rw [hlt_gt, ← hdiag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun j _ => rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin d, ∑ j : Fin d,
        if j.val < i.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) =
      ∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then (u j * v i) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hswap]
  have hquad : (∑ i : Fin d, ∑ j : Fin d,
        (if i.val < j.val then (u i * v j + u j * v i) • monomialEvalZ2 ({i, j} : Finset (Fin d)) else 0) x) =
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then (u j * v i) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair hij]
      ring
    · simp
  rw [hquad]; ring

theorem altMat_linForm_mul_linForm {d : ℕ} (u v : Fin d → ZMod 2) :
    altMat (linForm u * linForm v) = wedgeMat u v := by
  rw [linForm_mul_linForm_eq, altMat_add, altMat_quadFunOfAlt (wedgeMat_isAltMat u v),
    altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero]

private theorem anfCoeffAt_mul_monomial_of_not_subset {d : ℕ} {Q A : Finset (Fin d)}
    (hnot : ¬ A ⊆ Q) (g : F2Fun d) :
    anfCoeffAt Q (monomialEvalZ2 A * g) = 0 := by
  obtain ⟨k, hkA, hkQ⟩ := Finset.not_subset.mp hnot
  change ∑ x ∈ f2Cube Q, monomialEvalZ2 A x * g x = 0
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxk : x k = false := (Finset.mem_filter.mp hx).2 k hkQ
  have hmon : monomialEvalZ2 A x = 0 := Finset.prod_eq_zero hkA (by simp [hxk, boolToZ2])
  rw [hmon, zero_mul]

private theorem anfCoeffAt_quad_mul_restrict {d : ℕ} (Q : Finset (Fin d))
    (S : Matrix (Fin d) (Fin d) (ZMod 2)) (g : F2Fun d) :
    anfCoeffAt Q (quadFunOfAlt S * g) =
      anfCoeffAt Q ((∑ i ∈ Q, ∑ j ∈ Q,
        if i.val < j.val then S i j • monomialEvalZ2 ({i, j} : Finset (Fin d)) else 0) * g) := by
  unfold quadFunOfAlt
  have hdiff : ∀ (u : Fin d → Fin d → F2Fun d),
      (∀ i j, (i ∉ Q ∨ j ∉ Q) → anfCoeffAt Q (u i j * g) = 0) →
      anfCoeffAt Q ((∑ i : Fin d, ∑ j : Fin d, u i j) * g) =
      anfCoeffAt Q ((∑ i ∈ Q, ∑ j ∈ Q, u i j) * g) := by
    intro u hu
    rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ Q)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
      rw [← Finset.sum_subset (Finset.subset_univ Q)]
      intro j _ hj; exact hu i j (Or.inr hj)
    · intro i _ hi
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_eq_zero fun j _ => hu i j (Or.inl hi)
  refine hdiff _ fun i j hij => ?_
  split_ifs with hlt
  · rw [smul_mul_assoc, map_smul, anfCoeffAt_mul_monomial_of_not_subset _ g, smul_zero]
    intro hsub
    rcases hij with hi | hj
    · exact hi (hsub (by simp))
    · exact hj (hsub (by simp))
  · simp

private theorem sum_ordered_pairs_4 {d : ℕ} {a b c e : Fin d}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val)
    {M : Type*} [AddCommMonoid M] (F : Fin d → Fin d → M) :
    (∑ i ∈ ({a, b, c, e} : Finset (Fin d)), ∑ j ∈ ({a, b, c, e} : Finset (Fin d)),
      if i.val < j.val then F i j else 0) =
    F a b + F a c + F a e + F b c + F b e + F c e := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hae' : a ≠ e := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hbe' : b ≠ e := fun h => by subst h; omega
  have hce' : c ≠ e := fun h => by subst h; omega
  have hac : a.val < c.val := lt_trans hab hbc
  have hae : a.val < e.val := lt_trans hac hce
  have hbe : b.val < e.val := lt_trans hbc hce
  have hba : ¬ b.val < a.val := by omega
  have hca : ¬ c.val < a.val := by omega
  have hcb : ¬ c.val < b.val := by omega
  have hea : ¬ e.val < a.val := by omega
  have heb : ¬ e.val < b.val := by omega
  have hec : ¬ e.val < c.val := by omega
  have h_eval : ∀ g : Fin d → M, (∑ x ∈ ({a, b, c, e} : Finset (Fin d)), g x) =
      g a + (g b + (g c + g e)) := fun g => by
    rw [Finset.sum_insert (by simp [hab', hac', hae']),
        Finset.sum_insert (by simp [hbc', hbe']),
        Finset.sum_insert (by simp [hce']), Finset.sum_singleton]
  simp_rw [h_eval]
  simp only [hab, hbc, hce, hac, hae, hbe, hba, hca, hcb, hea, heb, hec, lt_irrefl,
    ↓reduceIte, zero_add, add_zero, add_assoc]

private theorem sum_ordered_pairs_3 {d : ℕ} {a b c : Fin d}
    (hab : a.val < b.val) (hbc : b.val < c.val)
    {M : Type*} [AddCommMonoid M] (F : Fin d → Fin d → M) :
    (∑ i ∈ ({a, b, c} : Finset (Fin d)), ∑ j ∈ ({a, b, c} : Finset (Fin d)),
      if i.val < j.val then F i j else 0) =
    F a b + F a c + F b c := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hac : a.val < c.val := lt_trans hab hbc
  have hba : ¬ b.val < a.val := by omega
  have hca : ¬ c.val < a.val := by omega
  have hcb : ¬ c.val < b.val := by omega
  have h_eval : ∀ g : Fin d → M, (∑ x ∈ ({a, b, c} : Finset (Fin d)), g x) =
      g a + (g b + g c) := fun g => by
    rw [Finset.sum_insert (by simp [hab', hac']),
        Finset.sum_insert (by simp [hbc']), Finset.sum_singleton]
  simp_rw [h_eval]
  simp only [hab, hbc, hac, hba, hca, hcb, lt_irrefl, ↓reduceIte, zero_add, add_zero, add_assoc]

/-- Exact `deg_4` ANF coefficient of `quadFunOfAlt S₁ * quadFunOfAlt S₂` at `{a, b, c, e}` (`a < b < c < e`). -/
theorem anfCoeffAt_quad_mul_quad_deg4 {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)}
    {a b c e : Fin d} (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val) :
    anfCoeffAt ({a, b, c, e} : Finset (Fin d)) (quadFunOfAlt S₁ * quadFunOfAlt S₂) =
      S₁ a b * S₂ c e + S₁ c e * S₂ a b +
      S₁ a c * S₂ b e + S₁ b e * S₂ a c +
      S₁ a e * S₂ b c + S₁ b c * S₂ a e := by
  let Q : Finset (Fin d) := {a, b, c, e}
  have hQcard : Q.card = 4 := by
    have hab' : a ≠ b := fun h => by subst h; omega
    have hac' : a ≠ c := fun h => by subst h; omega
    have hae' : a ≠ e := fun h => by subst h; omega
    have hbc' : b ≠ c := fun h => by subst h; omega
    have hbe' : b ≠ e := fun h => by subst h; omega
    have hce' : c ≠ e := fun h => by subst h; omega
    simp [Q, hab', hac', hae', hbc', hbe', hce']
  rw [anfCoeffAt_quad_mul_restrict Q S₁, mul_comm, anfCoeffAt_quad_mul_restrict Q S₂, mul_comm]
  rw [sum_ordered_pairs_4 hab hbc hce, sum_ordered_pairs_4 hab hbc hce]
  have hmon : ∀ (x₁ y₁ x₂ y₂ : Fin d) (c₁ c₂ : ZMod 2),
      anfCoeffAt Q ((c₁ • monomialEvalZ2 ({x₁, y₁} : Finset (Fin d))) *
        (c₂ • monomialEvalZ2 ({x₂, y₂} : Finset (Fin d)))) =
      if ({x₁, y₁} ∪ {x₂, y₂} : Finset (Fin d)) = Q then c₁ * c₂ else 0 := fun x₁ y₁ x₂ y₂ c₁ c₂ => by
    rw [smul_mul_smul_comm, monomialEvalZ2_mul, map_smul, anfCoeffAt_monomialEvalZ2, smul_eq_mul]
    split_ifs <;> simp
  have hhit1 : ({a, b} ∪ {c, e} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit2 : ({c, e} ∪ {a, b} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit3 : ({a, c} ∪ {b, e} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit4 : ({b, e} ∪ {a, c} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit5 : ({a, e} ∪ {b, c} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit6 : ({b, c} ∪ {a, e} : Finset (Fin d)) = Q := by ext z; simp [Q]
  have hmiss1 : ∀ u v w : Fin d, ({u, v} ∪ {u, w} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({u, v} ∪ {u, w} : Finset (Fin d)) = {u, v, w} := by ext z; simp
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  have hmiss2 : ∀ u v w : Fin d, ({u, v} ∪ {w, u} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({u, v} ∪ {w, u} : Finset (Fin d)) = {u, v, w} := by ext z; simp; tauto
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  have hmiss3 : ∀ u v w : Fin d, ({v, u} ∪ {u, w} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({v, u} ∪ {u, w} : Finset (Fin d)) = {u, v, w} := by ext z; simp; tauto
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  have hmiss4 : ∀ u v w : Fin d, ({v, u} ∪ {w, u} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({v, u} ∪ {w, u} : Finset (Fin d)) = {u, v, w} := by ext z; simp; tauto
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  simp only [add_mul, mul_add, map_add, hmon, hhit1, hhit2, hhit3, hhit4, hhit5, hhit6,
    hmiss1, hmiss2, hmiss3, hmiss4, ↓reduceIte, zero_add, add_zero]
  ring

/-- Exact `deg_3` ANF coefficient of `quadFunOfAlt S * linForm w` at `{a, b, c}` (`a < b < c`). -/
theorem anfCoeffAt_quad_mul_lin_deg3 {d : ℕ}
    (S : Matrix (Fin d) (Fin d) (ZMod 2)) (w : Fin d → ZMod 2)
    {a b c : Fin d} (hab : a.val < b.val) (hbc : b.val < c.val) :
    anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt S * linForm w) =
      S a b * w c + S a c * w b + S b c * w a := by
  let T : Finset (Fin d) := {a, b, c}
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hTcard : T.card = 3 := by simp [T, hab', hac', hbc']
  rw [anfCoeffAt_quad_mul_restrict T S, sum_ordered_pairs_3 hab hbc]
  have hlin_rest : ∀ g : F2Fun d,
      anfCoeffAt T (g * linForm w) =
      anfCoeffAt T (g * (w a • monomialEvalZ2 ({a} : Finset (Fin d)) +
        w b • monomialEvalZ2 ({b} : Finset (Fin d)) +
        w c • monomialEvalZ2 ({c} : Finset (Fin d)))) := fun g => by
    rw [linForm_eq_sum, Finset.mul_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · rw [Finset.sum_insert (by simp [hab', hac']),
          Finset.sum_insert (by simp [hbc']), Finset.sum_singleton]
      simp only [mul_add, map_add, add_assoc]
    · intro k _ hk
      rw [mul_comm, smul_mul_assoc, map_smul, anfCoeffAt_mul_monomial_of_not_subset _ g, smul_zero]
      intro hsub; exact hk (hsub (by simp))
  rw [hlin_rest]
  have hmon : ∀ (x y k : Fin d) (c₁ c₂ : ZMod 2),
      anfCoeffAt T ((c₁ • monomialEvalZ2 ({x, y} : Finset (Fin d))) *
        (c₂ • monomialEvalZ2 ({k} : Finset (Fin d)))) =
      if ({x, y} ∪ {k} : Finset (Fin d)) = T then c₁ * c₂ else 0 := fun x y k c₁ c₂ => by
    rw [smul_mul_smul_comm, monomialEvalZ2_mul, map_smul, anfCoeffAt_monomialEvalZ2, smul_eq_mul]
    split_ifs <;> simp
  have hhit1 : ({a, b} ∪ {c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit2 : ({a, c} ∪ {b} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hhit3 : ({b, c} ∪ {a} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hmiss1 : ∀ u v : Fin d, ({u, v} ∪ {u} : Finset (Fin d)) ≠ T := fun u v h => by
    have hc := congrArg Finset.card h; rw [hTcard] at hc
    have hs : ({u, v} ∪ {u} : Finset (Fin d)) = {u, v} := by ext z; simp
    rw [hs] at hc; have := Finset.card_le_two (a := u) (b := v); omega
  have hmiss2 : ∀ u v : Fin d, ({u, v} ∪ {v} : Finset (Fin d)) ≠ T := fun u v h => by
    have hc := congrArg Finset.card h; rw [hTcard] at hc
    have hs : ({u, v} ∪ {v} : Finset (Fin d)) = {u, v} := by ext z; simp
    rw [hs] at hc; have := Finset.card_le_two (a := u) (b := v); omega
  simp only [add_mul, mul_add, map_add, hmon, hhit1, hhit2, hhit3, hmiss1, hmiss2,
    ↓reduceIte, zero_add, add_zero]
  ring

/-- Exact `deg_3` ANF coefficient of `quadFunOfAlt S₁ * quadFunOfAlt S₂` at `{a, b, c}` (`a < b < c`). -/
theorem anfCoeffAt_quad_mul_quad_deg3 {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2))
    {a b c : Fin d} (hab : a.val < b.val) (hbc : b.val < c.val) :
    anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt S₁ * quadFunOfAlt S₂) =
      S₁ a b * S₂ a c + S₁ a c * S₂ a b +
      S₁ a b * S₂ b c + S₁ b c * S₂ a b +
      S₁ a c * S₂ b c + S₁ b c * S₂ a c := by
  let T : Finset (Fin d) := {a, b, c}
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hTcard : T.card = 3 := by simp [T, hab', hac', hbc']
  rw [anfCoeffAt_quad_mul_restrict T S₁, mul_comm, anfCoeffAt_quad_mul_restrict T S₂, mul_comm]
  rw [sum_ordered_pairs_3 hab hbc, sum_ordered_pairs_3 hab hbc]
  have hmon : ∀ (x₁ y₁ x₂ y₂ : Fin d) (c₁ c₂ : ZMod 2),
      anfCoeffAt T ((c₁ • monomialEvalZ2 ({x₁, y₁} : Finset (Fin d))) *
        (c₂ • monomialEvalZ2 ({x₂, y₂} : Finset (Fin d)))) =
      if ({x₁, y₁} ∪ {x₂, y₂} : Finset (Fin d)) = T then c₁ * c₂ else 0 := fun x₁ y₁ x₂ y₂ c₁ c₂ => by
    rw [smul_mul_smul_comm, monomialEvalZ2_mul, map_smul, anfCoeffAt_monomialEvalZ2, smul_eq_mul]
    split_ifs <;> simp
  have hhit1 : ({a, b} ∪ {a, c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit2 : ({a, c} ∪ {a, b} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hhit3 : ({a, b} ∪ {b, c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit4 : ({b, c} ∪ {a, b} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit5 : ({a, c} ∪ {b, c} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hhit6 : ({b, c} ∪ {a, c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hmiss : ∀ u v : Fin d, ({u, v} ∪ {u, v} : Finset (Fin d)) ≠ T := fun u v h => by
    have hc := congrArg Finset.card h; rw [hTcard] at hc
    rw [Finset.union_idempotent] at hc; have := Finset.card_le_two (a := u) (b := v); omega
  simp only [add_mul, mul_add, map_add, hmon, hhit1, hhit2, hhit3, hhit4, hhit5, hhit6, hmiss,
    ↓reduceIte, zero_add, add_zero]
  ring

/-- Exact `deg_2` (`altMat`) of `quadFunOfAlt S₁ * quadFunOfAlt S₂` at `(a, b)` (`a < b`). -/
theorem altMat_quad_mul_quad {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)} (hS₁ : IsAltMat S₁) (hS₂ : IsAltMat S₂)
    {a b : Fin d} (_hab : a.val < b.val) :
    altMat (quadFunOfAlt S₁ * quadFunOfAlt S₂) a b = S₁ a b * S₂ a b := by
  have hq0 : ∀ S : Matrix (Fin d) (Fin d) (ZMod 2), quadFunOfAlt S (fun _ => false) = 0 := fun S => by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [monomialEvalZ2_pair hij, boolToZ2]
    · rfl
  have hq1 : ∀ (S : Matrix (Fin d) (Fin d) (ZMod 2)) (k : Fin d),
      quadFunOfAlt S (basisVec k) = 0 := fun S k => by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair hij, basisVec]
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi; subst hj; omega
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
    · rfl
  have hq2 : ∀ (S : Matrix (Fin d) (Fin d) (ZMod 2)), IsAltMat S →
      quadFunOfAlt S (basisVec2 a b) = S a b := fun S hS => by
    have hpar := congrFun (congrFun (altMat_quadFunOfAlt hS) a) b
    simp only [altMat, Matrix.of_apply, parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk, hq0, hq1, zero_add] at hpar
    exact hpar
  simp only [altMat, Matrix.of_apply, parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, hq0, hq1, hq2 S₁ hS₁, hq2 S₂ hS₂, mul_zero, zero_add]

/-- Exact `deg_2` (`altMat`) of `quadFunOfAlt S * linForm w` at `(a, b)` (`a < b`). -/
theorem altMat_quad_mul_lin {d : ℕ}
    {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S) (w : Fin d → ZMod 2)
    {a b : Fin d} (hab : a.val < b.val) :
    altMat (quadFunOfAlt S * linForm w) a b = S a b * (w a + w b) := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hq0 : quadFunOfAlt S (fun _ => false) = 0 := by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [monomialEvalZ2_pair hij, boolToZ2]
    · rfl
  have hq1 : ∀ k : Fin d, quadFunOfAlt S (basisVec k) = 0 := fun k => by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair hij, basisVec]
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi; subst hj; omega
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
    · rfl
  have hq2 : quadFunOfAlt S (basisVec2 a b) = S a b := by
    have hpar := congrFun (congrFun (altMat_quadFunOfAlt hS) a) b
    simp only [altMat, Matrix.of_apply, parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk, hq0, hq1, zero_add] at hpar
    exact hpar
  have hl2 : linForm w (basisVec2 a b) = w a + w b := by
    unfold linForm
    have h1 : (∑ k : Fin d, w k * boolToZ2 (basisVec2 a b k)) =
        ∑ k ∈ ({a, b} : Finset (Fin d)), w k * boolToZ2 (basisVec2 a b k) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [basisVec2, hk.1, hk.2, boolToZ2]
    rw [h1, Finset.sum_pair hab']
    simp [basisVec2, hab', hab'.symm, boolToZ2]
  simp only [altMat, Matrix.of_apply, parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, hq0, hq1, hq2, hl2, zero_mul, zero_add]

/-! ### 2.2 Zero-`det` 4×4 and 6×6 Pfaffian Rank Lower Bounds, ColSpace, & Discrete-Derivative Divisibility -/

/-- Exact `4×4` Pfaffian of an alternating matrix `S` on indices `(a, b, c, e)`. -/
def pfaff4 {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) (a b c e : Fin d) : ZMod 2 :=
  S a b * S c e + S a c * S b e + S a e * S b c

/-- Exact `6×6` Pfaffian of an alternating matrix `S` on indices `(i₀, i₁, i₂, i₃, i₄, i₅)`. -/
def pfaff6 {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) (i₀ i₁ i₂ i₃ i₄ i₅ : Fin d) : ZMod 2 :=
  S i₀ i₁ * pfaff4 S i₂ i₃ i₄ i₅ +
  S i₀ i₂ * pfaff4 S i₁ i₃ i₄ i₅ +
  S i₀ i₃ * pfaff4 S i₁ i₂ i₄ i₅ +
  S i₀ i₄ * pfaff4 S i₁ i₂ i₃ i₅ +
  S i₀ i₅ * pfaff4 S i₁ i₂ i₃ i₄

private theorem pfaff4_eq_zero_of_alt_dep {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hM : IsAltMat M) {v : Fin 4 → ZMod 2} (hv0 : v ≠ 0) (hMv : M *ᵥ v = 0) :
    pfaff4 M 0 1 2 3 = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hsym := hM.2
  have hdiag := hM.1
  have hrow : ∀ r : Fin 4, M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 = 0 := fun r => by
    have hr := congrFun hMv r
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hr
  have hex : ∃ i : Fin 4, v i = 1 := by
    by_contra hall
    push Not at hall
    apply hv0; funext i
    rcases z2_eq_zero_or_one (v i) with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  have hadd_zero : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y hxy => by
    have := congrArg (· + y) hxy
    simpa [add_assoc, z2_add_self] using this
  rcases hex with ⟨i₀, hi₀⟩
  fin_cases i₀
  · have hv0' : v 0 = 1 := hi₀
    have h01' : M 0 1 = M 1 2 * v 2 + M 1 3 * v 3 := by
      apply hadd_zero
      have := hrow 1; rw [hv0', mul_one, hdiag 1, zero_mul, hsym 1 0] at this
      rw [← this]; ring
    have h02' : M 0 2 = M 1 2 * v 1 + M 2 3 * v 3 := by
      apply hadd_zero
      have := hrow 2; rw [hv0', mul_one, hdiag 2, zero_mul, hsym 2 0, hsym 2 1] at this
      rw [← this]; ring
    have h03' : M 0 3 = M 1 3 * v 1 + M 2 3 * v 2 := by
      apply hadd_zero
      have := hrow 3; rw [hv0', mul_one, hdiag 3, zero_mul, hsym 3 0, hsym 3 1, hsym 3 2] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h01', h02', h03']
    calc (M 1 2 * v 2 + M 1 3 * v 3) * M 2 3 + (M 1 2 * v 1 + M 2 3 * v 3) * M 1 3 +
          (M 1 3 * v 1 + M 2 3 * v 2) * M 1 2
        = (2 : ZMod 2) * (M 1 2 * M 1 3 * v 1 + M 1 2 * M 2 3 * v 2 + M 1 3 * M 2 3 * v 3) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have hv1' : v 1 = 1 := hi₀
    have h10' : M 0 1 = M 0 2 * v 2 + M 0 3 * v 3 := by
      apply hadd_zero
      have := hrow 0; rw [hv1', mul_one, hdiag 0, zero_mul] at this
      rw [← this]; ring
    have h12' : M 1 2 = M 0 2 * v 0 + M 2 3 * v 3 := by
      apply hadd_zero
      have := hrow 2; rw [hv1', mul_one, hdiag 2, zero_mul, hsym 2 0, hsym 2 1] at this
      rw [← this]; ring
    have h13' : M 1 3 = M 0 3 * v 0 + M 2 3 * v 2 := by
      apply hadd_zero
      have := hrow 3; rw [hv1', mul_one, hdiag 3, zero_mul, hsym 3 0, hsym 3 1, hsym 3 2] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h10', h12', h13']
    calc (M 0 2 * v 2 + M 0 3 * v 3) * M 2 3 + M 0 2 * (M 0 3 * v 0 + M 2 3 * v 2) +
          M 0 3 * (M 0 2 * v 0 + M 2 3 * v 3)
        = (2 : ZMod 2) * (M 0 2 * M 0 3 * v 0 + M 0 2 * M 2 3 * v 2 + M 0 3 * M 2 3 * v 3) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have hv2' : v 2 = 1 := hi₀
    have h20' : M 0 2 = M 0 1 * v 1 + M 0 3 * v 3 := by
      apply hadd_zero
      have := hrow 0; rw [hv2', mul_one, hdiag 0, zero_mul] at this
      rw [← this]; ring
    have h21' : M 1 2 = M 0 1 * v 0 + M 1 3 * v 3 := by
      apply hadd_zero
      have := hrow 1; rw [hv2', mul_one, hdiag 1, zero_mul, hsym 1 0] at this
      rw [← this]; ring
    have h23' : M 2 3 = M 0 3 * v 0 + M 1 3 * v 1 := by
      apply hadd_zero
      have := hrow 3; rw [hv2', mul_one, hdiag 3, zero_mul, hsym 3 0, hsym 3 1, hsym 3 2] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h20', h21', h23']
    calc M 0 1 * (M 0 3 * v 0 + M 1 3 * v 1) + (M 0 1 * v 1 + M 0 3 * v 3) * M 1 3 +
          M 0 3 * (M 0 1 * v 0 + M 1 3 * v 3)
        = (2 : ZMod 2) * (M 0 1 * M 0 3 * v 0 + M 0 1 * M 1 3 * v 1 + M 0 3 * M 1 3 * v 3) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have hv3' : v 3 = 1 := hi₀
    have h30' : M 0 3 = M 0 1 * v 1 + M 0 2 * v 2 := by
      apply hadd_zero
      have := hrow 0; rw [hv3', mul_one, hdiag 0, zero_mul] at this
      rw [← this]; ring
    have h31' : M 1 3 = M 0 1 * v 0 + M 1 2 * v 2 := by
      apply hadd_zero
      have := hrow 1; rw [hv3', mul_one, hdiag 1, zero_mul, hsym 1 0] at this
      rw [← this]; ring
    have h32' : M 2 3 = M 0 2 * v 0 + M 1 2 * v 1 := by
      apply hadd_zero
      have := hrow 2; rw [hv3', mul_one, hdiag 2, zero_mul, hsym 2 0, hsym 2 1] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h30', h31', h32']
    calc M 0 1 * (M 0 2 * v 0 + M 1 2 * v 1) + M 0 2 * (M 0 1 * v 0 + M 1 2 * v 2) +
          (M 0 1 * v 1 + M 0 2 * v 2) * M 1 2
        = (2 : ZMod 2) * (M 0 1 * M 0 2 * v 0 + M 0 1 * M 1 2 * v 1 + M 0 2 * M 1 2 * v 2) := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- Universal 5-index alternating identity: expanding `pfaff6` along a repeated row vanishes identically! -/
private theorem pfaff6_repeat_row_eq_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hS : IsAltMat S) (k a b c e f : Fin d) :
    S k a * pfaff4 S b c e f + S k b * pfaff4 S a c e f + S k c * pfaff4 S a b e f +
    S k e * pfaff4 S a b c f + S k f * pfaff4 S a b c e =
      if k = a ∨ k = b ∨ k = c ∨ k = e ∨ k = f then 0 else pfaff6 S k a b c e f := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hsym := hS.2
  have hdiag := hS.1
  split_ifs with hk
  · rcases hk with rfl | rfl | rfl | rfl | rfl
    · unfold pfaff4; rw [hdiag k, zero_mul, zero_add]
      calc S k b * (S k c * S e f + S k e * S c f + S k f * S c e) +
           S k c * (S k b * S e f + S k e * S b f + S k f * S b e) +
           S k e * (S k b * S c f + S k c * S b f + S k f * S b c) +
           S k f * (S k b * S c e + S k c * S b e + S k e * S b c)
          = (2 : ZMod 2) * (S k b * S k c * S e f + S k b * S k e * S c f + S k b * S k f * S c e +
              S k c * S k e * S b f + S k c * S k f * S b e + S k e * S k f * S b c) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a]
      calc S a k * (S k c * S e f + S k e * S c f + S k f * S c e) +
           S k c * (S a k * S e f + S a e * S k f + S a f * S k e) +
           S k e * (S a k * S c f + S a c * S k f + S a f * S k c) +
           S k f * (S a k * S c e + S a c * S k e + S a e * S k c)
          = (2 : ZMod 2) * (S a k * S k c * S e f + S a k * S k e * S c f + S a k * S k f * S c e +
              S a c * S k e * S k f + S a e * S k c * S k f + S a f * S k c * S k e) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a, hsym k b]
      calc S a k * (S b k * S e f + S b e * S k f + S b f * S k e) +
           S b k * (S a k * S e f + S a e * S k f + S a f * S k e) +
           S k e * (S a b * S k f + S a k * S b f + S a f * S b k) +
           S k f * (S a b * S k e + S a k * S b e + S a e * S b k)
          = (2 : ZMod 2) * (S a k * S b k * S e f + S a k * S b e * S k f + S a k * S b f * S k e +
              S b k * S a e * S k f + S b k * S a f * S k e + S a b * S k e * S k f) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a, hsym k b, hsym k c]
      calc S a k * (S b c * S k f + S b k * S c f + S b f * S c k) +
           S b k * (S a c * S k f + S a k * S c f + S a f * S c k) +
           S c k * (S a b * S k f + S a k * S b f + S a f * S b k) +
           S k f * (S a b * S c k + S a c * S b k + S a k * S b c)
          = (2 : ZMod 2) * (S a k * S b c * S k f + S a k * S b k * S c f + S a k * S b f * S c k +
              S b k * S a c * S k f + S b k * S a f * S c k + S c k * S a b * S k f) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a, hsym k b, hsym k c, hsym k e]
      calc S a k * (S b c * S e k + S b e * S c k + S b k * S c e) +
           S b k * (S a c * S e k + S a e * S c k + S a k * S c e) +
           S c k * (S a b * S e k + S a e * S b k + S a k * S b e) +
           S e k * (S a b * S c k + S a c * S b k + S a k * S b c)
          = (2 : ZMod 2) * (S a k * S b c * S e k + S a k * S b e * S c k + S a k * S b k * S c e +
              S b k * S a c * S e k + S b k * S a e * S c k + S c k * S a b * S e k) := by ring
        _ = 0 := by rw [h2, zero_mul]
  · rfl

private theorem pfaff6_swap_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S)
    (a b c e f g : Fin d) :
    pfaff6 S a b c e f g = pfaff6 S b a c e f g ∧
    pfaff6 S a b c e f g = pfaff6 S c b a e f g ∧
    pfaff6 S a b c e f g = pfaff6 S e b c a f g ∧
    pfaff6 S a b c e f g = pfaff6 S f b c e a g ∧
    pfaff6 S a b c e f g = pfaff6 S g b c e f a := by
  have hsym := hS.2
  have h1 : ∀ x y : Fin d, S y x = S x y := fun x y => hsym y x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pfaff6 pfaff4; rw [h1 a b]; ring
  · unfold pfaff6 pfaff4; rw [h1 a c, h1 b c, h1 a b]; ring
  · unfold pfaff6 pfaff4; rw [h1 a e, h1 b e, h1 c e, h1 a b, h1 a c]; ring
  · unfold pfaff6 pfaff4; rw [h1 a f, h1 b f, h1 c f, h1 e f, h1 a b, h1 a c, h1 a e]; ring
  · unfold pfaff6 pfaff4; rw [h1 a g, h1 b g, h1 c g, h1 e g, h1 f g, h1 a b, h1 a c, h1 a e, h1 a f]; ring

private theorem pfaff6_eq_zero_of_alt_dep {M : Matrix (Fin 6) (Fin 6) (ZMod 2)}
    (hM : IsAltMat M) {v : Fin 6 → ZMod 2} (hv0 : v ≠ 0) (hMv : M *ᵥ v = 0) :
    pfaff6 M 0 1 2 3 4 5 = 0 := by
  -- Helper when `v 0 = 1`: substitute row 0 into `pfaff6` and kill every `k ∈ {1..5}` via `pfaff6_repeat_row_eq_zero`!
  have hmain : ∀ (N : Matrix (Fin 6) (Fin 6) (ZMod 2)) (w : Fin 6 → ZMod 2),
      IsAltMat N → w 0 = 1 → N *ᵥ w = 0 → pfaff6 N 0 1 2 3 4 5 = 0 := by
    intro N w hN hw0 hNw
    have hcol0 : ∀ r : Fin 6, N 0 r =
        N 1 r * w 1 + N 2 r * w 2 + N 3 r * w 3 + N 4 r * w 4 + N 5 r * w 5 := by
      intro r
      have hr := congrFun hNw r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, hw0, mul_one, Pi.zero_apply] at hr
      rw [hN.2 r 0, hN.2 r 1, hN.2 r 2, hN.2 r 3, hN.2 r 4, hN.2 r 5] at hr
      set rhs : ZMod 2 := N 1 r * w 1 + N 2 r * w 2 + N 3 r * w 3 + N 4 r * w 4 + N 5 r * w 5
      have hsum0 : N 0 r + rhs = 0 := by rw [← hr]; simp only [rhs]; ring
      have hadd := congrArg (· + rhs) hsum0
      rwa [zero_add, add_assoc, z2_add_self, add_zero] at hadd
    have hkill : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 →
        N k 1 * pfaff4 N 2 3 4 5 + N k 2 * pfaff4 N 1 3 4 5 + N k 3 * pfaff4 N 1 2 4 5 +
        N k 4 * pfaff4 N 1 2 3 5 + N k 5 * pfaff4 N 1 2 3 4 = 0 := fun k hk => by
      have hrep := pfaff6_repeat_row_eq_zero hN k 1 2 3 4 5
      simpa [hk] using hrep
    unfold pfaff6
    rw [hcol0 1, hcol0 2, hcol0 3, hcol0 4, hcol0 5]
    have hrearr :
        (N 1 1 * w 1 + N 2 1 * w 2 + N 3 1 * w 3 + N 4 1 * w 4 + N 5 1 * w 5) * pfaff4 N 2 3 4 5 +
        (N 1 2 * w 1 + N 2 2 * w 2 + N 3 2 * w 3 + N 4 2 * w 4 + N 5 2 * w 5) * pfaff4 N 1 3 4 5 +
        (N 1 3 * w 1 + N 2 3 * w 2 + N 3 3 * w 3 + N 4 3 * w 4 + N 5 3 * w 5) * pfaff4 N 1 2 4 5 +
        (N 1 4 * w 1 + N 2 4 * w 2 + N 3 4 * w 3 + N 4 4 * w 4 + N 5 4 * w 5) * pfaff4 N 1 2 3 5 +
        (N 1 5 * w 1 + N 2 5 * w 2 + N 3 5 * w 3 + N 4 5 * w 4 + N 5 5 * w 5) * pfaff4 N 1 2 3 4 =
        w 1 * (N 1 1 * pfaff4 N 2 3 4 5 + N 1 2 * pfaff4 N 1 3 4 5 + N 1 3 * pfaff4 N 1 2 4 5 +
               N 1 4 * pfaff4 N 1 2 3 5 + N 1 5 * pfaff4 N 1 2 3 4) +
        w 2 * (N 2 1 * pfaff4 N 2 3 4 5 + N 2 2 * pfaff4 N 1 3 4 5 + N 2 3 * pfaff4 N 1 2 4 5 +
               N 2 4 * pfaff4 N 1 2 3 5 + N 2 5 * pfaff4 N 1 2 3 4) +
        w 3 * (N 3 1 * pfaff4 N 2 3 4 5 + N 3 2 * pfaff4 N 1 3 4 5 + N 3 3 * pfaff4 N 1 2 4 5 +
               N 3 4 * pfaff4 N 1 2 3 5 + N 3 5 * pfaff4 N 1 2 3 4) +
        w 4 * (N 4 1 * pfaff4 N 2 3 4 5 + N 4 2 * pfaff4 N 1 3 4 5 + N 4 3 * pfaff4 N 1 2 4 5 +
               N 4 4 * pfaff4 N 1 2 3 5 + N 4 5 * pfaff4 N 1 2 3 4) +
        w 5 * (N 5 1 * pfaff4 N 2 3 4 5 + N 5 2 * pfaff4 N 1 3 4 5 + N 5 3 * pfaff4 N 1 2 4 5 +
               N 5 4 * pfaff4 N 1 2 3 5 + N 5 5 * pfaff4 N 1 2 3 4) := by ring
    rw [hrearr, hkill 1 (by simp), hkill 2 (by simp), hkill 3 (by simp), hkill 4 (by simp),
      hkill 5 (by simp)]
    simp
  have hex : ∃ i : Fin 6, v i = 1 := by
    by_contra hall; push Not at hall; apply hv0; funext i
    rcases z2_eq_zero_or_one (v i) with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  rcases hex with ⟨i₀, hi₀⟩
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 i₀
  let N : Matrix (Fin 6) (Fin 6) (ZMod 2) := M.submatrix σ σ
  have hN : IsAltMat N := ⟨fun i => hM.1 (σ i), fun i j => hM.2 (σ i) (σ j)⟩
  have hNw : N *ᵥ (v ∘ σ) = 0 := by
    funext r
    have hr := congrFun hMv (σ r)
    simp only [Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, Function.comp_apply] at hr ⊢
    rw [Equiv.sum_comp σ (fun j => M (σ r) j * v j)]
    exact hr
  have h0 : pfaff6 N 0 1 2 3 4 5 = 0 := hmain N (v ∘ σ) hN (by simp [σ, hi₀]) hNw
  have hsw := pfaff6_swap_zero hM 0 1 2 3 4 5
  fin_cases i₀
  · simpa [N, σ, pfaff6, pfaff4] using h0
  · rw [hsw.1]
    have hs : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.1]
    have hs : σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.2.1]
    have hs : σ 0 = 3 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 0 ∧ σ 4 = 4 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.2.2.1]
    have hs : σ 0 = 4 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 0 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.2.2.2]
    have hs : σ 0 = 5 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 0 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0

/-- **Zero-`det` 4×4 Pfaffian Rank Lower Bound:**
If `pfaff4 S a b c e ≠ 0` for an alternating matrix `S`, then `4 ≤ finrank (colSpace S)`! -/
theorem four_le_finrank_colSpace_of_pfaff4_ne_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S)
    {a b c e : Fin d} (hpf : pfaff4 S a b c e ≠ 0) :
    4 ≤ Module.finrank (ZMod 2) (colSpace S) := by
  let idx : Fin 4 → Fin d := ![a, b, c, e]
  let cols : Fin 4 → Fin d → ZMod 2 := fun j i => S i (idx j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    by_contra hne
    have hv0 : v ≠ 0 := fun h => hne (fun i => congrFun h i)
    have hMv : (S.submatrix idx idx) *ᵥ v = 0 := by
      funext r
      have hr := congrFun hv (idx r)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hr
    have hMalt : IsAltMat (S.submatrix idx idx) :=
      ⟨fun i => hS.1 (idx i), fun i j => hS.2 (idx i) (idx j)⟩
    have h0 := pfaff4_eq_zero_of_alt_dep hMalt hv0 hMv
    exact hpf (by simpa [pfaff4, idx] using h0)
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨idx j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = 4 := by
    simpa using finrank_span_eq_card hli
  rw [← hcard]
  exact Submodule.finrank_mono hspan_le

/-- **Zero-`det` 6×6 Pfaffian Rank Lower Bound:**
If `pfaff6 S i₀ i₁ i₂ i₃ i₄ i₅ ≠ 0` for an alternating matrix `S`, then `6 ≤ finrank (colSpace S)`! -/
theorem six_le_finrank_colSpace_of_pfaff6_ne_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S)
    {i₀ i₁ i₂ i₃ i₄ i₅ : Fin d} (hpf : pfaff6 S i₀ i₁ i₂ i₃ i₄ i₅ ≠ 0) :
    6 ≤ Module.finrank (ZMod 2) (colSpace S) := by
  let idx : Fin 6 → Fin d := ![i₀, i₁, i₂, i₃, i₄, i₅]
  let cols : Fin 6 → Fin d → ZMod 2 := fun j i => S i (idx j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    by_contra hne
    have hv0 : v ≠ 0 := fun h => hne (fun i => congrFun h i)
    have hMv : (S.submatrix idx idx) *ᵥ v = 0 := by
      funext r
      have hr := congrFun hv (idx r)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hr
    have hMalt : IsAltMat (S.submatrix idx idx) :=
      ⟨fun i => hS.1 (idx i), fun i j => hS.2 (idx i) (idx j)⟩
    have h0 := pfaff6_eq_zero_of_alt_dep hMalt hv0 hMv
    exact hpf (by simpa [pfaff6, pfaff4, idx] using h0)
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨idx j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = 6 := by
    simpa using finrank_span_eq_card hli
  rw [← hcard]
  exact Submodule.finrank_mono hspan_le

theorem colSpace_add_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) (ZMod 2)) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := rfl
  dsimp only
  rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))

theorem colSpace_wedgeMat_le {d : ℕ} (u v : Fin d → ZMod 2) :
    colSpace (wedgeMat u v) ≤ Submodule.span (ZMod 2) ({u, v} : Set (Fin d → ZMod 2)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => wedgeMat u v i j) = v j • u + u j • v := by
    funext i; simp [wedgeMat]; ring
  dsimp only; rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem hasAltRankLe_wedgeMat {d : ℕ} (u v : Fin d → ZMod 2) :
    HasAltRankLe 2 (wedgeMat u v) := by
  unfold HasAltRankLe
  have hle := Submodule.finrank_mono (colSpace_wedgeMat_le u v)
  have hrange : ({u, v} : Set (Fin d → ZMod 2)) = Set.range ![u, v] := by ext x; simp; tauto
  rw [hrange] at hle
  exact hle.trans (finrank_span_range_le_core ![u, v])

theorem hasAltRankLe_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    HasAltRankLe 2 (altMat (a * b)) := by
  obtain ⟨ca, wa, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  obtain ⟨cb, wb, rfl⟩ := affineSubspace_eq_const_add_linForm hb
  have hexp : (constFun ca + linForm wa) * (constFun cb + linForm wb) =
      linForm wa * linForm wb + (constFun (ca * cb) + ca • linForm wb + cb • linForm wa) := by
    funext x; simp [constFun]; ring
  rw [hexp, altMat_add, altMat_linForm_mul_linForm]
  have haff : constFun (d := d) (ca * cb) + ca • linForm wb + cb • linForm wa ∈ affineSubspace d :=
    Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
      (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
      (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
  rw [altMat_eq_zero_of_affine haff, add_zero]
  exact hasAltRankLe_wedgeMat wa wb

theorem dotProduct_eq_zero_of_mem_colSpace {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hS : IsAltMat S) {v w : Fin d → ZMod 2}
    (hv : v ∈ colSpace S) (hw : S *ᵥ w = 0) :
    dotProduct v w = 0 := by
  refine Submodule.span_induction (p := fun u _ => dotProduct u w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hj := congrFun hw j
    simpa [dotProduct, Matrix.mulVec, hS.2] using hj
  · simp [dotProduct]
  · intro u₁ u₂ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
  · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]

theorem mem_colSpace_of_eq_sum_two_wedges {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    {m a b c : Fin d → ZMod 2}
    (heq : S = wedgeMat m a + wedgeMat b c)
    (h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace S)) :
    m ≠ 0 ∧ m ∈ colSpace S ∧ a ∈ colSpace S := by
  have hle : colSpace S ≤ Submodule.span (ZMod 2) ({m, a, b, c} : Set (Fin d → ZMod 2)) := by
    rw [heq]
    refine (colSpace_add_le _ _).trans (sup_le ?_ ?_)
    · exact (colSpace_wedgeMat_le m a).trans (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto))
    · exact (colSpace_wedgeMat_le b c).trans (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto))
  have h4le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 4 := by
    have hrange : ({m, a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![m, a, b, c] := by
      ext v; simp; tauto
    rw [hrange]; exact finrank_span_range_le_core ![m, a, b, c]
  have hEq : colSpace S = Submodule.span (ZMod 2) ({m, a, b, c} : Set _) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hm0
    have hsub : Submodule.span (ZMod 2) ({m, a, b, c} : Set _) ≤
        Submodule.span (ZMod 2) ({a, b, c} : Set _) := by
      apply Submodule.span_le.mpr
      rintro x (rfl | rfl | rfl | rfl)
      · rw [hm0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have hrange3 : ({a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![a, b, c] := by ext v; simp; tauto
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 3 :=
      (Submodule.finrank_mono hsub).trans (by rw [hrange3]; exact finrank_span_range_le_core ![a, b, c])
    rw [hEq] at h4; omega
  · rw [hEq]; exact Submodule.subset_span (by simp)
  · rw [hEq]; exact Submodule.subset_span (by simp)

/-- **12-Line Discrete-Derivative Divisibility Lemma (Type F Subcase F1):**
If `h ∈ polySubspace d 2` and `z ∈ affineSubspace d` is non-constant with `h * z = 0`, then
`h = (z + 1) * a` for some `a ∈ affineSubspace d`! -/
theorem eq_mul_of_mul_eq_zero_quad {d : ℕ} {h z : F2Fun d}
    (hh : h ∈ polySubspace d 2) (hz : z ∈ affineSubspace d)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hprod : h * z = 0) :
    ∃ a : F2Fun d, a ∈ affineSubspace d ∧ h = (z + 1) * a := by
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm hz
  have hw0 : w ≠ 0 := by
    intro h0
    rcases z2_eq_zero_or_one c with rfl | rfl
    · apply hz0; funext x; simp [h0, constFun, linForm]
    · apply hz1; funext x; simp [h0, constFun, linForm]
  have hexp : ∃ p : Fin d, w p = 1 := by
    by_contra hall; push Not at hall; apply hw0; funext p
    rcases z2_eq_zero_or_one (w p) with h0 | h1
    · exact h0
    · exact absurd h1 (hall p)
  rcases hexp with ⟨p, hp⟩
  let deriv : F2Fun d := fun x => h (Function.update x p false) + h (Function.update x p true)
  have hderiv_aff : deriv ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    refine Submodule.span_induction
      (p := fun u _ => (fun x => u (Function.update x p false) + u (Function.update x p true)) ∈
        polySubspace d 1) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨S, hS, rfl⟩
      by_cases hpS : p ∈ S
      · have heq : (fun x => monomialEvalZ2 S (Function.update x p false) +
            monomialEvalZ2 S (Function.update x p true)) = monomialEvalZ2 (S.erase p) := by
          funext x
          have h0 : monomialEvalZ2 S (Function.update x p false) = 0 := by
            unfold monomialEvalZ2
            exact Finset.prod_eq_zero hpS (by simp [boolToZ2])
          have h1 : monomialEvalZ2 S (Function.update x p true) = monomialEvalZ2 (S.erase p) x := by
            unfold monomialEvalZ2
            rw [← Finset.mul_prod_erase S _ hpS]
            simp only [Function.update_self, boolToZ2, ↓reduceIte, one_mul]
            refine Finset.prod_congr rfl fun k hk => ?_
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [h0, zero_add, h1]
        rw [heq]
        exact monomialEvalZ2_mem_polySubspace (by have := Finset.card_erase_lt_of_mem hpS; omega)
      · have heq : (fun x => monomialEvalZ2 S (Function.update x p false) +
            monomialEvalZ2 S (Function.update x p true)) = 0 := by
          funext x
          have h0 : monomialEvalZ2 S (Function.update x p false) = monomialEvalZ2 S x := by
            unfold monomialEvalZ2
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkp : k ≠ p := fun h => hpS (h ▸ hk)
            simp [Function.update_of_ne hkp]
          have h1 : monomialEvalZ2 S (Function.update x p true) = monomialEvalZ2 S x := by
            unfold monomialEvalZ2
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkp : k ≠ p := fun h => hpS (h ▸ hk)
            simp [Function.update_of_ne hkp]
          rw [h0, h1, z2_add_self]; rfl
        rw [heq]; exact Submodule.zero_mem _
    · change (0 : F2Fun d) ∈ polySubspace d 1; exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      have heq : (fun x => (u + v) (Function.update x p false) + (u + v) (Function.update x p true)) =
          (fun x => u (Function.update x p false) + u (Function.update x p true)) +
          (fun x => v (Function.update x p false) + v (Function.update x p true)) := by
        funext x; simp; ring
      rw [heq]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      have heq : (fun x => (r • u) (Function.update x p false) + (r • u) (Function.update x p true)) =
          r • (fun x => u (Function.update x p false) + u (Function.update x p true)) := by
        funext x; simp [mul_add]
      rw [heq]; exact Submodule.smul_mem _ r hu
  refine ⟨deriv, hderiv_aff, ?_⟩
  let zf : F2Fun d := constFun (d := d) c + linForm w
  funext x
  have hflip : zf (Function.update x p false) + zf (Function.update x p true) = 1 := by
    simp only [zf, Pi.add_apply, constFun, linForm]
    have hsum : (∑ k : Fin d, w k * boolToZ2 (Function.update x p false k)) +
        (∑ k : Fin d, w k * boolToZ2 (Function.update x p true k)) = 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single p]
      · simp [hp, boolToZ2]
      · intro k _ hkp; simp [Function.update_of_ne hkp, z2_add_self]
      · intro h; exact absurd (Finset.mem_univ p) h
    calc c + (∑ k : Fin d, w k * boolToZ2 (Function.update x p false k)) +
          (c + (∑ k : Fin d, w k * boolToZ2 (Function.update x p true k)))
        = (c + c) + ((∑ k : Fin d, w k * boolToZ2 (Function.update x p false k)) +
            (∑ k : Fin d, w k * boolToZ2 (Function.update x p true k))) := by ring
      _ = 1 := by rw [z2_add_self, zero_add, hsum]
  have hprod_x : ∀ y, h y * zf y = 0 := fun y => congrFun hprod y
  rcases z2_eq_zero_or_one (zf x) with hz_x0 | hz_x1
  · have hpx : Function.update x p (x p) = x := Function.update_eq_self p x
    cases hx : x p
    · have h0 : Function.update x p false = x := by rw [← hx, hpx]
      have h1z : zf (Function.update x p true) = 1 := by
        rw [h0, hz_x0, zero_add] at hflip; exact hflip
      have hh1 : h (Function.update x p true) = 0 := by
        have := hprod_x (Function.update x p true); rwa [h1z, mul_one] at this
      change h x = (zf x + 1) * deriv x
      simp only [hz_x0, zero_add, one_mul, deriv, h0, hh1, add_zero]
    · have h1 : Function.update x p true = x := by rw [← hx, hpx]
      have h0z : zf (Function.update x p false) = 1 := by
        rw [h1, hz_x0, add_zero] at hflip; exact hflip
      have hh0 : h (Function.update x p false) = 0 := by
        have := hprod_x (Function.update x p false); rwa [h0z, mul_one] at this
      change h x = (zf x + 1) * deriv x
      simp only [hz_x0, zero_add, one_mul, deriv, h1, hh0]
  · have hhx : h x = 0 := by
      have := hprod_x x; rwa [hz_x1, mul_one] at this
    change h x = (zf x + 1) * deriv x
    simp only [hz_x1, z2_add_self, zero_mul, hhx]

/-! ### 2.3 Universal 15-Line RREF Dual-Annihilator Spanning Lemma -/

/-- **RREF Dual-Annihilator Spanning Lemma:**
Given pivot indices `pivs`, free indices `frees` partitioning `Fin N`, dual RREF vectors `dual`
(one per pivot `p`, with `dual p p = 1` and `dual p p' = 0` for other pivots `p'`), and a submodule
`S ≤ (Fin N → ZMod 2)` containing every reconstructed free generator `gen f`:
EVERY vector `v : Fin N → ZMod 2` annihilated by all `dual` vectors belongs to `S`! -/
theorem mem_submodule_of_rref_dual {N : ℕ}
    (S : Submodule (ZMod 2) (Fin N → ZMod 2))
    (isPiv : Fin N → Bool)
    (dualOfPiv : Fin N → Fin N → ZMod 2)
    (hPivSelf : ∀ p : Fin N, isPiv p = true → dualOfPiv p p = 1)
    (hPivOther : ∀ p q : Fin N, isPiv p = true → isPiv q = true → q ≠ p → dualOfPiv p q = 0)
    (hGenMem : ∀ f : Fin N, isPiv f = false →
      (fun i : Fin N => if isPiv i then dualOfPiv i f else if i = f then 1 else 0) ∈ S)
    {v : Fin N → ZMod 2}
    (hAnn : ∀ p : Fin N, isPiv p = true → dotProduct (dualOfPiv p) v = 0) :
    v ∈ S := by
  let gen : Fin N → Fin N → ZMod 2 := fun f i =>
    if isPiv i then dualOfPiv i f else if i = f then 1 else 0
  have hv_eq : v = ∑ f : Fin N, if isPiv f = false then v f • gen f else 0 := by
    funext i
    simp only [Finset.sum_apply]
    by_cases hi : isPiv i = true
    · have hsum : (∑ f : Fin N, (if isPiv f = false then v f • gen f else 0) i) =
          ∑ f : Fin N, if isPiv f = false then dualOfPiv i f * v f else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp [gen, hi, mul_comm]
      rw [hsum]
      have hann := hAnn i hi
      simp only [dotProduct] at hann
      have hsplit : (∑ f : Fin N, dualOfPiv i f * v f) =
          v i + ∑ f : Fin N, if isPiv f = false then dualOfPiv i f * v f else 0 := by
        have h1 : (∑ f : Fin N, dualOfPiv i f * v f) =
            (∑ f : Fin N, if isPiv f = true then dualOfPiv i f * v f else 0) +
            (∑ f : Fin N, if isPiv f = false then dualOfPiv i f * v f else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          cases isPiv f <;> simp
        rw [h1]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [hi, hPivSelf i hi]
        · intro q _ hqi
          split_ifs with hq
          · rw [hPivOther i q hi hq hqi, zero_mul]
          · rfl
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsplit] at hann
      have hadd := congrArg (· + v i) hann
      rw [zero_add, add_comm (v i), add_assoc, z2_add_self, add_zero] at hadd
      exact hadd.symm
    · have hif : isPiv i = false := Bool.eq_false_iff.mpr hi
      rw [Finset.sum_eq_single i]
      · simp [hif, gen]
      · intro f _ hfi
        split_ifs with hff
        · simp [gen, hif, hfi.symm]
        · rfl
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [hv_eq]
  refine Submodule.sum_mem _ fun f _ => ?_
  split_ifs with hf
  · exact Submodule.smul_mem _ _ (hGenMem f hf)
  · exact Submodule.zero_mem _

/-! ## Section 3: Pure-Kernel Bit-Parallel Tier-1 Certificate Checker & Soundness (`oneSlackSealed_of_tier1Cert`) -/

/-! ### 3.1 Certificate Data Structures & Bit-Parallel Pure-Kernel Primitives -/

/-- Case-1 certificate witness: either a single universal linear functional `lam` vanishing on all
rank-`≤ 4` elements of `A`, or `ch1` (`≤ 16` rank-4 elements outside `Q*` + per-plane `lam_p`). -/
inductive Case1Cert where
  | univ (lam : Nat)
  | ch1 (lam0 : Nat)
        (rk4Out : List (Nat × List Nat × List Nat))
        (ch1Planes : List (Nat × Nat × Nat × List (Nat × Nat)))

/-- Self-contained Tier-1 `universal_qtrap` (`deg4_pure_F = True`) certificate with packed
192-bit alternating basis matrices (`16` bits per row). -/
structure Tier1Cert where
  d : Nat
  r1 : Nat
  basisS : List Nat
  rk2Basis : List (Nat × Nat × Nat)
  hasCommon : Bool
  qprimeBasis : List Nat
  qtrapDual : List Nat
  m4 : List Nat
  m6 : List Nat
  case1 : Case1Cert
  quadsF : List Nat
  typeFWits : List (List Nat)
  quadsL : List Nat
  triples3 : List Nat
  ker0Pivs : List Nat
  ker0Dual : List Nat
  ker0Frees : List Nat
  ker0FCombs : List Nat
  ker0Wits : List Nat
  qpEntries : List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat))
  pairWits : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat)
  allLps : List Nat
  rk4OutTrap : List (Nat × List Nat)

/-- Parity of the low `k` bits of `x`, XOR'd with `acc`. -/
def parityNat : Nat → Nat → Bool → Bool
  | 0, _, acc => acc
  | k + 1, x, acc =>
      if x == 0 then acc
      else parityNat k (x >>> 1) (if x &&& 1 == 1 then !acc else acc)

/-- Periodic block bitmask: `2^k` copies of `B` ones at stride `S`. -/
def blockMask (B S : Nat) : Nat → Nat
  | 0 => (1 <<< B) - 1
  | k + 1 =>
      let m := blockMask B S k
      m ||| (m <<< ((1 <<< k) * S))

/-- `2^r1`-bit truth table whose `x`-th bit (`x < 2^r1`) equals `x.testBit r`. -/
def bitTT (r1 r : Nat) : Nat :=
  (blockMask (1 <<< r) (1 <<< (r + 1)) (r1 - 1 - r)) <<< (1 <<< r)

/-- XOR-fold over `xs` selected by the set bits of `m`, starting from `acc`. -/
def xorList : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | x :: xs, m, acc =>
      if m == 0 then acc
      else xorList xs (m >>> 1) (if m &&& 1 == 1 then acc ^^^ x else acc)

/-- Entry `(a, b)` of a 16-bit-per-row packed alternating matrix `S`. -/
def matBit (S a b : Nat) : Bool := S.testBit ((a <<< 4) + b)

/-- Verify `S` encodes a `d × d` alternating matrix (zero diagonal, symmetric). -/
def isPackedAltMat (d S : Nat) : Bool :=
  (List.range d).all fun i =>
    !matBit S i i &&
    (List.range d).all fun j => matBit S i j == matBit S j i

/-- Helper for `wedgePacked`. -/
def wedgePackedGo (u v : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
      let row := (if u.testBit i then v else 0) ^^^ (if v.testBit i then u else 0)
      wedgePackedGo u v i (acc ||| (row <<< (i <<< 4)))

/-- Packed `d × d` alternating wedge matrix `u ∧ v` (`16` bits per row). -/
def wedgePacked (d u v : Nat) : Nat := wedgePackedGo u v d 0

/-- Packed `4×4` Pfaffian on unpacked 4-bit coordinates `q`. -/
def pf4Packed (S q : Nat) : Bool :=
  let a := q &&& 15; let b := (q >>> 4) &&& 15
  let c := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
  xor (xor (matBit S a b && matBit S c e) (matBit S a c && matBit S b e)) (matBit S a e && matBit S b c)

/-- Packed `deg_4` coefficient of `quadFunOfAlt S1 * quadFunOfAlt S2` at `(a, b, c, e)`. -/
def deg4Packed (S1 S2 a b c e : Nat) : Bool :=
  let ab1 := matBit S1 a b; let ce2 := matBit S2 c e
  let ce1 := matBit S1 c e; let ab2 := matBit S2 a b
  let ac1 := matBit S1 a c; let be2 := matBit S2 b e
  let be1 := matBit S1 b e; let ac2 := matBit S2 a c
  let ae1 := matBit S1 a e; let bc2 := matBit S2 b c
  let bc1 := matBit S1 b c; let ae2 := matBit S2 a e
  xor (xor (xor (ab1 && ce2) (ce1 && ab2)) (xor (ac1 && be2) (be1 && ac2)))
      (xor (ae1 && bc2) (bc1 && ae2))

/-- Helper for `deg2QLMat`. -/
def deg2QLMatGo (maskD S w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | a + 1, acc =>
      let ra := (S >>> (a <<< 4)) &&& maskD
      let row := ra &&& (if w.testBit a then maskD ^^^ w else w)
      deg2QLMatGo maskD S w a (acc ||| (row <<< (a <<< 4)))

/-- Packed `d × d` `deg_2` alternating matrix of `quadFunOfAlt S * linForm w`. -/
def deg2QLMat (d maskD S w : Nat) : Nat := deg2QLMatGo maskD S w d 0

/-- Bit-parallel `c`-vector (`c < d`) of `deg_3(quadFunOfAlt S * linForm w)` at `(a, b, c)`. -/
def row3QL (maskD S w a b : Nat) : Nat :=
  (if matBit S a b then w else 0) ^^^
  (if w.testBit b then (S >>> (a <<< 4)) &&& maskD else 0) ^^^
  (if w.testBit a then (S >>> (b <<< 4)) &&& maskD else 0)

/-- Bit-parallel `c`-vector (`c < d`) of `deg_3(quadFunOfAlt S1 * quadFunOfAlt S2)` at `(a, b, c)`. -/
def row3QQ (maskD S1 S2 a b : Nat) : Nat :=
  let r1a := (S1 >>> (a <<< 4)) &&& maskD; let r1b := (S1 >>> (b <<< 4)) &&& maskD
  let r2a := (S2 >>> (a <<< 4)) &&& maskD; let r2b := (S2 >>> (b <<< 4)) &&& maskD
  (if r1a.testBit b then r2a ^^^ r2b else 0) ^^^
  (if r2a.testBit b then r1a ^^^ r1b else 0) ^^^
  (r1a &&& r2b) ^^^ (r1b &&& r2a)

/-- Bit-parallel `e`-vector (`e < d`) of `deg_4(quadFunOfAlt S1 * quadFunOfAlt S2)` at `(a, b, c, e)`. -/
def row4QQ (maskD S1 S2 a b c : Nat) : Nat :=
  let r1a := (S1 >>> (a <<< 4)) &&& maskD; let r1b := (S1 >>> (b <<< 4)) &&& maskD; let r1c := (S1 >>> (c <<< 4)) &&& maskD
  let r2a := (S2 >>> (a <<< 4)) &&& maskD; let r2b := (S2 >>> (b <<< 4)) &&& maskD; let r2c := (S2 >>> (c <<< 4)) &&& maskD
  (if r1a.testBit b then r2c else 0) ^^^ (if r2a.testBit b then r1c else 0) ^^^
  (if r1a.testBit c then r2b else 0) ^^^ (if r2a.testBit c then r1b else 0) ^^^
  (if r1b.testBit c then r2a else 0) ^^^ (if r2b.testBit c then r1a else 0)

/-- Packed `deg_3` linear functional row on triple `tri = (a, b, c)` for `quadFunOfAlt S * linForm w`. -/
def d3RowPacked (S tri : Nat) : Nat :=
  let a := tri &&& 15; let b := (tri >>> 4) &&& 15; let c := (tri >>> 8) &&& 15
  (if matBit S a b then 1 <<< c else 0) ^^^
  (if matBit S a c then 1 <<< b else 0) ^^^
  (if matBit S b c then 1 <<< a else 0)

def quadValid (d q : Nat) : Bool :=
  (q &&& 15) < d && ((q >>> 4) &&& 15) < d && ((q >>> 8) &&& 15) < d && ((q >>> 12) &&& 15) < d

def quadOrdered (d q : Nat) : Bool :=
  let a := q &&& 15; let b := (q >>> 4) &&& 15; let c := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
  a < b && b < c && c < e && e < d

def hexValid (d q : Nat) : Bool :=
  (q &&& 15) < d && ((q >>> 4) &&& 15) < d && ((q >>> 8) &&& 15) < d &&
  ((q >>> 12) &&& 15) < d && ((q >>> 16) &&& 15) < d && ((q >>> 20) &&& 15) < d

def tripleOrdered (d tri : Nat) : Bool :=
  let a := tri &&& 15; let b := (tri >>> 4) &&& 15; let c := (tri >>> 8) &&& 15
  a < b && b < c && c < d

/-- Exact bitmask-ordered span enumeration (`(spanList bs [0])[idx] = xorList bs idx 0`). -/
def spanList : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc => spanList bs (acc ++ acc.map (· ^^^ b))

def spanTT (basis : List Nat) : Nat :=
  (spanList basis [0]).foldl (fun acc x => acc ||| (1 <<< x)) 0

def zipXor : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^^ y) :: zipXor xs ys

def spanVecs : List (List Nat) → List (List Nat) → List (List Nat)
  | [], acc => acc
  | v :: vs, acc => spanVecs vs (acc ++ acc.map (zipXor v))

def mkEdgeTT (d : Nat) (bP bitTTs : List Nat) : List (List Nat) :=
  let pairs := bP.zip bitTTs
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      let idx := (i <<< 4) + j
      pairs.foldl (fun acc p => if p.1.testBit idx then acc ^^^ p.2 else acc) 0

def pf4TT (eTT : List (List Nat)) (q : Nat) : Nat :=
  let a := q &&& 15; let b := (q >>> 4) &&& 15
  let c := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
  let rA := eTT.getD a []; let rB := eTT.getD b []; let rC := eTT.getD c []
  ((rA.getD b 0 &&& rC.getD e 0) ^^^ (rA.getD c 0 &&& rB.getD e 0)) ^^^ (rA.getD e 0 &&& rB.getD c 0)

def pf6TT (eTT : List (List Nat)) (q : Nat) : Nat :=
  let i0 := q &&& 15; let i1 := (q >>> 4) &&& 15; let i2 := (q >>> 8) &&& 15
  let i3 := (q >>> 12) &&& 15; let i4 := (q >>> 16) &&& 15; let i5 := (q >>> 20) &&& 15
  let r0 := eTT.getD i0 []; let r1 := eTT.getD i1 []; let r2 := eTT.getD i2 []
  let r3 := eTT.getD i3 []; let r4 := eTT.getD i4 []
  let e01 := r0.getD i1 0; let e02 := r0.getD i2 0; let e03 := r0.getD i3 0; let e04 := r0.getD i4 0; let e05 := r0.getD i5 0
  let e12 := r1.getD i2 0; let e13 := r1.getD i3 0; let e14 := r1.getD i4 0; let e15 := r1.getD i5 0
  let e23 := r2.getD i3 0; let e24 := r2.getD i4 0; let e25 := r2.getD i5 0
  let e34 := r3.getD i4 0; let e35 := r3.getD i5 0
  let e45 := r4.getD i5 0
  let p2345 := ((e23 &&& e45) ^^^ (e24 &&& e35)) ^^^ (e25 &&& e34)
  let p1345 := ((e13 &&& e45) ^^^ (e14 &&& e35)) ^^^ (e15 &&& e34)
  let p1245 := ((e12 &&& e45) ^^^ (e14 &&& e25)) ^^^ (e15 &&& e24)
  let p1235 := ((e12 &&& e35) ^^^ (e13 &&& e25)) ^^^ (e15 &&& e23)
  let p1234 := ((e12 &&& e34) ^^^ (e13 &&& e24)) ^^^ (e14 &&& e23)
  ((((e01 &&& p2345) ^^^ (e02 &&& p1345)) ^^^ (e03 &&& p1245)) ^^^ (e04 &&& p1235)) ^^^ (e05 &&& p1234)

/-- Lightweight binary search tree for fast `Nat` set membership in the kernel. -/
inductive NatBST where
  | empty
  | node (v : Nat) (l r : NatBST)

def NatBST.insert (x : Nat) : NatBST → NatBST
  | .empty => .node x .empty .empty
  | .node v l r =>
      if x == v then .node v l r
      else if x < v then .node v (l.insert x) r
      else .node v l (r.insert x)

def NatBST.mem (x : Nat) : NatBST → Bool
  | .empty => false
  | .node v l r =>
      if x == v then true
      else if x < v then l.mem x
      else r.mem x

def NatBST.ofList (xs : List Nat) : NatBST :=
  xs.foldl (fun t x => t.insert x) .empty

/-- Helper for `checkRrefDual`: build disjoint bitmask of indices `< nbits`. -/
def buildDisjointMask (nbits : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | p :: ps, acc =>
      if p >= nbits || acc.testBit p then none
      else buildDisjointMask nbits ps (acc ||| (1 <<< p))

/-- Verify RREF dual-annihilator decomposition of `span(basis) ≤ 𝔽₂^nbits`. -/
def checkRrefDual (nbits : Nat) (basis pivs dual frees fcombs : List Nat) : Bool :=
  if pivs.length != dual.length || frees.length != fcombs.length then false else
  match buildDisjointMask nbits pivs 0, buildDisjointMask nbits frees 0 with
  | some pivMask, some freeMask =>
      let full := (1 <<< nbits) - 1
      if (pivMask ||| freeMask) != full || (pivMask &&& freeMask) != 0 then false else
      let pd := pivs.zip dual
      let okDual := pd.all fun (p, E) => E < (1 <<< nbits) && (E &&& pivMask) == (1 <<< p)
      let okFree := (frees.zip fcombs).all fun (f, comb) =>
        let gen := pd.foldl (fun acc (p, E) => if E.testBit f then acc ||| (1 <<< p) else acc) (1 <<< f)
        gen == xorList basis comb 0
      okDual && okFree
  | _, _ => false

/-- Bit-parallel signature trie for `O(2^k)` Type-L `deg_4` collision verification. -/
inductive SigTrie where
  | empty
  | leaf (planes : List (Nat × Nat))
  | node (z o : SigTrie)

def SigTrie.insert : List Bool → Nat × Nat → SigTrie → SigTrie
  | [], p, .empty => .leaf [p]
  | [], p, .leaf ps => .leaf (p :: ps)
  | [], _, .node z o => .node z o
  | false :: bs, p, .empty => .node (SigTrie.insert bs p .empty) .empty
  | true :: bs, p, .empty => .node .empty (SigTrie.insert bs p .empty)
  | false :: bs, p, .node z o => .node (SigTrie.insert bs p z) o
  | true :: bs, p, .node z o => .node z (SigTrie.insert bs p o)
  | _ :: _, _, .leaf ps => .leaf ps

def SigTrie.lookup : List Bool → SigTrie → List (Nat × Nat)
  | _, .empty => []
  | [], .leaf ps => ps
  | _ :: _, .leaf _ => []
  | [], .node _ _ => []
  | false :: bs, .node z _ => z.lookup bs
  | true :: bs, .node _ o => o.lookup bs

def isValidQstarColl (hasCommon : Bool) (p1 p2 : Nat × Nat) : Bool :=
  if !hasCommon then false else
  let a1 := p1.1; let a2 := p1.2; let a3 := a1 ^^^ a2
  let b1 := p2.1; let b2 := p2.2; let b3 := b1 ^^^ b2
  let inB (x : Nat) : Bool := x == b1 || x == b2 || x == b3
  let checkR1 (r1 r2 : Nat) : Bool :=
    r1 >= 1 && r1 <= 3 && inB r1 &&
    let r3 := if b1 == r1 then b2 else b1
    let r4 := r2 ^^^ r3
    r4 >= 1 && r4 <= 3 && r4 != r1
  checkR1 a1 a2 || checkR1 a2 a1 || checkR1 a3 a1

def checkListPairs (hasCommon : Bool) : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => ps.all (isValidQstarColl hasCommon p) && checkListPairs hasCommon ps

def SigTrie.validQstar (hasCommon : Bool) : SigTrie → Bool
  | .empty => true
  | .leaf ps => checkListPairs hasCommon ps
  | .node z o => z.validQstar hasCommon && o.validQstar hasCommon

def checkMaskHits (kMax x : Nat) (aPlanes : List (Nat × Nat))
    (pairHit : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | n + 1, mask =>
      let y := kMax - (n + 1)
      let okY := if mask &&& 1 == 1 then aPlanes.all fun (a1, a2) => pairHit a1 a2 x y else true
      okY && checkMaskHits kMax x aPlanes pairHit n (mask >>> 1)

def SigTrie.checkHits (kMax allOnesK x : Nat) (qTTs : List Nat)
    (pairHit : Nat → Nat → Nat → Nat → Bool) : SigTrie → Nat → Bool
  | _, 0 => true
  | .empty, _ => true
  | .leaf aPlanes, mask => checkMaskHits kMax x aPlanes pairHit kMax mask
  | .node z o, mask =>
      match qTTs with
      | [] => false
      | qtt :: rest =>
          z.checkHits kMax allOnesK x rest pairHit (mask &&& (allOnesK ^^^ qtt)) &&
          o.checkHits kMax allOnesK x rest pairHit (mask &&& qtt)

def msbNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if x.testBit k then k else msbNat k x

def allPairsGoB (a : Nat) (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f a (a + 1 + k) && allPairsGoB a f k

def allPairsGoA (d : Nat) (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | a + 1 => allPairsGoB a f (d - (a + 1)) && allPairsGoA d f a

def allPairsBound (d : Nat) (f : Nat → Nat → Bool) : Bool := allPairsGoA d f d

def allTriplesGoC (a b : Nat) (f : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | kc + 1 => f a b (b + 1 + kc) && allTriplesGoC a b f kc

def allTriplesGoB (d a : Nat) (f : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | kb + 1 =>
      let b := a + 1 + kb
      allTriplesGoC a b f (d - (b + 1)) && allTriplesGoB d a f kb

def allTriplesGoA (d : Nat) (f : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | a + 1 => allTriplesGoB d a f (d - (a + 1)) && allTriplesGoA d f a

def allTriplesBound (d : Nat) (f : Nat → Nat → Nat → Bool) : Bool := allTriplesGoA d f d

/-- Top-level recursive helpers for `checkTier1Cert` (clean structural induction). -/
def deg4RowBitmask (Ss a b cc e : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | Sr :: rest, bit, acc =>
      deg4RowBitmask Ss a b cc e rest (bit <<< 1) (if deg4Packed Sr Ss a b cc e then acc ||| bit else acc)

def checkTFLoop (qtrapDual : List Nat) : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | rowY :: rs, wy :: ws =>
      wy.length == qtrapDual.length &&
      (qtrapDual.zip wy).all (fun (H, w) => xorList rowY w 0 == H) &&
      checkTFLoop qtrapDual rs ws
  | _, _ => false

def packKer0Row (d tri : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | Sj :: rest, sh, acc => packKer0Row d tri rest (sh + d) (acc ||| (d3RowPacked Sj tri <<< sh))

def mkK0Basis (d : Nat) : List (Nat × Nat × Nat) → Nat → List Nat
  | [], _ => []
  | (_, aj, bj) :: rest, sh => (aj <<< sh) :: (bj <<< sh) :: mkK0Basis d rest (sh + d)

def checkQpLoop (d mDim limD limK maskD shQp : Nat) (ker0Rows triples3 qtP : List Nat)
    (qstarP_diags : List (Nat × Nat)) (allLpsBST : NatBST) :
    List Nat → List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat)) → Bool
  | [], [] => true
  | Sqp :: ss, (uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits) :: es =>
      let combRows := (ker0Rows.zip triples3).map fun (kr, tri) =>
        kr ||| (d3RowPacked Sqp tri <<< shQp)
      let okRref := uBasis.all (· < limD) &&
        checkRrefDual d uBasis uPivs uDual uFrees uFCombs &&
        uDual.length == uWits.length &&
        (uDual.zip uWits).all fun (u, w) => xorList combRows w 0 == (u <<< shQp)
      let okRed := (spanList uBasis [0]).tail!.all fun lp =>
        if lp == 0 then true else
        allLpsBST.mem lp &&
        match redWits.find? (fun rw => rw.1 == lp) with
        | none => false
        | some (_, qtRed, wRed, mRed) =>
            qtRed < limK && wRed < limD && mRed.length == mDim && mRed.all (· < limD) &&
            let Sqt := xorList qtP qtRed 0
            let mPairs := (qstarP_diags.zip mRed).filter (fun (_, mj) => mj != 0)
            let okDeg3 := allPairsBound d fun a b =>
              let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b)
                          (row3QL maskD Sqp lp a b)
              (w3 >>> (b + 1)) == 0
            let d2Init := deg2QLMat d maskD Sqp lp ^^^ Sqt ^^^ wedgePacked d lp wRed
            let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
              acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) d2Init
            okDeg3 && d2Tot == 0
      okRref && okRed && checkQpLoop d mDim limD limK maskD shQp ker0Rows triples3 qtP qstarP_diags allLpsBST ss es
  | _, _ => false

def buildTrieAGoA2 (hasCommon : Bool) (limM a1 : Nat) (qTTs : List Nat) : Nat → Nat → SigTrie → Option SigTrie
  | 0, _, tCur => some tCur
  | fuel + 1, a2, tCur =>
      if a2 >= limM then some tCur
      else if a2 < (a1 ^^^ a2) then
        let bits := qTTs.map (fun qtt => qtt.testBit a2)
        if bits.all (· == false) then
          if hasCommon && a1 == 1 && a2 == 2 then
            buildTrieAGoA2 hasCommon limM a1 qTTs fuel (a2 + 1) tCur
          else none
        else buildTrieAGoA2 hasCommon limM a1 qTTs fuel (a2 + 1) (tCur.insert bits (a1, a2))
      else buildTrieAGoA2 hasCommon limM a1 qTTs fuel (a2 + 1) tCur

def buildTrieA (hasCommon : Bool) (limM : Nat) : Nat → List (List Nat) → SigTrie → Option SigTrie
  | _, [], t => some t
  | a1, qTTs :: rest, t =>
      if a1 == 0 then buildTrieA hasCommon limM 1 rest t
      else if a1 >= limM then some t
      else
        match buildTrieAGoA2 hasCommon limM a1 qTTs limM (a1 + 1) t with
        | none => none
        | some t' => buildTrieA hasCommon limM (a1 + 1) rest t'

def scanTrieX (kDim limK allOnesK maskOutQstar : Nat) (trieA : SigTrie)
    (pairHit : Nat → Nat → Nat → Nat → Bool) : Nat → List (List Nat) → Bool
  | _, [] => true
  | x, qTTs :: rest =>
      if x == 0 then scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 1 rest
      else
        let maskX := (allOnesK ^^^ ((1 <<< (x + 1)) - 1)) &&&
                     (allOnesK ^^^ bitTT kDim (msbNat kDim x)) &&&
                     maskOutQstar
        trieA.checkHits limK allOnesK x qTTs pairHit maskX &&
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit (x + 1) rest

/-- **Master Pure-Kernel Tier-1 Certificate Checker (`checkTier1Cert`):**
Verifies all 10 algebraic conditions required to prove `OneSlackSealed (certAmbientSubspace c)`. -/
def checkTier1Cert (c : Tier1Cert) : Bool :=
  let d := c.d; let r1 := c.r1
  if !(0 < d && d <= 12 && 0 < r1 && r1 <= 12 && c.basisS.length == r1) then false else
  let bP := c.basisS
  if !(bP.all (isPackedAltMat d)) then false else
  let limR1 := 1 <<< r1
  let limD := 1 <<< d
  let maskD := limD - 1
  let allOnes := (1 <<< limR1) - 1
  let bitTTs := (List.range r1).map (bitTT r1)
  let eTT := mkEdgeTT d bP bitTTs
  -- 1. Injectivity
  let injTT := eTT.foldl (fun acc row => row.foldl (· ||| ·) acc) 0
  if injTT != allOnes - 1 then false else
  -- 2. rk2Basis & m4
  let rk2Masks := c.rk2Basis.map (·.1)
  let mDim := rk2Masks.length
  let limM := 1 <<< mDim
  let qstarP := rk2Masks.map (fun m => xorList bP m 0)
  let qstarDiags := c.rk2Basis.map fun (_, aj, bj) => aj &&& bj
  let okRk2 := (c.rk2Basis.zip qstarP).all fun ((cj, aj, bj), Sj) =>
    cj < limR1 && aj < limD && bj < limD && Sj == wedgePacked d aj bj
  let okCommon := !c.hasCommon || match c.rk2Basis with
    | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
    | _ => false
  let qstarTT := spanTT rk2Masks
  let covM4 := c.m4.foldl (fun acc q => acc ||| pf4TT eTT q) 0
  let okM4 := c.m4.all (quadValid d) && ((covM4 ||| qstarTT) == allOnes)
  if !(okRk2 && okCommon && okM4) then false else
  -- 3. qtrap
  let qtMasks := rk2Masks ++ c.qprimeBasis
  let kDim := qtMasks.length
  let limK := 1 <<< kDim
  let qprimeP := c.qprimeBasis.map (fun m => xorList bP m 0)
  let qtP := qstarP ++ qprimeP
  let qtrapTT := spanTT qtMasks
  let dualKerTT := c.qtrapDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes
  let okQtrap :=
    c.qprimeBasis.all (· < limR1) &&
    !c.qtrapDual.isEmpty &&
    c.qtrapDual.all (· < limR1) &&
    qtrapTT == dualKerTT &&
    qtrapTT < allOnes &&
    (spanList qtMasks [0]).tail!.all (· != 0)
  if !okQtrap then false else
  -- 4. m6 & Case 1
  let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
  if !(c.m6.all (hexValid d)) then false else
  let okCase1 := match c.case1 with
    | .univ lam =>
        0 < lam && lam < limR1 &&
        rk2Masks.all (fun b => !parityNat r1 (lam &&& b) false) &&
        ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
    | .ch1 lam0 rk4Out ch1Planes =>
        let rk4TT := rk4Out.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
        let rk4Packed := rk4Out.map fun e => (e.1, xorList bP e.1 0)
        let lookupSm (m : Nat) : Nat :=
          match rk4Packed.find? (fun p => p.1 == m) with
          | some p => p.2
          | none => 0
        let wedgeBST := NatBST.ofList (ch1Planes.map fun (u, v, _, _) => wedgePacked d u v)
        let okRk4 := rk4Out.all fun (m, b4, colMasks) =>
          let Sm := lookupSm m
          m < limR1 && b4.length == 4 && b4.all (· < limD) && colMasks.length == d &&
          ((List.range d).zip colMasks).all (fun (j, cm) => ((Sm >>> (j <<< 4)) &&& maskD) == xorList b4 cm 0) &&
          let sp := (spanList b4 [0]).tail!
          sp.all fun x => sp.all fun y =>
            !(x < y && y < (x ^^^ y)) || wedgeBST.mem (wedgePacked d x y)
        let okPlanes := ch1Planes.all fun (u, v, lamp, kl) =>
          let Sg := wedgePacked d u v
          u < limD && v < limD && 0 < lamp && lamp < limR1 &&
          rk2Masks.all (fun b => !parityNat r1 (lamp &&& b) false) &&
          rk4Out.all fun (m, _, _) =>
            !parityNat r1 (lamp &&& m) false ||
            kl.any fun (m', q) => m' == m && quadValid d q && pf4Packed (lookupSm m ^^^ Sg) q
        0 < lam0 && lam0 < limR1 &&
        rk2Masks.all (fun b => !parityNat r1 (lam0 &&& b) false) &&
        ((covM6 ||| qstarTT ||| rk4TT) == allOnes) && okRk4 && okPlanes
  if !okCase1 then false else
  -- 5. Type F
  let okTFQuads := c.quadsF.all (quadOrdered d)
  let tFBasis : List (List Nat) := qtP.map fun Ss =>
    c.quadsF.map fun q =>
      let a := q &&& 15; let b := (q >>> 4) &&& 15
      let cc := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
      deg4RowBitmask Ss a b cc e bP 1 0
  let zeroRowF := c.quadsF.map (fun _ => 0)
  let allRowsF := (spanVecs tFBasis [zeroRowF]).tail!
  if !(okTFQuads && checkTFLoop c.qtrapDual allRowsF c.typeFWits) then false else
  -- 6. Type L ker0
  if !(c.triples3.all (tripleOrdered d)) then false else
  let ker0Rows : List Nat := c.triples3.map fun tri => packKer0Row d tri qstarP 0 0
  let k0BasisBase := mkK0Basis d c.rk2Basis 0
  let k0Basis := if c.hasCommon then
      match c.rk2Basis with
      | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< d)]
      | _ => k0BasisBase
    else k0BasisBase
  let okKer0 :=
    checkRrefDual (mDim * d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
    c.ker0Dual.length == c.ker0Wits.length &&
    (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E
  if !okKer0 then false else
  -- 7. allLps & qpEntries
  let allLpsBST := NatBST.ofList c.allLps
  let okAllLps :=
    c.allLps.all (fun lp => 0 < lp && lp < limD) &&
    c.rk2Basis.all (fun (_, aj, bj) =>
      (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
      ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
    (!c.hasCommon || match c.rk2Basis with
      | (_, a0, b0) :: (_, _, b1) :: _ =>
          (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
      | _ => false)
  if !okAllLps then false else
  let allQp := (spanList qprimeP [0]).tail!
  let shQp := mDim * d
  let qstarP_diags := qstarP.zip qstarDiags
  if !checkQpLoop d mDim limD limK maskD shQp ker0Rows c.triples3 qtP qstarP_diags allLpsBST allQp c.qpEntries then false else
  -- 8. Type L sig4 SigTrie
  if !(c.quadsL.all (quadOrdered d)) then false else
  let bitTTsK := (List.range kDim).map (bitTT kDim)
  let allOnesK := (1 <<< limK) - 1
  let basisQTT : List (List Nat) := qtP.map fun Ss =>
    c.quadsL.map fun q =>
      let a := q &&& 15; let b := (q >>> 4) &&& 15
      let cc := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
      xorList bitTTsK (deg4RowBitmask Ss a b cc e qtP 1 0) 0
  let zeroQTT := c.quadsL.map (fun _ => 0)
  let allQTT := spanVecs basisQTT [zeroQTT]
  let zeroBits := c.quadsL.map (fun _ => false)
  let okP7 := match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
    | none => false
    | some trieA =>
        if !trieA.validQstar c.hasCommon then false else
        let pairHit (a1 a2 x y : Nat) : Bool :=
          c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
            pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
        let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT
  if !okP7 then false else
  -- 9. pairWits bit-parallel deg4, deg3, deg2
  let maskM := limM - 1
  let okPairWits := c.pairWits.all fun (a1, a2, b1, b2, r1p, r2p, qtc, Ms) =>
    let inB (z : Nat) : Bool := z == b1 || z == b2 || z == (b1 ^^^ b2)
    a1 < limM && a2 < limM &&
    0 < r1p && r1p < limM && limM <= r2p && r2p < limK &&
    r1p != r2p && inB r1p && inB r2p &&
    qtc < limK && Ms.length == mDim && Ms.all (· < limD) &&
    let SA1 := xorList qtP a1 0; let dA1 := xorList qstarDiags (a1 &&& maskM) 0
    let SA2 := xorList qtP a2 0; let dA2 := xorList qstarDiags (a2 &&& maskM) 0
    let SR1 := xorList qtP r1p 0; let dR1 := xorList qstarDiags (r1p &&& maskM) 0
    let SR2 := xorList qtP r2p 0; let dR2 := xorList qstarDiags (r2p &&& maskM) 0
    let Sqt := xorList qtP qtc 0
    let mPairs := (qstarP_diags.zip Ms).filter (fun (_, mj) => mj != 0)
    let hasA := a1 != 0
    let okDeg4 := allTriplesBound d fun a b cc =>
      let wR := row4QQ maskD SR1 SR2 a b cc
      let wA := if hasA then row4QQ maskD SA1 SA2 a b cc else 0
      ((wR ^^^ wA) >>> (cc + 1)) == 0
    let okDeg3 := allPairsBound d fun a b =>
      let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
      let wA := if hasA then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
      (w3 >>> (b + 1)) == 0
    let d2R := (SR1 &&& SR2) ^^^ deg2QLMat d maskD SR1 dR2 ^^^ deg2QLMat d maskD SR2 dR1 ^^^ wedgePacked d dR1 dR2
    let d2A := if hasA then (SA1 &&& SA2) ^^^ deg2QLMat d maskD SA1 dA2 ^^^ deg2QLMat d maskD SA2 dA1 ^^^ wedgePacked d dA1 dA2 else 0
    let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
      acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) (d2R ^^^ d2A ^^^ Sqt)
    okDeg4 && okDeg3 && d2Tot == 0
  if !okPairWits then false else
  -- 10. L4 rk4OutTrap
  let rk4OutTrapTT := c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
  if (covM6 ||| qtrapTT ||| rk4OutTrapTT) != allOnes then false else
  c.rk4OutTrap.all fun (m, ws) =>
    let Sm := xorList bP m 0
    m < limR1 && ws.length == c.allLps.length &&
    (c.allLps.zip ws).all fun (lp, w) =>
      w < limD &&
      parityNat d (lp &&& w) false &&
      (List.range d).all fun i =>
        !parityNat d (((Sm >>> (i <<< 4)) &&& maskD) &&& w) false

/-! ### 3.2 Bit-Level Bridge Lemmas (`Nat` Bitmasks ↔ `ZMod 2` Vectors & Alternating Matrices) -/

/-- Interpret the low `d` bits of a `Nat` as a vector in `Fin d → ZMod 2`. -/
def natToVec (d : ℕ) (m : ℕ) : Fin d → ZMod 2 :=
  fun i => if m.testBit i.val then 1 else 0

/-- Interpret a 16-bit-per-row packed `Nat` as a `d × d` matrix over `ZMod 2`. -/
def natToAltMat (d : ℕ) (S : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => if matBit S i.val j.val then 1 else 0

/-- Encode a `ZMod 2` vector `v : Fin d → ZMod 2` back into a `Nat < 2^d`. -/
def vecToNat {d : ℕ} (v : Fin d → ZMod 2) : ℕ :=
  (List.finRange d).foldl (fun acc i => if v i = 1 then acc ||| (1 <<< i.val) else acc) 0

/-- The quadratic ambient subspace spanned by `affineSubspace c.d` and `c.basisS`. -/
def certAmbientSubspace (c : Tier1Cert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔
    Submodule.span (ZMod 2) (Set.range fun r : Fin c.basisS.length =>
      quadFunOfAlt (natToAltMat c.d (c.basisS[r.val]'r.isLt)))

theorem ite_z2_xor (p q : Bool) :
    (if xor p q then (1 : ZMod 2) else 0) =
    (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) := by
  cases p <;> cases q <;> decide

theorem ite_z2_and (p q : Bool) :
    (if (p && q) then (1 : ZMod 2) else 0) =
    (if p then (1 : ZMod 2) else 0) * (if q then (1 : ZMod 2) else 0) := by
  cases p <;> cases q <;> decide

private theorem ite_z2_eq_zero_iff (p : Bool) :
    ((if p then (1 : ZMod 2) else 0) = 0) ↔ p = false := by
  cases p <;> decide

private theorem ite_z2_eq_one_iff (p : Bool) :
    ((if p then (1 : ZMod 2) else 0) = 1) ↔ p = true := by
  cases p <;> decide

theorem natToVec_zero (d : ℕ) : natToVec d 0 = 0 := by
  funext i; simp [natToVec]

theorem natToVec_xor (d u v : ℕ) :
    natToVec d (u ^^^ v) = natToVec d u + natToVec d v := by
  funext i
  simp only [natToVec, Pi.add_apply, Nat.testBit_xor]
  exact ite_z2_xor _ _

theorem natToVec_and (d u v : ℕ) :
    natToVec d (u &&& v) = hadamardVec (natToVec d u) (natToVec d v) := by
  funext i
  simp only [natToVec, hadamardVec, Nat.testBit_and]
  exact ite_z2_and _ _

theorem natToVec_vecToNat {d : ℕ} (v : Fin d → ZMod 2) :
    natToVec d (vecToNat v) = v := by
  have hfold : ∀ (l : List (Fin d)) (acc : ℕ) (k : ℕ),
      (l.foldl (fun a i => if v i = 1 then a ||| (1 <<< i.val) else a) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ i ∈ l, i.val = k ∧ v i = 1 := by
    intro l
    induction l with
    | nil => intro acc k; simp
    | cons a tl ih =>
        intro acc k
        simp only [List.foldl_cons, ih, List.mem_cons]
        split_ifs with hva
        · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, decide_eq_true_eq]
          constructor
          · rintro ((h | hka) | ⟨i, hi, hik, hvi⟩)
            · exact Or.inl h
            · exact Or.inr ⟨a, Or.inl rfl, hka, hva⟩
            · exact Or.inr ⟨i, Or.inr hi, hik, hvi⟩
          · rintro (h | ⟨i, rfl | hi, hik, hvi⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr hik)
            · exact Or.inr ⟨i, hi, hik, hvi⟩
        · constructor
          · rintro (h | ⟨i, hi, hik, hvi⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i, Or.inr hi, hik, hvi⟩
          · rintro (h | ⟨i, rfl | hi, hik, hvi⟩)
            · exact Or.inl h
            · exact absurd hvi hva
            · exact Or.inr ⟨i, hi, hik, hvi⟩
  funext i
  have hiff := hfold (List.finRange d) 0 i.val
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and] at hiff
  simp only [natToVec, vecToNat]
  rcases z2_eq_zero_or_one (v i) with h0 | h1
  · have hf : (List.foldl (fun acc j => if v j = 1 then acc ||| 1 <<< j.val else acc) 0 (List.finRange d)).testBit i.val = false := by
      cases hb : (List.foldl (fun acc j => if v j = 1 then acc ||| 1 <<< j.val else acc) 0 (List.finRange d)).testBit i.val
      · rfl
      · obtain ⟨j, hji, hvj⟩ := hiff.mp hb
        have : j = i := Fin.ext hji
        rw [this, h0] at hvj; exact absurd hvj (by decide)
    simp [hf, h0]
  · have ht : (List.foldl (fun acc j => if v j = 1 then acc ||| 1 <<< j.val else acc) 0 (List.finRange d)).testBit i.val = true :=
      hiff.mpr ⟨i, rfl, h1⟩
    simp [ht, h1]

theorem vecToNat_lt {d : ℕ} (v : Fin d → ZMod 2) : vecToNat v < 2 ^ d := by
  have hfold : ∀ (l : List (Fin d)) (acc : ℕ), acc < 2 ^ d →
      l.foldl (fun a i => if v i = 1 then a ||| (1 <<< i.val) else a) acc < 2 ^ d := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · refine Nat.or_lt_two_pow h ?_
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) a.isLt
        · exact h
  exact hfold (List.finRange d) 0 (Nat.two_pow_pos d)

theorem natToVec_inj {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d)
    (heq : natToVec d u = natToVec d v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · have h := congrFun heq ⟨k, hk⟩
    simp only [natToVec] at h
    cases hu' : u.testBit k <;> cases hv' : v.testBit k <;> simp [hu', hv'] at h ⊢
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem natToAltMat_zero (d : ℕ) : natToAltMat d 0 = 0 := by
  ext i j; simp [natToAltMat, matBit]

theorem natToAltMat_xor (d S₁ S₂ : ℕ) :
    natToAltMat d (S₁ ^^^ S₂) = natToAltMat d S₁ + natToAltMat d S₂ := by
  ext i j
  simp only [natToAltMat, matBit, Matrix.of_apply, Matrix.add_apply, Nat.testBit_xor]
  exact ite_z2_xor _ _

theorem isAltMat_of_isPackedAltMat {d S : ℕ} (h : isPackedAltMat d S = true) :
    IsAltMat (natToAltMat d S) := by
  simp only [isPackedAltMat, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  constructor
  · intro i
    have hi := (h i.val i.isLt).1
    simp [natToAltMat, hi]
  · intro i j
    have hij := (h i.val i.isLt).2 j.val j.isLt
    simp [natToAltMat, hij]

theorem xorList_acc (xs : List Nat) (m acc : Nat) :
    xorList xs m acc = acc ^^^ xorList xs m 0 := by
  induction xs generalizing m acc with
  | nil => simp [xorList]
  | cons x xs ih =>
      unfold xorList
      by_cases hm : m = 0
      · simp [hm]
      · simp only [beq_iff_eq, hm, ↓reduceIte]
        rw [ih (m >>> 1), ih (m >>> 1) (if m &&& 1 = 1 then 0 ^^^ x else 0)]
        split_ifs
        · simp [Nat.zero_xor, Nat.xor_assoc]
        · simp

theorem xorList_testBit_z2 (xs : List Nat) (m acc k : Nat) :
    (if (xorList xs m acc).testBit k then (1 : ZMod 2) else 0) =
    (if acc.testBit k then (1 : ZMod 2) else 0) +
    ∑ i : Fin xs.length, (if m.testBit i.val then (1 : ZMod 2) else 0) *
      (if (xs[i.val]'i.isLt).testBit k then (1 : ZMod 2) else 0) := by
  induction xs generalizing m acc with
  | nil => simp only [xorList, List.length_nil, Fin.sum_univ_zero, add_zero]
           rfl
  | cons x xs ih =>
      unfold xorList
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [beq_iff_eq, hm, ↓reduceIte]
        rw [ih]
        have hsum_cons : (∑ i : Fin (x :: xs).length,
            (if m.testBit i.val then (1 : ZMod 2) else 0) *
            (if ((x :: xs)[i.val]'i.isLt).testBit k then (1 : ZMod 2) else 0)) =
            (if m.testBit 0 then (1 : ZMod 2) else 0) * (if x.testBit k then (1 : ZMod 2) else 0) +
            ∑ i : Fin xs.length, (if m.testBit (i.val + 1) then (1 : ZMod 2) else 0) *
              (if (xs[i.val]'i.isLt).testBit k then (1 : ZMod 2) else 0) :=
          Fin.sum_univ_succ (n := xs.length) _
        rw [hsum_cons]
        have hm0 : (m &&& 1 = 1) ↔ m.testBit 0 = true := by
          rw [Nat.testBit_zero, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one m with hmod0 | hmod1
          · simp [hmod0]
          · simp [hmod1]
        have hsh : ∀ i : Fin xs.length, (m >>> 1).testBit i.val = m.testBit (i.val + 1) := by
          intro i; rw [Nat.testBit_shiftRight, add_comm]
        simp only [hsh]
        by_cases h0 : m.testBit 0 = true
        · have h0' : m &&& 1 = 1 := hm0.mpr h0
          simp only [h0, h0', ↓reduceIte, one_mul, Nat.testBit_xor]
          rw [ite_z2_xor, add_assoc]
        · have h0f : m.testBit 0 = false := Bool.eq_false_iff.mpr h0
          have h0' : ¬ m &&& 1 = 1 := fun h => h0 (hm0.mp h)
          simp only [h0f, h0', Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]

theorem xorList_xor (xs : List Nat) (m₁ m₂ : Nat) :
    xorList xs (m₁ ^^^ m₂) 0 = xorList xs m₁ 0 ^^^ xorList xs m₂ 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := xorList_testBit_z2 xs (m₁ ^^^ m₂) 0 k
  have h2 := xorList_testBit_z2 xs m₁ 0 k
  have h3 := xorList_testBit_z2 xs m₂ 0 k
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h1 h2 h3
  have hsum : (if (xorList xs (m₁ ^^^ m₂) 0).testBit k then (1 : ZMod 2) else 0) =
      (if (xorList xs m₁ 0 ^^^ xorList xs m₂ 0).testBit k then (1 : ZMod 2) else 0) := by
    rw [h1, Nat.testBit_xor, ite_z2_xor, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_xor, ite_z2_xor, add_mul]
  cases a : (xorList xs (m₁ ^^^ m₂) 0).testBit k <;>
    cases b : (xorList xs m₁ 0 ^^^ xorList xs m₂ 0).testBit k <;>
    simp [a, b] at hsum ⊢

theorem natToVec_xorList (d : ℕ) (xs : List Nat) (m : Nat) :
    natToVec d (xorList xs m 0) =
    ∑ i : Fin xs.length, (if m.testBit i.val then (1 : ZMod 2) else 0) • natToVec d (xs[i.val]'i.isLt) := by
  funext k
  simp only [natToVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h := xorList_testBit_z2 xs m 0 k.val
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h
  exact h

theorem natToAltMat_xorList (d : ℕ) (xs : List Nat) (m : Nat) :
    natToAltMat d (xorList xs m 0) =
    ∑ i : Fin xs.length, (if m.testBit i.val then (1 : ZMod 2) else 0) • natToAltMat d (xs[i.val]'i.isLt) := by
  ext a b
  simp only [natToAltMat, matBit, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h := xorList_testBit_z2 xs m 0 ((a.val <<< 4) + b.val)
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h
  exact h

theorem isAltMat_xorList {d : ℕ} {xs : List Nat}
    (hxs : ∀ S ∈ xs, IsAltMat (natToAltMat d S)) (m : Nat) :
    IsAltMat (natToAltMat d (xorList xs m 0)) := by
  rw [natToAltMat_xorList]
  constructor
  · intro i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [(hxs _ (List.getElem_mem r.isLt)).1 i, mul_zero]
  · intro i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(hxs _ (List.getElem_mem r.isLt)).2 i j]

theorem parityNat_z2 : ∀ (k x : ℕ) (acc : Bool),
    (if parityNat k x acc then (1 : ZMod 2) else 0) =
    (if acc then (1 : ZMod 2) else 0) +
    ∑ i : Fin k, (if x.testBit i.val then (1 : ZMod 2) else 0)
  | 0, _, acc => by simp only [parityNat, Fin.sum_univ_zero, add_zero]; rfl
  | k + 1, x, acc => by
      unfold parityNat
      by_cases hx : x = 0
      · subst hx; simp
      · simp only [beq_iff_eq, hx, ↓reduceIte]
        rw [parityNat_z2 k]
        conv_rhs => rw [Fin.sum_univ_succ]
        have hx0 : (x &&& 1 = 1) ↔ x.testBit 0 = true := by
          rw [Nat.testBit_zero, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one x with hmod0 | hmod1
          · simp [hmod0]
          · simp [hmod1]
        have hsh : ∀ i : Fin k, (x >>> 1).testBit i.val = x.testBit (i.val + 1) := by
          intro i; rw [Nat.testBit_shiftRight, add_comm]
        simp only [hsh, Fin.val_zero, Fin.val_succ]
        by_cases h0 : x.testBit 0 = true
        · have h0' : x &&& 1 = 1 := hx0.mpr h0
          simp only [h0, h0', ↓reduceIte]
          cases acc
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [← add_assoc, z2_add_self, zero_add]
        · have h0f : x.testBit 0 = false := Bool.eq_false_iff.mpr h0
          have h0' : ¬ x &&& 1 = 1 := fun h => h0 (hx0.mp h)
          simp only [h0f, h0', Bool.false_eq_true, ↓reduceIte, zero_add]

theorem parityNat_and_eq_dotProduct (d u v : ℕ) :
    (if parityNat d (u &&& v) false then (1 : ZMod 2) else 0) =
    dotProduct (natToVec d u) (natToVec d v) := by
  rw [parityNat_z2]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, dotProduct, natToVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_and, ite_z2_and]

theorem blockMask_testBit (B S : ℕ) (hB : B ≤ S) (hS : 0 < S) :
    ∀ k x, (blockMask B S k).testBit x = decide (x < (1 <<< k) * S ∧ x % S < B)
  | 0, x => by
      simp only [blockMask, Nat.shiftLeft_eq, Nat.pow_zero, one_mul]
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hx : x < S
      · rw [Nat.mod_eq_of_lt hx]
        cases hlt : decide (x < B) <;> simp at hlt ⊢ <;> omega
      · have hnot : ¬ x < B := by omega
        simp [hx, hnot]
  | k + 1, x => by
      simp only [blockMask, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [blockMask_testBit B S hB hS k x]
      set L := (1 <<< k) * S with hL_def
      have hL2 : (1 <<< (k + 1)) * S = L + L := by
        simp only [hL_def, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; ring
      by_cases hx1 : x < L
      · have hnot : ¬ L ≤ x := by omega
        have hx2 : x < (1 <<< (k + 1)) * S := by omega
        simp [hx1, hnot, hx2]
      · have hle : L ≤ x := by omega
        rw [blockMask_testBit B S hB hS k (x - L)]
        have hmod : (x - L) % S = x % S := by
          have hdvd : S ∣ L := ⟨1 <<< k, by rw [hL_def, mul_comm]⟩
          rcases hdvd with ⟨q, hq⟩
          have hsub : x = (x - L) + S * q := by omega
          conv_rhs => rw [hsub]
          rw [Nat.add_mul_mod_self_left]
        have hlt_iff : (x - L < L) ↔ (x < (1 <<< (k + 1)) * S) := by omega
        simp only [hx1, hle, hmod, ← hL_def, hlt_iff, false_and, decide_false, Bool.false_or, decide_true, Bool.true_and]

theorem bitTT_testBit {r1 r x : ℕ} (hr : r < r1) (hx : x < 2 ^ r1) :
    (bitTT r1 r).testBit x = x.testBit r := by
  unfold bitTT
  rw [Nat.testBit_shiftLeft]
  have hB : 1 <<< r ≤ 1 <<< (r + 1) := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hS : 0 < 1 <<< (r + 1) := by simp [Nat.shiftLeft_eq]
  rw [blockMask_testBit _ _ hB hS]
  have hL : (1 <<< (r1 - 1 - r)) * (1 <<< (r + 1)) = 2 ^ r1 := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add]
    congr 1; omega
  rw [hL]
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have htb : x.testBit r = decide (2 ^ r ≤ x % 2 ^ (r + 1)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by ring
    have hdiv_mod : (x / 2 ^ r) % 2 = (x % (2 ^ r * 2)) / 2 ^ r := by
      have h1 := Nat.div_add_mod x (2 ^ r * 2)
      have h2 : x / 2 ^ r = (x / (2 ^ r * 2)) * 2 + (x % (2 ^ r * 2)) / 2 ^ r := by
        have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
        have h3 : x = 2 ^ r * (x / (2 ^ r * 2) * 2) + x % (2 ^ r * 2) := by
          have : (2 ^ r * 2) * (x / (2 ^ r * 2)) = 2 ^ r * (x / (2 ^ r * 2) * 2) := by ring
          omega
        conv_lhs => rw [h3]
        rw [Nat.mul_add_div hpos]
      rw [h2, mul_comm _ 2, Nat.mul_add_mod]
      have hlt2 : (x % (2 ^ r * 2)) / 2 ^ r < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)]
        rw [mul_comm]; exact Nat.mod_lt x (by positivity)
      exact Nat.mod_eq_of_lt hlt2
    rw [hpow, hdiv_mod]
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hlt2 : x % (2 ^ r * 2) < 2 ^ r * 2 := Nat.mod_lt x (by positivity)
    set m := x % (2 ^ r * 2)
    by_cases hge : 2 ^ r ≤ m
    · have hd1 : m / 2 ^ r = 1 := by
        have hlt_d : m / 2 ^ r < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hlt2)
        have hge_d : 1 ≤ m / 2 ^ r := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
        omega
      simp [hge, hd1]
    · have hd0 : m / 2 ^ r = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hd0]
  rw [htb]
  by_cases hxr : 2 ^ r ≤ x
  · have hlt : x - 2 ^ r < 2 ^ r1 := by omega
    simp only [hxr, hlt, true_and, decide_true, Bool.true_and]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hmod_lt : x % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hsub_mod : (x - 2 ^ r) % 2 ^ (r + 1) =
        if 2 ^ r ≤ x % 2 ^ (r + 1) then x % 2 ^ (r + 1) - 2 ^ r else x % 2 ^ (r + 1) + 2 ^ r := by
      have h1 := Nat.div_add_mod x (2 ^ (r + 1))
      split_ifs with hge
      · have h2 : x - 2 ^ r = (x % 2 ^ (r + 1) - 2 ^ r) + 2 ^ (r + 1) * (x / 2 ^ (r + 1)) := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have hq : 1 ≤ x / 2 ^ (r + 1) := by
          cases hqv : x / 2 ^ (r + 1) with
          | zero => rw [hqv, mul_zero, zero_add] at h1; omega
          | succ _ => omega
        have h2 : x - 2 ^ r = (x % 2 ^ (r + 1) + 2 ^ r) + 2 ^ (r + 1) * (x / 2 ^ (r + 1) - 1) := by
          have : 2 ^ (r + 1) * (x / 2 ^ (r + 1)) = 2 ^ (r + 1) * (x / 2 ^ (r + 1) - 1) + 2 ^ (r + 1) := by
            have := Nat.sub_add_cancel hq
            conv_lhs => rw [← this, Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub_mod]
    split_ifs with hge <;> simp <;> omega
  · have hlt : x < 2 ^ (r + 1) := by
      have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt]
    simp [hxr]

theorem xorList_bitTTs_testBit {r1 H x : ℕ} (hx : x < 2 ^ r1) :
    (xorList ((List.range r1).map (bitTT r1)) H 0).testBit x =
    parityNat r1 (H &&& x) false := by
  have hz : (if (xorList ((List.range r1).map (bitTT r1)) H 0).testBit x then (1 : ZMod 2) else 0) =
      (if parityNat r1 (H &&& x) false then (1 : ZMod 2) else 0) := by
    rw [xorList_testBit_z2, parityNat_z2]
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hlen : ((List.range r1).map (bitTT r1)).length = r1 := by simp
    rw [← Equiv.sum_comp (finCongr hlen).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_map, List.getElem_range]
    rw [bitTT_testBit i.isLt hx, Nat.testBit_and, ite_z2_and]; rfl
  cases a : (xorList ((List.range r1).map (bitTT r1)) H 0).testBit x <;>
    cases b : parityNat r1 (H &&& x) false <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem mkEdgeTT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1)
    {i j x : ℕ} (hi : i < d) (hj : j < d) (hx : x < 2 ^ r1) :
    (((mkEdgeTT d bP ((List.range r1).map (bitTT r1))).getD i []).getD j 0).testBit x =
    matBit (xorList bP x 0) i j := by
  unfold mkEdgeTT
  let rowFn : ℕ → List Nat := fun i => (List.range d).map fun j =>
    (bP.zip ((List.range r1).map (bitTT r1))).foldl
      (fun acc (p : Nat × Nat) => if p.1.testBit ((i <<< 4) + j) then acc ^^^ p.2 else acc) 0
  change ((((List.range d).map rowFn).getD i []).getD j 0).testBit x = _
  have hrow_i : ((List.range d).map rowFn).getD i [] = rowFn i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
  rw [hrow_i]
  have hrow_len : (rowFn i).length = d := by simp [rowFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrow_len]; exact hj)]
  simp only [Option.getD_some, rowFn, List.getElem_map, List.getElem_range]
  have hfold : ∀ (pairs : List (Nat × Nat)) (idx acc : Nat),
      (if (pairs.foldl (fun a (p : Nat × Nat) => if p.1.testBit idx then a ^^^ p.2 else a) acc).testBit x
        then (1 : ZMod 2) else 0) =
      (if acc.testBit x then (1 : ZMod 2) else 0) +
      ∑ k : Fin pairs.length,
        (if (pairs[k.val]'k.isLt).1.testBit idx then (1 : ZMod 2) else 0) *
        (if (pairs[k.val]'k.isLt).2.testBit x then (1 : ZMod 2) else 0) := by
    intro pairs idx
    induction pairs with
    | nil => intro acc; simp only [List.foldl_nil, List.length_nil, Fin.sum_univ_zero, add_zero]; rfl
    | cons p ps ih =>
        intro acc
        change (if (ps.foldl (fun a (q : Nat × Nat) => if q.1.testBit idx then a ^^^ q.2 else a)
            (if p.1.testBit idx then acc ^^^ p.2 else acc)).testBit x
            then (1 : ZMod 2) else 0) = _
        rw [ih]
        have hsum_cons : (∑ k : Fin (p :: ps).length,
            (if ((p :: ps)[k.val]'k.isLt).1.testBit idx then (1 : ZMod 2) else 0) *
            (if ((p :: ps)[k.val]'k.isLt).2.testBit x then (1 : ZMod 2) else 0)) =
            (if p.1.testBit idx then (1 : ZMod 2) else 0) * (if p.2.testBit x then (1 : ZMod 2) else 0) +
            ∑ k : Fin ps.length,
              (if (ps[k.val]'k.isLt).1.testBit idx then (1 : ZMod 2) else 0) *
              (if (ps[k.val]'k.isLt).2.testBit x then (1 : ZMod 2) else 0) :=
          Fin.sum_univ_succ (n := ps.length) _
        rw [hsum_cons]
        cases hp : p.1.testBit idx
        · simp
        · simp only [↓reduceIte, one_mul, Nat.testBit_xor]
          rw [ite_z2_xor, add_assoc]
  have hz : (if ((bP.zip ((List.range r1).map (bitTT r1))).foldl
        (fun acc (p : Nat × Nat) => if p.1.testBit ((i <<< 4) + j) then acc ^^^ p.2 else acc) 0).testBit x
        then (1 : ZMod 2) else 0) =
      (if matBit (xorList bP x 0) i j then (1 : ZMod 2) else 0) := by
    rw [hfold, matBit, xorList_testBit_z2]
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hlen : (bP.zip ((List.range r1).map (bitTT r1))).length = bP.length := by simp [hb]
    rw [← Equiv.sum_comp (finCongr hlen).symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [bitTT_testBit (hb ▸ k.isLt) hx, mul_comm]
  cases a : ((bP.zip ((List.range r1).map (bitTT r1))).foldl
      (fun acc (p : Nat × Nat) => if p.1.testBit ((i <<< 4) + j) then acc ^^^ p.2 else acc) 0).testBit x <;>
    cases b : matBit (xorList bP x 0) i j <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem pf4TT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1)
    {q x : ℕ} (hq : quadValid d q = true) (hx : x < 2 ^ r1) :
    (if (pf4TT (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) q).testBit x then (1 : ZMod 2) else 0) =
    pfaff4 (natToAltMat d (xorList bP x 0))
      ⟨q &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨⟨ha, hb'⟩, hc⟩, he⟩
  unfold pf4TT pfaff4
  simp only [Nat.testBit_xor, Nat.testBit_and, natToAltMat, Matrix.of_apply]
  rw [ite_z2_xor, ite_z2_xor, ite_z2_and, ite_z2_and, ite_z2_and]
  rw [mkEdgeTT_testBit hb ha hb' hx, mkEdgeTT_testBit hb hc he hx,
      mkEdgeTT_testBit hb ha hc hx, mkEdgeTT_testBit hb hb' he hx,
      mkEdgeTT_testBit hb ha he hx, mkEdgeTT_testBit hb hb' hc hx]

theorem pf6TT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1)
    {q x : ℕ} (hq : hexValid d q = true) (hx : x < 2 ^ r1) :
    (if (pf6TT (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) q).testBit x then (1 : ZMod 2) else 0) =
    pfaff6 (natToAltMat d (xorList bP x 0))
      ⟨q &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 16) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 20) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  unfold pf6TT pfaff6 pfaff4
  simp only [Nat.testBit_xor, Nat.testBit_and, natToAltMat, Matrix.of_apply]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]
  rw [mkEdgeTT_testBit hb h0 h1 hx, mkEdgeTT_testBit hb h0 h2 hx, mkEdgeTT_testBit hb h0 h3 hx,
      mkEdgeTT_testBit hb h0 h4 hx, mkEdgeTT_testBit hb h0 h5 hx,
      mkEdgeTT_testBit hb h1 h2 hx, mkEdgeTT_testBit hb h1 h3 hx, mkEdgeTT_testBit hb h1 h4 hx,
      mkEdgeTT_testBit hb h1 h5 hx, mkEdgeTT_testBit hb h2 h3 hx, mkEdgeTT_testBit hb h2 h4 hx,
      mkEdgeTT_testBit hb h2 h5 hx, mkEdgeTT_testBit hb h3 h4 hx, mkEdgeTT_testBit hb h3 h5 hx,
      mkEdgeTT_testBit hb h4 h5 hx]

theorem pf4Packed_z2 {d S q : ℕ} (hq : quadValid d q = true) :
    (if pf4Packed S q then (1 : ZMod 2) else 0) =
    pfaff4 (natToAltMat d S)
      ⟨q &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  unfold pf4Packed pfaff4
  simp only [natToAltMat, Matrix.of_apply]
  rw [ite_z2_xor, ite_z2_xor, ite_z2_and, ite_z2_and, ite_z2_and]

theorem getD_eq_getElem_nat {xs : List Nat} {i : ℕ} (h : i < xs.length) :
    xs.getD i 0 = xs[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem spanList_spec (bs : List Nat) :
    ∀ (k : ℕ) (acc : List Nat), acc.length = 2 ^ k →
      (spanList bs acc).length = 2 ^ (k + bs.length) ∧
      ∀ (idx : ℕ), idx < 2 ^ (k + bs.length) →
        (spanList bs acc).getD idx 0 =
        acc.getD (idx % 2 ^ k) 0 ^^^ xorList bs (idx >>> k) 0 := by
  induction bs with
  | nil =>
      intro k acc hlen
      refine ⟨by simpa [spanList] using hlen, fun idx hidx => ?_⟩
      simp only [spanList, List.length_nil, add_zero] at hidx ⊢
      rw [Nat.mod_eq_of_lt hidx]; simp [xorList]
  | cons b bs ih =>
      intro k acc hlen
      let acc' := acc ++ acc.map (· ^^^ b)
      have hlen' : acc'.length = 2 ^ (k + 1) := by
        simp [acc', hlen, Nat.pow_succ]; omega
      have ⟨hL, hG⟩ := ih (k + 1) acc' hlen'
      have hexp : k + 1 + bs.length = k + (b :: bs).length := by simp; omega
      refine ⟨by simpa [spanList, hexp] using hL, fun idx hidx => ?_⟩
      have hidx' : idx < 2 ^ (k + 1 + bs.length) := by simpa [hexp] using hidx
      have hstep := hG idx hidx'
      simp only [spanList]
      rw [hstep]
      set r := idx % 2 ^ (k + 1)
      have hr : r < 2 ^ (k + 1) := Nat.mod_lt idx (Nat.two_pow_pos _)
      have hbit : (idx >>> k) &&& 1 = if r < 2 ^ k then 0 else 1 := by
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
        have h2 : idx / 2 ^ k = (idx / 2 ^ (k + 1)) * 2 + r / 2 ^ k := by
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have h3 : idx = 2 ^ k * (idx / 2 ^ (k + 1) * 2) + r := by
            have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (idx / 2 ^ (k + 1) * 2) := by
              rw [hpow]; ring
            omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div hpos]
        rw [h2, mul_comm _ 2, Nat.mul_add_mod]
        split_ifs with hlt
        · rw [Nat.div_eq_of_lt hlt]
        · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hlt2 : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hr)
          have hge1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using (show 2 ^ k ≤ r by omega))
          have hdiv1 : r / 2 ^ k = 1 := by omega
          rw [hdiv1]
      have hsh1 : (idx >>> k) >>> 1 = idx >>> (k + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hacc' : acc'.getD r 0 = acc.getD (idx % 2 ^ k) 0 ^^^ (if r < 2 ^ k then 0 else b) := by
        rw [getD_eq_getElem_nat (by rw [hlen']; exact hr)]
        by_cases hlt : r < 2 ^ k
        · have hmod : idx % 2 ^ k = r := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = r + 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
              have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          simp only [acc', hlt, ↓reduceIte, Nat.xor_zero]
          rw [List.getElem_append_left (by rw [hlen]; exact hlt),
              getD_eq_getElem_nat (by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k))]
          congr 1; exact hmod.symm
        · have hge : 2 ^ k ≤ r := by omega
          have hmod : idx % 2 ^ k = r - 2 ^ k := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = (r - 2 ^ k) + 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) := by
              have : 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) = 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) + 2 ^ k := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hpow] at hr; omega)]
          simp only [acc', hlt, ↓reduceIte]
          rw [List.getElem_append_right (by rw [hlen]; exact hge), List.getElem_map,
              getD_eq_getElem_nat (by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k))]
          simp only [hlen]
          congr 2; exact hmod.symm
      rw [hacc']
      have hxor_cons : xorList (b :: bs) (idx >>> k) 0 =
          (if r < 2 ^ k then 0 else b) ^^^ xorList bs (idx >>> (k + 1)) 0 := by
        conv_lhs => unfold xorList
        by_cases hz : idx >>> k = 0
        · have hr0 : r < 2 ^ k := by
            by_contra hge
            have h1 : (idx >>> k) &&& 1 = 0 := by rw [hz]; rfl
            rw [hbit] at h1; simp [hge] at h1
          have hz1 : idx >>> (k + 1) = 0 := by rw [← hsh1, hz]; rfl
          have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
          simp only [hz, hr0, hz1, hx0, beq_self_eq_true, ↓reduceIte, Nat.zero_xor]
        · simp only [beq_iff_eq, hz, ↓reduceIte, hsh1, hbit]
          by_cases hlt : r < 2 ^ k
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            have h01 : (0 : Nat) ≠ 1 := by omega
            simp [h01]
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            exact xorList_acc bs (idx >>> (k + 1)) b
      rw [hxor_cons, Nat.xor_assoc]

theorem spanList_length (bs : List Nat) : (spanList bs [0]).length = 2 ^ bs.length := by
  have h := (spanList_spec bs 0 [0] rfl).1
  simpa using h

theorem spanList_getElem (bs : List Nat) (idx : ℕ) (hidx : idx < 2 ^ bs.length) :
    (spanList bs [0])[idx]'(by rw [spanList_length]; exact hidx) = xorList bs idx 0 := by
  have h := (spanList_spec bs 0 [0] rfl).2 idx (by simpa using hidx)
  rw [getD_eq_getElem_nat (by rw [spanList_length]; exact hidx)] at h
  simp only [Nat.pow_zero, Nat.mod_one, Nat.shiftRight_zero, List.getD_cons_zero, Nat.zero_xor] at h
  exact h

theorem spanTT_testBit (bs : List Nat) (x : ℕ) :
    (spanTT bs).testBit x = true ↔ ∃ idx < 2 ^ bs.length, x = xorList bs idx 0 := by
  unfold spanTT
  have hfold : ∀ (xs : List Nat) (acc : Nat),
      (xs.foldl (fun a v => a ||| (1 <<< v)) acc).testBit x = true ↔
      acc.testBit x = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons v vs ih =>
        intro acc
        simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
        have h1 : (1 <<< v).testBit x = true ↔ x = v := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
        rw [h1]; tauto
  rw [hfold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_iff_getElem, spanList_length]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, spanList_getElem bs idx hidx⟩
  · rintro ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, spanList_getElem bs idx hidx⟩

theorem zipXor_length (u v : List Nat) (h : u.length = v.length) :
    (zipXor u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [zipXor] at h ⊢
  | cons x xs ih =>
      cases v with
      | nil => simp at h
      | cons y ys => simp [zipXor, ih ys (by simpa using h)]

theorem zipXor_getElem (u v : List Nat) (h : u.length = v.length) (q : ℕ) (hq : q < u.length) :
    (zipXor u v)[q]'(by rw [zipXor_length u v h]; exact hq) = u[q] ^^^ v[q]'(by omega) := by
  induction u generalizing v q with
  | nil => simp at hq
  | cons x xs ih =>
      cases v with
      | nil => simp at h
      | cons y ys =>
          cases q with
          | zero => simp [zipXor]
          | succ q' => simp [zipXor, ih ys (by simpa using h) q' (by simpa using hq)]

theorem spanVecs_spec (L : ℕ) (vs : List (List Nat)) (hvs : ∀ v ∈ vs, v.length = L) :
    ∀ (k : ℕ) (acc : List (List Nat)), acc.length = 2 ^ k → (∀ r ∈ acc, r.length = L) →
      (spanVecs vs acc).length = 2 ^ (k + vs.length) ∧
      (∀ r ∈ spanVecs vs acc, r.length = L) ∧
      ∀ (idx : ℕ), idx < 2 ^ (k + vs.length) → ∀ (q : ℕ), q < L →
        ((spanVecs vs acc).getD idx []).getD q 0 =
        ((acc.getD (idx % 2 ^ k) []).getD q 0) ^^^ xorList (vs.map (·.getD q 0)) (idx >>> k) 0 := by
  induction vs with
  | nil =>
      intro k acc hlen hrow
      refine ⟨by simpa [spanVecs] using hlen, by simpa [spanVecs] using hrow, fun idx hidx q hq => ?_⟩
      simp only [spanVecs, List.length_nil, add_zero] at hidx ⊢
      rw [Nat.mod_eq_of_lt hidx]; simp [xorList]
  | cons v vs ih =>
      intro k acc hlen hrow
      have hvL : v.length = L := hvs v (by simp)
      have hvs' : ∀ u ∈ vs, u.length = L := fun u hu => hvs u (by simp [hu])
      let acc' := acc ++ acc.map (zipXor v)
      have hlen' : acc'.length = 2 ^ (k + 1) := by simp [acc', hlen, Nat.pow_succ]; omega
      have hrow' : ∀ r ∈ acc', r.length = L := by
        intro r hr
        simp only [acc', List.mem_append, List.mem_map] at hr
        rcases hr with hr | ⟨u, hu, rfl⟩
        · exact hrow r hr
        · rw [zipXor_length v u (by rw [hvL, hrow u hu]), hvL]
      have ⟨hL, hR, hG⟩ := ih hvs' (k + 1) acc' hlen' hrow'
      have hexp : k + 1 + vs.length = k + (v :: vs).length := by simp; omega
      refine ⟨by simpa [spanVecs, hexp] using hL, by simpa [spanVecs] using hR, fun idx hidx q hq => ?_⟩
      have hidx' : idx < 2 ^ (k + 1 + vs.length) := by simpa [hexp] using hidx
      have hstep := hG idx hidx' q hq
      simp only [spanVecs]
      rw [hstep]
      set r := idx % 2 ^ (k + 1)
      have hr : r < 2 ^ (k + 1) := Nat.mod_lt idx (Nat.two_pow_pos _)
      have hbit : (idx >>> k) &&& 1 = if r < 2 ^ k then 0 else 1 := by
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
        have h2 : idx / 2 ^ k = (idx / 2 ^ (k + 1)) * 2 + r / 2 ^ k := by
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have h3 : idx = 2 ^ k * (idx / 2 ^ (k + 1) * 2) + r := by
            have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (idx / 2 ^ (k + 1) * 2) := by
              rw [hpow]; ring
            omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div hpos]
        rw [h2, mul_comm _ 2, Nat.mul_add_mod]
        split_ifs with hlt
        · rw [Nat.div_eq_of_lt hlt]
        · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hlt2 : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hr)
          have hge1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using (show 2 ^ k ≤ r by omega))
          have hdiv1 : r / 2 ^ k = 1 := by omega
          rw [hdiv1]
      have hsh1 : (idx >>> k) >>> 1 = idx >>> (k + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hacc' : (acc'.getD r []).getD q 0 =
          ((acc.getD (idx % 2 ^ k) []).getD q 0) ^^^ (if r < 2 ^ k then 0 else v.getD q 0) := by
        have hr_acc : r < acc'.length := by rw [hlen']; exact hr
        have hget : acc'.getD r [] = acc'[r]'hr_acc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_acc]; rfl
        rw [hget]
        have hmod_lt : idx % 2 ^ k < acc.length := by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
        have hget_acc : acc.getD (idx % 2 ^ k) [] = acc[idx % 2 ^ k]'hmod_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt]; rfl
        rw [hget_acc]
        by_cases hlt : r < 2 ^ k
        · have hmod : idx % 2 ^ k = r := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = r + 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
              have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          simp only [acc', hlt, ↓reduceIte, Nat.xor_zero]
          rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
          have heq_row : acc[r]'(by rw [hlen]; exact hlt) = acc[idx % 2 ^ k]'hmod_lt := by
            congr 1; exact hmod.symm
          rw [heq_row]
        · have hge : 2 ^ k ≤ r := by omega
          have hmod : idx % 2 ^ k = r - 2 ^ k := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = (r - 2 ^ k) + 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) := by
              have : 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) = 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) + 2 ^ k := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hpow] at hr; omega)]
          simp only [acc', hlt, ↓reduceIte]
          rw [List.getElem_append_right (by rw [hlen]; exact hge), List.getElem_map]
          simp only [hlen]
          set u := acc[r - 2 ^ k]'(by rw [hlen]; rw [Nat.pow_succ] at hr; omega)
          have hu_eq : acc[idx % 2 ^ k]'hmod_lt = u := by simp only [u]; congr 1
          rw [hu_eq]
          have huL : u.length = L := hrow u (List.getElem_mem _)
          have hzqL : (zipXor v u).length = L := by rw [zipXor_length v u (by omega), hvL]
          rw [getD_eq_getElem_nat (by omega),
              zipXor_getElem v u (by omega) q (by omega),
              getD_eq_getElem_nat (by omega),
              getD_eq_getElem_nat (by omega), Nat.xor_comm]
      rw [hacc']
      have hxor_cons : xorList ((v :: vs).map (·.getD q 0)) (idx >>> k) 0 =
          (if r < 2 ^ k then 0 else v.getD q 0) ^^^ xorList (vs.map (·.getD q 0)) (idx >>> (k + 1)) 0 := by
        simp only [List.map_cons]
        conv_lhs => unfold xorList
        by_cases hz : idx >>> k = 0
        · have hr0 : r < 2 ^ k := by
            by_contra hge
            have h1 : (idx >>> k) &&& 1 = 0 := by rw [hz]; rfl
            rw [hbit] at h1; simp [hge] at h1
          have hz1 : idx >>> (k + 1) = 0 := by rw [← hsh1, hz]; rfl
          have hx0 : xorList (vs.map (·.getD q 0)) 0 0 = 0 := by cases vs <;> rfl
          simp only [hz, hr0, hz1, hx0, beq_self_eq_true, ↓reduceIte, Nat.zero_xor]
        · simp only [beq_iff_eq, hz, ↓reduceIte, hsh1, hbit]
          by_cases hlt : r < 2 ^ k
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            have h01 : (0 : Nat) ≠ 1 := by omega
            simp [h01]
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            exact xorList_acc (vs.map (·.getD q 0)) (idx >>> (k + 1)) (v.getD q 0)
      rw [hxor_cons, Nat.xor_assoc]

theorem wedgePacked_testBit {d u v a b : ℕ} (hd : d ≤ 16)
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (ha : a < d) (hb : b < d) :
    matBit (wedgePacked d u v) a b =
    xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b) := by
  have hgo : ∀ (n acc : ℕ),
      (wedgePackedGo u v n acc).testBit ((a <<< 4) + b) =
      (acc.testBit ((a <<< 4) + b) ||
       (decide (a < n) && xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b))) := by
    intro n
    induction n with
    | zero => intro acc; simp [wedgePackedGo]
    | succ n ih =>
        intro acc
        unfold wedgePackedGo
        rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hrow_lt : ((if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)) < 2 ^ 16 := by
          have h1 : (if u.testBit n then v else 0) < 2 ^ 16 := by
            split_ifs
            · exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hd)
            · positivity
          have h2 : (if v.testBit n then u else 0) < 2 ^ 16 := by
            split_ifs
            · exact lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hd)
            · positivity
          exact Nat.xor_lt_two_pow h1 h2
        have hlane : ((n <<< 4) ≤ (a <<< 4) + b ∧
            ((if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)).testBit
              ((a <<< 4) + b - (n <<< 4)) = true) ↔
            (a = n ∧ xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b) = true) := by
          simp only [Nat.shiftLeft_eq]
          constructor
          · rintro ⟨hle, htb⟩
            have hlt16 : a * 2 ^ 4 + b - n * 2 ^ 4 < 16 := by
              by_contra hge
              have hfalse := Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hrow_lt (Nat.pow_le_pow_right (by omega) (show 16 ≤ a * 2 ^ 4 + b - n * 2 ^ 4 by omega)))
              rw [hfalse] at htb; contradiction
            have han : a = n := by omega
            subst han
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub, Nat.testBit_xor] at htb
            refine ⟨rfl, ?_⟩
            cases hu' : u.testBit a <;> cases hv' : v.testBit a <;>
              cases hub : u.testBit b <;> cases hvb : v.testBit b <;>
              simp [hu', hv', hub, hvb] at htb ⊢
          · rintro ⟨rfl, hx⟩
            refine ⟨by omega, ?_⟩
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub, Nat.testBit_xor]
            cases hu' : u.testBit a <;> cases hv' : v.testBit a <;>
              cases hub : u.testBit b <;> cases hvb : v.testBit b <;>
              simp [hu', hv', hub, hvb] at hx ⊢
        by_cases han : a = n
        · subst han
          have h1 : decide (a < a) = false := by simp
          have h2 : decide (a < a + 1) = true := by simp
          rw [h1, h2]
          cases hacc : acc.testBit ((a <<< 4) + b)
          · simp only [Bool.false_or, Bool.false_and, Bool.or_false, Bool.true_and]
            cases hx : xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b)
            · by_contra htrue
              have ht : (decide ((a <<< 4) ≤ (a <<< 4) + b) &&
                  ((if u.testBit a then v else 0) ^^^ (if v.testBit a then u else 0)).testBit
                    ((a <<< 4) + b - (a <<< 4))) = true := by simpa using htrue
              rw [Bool.and_eq_true, decide_eq_true_eq] at ht
              have := hlane.mp ht
              rw [hx] at this; exact Bool.false_ne_true this.2
            · have ht := hlane.mpr ⟨rfl, hx⟩
              rw [Bool.and_eq_true, decide_eq_true_eq]; exact ht
          · simp
        · have hterm : (decide ((n <<< 4) ≤ (a <<< 4) + b) &&
              ((if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)).testBit
                ((a <<< 4) + b - (n <<< 4))) = false := by
            by_contra htrue
            have ht := Bool.eq_true_of_not_eq_false htrue
            rw [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact han (hlane.mp ht).1
          rw [hterm, Bool.or_false]
          have hlt_iff : decide (a < n) = decide (a < n + 1) := by
            cases h1 : decide (a < n) <;> cases h2 : decide (a < n + 1) <;>
              simp at h1 h2 <;> first | rfl | omega
          rw [hlt_iff]
  unfold matBit wedgePacked
  rw [hgo d 0]
  simp [ha]

theorem natToAltMat_wedgePacked {d u v : ℕ} (hd : d ≤ 16) (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    natToAltMat d (wedgePacked d u v) = wedgeMat (natToVec d u) (natToVec d v) := by
  ext a b
  simp only [natToAltMat, wedgeMat, natToVec, Matrix.of_apply]
  rw [wedgePacked_testBit hd hu hv a.isLt b.isLt, ite_z2_xor, ite_z2_and, ite_z2_and]
  ring

theorem deg2QLMat_testBit {d S w a b : ℕ} (hd : d ≤ 16) (ha : a < d) (hb : b < d) :
    matBit (deg2QLMat d ((1 <<< d) - 1) S w) a b =
    (matBit S a b && xor (w.testBit a) (w.testBit b)) := by
  set maskD := (1 <<< d) - 1
  have hmask_b : maskD.testBit b = true := by
    simp [maskD, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hb]
  have hgo : ∀ (n acc : ℕ),
      (deg2QLMatGo maskD S w n acc).testBit ((a <<< 4) + b) =
      (acc.testBit ((a <<< 4) + b) ||
       (decide (a < n) && (matBit S a b && xor (w.testBit a) (w.testBit b)))) := by
    intro n
    induction n with
    | zero => intro acc; simp [deg2QLMatGo]
    | succ n ih =>
        intro acc
        unfold deg2QLMatGo
        rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft]
        set row := ((S >>> (n <<< 4)) &&& maskD) &&& (if w.testBit n then maskD ^^^ w else w)
        have hrow_lt : row < 2 ^ 16 := by
          have hm : maskD < 2 ^ 16 := by
            simp only [maskD, Nat.shiftLeft_eq, Nat.one_mul]
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd
            have := Nat.two_pow_pos d; omega
          have h1 : (S >>> (n <<< 4)) &&& maskD < 2 ^ 16 :=
            lt_of_le_of_lt Nat.and_le_right hm
          exact lt_of_le_of_lt Nat.and_le_left h1
        have hlane : ((n <<< 4) ≤ (a <<< 4) + b ∧ row.testBit ((a <<< 4) + b - (n <<< 4)) = true) ↔
            (a = n ∧ (matBit S a b && xor (w.testBit a) (w.testBit b)) = true) := by
          simp only [Nat.shiftLeft_eq]
          constructor
          · rintro ⟨hle, htb⟩
            have hlt16 : a * 2 ^ 4 + b - n * 2 ^ 4 < 16 := by
              by_contra hge
              have hfalse := Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hrow_lt (Nat.pow_le_pow_right (by omega) (show 16 ≤ a * 2 ^ 4 + b - n * 2 ^ 4 by omega)))
              rw [hfalse] at htb; contradiction
            have han : a = n := by omega
            subst han
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub] at htb
            simp only [row, Nat.testBit_and, Nat.testBit_shiftRight, hmask_b, Bool.and_true] at htb
            refine ⟨rfl, ?_⟩
            unfold matBit
            cases hw : w.testBit a <;> cases hwb : w.testBit b <;>
              cases hs : S.testBit ((a <<< 4) + b) <;>
              simp [hw, hwb, hs, Nat.testBit_xor, hmask_b] at htb ⊢
          · rintro ⟨rfl, hx⟩
            refine ⟨by omega, ?_⟩
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub]
            simp only [row, Nat.testBit_and, Nat.testBit_shiftRight, hmask_b, Bool.and_true]
            unfold matBit at hx
            cases hw : w.testBit a <;> cases hwb : w.testBit b <;>
              cases hs : S.testBit ((a <<< 4) + b) <;>
              simp [hw, hwb, hs, Nat.testBit_xor, hmask_b] at hx ⊢
        by_cases han : a = n
        · subst han
          have h1 : decide (a < a) = false := by simp
          have h2 : decide (a < a + 1) = true := by simp
          rw [h1, h2]
          cases hacc : acc.testBit ((a <<< 4) + b)
          · simp only [Bool.false_or, Bool.false_and, Bool.or_false, Bool.true_and]
            cases hx : (matBit S a b && xor (w.testBit a) (w.testBit b))
            · by_contra htrue
              have ht : (decide ((a <<< 4) ≤ (a <<< 4) + b) &&
                  row.testBit ((a <<< 4) + b - (a <<< 4))) = true := by simpa using htrue
              rw [Bool.and_eq_true, decide_eq_true_eq] at ht
              have := hlane.mp ht
              rw [hx] at this; exact Bool.false_ne_true this.2
            · have ht := hlane.mpr ⟨rfl, hx⟩
              rw [Bool.and_eq_true, decide_eq_true_eq]; exact ht
          · simp
        · have hterm : (decide ((n <<< 4) ≤ (a <<< 4) + b) &&
              row.testBit ((a <<< 4) + b - (n <<< 4))) = false := by
            by_contra htrue
            have ht := Bool.eq_true_of_not_eq_false htrue
            rw [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact han (hlane.mp ht).1
          rw [hterm, Bool.or_false]
          have hlt_iff : decide (a < n) = decide (a < n + 1) := by
            cases h1 : decide (a < n) <;> cases h2 : decide (a < n + 1) <;>
              simp at h1 h2 <;> first | rfl | omega
          rw [hlt_iff]
  unfold deg2QLMat
  change (deg2QLMatGo maskD S w d 0).testBit ((a <<< 4) + b) = _
  rw [hgo d 0]; simp [ha]

theorem row3QL_testBit {d S w a b c : ℕ} (hc : c < d) :
    (row3QL ((1 <<< d) - 1) S w a b).testBit c =
    xor (xor (matBit S a b && w.testBit c) (matBit S a c && w.testBit b))
        (matBit S b c && w.testBit a) := by
  have hm : ((1 <<< d) - 1).testBit c = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hc]
  unfold row3QL matBit
  simp only [Nat.testBit_xor]
  congr 1
  · congr 1
    · cases S.testBit ((a <<< 4) + b) <;> simp
    · cases w.testBit b <;> simp [Nat.testBit_and, Nat.testBit_shiftRight, hm]
  · cases w.testBit a <;> simp [Nat.testBit_and, Nat.testBit_shiftRight, hm]

theorem row3QQ_testBit {d S1 S2 a b c : ℕ} (hb : b < d) (hc : c < d) :
    (row3QQ ((1 <<< d) - 1) S1 S2 a b).testBit c =
    xor (xor (xor (matBit S1 a b && matBit S2 a c) (matBit S1 a c && matBit S2 a b))
             (xor (matBit S1 a b && matBit S2 b c) (matBit S1 b c && matBit S2 a b)))
        (xor (matBit S1 a c && matBit S2 b c) (matBit S1 b c && matBit S2 a c)) := by
  have hmb : ((1 <<< d) - 1).testBit b = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hb]
  have hmc : ((1 <<< d) - 1).testBit c = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hc]
  unfold row3QQ matBit
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, hmb, hmc, Bool.and_true]
  cases S1.testBit ((a <<< 4) + b) <;> cases S2.testBit ((a <<< 4) + b) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_testBit, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_shiftRight, hmc, Bool.and_true] <;>
    cases S1.testBit ((a <<< 4) + c) <;> cases S2.testBit ((a <<< 4) + c) <;>
    cases S1.testBit ((b <<< 4) + c) <;> cases S2.testBit ((b <<< 4) + c) <;> rfl

theorem row4QQ_testBit {d S1 S2 a b c e : ℕ} (hb : b < d) (hc : c < d) (he : e < d) :
    (row4QQ ((1 <<< d) - 1) S1 S2 a b c).testBit e = deg4Packed S1 S2 a b c e := by
  have hmb : ((1 <<< d) - 1).testBit b = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hb]
  have hmc : ((1 <<< d) - 1).testBit c = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hc]
  have hme : ((1 <<< d) - 1).testBit e = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, he]
  unfold row4QQ deg4Packed matBit
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, hmb, hmc, Bool.and_true]
  cases S1.testBit ((a <<< 4) + b) <;> cases S2.testBit ((a <<< 4) + b) <;>
    cases S1.testBit ((a <<< 4) + c) <;> cases S2.testBit ((a <<< 4) + c) <;>
    cases S1.testBit ((b <<< 4) + c) <;> cases S2.testBit ((b <<< 4) + c) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_testBit, Nat.testBit_and,
      Nat.testBit_shiftRight, hme, Bool.and_true] <;>
    cases S1.testBit ((c <<< 4) + e) <;> cases S2.testBit ((c <<< 4) + e) <;>
    cases S1.testBit ((b <<< 4) + e) <;> cases S2.testBit ((b <<< 4) + e) <;>
    cases S1.testBit ((a <<< 4) + e) <;> cases S2.testBit ((a <<< 4) + e) <;> rfl

theorem deg4Packed_z2 {d S1 S2 : ℕ} {a b c e : Fin d}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val) :
    (if deg4Packed S1 S2 a.val b.val c.val e.val then (1 : ZMod 2) else 0) =
    anfCoeffAt ({a, b, c, e} : Finset (Fin d))
      (quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2)) := by
  rw [anfCoeffAt_quad_mul_quad_deg4 hab hbc hce]
  unfold deg4Packed natToAltMat
  simp only [Matrix.of_apply]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]
  ring

theorem d3RowPacked_dotProduct {d S tri : ℕ} (htri : tripleOrdered d tri = true) (w : Fin d → ZMod 2) :
    dotProduct (natToVec d (d3RowPacked S tri)) w =
    anfCoeffAt
      ({⟨tri &&& 15, by simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 4) &&& 15, by simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 8) &&& 15, by simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin d))
      (quadFunOfAlt (natToAltMat d S) * linForm w) := by
  simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri
  rcases htri with ⟨⟨hab, hbc⟩, hcd⟩
  set a : Fin d := ⟨tri &&& 15, by omega⟩
  set b : Fin d := ⟨(tri >>> 4) &&& 15, by omega⟩
  set c : Fin d := ⟨(tri >>> 8) &&& 15, by omega⟩
  rw [anfCoeffAt_quad_mul_lin_deg3 (natToAltMat d S) w (show a.val < b.val from hab) (show b.val < c.val from hbc)]
  unfold d3RowPacked
  rw [natToVec_xor, natToVec_xor, add_dotProduct, add_dotProduct]
  have hterm : ∀ (p : Bool) (idx : Fin d),
      dotProduct (natToVec d (if p then 1 <<< idx.val else 0)) w =
      (if p then (1 : ZMod 2) else 0) * w idx := by
    intro p idx
    cases p
    · simp [natToVec_zero]
    · simp only [↓reduceIte, one_mul, dotProduct, natToVec, Nat.shiftLeft_eq,
        Nat.testBit_two_pow]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro k _ hki
        have hne : idx.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hterm _ c, hterm _ b, hterm _ a]
  simp [natToAltMat, a, b, c]

theorem allPairsBound_sound {d : ℕ} {f : Nat → Nat → Bool}
    (h : allPairsBound d f = true) {a b : ℕ} (hab : a < b) (hbd : b < d) :
    f a b = true := by
  have hB : ∀ (a k : ℕ), allPairsGoB a f k = true → ∀ j < k, f a (a + 1 + j) = true := by
    intro a k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        simp only [allPairsGoB, Bool.and_eq_true] at hk
        by_cases hjk : j = k
        · subst hjk; exact hk.1
        · exact ih hk.2 j (by omega)
  have hA : ∀ (n : ℕ), allPairsGoA d f n = true → ∀ a < n, allPairsGoB a f (d - (a + 1)) = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
        intro hn a ha
        simp only [allPairsGoA, Bool.and_eq_true] at hn
        by_cases han : a = n
        · subst han; exact hn.1
        · exact ih hn.2 a (by omega)
  have h1 := hA d h a (by omega)
  have h2 := hB a (d - (a + 1)) h1 (b - (a + 1)) (by omega)
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  rwa [heq] at h2

theorem allTriplesBound_sound {d : ℕ} {f : Nat → Nat → Nat → Bool}
    (h : allTriplesBound d f = true) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    f a b c = true := by
  have hC : ∀ (a b k : ℕ), allTriplesGoC a b f k = true → ∀ j < k, f a b (b + 1 + j) = true := by
    intro a b k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        simp only [allTriplesGoC, Bool.and_eq_true] at hk
        by_cases hjk : j = k
        · subst hjk; exact hk.1
        · exact ih hk.2 j (by omega)
  have hB : ∀ (a k : ℕ), allTriplesGoB d a f k = true →
      ∀ j < k, allTriplesGoC a (a + 1 + j) f (d - (a + 1 + j + 1)) = true := by
    intro a k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        simp only [allTriplesGoB, Bool.and_eq_true] at hk
        by_cases hjk : j = k
        · subst hjk; exact hk.1
        · exact ih hk.2 j (by omega)
  have hA : ∀ (n : ℕ), allTriplesGoA d f n = true → ∀ a < n, allTriplesGoB d a f (d - (a + 1)) = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
        intro hn a ha
        simp only [allTriplesGoA, Bool.and_eq_true] at hn
        by_cases han : a = n
        · subst han; exact hn.1
        · exact ih hn.2 a (by omega)
  have h1 := hA d h a (by omega)
  have h2 := hB a (d - (a + 1)) h1 (b - (a + 1)) (by omega)
  have hb_eq : a + 1 + (b - (a + 1)) = b := by omega
  rw [hb_eq] at h2
  have h3 := hC a b (d - (b + 1)) h2 (c - (b + 1)) (by omega)
  have hc_eq : b + 1 + (c - (b + 1)) = c := by omega
  rwa [hc_eq] at h3

theorem NatBST.mem_insert_imp {x y : ℕ} {t : NatBST} (h : (t.insert x).mem y = true) :
    y = x ∨ t.mem y = true := by
  induction t with
  | empty =>
      simp only [NatBST.insert, NatBST.mem] at h
      split_ifs at h with heq
      exact Or.inl (beq_iff_eq.mp heq)
  | node v l r ihl ihr =>
      simp only [NatBST.insert] at h
      split_ifs at h with hxv hlt
      · exact Or.inr h
      · simp only [NatBST.mem] at h ⊢
        split_ifs at h with hyv hylt
        · exact Or.inr (by simp [hyv])
        · rcases ihl h with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (by simp [hyv, hylt, hm])
        · exact Or.inr (by simp [hyv, hylt, h])
      · simp only [NatBST.mem] at h ⊢
        split_ifs at h with hyv hylt
        · exact Or.inr (by simp [hyv])
        · exact Or.inr (by simp [hyv, hylt, h])
        · rcases ihr h with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (by simp [hyv, hylt, hm])

theorem NatBST.mem_ofList {xs : List Nat} {y : ℕ} (h : (NatBST.ofList xs).mem y = true) :
    y ∈ xs := by
  have hfold : ∀ (xs : List Nat) (t : NatBST),
      (xs.foldl (fun a x => a.insert x) t).mem y = true → y ∈ xs ∨ t.mem y = true := by
    intro xs
    induction xs with
    | nil => intro t ht; exact Or.inr ht
    | cons x xs ih =>
        intro t ht
        rcases ih (t.insert x) ht with hmem | hins
        · exact Or.inl (by simp [hmem])
        · rcases NatBST.mem_insert_imp hins with rfl | ht'
          · exact Or.inl (by simp)
          · exact Or.inr ht'
  rcases hfold xs .empty h with hm | hempty
  · exact hm
  · simp [NatBST.mem] at hempty

theorem msbNat_spec : ∀ (k x : ℕ), 0 < x → x < 2 ^ k →
    msbNat k x < k ∧ x.testBit (msbNat k x) = true ∧ ∀ j > msbNat k x, x.testBit j = false
  | 0, x, h0, hlt => by simp at hlt; omega
  | k + 1, x, h0, hlt => by
      unfold msbNat
      by_cases hbk : x.testBit k = true
      · refine ⟨by simp [hbk], by simp [hbk], fun j hj => ?_⟩
        simp only [hbk, ↓reduceIte] at hj
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
      · have hbf : x.testBit k = false := Bool.eq_false_iff.mpr hbk
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hx_lt : x < 2 ^ k := by
          by_contra hge
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
          have hlt_d : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt)
          have hge_d : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using (show 2 ^ k ≤ x by omega))
          have h1 : x / 2 ^ k = 1 := by omega
          have htb : x.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, h1]; decide
          rw [htb] at hbf; contradiction
        obtain ⟨hm1, hm2, hm3⟩ := msbNat_spec k x h0 hx_lt
        exact ⟨Nat.lt_succ_of_lt hm1, hm2, hm3⟩

theorem msbNat_lt_xor_false {k x y : ℕ} (h0 : 0 < x) (hx : x < 2 ^ k)
    (hlt : y < (x ^^^ y)) : y.testBit (msbNat k x) = false := by
  obtain ⟨_, hxp, hxhi⟩ := msbNat_spec k x h0 hx
  set p := msbNat k x
  by_contra hy_ne
  have hyp : y.testBit p = true := by cases h : y.testBit p <;> simp [h] at hy_ne ⊢
  have hdiv : (x ^^^ y) / 2 ^ (p + 1) = y / 2 ^ (p + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor,
        hxhi (j + (p + 1)) (by omega), Bool.false_xor]
  have hmod1 : (x ^^^ y) % 2 ^ (p + 1) < 2 ^ p := by
    set m := (x ^^^ y) % 2 ^ (p + 1)
    have htb : m.testBit p = false := by
      rw [Nat.testBit_mod_two_pow, show decide (p < p + 1) = true by simp, Bool.true_and,
          Nat.testBit_xor, hxp, hyp]; rfl
    have hlt2 : m < 2 ^ (p + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := by ring
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
    have hlt_d : m / 2 ^ p < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt2)
    have hdiv0 : m / 2 ^ p = 0 := by
      cases hq : m / 2 ^ p with
      | zero => rfl
      | succ q' =>
          have : q' = 0 := by omega
          subst this; simp [hq] at htb
    have hdm := Nat.div_add_mod m (2 ^ p)
    have hml := Nat.mod_lt m hpos
    rw [hdiv0, mul_zero, zero_add] at hdm
    omega
  have hmod2 : 2 ^ p ≤ y % 2 ^ (p + 1) := by
    set m := y % 2 ^ (p + 1)
    have htb : m.testBit p = true := by
      rw [Nat.testBit_mod_two_pow, show decide (p < p + 1) = true by simp, Bool.true_and, hyp]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
    have hge1 : 1 ≤ m / 2 ^ p := by
      cases hq : m / 2 ^ p with
      | zero => simp [hq] at htb
      | succ _ => omega
    have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hle := (Nat.le_div_iff_mul_le hpos).mp hge1
    simpa using hle
  have h1 := Nat.div_add_mod (x ^^^ y) (2 ^ (p + 1))
  have h2 := Nat.div_add_mod y (2 ^ (p + 1))
  rw [hdiv] at h1
  omega

/-- Soundness of `checkRrefDual` bridging directly to `mem_submodule_of_rref_dual`. -/
theorem checkRrefDual_sound {nbits : ℕ} {basis pivs dual frees fcombs : List Nat}
    (hchk : checkRrefDual nbits basis pivs dual frees fcombs = true)
    {v : Fin nbits → ZMod 2}
    (hAnn : ∀ E ∈ dual, dotProduct (natToVec nbits E) v = 0) :
    v ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin basis.length => natToVec nbits (basis[i.val]'i.isLt)) := by
  have hmask : ∀ (ps : List Nat) (acc res : Nat),
      buildDisjointMask nbits ps acc = some res →
      (∀ k, res.testBit k = (acc.testBit k || decide (k ∈ ps))) ∧
      (∀ p ∈ ps, p < nbits) ∧ ps.Nodup := by
    intro ps
    induction ps with
    | nil =>
        intro acc res h
        simp only [buildDisjointMask, Option.some.injEq] at h
        subst h; exact ⟨fun k => by simp, fun p hp => by simp at hp, List.nodup_nil⟩
    | cons p ps ih =>
        intro acc res h
        unfold buildDisjointMask at h
        by_cases hbad : (decide (p ≥ nbits) || acc.testBit p) = true
        · simp [hbad] at h
        · have hbad' : (decide (p ≥ nbits) || acc.testBit p) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbad', Bool.false_eq_true, ↓reduceIte] at h
          have hlt_and : ¬ p ≥ nbits ∧ acc.testBit p = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad'; exact hbad'
          obtain ⟨hres, hlt, hnd⟩ := ih _ _ h
          have hp_lt : p < nbits := by omega
          have hp_not_ps : p ∉ ps := by
            intro hmem
            have hfail : ∀ (qs : List Nat) (a : Nat), p ∈ qs → a.testBit p = true →
                buildDisjointMask nbits qs a = none := by
              intro qs
              induction qs with
              | nil => intro _ hp'; simp at hp'
              | cons q qs ihq =>
                  intro a hp' ha'
                  unfold buildDisjointMask
                  rcases List.mem_cons.mp hp' with rfl | htail
                  · simp [ha']
                  · split_ifs
                    · rfl
                    · exact ihq _ htail (by simp [Nat.testBit_or, ha'])
            have := hfail ps (acc ||| (1 <<< p)) hmem (by simp [Nat.testBit_or, Nat.shiftLeft_eq])
            rw [this] at h; simp at h
          refine ⟨fun k => ?_, fun q hq => ?_, List.nodup_cons.mpr ⟨hp_not_ps, hnd⟩⟩
          · rw [hres k, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            by_cases hpk : p = k
            · subst hpk; simp
            · have hkp : k ≠ p := Ne.symm hpk
              simp [hpk, hkp]
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact hp_lt
            · exact hlt q hq'
  unfold checkRrefDual at hchk
  by_cases hlen_bad : (pivs.length != dual.length || frees.length != fcombs.length) = true
  · simp [hlen_bad] at hchk
  · have hlen_f : (pivs.length != dual.length || frees.length != fcombs.length) = false :=
      Bool.eq_false_iff.mpr hlen_bad
    simp only [hlen_f, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlen_f
    rcases hlen_f with ⟨hlenP, hlenF⟩
    match hmP : buildDisjointMask nbits pivs 0, hmF : buildDisjointMask nbits frees 0 with
    | none, _ => rw [hmP] at hchk; simp at hchk
    | some _, none => rw [hmP, hmF] at hchk; simp at hchk
    | some pivMask, some freeMask =>
        rw [hmP, hmF] at hchk
        dsimp only at hchk
        by_cases hpart_bad : ((pivMask ||| freeMask) != (1 <<< nbits) - 1 || (pivMask &&& freeMask) != 0) = true
        · simp [hpart_bad] at hchk
        · have hpart_f : ((pivMask ||| freeMask) != (1 <<< nbits) - 1 || (pivMask &&& freeMask) != 0) = false :=
            Bool.eq_false_iff.mpr hpart_bad
          simp only [hpart_f, Bool.false_eq_true, ↓reduceIte] at hchk
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hpart_f
          rcases hpart_f with ⟨hor_eq, hand_eq⟩
          simp only [Bool.and_eq_true, List.all_eq_true] at hchk
          rcases hchk with ⟨hokDual, hokFree⟩
          obtain ⟨hpMask, _, hpNd⟩ := hmask pivs 0 pivMask hmP
          obtain ⟨hfMask, _, _⟩ := hmask frees 0 freeMask hmF
          let isPiv : Fin nbits → Bool := fun i => pivMask.testBit i.val
          have hisPiv_mem : ∀ i : Fin nbits, isPiv i = true ↔ i.val ∈ pivs := fun i => by
            simp [isPiv, hpMask i.val]
          have hisFree_mem : ∀ i : Fin nbits, isPiv i = false ↔ i.val ∈ frees := fun i => by
            have h1 := congrArg (fun n => n.testBit i.val) hor_eq
            have h2 := congrArg (fun n => n.testBit i.val) hand_eq
            simp only [Nat.testBit_or, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one, i.isLt, decide_true, Nat.zero_testBit,
              hfMask i.val, Nat.zero_testBit, Bool.false_or] at h1 h2
            change (pivMask.testBit i.val = false) ↔ _
            cases hpm : pivMask.testBit i.val <;> simp [hpm] at h1 h2 ⊢
            · exact h1
            · exact h2
          let pd := pivs.zip dual
          let dualOfPivNat : Fin nbits → Nat := fun p =>
            match pd.find? (fun x => x.1 == p.val) with
            | some x => x.2
            | none => 0
          have hpd_len : pd.length = pivs.length := by simp [pd, hlenP]
          have hfind_mem : ∀ p : Fin nbits, isPiv p = true →
              (p.val, dualOfPivNat p) ∈ pd := by
            intro p hp
            have hmem : p.val ∈ pivs := (hisPiv_mem p).mp hp
            obtain ⟨idx, hidx, hpi⟩ := List.mem_iff_getElem.mp hmem
            have hex : ∃ x ∈ pd, (x.1 == p.val) = true :=
              ⟨(pivs[idx], dual[idx]'(by omega)),
                List.mem_iff_getElem.mpr ⟨idx, by rw [hpd_len]; exact hidx, by simp [pd]⟩,
                by simp [hpi]⟩
            match hfn : pd.find? (fun x => x.1 == p.val) with
            | none =>
                rcases hex with ⟨x, hx, hxb⟩
                exact absurd (List.find?_eq_none.mp hfn x hx) (by simp [hxb])
            | some x =>
                have hxm : x ∈ pd := List.mem_of_find?_eq_some hfn
                have hxp' := List.find?_some hfn
                have hxp : x.1 = p.val := beq_iff_eq.mp hxp'
                have hpair : x = (p.val, dualOfPivNat p) := by
                  cases x with | mk a b => simp only [dualOfPivNat, hfn]; simp at hxp; subst hxp; rfl
                rwa [← hpair]
          have hpd_uniq : ∀ (p q E : ℕ), (p, E) ∈ pd → p = q → (q, E) ∈ pd ∧
              ∀ E', (p, E') ∈ pd → E' = E := by
            intro p q E hpe hpq
            subst hpq
            refine ⟨hpe, fun E' hpe' => ?_⟩
            obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hpe
            obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hpe'
            have hi' : i < pivs.length := hpd_len ▸ hi
            have hj' : j < pivs.length := hpd_len ▸ hj
            simp only [pd, List.getElem_zip, Prod.mk.injEq] at hei hej
            have hij : i = j := (List.Nodup.getElem_inj_iff hpNd (i := i) (j := j) (hi := hi') (hj := hj')).mp
              (hei.1.trans hej.1.symm)
            subst hij
            exact hej.2.symm.trans hei.2
          refine mem_submodule_of_rref_dual _ isPiv (fun p => natToVec nbits (dualOfPivNat p))
            ?_ ?_ ?_ ?_
          · intro p hp
            have hmem := hfind_mem p hp
            have hok := hokDual _ hmem
            simp only [decide_eq_true_eq, beq_iff_eq] at hok
            have hbit := congrArg (fun n => n.testBit p.val) hok.2
            simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
              decide_true, Bool.and_eq_true] at hbit
            simp [natToVec, hbit.1]
          · intro p q hp hq hqp
            have hmem := hfind_mem p hp
            have hok := hokDual _ hmem
            simp only [decide_eq_true_eq, beq_iff_eq] at hok
            have hbit := congrArg (fun n => n.testBit q.val) hok.2
            have hq_piv : pivMask.testBit q.val = true := hq
            have hne : p.val ≠ q.val := fun h => hqp (Fin.ext h.symm)
            simp only [Nat.testBit_and, hq_piv, Bool.and_true, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, hne, decide_false] at hbit
            simp [natToVec, hbit]
          · intro f hf
            have hf_mem : f.val ∈ frees := (hisFree_mem f).mp hf
            obtain ⟨idx, hidx, hfi⟩ := List.mem_iff_getElem.mp hf_mem
            have hff_len : (frees.zip fcombs).length = frees.length := by simp [hlenF]
            have hpair_mem : (f.val, fcombs[idx]'(by omega)) ∈ frees.zip fcombs :=
              List.mem_iff_getElem.mpr ⟨idx, by rw [hff_len]; exact hidx, by simp [hfi]⟩
            have hok := hokFree _ hpair_mem
            simp only [beq_iff_eq] at hok
            let genNat := pd.foldl (fun acc x => if x.2.testBit f.val then acc ||| (1 <<< x.1) else acc) (1 <<< f.val)
            have hgen_eq : (fun i : Fin nbits =>
                if isPiv i then natToVec nbits (dualOfPivNat i) f else if i = f then 1 else 0) =
                natToVec nbits genNat := by
              have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat) (k : ℕ),
                  (l.foldl (fun a x => if x.2.testBit f.val then a ||| (1 <<< x.1) else a) acc).testBit k = true ↔
                  acc.testBit k = true ∨ ∃ E, (k, E) ∈ l ∧ E.testBit f.val = true := by
                intro l
                induction l with
                | nil => intro acc k; simp
                | cons x xs ih =>
                    intro acc k
                    simp only [List.foldl_cons, ih]
                    cases hxb : x.2.testBit f.val
                    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
                      constructor
                      · rintro (h | ⟨E, hE, hEb⟩)
                        · exact Or.inl h
                        · exact Or.inr ⟨E, Or.inr hE, hEb⟩
                      · rintro (h | ⟨E, hE | hE, hEb⟩)
                        · exact Or.inl h
                        · rcases x with ⟨xa, xb⟩
                          simp only [Prod.mk.injEq] at hE
                          simp only at hxb
                          rw [← hE.2] at hxb; rw [hEb] at hxb; contradiction
                        · exact Or.inr ⟨E, hE, hEb⟩
                    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq,
                        Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
                      constructor
                      · rintro ((h | hkx) | ⟨E, hE, hEb⟩)
                        · exact Or.inl h
                        · refine Or.inr ⟨x.2, Or.inl ?_, hxb⟩
                          cases x; simp at hkx ⊢; exact hkx.symm
                        · exact Or.inr ⟨E, Or.inr hE, hEb⟩
                      · rintro (h | ⟨E, hE | hE, hEb⟩)
                        · exact Or.inl (Or.inl h)
                        · cases x; simp only [Prod.mk.injEq] at hE
                          exact Or.inl (Or.inr hE.1.symm)
                        · exact Or.inr ⟨E, hE, hEb⟩
              funext i
              simp only [natToVec]
              by_cases hi : isPiv i = true
              · simp only [hi, ↓reduceIte]
                have hne : f.val ≠ i.val := fun h => by
                  have : i = f := Fin.ext h.symm; rw [this, hf] at hi; contradiction
                have htb : genNat.testBit i.val = (dualOfPivNat i).testBit f.val := by
                  have hiff : genNat.testBit i.val = true ↔
                      (1 <<< f.val).testBit i.val = true ∨ ∃ E, (i.val, E) ∈ pd ∧ E.testBit f.val = true :=
                    hfold pd (1 <<< f.val) i.val
                  have h1f : (1 <<< f.val).testBit i.val = false := by
                    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_false hne
                  simp only [h1f, Bool.false_eq_true, false_or] at hiff
                  have hmem := hfind_mem i hi
                  cases h1 : genNat.testBit i.val <;> cases h2 : (dualOfPivNat i).testBit f.val
                  · rfl
                  · have := hiff.mpr ⟨dualOfPivNat i, hmem, h2⟩; rw [h1] at this; contradiction
                  · obtain ⟨E, hEm, hEb⟩ := hiff.mp h1
                    have hEq := (hpd_uniq i.val i.val (dualOfPivNat i) hmem rfl).2 E hEm
                    rw [hEq, h2] at hEb; contradiction
                  · rfl
                rw [htb]
              · have hif : isPiv i = false := Bool.eq_false_iff.mpr hi
                simp only [hif, Bool.false_eq_true, ↓reduceIte]
                have hno : ∀ E, (i.val, E) ∉ pd := fun E hEm => by
                  have : i.val ∈ pivs := by
                    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hEm
                    have hj' : j < pivs.length := hpd_len ▸ hj
                    simp only [pd, List.getElem_zip, Prod.mk.injEq] at hje
                    exact List.mem_iff_getElem.mpr ⟨j, hj', hje.1⟩
                  have := (hisPiv_mem i).mpr this
                  rw [hif] at this; contradiction
                have htb : genNat.testBit i.val = decide (i = f) := by
                  have hiff : genNat.testBit i.val = true ↔
                      (1 <<< f.val).testBit i.val = true ∨ ∃ E, (i.val, E) ∈ pd ∧ E.testBit f.val = true :=
                    hfold pd (1 <<< f.val) i.val
                  have h1f : (1 <<< f.val).testBit i.val = decide (f.val = i.val) := by
                    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
                  rw [h1f] at hiff
                  cases h1 : genNat.testBit i.val <;> cases h2 : decide (i = f)
                  · rfl
                  · have hfi' : i = f := of_decide_eq_true h2
                    have := hiff.mpr (Or.inl (by simp [hfi']))
                    rw [h1] at this; contradiction
                  · rcases hiff.mp h1 with hf' | ⟨E, hEm, _⟩
                    · have : i = f := Fin.ext (of_decide_eq_true hf').symm
                      simp [this] at h2
                    · exact absurd hEm (hno E)
                  · rfl
                rw [htb]
                by_cases heq : i = f <;> simp [heq]
            rw [hgen_eq, show genNat = xorList basis (fcombs[idx]'(by omega)) 0 from hok,
                natToVec_xorList]
            refine Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          · intro p hp
            have hmem := hfind_mem p hp
            have hEd : dualOfPivNat p ∈ dual := by
              obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
              have hj' : j < pivs.length := hpd_len ▸ hj
              simp only [pd, List.getElem_zip, Prod.mk.injEq] at hje
              exact List.mem_iff_getElem.mpr ⟨j, by omega, hje.2⟩
            exact hAnn _ hEd

/-- Fixed-depth structural invariant on `SigTrie`. -/
def SigTrie.HasDepth : Nat → SigTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | n + 1, .node z o => z.HasDepth n ∧ o.HasDepth n

theorem SigTrie.hasDepth_empty (n : Nat) : SigTrie.HasDepth n .empty := by
  cases n <;> trivial

theorem SigTrie.insert_hasDepth : ∀ (bs : List Bool) (p : Nat × Nat) (t : SigTrie),
    t.HasDepth bs.length → (t.insert bs p).HasDepth bs.length
  | [], _, .empty, _ => trivial
  | [], _, .leaf _, _ => trivial
  | [], _, .node _ _, h => False.elim h
  | false :: bs, p, .empty, _ => ⟨insert_hasDepth bs p .empty (hasDepth_empty _), hasDepth_empty _⟩
  | true :: bs, p, .empty, _ => ⟨hasDepth_empty _, insert_hasDepth bs p .empty (hasDepth_empty _)⟩
  | false :: bs, p, .node z _, ⟨hz, ho⟩ => ⟨insert_hasDepth bs p z hz, ho⟩
  | true :: bs, p, .node _ o, ⟨hz, ho⟩ => ⟨hz, insert_hasDepth bs p o ho⟩
  | _ :: _, _, .leaf _, h => False.elim h

theorem SigTrie.mem_lookup_insert_self : ∀ (bs : List Bool) (p : Nat × Nat) (t : SigTrie),
    t.HasDepth bs.length → p ∈ (t.insert bs p).lookup bs
  | [], p, .empty, _ => by simp [SigTrie.insert, SigTrie.lookup]
  | [], p, .leaf _, _ => by simp [SigTrie.insert, SigTrie.lookup]
  | [], _, .node _ _, h => False.elim h
  | false :: bs, p, .empty, _ => mem_lookup_insert_self bs p .empty (hasDepth_empty _)
  | true :: bs, p, .empty, _ => mem_lookup_insert_self bs p .empty (hasDepth_empty _)
  | false :: bs, p, .node z _, ⟨hz, _⟩ => mem_lookup_insert_self bs p z hz
  | true :: bs, p, .node _ o, ⟨_, ho⟩ => mem_lookup_insert_self bs p o ho
  | _ :: _, _, .leaf _, h => False.elim h

theorem SigTrie.mem_lookup_insert_mono : ∀ (bs bs' : List Bool) (p q : Nat × Nat) (t : SigTrie),
    t.HasDepth bs.length → q ∈ t.lookup bs' → q ∈ (t.insert bs p).lookup bs'
  | _, _, _, _, .empty, _, hq => by simp [SigTrie.lookup] at hq
  | [], [], p, q, .leaf ps, _, hq => by simp [SigTrie.insert, SigTrie.lookup] at hq ⊢; exact Or.inr hq
  | [], _ :: _, _, _, .leaf _, _, hq => by simp [SigTrie.lookup] at hq
  | [], _, _, _, .node _ _, h, _ => False.elim h
  | _ :: _, _, _, _, .leaf _, h, _ => False.elim h
  | _ :: _, [], _, _, .node _ _, _, hq => by simp [SigTrie.lookup] at hq
  | false :: bs, false :: bs', p, q, .node z _, ⟨hz, _⟩, hq =>
      mem_lookup_insert_mono bs bs' p q z hz hq
  | false :: _, true :: _, _, _, .node _ _, _, hq => hq
  | true :: _, false :: _, _, _, .node _ _, _, hq => hq
  | true :: bs, true :: bs', p, q, .node _ o, ⟨_, ho⟩, hq =>
      mem_lookup_insert_mono bs bs' p q o ho hq

theorem checkListPairs_sound {hasCommon : Bool} {ps : List (Nat × Nat)}
    (h : checkListPairs hasCommon ps = true) {p1 p2 : Nat × Nat}
    (h1 : p1 ∈ ps) (h2 : p2 ∈ ps) (hne : p1 ≠ p2) :
    isValidQstarColl hasCommon p1 p2 = true ∨ isValidQstarColl hasCommon p2 p1 = true := by
  induction ps with
  | nil => simp at h1
  | cons p ps ih =>
      simp only [checkListPairs, Bool.and_eq_true, List.all_eq_true] at h
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact Or.inl (h.1 p2 h2')
      · exact Or.inr (h.1 p1 h1')
      · exact ih h.2 h1' h2'

theorem SigTrie.validQstar_sound {hasCommon : Bool} {t : SigTrie}
    (h : t.validQstar hasCommon = true) (bs : List Bool) {p1 p2 : Nat × Nat}
    (h1 : p1 ∈ t.lookup bs) (h2 : p2 ∈ t.lookup bs) (hne : p1 ≠ p2) :
    isValidQstarColl hasCommon p1 p2 = true ∨ isValidQstarColl hasCommon p2 p1 = true := by
  induction t generalizing bs with
  | empty => simp [SigTrie.lookup] at h1
  | leaf ps =>
      cases bs with
      | nil => exact checkListPairs_sound h h1 h2 hne
      | cons _ _ => simp [SigTrie.lookup] at h1
  | node z o ihz iho =>
      simp only [SigTrie.validQstar, Bool.and_eq_true] at h
      cases bs with
      | nil => simp [SigTrie.lookup] at h1
      | cons b bs =>
          cases b
          · exact ihz h.1 bs h1 h2
          · exact iho h.2 bs h1 h2

theorem checkMaskHits_sound (kMax x : Nat) (aPlanes : List (Nat × Nat))
    (pairHit : Nat → Nat → Nat → Nat → Bool) :
    ∀ n mask, n ≤ kMax → checkMaskHits kMax x aPlanes pairHit n mask = true →
      ∀ k < n, mask.testBit k = true →
        ∀ p ∈ aPlanes, pairHit p.1 p.2 x (kMax - n + k) = true
  | 0, _, _, _, k, hk, _ => by omega
  | n + 1, 0, _, _, k, _, htb => by simp at htb
  | n + 1, m + 1, hn, hchk, k, hk, htb => by
      simp only [checkMaskHits, Bool.and_eq_true] at hchk
      cases k with
      | zero =>
          have h1 : ((m + 1) &&& 1 == 1) = true := by
            rw [Nat.testBit_zero, decide_eq_true_eq] at htb
            rw [Nat.and_one_is_mod, beq_iff_eq]; exact htb
          have hok := hchk.1
          simp only [h1, ↓reduceIte, List.all_eq_true] at hok
          intro p hp
          simpa using hok p hp
      | succ k' =>
          have htb' : ((m + 1) >>> 1).testBit k' = true := by
            rw [Nat.testBit_shiftRight, add_comm 1 k']; exact htb
          have hrec := checkMaskHits_sound kMax x aPlanes pairHit n ((m + 1) >>> 1)
            (by omega) hchk.2 k' (by omega) htb'
          have heq : kMax - n + k' = kMax - (n + 1) + (k' + 1) := by omega
          simpa [heq] using hrec

theorem SigTrie.checkHits_sound (kMax allOnesK x : Nat)
    (pairHit : Nat → Nat → Nat → Nat → Bool)
    (hAll : allOnesK = (1 <<< kMax) - 1) :
    ∀ (t : SigTrie) (qTTs : List Nat) (mask : Nat),
      t.HasDepth qTTs.length →
      t.checkHits kMax allOnesK x qTTs pairHit mask = true →
      ∀ y < kMax, mask.testBit y = true →
        ∀ p ∈ t.lookup (qTTs.map (·.testBit y)), pairHit p.1 p.2 x y = true
  | .empty, _, _, _, _, _, _, _, _, hp => by simp [SigTrie.lookup] at hp
  | .leaf aPlanes, qTTs, mask, hd, hchk, y, hy, hmask, p, hp => by
      cases qTTs with
      | nil =>
          cases mask with
          | zero => simp at hmask
          | succ m =>
              have hres := checkMaskHits_sound kMax x aPlanes pairHit kMax (m + 1)
                le_rfl hchk y hy hmask p hp
              simpa using hres
      | cons _ _ => exact False.elim hd
  | .node z o, qTTs, mask, hd, hchk, y, hy, hmask, p, hp => by
      cases qTTs with
      | nil => exact False.elim hd
      | cons qtt rest =>
          cases mask with
          | zero => simp at hmask
          | succ m =>
              simp only [SigTrie.checkHits, Bool.and_eq_true] at hchk
              simp only [List.map_cons] at hp
              have hall_y : allOnesK.testBit y = true := by
                rw [hAll, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
                exact decide_eq_true hy
              cases hqy : qtt.testBit y
              · simp only [hqy, SigTrie.lookup] at hp
                have hm0 : ((m + 1) &&& (allOnesK ^^^ qtt)).testBit y = true := by
                  simp [Nat.testBit_and, Nat.testBit_xor, hmask, hall_y, hqy]
                exact checkHits_sound kMax allOnesK x pairHit hAll z rest _ hd.1 hchk.1 y hy hm0 p hp
              · simp only [hqy, SigTrie.lookup] at hp
                have hm1 : ((m + 1) &&& qtt).testBit y = true := by
                  simp [Nat.testBit_and, hmask, hqy]
                exact checkHits_sound kMax allOnesK x pairHit hAll o rest _ hd.2 hchk.2 y hy hm1 p hp


end MulMCFiniteLadder.Mul6.Core
