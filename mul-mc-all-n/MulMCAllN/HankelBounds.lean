module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# Unconditional `2n + Ω(√n)` Floor for `MC(Mul_n)`, Sharp Rectangular Hankel Rank-`≤ r` Subspace Theorem (`dim V ≤ r`), Linear Codimension-`t` `dim Q*` Scaling, & Non-Bilinear Arbitrary-Depth `deg ≤ 2` Coding Floor (Asymptotic Slope `2 / (5 - log₂ 17) ≈ 2.19169`)

Self-contained Mathlib-only Lean 4 formalization (axioms strictly
`⊆ [propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCAllN.HankelBounds

open scoped BigOperators Matrix
open Polynomial

/-! ## Section 1: Self-Contained `MCCircuit`, `polyMulF2`, Discrete-Derivative ANF, & `SlackClosed` -/

/-! ### 1.1 `ZMod 2` Arithmetic Helpers -/

lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2_mul_self (a : ZMod 2) : a * a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

lemma z2_two_eq_zero : (2 : ZMod 2) = 0 := rfl
lemma z2_four_eq_zero : (4 : ZMod 2) = 0 := rfl

lemma z2_neg_eq (a : ZMod 2) : -a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

lemma z2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, z2_neg_eq]

lemma z2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> decide

lemma mod_z2_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (a : E) : a + a = 0 := by
  have h2 : (2 : ZMod 2) • a = 0 := by rw [z2_two_eq_zero, zero_smul]
  rwa [two_smul] at h2

def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

@[simp] lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

@[simp] lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

@[simp] lemma boolToZ2_z2ToBool (a : ZMod 2) : boolToZ2 (z2ToBool a) = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp] lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

lemma boolToZ2_injective {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ### 1.2 Unrestricted Non-Bilinear `MCCircuit` Model & Binary Polynomial Multiplication `polyMulF2` -/

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) L.const

/-- One `AND` gate multiplying two arbitrary `𝔽₂`-affine combinations of the `k` existing wires. -/
structure MCGate (k : ℕ) : Type where
  left : MCAffine k
  right : MCAffine k

/-- A straight-line program of `g` `AND` gates over `n` primary Boolean inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | nil : MCProgram n 0
  | snoc {k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k)) : MCProgram n (k + 1)

def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted non-bilinear `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Binary polynomial multiplication `Mul_{na, nb} : 𝔽₂^{na + nb} → 𝔽₂^{na + nb - 1}`. -/
def polyMulF2 (na nb : ℕ) (x : Fin (na + nb) → Bool) : Fin (na + nb - 1) → Bool :=
  fun k =>
    (List.finRange na).foldl
      (fun acc i =>
        if h : i.val ≤ k.val ∧ k.val - i.val < nb then
          xor acc (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩ &&
                   x ⟨na + (k.val - i.val), Nat.add_lt_add_left h.2 na⟩)
        else acc)
      false

abbrev polyMulF2Sym (n : ℕ) := polyMulF2 n n

/-! ### 1.3 Boolean Function Algebra `F2Fun E`, Discrete Derivatives, `IsAff`, `IsQuad`, & `polarForm` -/

abbrev F2Fun (E : Type) := E → ZMod 2

lemma f2fun_add_self {E : Type} (f : F2Fun E) : f + f = 0 := by
  funext x; exact z2_add_self (f x)

lemma f2fun_mul_self {E : Type} (f : F2Fun E) : f * f = f := by
  funext x; exact z2_mul_self (f x)

lemma f2fun_sub_eq_add {E : Type} (f g : F2Fun E) : f - g = f + g := by
  funext x; exact z2_sub_eq_add (f x) (g x)

/-- Discrete directional derivative `(Δ_a f)(x) = f(x + a) + f(x)` over `𝔽₂`. -/
def f2Deriv {E : Type} [AddCommGroup E] (a : E) (f : F2Fun E) : F2Fun E :=
  fun x => f (x + a) + f x

lemma f2Deriv_add {E : Type} [AddCommGroup E] (a : E) (f g : F2Fun E) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by
  funext x; simp only [f2Deriv, Pi.add_apply]; ring

lemma f2Deriv_const {E : Type} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ : E => c) = 0 := by
  funext x; simp [f2Deriv]

lemma f2Deriv_mul {E : Type} [AddCommGroup E] (a : E) (f g : F2Fun E) :
    f2Deriv a (f * g) = f2Deriv a f * g + f * f2Deriv a g + f2Deriv a f * f2Deriv a g := by
  funext x
  simp only [f2Deriv, Pi.mul_apply, Pi.add_apply]
  rcases z2_eq_zero_or_one (f x) with hfx | hfx <;>
  rcases z2_eq_zero_or_one (f (x + a)) with hfa | hfa <;>
  rcases z2_eq_zero_or_one (g x) with hgx | hgx <;>
  rcases z2_eq_zero_or_one (g (x + a)) with hga | hga <;>
  simp [hfx, hfa, hgx, hga]

lemma f2Deriv_comm {E : Type} [AddCommGroup E] (a b : E) (f : F2Fun E) :
    f2Deriv a (f2Deriv b f) = f2Deriv b (f2Deriv a f) := by
  funext x; simp only [f2Deriv, add_assoc, add_comm a b]; ring

/-- Affine functions `E → ZMod 2`: linear functional plus constant. -/
def affineSubspace (E : Type) [AddCommGroup E] [Module (ZMod 2) E] :
    Submodule (ZMod 2) (F2Fun E) where
  carrier := { f | ∃ (ℓ : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = ℓ x + c }
  add_mem' := by
    rintro f g ⟨ℓ₁, c₁, h₁⟩ ⟨ℓ₂, c₂, h₂⟩
    refine ⟨ℓ₁ + ℓ₂, c₁ + c₂, fun x => ?_⟩
    simp only [Pi.add_apply, LinearMap.add_apply, h₁ x, h₂ x]; ring
  zero_mem' := ⟨0, 0, fun x => by simp⟩
  smul_mem' := by
    rintro r f ⟨ℓ, c, h⟩
    refine ⟨r • ℓ, r * c, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, h x]; ring

/-- Purely quadratic + affine functions (`deg_ANF ≤ 2`): all 3rd discrete derivatives vanish. -/
def IsQuad {E : Type} [AddCommGroup E] (f : F2Fun E) : Prop :=
  ∀ a b c : E, f2Deriv a (f2Deriv b (f2Deriv c f)) = 0

/-- Polar bilinear form `B_f(a, b) = f(a + b) + f(a) + f(b) + f(0)` of a function `f`. -/
def polarVal {E : Type} [AddCommGroup E] (f : F2Fun E) (a b : E) : ZMod 2 :=
  f (a + b) + f a + f b + f 0

lemma isQuad_iff_deriv2_const {E : Type} [AddCommGroup E] (f : F2Fun E) :
    IsQuad f ↔ ∀ a b x : E, f2Deriv a (f2Deriv b f) x = polarVal f a b := by
  constructor
  · intro h a b x
    have h0 : f2Deriv x (f2Deriv a (f2Deriv b f)) 0 = 0 := congrFun (h x a b) 0
    simp only [f2Deriv, zero_add] at h0
    have heq := (z2_eq_iff_add_eq_zero _ _).mpr h0
    simpa [f2Deriv, polarVal, add_comm, add_left_comm, add_assoc] using heq
  · intro h a b c
    funext x
    change f2Deriv b (f2Deriv c f) (x + a) + f2Deriv b (f2Deriv c f) x = 0
    rw [h b c (x + a), h b c x, z2_add_self]

lemma polarVal_self {E : Type} [AddCommGroup E] [Module (ZMod 2) E] (f : F2Fun E) (a : E) :
    polarVal f a a = 0 := by
  simp only [polarVal, mod_z2_add_self a]
  rcases z2_eq_zero_or_one (f 0) with hf0 | hf0 <;>
  rcases z2_eq_zero_or_one (f a) with hfa | hfa <;>
  simp [hf0, hfa]

lemma polarVal_symm {E : Type} [AddCommGroup E] (f : F2Fun E) (a b : E) :
    polarVal f a b = polarVal f b a := by
  simp only [polarVal, add_comm a b]; ring

lemma polarVal_add_left {E : Type} [AddCommGroup E] {f : F2Fun E} (hf : IsQuad f) (a₁ a₂ b : E) :
    polarVal f (a₁ + a₂) b = polarVal f a₁ b + polarVal f a₂ b := by
  have hc := (isQuad_iff_deriv2_const f).mp hf
  have h1 := hc a₂ b a₁
  simp only [f2Deriv] at h1
  have h2 : polarVal f (a₁ + a₂) b + polarVal f a₁ b =
      (f (a₁ + a₂ + b) + f (a₁ + a₂)) + (f (a₁ + b) + f a₁) := by
    simp only [polarVal]
    rcases z2_eq_zero_or_one (f (a₁ + a₂ + b)) with h1' | h1' <;>
    rcases z2_eq_zero_or_one (f (a₁ + a₂)) with h2' | h2' <;>
    rcases z2_eq_zero_or_one (f (a₁ + b)) with h3' | h3' <;>
    rcases z2_eq_zero_or_one (f a₁) with h4' | h4' <;>
    rcases z2_eq_zero_or_one (f b) with h5' | h5' <;>
    rcases z2_eq_zero_or_one (f 0) with h6' | h6' <;>
    simp [h1', h2', h3', h4', h5', h6']
  have hsum : polarVal f (a₁ + a₂) b + polarVal f a₁ b = polarVal f a₂ b := by rw [h2, h1]
  calc polarVal f (a₁ + a₂) b
      = polarVal f (a₁ + a₂) b + (polarVal f a₁ b + polarVal f a₁ b) := by simp
    _ = (polarVal f (a₁ + a₂) b + polarVal f a₁ b) + polarVal f a₁ b := by rw [add_assoc]
    _ = polarVal f a₂ b + polarVal f a₁ b := by rw [hsum]
    _ = polarVal f a₁ b + polarVal f a₂ b := add_comm _ _

/-- The alternating bilinear polar form `E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2` of any `IsQuad f`. -/
def polarForm {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {f : F2Fun E} (hf : IsQuad f) :
    E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 where
  toFun a :=
    { toFun := fun b => polarVal f a b
      map_add' := fun b₁ b₂ => by
        rw [polarVal_symm f a (b₁ + b₂), polarVal_add_left hf b₁ b₂ a,
            polarVal_symm f b₁ a, polarVal_symm f b₂ a]
      map_smul' := fun r b => by
        rcases z2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul, polarVal, add_zero, smul_eq_mul]
          ring_nf; simp [z2_two_eq_zero]
        · simp }
  map_add' a₁ a₂ := by
    ext b; exact polarVal_add_left hf a₁ a₂ b
  map_smul' r a := by
    ext b
    rcases z2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul, LinearMap.coe_mk, AddHom.coe_mk, polarVal, zero_add]
      ring_nf; simp [z2_two_eq_zero]
    · simp

lemma isQuad_affine {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {f : F2Fun E}
    (hf : f ∈ affineSubspace E) : IsQuad f := by
  rcases hf with ⟨ℓ, c, h⟩
  rw [isQuad_iff_deriv2_const]
  intro a b x
  simp only [f2Deriv, polarVal, h, map_add, map_zero]
  ring_nf; simp [z2_two_eq_zero, z2_four_eq_zero]

lemma isQuad_add {E : Type} [AddCommGroup E] {f g : F2Fun E} (hf : IsQuad f) (hg : IsQuad g) :
    IsQuad (f + g) := by
  intro a b c
  rw [f2Deriv_add, f2Deriv_add, f2Deriv_add, hf a b c, hg a b c, add_zero]

lemma isQuad_zero {E : Type} [AddCommGroup E] : IsQuad (0 : F2Fun E) := by
  intro a b c; funext x; simp [f2Deriv]

lemma isQuad_of_polarVal_zero_mem_affine {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f : F2Fun E} (h : ∀ a b, polarVal f a b = 0) : f ∈ affineSubspace E := by
  refine ⟨{
    toFun := fun x => f x + f 0
    map_add' := fun a b => by
      have hab := h a b
      simp only [polarVal] at hab
      rw [z2_eq_iff_add_eq_zero]
      rcases z2_eq_zero_or_one (f (a + b)) with h1 | h1 <;>
      rcases z2_eq_zero_or_one (f a) with h2 | h2 <;>
      rcases z2_eq_zero_or_one (f b) with h3 | h3 <;>
      rcases z2_eq_zero_or_one (f 0) with h4 | h4 <;>
      simp_all
    map_smul' := fun r x => by
      rcases z2_eq_zero_or_one r with rfl | rfl <;> simp
  }, f 0, fun x => by simp [add_assoc]⟩

lemma polarVal_zero_of_mem_affine {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f : F2Fun E} (hf : f ∈ affineSubspace E) (a b : E) : polarVal f a b = 0 := by
  rcases hf with ⟨ℓ, c, h⟩
  simp only [polarVal, h, map_add, map_zero]
  ring_nf; simp [z2_two_eq_zero, z2_four_eq_zero]

lemma mem_affine_iff_polarVal_zero {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (f : F2Fun E) : f ∈ affineSubspace E ↔ ∀ a b, polarVal f a b = 0 :=
  ⟨polarVal_zero_of_mem_affine, isQuad_of_polarVal_zero_mem_affine⟩

/-- Submodule of degree-`≤ 2` Boolean functions on `E`. -/
def quadSubspace (E : Type) [AddCommGroup E] [Module (ZMod 2) E] :
    Submodule (ZMod 2) (F2Fun E) where
  carrier := { f | IsQuad f }
  add_mem' := isQuad_add
  zero_mem' := isQuad_zero
  smul_mem' := by
    rintro r f hf
    rcases z2_eq_zero_or_one r with rfl | rfl
    · simpa using isQuad_zero
    · simpa using hf

lemma affineSubspace_le_quadSubspace (E : Type) [AddCommGroup E] [Module (ZMod 2) E] :
    affineSubspace E ≤ quadSubspace E :=
  fun _ hf => isQuad_affine hf

/-- Product of two affine functions is `IsQuad`, with rank-`≤ 2` polar form. -/
lemma isQuad_mul_affine {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {u v : F2Fun E} (hu : u ∈ affineSubspace E) (hv : v ∈ affineSubspace E) :
    IsQuad (u * v) := by
  rcases hu with ⟨ℓ₁, c₁, hu⟩
  rcases hv with ⟨ℓ₂, c₂, hv⟩
  rw [isQuad_iff_deriv2_const]
  intro a b x
  simp only [f2Deriv, polarVal, Pi.mul_apply, hu, hv, map_add, map_zero]
  ring_nf; simp [z2_two_eq_zero, z2_four_eq_zero]

/-- Alternating rank of an alternating bilinear form `B : E →ₗ E →ₗ ZMod 2`. -/
noncomputable def altRank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range B)

/-- Alternating rank of any quadratic function `f ∈ quadSubspace E`. -/
noncomputable def quadRank {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f : F2Fun E} (hf : IsQuad f) : ℕ :=
  altRank (polarForm hf)

lemma polarVal_add {E : Type} [AddCommGroup E] (f g : F2Fun E) (a b : E) :
    polarVal (f + g) a b = polarVal f a b + polarVal g a b := by
  simp only [polarVal, Pi.add_apply]; ring

lemma polarForm_add {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : F2Fun E} (hf : IsQuad f) (hg : IsQuad g) :
    polarForm (isQuad_add hf hg) = polarForm hf + polarForm hg := by
  ext a b; exact polarVal_add f g a b

lemma finrank_span_pair_le_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u v : V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set V)) ≤ 2 := by
  let ψ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => c 0 • u + c 1 • v
      map_add' := fun a b => by simp [add_smul]; abel
      map_smul' := fun r a => by simp [smul_add, smul_smul] }
  have hle : Submodule.span (ZMod 2) ({u, v} : Set V) ≤ LinearMap.range ψ := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · exact ⟨![1, 0], by simp [ψ]⟩
    · exact ⟨![0, 1], by simp [ψ]⟩
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set V))
      ≤ Module.finrank (ZMod 2) (LinearMap.range ψ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) (Fin 2 → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = 2 := by simp

lemma finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u : V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set V)) ≤ 1 := by
  let ψ : ZMod 2 →ₗ[ZMod 2] V := LinearMap.toSpanSingleton (ZMod 2) V u
  have hle : Submodule.span (ZMod 2) ({u} : Set V) ≤ LinearMap.range ψ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨1, by simp [ψ]⟩
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set V))
      ≤ Module.finrank (ZMod 2) (LinearMap.range ψ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_range_le ψ
    _ = 1 := Module.finrank_self (ZMod 2)

lemma altRank_add_le {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    altRank (B₁ + B₂) ≤ altRank B₁ + altRank B₂ := by
  unfold altRank
  have hle : LinearMap.range (B₁ + B₂) ≤ LinearMap.range B₁ ⊔ LinearMap.range B₂ := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self B₁ x) (LinearMap.mem_range_self B₂ x)
  calc Module.finrank (ZMod 2) (LinearMap.range (B₁ + B₂))
      ≤ Module.finrank (ZMod 2) (LinearMap.range B₁ ⊔ LinearMap.range B₂ : Submodule (ZMod 2) _) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range B₁) +
          Module.finrank (ZMod 2) (LinearMap.range B₂) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range B₁) (LinearMap.range B₂)
        omega

lemma altRank_eq_zero_iff {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    altRank B = 0 ↔ B = 0 := by
  unfold altRank
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

lemma altRank_mul_affine_le_two {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {u v : F2Fun E} (hu : u ∈ affineSubspace E) (hv : v ∈ affineSubspace E) :
    quadRank (isQuad_mul_affine hu hv) ≤ 2 := by
  rcases hu with ⟨ℓ₁, c₁, hu'⟩
  rcases hv with ⟨ℓ₂, c₂, hv'⟩
  unfold quadRank altRank
  have hle : LinearMap.range (polarForm (isQuad_mul_affine ⟨ℓ₁, c₁, hu'⟩ ⟨ℓ₂, c₂, hv'⟩)) ≤
      Submodule.span (ZMod 2) ({ℓ₁, ℓ₂} : Set (E →ₗ[ZMod 2] ZMod 2)) := by
    rintro _ ⟨a, rfl⟩
    have hEq : polarForm (isQuad_mul_affine ⟨ℓ₁, c₁, hu'⟩ ⟨ℓ₂, c₂, hv'⟩) a =
        ℓ₂ a • ℓ₁ + ℓ₁ a • ℓ₂ := by
      ext b
      simp only [polarForm, LinearMap.coe_mk, AddHom.coe_mk, polarVal, Pi.mul_apply,
        hu', hv', map_add, map_zero, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring_nf; simp [z2_two_eq_zero, z2_four_eq_zero]
    rw [hEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact le_trans (Submodule.finrank_mono hle) (finrank_span_pair_le_two ℓ₁ ℓ₂)

/-! ### 1.4 Multiplicative Closure, `SlackClosed s`, & `k`-Fold Homomorphism Drop-by-1 -/

/-- A subspace `V` is multiplicatively closed inside `A` iff `u, v ∈ V, u * v ∈ A → u * v ∈ V`. -/
def IsMulClosedIn {E : Type} (A V : Submodule (ZMod 2) (F2Fun E)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u * v ∈ A → u * v ∈ V

/-- A sequence of `m` multiplicative `AND`-gate steps starting from `affineSubspace E`. -/
inductive GateChain {E : Type} [AddCommGroup E] [Module (ZMod 2) E] :
    ℕ → Submodule (ZMod 2) (F2Fun E) → Prop where
  | nil : GateChain 0 (affineSubspace E)
  | step {m : ℕ} {W : Submodule (ZMod 2) (F2Fun E)} (hW : GateChain m W)
      {u v : F2Fun E} (hu : u ∈ W) (hv : v ∈ W) :
      GateChain (m + 1) (W ⊔ Submodule.span (ZMod 2) {u * v})

lemma gateChain_affine_le {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {m : ℕ} {W : Submodule (ZMod 2) (F2Fun E)} (h : GateChain m W) :
    affineSubspace E ≤ W := by
  induction h with
  | nil => exact le_rfl
  | step _ _ _ ih => exact le_trans ih le_sup_left

lemma gateChain_finrank_le {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {m : ℕ} {W : Submodule (ZMod 2) (F2Fun E)} (h : GateChain m W) :
    Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (affineSubspace E) + m := by
  induction h with
  | nil => simp
  | @step m' W' _ u' v' _ _ ih =>
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' (Submodule.span (ZMod 2) {u' * v'})
      have hspan := finrank_span_singleton_le_one (u' * v')
      omega

/-- `SlackClosed s A` holds iff NO `GateChain` generating `A` satisfies `dim W ≤ dim A + s`. -/
def SlackClosed {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (s : ℕ) (A : Submodule (ZMod 2) (F2Fun E)) : Prop :=
  ∀ m W, GateChain m W → A ≤ W → Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) A + s → False

/-- Pullback of a Boolean function along an affine map `x ↦ x₀ + L x`. -/
def pullAff {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) : F2Fun E →ₗ[ZMod 2] F2Fun E' where
  toFun f := fun y => f (x₀ + L y)
  map_add' _ _ := by funext y; rfl
  map_smul' _ _ := by funext y; rfl

lemma pullAff_mul {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) (f g : F2Fun E) :
    pullAff x₀ L (f * g) = pullAff x₀ L f * pullAff x₀ L g := rfl

lemma pullAff_mem_affine {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) {f : F2Fun E} (hf : f ∈ affineSubspace E) :
    pullAff x₀ L f ∈ affineSubspace E' := by
  rcases hf with ⟨ℓ, c, h⟩
  refine ⟨ℓ.comp L, ℓ x₀ + c, fun y => ?_⟩
  simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, h, map_add, LinearMap.comp_apply]
  ring

lemma pullAff_isQuad {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) {f : F2Fun E} (hf : IsQuad f) :
    IsQuad (pullAff x₀ L f) := by
  intro a b c
  funext y
  have h := congrFun (hf (L a) (L b) (L c)) (x₀ + L y)
  simpa [f2Deriv, pullAff, map_add, add_assoc] using h

lemma pullAff_polarVal {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) {f : F2Fun E} (hf : IsQuad f) (a b : E') :
    polarVal (pullAff x₀ L f) a b = polarVal f (L a) (L b) := by
  have hc := (isQuad_iff_deriv2_const f).mp hf
  have h := hc (L a) (L b) x₀
  simpa [f2Deriv, pullAff, polarVal, map_add, add_assoc, add_comm, add_left_comm] using h

/-- Pushing a `GateChain` forward under `pullAff x₀ L` produces a `GateChain` on `E'`. -/
lemma gateChain_pullAff {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) {m : ℕ} {W : Submodule (ZMod 2) (F2Fun E)}
    (h : GateChain m W) :
    GateChain m ((affineSubspace E') ⊔ W.map (pullAff x₀ L)) := by
  induction h with
  | nil =>
      have hle : (affineSubspace E).map (pullAff x₀ L) ≤ affineSubspace E' := by
        rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine x₀ L hf
      rw [sup_eq_left.mpr hle]
      exact GateChain.nil
  | @step m' W' _ u' v' hu hv ih =>
      have h1 : pullAff x₀ L u' ∈ (affineSubspace E') ⊔ W'.map (pullAff x₀ L) :=
        Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
      have h2 : pullAff x₀ L v' ∈ (affineSubspace E') ⊔ W'.map (pullAff x₀ L) :=
        Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)
      have hstep := GateChain.step ih h1 h2
      have hEq : ((affineSubspace E') ⊔ W'.map (pullAff x₀ L)) ⊔
          Submodule.span (ZMod 2) {pullAff x₀ L u' * pullAff x₀ L v'} =
          (affineSubspace E') ⊔ (W' ⊔ Submodule.span (ZMod 2) {u' * v'}).map (pullAff x₀ L) := by
        rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, ← pullAff_mul, sup_assoc]
      rwa [← hEq]

lemma finrank_map_eq_of_inj {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W) (hf : Function.Injective f) (S : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (S.map f) = Module.finrank (ZMod 2) S :=
  (Submodule.equivMapOfInjective f hf S).symm.finrank_eq

/-- Dimension bound for a pushforward `affineSubspace E' ⊔ W.map φ` when one element
`g ∈ W \ A` maps into `A' := affineSubspace E' ⊔ A.map φ`. -/
lemma finrank_pushforward_drop_by_one {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddCommGroup E'] [Module (ZMod 2) E'] [Fintype E']
    (φ : F2Fun E →ₗ[ZMod 2] F2Fun E')
    {A W : Submodule (ZMod 2) (F2Fun E)} (hAW : A ≤ W)
    {g : F2Fun E} (hgW : g ∈ W) (hgA : g ∉ A)
    (hgMap : φ g ∈ (affineSubspace E') ⊔ A.map φ)
    {s : ℕ} (hdim : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) A + (s + 1)) :
    Module.finrank (ZMod 2) ↥((affineSubspace E') ⊔ W.map φ) ≤
      Module.finrank (ZMod 2) ↥((affineSubspace E') ⊔ A.map φ) + s := by
  let A' : Submodule (ZMod 2) (F2Fun E') := (affineSubspace E') ⊔ A.map φ
  let W' : Submodule (ZMod 2) (F2Fun E') := (affineSubspace E') ⊔ W.map φ
  let ψ : W →ₗ[ZMod 2] (F2Fun E' ⧸ A') := (Submodule.mkQ A').comp (φ.comp W.subtype)
  let A_in_W : Submodule (ZMod 2) W := A.comap W.subtype
  let Ag_in_W : Submodule (ZMod 2) W := A_in_W ⊔ Submodule.span (ZMod 2) {⟨g, hgW⟩}
  have hker : Ag_in_W ≤ LinearMap.ker ψ := by
    apply sup_le
    · rintro ⟨x, hxW⟩ hxA
      change (Submodule.mkQ A') (φ x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hxA)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change (Submodule.mkQ A') (φ g) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hgMap
  have hAg_gt : Module.finrank (ZMod 2) A + 1 ≤ Module.finrank (ZMod 2) Ag_in_W := by
    have hA_eq : Module.finrank (ZMod 2) A_in_W = Module.finrank (ZMod 2) A := by
      have hmap : A_in_W.map W.subtype = A := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hAW]
      have h1 := finrank_map_eq_of_inj W.subtype W.injective_subtype A_in_W
      rw [hmap] at h1
      exact h1.symm
    have hlt : A_in_W < Ag_in_W := by
      apply lt_of_le_of_ne le_sup_left
      intro heq
      have hmem : (⟨g, hgW⟩ : W) ∈ A_in_W := heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
      exact hgA hmem
    have hlt_fr := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hrange : LinearMap.range ψ = W'.map (Submodule.mkQ A') := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hxW⟩, rfl⟩
      exact ⟨φ x, Submodule.mem_sup_right (Submodule.mem_map_of_mem hxW), rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, ⟨x, hxW, rfl⟩, rfl⟩
      refine ⟨⟨x, hxW⟩, ?_⟩
      change (Submodule.mkQ A') (φ x) = (Submodule.mkQ A') (y₁ + φ x)
      rw [map_add]
      have hzero : (Submodule.mkQ A') y₁ = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_left hy₁
      rw [hzero, zero_add]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hker_ge : Module.finrank (ZMod 2) A + 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker ψ) :=
    le_trans hAg_gt (Submodule.finrank_mono hker)
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ s := by omega
  have hA'W' : A' ≤ W' := sup_le_sup_left (Submodule.map_mono hAW) _
  let qmap : W' →ₗ[ZMod 2] (F2Fun E' ⧸ A') := (Submodule.mkQ A').comp W'.subtype
  have hq_rn := LinearMap.finrank_range_add_finrank_ker qmap
  have hq_range : LinearMap.range qmap = W'.map (Submodule.mkQ A') := by
    ext z; simp [qmap]
  have hq_ker : Module.finrank (ZMod 2) (LinearMap.ker qmap) = Module.finrank (ZMod 2) A' := by
    have hk : (LinearMap.ker qmap).map W'.subtype = A' := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, qmap, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy
      · intro hy; exact ⟨⟨y, hA'W' hy⟩, hy, rfl⟩
    have h1 := finrank_map_eq_of_inj W'.subtype W'.injective_subtype (LinearMap.ker qmap)
    rw [hk] at h1
    exact h1.symm
  rw [hq_range, ← hrange, hq_ker] at hq_rn
  change Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) A' + s
  omega

/-- First escape gate outside a multiplicatively closed subspace `V ≤ A` along any `GateChain`. -/
lemma gateChain_exists_first_escape {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {A V : Submodule (ZMod 2) (F2Fun E)} (hAffV : affineSubspace E ≤ V)
    (hClosed : IsMulClosedIn A V)
    {m : ℕ} {W : Submodule (ZMod 2) (F2Fun E)} (hChain : GateChain m W)
    (hNotLe : ¬ W ≤ V) :
    ∃ u ∈ V, ∃ v ∈ V, u * v ∈ W ∧ u * v ∉ A := by
  induction hChain with
  | nil => exact absurd hAffV hNotLe
  | step hPrev hu hv ih =>
      rename_i m' W' u' v'
      by_cases hW'V : W' ≤ V
      · have huV : u' ∈ V := hW'V hu
        have hvV : v' ∈ V := hW'V hv
        have huvW : u' * v' ∈ W' ⊔ Submodule.span (ZMod 2) {u' * v'} :=
          Submodule.mem_sup_right (Submodule.subset_span rfl)
        have huvNotV : u' * v' ∉ V := by
          intro hmem
          apply hNotLe
          apply sup_le hW'V
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact hmem
        have huvNotA : u' * v' ∉ A := fun hA => huvNotV (hClosed u' huV v' hvV hA)
        exact ⟨u', huV, v', hvV, huvW, huvNotA⟩
      · rcases ih hW'V with ⟨u, huV, v, hvV, huvW', huvNotA⟩
        exact ⟨u, huV, v, hvV, Submodule.mem_sup_left huvW', huvNotA⟩

/-- **Inductive `k`-Fold Homomorphism Drop-by-1 Lemma.** -/
theorem slackClosed_succ_of_restrict {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {A Vstar : Submodule (ZMod 2) (F2Fun E)}
    (hAffV : affineSubspace E ≤ Vstar)
    (hProper : ¬ A ≤ Vstar) (hClosed : IsMulClosedIn A Vstar)
    (s : ℕ)
    (hStep : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u * v ∉ A →
      ∃ (E' : Type) (_ : AddCommGroup E') (_ : Module (ZMod 2) E') (_ : Fintype E')
        (x₀ : E) (L : E' →ₗ[ZMod 2] E),
        pullAff x₀ L (u * v) ∈ (affineSubspace E') ⊔ A.map (pullAff x₀ L) ∧
        SlackClosed s ((affineSubspace E') ⊔ A.map (pullAff x₀ L))) :
    SlackClosed (s + 1) A := by
  intro m W hChain hAW hdim
  have hWNotV : ¬ W ≤ Vstar := fun hWV => hProper (le_trans hAW hWV)
  rcases gateChain_exists_first_escape hAffV hClosed hChain hWNotV with
    ⟨u, hu, v, hv, huvW, huvNotA⟩
  rcases hStep u hu v hv huvNotA with ⟨E', _, _, _, x₀, L, huvMap, hSlack⟩
  have hChain' := gateChain_pullAff x₀ L hChain
  have hA'W' : (affineSubspace E') ⊔ A.map (pullAff x₀ L) ≤
      (affineSubspace E') ⊔ W.map (pullAff x₀ L) :=
    sup_le_sup_left (Submodule.map_mono hAW) _
  have hdim' := finrank_pushforward_drop_by_one (pullAff x₀ L) hAW huvW huvNotA huvMap hdim
  exact hSlack m _ hChain' hA'W' hdim'

/-! ### 1.5 Bridge from `MCCircuit d m` to `GateChain` & `SlackClosed` -/

/-- Convert `F : (Fin d → Bool) → Fin m → Bool` into its `ZMod 2` ambient subspace on `Fin d → ZMod 2`. -/
def ambientSubspace {d m : ℕ} (F : (Fin d → Bool) → Fin m → Bool) :
    Submodule (ZMod 2) (F2Fun (Fin d → ZMod 2)) :=
  (affineSubspace (Fin d → ZMod 2)) ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin m =>
      fun x : Fin d → ZMod 2 => boolToZ2 (F (fun i => z2ToBool (x i)) j))

lemma foldl_xor_boolToZ2 {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    boolToZ2 (l.foldl (fun acc a => xor acc (f a)) init) =
      boolToZ2 init + (l.map (fun a => boolToZ2 (f a))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma mcAffine_eval_mem {d k : ℕ} {W : Submodule (ZMod 2) (F2Fun (Fin d → ZMod 2))}
    (hAff : affineSubspace (Fin d → ZMod 2) ≤ W)
    (w : (Fin d → Bool) → Fin k → Bool)
    (hw : ∀ i : Fin k, (fun x : Fin d → ZMod 2 => boolToZ2 (w (fun j => z2ToBool (x j)) i)) ∈ W)
    (L : MCAffine k) :
    (fun x : Fin d → ZMod 2 => boolToZ2 (L.eval (w (fun j => z2ToBool (x j))))) ∈ W := by
  have hEq : (fun x : Fin d → ZMod 2 => boolToZ2 (L.eval (w (fun j => z2ToBool (x j))))) =
      (fun _ => boolToZ2 L.const) +
        ∑ i : Fin k, boolToZ2 (L.mask i) •
          (fun x : Fin d → ZMod 2 => boolToZ2 (w (fun j => z2ToBool (x j)) i)) := by
    funext x
    simp only [MCAffine.eval, foldl_xor_boolToZ2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, boolToZ2_and]
    rw [Fin.sum_univ_def]
  rw [hEq]
  refine Submodule.add_mem W (hAff ⟨0, boolToZ2 L.const, fun _ => by simp⟩) ?_
  exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (hw i)

lemma mcProgram_exists_gateChain {d k : ℕ} (P : MCProgram d k) :
    ∃ W : Submodule (ZMod 2) (F2Fun (Fin d → ZMod 2)),
      GateChain k W ∧
      ∀ i : Fin (d + k),
        (fun x : Fin d → ZMod 2 => boolToZ2 (P.evalWires (fun j => z2ToBool (x j)) i)) ∈ W := by
  induction P with
  | nil =>
      refine ⟨affineSubspace (Fin d → ZMod 2), GateChain.nil, fun i => ?_⟩
      refine ⟨LinearMap.proj (Fin.cast (Nat.add_zero d) i), 0, fun x => ?_⟩
      simp [MCProgram.evalWires]
  | @snoc k' prev gate ih =>
      rcases ih with ⟨W, hChain, hWires⟩
      have hAff := gateChain_affine_le hChain
      have hu := mcAffine_eval_mem hAff prev.evalWires hWires gate.left
      have hv := mcAffine_eval_mem hAff prev.evalWires hWires gate.right
      refine ⟨W ⊔ Submodule.span (ZMod 2) {_ * _}, GateChain.step hChain hu hv, fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · have hEq : (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) (Fin.last (d + k')))) =
            (fun x : Fin d → ZMod 2 => boolToZ2 (gate.left.eval (prev.evalWires (fun j => z2ToBool (x j))))) *
            (fun x : Fin d → ZMod 2 => boolToZ2 (gate.right.eval (prev.evalWires (fun j => z2ToBool (x j))))) := by
          funext x; simp [MCProgram.evalWires]
        change (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) (Fin.last (d + k')))) ∈ _
        rw [hEq]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      · intro j
        have hEq : (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) j.castSucc)) =
            (fun x : Fin d → ZMod 2 => boolToZ2 (prev.evalWires (fun j => z2ToBool (x j)) j)) := by
          funext x; simp [MCProgram.evalWires]
        change (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) j.castSucc)) ∈ _
        rw [hEq]
        exact Submodule.mem_sup_left (hWires j)

/-- **Master `SlackClosed` → `MCCircuit.mcSize` Bridge:**
If `SlackClosed s (ambientSubspace F)` holds and `r₁ + dim(Aff_d) ≤ dim(ambientSubspace F)`,
then every `MCCircuit` computing `F` has `r₁ + s + 1 ≤ C.mcSize`. -/
theorem mc_ge_of_slackClosed {d m s r₁ : ℕ} {F : (Fin d → Bool) → Fin m → Bool}
    (hSlack : SlackClosed s (ambientSubspace F))
    (hr₁ : Module.finrank (ZMod 2) (affineSubspace (Fin d → ZMod 2)) + r₁ ≤
      Module.finrank (ZMod 2) (ambientSubspace F))
    (C : MCCircuit d m) (hC : C.computes F) :
    r₁ + s + 1 ≤ C.mcSize := by
  by_contra hlt
  push Not at hlt
  rcases mcProgram_exists_gateChain C.prog with ⟨W, hChain, hWires⟩
  have hAffW := gateChain_affine_le hChain
  have hAW : ambientSubspace F ≤ W := by
    apply sup_le hAffW
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hEq : (fun x : Fin d → ZMod 2 => boolToZ2 (F (fun i => z2ToBool (x i)) j)) =
        (fun x : Fin d → ZMod 2 => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
      funext x
      have hx := congrFun (hC (fun i => z2ToBool (x i))) j
      exact congrArg boolToZ2 hx.symm
    rw [hEq]
    exact mcAffine_eval_mem hAffW C.prog.evalWires hWires (C.outputs j)
  have hdimW := gateChain_finrank_le hChain
  exact hSlack C.mcSize W hChain hAW (by omega)

/-! ## Section 2: Sharp Quadratic-Product Rigidity (Theorem 62.1) & Base-Depth `SlackClosed 1` (Theorem 62.1b) -/

/-! ### 2.1 Alternating Bilinear Forms: Codim-1 Interlacing & Symplectic Evenness -/

/-- Diamond-free rank-nullity on a submodule `S ≤ V` via a direct-sum complement. -/
lemma finrank_map_add_finrank_inf_ker {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (S : Submodule (ZMod 2) V) (f : V →ₗ[ZMod 2] W) :
    Module.finrank (ZMod 2) (S.map f) + Module.finrank (ZMod 2) ↥(S ⊓ LinearMap.ker f) =
      Module.finrank (ZMod 2) S := by
  rcases Submodule.exists_isCompl S with ⟨C, hC⟩
  let p : V →ₗ[ZMod 2] V := S.subtype.comp (S.projectionOnto C hC)
  let g : V →ₗ[ZMod 2] W := f.comp p
  have hpS : ∀ x ∈ S, p x = x := fun x hx => by
    change (S.projectionOnto C hC x : V) = x
    have := Submodule.projectionOnto_apply_left hC ⟨x, hx⟩
    exact congrArg Subtype.val this
  have hpC : ∀ y ∈ C, p y = 0 := fun y hy => by
    change (S.projectionOnto C hC y : V) = 0
    have := Submodule.projectionOnto_apply_right hC ⟨y, hy⟩
    exact congrArg Subtype.val this
  have hpMem : ∀ x : V, p x ∈ S := fun x => (S.projectionOnto C hC x).2
  have hrange : LinearMap.range g = S.map f := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨p x, hpMem x, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, by simp [g, hpS x hx]⟩
  have hker : LinearMap.ker g = (S ⊓ LinearMap.ker f) ⊔ C := by
    apply le_antisymm
    · intro x hx
      have hpx_ker : p x ∈ S ⊓ LinearMap.ker f := ⟨hpMem x, hx⟩
      have htop : x ∈ S ⊔ C := hC.sup_eq_top.symm ▸ trivial
      rcases Submodule.mem_sup.mp htop with ⟨s, hs, c, hc, rfl⟩
      have hpsc : p (s + c) = s := by rw [map_add, hpS s hs, hpC c hc, add_zero]
      rw [hpsc] at hpx_ker
      exact Submodule.add_mem_sup hpx_ker hc
    · apply sup_le
      · rintro x ⟨hxS, hxf⟩
        change f (p x) = 0
        rw [hpS x hxS]; exact hxf
      · intro y hy
        change f (p y) = 0
        rw [hpC y hy, map_zero]
  have hdisj : (S ⊓ LinearMap.ker f) ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hxS, _⟩, hxC⟩
    exact hC.inf_eq_bot ▸ (⟨hxS, hxC⟩ : x ∈ S ⊓ C)
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker] at hrn
  have hker_dim := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ LinearMap.ker f) C
  rw [hdisj, finrank_bot, add_zero] at hker_dim
  have hSC_dim := Submodule.finrank_sup_add_finrank_inf_eq S C
  rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hSC_dim
  omega

/-- A bilinear form `B : E →ₗ E →ₗ ZMod 2` is alternating iff `B x x = 0` for all `x`. -/
def IsAlt {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ x, B x x = 0

lemma isAlt_symm {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : IsAlt B) (x y : E) :
    B x y = B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  exact (z2_eq_iff_add_eq_zero _ _).mpr (by rw [add_comm]; exact h)

lemma polarForm_isAlt {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f : F2Fun E} (hf : IsQuad f) : IsAlt (polarForm hf) := by
  intro x
  change polarVal f x x = 0
  exact polarVal_self f x

/-- Restriction of a bilinear form `B` to a linear map `L : E' →ₗ E`. -/
def pullBilin {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (L : E' →ₗ[ZMod 2] E) (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    E' →ₗ[ZMod 2] E' →ₗ[ZMod 2] ZMod 2 where
  toFun a := (B (L a)).comp L
  map_add' a₁ a₂ := by ext b; simp
  map_smul' r a := by ext b; simp

lemma pullBilin_isAlt {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (L : E' →ₗ[ZMod 2] E) {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : IsAlt B) :
    IsAlt (pullBilin L B) := fun x => hB (L x)

lemma polarForm_pullAff {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) {f : F2Fun E} (hf : IsQuad f) :
    polarForm (pullAff_isQuad x₀ L hf) = pullBilin L (polarForm hf) := by
  ext a b
  exact pullAff_polarVal x₀ L hf a b

lemma altRank_pullBilin_le {E E' : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E'] [FiniteDimensional (ZMod 2) E']
    (L : E' →ₗ[ZMod 2] E) (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    altRank (pullBilin L B) ≤ altRank B := by
  unfold altRank
  let compL : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (E' →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => f.comp L
      map_add' := fun f g => by ext x; simp
      map_smul' := fun r f => by ext x; simp }
  have hle : LinearMap.range (pullBilin L B) ≤ (LinearMap.range B).map compL := by
    rintro _ ⟨a, rfl⟩
    exact ⟨B (L a), LinearMap.mem_range_self B (L a), rfl⟩
  calc Module.finrank (ZMod 2) (LinearMap.range (pullBilin L B))
      ≤ Module.finrank (ZMod 2) ((LinearMap.range B).map compL) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range B) := Submodule.finrank_map_le compL _

/-- **Codimension-1 Interlacing:** Restricting any bilinear form to `ker ℓ` drops its rank by at most `2`. -/
lemma altRank_le_restrict_ker_add_two {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (ℓ : E →ₗ[ZMod 2] ZMod 2) :
    altRank B ≤ altRank (pullBilin (LinearMap.ker ℓ).subtype B) + 2 := by
  let K := LinearMap.ker ℓ
  let ι : K →ₗ[ZMod 2] E := K.subtype
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => f.comp ι
      map_add' := fun f g => by ext x; simp
      map_smul' := fun r f => by ext x; simp }
  by_cases hℓ : ℓ = 0
  · have hK : K = ⊤ := by simp [K, hℓ]
    have hsurj : Function.Surjective ι := by
      intro x; exact ⟨⟨x, hK.symm ▸ trivial⟩, rfl⟩
    have hres_inj : Function.Injective res := by
      intro f g hfg
      ext x
      rcases hsurj x with ⟨y, rfl⟩
      exact LinearMap.congr_fun hfg y
    have hrange : (LinearMap.range B).map res = LinearMap.range (pullBilin ι B) := by
      ext f
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        rcases hsurj x with ⟨y, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨B (ι y), ⟨ι y, rfl⟩, rfl⟩
    have h1 := finrank_map_eq_of_inj res hres_inj (LinearMap.range B)
    rw [hrange] at h1
    change altRank B ≤ altRank (pullBilin ι B) + 2
    unfold altRank
    omega
  · have hne : ∃ a₀ : E, ℓ a₀ = 1 := by
      by_contra hall
      push Not at hall
      apply hℓ; ext x
      rcases z2_eq_zero_or_one (ℓ x) with h0 | h1
      · exact h0
      · exact absurd h1 (hall x)
    rcases hne with ⟨a₀, ha₀⟩
    have hker_res : LinearMap.ker res ≤ Submodule.span (ZMod 2) {ℓ} := by
      intro f hf
      have hfK : ∀ x ∈ K, f x = 0 := fun x hx => LinearMap.congr_fun hf ⟨x, hx⟩
      have hEq : f = f a₀ • ℓ := by
        ext x
        have hmem : x + ℓ x • a₀ ∈ K := by
          change ℓ (x + ℓ x • a₀) = 0
          simp [map_add, map_smul, ha₀]
        have h0 := hfK _ hmem
        simp only [map_add, map_smul, smul_eq_mul] at h0
        simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using (z2_eq_iff_add_eq_zero _ _).mpr h0
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hker_res_dim : Module.finrank (ZMod 2) (LinearMap.ker res) ≤ 1 :=
      le_trans (Submodule.finrank_mono hker_res) (finrank_span_singleton_le_one ℓ)
    let BK : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := K.map B
    have hrange_le : LinearMap.range B ≤ BK ⊔ Submodule.span (ZMod 2) {B a₀} := by
      rintro _ ⟨x, rfl⟩
      have hmem : x + ℓ x • a₀ ∈ K := by
        change ℓ (x + ℓ x • a₀) = 0
        simp [map_add, map_smul, ha₀]
      have hx : B x = B (x + ℓ x • a₀) + ℓ x • B a₀ := by
        rw [map_add, map_smul, add_assoc, mod_z2_add_self, add_zero]
      rw [hx]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hmem)
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hdim1 : Module.finrank (ZMod 2) (LinearMap.range B) ≤
        Module.finrank (ZMod 2) BK + 1 := by
      have h1 := Submodule.finrank_mono hrange_le
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq BK (Submodule.span (ZMod 2) {B a₀})
      have h3 := finrank_span_singleton_le_one (B a₀)
      omega
    have hBK_map : BK.map res = LinearMap.range (pullBilin ι B) := by
      ext f
      simp only [Submodule.mem_map, LinearMap.mem_range, BK, res, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
        exact ⟨⟨x, hxK⟩, rfl⟩
      · rintro ⟨⟨x, hxK⟩, rfl⟩
        exact ⟨B x, ⟨x, hxK, rfl⟩, rfl⟩
    have hrn := finrank_map_add_finrank_inf_ker BK res
    rw [hBK_map] at hrn
    have hinf_le : Module.finrank (ZMod 2) ↥(BK ⊓ LinearMap.ker res) ≤ 1 :=
      le_trans (Submodule.finrank_mono inf_le_right) hker_res_dim
    change altRank B ≤ altRank (pullBilin ι B) + 2
    unfold altRank
    omega

lemma altRank_le_codim_of_le_ker {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    {K : Submodule (ZMod 2) E} (hK : K ≤ LinearMap.ker B) :
    altRank B + Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) E := by
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  have hmono := Submodule.finrank_mono hK
  unfold altRank
  omega

/-- One symplectic peel step for any nonzero alternating form `B` over `ZMod 2`. -/
lemma alt_symplectic_peel {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : IsAlt B) (hne : B ≠ 0) :
    ∃ (e f : E),
      B e f = 1 ∧
      Module.finrank (ZMod 2) ↥(LinearMap.ker (B e) ⊓ LinearMap.ker (B f)) + 2 =
        Module.finrank (ZMod 2) E ∧
      altRank B = altRank (pullBilin (LinearMap.ker (B e) ⊓ LinearMap.ker (B f)).subtype B) + 2 ∧
      (∀ x : E, x + B f x • e + B e x • f ∈ LinearMap.ker (B e) ⊓ LinearMap.ker (B f)) ∧
      (∀ x y : E, B x y = B f x * B e y + B e x * B f y +
        B (x + B f x • e + B e x • f) (y + B f y • e + B e y • f)) := by
  have hex : ∃ e f : E, B e f = 1 := by
    by_contra h
    push Not at h
    apply hne; ext x y
    rcases z2_eq_zero_or_one (B x y) with h0 | h1
    · exact h0
    · exact absurd h1 (h x y)
  rcases hex with ⟨e, f, hef⟩
  have hfe : B f e = 1 := by rw [isAlt_symm hB, hef]
  let P : Submodule (ZMod 2) E := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
  have hproj : ∀ x : E, x + B f x • e + B e x • f ∈ P := by
    intro x
    refine ⟨?_, ?_⟩
    · change B e (x + B f x • e + B e x • f) = 0
      simp only [map_add, map_smul, smul_eq_mul, hB e, hef, mul_zero, mul_one, add_zero, z2_add_self]
    · change B f (x + B f x • e + B e x • f) = 0
      simp only [map_add, map_smul, smul_eq_mul, hB f, hfe, mul_zero, mul_one, add_zero, z2_add_self]
  have hdecomp : ∀ x y : E, B x y = B f x * B e y + B e x * B f y +
      B (x + B f x • e + B e x • f) (y + B f y • e + B e y • f) := by
    intro x y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB e, hB f, hef, hfe, isAlt_symm hB x e, isAlt_symm hB x f]
    ring_nf; simp [z2_four_eq_zero]
  let φ : E →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x => ![B e x, B f x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  have hker_φ : LinearMap.ker φ = P := by
    ext x
    simp only [LinearMap.mem_ker, P, Submodule.mem_inf, φ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨h1, h2⟩
      ext i; fin_cases i <;> simp [h1, h2]
  have hsurj_φ : Function.Surjective φ := by
    intro v
    refine ⟨v 1 • e + v 0 • f, ?_⟩
    ext i; fin_cases i <;> simp [φ, hB e, hB f, hef, hfe]
  have hdimP : Module.finrank (ZMod 2) P + 2 = Module.finrank (ZMod 2) E := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ] at hrn
    omega
  let S2 : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := Submodule.span (ZMod 2) {B e, B f}
  let BP : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := P.map B
  have hrange_eq : LinearMap.range B = S2 ⊔ BP := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : B x = (B f x • B e + B e x • B f) + B (x + B f x • e + B e x • f) := by
        rw [map_add, map_add, map_smul, map_smul]
        ext y; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring_nf; simp [z2_two_eq_zero]
      rw [hx]
      refine Submodule.add_mem_sup ?_ (Submodule.mem_map_of_mem (hproj x))
      exact Submodule.add_mem S2
        (Submodule.smul_mem S2 _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem S2 _ (Submodule.subset_span (by simp)))
    · apply sup_le
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact LinearMap.mem_range_self B e
        · exact LinearMap.mem_range_self B f
      · rintro _ ⟨x, _, rfl⟩; exact LinearMap.mem_range_self B x
  have hdimS2 : Module.finrank (ZMod 2) S2 = 2 := by
    apply le_antisymm (finrank_span_pair_le_two (B e) (B f))
    let ψ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] S2 :=
      { toFun := fun c => ⟨c 0 • B e + c 1 • B f,
          Submodule.add_mem S2
            (Submodule.smul_mem S2 _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem S2 _ (Submodule.subset_span (by simp)))⟩
        map_add' := fun a b => by ext x; simp; ring
        map_smul' := fun r a => by ext x; simp; ring }
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have h0 : (ψ c : E →ₗ[ZMod 2] ZMod 2) f = 0 := by rw [hc]; rfl
      have h1 : (ψ c : E →ₗ[ZMod 2] ZMod 2) e = 0 := by rw [hc]; rfl
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hB e, hB f, hef, hfe, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using hle
  have hdisj : S2 ⊓ BP = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hgS, ⟨p, hpP, rfl⟩⟩
    change B p ∈ Submodule.span (ZMod 2) {B e, B f} at hgS
    rw [Submodule.mem_span_pair] at hgS
    rcases hgS with ⟨a, b, hab⟩
    have hp_e : B p e = 0 := by rw [isAlt_symm hB]; exact hpP.1
    have hp_f : B p f = 0 := by rw [isAlt_symm hB]; exact hpP.2
    have h_at_f := LinearMap.congr_fun hab f
    have h_at_e := LinearMap.congr_fun hab e
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB e, hB f, hef, hfe,
      mul_one, mul_zero, add_zero, zero_add, hp_f, hp_e] at h_at_f h_at_e
    rw [← hab, h_at_f, h_at_e, zero_smul, zero_smul, add_zero]
    rfl
  let resP : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (P →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun g => g.comp P.subtype
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  have hBP_ker : BP ⊓ LinearMap.ker resP = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨⟨p, hpP, rfl⟩, hg⟩
    change B p = 0
    ext y
    have hpy := hdecomp p y
    have hpe : B e p = 0 := hpP.1
    have hpf : B f p = 0 := hpP.2
    have h0 : B p (y + B f y • e + B e y • f) = 0 :=
      LinearMap.congr_fun hg ⟨y + B f y • e + B e y • f, hproj y⟩
    simp only [hpe, hpf, zero_smul, add_zero, zero_mul, h0] at hpy
    exact hpy
  have hBP_map : BP.map resP = LinearMap.range (pullBilin P.subtype B) := by
    ext h
    simp only [Submodule.mem_map, LinearMap.mem_range, BP, resP, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨p, hpP, rfl⟩, rfl⟩; exact ⟨⟨p, hpP⟩, rfl⟩
    · rintro ⟨⟨p, hpP⟩, rfl⟩; exact ⟨B p, ⟨p, hpP, rfl⟩, rfl⟩
  have hdimBP : Module.finrank (ZMod 2) BP = altRank (pullBilin P.subtype B) := by
    have hrn := finrank_map_add_finrank_inf_ker BP resP
    rw [hBP_map, hBP_ker, finrank_bot, add_zero] at hrn
    exact hrn.symm
  have hdimB : altRank B = altRank (pullBilin P.subtype B) + 2 := by
    unfold altRank
    rw [hrange_eq]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S2 BP
    rw [hdisj, finrank_bot, add_zero, hdimS2, hdimBP] at hsup
    unfold altRank at hsup
    omega
  exact ⟨e, f, hef, hdimP, hdimB, hproj, hdecomp⟩

/-- Every alternating bilinear form over `ZMod 2` has EVEN rank. -/
theorem altRank_even {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : IsAlt B) :
    Even (altRank B) := by
  suffices ∀ d : ℕ, ∀ (E' : Type) [AddCommGroup E'] [Module (ZMod 2) E']
      [FiniteDimensional (ZMod 2) E'],
      Module.finrank (ZMod 2) E' ≤ d →
      ∀ (B' : E' →ₗ[ZMod 2] E' →ₗ[ZMod 2] ZMod 2), IsAlt B' → Even (altRank B') from
    this (Module.finrank (ZMod 2) E) E le_rfl B hB
  intro d
  induction d with
  | zero =>
      intro E' _ _ _ hd B' _
      have h0 : altRank B' = 0 := by
        have := altRank_le_codim_of_le_ker B' (bot_le : ⊥ ≤ LinearMap.ker B')
        omega
      rw [h0]; exact ⟨0, rfl⟩
  | succ d ih =>
      intro E' _ _ _ hd B' hB'
      by_cases hzero : B' = 0
      · rw [(altRank_eq_zero_iff B').mpr hzero]; exact ⟨0, rfl⟩
      · rcases alt_symplectic_peel hB' hzero with ⟨e, f, _, hdimP, hdimB, _, _⟩
        have hPeven := ih ↥(LinearMap.ker (B' e) ⊓ LinearMap.ker (B' f)) (by omega)
          (pullBilin (LinearMap.ker (B' e) ⊓ LinearMap.ker (B' f)).subtype B')
          (pullBilin_isAlt _ hB')
        rw [hdimB]
        exact hPeven.add ⟨1, rfl⟩

/-! ### 2.2 Discrete Derivative Identities & Exterior-Product `∧⁴` Vanishing Lemmas -/

/-- Exterior product `(B₁ ∧ B₂)(a, b, c, d)` of two bilinear forms over `ZMod 2`. -/
def wedge4 {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (a b c d : E) : ZMod 2 :=
  B₁ a b * B₂ c d + B₁ a c * B₂ b d + B₁ a d * B₂ b c +
  B₁ b c * B₂ a d + B₁ b d * B₂ a c + B₁ c d * B₂ a b

lemma f2Deriv3_affine_mul_quad {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {u v : F2Fun E} {ℓ : E →ₗ[ZMod 2] ZMod 2} {c₀ : ZMod 2}
    (hu : ∀ x, u x = ℓ x + c₀) (hv : IsQuad v) (a b c x : E) :
    f2Deriv a (f2Deriv b (f2Deriv c (u * v))) x =
      ℓ a * polarVal v b c + ℓ b * polarVal v a c + ℓ c * polarVal v a b := by
  have hc := (isQuad_iff_deriv2_const v).mp hv
  have h1 := hc b c (x + a)
  have h3 := hc a c (x + b)
  have h5 := hc a b (x + c)
  have hv3 := congrFun (hv a b c) x
  simp only [f2Deriv, Pi.zero_apply] at h1 h3 h5 hv3
  have hEq :
      f2Deriv a (f2Deriv b (f2Deriv c (u * v))) x =
        ℓ a * (v (x + a + b + c) + v (x + a + b) + (v (x + a + c) + v (x + a))) +
        ℓ b * (v (x + b + a + c) + v (x + b + a) + (v (x + b + c) + v (x + b))) +
        ℓ c * (v (x + c + a + b) + v (x + c + a) + (v (x + c + b) + v (x + c))) +
        (ℓ x + c₀) * (v (x + a + b + c) + v (x + a + b) + (v (x + a + c) + v (x + a)) +
          (v (x + b + c) + v (x + b) + (v (x + c) + v x))) := by
    simp only [f2Deriv, Pi.mul_apply, hu, map_add]
    have e1 : x + b + a + c = x + a + b + c := by abel
    have e2 : x + b + a = x + a + b := by abel
    have e3 : x + c + a + b = x + a + b + c := by abel
    have e4 : x + c + a = x + a + c := by abel
    have e5 : x + c + b = x + b + c := by abel
    rw [e1, e2, e3, e4, e5]
    ring_nf
  rw [hEq, hv3, h1, h3, h5, mul_zero, add_zero]

/-- For quadratic `u, v`, if `u * v` is quadratic then `(polarForm hu) ∧ (polarForm hv) = 0`. -/
lemma wedge4_eq_zero_of_isQuad_mul {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {u v : F2Fun E} (hu : IsQuad u) (hv : IsQuad v) (huv : IsQuad (u * v))
    (a b c d : E) :
    wedge4 (polarForm hu) (polarForm hv) a b c d = 0 := by
  have h4 : f2Deriv d (f2Deriv c (f2Deriv b (f2Deriv a (u * v)))) 0 = 0 := by
    have h3 := huv c b a
    rw [h3]; simp [f2Deriv]
  have expand2 : ∀ (f : F2Fun E), ∀ x y : E,
      f (x + y) = f x + f y + f 0 + polarVal f x y := fun f x y => by
    simp only [polarVal]; ring_nf; simp [z2_two_eq_zero]
  have expand3 : ∀ (f : F2Fun E), IsQuad f → ∀ x y z : E,
      f (x + y + z) = f x + f y + f z + polarVal f x y + polarVal f x z + polarVal f y z := by
    intro f hf x y z
    rw [expand2 f (x + y) z, expand2 f x y, polarVal_add_left hf x y z]
    ring_nf; simp [z2_two_eq_zero]
  have expand4 : ∀ (f : F2Fun E), IsQuad f → ∀ w x y z : E,
      f (w + x + y + z) = f w + f x + f y + f z + f 0 +
        polarVal f w x + polarVal f w y + polarVal f w z +
        polarVal f x y + polarVal f x z + polarVal f y z := by
    intro f hf w x y z
    rw [expand2 f (w + x + y) z, expand3 f hf w x y,
        polarVal_add_left hf (w + x) y z, polarVal_add_left hf w x z]
    ring_nf
  simp only [f2Deriv, Pi.mul_apply, zero_add] at h4
  have e_dcba : d + c + b + a = a + b + c + d := by abel
  have e_dcb : d + c + b = b + c + d := by abel
  have e_dca : d + c + a = a + c + d := by abel
  have e_dc : d + c = c + d := by abel
  have e_dba : d + b + a = a + b + d := by abel
  have e_db : d + b = b + d := by abel
  have e_da : d + a = a + d := by abel
  have e_cba : c + b + a = a + b + c := by abel
  have e_cb : c + b = b + c := by abel
  have e_ca : c + a = a + c := by abel
  have e_ba : b + a = a + b := by abel
  rw [e_dcba, e_dcb, e_dca, e_dc, e_dba, e_db, e_da, e_cba, e_cb, e_ca, e_ba] at h4
  rw [expand4 u hu, expand4 v hv,
      expand3 u hu b c d, expand3 v hv b c d,
      expand3 u hu a c d, expand3 v hv a c d,
      expand3 u hu a b d, expand3 v hv a b d,
      expand3 u hu a b c, expand3 v hv a b c,
      expand2 u c d, expand2 v c d,
      expand2 u b d, expand2 v b d,
      expand2 u a d, expand2 v a d,
      expand2 u b c, expand2 v b c,
      expand2 u a c, expand2 v a c,
      expand2 u a b, expand2 v a b] at h4
  change polarVal u a b * polarVal v c d + polarVal u a c * polarVal v b d +
    polarVal u a d * polarVal v b c + polarVal u b c * polarVal v a d +
    polarVal u b d * polarVal v a c + polarVal u c d * polarVal v a b = 0
  rw [← h4]
  ring_nf
  have h8 : (8 : ZMod 2) = 0 := rfl
  simp [z2_two_eq_zero, z2_four_eq_zero, h8]

/-- If `w ∈ ker (polarForm hu) ⊓ ker (polarForm hv)` and `IsQuad (u * v)`, then
`(u w + u 0) * polarVal v a b + (v w + v 0) * polarVal u a b = 0`. -/
lemma deriv3_ker_lin_dep {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {u v : F2Fun E} (hu : IsQuad u) (hv : IsQuad v) (huv : IsQuad (u * v))
    {w : E} (hwu : w ∈ LinearMap.ker (polarForm hu)) (hwv : w ∈ LinearMap.ker (polarForm hv))
    (a b : E) :
    (u w + u 0) * polarVal v a b + (v w + v 0) * polarVal u a b = 0 := by
  have huw : ∀ x : E, u (x + w) = u x + (u w + u 0) := by
    intro x
    have h0 : polarVal u w x = 0 := LinearMap.congr_fun hwu x
    rw [polarVal_symm] at h0
    simp only [polarVal] at h0
    rw [z2_eq_iff_add_eq_zero]
    rw [← h0]; ring
  have hvw : ∀ x : E, v (x + w) = v x + (v w + v 0) := by
    intro x
    have h0 : polarVal v w x = 0 := LinearMap.congr_fun hwv x
    rw [polarVal_symm] at h0
    simp only [polarVal] at h0
    rw [z2_eq_iff_add_eq_zero]
    rw [← h0]; ring
  have hdw : f2Deriv w (u * v) =
      fun x => (u w + u 0) * v x + (v w + v 0) * u x + (u w + u 0) * (v w + v 0) := by
    funext x
    simp only [f2Deriv, Pi.mul_apply, huw x, hvw x]
    ring_nf; simp [z2_two_eq_zero]
  have h3 := congrFun (huv a b w) 0
  rw [hdw] at h3
  simp only [f2Deriv, Pi.zero_apply, zero_add] at h3
  have h3' : (u w + u 0) * polarVal v a b + (v w + v 0) * polarVal u a b =
      ((u w + u 0) * v (a + b) + (v w + v 0) * u (a + b) + (u w + u 0) * (v w + v 0) +
        ((u w + u 0) * v a + (v w + v 0) * u a + (u w + u 0) * (v w + v 0))) +
      ((u w + u 0) * v b + (v w + v 0) * u b + (u w + u 0) * (v w + v 0) +
        ((u w + u 0) * v 0 + (v w + v 0) * u 0 + (u w + u 0) * (v w + v 0))) := by
    simp only [polarVal]
    ring_nf
    have h5 : (5 : ZMod 2) = 1 := rfl
    have h6 : (6 : ZMod 2) = 0 := rfl
    simp [z2_two_eq_zero, z2_four_eq_zero, h5, h6]
  rw [h3', h3]

/-- Over `ZMod 2`, two distinct nonzero bilinear forms are linearly independent. -/
lemma bilin_lin_indep_z2 {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (h1 : B₁ ≠ 0) (h2 : B₂ ≠ 0) (hne : B₁ ≠ B₂)
    {α β : ZMod 2} (h : ∀ a b, α * B₂ a b + β * B₁ a b = 0) :
    α = 0 ∧ β = 0 := by
  rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso; apply h1; ext a b; simpa using h a b
  · exfalso; apply h2; ext a b; simpa using h a b
  · exfalso; apply hne; ext a b
    have := h a b; simp only [one_mul] at this
    exact ((z2_eq_iff_add_eq_zero _ _).mpr this).symm

/-- If `altRank B₁ ≥ 6` and `wedge4 B₁ B₂ = 0`, then `B₂ = 0 ∨ B₂ = B₁`. -/
lemma wedge4_ker_ge_six {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (h1 : IsAlt B₁) (_h2 : IsAlt B₂)
    (hrk : 6 ≤ altRank B₁) (hw : ∀ a b c d, wedge4 B₁ B₂ a b c d = 0) :
    B₂ = 0 ∨ B₂ = B₁ := by
  have hne1 : B₁ ≠ 0 := fun h => by rw [(altRank_eq_zero_iff B₁).mpr h] at hrk; omega
  rcases alt_symplectic_peel h1 hne1 with ⟨e1, f1, h11, _, hrk1, _, _⟩
  let P1 : Submodule (ZMod 2) E := LinearMap.ker (B₁ e1) ⊓ LinearMap.ker (B₁ f1)
  change altRank B₁ = altRank (pullBilin P1.subtype B₁) + 2 at hrk1
  have hne2 : pullBilin P1.subtype B₁ ≠ 0 := fun h => by
    rw [(altRank_eq_zero_iff _).mpr h] at hrk1; omega
  rcases alt_symplectic_peel (pullBilin_isAlt P1.subtype h1) hne2 with ⟨e2', f2', h22, _, hrk2, _, _⟩
  let P2 : Submodule (ZMod 2) P1 :=
    LinearMap.ker ((pullBilin P1.subtype B₁) e2') ⊓ LinearMap.ker ((pullBilin P1.subtype B₁) f2')
  change altRank (pullBilin P1.subtype B₁) =
    altRank (pullBilin P2.subtype (pullBilin P1.subtype B₁)) + 2 at hrk2
  have hne3 : pullBilin P2.subtype (pullBilin P1.subtype B₁) ≠ 0 := fun h => by
    rw [(altRank_eq_zero_iff _).mpr h] at hrk2; omega
  rcases alt_symplectic_peel (pullBilin_isAlt P2.subtype (pullBilin_isAlt P1.subtype h1)) hne3 with
    ⟨e3'', f3'', h33, _, _, _, _⟩
  let e2 : E := e2'.1; let f2 : E := f2'.1
  let e3 : E := e3''.1.1; let f3 : E := f3''.1.1
  have h22' : B₁ e2 f2 = 1 := h22
  have h33' : B₁ e3 f3 = 1 := h33
  have he12 : B₁ e1 e2 = 0 := e2'.2.1
  have hf12 : B₁ f1 e2 = 0 := e2'.2.2
  have he1f2 : B₁ e1 f2 = 0 := f2'.2.1
  have hf1f2 : B₁ f1 f2 = 0 := f2'.2.2
  have he13 : B₁ e1 e3 = 0 := e3''.1.2.1
  have hf13 : B₁ f1 e3 = 0 := e3''.1.2.2
  have he1f3 : B₁ e1 f3 = 0 := f3''.1.2.1
  have hf1f3 : B₁ f1 f3 = 0 := f3''.1.2.2
  have he23 : B₁ e2 e3 = 0 := e3''.2.1
  have hf23 : B₁ f2 e3 = 0 := e3''.2.2
  have he2f3 : B₁ e2 f3 = 0 := f3''.2.1
  have hf2f3 : B₁ f2 f3 = 0 := f3''.2.2
  have horth : ∀ (p q x y : E), B₁ p q = 1 → B₁ p x = 0 → B₁ q x = 0 →
      B₁ p y = 0 → B₁ q y = 0 → B₂ x y = B₂ p q * B₁ x y := by
    intro p q x y hpq hpx hqx hpy hqy
    have h0 := hw p q x y
    simp only [wedge4, hpq, hpx, hqx, hpy, hqy, one_mul, zero_mul, add_zero] at h0
    rw [mul_comm (B₁ x y) (B₂ p q)] at h0
    exact (z2_eq_iff_add_eq_zero _ _).mpr h0
  let c : ZMod 2 := B₂ e1 f1
  have hc2 : B₂ e2 f2 = c := by
    have h := horth e1 f1 e2 f2 h11 he12 hf12 he1f2 hf1f2
    simpa [h22', c] using h
  have hc3 : B₂ e3 f3 = c := by
    have h := horth e1 f1 e3 f3 h11 he13 hf13 he1f3 hf1f3
    simpa [h33', c] using h
  have hpiece : ∀ x y : E,
      (B₁ e1 x = 0 ∧ B₁ f1 x = 0 ∧ B₁ e1 y = 0 ∧ B₁ f1 y = 0) ∨
      (B₁ e2 x = 0 ∧ B₁ f2 x = 0 ∧ B₁ e2 y = 0 ∧ B₁ f2 y = 0) ∨
      (B₁ e3 x = 0 ∧ B₁ f3 x = 0 ∧ B₁ e3 y = 0 ∧ B₁ f3 y = 0) →
      B₂ x y = c * B₁ x y := by
    rintro x y (⟨a, b, d, e⟩ | ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩)
    · exact horth e1 f1 x y h11 a b d e
    · simpa [hc2] using horth e2 f2 x y h22' a b d e
    · simpa [hc3] using horth e3 f3 x y h33' a b d e
  let D : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 := B₂ + c • B₁
  have hD_piece : ∀ x y : E,
      (B₁ e1 x = 0 ∧ B₁ f1 x = 0 ∧ B₁ e1 y = 0 ∧ B₁ f1 y = 0) ∨
      (B₁ e2 x = 0 ∧ B₁ f2 x = 0 ∧ B₁ e2 y = 0 ∧ B₁ f2 y = 0) ∨
      (B₁ e3 x = 0 ∧ B₁ f3 x = 0 ∧ B₁ e3 y = 0 ∧ B₁ f3 y = 0) →
      D x y = 0 := by
    intro x y h
    change B₂ x y + c * B₁ x y = 0
    rw [hpiece x y h, z2_add_self]
  have hD_zero : D = 0 := by
    let z1 : E → E := fun z => B₁ f1 z • e1 + B₁ e1 z • f1
    let z2 : E → E := fun z => B₁ f2 z • e2 + B₁ e2 z • f2
    let z3 : E → E := fun z => B₁ f3 z • e3 + B₁ e3 z • f3
    let zw : E → E := fun z => z + z1 z + z2 z + z3 z
    have hsplit : ∀ z : E, z = z1 z + z2 z + z3 z + zw z := fun z => by
      calc z = z + (z1 z + z1 z) + (z2 z + z2 z) + (z3 z + z3 z) := by
                simp [mod_z2_add_self]
        _ = z1 z + z2 z + z3 z + (z + z1 z + z2 z + z3 z) := by abel
    have hzw_orth : ∀ z : E,
        B₁ e1 (zw z) = 0 ∧ B₁ f1 (zw z) = 0 ∧
        B₁ e2 (zw z) = 0 ∧ B₁ f2 (zw z) = 0 ∧
        B₁ e3 (zw z) = 0 ∧ B₁ f3 (zw z) = 0 := by
      intro z
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [zw, z1, z2, z3, map_add, map_smul, smul_eq_mul,
          h1 e1, h11, he12, he1f2, he13, he1f3]; ring_nf; simp [z2_two_eq_zero]
      · simp only [zw, z1, z2, z3, map_add, map_smul, smul_eq_mul,
          h1 f1, isAlt_symm h1 f1 e1, h11, hf12, hf1f2, hf13, hf1f3]; ring_nf; simp [z2_two_eq_zero]
      · simp only [zw, z1, z2, z3, map_add, map_smul, smul_eq_mul,
          h1 e2, h22', isAlt_symm h1 e2 e1, isAlt_symm h1 e2 f1, he12, hf12, he23, he2f3]
        ring_nf; simp [z2_two_eq_zero]
      · simp only [zw, z1, z2, z3, map_add, map_smul, smul_eq_mul,
          h1 f2, isAlt_symm h1 f2 e2, h22', isAlt_symm h1 f2 e1, isAlt_symm h1 f2 f1,
          he1f2, hf1f2, hf23, hf2f3]
        ring_nf; simp [z2_two_eq_zero]
      · simp only [zw, z1, z2, z3, map_add, map_smul, smul_eq_mul,
          h1 e3, h33', isAlt_symm h1 e3 e1, isAlt_symm h1 e3 f1,
          isAlt_symm h1 e3 e2, isAlt_symm h1 e3 f2, he13, hf13, he23, hf23]
        ring_nf; simp [z2_two_eq_zero]
      · simp only [zw, z1, z2, z3, map_add, map_smul, smul_eq_mul,
          h1 f3, isAlt_symm h1 f3 e3, h33', isAlt_symm h1 f3 e1, isAlt_symm h1 f3 f1,
          isAlt_symm h1 f3 e2, isAlt_symm h1 f3 f2, he1f3, hf1f3, he2f3, hf2f3]
        ring_nf; simp [z2_two_eq_zero]
    have hz1_orth : ∀ z : E, B₁ e2 (z1 z) = 0 ∧ B₁ f2 (z1 z) = 0 ∧
        B₁ e3 (z1 z) = 0 ∧ B₁ f3 (z1 z) = 0 := fun z => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [z1, map_add, map_smul, smul_eq_mul, isAlt_symm h1 e2 e1, isAlt_symm h1 e2 f1,
          he12, hf12]; ring
      · simp only [z1, map_add, map_smul, smul_eq_mul, isAlt_symm h1 f2 e1, isAlt_symm h1 f2 f1,
          he1f2, hf1f2]; ring
      · simp only [z1, map_add, map_smul, smul_eq_mul, isAlt_symm h1 e3 e1, isAlt_symm h1 e3 f1,
          he13, hf13]; ring
      · simp only [z1, map_add, map_smul, smul_eq_mul, isAlt_symm h1 f3 e1, isAlt_symm h1 f3 f1,
          he1f3, hf1f3]; ring
    have hz2_orth : ∀ z : E, B₁ e1 (z2 z) = 0 ∧ B₁ f1 (z2 z) = 0 ∧
        B₁ e3 (z2 z) = 0 ∧ B₁ f3 (z2 z) = 0 := fun z => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [z2, map_add, map_smul, smul_eq_mul, he12, he1f2]; ring
      · simp only [z2, map_add, map_smul, smul_eq_mul, hf12, hf1f2]; ring
      · simp only [z2, map_add, map_smul, smul_eq_mul, isAlt_symm h1 e3 e2, isAlt_symm h1 e3 f2,
          he23, hf23]; ring
      · simp only [z2, map_add, map_smul, smul_eq_mul, isAlt_symm h1 f3 e2, isAlt_symm h1 f3 f2,
          he2f3, hf2f3]; ring
    have hz3_orth : ∀ z : E, B₁ e1 (z3 z) = 0 ∧ B₁ f1 (z3 z) = 0 ∧
        B₁ e2 (z3 z) = 0 ∧ B₁ f2 (z3 z) = 0 := fun z => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [z3, map_add, map_smul, smul_eq_mul, he13, he1f3]; ring
      · simp only [z3, map_add, map_smul, smul_eq_mul, hf13, hf1f3]; ring
      · simp only [z3, map_add, map_smul, smul_eq_mul, he23, he2f3]; ring
      · simp only [z3, map_add, map_smul, smul_eq_mul, hf23, hf2f3]; ring
    ext x y
    rw [hsplit x, hsplit y]
    simp only [map_add, LinearMap.add_apply]
    have h1x := hz1_orth x; have h2x := hz2_orth x; have h3x := hz3_orth x; have hwx := hzw_orth x
    have h1y := hz1_orth y; have h2y := hz2_orth y; have h3y := hz3_orth y; have hwy := hzw_orth y
    have t11 : D (z1 x) (z1 y) = 0 := hD_piece _ _ (Or.inr (Or.inl ⟨h1x.1, h1x.2.1, h1y.1, h1y.2.1⟩))
    have t12 : D (z1 x) (z2 y) = 0 := hD_piece _ _ (Or.inr (Or.inr ⟨h1x.2.2.1, h1x.2.2.2, h2y.2.2.1, h2y.2.2.2⟩))
    have t13 : D (z1 x) (z3 y) = 0 := hD_piece _ _ (Or.inr (Or.inl ⟨h1x.1, h1x.2.1, h3y.2.2.1, h3y.2.2.2⟩))
    have t1w : D (z1 x) (zw y) = 0 := hD_piece _ _ (Or.inr (Or.inl ⟨h1x.1, h1x.2.1, hwy.2.2.1, hwy.2.2.2.1⟩))
    have t21 : D (z2 x) (z1 y) = 0 := hD_piece _ _ (Or.inr (Or.inr ⟨h2x.2.2.1, h2x.2.2.2, h1y.2.2.1, h1y.2.2.2⟩))
    have t22 : D (z2 x) (z2 y) = 0 := hD_piece _ _ (Or.inl ⟨h2x.1, h2x.2.1, h2y.1, h2y.2.1⟩)
    have t23 : D (z2 x) (z3 y) = 0 := hD_piece _ _ (Or.inl ⟨h2x.1, h2x.2.1, h3y.1, h3y.2.1⟩)
    have t2w : D (z2 x) (zw y) = 0 := hD_piece _ _ (Or.inl ⟨h2x.1, h2x.2.1, hwy.1, hwy.2.1⟩)
    have t31 : D (z3 x) (z1 y) = 0 := hD_piece _ _ (Or.inr (Or.inl ⟨h3x.2.2.1, h3x.2.2.2, h1y.1, h1y.2.1⟩))
    have t32 : D (z3 x) (z2 y) = 0 := hD_piece _ _ (Or.inl ⟨h3x.1, h3x.2.1, h2y.1, h2y.2.1⟩)
    have t33 : D (z3 x) (z3 y) = 0 := hD_piece _ _ (Or.inl ⟨h3x.1, h3x.2.1, h3y.1, h3y.2.1⟩)
    have t3w : D (z3 x) (zw y) = 0 := hD_piece _ _ (Or.inl ⟨h3x.1, h3x.2.1, hwy.1, hwy.2.1⟩)
    have tw1 : D (zw x) (z1 y) = 0 := hD_piece _ _ (Or.inr (Or.inl ⟨hwx.2.2.1, hwx.2.2.2.1, h1y.1, h1y.2.1⟩))
    have tw2 : D (zw x) (z2 y) = 0 := hD_piece _ _ (Or.inl ⟨hwx.1, hwx.2.1, h2y.1, h2y.2.1⟩)
    have tw3 : D (zw x) (z3 y) = 0 := hD_piece _ _ (Or.inl ⟨hwx.1, hwx.2.1, h3y.1, h3y.2.1⟩)
    have tww : D (zw x) (zw y) = 0 := hD_piece _ _ (Or.inl ⟨hwx.1, hwx.2.1, hwy.1, hwy.2.1⟩)
    simp [t11, t12, t13, t1w, t21, t22, t23, t2w, t31, t32, t33, t3w, tw1, tw2, tw3, tww]
  rcases z2_eq_zero_or_one c with hc0 | hc1
  · left
    ext x y
    have h0 : D x y = 0 := by rw [hD_zero]; rfl
    change B₂ x y + c * B₁ x y = 0 at h0
    simpa [hc0] using h0
  · right
    ext x y
    have h0 : D x y = 0 := by rw [hD_zero]; rfl
    change B₂ x y + c * B₁ x y = 0 at h0
    rw [hc1, one_mul] at h0
    exact (z2_eq_iff_add_eq_zero _ _).mpr h0

/-- If `altRank B₁ = 4` and `wedge4 B₁ B₂ = 0`, then `ker B₁ ≤ ker B₂` AND we obtain a
surjective projection `π : E →ₗ (Fin 4 → ZMod 2)` with `ker π = ker B₁`. -/
lemma wedge4_rk4_factor_fin4 {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (h1 : IsAlt B₁) (_h2 : IsAlt B₂)
    (hrk : altRank B₁ = 4) (hw : ∀ a b c d, wedge4 B₁ B₂ a b c d = 0) :
    LinearMap.ker B₁ ≤ LinearMap.ker B₂ ∧
    ∃ (π : E →ₗ[ZMod 2] (Fin 4 → ZMod 2)) (σ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] E),
      π.comp σ = LinearMap.id ∧ LinearMap.ker π = LinearMap.ker B₁ := by
  have hne1 : B₁ ≠ 0 := fun h => by rw [(altRank_eq_zero_iff B₁).mpr h] at hrk; omega
  rcases alt_symplectic_peel h1 hne1 with ⟨e1, f1, h11, _, hrk1, _, _⟩
  let P1 : Submodule (ZMod 2) E := LinearMap.ker (B₁ e1) ⊓ LinearMap.ker (B₁ f1)
  change altRank B₁ = altRank (pullBilin P1.subtype B₁) + 2 at hrk1
  have hne2 : pullBilin P1.subtype B₁ ≠ 0 := fun h => by
    rw [(altRank_eq_zero_iff _).mpr h] at hrk1; omega
  rcases alt_symplectic_peel (pullBilin_isAlt P1.subtype h1) hne2 with ⟨e2', f2', h22, _, hrk2, _, _⟩
  let P2 : Submodule (ZMod 2) P1 :=
    LinearMap.ker ((pullBilin P1.subtype B₁) e2') ⊓ LinearMap.ker ((pullBilin P1.subtype B₁) f2')
  change altRank (pullBilin P1.subtype B₁) =
    altRank (pullBilin P2.subtype (pullBilin P1.subtype B₁)) + 2 at hrk2
  have hP2_zero : pullBilin P2.subtype (pullBilin P1.subtype B₁) = 0 :=
    (altRank_eq_zero_iff _).mp (by omega)
  let e2 : E := e2'.1; let f2 : E := f2'.1
  have h22' : B₁ e2 f2 = 1 := h22
  have he12 : B₁ e1 e2 = 0 := e2'.2.1
  have hf12 : B₁ f1 e2 = 0 := e2'.2.2
  have he1f2 : B₁ e1 f2 = 0 := f2'.2.1
  have hf1f2 : B₁ f1 f2 = 0 := f2'.2.2
  let π : E →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun x => ![B₁ f1 x, B₁ e1 x, B₁ f2 x, B₁ e2 x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  let σ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] E :=
    { toFun := fun v => v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2
      map_add' := fun a b => by simp [add_smul]; abel
      map_smul' := fun r a => by simp [smul_add, smul_smul] }
  have hπσ : π.comp σ = LinearMap.id := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i
    · change B₁ f1 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 0
      simp only [map_add, map_smul, smul_eq_mul, h1 f1, isAlt_symm h1 f1 e1, h11, hf12, hf1f2]
      ring
    · change B₁ e1 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 1
      simp only [map_add, map_smul, smul_eq_mul, h1 e1, h11, he12, he1f2]
      ring
    · change B₁ f2 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 2
      simp only [map_add, map_smul, smul_eq_mul, h1 f2, isAlt_symm h1 f2 e2, h22',
        isAlt_symm h1 f2 e1, isAlt_symm h1 f2 f1, he1f2, hf1f2]
      ring
    · change B₁ e2 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 3
      simp only [map_add, map_smul, smul_eq_mul, h1 e2, h22',
        isAlt_symm h1 e2 e1, isAlt_symm h1 e2 f1, he12, hf12]
      ring
  have hker_π : LinearMap.ker π = LinearMap.ker B₁ := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have h0 : B₁ f1 x = 0 := congrFun hx 0
      have h1x : B₁ e1 x = 0 := congrFun hx 1
      have h2x : B₁ f2 x = 0 := congrFun hx 2
      have h3x : B₁ e2 x = 0 := congrFun hx 3
      have hxP1 : x ∈ P1 := ⟨h1x, h0⟩
      have hxP2 : (⟨x, hxP1⟩ : P1) ∈ P2 := ⟨h3x, h2x⟩
      ext y
      let y' : E := y + σ (π y)
      have hy' : π y' = 0 := by
        simp only [y', map_add]
        have := LinearMap.congr_fun hπσ (π y)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        rw [this, mod_z2_add_self]
      have hy'_f1 : B₁ f1 y' = 0 := congrFun hy' 0
      have hy'_e1 : B₁ e1 y' = 0 := congrFun hy' 1
      have hy'_f2 : B₁ f2 y' = 0 := congrFun hy' 2
      have hy'_e2 : B₁ e2 y' = 0 := congrFun hy' 3
      have hy'P1 : y' ∈ P1 := ⟨hy'_e1, hy'_f1⟩
      have hy'P2 : (⟨y', hy'P1⟩ : P1) ∈ P2 := ⟨hy'_e2, hy'_f2⟩
      have hxy' : B₁ x y' = 0 :=
        LinearMap.congr_fun (LinearMap.congr_fun hP2_zero ⟨⟨x, hxP1⟩, hxP2⟩) ⟨⟨y', hy'P1⟩, hy'P2⟩
      have hy : y = y' + σ (π y) := by simp only [y', add_assoc, mod_z2_add_self, add_zero]
      rw [hy, map_add, hxy', zero_add]
      simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
        isAlt_symm h1 x e1, isAlt_symm h1 x f1, isAlt_symm h1 x e2, isAlt_symm h1 x f2,
        h0, h1x, h2x, h3x, mul_zero, add_zero]
      rfl
    · intro hx
      ext i
      fin_cases i
      · change B₁ f1 x = 0; rw [isAlt_symm h1, hx]; rfl
      · change B₁ e1 x = 0; rw [isAlt_symm h1, hx]; rfl
      · change B₁ f2 x = 0; rw [isAlt_symm h1, hx]; rfl
      · change B₁ e2 x = 0; rw [isAlt_symm h1, hx]; rfl
  have hker_le : LinearMap.ker B₁ ≤ LinearMap.ker B₂ := by
    intro w hw1
    have hπw : π w = 0 := by
      have : w ∈ LinearMap.ker π := hker_π.symm ▸ hw1
      exact this
    have hw_f1 : B₁ f1 w = 0 := congrFun hπw 0
    have hw_e1 : B₁ e1 w = 0 := congrFun hπw 1
    have hw_f2 : B₁ f2 w = 0 := congrFun hπw 2
    have hw_e2 : B₁ e2 w = 0 := congrFun hπw 3
    ext y
    let y' : E := y + σ (π y)
    have hy' : π y' = 0 := by
      simp only [y', map_add]
      have := LinearMap.congr_fun hπσ (π y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, mod_z2_add_self]
    have hB1_wy' : B₁ w y' = 0 := LinearMap.congr_fun hw1 y'
    have hB2_wy' : B₂ w y' = 0 := by
      have h0 := hw e1 f1 w y'
      have hy'_f1 : B₁ f1 y' = 0 := congrFun hy' 0
      have hy'_e1 : B₁ e1 y' = 0 := congrFun hy' 1
      simp only [wedge4, h11, hw_e1, hw_f1, hy'_e1, hy'_f1, hB1_wy',
        one_mul, zero_mul, add_zero] at h0
      exact h0
    have hB2_we1 : B₂ w e1 = 0 := by
      have h0 := hw e2 f2 w e1
      have hwe : B₁ w e1 = 0 := LinearMap.congr_fun hw1 e1
      simp only [wedge4, h22', hw_e2, hw_f2, isAlt_symm h1 e2 e1, isAlt_symm h1 f2 e1,
        he12, he1f2, hwe, one_mul, zero_mul, add_zero] at h0
      exact h0
    have hB2_wf1 : B₂ w f1 = 0 := by
      have h0 := hw e2 f2 w f1
      have hwf : B₁ w f1 = 0 := LinearMap.congr_fun hw1 f1
      simp only [wedge4, h22', hw_e2, hw_f2, isAlt_symm h1 e2 f1, isAlt_symm h1 f2 f1,
        hf12, hf1f2, hwf, one_mul, zero_mul, add_zero] at h0
      exact h0
    have hB2_we2 : B₂ w e2 = 0 := by
      have h0 := hw e1 f1 w e2
      have hwe : B₁ w e2 = 0 := LinearMap.congr_fun hw1 e2
      simp only [wedge4, h11, hw_e1, hw_f1, he12, hf12, hwe,
        one_mul, zero_mul, add_zero] at h0
      exact h0
    have hB2_wf2 : B₂ w f2 = 0 := by
      have h0 := hw e1 f1 w f2
      have hwf : B₁ w f2 = 0 := LinearMap.congr_fun hw1 f2
      simp only [wedge4, h11, hw_e1, hw_f1, he1f2, hf1f2, hwf,
        one_mul, zero_mul, add_zero] at h0
      exact h0
    have hy : y = y' + σ (π y) := by simp only [y', add_assoc, mod_z2_add_self, add_zero]
    rw [hy, map_add, hB2_wy', zero_add]
    simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
      hB2_we1, hB2_wf1, hB2_we2, hB2_wf2, mul_zero, add_zero]
    rfl
  exact ⟨hker_le, π, σ, hπσ, hker_π⟩

/-- If `altRank B₁ = 2`, `altRank B₂ = 2`, `B₁ ≠ B₂`, and `wedge4 B₁ B₂ = 0`, then
`codim (ker B₁ ⊓ ker B₂) ≤ 3`. -/
lemma wedge4_rk2_rk2_codim_le_three {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (h1 : IsAlt B₁) (h2 : IsAlt B₂)
    (hrk1 : altRank B₁ = 2) (hrk2 : altRank B₂ = 2) (_hne : B₁ ≠ B₂)
    (hw : ∀ a b c d, wedge4 B₁ B₂ a b c d = 0) :
    Module.finrank (ZMod 2) E ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker B₁ ⊓ LinearMap.ker B₂) + 3 := by
  by_contra hlt
  push Not at hlt
  have hker1 : Module.finrank (ZMod 2) (LinearMap.ker B₁) + 2 = Module.finrank (ZMod 2) E := by
    have := LinearMap.finrank_range_add_finrank_ker B₁
    unfold altRank at hrk1; omega
  have hker2 : Module.finrank (ZMod 2) (LinearMap.ker B₂) + 2 = Module.finrank (ZMod 2) E := by
    have := LinearMap.finrank_range_add_finrank_ker B₂
    unfold altRank at hrk2; omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker B₁) (LinearMap.ker B₂)
  have hsup_le : Module.finrank (ZMod 2) ↥(LinearMap.ker B₁ ⊔ LinearMap.ker B₂) ≤
      Module.finrank (ZMod 2) E := Submodule.finrank_le _
  have hinf_eq : Module.finrank (ZMod 2) ↥(LinearMap.ker B₁ ⊓ LinearMap.ker B₂) + 4 =
      Module.finrank (ZMod 2) E := by omega
  have annihilator_eq : ∀ (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2), IsAlt B → altRank B = 2 →
      ∀ f : E →ₗ[ZMod 2] ZMod 2, (∀ x ∈ LinearMap.ker B, f x = 0) → f ∈ LinearMap.range B := by
    intro B hB hrk f hf
    let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (LinearMap.ker B →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun g => g.comp (LinearMap.ker B).subtype
        map_add' := fun _ _ => by ext x; rfl
        map_smul' := fun _ _ => by ext x; rfl }
    have hle : LinearMap.range B ≤ LinearMap.ker res := by
      rintro _ ⟨x, rfl⟩
      ext ⟨y, hy⟩
      change B x y = 0
      rw [isAlt_symm hB]
      exact LinearMap.congr_fun hy x
    have hsurj : Function.Surjective res := by
      intro φ
      rcases Submodule.exists_isCompl (LinearMap.ker B) with ⟨C, hC⟩
      let p : E →ₗ[ZMod 2] LinearMap.ker B := (LinearMap.ker B).projectionOnto C hC
      refine ⟨φ.comp p, ?_⟩
      ext ⟨x, hx⟩
      change φ (p x) = φ ⟨x, hx⟩
      congr 1
      exact Submodule.projectionOnto_apply_left hC ⟨x, hx⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    have hdimE_dual : Module.finrank (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) E :=
      Subspace.dual_finrank_eq
    have hdimK_dual : Module.finrank (ZMod 2) (LinearMap.ker B →ₗ[ZMod 2] ZMod 2) =
        Module.finrank (ZMod 2) (LinearMap.ker B) := Subspace.dual_finrank_eq
    have hrnB := LinearMap.finrank_range_add_finrank_ker B
    unfold altRank at hrk
    have hker_res_dim : Module.finrank (ZMod 2) (LinearMap.ker res) = 2 := by omega
    have heq : LinearMap.range B = LinearMap.ker res :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [heq]
    ext ⟨y, hy⟩; exact hf y hy
  have hex1 : ∃ e1 ∈ LinearMap.ker B₂, ∃ f1 ∈ LinearMap.ker B₂, B₁ e1 f1 = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ x ∈ LinearMap.ker B₂, ∀ y ∈ LinearMap.ker B₂, B₁ x y = 0 := by
      intro x hx y hy
      rcases z2_eq_zero_or_one (B₁ x y) with h0 | h1'
      · exact h0
      · exact absurd h1' (h x hx y hy)
    have hmap_le : (LinearMap.ker B₂).map B₁ ≤ LinearMap.range B₂ := by
      rintro _ ⟨x, hx, rfl⟩
      exact annihilator_eq B₂ h2 hrk2 (B₁ x) (h0 x hx)
    have hrn := finrank_map_add_finrank_inf_ker (LinearMap.ker B₂) B₁
    rw [inf_comm] at hrn
    have hdim_map : Module.finrank (ZMod 2) ((LinearMap.ker B₂).map B₁) = 2 := by omega
    have hEq1 : (LinearMap.ker B₂).map B₁ = LinearMap.range B₁ :=
      Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x, _, rfl⟩; exact LinearMap.mem_range_self B₁ x)
        (by unfold altRank at hrk1; omega)
    have hEq2 : (LinearMap.ker B₂).map B₁ = LinearMap.range B₂ :=
      Submodule.eq_of_le_of_finrank_le hmap_le (by unfold altRank at hrk2; omega)
    have hRangeEq : LinearMap.range B₁ = LinearMap.range B₂ := hEq1.symm.trans hEq2
    have hKerEq : LinearMap.ker B₁ = LinearMap.ker B₂ := by
      ext x
      constructor
      · intro hx; ext y
        rcases hRangeEq.symm ▸ LinearMap.mem_range_self B₂ y with ⟨z, hz⟩
        have hzy : B₂ x y = B₁ z x := by rw [isAlt_symm h2, ← hz]
        rw [hzy, isAlt_symm h1]; exact LinearMap.congr_fun hx z
      · intro hx; ext y
        rcases hRangeEq ▸ LinearMap.mem_range_self B₁ y with ⟨z, hz⟩
        have hzy : B₁ x y = B₂ z x := by rw [isAlt_symm h1, ← hz]
        rw [hzy, isAlt_symm h2]; exact LinearMap.congr_fun hx z
    rw [hKerEq, inf_idem] at hinf_eq
    omega
  have hex2 : ∃ e2 ∈ LinearMap.ker B₁, ∃ f2 ∈ LinearMap.ker B₁, B₂ e2 f2 = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ x ∈ LinearMap.ker B₁, ∀ y ∈ LinearMap.ker B₁, B₂ x y = 0 := by
      intro x hx y hy
      rcases z2_eq_zero_or_one (B₂ x y) with h0 | h1'
      · exact h0
      · exact absurd h1' (h x hx y hy)
    have hmap_le : (LinearMap.ker B₁).map B₂ ≤ LinearMap.range B₁ := by
      rintro _ ⟨x, hx, rfl⟩
      exact annihilator_eq B₁ h1 hrk1 (B₂ x) (h0 x hx)
    have hrn := finrank_map_add_finrank_inf_ker (LinearMap.ker B₁) B₂
    have hdim_map : Module.finrank (ZMod 2) ((LinearMap.ker B₁).map B₂) = 2 := by omega
    have hEq2 : (LinearMap.ker B₁).map B₂ = LinearMap.range B₂ :=
      Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x, _, rfl⟩; exact LinearMap.mem_range_self B₂ x)
        (by unfold altRank at hrk2; omega)
    have hEq1 : (LinearMap.ker B₁).map B₂ = LinearMap.range B₁ :=
      Submodule.eq_of_le_of_finrank_le hmap_le (by unfold altRank at hrk1; omega)
    have hRangeEq : LinearMap.range B₁ = LinearMap.range B₂ := hEq1.symm.trans hEq2
    have hKerEq : LinearMap.ker B₁ = LinearMap.ker B₂ := by
      ext x
      constructor
      · intro hx; ext y
        rcases hRangeEq.symm ▸ LinearMap.mem_range_self B₂ y with ⟨z, hz⟩
        have hzy : B₂ x y = B₁ z x := by rw [isAlt_symm h2, ← hz]
        rw [hzy, isAlt_symm h1]; exact LinearMap.congr_fun hx z
      · intro hx; ext y
        rcases hRangeEq ▸ LinearMap.mem_range_self B₁ y with ⟨z, hz⟩
        have hzy : B₁ x y = B₂ z x := by rw [isAlt_symm h1, ← hz]
        rw [hzy, isAlt_symm h2]; exact LinearMap.congr_fun hx z
    rw [hKerEq, inf_idem] at hinf_eq
    omega
  rcases hex1 with ⟨e1, he1, f1, hf1, h11⟩
  rcases hex2 with ⟨e2, he2, f2, hf2, h22⟩
  have hw0 := hw e1 f1 e2 f2
  have a1 : B₁ e1 e2 = 0 := by rw [isAlt_symm h1]; exact LinearMap.congr_fun he2 e1
  have a2 : B₁ e1 f2 = 0 := by rw [isAlt_symm h1]; exact LinearMap.congr_fun hf2 e1
  have a3 : B₁ f1 e2 = 0 := by rw [isAlt_symm h1]; exact LinearMap.congr_fun he2 f1
  have a4 : B₁ f1 f2 = 0 := by rw [isAlt_symm h1]; exact LinearMap.congr_fun hf2 f1
  have a5 : B₁ e2 f2 = 0 := LinearMap.congr_fun he2 f2
  simp only [wedge4, h11, h22, a1, a2, a3, a4, a5, one_mul, zero_mul, add_zero] at hw0
  exact absurd hw0 (by decide)

/-! ### 2.3 Canonical `Fin 4` Quadratic-Product Rigidity & Theorem 62.1 -/

lemma quadRank_congr {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : F2Fun E} (hf : IsQuad f) (hg : IsQuad g) (h : f = g) :
    quadRank hf = quadRank hg := by
  subst h; rfl

/-- Pack `x : Fin 4 → ZMod 2` into its 4-bit index `0..15`. -/
def fin4Index (x : Fin 4 → ZMod 2) : Nat :=
  (if x 0 = 1 then 1 else 0) + (if x 1 = 1 then 2 else 0) +
  (if x 2 = 1 then 4 else 0) + (if x 3 = 1 then 8 else 0)

def idxToFin4 (k : Nat) : Fin 4 → ZMod 2 :=
  fun i =>
    match i.1 with
    | 0 => if k % 2 = 1 then 1 else 0
    | 1 => if (k / 2) % 2 = 1 then 1 else 0
    | 2 => if (k / 4) % 2 = 1 then 1 else 0
    | _ => if (k / 8) % 2 = 1 then 1 else 0

lemma idxToFin4_fin4Index (x : Fin 4 → ZMod 2) : idxToFin4 (fin4Index x) = x := by
  ext i
  have h0 := z2_eq_zero_or_one (x 0)
  have h1 := z2_eq_zero_or_one (x 1)
  have h2 := z2_eq_zero_or_one (x 2)
  have h3 := z2_eq_zero_or_one (x 3)
  rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;>
  rcases h2 with hx2 | hx2 <;> rcases h3 with hx3 | hx3 <;>
  fin_cases i <;> simp [idxToFin4, fin4Index, hx0, hx1, hx2, hx3]

/-- Structurally recursive binary-tree traversal over all `2^bs.length` XOR combinations of `bs`. -/
def checkQuadTree (check : BitVec 16 → Bool) : List (BitVec 16) → BitVec 16 → Bool
  | [], acc => check acc
  | b :: bs, acc => checkQuadTree check bs acc && checkQuadTree check bs (acc ^^^ b)

def xorSubMask : List (BitVec 16) → List Bool → BitVec 16 → BitVec 16
  | [], _, acc => acc
  | _ :: _, [], acc => acc
  | b :: bs, c :: cs, acc => xorSubMask bs cs (if c then acc ^^^ b else acc)

lemma checkQuadTree_spec (check : BitVec 16 → Bool) :
    ∀ (bs : List (BitVec 16)) (acc : BitVec 16),
      checkQuadTree check bs acc = true →
      ∀ (cs : List Bool), cs.length = bs.length →
        check (xorSubMask bs cs acc) = true
  | [], acc, h, cs, hlen => by
      cases cs with
      | nil => exact h
      | cons _ _ => simp at hlen
  | b :: bs, acc, h, cs, hlen => by
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
          simp only [checkQuadTree, Bool.and_eq_true] at h
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          cases c
          · simpa [xorSubMask] using checkQuadTree_spec check bs acc h.1 cs hlen
          · simpa [xorSubMask] using checkQuadTree_spec check bs (acc ^^^ b) h.2 cs hlen

def affBasis16 : List (BitVec 16) :=
  [0xFFFF#16, 0xAAAA#16, 0xCCCC#16, 0xF0F0#16, 0xFF00#16]

def quadBasis16 : List (BitVec 16) :=
  [0xFFFF#16, 0xAAAA#16, 0xCCCC#16, 0xF0F0#16, 0xFF00#16,
   0x8888#16, 0xA0A0#16, 0xAA00#16, 0xC0C0#16, 0xCC00#16, 0xF000#16]

def canonSymp16 : BitVec 16 := 0x8888#16 ^^^ 0xF000#16

/-- Fast Möbius (Reed–Muller ANF) transform on `BitVec 16`. -/
def anf16 (t : BitVec 16) : BitVec 16 :=
  let t1 := t ^^^ ((t &&& 0x5555#16) <<< 1)
  let t2 := t1 ^^^ ((t1 &&& 0x3333#16) <<< 2)
  let t3 := t2 ^^^ ((t2 &&& 0x0F0F#16) <<< 4)
  t3 ^^^ ((t3 &&& 0x00FF#16) <<< 8)

/-- `t : BitVec 16` has ANF degree `≤ 2` iff weight-`≥ 3` bits `{7,11,13,14,15}` vanish. -/
def isQuad16 (t : BitVec 16) : Bool :=
  (anf16 t &&& 0xE880#16) == 0#16

/-- Pfaffian of the degree-2 part of `t : BitVec 16` (true iff alternating rank = 4). -/
def pfaff16 (t : BitVec 16) : Bool :=
  let a := anf16 t
  xor (xor (a.getLsbD 3 && a.getLsbD 12) (a.getLsbD 5 && a.getLsbD 10))
      (a.getLsbD 9 && a.getLsbD 6)

def checkRigidityPair16 (u v : BitVec 16) : Bool :=
  let p := u &&& v
  if isQuad16 p then
    (p == 0#16) || (p == u) || (p == v) || (p == (u ^^^ v ^^^ 0xFFFF#16)) || (!pfaff16 p)
  else true

def checkRigidityAll16 : Bool :=
  checkQuadTree (fun v => checkRigidityPair16 canonSymp16 v) quadBasis16 0#16 &&
  checkQuadTree (fun v => checkRigidityPair16 (canonSymp16 ^^^ 0xFFFF#16) v) quadBasis16 0#16

lemma checkRigidityAll16_eq_true : checkRigidityAll16 = true := by
  decide

lemma checkIsQuadTree_eq_true :
    checkQuadTree isQuad16 quadBasis16 0#16 = true := by
  decide

def allFin16 (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allFin16 f k

lemma allFin16_spec (f : Nat → Bool) :
    ∀ n, allFin16 f n = true → ∀ k < n, f k = true
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
      simp only [allFin16, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact allFin16_spec f n h.2 k hlt
      · exact h.1

def anyNonzero15 (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => f (k + 1) || anyNonzero15 f k

lemma anyNonzero15_spec (f : Nat → Bool) :
    ∀ n, anyNonzero15 f n = true → ∃ k, 1 ≤ k ∧ k ≤ n ∧ f k = true
  | 0, h => by simp [anyNonzero15] at h
  | n + 1, h => by
      simp only [anyNonzero15, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact ⟨n + 1, by omega, le_rfl, h1⟩
      · rcases anyNonzero15_spec f n h2 with ⟨k, hk1, hk2, hfk⟩
        exact ⟨k, hk1, by omega, hfk⟩

lemma checkKerTree_eq_true :
    checkQuadTree
      (fun t => if pfaff16 t then true else
        anyNonzero15 (fun v => allFin16 (fun w =>
          (xor (xor (t.getLsbD (v ^^^ w)) (t.getLsbD v))
               (xor (t.getLsbD w) (t.getLsbD 0))) == false) 16) 15)
      quadBasis16 0#16 = true := by
  decide

/-- Evaluate a `BitVec 16` truth table as an `F2Fun (Fin 4 → ZMod 2)`. -/
def evalBV16 (t : BitVec 16) : F2Fun (Fin 4 → ZMod 2) :=
  fun x => boolToZ2 (t.getLsbD (fin4Index x))

lemma evalBV16_and (u v : BitVec 16) :
    evalBV16 (u &&& v) = evalBV16 u * evalBV16 v := by
  funext x
  simp [evalBV16, BitVec.getLsbD_and]

lemma evalBV16_zero : evalBV16 0#16 = 0 := by
  funext x; simp [evalBV16]; rfl

lemma evalBV16_xor (u v : BitVec 16) :
    evalBV16 (u ^^^ v) = evalBV16 u + evalBV16 v := by
  funext x
  simp [evalBV16, BitVec.getLsbD_xor]

lemma evalBV16_xor_one (u v : BitVec 16) :
    evalBV16 (u ^^^ v ^^^ 0xFFFF#16) = evalBV16 u + evalBV16 v + (fun _ => 1) := by
  funext x
  have hlt : fin4Index x < 16 := by
    unfold fin4Index
    split_ifs <;> omega
  have hff : (0xFFFF#16 : BitVec 16).getLsbD (fin4Index x) = true := by
    have : ∀ k < 16, (0xFFFF#16 : BitVec 16).getLsbD k = true := by decide
    exact this (fin4Index x) hlt
  simp only [evalBV16, BitVec.getLsbD_xor, hff, Pi.add_apply]
  cases u.getLsbD (fin4Index x) <;> cases v.getLsbD (fin4Index x) <;> decide

lemma evalBV16_basis_atoms (x : Fin 4 → ZMod 2) :
    evalBV16 0xFFFF#16 x = 1 ∧
    evalBV16 0xAAAA#16 x = x 0 ∧
    evalBV16 0xCCCC#16 x = x 1 ∧
    evalBV16 0xF0F0#16 x = x 2 ∧
    evalBV16 0xFF00#16 x = x 3 ∧
    evalBV16 0x8888#16 x = x 0 * x 1 ∧
    evalBV16 0xA0A0#16 x = x 0 * x 2 ∧
    evalBV16 0xAA00#16 x = x 0 * x 3 ∧
    evalBV16 0xC0C0#16 x = x 1 * x 2 ∧
    evalBV16 0xCC00#16 x = x 1 * x 3 ∧
    evalBV16 0xF000#16 x = x 2 * x 3 := by
  have h0 := z2_eq_zero_or_one (x 0)
  have h1 := z2_eq_zero_or_one (x 1)
  have h2 := z2_eq_zero_or_one (x 2)
  have h3 := z2_eq_zero_or_one (x 3)
  rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;>
  rcases h2 with hx2 | hx2 <;> rcases h3 with hx3 | hx3 <;>
  simp [evalBV16, fin4Index, hx0, hx1, hx2, hx3, boolToZ2]

/-- Every quadratic `f : F2Fun (Fin 4 → ZMod 2)` equals `evalBV16 (xorSubMask quadBasis16 cs 0#16)`. -/
lemma fin4_quad_eq_xorSubMask {f : F2Fun (Fin 4 → ZMod 2)} (hf : IsQuad f) :
    ∃ cs : List Bool, cs.length = quadBasis16.length ∧
      f = evalBV16 (xorSubMask quadBasis16 cs 0#16) := by
  let e : Fin 4 → (Fin 4 → ZMod 2) := fun i => Pi.single i 1
  let c0 := f 0
  let c1 := f (e 0) + f 0
  let c2 := f (e 1) + f 0
  let c3 := f (e 2) + f 0
  let c4 := f (e 3) + f 0
  let b01 := polarVal f (e 0) (e 1)
  let b02 := polarVal f (e 0) (e 2)
  let b03 := polarVal f (e 0) (e 3)
  let b12 := polarVal f (e 1) (e 2)
  let b13 := polarVal f (e 1) (e 3)
  let b23 := polarVal f (e 2) (e 3)
  let cs : List Bool :=
    [z2ToBool c0, z2ToBool c1, z2ToBool c2, z2ToBool c3, z2ToBool c4,
     z2ToBool b01, z2ToBool b02, z2ToBool b03, z2ToBool b12, z2ToBool b13, z2ToBool b23]
  refine ⟨cs, rfl, ?_⟩
  have hform : ∀ x : Fin 4 → ZMod 2,
      f x = c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c4 * x 3 +
            b01 * x 0 * x 1 + b02 * x 0 * x 2 + b03 * x 0 * x 3 +
            b12 * x 1 * x 2 + b13 * x 1 * x 3 + b23 * x 2 * x 3 := by
    intro x
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
      ext i; fin_cases i <;> simp [e]
    have expand2 : ∀ a b : Fin 4 → ZMod 2, f (a + b) = f a + f b + f 0 + polarVal f a b := by
      intro a b; simp only [polarVal]; ring_nf; simp [z2_two_eq_zero]
    have expand3 : ∀ a b c : Fin 4 → ZMod 2,
        f (a + b + c) = f a + f b + f c + polarVal f a b + polarVal f a c + polarVal f b c := by
      intro a b c
      rw [expand2 (a + b) c, expand2 a b, polarVal_add_left hf a b c]
      ring_nf; simp [z2_two_eq_zero]
    have expand4 : ∀ a b c d : Fin 4 → ZMod 2,
        f (a + b + c + d) = f a + f b + f c + f d + f 0 +
          polarVal f a b + polarVal f a c + polarVal f a d +
          polarVal f b c + polarVal f b d + polarVal f c d := by
      intro a b c d
      rw [expand2 (a + b + c) d, expand3 a b c,
          polarVal_add_left hf (a + b) c d, polarVal_add_left hf a b d]
      ring_nf
    have hsmul : ∀ (r : ZMod 2) (v : Fin 4 → ZMod 2), f (r • v) = f 0 + r * (f v + f 0) := by
      intro r v
      rcases z2_eq_zero_or_one r with rfl | rfl <;> simp
      ring_nf; simp [z2_two_eq_zero]
    have hpol_smul : ∀ (r s : ZMod 2) (v w : Fin 4 → ZMod 2),
        polarVal f (r • v) (s • w) = r * s * polarVal f v w := by
      intro r s v w
      change polarForm hf (r • v) (s • w) = r * s * polarForm hf v w
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    conv_lhs => rw [hx]
    rw [expand4, hsmul (x 0), hsmul (x 1), hsmul (x 2), hsmul (x 3),
        hpol_smul, hpol_smul, hpol_smul, hpol_smul, hpol_smul, hpol_smul]
    simp only [c0, c1, c2, c3, c4, b01, b02, b03, b12, b13, b23]
    have h5 : (5 : ZMod 2) = 1 := rfl
    ring_nf; simp [h5]
  have hstep : ∀ (acc b : BitVec 16) (z : ZMod 2) (x : Fin 4 → ZMod 2),
      evalBV16 (if z2ToBool z then acc ^^^ b else acc) x =
        evalBV16 acc x + z * evalBV16 b x := by
    intro acc b z x
    rcases z2_eq_zero_or_one z with rfl | rfl
    · simp [z2ToBool]
    · simp [z2ToBool, evalBV16_xor]
  funext x
  rw [hform x]
  simp only [cs, quadBasis16, xorSubMask, hstep, evalBV16_zero, Pi.zero_apply, zero_add]
  rcases evalBV16_basis_atoms x with
    ⟨h1, hx0, hx1, hx2, hx3, h01, h02, h03, h12, h13, h23⟩
  rw [h1, hx0, hx1, hx2, hx3, h01, h02, h03, h12, h13, h23]
  ring

/-- Every `u : F2Fun (Fin 4 → ZMod 2)` with canonical symplectic form `x₀x₁ + x₂x₃` can be
translated by some `s : Fin 4 → ZMod 2` so that `pullAff s LinearMap.id u` is either
`evalBV16 canonSymp16` or `evalBV16 (canonSymp16 ^^^ 0xFFFF#16)`. -/
lemma fin4_canon_shift_eq {u : F2Fun (Fin 4 → ZMod 2)} (_hu : IsQuad u)
    (hpol : ∀ x y, polarVal u x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2) :
    ∃ s : Fin 4 → ZMod 2,
      pullAff s LinearMap.id u = evalBV16 canonSymp16 ∨
      pullAff s LinearMap.id u = evalBV16 (canonSymp16 ^^^ 0xFFFF#16) := by
  let g : F2Fun (Fin 4 → ZMod 2) := u + evalBV16 canonSymp16
  have hsymp : ∀ x : Fin 4 → ZMod 2, evalBV16 canonSymp16 x = x 0 * x 1 + x 2 * x 3 := by
    intro x
    rcases evalBV16_basis_atoms x with ⟨_, _, _, _, _, h01, _, _, _, _, h23⟩
    simp only [canonSymp16, evalBV16_xor, Pi.add_apply, h01, h23]
  have hgAff : g ∈ affineSubspace (Fin 4 → ZMod 2) := by
    rw [mem_affine_iff_polarVal_zero]
    intro a b
    rw [polarVal_add, hpol a b]
    simp only [polarVal, hsymp, Pi.add_apply, Pi.zero_apply]
    ring_nf; simp [z2_two_eq_zero]
  rcases hgAff with ⟨ℓ, c0, hgEq⟩
  let e : Fin 4 → (Fin 4 → ZMod 2) := fun i => Pi.single i 1
  let a0 := ℓ (e 0); let a1 := ℓ (e 1); let a2 := ℓ (e 2); let a3 := ℓ (e 3)
  let s : Fin 4 → ZMod 2 := ![a1, a0, a3, a2]
  have hux : ∀ x : Fin 4 → ZMod 2,
      u x = x 0 * x 1 + x 2 * x 3 + a0 * x 0 + a1 * x 1 + a2 * x 2 + a3 * x 3 + c0 := by
    intro x
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
      ext i; fin_cases i <;> simp [e]
    have hℓx : ℓ x = a0 * x 0 + a1 * x 1 + a2 * x 2 + a3 * x 3 := by
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, smul_eq_mul, a0, a1, a2, a3]; ring
    have h1 := hgEq x
    simp only [g, Pi.add_apply, hsymp] at h1
    rw [z2_eq_iff_add_eq_zero]
    calc u x + (x 0 * x 1 + x 2 * x 3 + a0 * x 0 + a1 * x 1 + a2 * x 2 + a3 * x 3 + c0)
        = (u x + (x 0 * x 1 + x 2 * x 3)) + (ℓ x + c0) := by rw [hℓx]; ring
      _ = 0 := by rw [h1, z2_add_self]
  refine ⟨s, ?_⟩
  rcases z2_eq_zero_or_one (a0 * a1 + a2 * a3 + c0) with hc | hc
  · left
    funext x
    simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, hux, hsymp,
      Pi.add_apply, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcalc : (a1 + x 0) * (a0 + x 1) + (a3 + x 2) * (a2 + x 3) +
        a0 * (a1 + x 0) + a1 * (a0 + x 1) + a2 * (a3 + x 2) + a3 * (a2 + x 3) + c0 =
        x 0 * x 1 + x 2 * x 3 + (a0 * a1 + a2 * a3 + c0) := by
      have h3 : (3 : ZMod 2) = 1 := rfl
      ring_nf; simp [z2_two_eq_zero, h3]
    rw [hcalc, hc, add_zero]
  · right
    funext x
    rcases evalBV16_basis_atoms x with ⟨h1, _, _, _, _, _, _, _, _, _, _⟩
    simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, hux,
      evalBV16_xor, Pi.add_apply, hsymp, h1, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcalc : (a1 + x 0) * (a0 + x 1) + (a3 + x 2) * (a2 + x 3) +
        a0 * (a1 + x 0) + a1 * (a0 + x 1) + a2 * (a3 + x 2) + a3 * (a2 + x 3) + c0 =
        x 0 * x 1 + x 2 * x 3 + (a0 * a1 + a2 * a3 + c0) := by
      have h3 : (3 : ZMod 2) = 1 := rfl
      ring_nf; simp [z2_two_eq_zero, h3]
    rw [hcalc, hc]

lemma evalBV16_injective {t₁ t₂ : BitVec 16} (h : evalBV16 t₁ = evalBV16 t₂) : t₁ = t₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hidx : fin4Index (idxToFin4 i) = i := by
    have : ∀ k < 16, fin4Index (idxToFin4 k) = k := by decide
    exact this i hi
  have hx := congrFun h (idxToFin4 i)
  simp only [evalBV16, hidx] at hx
  exact boolToZ2_injective hx

lemma isQuad16_of_evalBV16_isQuad {t : BitVec 16} (ht : IsQuad (evalBV16 t)) :
    isQuad16 t = true := by
  rcases fin4_quad_eq_xorSubMask ht with ⟨cs, hlen, hEq⟩
  have htEq : t = xorSubMask quadBasis16 cs 0#16 := evalBV16_injective hEq
  rw [htEq]
  exact checkQuadTree_spec isQuad16 quadBasis16 0#16 checkIsQuadTree_eq_true cs hlen

/-- On `Fin 4 → ZMod 2`, if `pfaff16 t = false` for a quadratic `t`, then `quadRank (evalBV16 t) ≤ 2`. -/
lemma quadRank_le_two_of_pfaff16_false {t : BitVec 16} (ht : IsQuad (evalBV16 t))
    (hpf : pfaff16 t = false) : quadRank ht ≤ 2 := by
  rcases fin4_quad_eq_xorSubMask ht with ⟨cs, hlen, hEq⟩
  have htEq : t = xorSubMask quadBasis16 cs 0#16 := evalBV16_injective hEq
  have hspec := checkQuadTree_spec _ quadBasis16 0#16 checkKerTree_eq_true cs hlen
  rw [← htEq, hpf] at hspec
  simp only [Bool.false_eq_true, ↓reduceIte] at hspec
  rcases anyNonzero15_spec _ 15 hspec with ⟨vIdx, hv1, hv15, hall⟩
  let v : Fin 4 → ZMod 2 := idxToFin4 vIdx
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hidx : fin4Index (idxToFin4 vIdx) = vIdx :=
      (by decide : ∀ k < 16, fin4Index (idxToFin4 k) = k) vIdx (by omega)
    rw [show idxToFin4 vIdx = 0 from hv0] at hidx
    have h0 : fin4Index (0 : Fin 4 → ZMod 2) = 0 := by decide
    omega
  have hv_ker : v ∈ LinearMap.ker (polarForm ht) := by
    apply LinearMap.ext; intro w
    change polarVal (evalBV16 t) v w = 0
    have hlt_w : fin4Index w < 16 := by unfold fin4Index; split_ifs <;> omega
    have hvw_idx : fin4Index (v + w) = vIdx ^^^ fin4Index w := by
      have hidx_w : idxToFin4 (fin4Index w) = w := idxToFin4_fin4Index w
      conv_lhs => rw [← hidx_w]
      exact (by decide : ∀ a < 16, ∀ b < 16, fin4Index (idxToFin4 a + idxToFin4 b) = a ^^^ b)
        vIdx (by omega) (fin4Index w) hlt_w
    have hv_idx : fin4Index v = vIdx :=
      (by decide : ∀ k < 16, fin4Index (idxToFin4 k) = k) vIdx (by omega)
    have h0_idx : fin4Index (0 : Fin 4 → ZMod 2) = 0 := by decide
    have hw_ok := allFin16_spec _ 16 hall (fin4Index w) hlt_w
    rw [beq_iff_eq] at hw_ok
    simp only [polarVal, evalBV16, hvw_idx, hv_idx, h0_idx]
    have hx := congrArg boolToZ2 hw_ok
    rw [boolToZ2_xor, boolToZ2_xor, boolToZ2_xor] at hx
    change boolToZ2 (t.getLsbD (vIdx ^^^ fin4Index w)) + boolToZ2 (t.getLsbD vIdx) +
      (boolToZ2 (t.getLsbD (fin4Index w)) + boolToZ2 (t.getLsbD 0)) = 0 at hx
    calc _ = boolToZ2 (t.getLsbD (vIdx ^^^ fin4Index w)) + boolToZ2 (t.getLsbD vIdx) +
              (boolToZ2 (t.getLsbD (fin4Index w)) + boolToZ2 (t.getLsbD 0)) := by ring
      _ = 0 := hx
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (polarForm ht)) := by
    have hspan : Submodule.span (ZMod 2) {v} ≤ LinearMap.ker (polarForm ht) := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv_ker
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 :=
      finrank_span_singleton hv_ne
    exact h1 ▸ Submodule.finrank_mono hspan
  have hrn := LinearMap.finrank_range_add_finrank_ker (polarForm ht)
  have hdim4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
  have heven := altRank_even (polarForm_isAlt ht)
  unfold quadRank altRank at *
  rcases heven with ⟨k, hk⟩
  omega

/-- Canonical `Fin 4` quadratic-product rigidity. -/
lemma sharp_quad_prod_rigidity_fin4_canon {u v : F2Fun (Fin 4 → ZMod 2)}
    (hu : IsQuad u) (hv : IsQuad v) (huv : IsQuad (u * v))
    (hpol : ∀ x y, polarVal u x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2) :
    u * v = 0 ∨ u * v = u ∨ u * v = v ∨ u * v = u + v + (fun _ => 1) ∨
      quadRank huv ≤ 2 := by
  rcases fin4_canon_shift_eq hu hpol with ⟨s, hs⟩
  let u' := pullAff s LinearMap.id u
  let v' := pullAff s LinearMap.id v
  have hv' : IsQuad v' := pullAff_isQuad s LinearMap.id hv
  have huv' : IsQuad (u' * v') := by rw [← pullAff_mul]; exact pullAff_isQuad s LinearMap.id huv
  rcases fin4_quad_eq_xorSubMask hv' with ⟨csv, hlv, hvEq⟩
  let tv := xorSubMask quadBasis16 csv 0#16
  have hall := checkRigidityAll16_eq_true
  unfold checkRigidityAll16 at hall
  rw [Bool.and_eq_true] at hall
  -- Unshift helper: `pullAff s id (pullAff s id f) = f`
  have hunshift : ∀ f : F2Fun (Fin 4 → ZMod 2), pullAff s LinearMap.id (pullAff s LinearMap.id f) = f := by
    intro f; funext x
    simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, ← add_assoc,
      mod_z2_add_self, zero_add]
  have hdispatch : ∀ (tu : BitVec 16), u' = evalBV16 tu →
      checkRigidityPair16 tu tv = true →
      u * v = 0 ∨ u * v = u ∨ u * v = v ∨ u * v = u + v + (fun _ => 1) ∨ quadRank huv ≤ 2 := by
    intro tu hu_t hpair
    have huv_t : u' * v' = evalBV16 (tu &&& tv) := by rw [hu_t, hvEq, evalBV16_and]
    have hq16 : isQuad16 (tu &&& tv) = true := isQuad16_of_evalBV16_isQuad (huv_t ▸ huv')
    unfold checkRigidityPair16 at hpair
    change (if isQuad16 (tu &&& tv) then
      ((tu &&& tv) == 0#16) || ((tu &&& tv) == tu) || ((tu &&& tv) == tv) ||
      ((tu &&& tv) == (tu ^^^ tv ^^^ 0xFFFF#16)) || (!pfaff16 (tu &&& tv))
      else true) = true at hpair
    rw [hq16] at hpair
    simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpair
    rcases hpair with (((h0 | hu1) | hv1) | hxor) | hpf
    · left
      have h' : u' * v' = 0 := by rw [huv_t, h0, evalBV16_zero]
      rw [← hunshift (u * v), pullAff_mul, h']; rfl
    · right; left
      have h' : u' * v' = u' := by rw [huv_t, hu1, ← hu_t]
      rw [← hunshift (u * v), pullAff_mul, h', hunshift u]
    · right; right; left
      have h' : u' * v' = v' := by rw [huv_t, hv1, ← hvEq]
      rw [← hunshift (u * v), pullAff_mul, h', hunshift v]
    · right; right; right; left
      have h' : u' * v' = u' + v' + (fun _ => 1) := by
        rw [huv_t, hxor, evalBV16_xor_one, ← hu_t, ← hvEq]
      rw [← hunshift (u * v), pullAff_mul, h']
      funext x
      have hx1 := congrFun (hunshift u) x
      have hx2 := congrFun (hunshift v) x
      simp only [u', v', pullAff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Pi.add_apply] at hx1 hx2 ⊢
      rw [hx1, hx2]
    · right; right; right; right
      have hrk := quadRank_le_two_of_pfaff16_false (huv_t ▸ huv') hpf
      have hEq1 : quadRank huv' = quadRank (huv_t ▸ huv') := quadRank_congr huv' _ huv_t
      have hEq2 : polarForm huv = polarForm huv' := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        have h1 := pullAff_polarVal s LinearMap.id huv x y
        rw [pullAff_mul] at h1
        exact h1.symm
      unfold quadRank at hrk hEq1 ⊢
      rw [hEq2]; omega
  rcases hs with h1 | h2
  · exact hdispatch canonSymp16 h1 (checkQuadTree_spec _ quadBasis16 0#16 hall.1 csv hlv)
  · exact hdispatch (canonSymp16 ^^^ 0xFFFF#16) h2
      (checkQuadTree_spec _ quadBasis16 0#16 hall.2 csv hlv)

/-- **Theorem 62.1 (Sharp Quadratic-Product Rigidity on Any Finite-Dimensional `𝔽₂`-Space):**
If `u`, `v`, and `u * v` are all quadratic (`IsQuad`), then EITHER `u * v ∈ {0, u, v, u + v + 1}`
OR `quadRank (u * v) ≤ 2`! -/
theorem sharp_quad_prod_rigidity {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {u v : F2Fun E} (hu : IsQuad u) (hv : IsQuad v) (huv : IsQuad (u * v)) :
    u * v = 0 ∨ u * v = u ∨ u * v = v ∨ u * v = u + v + (fun _ => 1) ∨
      quadRank huv ≤ 2 := by
  have h_aff_left : ∀ {a b : F2Fun E} (ha : a ∈ affineSubspace E) (hb : IsQuad b)
      (hab : IsQuad (a * b)),
      a * b = 0 ∨ a * b = b ∨ quadRank hab ≤ 2 := by
    intro a b ha hb hab
    rcases ha with ⟨ℓ, c₀, haEq⟩
    by_cases hℓ : ℓ = 0
    · rcases z2_eq_zero_or_one c₀ with rfl | rfl
      · left; funext x; simp [Pi.mul_apply, haEq, hℓ]
      · right; left; funext x; simp [Pi.mul_apply, haEq, hℓ]
    · right; right
      have hex : ∃ a₀ : E, ℓ a₀ = 1 := by
        by_contra h; push Not at h; apply hℓ; ext x
        rcases z2_eq_zero_or_one (ℓ x) with h0 | h1
        · exact h0
        · exact absurd h1 (h x)
      rcases hex with ⟨a₀, ha₀⟩
      have hker_zero : pullBilin (LinearMap.ker ℓ).subtype (polarForm hab) = 0 := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        have h3 := congrFun (hab a₀ x y) 0
        rw [f2Deriv3_affine_mul_quad haEq hb a₀ x y 0] at h3
        have hbx : ℓ x = 0 := hx
        have hby : ℓ y = 0 := hy
        simp only [ha₀, hbx, hby, one_mul, zero_mul, add_zero, Pi.zero_apply] at h3
        change polarVal (a * b) x y = 0
        simp only [polarVal, Pi.mul_apply, haEq, map_add, map_zero, hbx, hby, add_zero, zero_add]
        calc c₀ * b (x + y) + c₀ * b x + c₀ * b y + c₀ * b 0
            = c₀ * polarVal b x y := by simp only [polarVal]; ring
          _ = 0 := by rw [h3, mul_zero]
      have hint := altRank_le_restrict_ker_add_two (polarForm hab) ℓ
      rw [hker_zero, (altRank_eq_zero_iff _).mpr rfl] at hint
      exact hint
  by_cases huAff : u ∈ affineSubspace E
  · rcases h_aff_left huAff hv huv with h0 | hv1 | hrk
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inl hv1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hrk)))
  by_cases hvAff : v ∈ affineSubspace E
  · have hvu : IsQuad (v * u) := by rw [mul_comm]; exact huv
    rcases h_aff_left hvAff hu hvu with h0 | hu1 | hrk
    · left; rw [mul_comm]; exact h0
    · right; left; rw [mul_comm]; exact hu1
    · right; right; right; right
      rwa [quadRank_congr huv hvu (mul_comm u v)]
  have hBu_ne : polarForm hu ≠ 0 := by
    intro h0; apply huAff
    rw [mem_affine_iff_polarVal_zero]
    intro a b; exact LinearMap.congr_fun (LinearMap.congr_fun h0 a) b
  have hBv_ne : polarForm hv ≠ 0 := by
    intro h0; apply hvAff
    rw [mem_affine_iff_polarVal_zero]
    intro a b; exact LinearMap.congr_fun (LinearMap.congr_fun h0 a) b
  by_cases hBeq : polarForm hu = polarForm hv
  · let w : F2Fun E := u + v
    have hwAff : w ∈ affineSubspace E := by
      rw [mem_affine_iff_polarVal_zero]
      intro a b
      rw [polarVal_add]
      have hEq := LinearMap.congr_fun (LinearMap.congr_fun hBeq a) b
      change polarVal u a b = polarVal v a b at hEq
      rw [hEq, z2_add_self]
    rcases hwAff with ⟨ℓ, c₀, hwEq⟩
    by_cases hℓ : ℓ = 0
    · rcases z2_eq_zero_or_one c₀ with rfl | rfl
      · right; left
        have hv_eq : v = u := by
          funext x
          have h0 : u x + v x = 0 := by simpa [w, hℓ] using hwEq x
          exact ((z2_eq_iff_add_eq_zero _ _).mpr h0).symm
        rw [hv_eq]; funext x; simp [Pi.mul_apply]
      · left
        have hv_eq : v = u + (fun _ => 1) := by
          funext x
          have h1 : u x + v x = 1 := by simpa [w, hℓ] using hwEq x
          rcases z2_eq_zero_or_one (u x) with hx | hx <;>
          rcases z2_eq_zero_or_one (v x) with hy | hy <;> simp_all
        rw [hv_eq]; funext x; simp [Pi.mul_apply, mul_add]
    · right; right; right; right
      have huw_eq : w * u = u + u * v := by
        funext x; simp only [w, Pi.mul_apply, Pi.add_apply, add_mul, z2_mul_self, mul_comm (v x)]
      have huw : IsQuad (w * u) := by rw [huw_eq]; exact isQuad_add hu huv
      have hex : ∃ a₀ : E, ℓ a₀ = 1 := by
        by_contra h; push Not at h; apply hℓ; ext x
        rcases z2_eq_zero_or_one (ℓ x) with h0 | h1
        · exact h0
        · exact absurd h1 (h x)
      rcases hex with ⟨a₀, ha₀⟩
      have hker_zero : pullBilin (LinearMap.ker ℓ).subtype (polarForm huv) = 0 := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        have h3 := congrFun (huw a₀ x y) 0
        rw [f2Deriv3_affine_mul_quad hwEq hu a₀ x y 0] at h3
        have hbx : ℓ x = 0 := hx
        have hby : ℓ y = 0 := hy
        simp only [ha₀, hbx, hby, one_mul, zero_mul, add_zero, Pi.zero_apply] at h3
        have hwu_xy : polarVal (w * u) x y = 0 := by
          simp only [polarVal, Pi.mul_apply, hwEq, map_add, map_zero, hbx, hby, add_zero, zero_add]
          calc c₀ * u (x + y) + c₀ * u x + c₀ * u y + c₀ * u 0
              = c₀ * polarVal u x y := by simp only [polarVal]; ring
            _ = 0 := by rw [h3, mul_zero]
        have huv_eq : u * v = u + w * u := by
          rw [huw_eq]; funext z
          simp only [Pi.add_apply, ← add_assoc, z2_add_self, zero_add]
        change polarVal (u * v) x y = 0
        rw [huv_eq, polarVal_add, h3, hwu_xy, add_zero]
      have hint := altRank_le_restrict_ker_add_two (polarForm huv) ℓ
      rw [hker_zero, (altRank_eq_zero_iff _).mpr rfl] at hint
      exact hint
  have hwedge := wedge4_eq_zero_of_isQuad_mul hu hv huv
  have hru_even := altRank_even (polarForm_isAlt hu)
  have hrv_even := altRank_even (polarForm_isAlt hv)
  have hru_ne0 : quadRank hu ≠ 0 := fun h => hBu_ne ((altRank_eq_zero_iff _).mp h)
  have hrv_ne0 : quadRank hv ≠ 0 := fun h => hBv_ne ((altRank_eq_zero_iff _).mp h)
  by_cases hru6 : 6 ≤ quadRank hu
  · exfalso
    rcases wedge4_ker_ge_six (polarForm_isAlt hu) (polarForm_isAlt hv) hru6 hwedge with h0 | hEq
    · exact hBv_ne h0
    · exact hBeq hEq.symm
  by_cases hrv6 : 6 ≤ quadRank hv
  · exfalso
    have hwedge' : ∀ a b c d, wedge4 (polarForm hv) (polarForm hu) a b c d = 0 := by
      intro a b c d
      have h0 := hwedge a b c d
      unfold wedge4 at h0 ⊢
      rw [← h0]; ring
    rcases wedge4_ker_ge_six (polarForm_isAlt hv) (polarForm_isAlt hu) hrv6 hwedge' with h0 | hEq
    · exact hBu_ne h0
    · exact hBeq hEq
  have h_rk4_left : ∀ {a b : F2Fun E} (ha : IsQuad a) (hb : IsQuad b) (hab : IsQuad (a * b)),
      polarForm ha ≠ 0 → polarForm hb ≠ 0 → polarForm ha ≠ polarForm hb →
      quadRank ha = 4 →
      (a * b = 0 ∨ a * b = a ∨ a * b = b ∨ a * b = a + b + (fun _ => 1) ∨ quadRank hab ≤ 2) := by
    intro a b ha hb hab hBa hBb hBne hrka
    have hwa := wedge4_eq_zero_of_isQuad_mul ha hb hab
    rcases wedge4_rk4_factor_fin4 (polarForm_isAlt ha) (polarForm_isAlt hb) hrka hwa with
      ⟨hker_le, π, σ, hπσ, hker_π⟩
    have hinv : ∀ w ∈ LinearMap.ker (polarForm ha), ∀ x : E, a (x + w) = a x ∧ b (x + w) = b x := by
      intro w hwa_ker x
      have hwb_ker : w ∈ LinearMap.ker (polarForm hb) := hker_le hwa_ker
      have hlin := deriv3_ker_lin_dep ha hb hab hwa_ker hwb_ker
      rcases bilin_lin_indep_z2 hBa hBb hBne hlin with ⟨ha0, hb0⟩
      have haw : polarVal a w x = 0 := LinearMap.congr_fun hwa_ker x
      have hbw : polarVal b w x = 0 := LinearMap.congr_fun hwb_ker x
      rw [polarVal_symm] at haw hbw
      simp only [polarVal] at haw hbw
      constructor
      · rw [z2_eq_iff_add_eq_zero]
        have : a (x + w) + a x = (a (x + w) + a x + a w + a 0) + (a w + a 0) := by
          ring_nf; simp [z2_two_eq_zero]
        rw [this, haw, ha0, add_zero]
      · rw [z2_eq_iff_add_eq_zero]
        have : b (x + w) + b x = (b (x + w) + b x + b w + b 0) + (b w + b 0) := by
          ring_nf; simp [z2_two_eq_zero]
        rw [this, hbw, hb0, add_zero]
    let a0 : F2Fun (Fin 4 → ZMod 2) := pullAff 0 σ a
    let b0 : F2Fun (Fin 4 → ZMod 2) := pullAff 0 σ b
    have ha0 : IsQuad a0 := pullAff_isQuad 0 σ ha
    have hb0 : IsQuad b0 := pullAff_isQuad 0 σ hb
    have hab0 : IsQuad (a0 * b0) := by
      rw [← pullAff_mul]; exact pullAff_isQuad 0 σ hab
    have hfac_a : a = pullAff 0 π a0 := by
      funext x
      have hw : x + σ (π x) ∈ LinearMap.ker (polarForm ha) := by
        rw [← hker_π]
        change π (x + σ (π x)) = 0
        rw [map_add]
        have := LinearMap.congr_fun hπσ (π x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        rw [this, mod_z2_add_self]
      have h1 := (hinv _ hw (σ (π x))).1
      have h2 : σ (π x) + (x + σ (π x)) = x := by
        rw [add_comm x (σ (π x)), ← add_assoc, mod_z2_add_self, zero_add]
      rw [h2] at h1
      simpa [pullAff, a0] using h1
    have hfac_b : b = pullAff 0 π b0 := by
      funext x
      have hw : x + σ (π x) ∈ LinearMap.ker (polarForm ha) := by
        rw [← hker_π]
        change π (x + σ (π x)) = 0
        rw [map_add]
        have := LinearMap.congr_fun hπσ (π x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        rw [this, mod_z2_add_self]
      have h1 := (hinv _ hw (σ (π x))).2
      have h2 : σ (π x) + (x + σ (π x)) = x := by
        rw [add_comm x (σ (π x)), ← add_assoc, mod_z2_add_self, zero_add]
      rw [h2] at h1
      simpa [pullAff, b0] using h1
    have hqa0 : quadRank ha0 = 4 := by
      have hle1 : quadRank ha0 ≤ 4 := by
        unfold quadRank altRank
        calc Module.finrank (ZMod 2) (LinearMap.range (polarForm ha0))
            ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.finrank_range_le _
          _ = 4 := by simp
      have hle2 : quadRank ha ≤ quadRank ha0 := by
        have hEq : polarForm ha = pullBilin π (polarForm ha0) := by
          ext x y
          have h1 := pullAff_polarVal 0 π ha0 x y
          rw [← hfac_a] at h1
          exact h1
        unfold quadRank; rw [hEq]; exact altRank_pullBilin_le π (polarForm ha0)
      omega
    have hne0 : polarForm ha0 ≠ 0 := fun h => by
      unfold quadRank at hqa0
      rw [(altRank_eq_zero_iff _).mpr h] at hqa0; omega
    rcases alt_symplectic_peel (polarForm_isAlt ha0) hne0 with ⟨e1, f1, h11, _, hrk1, _, _⟩
    let P1 := LinearMap.ker (polarForm ha0 e1) ⊓ LinearMap.ker (polarForm ha0 f1)
    change altRank (polarForm ha0) = altRank (pullBilin P1.subtype (polarForm ha0)) + 2 at hrk1
    have hne1 : pullBilin P1.subtype (polarForm ha0) ≠ 0 := fun h => by
      rw [(altRank_eq_zero_iff _).mpr h] at hrk1
      unfold quadRank at hqa0; omega
    rcases alt_symplectic_peel (pullBilin_isAlt P1.subtype (polarForm_isAlt ha0)) hne1 with
      ⟨e2', f2', h22, _, _, _, _⟩
    let e2 := e2'.1; let f2 := f2'.1
    have h22' : polarForm ha0 e2 f2 = 1 := h22
    let τ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      { toFun := fun v => v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul] }
    let τ_inv : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      { toFun := fun x => ![polarForm ha0 f1 x, polarForm ha0 e1 x,
          polarForm ha0 f2 x, polarForm ha0 e2 x]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    have hτ_left : τ_inv.comp τ = LinearMap.id := by
      have ha0_alt := polarForm_isAlt ha0
      have he12 : polarForm ha0 e1 e2 = 0 := e2'.2.1
      have hf12 : polarForm ha0 f1 e2 = 0 := e2'.2.2
      have he1f2 : polarForm ha0 e1 f2 = 0 := f2'.2.1
      have hf1f2 : polarForm ha0 f1 f2 = 0 := f2'.2.2
      apply LinearMap.ext; intro v; ext i; fin_cases i
      · change polarForm ha0 f1 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 0
        simp only [map_add, map_smul, smul_eq_mul, ha0_alt f1, isAlt_symm ha0_alt f1 e1,
          h11, hf12, hf1f2]; ring
      · change polarForm ha0 e1 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 1
        simp only [map_add, map_smul, smul_eq_mul, ha0_alt e1, h11, he12, he1f2]; ring
      · change polarForm ha0 f2 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 2
        simp only [map_add, map_smul, smul_eq_mul, ha0_alt f2, isAlt_symm ha0_alt f2 e2, h22',
          isAlt_symm ha0_alt f2 e1, isAlt_symm ha0_alt f2 f1, he1f2, hf1f2]; ring
      · change polarForm ha0 e2 (v 0 • e1 + v 1 • f1 + v 2 • e2 + v 3 • f2) = v 3
        simp only [map_add, map_smul, smul_eq_mul, ha0_alt e2, h22',
          isAlt_symm ha0_alt e2 e1, isAlt_symm ha0_alt e2 f1, he12, hf12]; ring
    have hτ_bij : Function.Bijective τ := by
      have hinj : Function.Injective τ :=
        Function.LeftInverse.injective (fun v => by simpa using LinearMap.congr_fun hτ_left v)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hτ_right : τ.comp τ_inv = LinearMap.id := by
      apply LinearMap.ext; intro y
      rcases hτ_bij.2 y with ⟨v, rfl⟩
      have h1 := LinearMap.congr_fun hτ_left v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 ⊢
      rw [h1]
    let a1 := pullAff 0 τ a0
    let b1 := pullAff 0 τ b0
    have ha1 : IsQuad a1 := pullAff_isQuad 0 τ ha0
    have hb1 : IsQuad b1 := pullAff_isQuad 0 τ hb0
    have hab1 : IsQuad (a1 * b1) := by rw [← pullAff_mul]; exact pullAff_isQuad 0 τ hab0
    have hpol1 : ∀ x y, polarVal a1 x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
      intro x y
      rw [pullAff_polarVal 0 τ ha0 x y]
      have ha0_alt := polarForm_isAlt ha0
      have he12 : polarForm ha0 e1 e2 = 0 := e2'.2.1
      have hf12 : polarForm ha0 f1 e2 = 0 := e2'.2.2
      have he1f2 : polarForm ha0 e1 f2 = 0 := f2'.2.1
      have hf1f2 : polarForm ha0 f1 f2 = 0 := f2'.2.2
      change polarForm ha0 (x 0 • e1 + x 1 • f1 + x 2 • e2 + x 3 • f2)
        (y 0 • e1 + y 1 • f1 + y 2 • e2 + y 3 • f2) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ha0_alt e1, ha0_alt f1, ha0_alt e2, ha0_alt f2, h11, h22',
        isAlt_symm ha0_alt f1 e1, isAlt_symm ha0_alt f2 e2, he12, hf12, he1f2, hf1f2,
        isAlt_symm ha0_alt e2 e1, isAlt_symm ha0_alt e2 f1,
        isAlt_symm ha0_alt f2 e1, isAlt_symm ha0_alt f2 f1]
      ring
    have hlift_a : a = pullAff 0 (τ_inv.comp π) a1 := by
      funext x
      have h1 : τ (τ_inv (π x)) = π x := LinearMap.congr_fun hτ_right (π x)
      calc a x = a0 (π x) := by rw [hfac_a]; simp [pullAff]
        _ = a0 (τ (τ_inv (π x))) := by rw [h1]
        _ = pullAff 0 (τ_inv.comp π) a1 x := by simp [pullAff, a1]
    have hlift_b : b = pullAff 0 (τ_inv.comp π) b1 := by
      funext x
      have h1 : τ (τ_inv (π x)) = π x := LinearMap.congr_fun hτ_right (π x)
      calc b x = b0 (π x) := by rw [hfac_b]; simp [pullAff]
        _ = b0 (τ (τ_inv (π x))) := by rw [h1]
        _ = pullAff 0 (τ_inv.comp π) b1 x := by simp [pullAff, b1]
    rcases sharp_quad_prod_rigidity_fin4_canon ha1 hb1 hab1 hpol1 with
      h0 | ha' | hb' | hxor | hrk
    · left; rw [hlift_a, hlift_b, ← pullAff_mul, h0]; rfl
    · right; left; rw [hlift_a, hlift_b, ← pullAff_mul, ha']
    · right; right; left; rw [hlift_a, hlift_b, ← pullAff_mul, hb']
    · right; right; right; left
      rw [hlift_a, hlift_b, ← pullAff_mul, hxor]; funext x; rfl
    · right; right; right; right
      have hEq : polarForm hab = pullBilin (τ_inv.comp π) (polarForm hab1) := by
        ext x y
        have h1 := pullAff_polarVal 0 (τ_inv.comp π) hab1 x y
        rw [pullAff_mul, ← hlift_a, ← hlift_b] at h1
        exact h1
      unfold quadRank at hrk ⊢
      rw [hEq]
      exact le_trans (altRank_pullBilin_le _ _) hrk
  rcases hru_even with ⟨ku, hku⟩
  rcases hrv_even with ⟨kv, hkv⟩
  have hku_cases : quadRank hu = 2 ∨ quadRank hu = 4 := by
    unfold quadRank at hru_ne0 hru6 ⊢; omega
  have hkv_cases : quadRank hv = 2 ∨ quadRank hv = 4 := by
    unfold quadRank at hrv_ne0 hrv6 ⊢; omega
  rcases hku_cases with hru2 | hru4
  · rcases hkv_cases with hrv2 | hrv4
    · right; right; right; right
      have hcodim := wedge4_rk2_rk2_codim_le_three (polarForm_isAlt hu) (polarForm_isAlt hv)
        hru2 hrv2 hBeq hwedge
      have hker_le : LinearMap.ker (polarForm hu) ⊓ LinearMap.ker (polarForm hv) ≤
          LinearMap.ker (polarForm huv) := by
        rintro w ⟨hwu, hwv⟩
        have hlin := deriv3_ker_lin_dep hu hv huv hwu hwv
        rcases bilin_lin_indep_z2 hBu_ne hBv_ne hBeq hlin with ⟨hu0, hv0⟩
        ext x
        have huw : polarVal u w x = 0 := LinearMap.congr_fun hwu x
        have hvw : polarVal v w x = 0 := LinearMap.congr_fun hwv x
        rw [polarVal_symm] at huw hvw
        simp only [polarVal] at huw hvw
        have hu_eq : u (x + w) = u x := by
          rw [z2_eq_iff_add_eq_zero]
          have : u (x + w) + u x = (u (x + w) + u x + u w + u 0) + (u w + u 0) := by
            ring_nf; simp [z2_two_eq_zero]
          rw [this, huw, hu0, add_zero]
        have hv_eq : v (x + w) = v x := by
          rw [z2_eq_iff_add_eq_zero]
          have : v (x + w) + v x = (v (x + w) + v x + v w + v 0) + (v w + v 0) := by
            ring_nf; simp [z2_two_eq_zero]
          rw [this, hvw, hv0, add_zero]
        have huw0 : u w = u 0 := (z2_eq_iff_add_eq_zero _ _).mpr hu0
        have hvw0 : v w = v 0 := (z2_eq_iff_add_eq_zero _ _).mpr hv0
        change polarVal (u * v) w x = 0
        rw [polarVal_symm]
        simp only [polarVal, Pi.mul_apply, hu_eq, hv_eq, huw0, hvw0]
        ring_nf; simp [z2_two_eq_zero]
      have hrk_le := altRank_le_codim_of_le_ker (polarForm huv) hker_le
      have heven := altRank_even (polarForm_isAlt huv)
      rcases heven with ⟨k, hk⟩
      unfold quadRank at *
      omega
    · have hvu : IsQuad (v * u) := by rw [mul_comm]; exact huv
      rcases h_rk4_left hv hu hvu hBv_ne hBu_ne (Ne.symm hBeq) hrv4 with
        h0 | hv1 | hu1 | hxor | hrk
      · left; rw [mul_comm]; exact h0
      · right; right; left; rw [mul_comm]; exact hv1
      · right; left; rw [mul_comm]; exact hu1
      · right; right; right; left; rw [mul_comm, hxor, add_comm v u]
      · right; right; right; right
        rwa [quadRank_congr huv hvu (mul_comm u v)]
  · exact h_rk4_left hu hv huv hBu_ne hBv_ne hBeq hru4

/-! ### 2.4 Multiplicative Closure of `rk2Span A` & Universal Base-Depth `SlackClosed 1` (Theorem 62.1b) -/

/-- The subspace `Q*(A) := Aff(E) ⊔ span { f ∈ A | IsQuad f ∧ quadRank f ≤ 2 }`. -/
def rk2Span {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (A : Submodule (ZMod 2) (F2Fun E)) : Submodule (ZMod 2) (F2Fun E) :=
  (affineSubspace E) ⊔
    Submodule.span (ZMod 2) { f : F2Fun E | f ∈ A ∧ ∃ hf : IsQuad f, quadRank hf ≤ 2 }

lemma affineSubspace_le_rk2Span {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (A : Submodule (ZMod 2) (F2Fun E)) :
    affineSubspace E ≤ rk2Span A := le_sup_left

lemma rk2Span_le {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {A : Submodule (ZMod 2) (F2Fun E)} (hAff : affineSubspace E ≤ A) :
    rk2Span A ≤ A := by
  apply sup_le hAff
  rw [Submodule.span_le]
  rintro f ⟨hfA, _⟩
  exact hfA

lemma mem_rk2Span_of_quadRank_le_two {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {A : Submodule (ZMod 2) (F2Fun E)} {f : F2Fun E} (hfA : f ∈ A)
    (hfQ : IsQuad f) (hrk : quadRank hfQ ≤ 2) :
    f ∈ rk2Span A :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, hfQ, hrk⟩)

/-- **Corollary of Theorem 62.1:** Whenever `affineSubspace E ≤ A ≤ quadSubspace E`,
`rk2Span A` is multiplicatively closed inside `A` (`IsMulClosedIn A (rk2Span A)`). -/
theorem rk2Span_isMulClosedIn {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    {A : Submodule (ZMod 2) (F2Fun E)}
    (hAff : affineSubspace E ≤ A) (hQuad : A ≤ quadSubspace E) :
    IsMulClosedIn A (rk2Span A) := by
  intro u hu v hv huvA
  have huQ : IsQuad u := hQuad (rk2Span_le hAff hu)
  have hvQ : IsQuad v := hQuad (rk2Span_le hAff hv)
  have huvQ : IsQuad (u * v) := hQuad huvA
  rcases sharp_quad_prod_rigidity huQ hvQ huvQ with h0 | hu1 | hv1 | hxor | hrk
  · rw [h0]; exact Submodule.zero_mem _
  · rw [hu1]; exact hu
  · rw [hv1]; exact hv
  · rw [hxor]
    have h1 : (fun _ : E => (1 : ZMod 2)) ∈ rk2Span A :=
      affineSubspace_le_rk2Span A ⟨0, 1, fun _ => by simp⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ hu hv) h1
  · exact mem_rk2Span_of_quadRank_le_two huvA huvQ hrk

/-- **Base `SlackClosed 0` Criterion:** If `Aff ≤ A ≤ Quad` and `¬ A ≤ rk2Span A`,
then `SlackClosed 0 A` holds. -/
theorem slackClosed_zero_of_not_le_rk2Span {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E]
    {A : Submodule (ZMod 2) (F2Fun E)}
    (hAff : affineSubspace E ≤ A) (hQuad : A ≤ quadSubspace E)
    (hProper : ¬ A ≤ rk2Span A) :
    SlackClosed 0 A := by
  intro m W hChain hAW hdim
  have hEq : A = W := Submodule.eq_of_le_of_finrank_le hAW (by omega)
  have hNotLe : ¬ W ≤ rk2Span A := hEq ▸ hProper
  rcases gateChain_exists_first_escape (affineSubspace_le_rk2Span A)
      (rk2Span_isMulClosedIn hAff hQuad) hChain hNotLe with ⟨_, _, _, _, huvW, huvNotA⟩
  exact huvNotA (hEq ▸ huvW)

/-- **Theorem 62.1b (Universal Base-Depth `SlackClosed 1` via Isotropic Annihilator Box):**
Given a linear family `q : M →ₗ F2Fun E` of quadratic forms (`A := Aff(E) ⊔ range q`),
an isotropic box `L : E_box →ₗ E` on which EVERY `f ∈ rk2Span A` restricts to `Aff(E_box)`,
and a linear functional `ψ : M →ₗ ZMod 2` with `ψ m₀ = 1` such that every `m : M` with
`quadRank (pullAff 0 L (q m)) ≤ 4` satisfies `ψ m = 0`:
then **`SlackClosed 1 A`** holds unconditionally! -/
theorem slackClosed1_of_annihilator_box
    {E E_box M : Type}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [AddCommGroup E_box] [Module (ZMod 2) E_box] [Fintype E_box]
    [AddCommGroup M] [Module (ZMod 2) M]
    (q : M →ₗ[ZMod 2] F2Fun E)
    (hqQuad : ∀ m : M, IsQuad (q m))
    (L : E_box →ₗ[ZMod 2] E)
    (hBoxIso : ∀ f ∈ rk2Span ((affineSubspace E) ⊔ LinearMap.range q),
      pullAff 0 L f ∈ affineSubspace E_box)
    (ψ : M →ₗ[ZMod 2] ZMod 2) (m₀ : M) (hm₀ : ψ m₀ = 1)
    (hAnn : ∀ m : M, quadRank (pullAff_isQuad 0 L (hqQuad m)) ≤ 4 → ψ m = 0) :
    SlackClosed 1 ((affineSubspace E) ⊔ LinearMap.range q) := by
  let A : Submodule (ZMod 2) (F2Fun E) := (affineSubspace E) ⊔ LinearMap.range q
  have hAffA : affineSubspace E ≤ A := le_sup_left
  have hQuadA : A ≤ quadSubspace E := by
    apply sup_le (affineSubspace_le_quadSubspace E)
    rintro _ ⟨m, rfl⟩
    exact hqQuad m
  have hProper : ¬ A ≤ rk2Span A := by
    intro hle
    have hm₀_mem : q m₀ ∈ rk2Span A := hle (Submodule.mem_sup_right (LinearMap.mem_range_self q m₀))
    have hAffBox := hBoxIso (q m₀) hm₀_mem
    have hpol0 : polarForm (pullAff_isQuad 0 L (hqQuad m₀)) = 0 := by
      ext a b
      exact polarVal_zero_of_mem_affine hAffBox a b
    have hrk0 : quadRank (pullAff_isQuad 0 L (hqQuad m₀)) = 0 :=
      (altRank_eq_zero_iff _).mpr hpol0
    have h0 := hAnn m₀ (by omega)
    rw [hm₀] at h0
    exact absurd h0 (by decide)
  refine slackClosed_succ_of_restrict (affineSubspace_le_rk2Span A) hProper
    (rk2Span_isMulClosedIn hAffA hQuadA) 0 ?_
  intro u hu v hv _
  have huAff := hBoxIso u hu
  have hvAff := hBoxIso v hv
  rcases huAff with ⟨ℓ, c₀, huEq⟩
  let K' : Submodule (ZMod 2) E_box := LinearMap.ker ℓ
  have : Fintype K' := Fintype.ofFinite K'
  let ι : K' →ₗ[ZMod 2] E_box := K'.subtype
  let L' : K' →ₗ[ZMod 2] E := L.comp ι
  refine ⟨K', inferInstance, inferInstance, inferInstance, 0, L', ?_, ?_⟩
  · apply Submodule.mem_sup_left
    rcases hvAff with ⟨ℓ₂, c₂, hvEq⟩
    refine ⟨c₀ • (ℓ₂.comp ι), c₀ * c₂, fun y => ?_⟩
    have hℓy : ℓ (ι y) = 0 := y.2
    have huy : u (L (ι y)) = c₀ := by
      have := huEq (ι y)
      simpa [pullAff, hℓy] using this
    have hvy : v (L (ι y)) = ℓ₂ (ι y) + c₂ := by
      simpa [pullAff] using hvEq (ι y)
    simp only [pullAff, L', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      zero_add, Pi.mul_apply, huy, hvy, LinearMap.smul_apply, smul_eq_mul]
    ring
  · let A' : Submodule (ZMod 2) (F2Fun K') := (affineSubspace K') ⊔ A.map (pullAff 0 L')
    have hAffA' : affineSubspace K' ≤ A' := le_sup_left
    have hQuadA' : A' ≤ quadSubspace K' := by
      apply sup_le (affineSubspace_le_quadSubspace K')
      rintro _ ⟨f, hfA, rfl⟩
      exact pullAff_isQuad 0 L' (hQuadA hfA)
    have hA'_eq : A' = (affineSubspace K') ⊔ LinearMap.range ((pullAff 0 L').comp q) := by
      apply le_antisymm
      · apply sup_le le_sup_left
        rintro _ ⟨f, hfA, rfl⟩
        rcases Submodule.mem_sup.mp hfA with ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup (pullAff_mem_affine 0 L' ha) ⟨m, rfl⟩
      · apply sup_le le_sup_left
        rintro _ ⟨m, rfl⟩
        exact Submodule.mem_sup_right ⟨q m, Submodule.mem_sup_right ⟨m, rfl⟩, rfl⟩
    let q' : M →ₗ[ZMod 2] F2Fun K' := (pullAff 0 L').comp q
    let S : Submodule (ZMod 2) (F2Fun K') := (affineSubspace K') ⊔ (LinearMap.ker ψ).map q'
    have hrk2_le_S : rk2Span A' ≤ S := by
      apply sup_le le_sup_left
      rw [Submodule.span_le]
      rintro f ⟨hfA', hfQ, hrk⟩
      rw [hA'_eq] at hfA'
      rcases Submodule.mem_sup.mp hfA' with ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩
      have hqm_pol : polarForm (pullAff_isQuad 0 L' (hqQuad m)) = polarForm hfQ := by
        ext x y
        change polarVal (q' m) x y = polarVal (a + q' m) x y
        rw [polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
      have hqm_rk : quadRank (pullAff_isQuad 0 L' (hqQuad m)) ≤ 2 := by
        unfold quadRank; rw [hqm_pol]; exact hrk
      have hbox_rk : quadRank (pullAff_isQuad 0 L (hqQuad m)) ≤ 4 := by
        have hint := altRank_le_restrict_ker_add_two (polarForm (pullAff_isQuad 0 L (hqQuad m))) ℓ
        have hpull : pullBilin ι (polarForm (pullAff_isQuad 0 L (hqQuad m))) =
            polarForm (pullAff_isQuad 0 L' (hqQuad m)) := by
          ext x y
          simp only [pullBilin, polarForm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            pullAff_polarVal 0 L (hqQuad m), pullAff_polarVal 0 L' (hqQuad m), L']
        change altRank (polarForm (pullAff_isQuad 0 L (hqQuad m))) ≤
          altRank (pullBilin ι (polarForm (pullAff_isQuad 0 L (hqQuad m)))) + 2 at hint
        rw [hpull] at hint
        unfold quadRank at hqm_rk ⊢
        omega
      have hψm : ψ m = 0 := hAnn m hbox_rk
      exact Submodule.add_mem_sup ha ⟨m, hψm, rfl⟩
    have hm₀_not_S : q' m₀ ∉ S := by
      intro hmem
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, _, ⟨m, hmKer, rfl⟩, hEq⟩
      have hdiff_aff : q' (m₀ + m) ∈ affineSubspace K' := by
        have h1 : q' (m₀ + m) = a := by
          rw [map_add, ← hEq]
          funext x; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
        rw [h1]; exact ha
      have hdiff_rk0 : quadRank (pullAff_isQuad 0 L' (hqQuad (m₀ + m))) = 0 := by
        rw [quadRank, altRank_eq_zero_iff]
        ext x y; exact polarVal_zero_of_mem_affine hdiff_aff x y
      have hbox_rk : quadRank (pullAff_isQuad 0 L (hqQuad (m₀ + m))) ≤ 4 := by
        have hint := altRank_le_restrict_ker_add_two
          (polarForm (pullAff_isQuad 0 L (hqQuad (m₀ + m)))) ℓ
        have hpull : pullBilin ι (polarForm (pullAff_isQuad 0 L (hqQuad (m₀ + m)))) =
            polarForm (pullAff_isQuad 0 L' (hqQuad (m₀ + m))) := by
          ext x y
          simp only [pullBilin, polarForm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            pullAff_polarVal 0 L (hqQuad (m₀ + m)), pullAff_polarVal 0 L' (hqQuad (m₀ + m)), L']
        change altRank (polarForm (pullAff_isQuad 0 L (hqQuad (m₀ + m)))) ≤
          altRank (pullBilin ι (polarForm (pullAff_isQuad 0 L (hqQuad (m₀ + m))))) + 2 at hint
        rw [hpull] at hint
        unfold quadRank at hdiff_rk0 ⊢
        omega
      have h0 := hAnn (m₀ + m) hbox_rk
      rw [map_add, hm₀, LinearMap.mem_ker.mp hmKer, add_zero] at h0
      exact absurd h0 (by decide)
    have hProper' : ¬ A' ≤ rk2Span A' := by
      intro hle
      have hmem : q' m₀ ∈ A' := by
        rw [hA'_eq]; exact Submodule.mem_sup_right ⟨m₀, rfl⟩
      exact hm₀_not_S (hrk2_le_S (hle hmem))
    exact slackClosed_zero_of_not_le_rk2Span hAffA' hQuadA' hProper'

/-! ## Section 3: Polynomial Engine, Linear Codim-`t` `dim Q*` Scaling (Theorem 62.2), & Cayley–Hamilton Degree-6 Annihilator (Theorem 62.3) -/

/-! ### 3.1 Polynomial Vectors, `polyMulF2` Bridge, & Degree-Echelon Sumset Lemma -/

lemma exists_mem_ne_zero_of_ne_bot {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Submodule (ZMod 2) V} (h : S ≠ ⊥) : ∃ v ∈ S, v ≠ 0 := by
  by_contra hall; push Not at hall; apply h; rw [eq_bot_iff]; intro v hv; exact hall v hv

lemma finrank_pos_of_ne_bot {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {S : Submodule (ZMod 2) V} (h : S ≠ ⊥) :
    0 < Module.finrank (ZMod 2) S := by
  rcases exists_mem_ne_zero_of_ne_bot h with ⟨v, hv, hne⟩
  have hle : Submodule.span (ZMod 2) {v} ≤ S := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 := finrank_span_singleton hne
  have h2 := Submodule.finrank_mono hle
  omega

/-- Embed a length-`n` binary vector as a polynomial over `ZMod 2` of degree `< n`. -/
noncomputable def vecToPoly (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) where
  toFun a := ∑ i : Fin n, Polynomial.monomial i.1 (a i)
  map_add' a b := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, Polynomial.smul_monomial,
      smul_eq_mul]

lemma vecToPoly_coeff (n : ℕ) (a : Fin n → ZMod 2) (k : ℕ) :
    (vecToPoly n a).coeff k = if h : k < n then a ⟨k, h⟩ else 0 := by
  have hsum : (vecToPoly n a).coeff k = ∑ i : Fin n, (Polynomial.monomial i.1 (a i)).coeff k :=
    map_sum (Polynomial.lcoeff (ZMod 2) k) (fun i : Fin n => Polynomial.monomial i.1 (a i)) Finset.univ
  rw [hsum]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hne' : i.1 ≠ k := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro i _
    have hne : i.1 ≠ k := by omega
    simp [hne]

lemma vecToPoly_coeff_eq_zero_of_ge {n : ℕ} (a : Fin n → ZMod 2) {k : ℕ} (hk : n ≤ k) :
    (vecToPoly n a).coeff k = 0 := by
  rw [vecToPoly_coeff]; split_ifs with h <;> [omega; rfl]

lemma vecToPoly_injective (n : ℕ) : Function.Injective (vecToPoly n) := by
  intro a b h
  ext i
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i.1) h
  simpa [vecToPoly_coeff, i.isLt] using hc

lemma vecToPoly_mul_coeff_eq_zero_of_ge {na nb : ℕ}
    (a : Fin na → ZMod 2) (b : Fin nb → ZMod 2) {k : ℕ} (hk : na + nb - 1 ≤ k) :
    (vecToPoly na a * vecToPoly nb b).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : i < na
  · have hj : nb ≤ j := by omega
    rw [vecToPoly_coeff_eq_zero_of_ge b hj, mul_zero]
  · rw [vecToPoly_coeff_eq_zero_of_ge a (by omega), zero_mul]

lemma vecToPoly_single (n : ℕ) (i : Fin n) :
    vecToPoly n (Pi.single i (1 : ZMod 2)) = Polynomial.X ^ i.1 := by
  ext k
  rw [vecToPoly_coeff, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · have hne : (⟨k, h1⟩ : Fin n) ≠ i := fun h => h2 (congrArg Fin.val h)
    simp [Pi.single_eq_of_ne hne]
  · omega
  · rfl

/-- Split `Fin (na + nb) → ZMod 2` into `(Fin na → ZMod 2) × (Fin nb → ZMod 2)`. -/
def splitPairEquiv (na nb : ℕ) :
    (Fin (na + nb) → ZMod 2) ≃ₗ[ZMod 2] ((Fin na → ZMod 2) × (Fin nb → ZMod 2)) where
  toFun x := (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩,
              fun j => x ⟨na + j.1, Nat.add_lt_add_left j.isLt na⟩)
  invFun ab := fun idx =>
    if h : idx.1 < na then ab.1 ⟨idx.1, h⟩
    else ab.2 ⟨idx.1 - na, by omega⟩
  left_inv x := by
    ext idx; dsimp only
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv ab := by
    ext i
    · dsimp only; simp [i.isLt]
    · dsimp only
      have h : ¬ (na + i.1 < na) := by omega
      simp [h]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inner product `⟨m, p⟩ = ∑_{k < na + nb - 1} m_k · coeff_k(p)`. -/
def mulInner (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    Polynomial (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun p := ∑ k : Fin (na + nb - 1), m k * p.coeff k.1
  map_add' p q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r p := by simp [Finset.mul_sum, mul_left_comm]

/-- Quadratic form `q_m(a, b) = ⟨m, A(x) · B(x)⟩` on `(Fin na → ZMod 2) × (Fin nb → ZMod 2)`. -/
noncomputable def mulQuad (na nb : ℕ) :
    (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun ((Fin na → ZMod 2) × (Fin nb → ZMod 2)) where
  toFun m := fun ab => mulInner na nb m (vecToPoly na ab.1 * vecToPoly nb ab.2)
  map_add' m₁ m₂ := by
    funext ab; simp only [Pi.add_apply, mulInner, LinearMap.coe_mk, AddHom.coe_mk, add_mul,
      Finset.sum_add_distrib]
  map_smul' r m := by
    funext ab; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mulInner,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc]

lemma mulQuad_polarVal (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2)
    (x y : (Fin na → ZMod 2) × (Fin nb → ZMod 2)) :
    polarVal (mulQuad na nb m) x y =
      mulInner na nb m (vecToPoly na x.1 * vecToPoly nb y.2) +
      mulInner na nb m (vecToPoly na y.1 * vecToPoly nb x.2) := by
  simp only [polarVal, mulQuad, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, map_add, map_zero, mul_zero, add_mul, mul_add]
  ring_nf; simp [z2_two_eq_zero]

lemma mulQuad_isQuad (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    IsQuad (mulQuad na nb m) := by
  rw [isQuad_iff_deriv2_const]
  intro a b x
  rw [mulQuad_polarVal]
  simp only [f2Deriv, mulQuad, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_add, Prod.snd_add, map_add, add_mul, mul_add]
  ring_nf; simp [z2_two_eq_zero, z2_four_eq_zero]

lemma polyMulF2_eq_mulQuad_coord (na nb : ℕ) (x : Fin (na + nb) → ZMod 2) (k : Fin (na + nb - 1)) :
    boolToZ2 (polyMulF2 na nb (fun i => z2ToBool (x i)) k) =
      ((vecToPoly na (splitPairEquiv na nb x).1) * (vecToPoly nb (splitPairEquiv na nb x).2)).coeff k.1 := by
  unfold polyMulF2
  -- Turn the `List.foldl` into a `Finset.sum` over `Fin na`
  have hfold : ∀ (l : List (Fin na)) (init : Bool),
      boolToZ2 (l.foldl (fun acc i =>
        if h : i.1 ≤ k.1 ∧ k.1 - i.1 < nb then
          xor acc (z2ToBool (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩) &&
                   z2ToBool (x ⟨na + (k.1 - i.1), Nat.add_lt_add_left h.2 na⟩))
        else acc) init) =
      boolToZ2 init + (l.map fun i =>
        if h : i.1 ≤ k.1 ∧ k.1 - i.1 < nb then
          x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩ *
          x ⟨na + (k.1 - i.1), Nat.add_lt_add_left h.2 na⟩
        else 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        split_ifs with h
        · simp [boolToZ2_xor, boolToZ2_and, add_assoc]
        · simp
  rw [hfold, show boolToZ2 false = 0 from rfl, zero_add, ← Fin.sum_univ_def, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (vecToPoly na (splitPairEquiv na nb x).1).coeff i *
    (vecToPoly nb (splitPairEquiv na nb x).2).coeff j) k.1]
  let N := max na (k.1 + 1)
  let g : ℕ → ZMod 2 := fun i =>
    if h : i < na ∧ i ≤ k.1 ∧ k.1 - i < nb then
      x ⟨i, Nat.lt_of_lt_of_le h.1 (Nat.le_add_right na nb)⟩ *
      x ⟨na + (k.1 - i), Nat.add_lt_add_left h.2.2 na⟩
    else 0
  have h1 :
      ∑ i : Fin na,
        (if h : i.1 ≤ k.1 ∧ k.1 - i.1 < nb then
          x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩ *
          x ⟨na + (k.1 - i.1), Nat.add_lt_add_left h.2 na⟩
        else 0) = ∑ i ∈ Finset.range N, g i := by
    have h1a :
        ∑ i : Fin na,
          (if h : i.1 ≤ k.1 ∧ k.1 - i.1 < nb then
            x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩ *
            x ⟨na + (k.1 - i.1), Nat.add_lt_add_left h.2 na⟩
          else 0) = ∑ i : Fin na, g i.1 := by
      apply Finset.sum_congr rfl; intro i _
      simp only [g, i.isLt, true_and]
    rw [h1a, Fin.sum_univ_eq_sum_range g na]
    exact Finset.sum_subset (Finset.range_mono (le_max_left na (k.1 + 1))) (fun i _ hni => by
      simp only [Finset.mem_range] at hni
      simp only [g]; split_ifs with h <;> [omega; rfl])
  have h2 :
      ∑ i ∈ Finset.range (k.1 + 1),
        (vecToPoly na (splitPairEquiv na nb x).1).coeff i *
        (vecToPoly nb (splitPairEquiv na nb x).2).coeff (k.1 - i) =
      ∑ i ∈ Finset.range N, g i := by
    have h2a :
        ∑ i ∈ Finset.range (k.1 + 1),
          (vecToPoly na (splitPairEquiv na nb x).1).coeff i *
          (vecToPoly nb (splitPairEquiv na nb x).2).coeff (k.1 - i) =
        ∑ i ∈ Finset.range (k.1 + 1), g i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hk1 : i ≤ k.1 := Nat.lt_succ_iff.mp hi
      simp only [vecToPoly_coeff, splitPairEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, g]
      by_cases hia : i < na
      · by_cases hnb : k.1 - i < nb
        · simp [hia, hk1, hnb]
        · simp [hia, hk1, hnb]
      · simp [hia]
    rw [h2a]
    exact Finset.sum_subset (Finset.range_mono (le_max_right na (k.1 + 1))) (fun i _ hni => by
      simp only [Finset.mem_range] at hni
      simp only [g]; split_ifs with h <;> [omega; rfl])
  exact h1.trans h2.symm

lemma ambientSubspace_polyMulF2_finrank {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2 na nb)) =
      Module.finrank (ZMod 2) (affineSubspace (Fin (na + nb) → ZMod 2)) + (na + nb - 1) := by
  let e := splitPairEquiv na nb
  let Q : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun (Fin (na + nb) → ZMod 2) :=
    (pullAff 0 e.toLinearMap).comp (mulQuad na nb)
  have hAmb : ambientSubspace (polyMulF2 na nb) =
      (affineSubspace (Fin (na + nb) → ZMod 2)) ⊔ LinearMap.range Q := by
    unfold ambientSubspace
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, ?_⟩
      funext x
      simp only [Q, LinearMap.comp_apply, pullAff, mulQuad, mulInner, LinearMap.coe_mk,
        AddHom.coe_mk, zero_add]
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, one_mul]
        exact (polyMulF2_eq_mulQuad_coord na nb x k).symm
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    · rintro _ ⟨m, rfl⟩
      have hEq : Q m = ∑ k : Fin (na + nb - 1), m k •
          (fun x : Fin (na + nb) → ZMod 2 => boolToZ2 (polyMulF2 na nb (fun i => z2ToBool (x i)) k)) := by
        funext x
        simp only [Q, LinearMap.comp_apply, pullAff, mulQuad, mulInner, LinearMap.coe_mk,
          AddHom.coe_mk, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [polyMulF2_eq_mulQuad_coord]; rfl
      rw [hEq]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Show `Q` is injective AND `affineSubspace ⊓ range Q = ⊥`:
  have hQ_not_aff : ∀ m : Fin (na + nb - 1) → ZMod 2, m ≠ 0 →
      Q m ∉ affineSubspace (Fin (na + nb) → ZMod 2) := by
    intro m hm hAff
    have hex : ∃ k : Fin (na + nb - 1), m k = 1 := by
      by_contra h; push Not at h; apply hm; ext k
      rcases z2_eq_zero_or_one (m k) with h0 | h1
      · exact h0
      · exact absurd h1 (h k)
    rcases hex with ⟨k, hk⟩
    let i0 : Fin na := ⟨min k.1 (na - 1), by omega⟩
    let j0 : Fin nb := ⟨k.1 - min k.1 (na - 1), by have := k.isLt; omega⟩
    have hij : i0.1 + j0.1 = k.1 := by dsimp [i0, j0]; omega
    let x1 : Fin (na + nb) → ZMod 2 := e.symm (Pi.single i0 1, 0)
    let x2 : Fin (na + nb) → ZMod 2 := e.symm (0, Pi.single j0 1)
    have h0 := polarVal_zero_of_mem_affine hAff x1 x2
    have hval : polarVal (Q m) x1 x2 = m k := by
      have hp := pullAff_polarVal 0 e.toLinearMap (mulQuad_isQuad na nb m) x1 x2
      change polarVal (Q m) x1 x2 = polarVal (mulQuad na nb m) (e x1) (e x2) at hp
      rw [hp, mulQuad_polarVal]
      have hx1 : e x1 = (Pi.single i0 1, 0) := e.apply_symm_apply _
      have hx2 : e x2 = (0, Pi.single j0 1) := e.apply_symm_apply _
      rw [hx1, hx2]
      simp only [map_zero, mul_zero, add_zero, vecToPoly_single, ← pow_add, hij]
      simp only [mulInner, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        have hne : r.1 ≠ k.1 := fun h => hrk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hval, hk] at h0
    exact absurd h0 (by decide)
  have hQ_inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    by_contra hne
    exact hQ_not_aff m hne (hm.symm ▸ Submodule.zero_mem _)
  have hdisj : (affineSubspace (Fin (na + nb) → ZMod 2)) ⊓ LinearMap.range Q = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨hfAff, ⟨m, rfl⟩⟩
    by_cases hm : m = 0
    · simp [hm]
    · exact absurd hfAff (hQ_not_aff m hm)
  rw [hAmb]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (affineSubspace (Fin (na + nb) → ZMod 2)) (LinearMap.range Q)
  rw [hdisj, finrank_bot, add_zero] at hsup
  have hQ_dim : Module.finrank (ZMod 2) (LinearMap.range Q) = na + nb - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Q
    rw [LinearMap.ker_eq_bot.mpr hQ_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  omega

/-- Elementary integer sumset inequality `|A| + |B| - 1 ≤ |A + B|` for nonempty `Finset ℕ`. -/
lemma finset_nat_sumset_card_ge {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A.image (fun a => a + B.max' hB) ∪ B.image (fun b => A.min' hA + b)).card + 1 := by
  let S1 := A.image (fun a => a + B.max' hB)
  let S2 := B.image (fun b => A.min' hA + b)
  have hc1 : S1.card = A.card := Finset.card_image_of_injective A (fun x y h => by omega)
  have hc2 : S2.card = B.card := Finset.card_image_of_injective B (fun x y h => by omega)
  have hinter : S1 ∩ S2 ⊆ {A.min' hA + B.max' hB} := by
    intro x hx
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨⟨a, ha, rfl⟩, ⟨b, hb, hEq⟩⟩
    have ha_ge : A.min' hA ≤ a := Finset.min'_le A a ha
    have hb_le : b ≤ B.max' hB := Finset.le_max' B b hb
    rw [Finset.mem_singleton]
    omega
  have hinter_card : (S1 ∩ S2).card ≤ 1 :=
    le_trans (Finset.card_le_card hinter) (by simp)
  have hunion := Finset.card_union_add_card_inter S1 S2
  change A.card + B.card ≤ (S1 ∪ S2).card + 1
  omega

/-- Degree-echelon dimension identity: for any subspace `U ≤ Fin n → ZMod 2`, the number of
distinct `natDegree`s of nonzero polynomials in `vecToPoly n '' U` equals `finrank U`. -/
lemma card_natDegree_set_eq_finrank {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    open Classical in
    ((Finset.range n).filter (fun d => ∃ u ∈ U, u ≠ 0 ∧ (vecToPoly n u).natDegree = d)).card =
      Module.finrank (ZMod 2) U := by
  classical
  suffices ∀ k ≤ n,
      let Uk : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        U ⊓ { carrier := { u | ∀ i : Fin n, k ≤ i.1 → u i = 0 }
              add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
              zero_mem' := fun _ _ => rfl
              smul_mem' := fun r {a} ha i hi => by simp [ha i hi] }
      ((Finset.range k).filter (fun d => ∃ u ∈ Uk, u ≠ 0 ∧ (vecToPoly n u).natDegree = d)).card =
        Module.finrank (ZMod 2) Uk by
    have h := this n le_rfl
    dsimp only at h
    have hUn : U ⊓ { carrier := { u | ∀ i : Fin n, n ≤ i.1 → u i = 0 }
                     add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
                     zero_mem' := fun _ _ => rfl
                     smul_mem' := fun r {a} ha i hi => by simp [ha i hi] } = U := by
      rw [inf_eq_left]; intro u _ i hi; exact absurd i.isLt (by omega)
    rw [hUn] at h
    exact h
  intro k hk
  induction k with
  | zero =>
      dsimp only
      have hbot : U ⊓ { carrier := { u | ∀ i : Fin n, 0 ≤ i.1 → u i = 0 }
                        add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
                        zero_mem' := fun _ _ => rfl
                        smul_mem' := fun r {a} ha i hi => by simp [ha i hi] } = ⊥ := by
        rw [eq_bot_iff]; rintro u ⟨_, hu⟩; ext i; exact hu i (Nat.zero_le _)
      rw [hbot, finrank_bot]; simp
  | succ k ih =>
      dsimp only
      let U1 : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        U ⊓ { carrier := { u | ∀ i : Fin n, k + 1 ≤ i.1 → u i = 0 }
              add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
              zero_mem' := fun _ _ => rfl
              smul_mem' := fun r {a} ha i hi => by simp [ha i hi] }
      let U0 : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        U ⊓ { carrier := { u | ∀ i : Fin n, k ≤ i.1 → u i = 0 }
              add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
              zero_mem' := fun _ _ => rfl
              smul_mem' := fun r {a} ha i hi => by simp [ha i hi] }
      have hih : ((Finset.range k).filter (fun d => ∃ u ∈ U0, u ≠ 0 ∧ (vecToPoly n u).natDegree = d)).card =
          Module.finrank (ZMod 2) U0 := ih (by omega)
      let pk : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨k, by omega⟩
      have hker : U1 ⊓ LinearMap.ker pk = U0 := by
        ext u
        simp only [Submodule.mem_inf, LinearMap.mem_ker, pk, LinearMap.proj_apply, U1, U0,
          Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨huU, hu1⟩, huk⟩
          refine ⟨huU, fun i hi => ?_⟩
          rcases Nat.eq_or_lt_of_le hi with hEq | hlt
          · have : i = ⟨k, by omega⟩ := Fin.ext hEq.symm
            rw [this]; exact huk
          · exact hu1 i hlt
        · rintro ⟨huU, hu0⟩
          exact ⟨⟨huU, fun i hi => hu0 i (by omega)⟩, hu0 ⟨k, by omega⟩ le_rfl⟩
      have hrn := finrank_map_add_finrank_inf_ker U1 pk
      rw [hker] at hrn
      have hdeg_lt : ∀ u ∈ U1, ∀ d < k, (vecToPoly n u).natDegree = d → u ∈ U0 := by
        intro u hu1 d hd hdeg
        refine ⟨hu1.1, fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with hEq | hlt
        · have hc : (vecToPoly n u).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [vecToPoly_coeff, dite_eq_left (by omega : k < n)] at hc
          have : i = ⟨k, by omega⟩ := Fin.ext hEq.symm
          rw [this]; exact hc
        · exact hu1.2 i hlt
      by_cases hzero : U1.map pk = ⊥
      · have hdim_eq : Module.finrank (ZMod 2) U1 = Module.finrank (ZMod 2) U0 := by
          rw [hzero, finrank_bot, zero_add] at hrn; exact hrn.symm
        have hUeq : U1 = U0 := by
          apply le_antisymm
          · intro u hu1
            have hu0k : pk u = 0 := by
              have : pk u ∈ U1.map pk := Submodule.mem_map_of_mem hu1
              rw [hzero, Submodule.mem_bot] at this; exact this
            rw [← hker]; exact ⟨hu1, hu0k⟩
          · intro u hu0; exact ⟨hu0.1, fun i hi => hu0.2 i (by omega)⟩
        have hno_k : ¬ ∃ u ∈ U1, u ≠ 0 ∧ (vecToPoly n u).natDegree = k := by
          rintro ⟨u, hu1, hne, hdeg⟩
          have hu0 : u ∈ U0 := hUeq ▸ hu1
          have hck : (vecToPoly n u).coeff k = 0 := by
            rw [vecToPoly_coeff, dite_eq_left (by omega : k < n)]; exact hu0.2 ⟨k, by omega⟩ le_rfl
          have hlead : (vecToPoly n u).leadingCoeff ≠ 0 := by
            intro h0
            apply hne
            have hp0 : vecToPoly n u = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
            exact vecToPoly_injective n (by rw [hp0, map_zero])
          rw [Polynomial.leadingCoeff, hdeg] at hlead
          exact hlead hck
        have hset : (Finset.range (k + 1)).filter (fun d => ∃ u ∈ U1, u ≠ 0 ∧ (vecToPoly n u).natDegree = d) =
            (Finset.range k).filter (fun d => ∃ u ∈ U0, u ≠ 0 ∧ (vecToPoly n u).natDegree = d) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hd, u, hu1, hne, hdeg⟩
            have hdk : d ≠ k := fun h => hno_k ⟨u, hu1, hne, h ▸ hdeg⟩
            exact ⟨by omega, u, hUeq ▸ hu1, hne, hdeg⟩
          · rintro ⟨hd, u, hu0, hne, hdeg⟩
            exact ⟨by omega, u, hUeq.symm ▸ hu0, hne, hdeg⟩
        rw [hset, hih, hdim_eq]
      · have hmap_dim : Module.finrank (ZMod 2) (U1.map pk) = 1 := by
          have hpos : 0 < Module.finrank (ZMod 2) (U1.map pk) := finrank_pos_of_ne_bot hzero
          have hle : Module.finrank (ZMod 2) (U1.map pk) ≤ 1 := by
            simpa using Submodule.finrank_le (U1.map pk)
          omega
        have hex_k : ∃ u ∈ U1, u ≠ 0 ∧ (vecToPoly n u).natDegree = k := by
          rcases exists_mem_ne_zero_of_ne_bot hzero with ⟨y, ⟨u, hu1, rfl⟩, hyne⟩
          have huk : u ⟨k, by omega⟩ = 1 := by
            rcases z2_eq_zero_or_one (u ⟨k, by omega⟩) with h0 | h1
            · exact absurd h0 hyne
            · exact h1
          have hune : u ≠ 0 := fun h0 => by
            simp [h0] at huk
          refine ⟨u, hu1, hune, ?_⟩
          apply le_antisymm
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro m hm
            rw [vecToPoly_coeff]; split_ifs with hmn
            · exact hu1.2 ⟨m, hmn⟩ (show k + 1 ≤ m by omega)
            · rfl
          · refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [vecToPoly_coeff, dite_eq_left (by omega : k < n), huk]
            decide
        have hset : (Finset.range (k + 1)).filter (fun d => ∃ u ∈ U1, u ≠ 0 ∧ (vecToPoly n u).natDegree = d) =
            insert k ((Finset.range k).filter (fun d => ∃ u ∈ U0, u ≠ 0 ∧ (vecToPoly n u).natDegree = d)) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hd, u, hu1, hne, hdeg⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hd) with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt, u, hdeg_lt u hu1 d hlt hdeg, hne, hdeg⟩
          · rintro (rfl | ⟨hlt, u, hu0, hne, hdeg⟩)
            · exact ⟨by omega, hex_k⟩
            · exact ⟨by omega, u, ⟨hu0.1, fun i hi => hu0.2 i (by omega)⟩, hne, hdeg⟩
        have hnotmem : k ∉ (Finset.range k).filter (fun d => ∃ u ∈ U0, u ≠ 0 ∧ (vecToPoly n u).natDegree = d) := by
          simp
        rw [hset, Finset.card_insert_of_notMem hnotmem, hih]
        change Module.finrank (ZMod 2) U0 + 1 = Module.finrank (ZMod 2) U1
        omega

/-- **Degree-Echelon Polynomial Sumset Lemma:** For any nonzero subspaces
`U ≤ Fin na → ZMod 2` and `V ≤ Fin nb → ZMod 2`, the bilinear product span
`S := span { polyVec (u * v) | u ∈ U, v ∈ V } ≤ Fin (na + nb - 1) → ZMod 2`
satisfies `finrank U + finrank V ≤ finrank S + 1`. -/
theorem poly_mul_span_finrank_ge {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (hU : 1 ≤ Module.finrank (ZMod 2) U) (hV : 1 ≤ Module.finrank (ZMod 2) V) :
    let prodVec : (Fin na → ZMod 2) → (Fin nb → ZMod 2) → (Fin (na + nb - 1) → ZMod 2) :=
      fun a b k => (vecToPoly na a * vecToPoly nb b).coeff k.1
    let S : Submodule (ZMod 2) (Fin (na + nb - 1) → ZMod 2) :=
      Submodule.span (ZMod 2) { w | ∃ a ∈ U, ∃ b ∈ V, w = prodVec a b }
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) S + 1 := by
  classical
  intro prodVec S
  let DA := (Finset.range na).filter (fun d => ∃ u ∈ U, u ≠ 0 ∧ (vecToPoly na u).natDegree = d)
  let DB := (Finset.range nb).filter (fun d => ∃ v ∈ V, v ≠ 0 ∧ (vecToPoly nb v).natDegree = d)
  let DS := (Finset.range (na + nb - 1)).filter
    (fun d => ∃ w ∈ S, w ≠ 0 ∧ (vecToPoly (na + nb - 1) w).natDegree = d)
  have hDA : DA.card = Module.finrank (ZMod 2) U := card_natDegree_set_eq_finrank U
  have hDB : DB.card = Module.finrank (ZMod 2) V := card_natDegree_set_eq_finrank V
  have hDS : DS.card = Module.finrank (ZMod 2) S := card_natDegree_set_eq_finrank S
  have hAne : DA.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : DB.Nonempty := Finset.card_pos.mp (by omega)
  have hprod_poly : ∀ (a : Fin na → ZMod 2) (b : Fin nb → ZMod 2),
      vecToPoly (na + nb - 1) (prodVec a b) = vecToPoly na a * vecToPoly nb b := by
    intro a b; ext k
    rw [vecToPoly_coeff]
    split_ifs with hk
    · rfl
    · exact (vecToPoly_mul_coeff_eq_zero_of_ge a b (by omega)).symm
  have hsum_mem : ∀ d ∈ DA, ∀ e ∈ DB, d + e ∈ DS := by
    intro d hd e he
    rw [Finset.mem_filter, Finset.mem_range] at hd he
    rcases hd with ⟨hdlt, a, haU, hane, hda⟩
    rcases he with ⟨helt, b, hbV, hbne, hdb⟩
    have hpa : vecToPoly na a ≠ 0 := fun h0 => hane (vecToPoly_injective na (by rw [h0, map_zero]))
    have hpb : vecToPoly nb b ≠ 0 := fun h0 => hbne (vecToPoly_injective nb (by rw [h0, map_zero]))
    have hpab : vecToPoly na a * vecToPoly nb b ≠ 0 := mul_ne_zero hpa hpb
    have hw_ne : prodVec a b ≠ 0 := fun h0 => hpab (by rw [← hprod_poly, h0, map_zero])
    have hw_mem : prodVec a b ∈ S := Submodule.subset_span ⟨a, haU, b, hbV, rfl⟩
    have hdeg : (vecToPoly (na + nb - 1) (prodVec a b)).natDegree = d + e := by
      rw [hprod_poly, Polynomial.natDegree_mul hpa hpb, hda, hdb]
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, prodVec a b, hw_mem, hw_ne, hdeg⟩
  have hsub : DA.image (fun a => a + DB.max' hBne) ∪ DB.image (fun b => DA.min' hAne + b) ⊆ DS := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hsum_mem a ha _ (Finset.max'_mem DB hBne)
    · exact hsum_mem _ (Finset.min'_mem DA hAne) b hb
  have hcard_le := Finset.card_le_card hsub
  have hsumset := finset_nat_sumset_card_ge hAne hBne
  omega

/-! ### 3.2 Block Hankel Rank Doubling & Polynomial Shift Subspaces -/

/-- Cross Hankel bilinear operator `H_m|_{U × V} : U →ₗ (V →ₗ ZMod 2)` on a product box `U × V`. -/
noncomputable def hankelOnBox {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2) :
    U →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) where
  toFun u :=
    { toFun := fun v => mulInner na nb m (vecToPoly na u.1 * vecToPoly nb v.1)
      map_add' := fun v₁ v₂ => by simp [map_add, mul_add]
      map_smul' := fun r v => by simp [map_smul] }
  map_add' u₁ u₂ := by ext v; simp [map_add, add_mul]
  map_smul' r u := by ext v; simp [map_smul]

/-- Inclusion of a product box `U × V` into `(Fin na → ZMod 2) × (Fin nb → ZMod 2)`. -/
def boxIncl {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2)) :
    (U × V) →ₗ[ZMod 2] ((Fin na → ZMod 2) × (Fin nb → ZMod 2)) where
  toFun uv := (uv.1.1, uv.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Basis-Free Transpose Rank Inequality:** For any bilinear operator `H : U →ₗ (V →ₗ ZMod 2)`,
`finrank (range H) ≤ finrank (range Hᵀ)` (hence equal by symmetry). -/
lemma finrank_range_flip_le {U V : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (H : U →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range H) ≤
      Module.finrank (ZMod 2) (LinearMap.range H.flip) := by
  let K := LinearMap.ker H.flip
  let ev : (V →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => f.comp K.subtype
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  have hle : LinearMap.range H ≤ LinearMap.ker ev := by
    rintro _ ⟨u, rfl⟩
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun hv u
  have hsurj : Function.Surjective ev := by
    intro φ
    rcases Submodule.exists_isCompl K with ⟨C, hC⟩
    refine ⟨φ.comp (K.projectionOnto C hC), ?_⟩
    ext ⟨v, hv⟩
    change φ (K.projectionOnto C hC v) = φ ⟨v, hv⟩
    congr 1; exact Submodule.projectionOnto_apply_left hC ⟨v, hv⟩
  have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn_ev
  have hd1 : Module.finrank (ZMod 2) (V →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) V :=
    Subspace.dual_finrank_eq
  have hd2 : Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) K :=
    Subspace.dual_finrank_eq
  have hrn_Ht := LinearMap.finrank_range_add_finrank_ker H.flip
  change Module.finrank (ZMod 2) (LinearMap.range H.flip) + Module.finrank (ZMod 2) K =
    Module.finrank (ZMod 2) V at hrn_Ht
  have hmono := Submodule.finrank_mono hle
  omega

/-- **Rank Doubling on a Product Box:** `2 · rk(H_m|_{U × V}) ≤ quadRank(q_m|_{U × V})`. -/
lemma two_mul_hankelRank_le_quadRank {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2) :
    2 * Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m)) ≤
      quadRank (pullAff_isQuad 0 (boxIncl U V) (mulQuad_isQuad na nb m)) := by
  let H := hankelOnBox U V m
  let Ht := H.flip
  let B := polarForm (pullAff_isQuad 0 (boxIncl U V) (mulQuad_isQuad na nb m))
  have hrank_T : Module.finrank (ZMod 2) (LinearMap.range H) ≤
      Module.finrank (ZMod 2) (LinearMap.range Ht) := finrank_range_flip_le H
  let embL : (V →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] ((U × V) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp (LinearMap.snd (ZMod 2) U V)
      map_add' := fun _ _ => by apply LinearMap.ext; rintro ⟨u, v⟩; rfl
      map_smul' := fun _ _ => by apply LinearMap.ext; rintro ⟨u, v⟩; rfl }
  let embR : (U →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] ((U × V) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun ψ => ψ.comp (LinearMap.fst (ZMod 2) U V)
      map_add' := fun _ _ => by apply LinearMap.ext; rintro ⟨u, v⟩; rfl
      map_smul' := fun _ _ => by apply LinearMap.ext; rintro ⟨u, v⟩; rfl }
  have hembL_inj : Function.Injective embL := by
    intro φ₁ φ₂ h; ext v; exact LinearMap.congr_fun h (0, v)
  have hembR_inj : Function.Injective embR := by
    intro ψ₁ ψ₂ h; ext u; exact LinearMap.congr_fun h (u, 0)
  let RL := (LinearMap.range H).map embL
  let RR := (LinearMap.range Ht).map embR
  have hRL_le : RL ≤ LinearMap.range B := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨(u, 0), ?_⟩
    apply LinearMap.ext; rintro ⟨u', v'⟩
    change polarVal (pullAff 0 (boxIncl U V) (mulQuad na nb m)) (u, 0) (u', v') = H u v'
    rw [pullAff_polarVal 0 (boxIncl U V) (mulQuad_isQuad na nb m), mulQuad_polarVal]
    simp [boxIncl, H, hankelOnBox]
  have hRR_le : RR ≤ LinearMap.range B := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨(0, v), ?_⟩
    apply LinearMap.ext; rintro ⟨u', v'⟩
    change polarVal (pullAff 0 (boxIncl U V) (mulQuad na nb m)) (0, v) (u', v') = Ht v u'
    rw [pullAff_polarVal 0 (boxIncl U V) (mulQuad_isQuad na nb m), mulQuad_polarVal]
    simp [boxIncl, Ht, H, hankelOnBox]
  have hdisj : RL ⊓ RR = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨⟨φ, _, rfl⟩, ⟨ψ, _, hEq⟩⟩
    apply LinearMap.ext; rintro ⟨u, v⟩
    have h1 := LinearMap.congr_fun hEq (0, v)
    simp only [embL, embR, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, map_zero] at h1
    change φ v = 0
    exact h1.symm
  have hsup_le : RL ⊔ RR ≤ LinearMap.range B := sup_le hRL_le hRR_le
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq RL RR
  rw [hdisj, finrank_bot, add_zero] at hdim_sup
  have hdim_RL : Module.finrank (ZMod 2) RL = Module.finrank (ZMod 2) (LinearMap.range H) :=
    finrank_map_eq_of_inj embL hembL_inj _
  have hdim_RR : Module.finrank (ZMod 2) RR = Module.finrank (ZMod 2) (LinearMap.range Ht) :=
    finrank_map_eq_of_inj embR hembR_inj _
  have hmono := Submodule.finrank_mono hsup_le
  change 2 * Module.finrank (ZMod 2) (LinearMap.range H) ≤ Module.finrank (ZMod 2) (LinearMap.range B)
  omega

/-- Shift a length-`n` vector right by `r` coordinates (multiplying by `X^r` when top `r` bits vanish). -/
def shiftVec (n r : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun a := fun i => if h : r ≤ i.1 then a ⟨i.1 - r, by omega⟩ else 0
  map_add' a b := by
    ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma shiftVec_zero (n : ℕ) : shiftVec n 0 = LinearMap.id := by
  ext a i; simp [shiftVec]

lemma shiftVec_comp (n r s : ℕ) :
    (shiftVec n r).comp (shiftVec n s) = shiftVec n (r + s) := by
  apply LinearMap.ext; intro a; ext i
  simp only [LinearMap.comp_apply, shiftVec, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2 h3 h3
  · congr 1; apply Fin.ext; dsimp only; omega
  · omega
  · omega
  · rfl
  · omega
  · rfl

lemma vecToPoly_shiftVec {n r : ℕ} {a : Fin n → ZMod 2}
    (htop : ∀ i : Fin n, n - r ≤ i.1 → a i = 0) :
    vecToPoly n (shiftVec n r a) = Polynomial.X ^ r * vecToPoly n a := by
  ext k
  rw [vecToPoly_coeff, Polynomial.coeff_X_pow_mul']
  split_ifs with hkn hrk hrk
  · simp only [shiftVec, LinearMap.coe_mk, AddHom.coe_mk, hrk, ↓reduceDIte]
    rw [vecToPoly_coeff, dite_eq_left (by omega)]
  · simp only [shiftVec, LinearMap.coe_mk, AddHom.coe_mk, hrk, ↓reduceDIte]
  · by_cases hlt : k - r < n
    · rw [vecToPoly_coeff, dite_eq_left hlt]
      exact (htop ⟨k - r, hlt⟩ (show n - r ≤ k - r by omega)).symm
    · rw [vecToPoly_coeff, dite_eq_right hlt]
  · rfl

/-- The `k`-shift subspace `U^(k) := { a | top k coords = 0 ∧ ∀ r ≤ k, X^r · a ∈ U }`. -/
def shiftSub (n k : ℕ) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { a | (∀ i : Fin n, n - k ≤ i.1 → a i = 0) ∧ ∀ r ≤ k, shiftVec n r a ∈ U }
  add_mem' := fun {a b} ha hb =>
    ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi],
     fun r hr => by rw [map_add]; exact Submodule.add_mem U (ha.2 r hr) (hb.2 r hr)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by rw [map_zero]; exact Submodule.zero_mem U⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun i hi => by simp [ha.1 i hi],
     fun r hr => by rw [map_smul]; exact Submodule.smul_mem U c (ha.2 r hr)⟩

lemma shiftSub_le_self (n k : ℕ) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    shiftSub n k U ≤ U := fun a ha => by
  have h0 := ha.2 0 (Nat.zero_le k)
  simpa [shiftVec_zero] using h0

lemma shiftSub_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    shiftSub n k₂ U ≤ shiftSub n k₁ U := fun a ha =>
  ⟨fun i hi => ha.1 i (by omega), fun r hr => ha.2 r (by omega)⟩

lemma shiftVec_mem_shiftSub {n k s r : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {a : Fin n → ZMod 2} (ha : a ∈ shiftSub n (k + s) U) (hr : r ≤ s) :
    shiftVec n r a ∈ shiftSub n k U := by
  refine ⟨fun i hi => ?_, fun t ht => ?_⟩
  · simp only [shiftVec, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hri
    · have := i.isLt
      exact ha.1 ⟨i.1 - r, by omega⟩ (show n - (k + s) ≤ i.1 - r by omega)
    · rfl
  · have hEq : shiftVec n t (shiftVec n r a) = shiftVec n (t + r) a :=
      LinearMap.congr_fun (shiftVec_comp n t r) a
    rw [hEq]
    exact ha.2 (t + r) (by omega)

/-- Exact codimension bound on `shiftSub n k U`: `codim(U^(k)) ≤ k + (k + 1) · codim(U)`. -/
lemma finrank_shiftSub_ge {n k : ℕ} (hk : k ≤ n) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    n ≤ Module.finrank (ZMod 2) (shiftSub n k U) + k + (k + 1) * (n - Module.finrank (ZMod 2) U) := by
  let Q := (Fin n → ZMod 2) ⧸ U
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ((Fin k → ZMod 2) × (Fin (k + 1) → Q)) :=
    { toFun := fun a => (fun i => a ⟨n - k + i.1, by omega⟩,
                         fun r => Submodule.mkQ U (shiftVec n r.1 a))
      map_add' := fun a b => by
        ext i
        · rfl
        · simp [map_add]
      map_smul' := fun c a => by
        ext i
        · rfl
        · simp [map_smul] }
  have hker : LinearMap.ker φ = shiftSub n k U := by
    ext a
    simp only [LinearMap.mem_ker, Prod.ext_iff, φ, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => ?_, fun r hr => ?_⟩
      · have hEq : i = ⟨n - k + (i.1 - (n - k)), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hEq]
        exact congrFun h1 ⟨i.1 - (n - k), by omega⟩
      · have h0 := congrFun h2 ⟨r, by omega⟩
        exact (Submodule.Quotient.mk_eq_zero U).mp h0
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun i => h1 ⟨n - k + i.1, by have := i.isLt; omega⟩ (show n - k ≤ n - k + i.1 by omega),
              funext fun r => (Submodule.Quotient.mk_eq_zero U).mpr (h2 r.1 (by omega))⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, Module.finrank_fin_fun] at hrn
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤
      Module.finrank (ZMod 2) ((Fin k → ZMod 2) × (Fin (k + 1) → Q)) := Submodule.finrank_le _
  have hdim_cod : Module.finrank (ZMod 2) ((Fin k → ZMod 2) × (Fin (k + 1) → Q)) =
      k + (k + 1) * Module.finrank (ZMod 2) Q := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdim_Q : Module.finrank (ZMod 2) Q = n - Module.finrank (ZMod 2) U := by
    have hq := Submodule.finrank_quotient_add_finrank U
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) U = _ at hq
    rw [Module.finrank_fin_fun] at hq
    omega
  rw [hdim_Q] at hdim_cod
  omega

/-- Multiplication by `x(x + 1) = x^2 + x` on `Fin n → ZMod 2`. -/
def mulXX1Vec (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  shiftVec n 2 + shiftVec n 1

lemma vecToPoly_mulXX1Vec {n : ℕ} {a : Fin n → ZMod 2}
    (htop : ∀ i : Fin n, n - 2 ≤ i.1 → a i = 0) :
    vecToPoly n (mulXX1Vec n a) = (Polynomial.X ^ 2 + Polynomial.X) * vecToPoly n a := by
  simp only [mulXX1Vec, LinearMap.add_apply, map_add]
  rw [vecToPoly_shiftVec htop, vecToPoly_shiftVec (fun i hi => htop i (by omega))]
  simp [add_mul]

lemma mulXX1Vec_mem_of_shiftSub {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {a : Fin n → ZMod 2} (ha : a ∈ shiftSub n 2 U) :
    mulXX1Vec n a ∈ U :=
  Submodule.add_mem U (ha.2 2 le_rfl) (ha.2 1 (by omega))

lemma mulXX1Vec_injective_on_shiftSub {n : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {a b : Fin n → ZMod 2} (ha : a ∈ shiftSub n 2 U) (hb : b ∈ shiftSub n 2 U)
    (hEq : mulXX1Vec n a = mulXX1Vec n b) : a = b := by
  have hp := congrArg (vecToPoly n) hEq
  rw [vecToPoly_mulXX1Vec ha.1, vecToPoly_mulXX1Vec hb.1] at hp
  have hne : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h0
    simp at this
  exact vecToPoly_injective n (mul_left_cancel₀ hne hp)

/-- Multiplication by `Λ(x) = x^2 (x + 1)^2 (x^2 + x + 1) = x^6 + x^5 + x^3 + x^2`. -/
def mulLambdaVec (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  shiftVec n 6 + shiftVec n 5 + shiftVec n 3 + shiftVec n 2

lemma vecToPoly_mulLambdaVec {n : ℕ} {a : Fin n → ZMod 2}
    (htop : ∀ i : Fin n, n - 6 ≤ i.1 → a i = 0) :
    vecToPoly n (mulLambdaVec n a) =
      (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2) * vecToPoly n a := by
  simp only [mulLambdaVec, LinearMap.add_apply, map_add]
  rw [vecToPoly_shiftVec htop,
      vecToPoly_shiftVec (fun i hi => htop i (by omega)),
      vecToPoly_shiftVec (fun i hi => htop i (by omega)),
      vecToPoly_shiftVec (fun i hi => htop i (by omega))]
  ring

/-! ### 3.3 Theorem 62.2: Clean Isotropic Box & Linear Codim-`t` `dim ker`, `dim Q*` Scaling -/

/-- **Theorem 62.2a (Rank-`≤ 1` Hankel Clean Isotropic Box Annihilator — A-side):**
If `rk(H_m|_{U × V}) ≤ 1`, then `⟨m, x(x+1) A · B⟩ = 0` for ALL `A ∈ U^(2)` and `B ∈ V^(1)`. -/
theorem rank1_hankel_annihilates_xx1_left {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2)
    (hrk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m)) ≤ 1)
    {a : Fin na → ZMod 2} (ha : a ∈ shiftSub na 2 U)
    {b : Fin nb → ZMod 2} (hb : b ∈ shiftSub nb 1 V) :
    mulInner na nb m (vecToPoly na (mulXX1Vec na a) * vecToPoly nb b) = 0 := by
  let H := hankelOnBox U V m
  by_cases hH0 : LinearMap.range H = ⊥
  · have hmem : H ⟨mulXX1Vec na a, mulXX1Vec_mem_of_shiftSub ha⟩ = 0 := by
      have : H ⟨mulXX1Vec na a, mulXX1Vec_mem_of_shiftSub ha⟩ ∈ LinearMap.range H := ⟨_, rfl⟩
      rw [hH0, Submodule.mem_bot] at this; exact this
    exact LinearMap.congr_fun hmem ⟨b, shiftSub_le_self nb 1 V hb⟩
  · have hrk1 : Module.finrank (ZMod 2) (LinearMap.range H) = 1 := by
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range H) := finrank_pos_of_ne_bot hH0
      change Module.finrank (ZMod 2) (LinearMap.range H) ≤ 1 at hrk
      omega
    rcases exists_mem_ne_zero_of_ne_bot hH0 with ⟨β, hβR, hβne⟩
    have hspan : LinearMap.range H = Submodule.span (ZMod 2) {β} := by
      apply (Submodule.eq_of_le_of_finrank_le _ _).symm
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hβR
      · rw [finrank_span_singleton hβne, hrk1]
    have hfac : ∃ α : U →ₗ[ZMod 2] ZMod 2, ∀ u v, H u v = α u * β v := by
      have hne_v : ∃ v₀ : V, β v₀ = 1 := by
        by_contra h; push Not at h; apply hβne; ext v
        rcases z2_eq_zero_or_one (β v) with h0 | h1
        · exact h0
        · exact absurd h1 (h v)
      rcases hne_v with ⟨v₀, hv₀⟩
      refine ⟨{ toFun := fun u => H u v₀
                map_add' := fun u₁ u₂ => by simp
                map_smul' := fun r u => by simp }, fun u v => ?_⟩
      have hu_mem : H u ∈ Submodule.span (ZMod 2) {β} := hspan ▸ ⟨u, rfl⟩
      rw [Submodule.mem_span_singleton] at hu_mem
      rcases hu_mem with ⟨c, hc⟩
      change H u v = H u v₀ * β v
      rw [← hc]
      simp [hv₀]
    rcases hfac with ⟨α, hα⟩
    by_cases hβ_zero : ∀ (w : Fin nb → ZMod 2) (hw : w ∈ shiftSub nb 1 V),
        β ⟨w, shiftSub_le_self nb 1 V hw⟩ = 0
    · have h0 : H ⟨mulXX1Vec na a, mulXX1Vec_mem_of_shiftSub ha⟩ ⟨b, shiftSub_le_self nb 1 V hb⟩ = 0 := by
        rw [hα, hβ_zero b hb, mul_zero]
      exact h0
    · push Not at hβ_zero
      rcases hβ_zero with ⟨b₀, hb₀, hβb₀_ne⟩
      have hβb₀ : β ⟨b₀, shiftSub_le_self nb 1 V hb₀⟩ = 1 := by
        rcases z2_eq_zero_or_one (β ⟨b₀, shiftSub_le_self nb 1 V hb₀⟩) with h0 | h1
        · exact absurd h0 hβb₀_ne
        · exact h1
      let lam : ZMod 2 := β ⟨shiftVec nb 1 b₀, hb₀.2 1 le_rfl⟩
      have heig : ∀ u (hu : u ∈ shiftSub na 1 U),
          α ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ = lam * α ⟨u, shiftSub_le_self na 1 U hu⟩ := by
        intro u hu
        have hL : H ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ ⟨b₀, shiftSub_le_self nb 1 V hb₀⟩ =
            α ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ := by
          rw [hα, hβb₀, mul_one]
        have hR : H ⟨u, shiftSub_le_self na 1 U hu⟩ ⟨shiftVec nb 1 b₀, hb₀.2 1 le_rfl⟩ =
            lam * α ⟨u, shiftSub_le_self na 1 U hu⟩ := by
          rw [hα, mul_comm]
        rw [← hL, ← hR]
        change mulInner na nb m (vecToPoly na (shiftVec na 1 u) * vecToPoly nb b₀) =
          mulInner na nb m (vecToPoly na u * vecToPoly nb (shiftVec nb 1 b₀))
        rw [vecToPoly_shiftVec hu.1, vecToPoly_shiftVec hb₀.1]
        congr 1; ring
      have ha1 : a ∈ shiftSub na 1 U := shiftSub_mono (by omega) U ha
      have hxa1 : shiftVec na 1 a ∈ shiftSub na 1 U := shiftVec_mem_shiftSub (k := 1) (s := 1) ha le_rfl
      have h1 := heig a ha1
      have h2 := heig (shiftVec na 1 a) hxa1
      have h2' : α ⟨shiftVec na 2 a, ha.2 2 le_rfl⟩ = lam * α ⟨shiftVec na 1 a, ha.2 1 (by omega)⟩ := by
        have hEq : shiftVec na 1 (shiftVec na 1 a) = shiftVec na 2 a :=
          LinearMap.congr_fun (shiftVec_comp na 1 1) a
        simpa [hEq] using h2
      have hα_xx1 : α ⟨mulXX1Vec na a, mulXX1Vec_mem_of_shiftSub ha⟩ = 0 := by
        have hadd : (⟨mulXX1Vec na a, mulXX1Vec_mem_of_shiftSub ha⟩ : U) =
            ⟨shiftVec na 2 a, ha.2 2 le_rfl⟩ + ⟨shiftVec na 1 a, ha.2 1 (by omega)⟩ := rfl
        rw [hadd, map_add, h2', h1]
        rcases z2_eq_zero_or_one lam with hlam | hlam <;> simp [hlam]
      have h0 : H ⟨mulXX1Vec na a, mulXX1Vec_mem_of_shiftSub ha⟩ ⟨b, shiftSub_le_self nb 1 V hb⟩ = 0 := by
        rw [hα, hα_xx1, zero_mul]
      exact h0

/-- **Theorem 62.2a (Symmetric B-side):** If `rk(H_m|_{U × V}) ≤ 1`, then `⟨m, A · x(x+1) B⟩ = 0`
for ALL `A ∈ U^(1)` and `B ∈ V^(2)`. -/
theorem rank1_hankel_annihilates_xx1_right {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2)
    (hrk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m)) ≤ 1)
    {a : Fin na → ZMod 2} (ha : a ∈ shiftSub na 1 U)
    {b : Fin nb → ZMod 2} (hb : b ∈ shiftSub nb 2 V) :
    mulInner na nb m (vecToPoly na a * vecToPoly nb (mulXX1Vec nb b)) = 0 := by
  let m' : Fin (nb + na - 1) → ZMod 2 := fun k => m ⟨k.1, by have := k.isLt; omega⟩
  have hinner : ∀ (p q : Polynomial (ZMod 2)),
      mulInner nb na m' (q * p) = mulInner na nb m (p * q) := by
    intro p q
    simp only [mulInner, LinearMap.coe_mk, AddHom.coe_mk, m', mul_comm q p]
    refine Finset.sum_equiv (finCongr (by omega)) (by simp) (fun i _ => rfl)
  have hflip_eq : hankelOnBox V U m' = (hankelOnBox U V m).flip := by
    ext v u; exact hinner (vecToPoly na u.1) (vecToPoly nb v.1)
  have hrk' : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox V U m')) ≤ 1 := by
    have hle := finrank_range_flip_le (hankelOnBox V U m')
    have hff : (hankelOnBox V U m').flip = hankelOnBox U V m := by
      rw [hflip_eq]; ext u v; rfl
    rw [hff] at hle
    exact le_trans hle hrk
  rw [← hinner]
  exact rank1_hankel_annihilates_xx1_left V U m' hrk' hb ha

/-- **Theorem 62.2b (Linear Codimension-`t` Bounds on `dim ker(ρ_K)` and `dim Q*(Mul|_{K})`):**
For ANY subspace `K ≤ (Fin na → ZMod 2) × (Fin nb → ZMod 2)` of codimension `t`, with
`A := { a | (a, 0) ∈ K }` (`codim A = s_a ≤ t`) and `B := { b | (0, b) ∈ K }` (`codim B = s_b ≤ t`):
1. If `s_a < na` and `s_b < nb`, then `dim { m | q_m|_K ∈ Aff(K) } ≤ s_a + s_b ≤ 2 * t`.
2. If `3 * s_a + 2 < na` and `2 * s_b + 1 < nb`, then
   `dim span { m | quadRank(q_m|_K) ≤ 2 } ≤ 3 * s_a + 2 * s_b + 3 ≤ 5 * t + 3`! -/
theorem mul_codim_t_linear_bounds {na nb t : ℕ}
    (K : Submodule (ZMod 2) ((Fin na → ZMod 2) × (Fin nb → ZMod 2)))
    (ht : Module.finrank (ZMod 2) K + t = na + nb) :
    let A : Submodule (ZMod 2) (Fin na → ZMod 2) :=
      K.comap (LinearMap.inl (ZMod 2) (Fin na → ZMod 2) (Fin nb → ZMod 2))
    let B : Submodule (ZMod 2) (Fin nb → ZMod 2) :=
      K.comap (LinearMap.inr (ZMod 2) (Fin na → ZMod 2) (Fin nb → ZMod 2))
    let sa := na - Module.finrank (ZMod 2) A
    let sb := nb - Module.finrank (ZMod 2) B
    sa ≤ t ∧ sb ≤ t ∧
    (sa < na → sb < nb →
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) { m : Fin (na + nb - 1) → ZMod 2 |
          pullAff 0 K.subtype (mulQuad na nb m) ∈ affineSubspace K }) ≤ sa + sb) ∧
    (3 * sa + 2 < na → 2 * sb + 1 < nb →
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) { m : Fin (na + nb - 1) → ZMod 2 |
          quadRank (pullAff_isQuad 0 K.subtype (mulQuad_isQuad na nb m)) ≤ 2 }) ≤
          3 * sa + 2 * sb + 3) := by
  intro A B sa sb
  -- Codim bounds `sa ≤ t` and `sb ≤ t`:
  have hsa : sa ≤ t := by
    let inl := LinearMap.inl (ZMod 2) (Fin na → ZMod 2) (Fin nb → ZMod 2)
    have hmap : A.map inl = K ⊓ LinearMap.range inl := by
      rw [Submodule.map_comap_eq, inf_comm]
    have hA_dim : Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) ↥(K ⊓ LinearMap.range inl) := by
      rw [← hmap]; exact (finrank_map_eq_of_inj inl (fun _ _ h => congrArg Prod.fst h) A).symm
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.range inl)
    have hsup_le : Module.finrank (ZMod 2) ↥(K ⊔ LinearMap.range inl) ≤ na + nb := by
      have := Submodule.finrank_le (K ⊔ LinearMap.range inl)
      simpa [Module.finrank_prod, Module.finrank_fin_fun] using this
    have hinl_dim : Module.finrank (ZMod 2) (LinearMap.range inl) = na := by
      have h1 := finrank_map_eq_of_inj inl (fun _ _ h => congrArg Prod.fst h) ⊤
      rw [Submodule.map_top, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    omega
  have hsb : sb ≤ t := by
    let inr := LinearMap.inr (ZMod 2) (Fin na → ZMod 2) (Fin nb → ZMod 2)
    have hmap : B.map inr = K ⊓ LinearMap.range inr := by
      rw [Submodule.map_comap_eq, inf_comm]
    have hB_dim : Module.finrank (ZMod 2) B = Module.finrank (ZMod 2) ↥(K ⊓ LinearMap.range inr) := by
      rw [← hmap]; exact (finrank_map_eq_of_inj inr (fun _ _ h => congrArg Prod.snd h) B).symm
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.range inr)
    have hsup_le : Module.finrank (ZMod 2) ↥(K ⊔ LinearMap.range inr) ≤ na + nb := by
      have := Submodule.finrank_le (K ⊔ LinearMap.range inr)
      simpa [Module.finrank_prod, Module.finrank_fin_fun] using this
    have hinr_dim : Module.finrank (ZMod 2) (LinearMap.range inr) = nb := by
      have h1 := finrank_map_eq_of_inj inr (fun _ _ h => congrArg Prod.snd h) ⊤
      rw [Submodule.map_top, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    omega
  -- Helper: if `S ≤ Fin (na + nb - 1) → ZMod 2` and `M ≤ Fin (na + nb - 1) → ZMod 2` are orthogonal
  -- under dot product, then `finrank M + finrank S ≤ na + nb - 1`!
  have horth_dim : ∀ (M S : Submodule (ZMod 2) (Fin (na + nb - 1) → ZMod 2)),
      (∀ m ∈ M, ∀ w ∈ S, ∑ k : Fin (na + nb - 1), m k * w k = 0) →
      Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) S ≤ na + nb - 1 := by
    intro M S horth
    let ev : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] (S →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun m =>
          { toFun := fun w => ∑ k : Fin (na + nb - 1), m k * w.1 k
            map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r w => by simp [Finset.mul_sum, mul_left_comm] }
        map_add' := fun m₁ m₂ => by ext w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r m => by ext w; simp [Finset.mul_sum, mul_assoc] }
    have hM_le : M ≤ LinearMap.ker ev := by
      intro m hm; ext w; exact horth m hm w.1 w.2
    have hev_surj : Function.Surjective ev := by
      -- Every `φ : S →ₗ ZMod 2` extends to `Fin (na + nb - 1) → ZMod 2` via complement, then dot-product!
      intro φ
      rcases Submodule.exists_isCompl S with ⟨C, hC⟩
      let ψ : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (S.projectionOnto C hC)
      refine ⟨fun k => ψ (Pi.single k 1), ?_⟩
      ext ⟨w, hw⟩
      have hw_sum : w = ∑ k : Fin (na + nb - 1), w k • Pi.single k (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hψw : ψ w = φ ⟨w, hw⟩ := by
        change φ (S.projectionOnto C hC w) = φ ⟨w, hw⟩
        congr 1; exact Submodule.projectionOnto_apply_left hC ⟨w, hw⟩
      rw [← hψw]
      conv_rhs => rw [hw_sum]
      simp only [map_sum, map_smul, smul_eq_mul, ev, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrn
    have hmono := Submodule.finrank_mono hM_le
    omega
  -- Box inclusion `boxToK : (A × B) →ₗ K`
  let boxToK : (A × B) →ₗ[ZMod 2] K :=
    { toFun := fun ab => ⟨(ab.1.1, ab.2.1), by
        have h1 : (ab.1.1, (0 : Fin nb → ZMod 2)) ∈ K := ab.1.2
        have h2 : ((0 : Fin na → ZMod 2), ab.2.1) ∈ K := ab.2.2
        simpa using Submodule.add_mem K h1 h2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨hsa, hsb, ?_, ?_⟩
  · intro hsa_lt hsb_lt
    let prodVec : (Fin na → ZMod 2) → (Fin nb → ZMod 2) → (Fin (na + nb - 1) → ZMod 2) :=
      fun a b k => (vecToPoly na a * vecToPoly nb b).coeff k.1
    let S := Submodule.span (ZMod 2) { w | ∃ a ∈ A, ∃ b ∈ B, w = prodVec a b }
    have hsum := poly_mul_span_finrank_ge A B (by omega) (by omega)
    let M := Submodule.span (ZMod 2) { m : Fin (na + nb - 1) → ZMod 2 |
      pullAff 0 K.subtype (mulQuad na nb m) ∈ affineSubspace K }
    have horth : ∀ m ∈ M, ∀ w ∈ S, ∑ k : Fin (na + nb - 1), m k * w k = 0 := by
      intro m hm w hw
      induction hw using Submodule.span_induction with
      | mem w' hw' =>
          rcases hw' with ⟨a, haA, b, hbB, rfl⟩
          induction hm using Submodule.span_induction with
          | mem m0 hm0 =>
              have h0 := polarVal_zero_of_mem_affine hm0 (boxToK (⟨a, haA⟩, 0)) (boxToK (0, ⟨b, hbB⟩))
              rw [pullAff_polarVal 0 K.subtype (mulQuad_isQuad na nb m0)] at h0
              simp only [Submodule.coe_subtype, boxToK, LinearMap.coe_mk, AddHom.coe_mk,
                mulQuad_polarVal, Submodule.coe_zero, map_zero, mul_zero, add_zero] at h0
              exact h0
          | zero => simp
          | add m₁ m₂ _ _ ih1 ih2 => simp [add_mul, Finset.sum_add_distrib, ih1, ih2]
          | smul r m₁ _ ih =>
              simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]
      | zero => simp
      | add w₁ w₂ _ _ ih1 ih2 => simp [mul_add, Finset.sum_add_distrib, ih1, ih2]
      | smul r w₁ _ ih =>
          calc ∑ k : Fin (na + nb - 1), m k * (r • w₁) k
              = r * ∑ k : Fin (na + nb - 1), m k * w₁ k := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
                  simp only [Pi.smul_apply, smul_eq_mul]; ring
            _ = 0 := by rw [ih, mul_zero]
    have hd := horth_dim M S horth
    change Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B ≤ Module.finrank (ZMod 2) S + 1 at hsum
    have hA_le : Module.finrank (ZMod 2) A ≤ na := by simpa using Submodule.finrank_le A
    have hB_le : Module.finrank (ZMod 2) B ≤ nb := by simpa using Submodule.finrank_le B
    change Module.finrank (ZMod 2) M ≤ sa + sb
    omega
  · intro hsa_lt hsb_lt
    let A2 := (shiftSub na 2 A).map (mulXX1Vec na)
    let B1 := shiftSub nb 1 B
    have hA2_dim : na ≤ Module.finrank (ZMod 2) A2 + 2 + 3 * sa := by
      have h1 := finrank_shiftSub_ge (k := 2) (by omega) A
      have hA2_eq : Module.finrank (ZMod 2) A2 = Module.finrank (ZMod 2) (shiftSub na 2 A) := by
        have hrn := finrank_map_add_finrank_inf_ker (shiftSub na 2 A) (mulXX1Vec na)
        have hker0 : shiftSub na 2 A ⊓ LinearMap.ker (mulXX1Vec na) = ⊥ := by
          rw [eq_bot_iff]; rintro x ⟨hxS, hxk⟩
          exact mulXX1Vec_injective_on_shiftSub hxS (Submodule.zero_mem _) (by simpa using hxk)
        rw [hker0, finrank_bot, add_zero] at hrn
        exact hrn
      omega
    have hB1_dim : nb ≤ Module.finrank (ZMod 2) B1 + 1 + 2 * sb :=
      finrank_shiftSub_ge (k := 1) (by omega) B
    let prodVec : (Fin na → ZMod 2) → (Fin nb → ZMod 2) → (Fin (na + nb - 1) → ZMod 2) :=
      fun a b k => (vecToPoly na a * vecToPoly nb b).coeff k.1
    let S := Submodule.span (ZMod 2) { w | ∃ a ∈ A2, ∃ b ∈ B1, w = prodVec a b }
    have hsum := poly_mul_span_finrank_ge A2 B1 (by omega) (by omega)
    let M := Submodule.span (ZMod 2) { m : Fin (na + nb - 1) → ZMod 2 |
      quadRank (pullAff_isQuad 0 K.subtype (mulQuad_isQuad na nb m)) ≤ 2 }
    have horth : ∀ m ∈ M, ∀ w ∈ S, ∑ k : Fin (na + nb - 1), m k * w k = 0 := by
      intro m hm w hw
      induction hw using Submodule.span_induction with
      | mem w' hw' =>
          rcases hw' with ⟨_, ⟨a, ha2, rfl⟩, b, hb1, rfl⟩
          induction hm using Submodule.span_induction with
          | mem m0 hm0 =>
              have hrk_box : quadRank (pullAff_isQuad 0 (boxIncl A B) (mulQuad_isQuad na nb m0)) ≤ 2 := by
                have hEq : polarForm (pullAff_isQuad 0 (boxIncl A B) (mulQuad_isQuad na nb m0)) =
                    pullBilin boxToK (polarForm (pullAff_isQuad 0 K.subtype (mulQuad_isQuad na nb m0))) := by
                  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
                  change polarVal (pullAff 0 (boxIncl A B) (mulQuad na nb m0)) x y =
                    polarVal (pullAff 0 K.subtype (mulQuad na nb m0)) (boxToK x) (boxToK y)
                  rw [pullAff_polarVal 0 (boxIncl A B) (mulQuad_isQuad na nb m0),
                      pullAff_polarVal 0 K.subtype (mulQuad_isQuad na nb m0)]
                  rfl
                unfold quadRank at hm0 ⊢
                rw [hEq]
                exact le_trans (altRank_pullBilin_le boxToK _) hm0
              have hH_rk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox A B m0)) ≤ 1 := by
                have h2 := two_mul_hankelRank_le_quadRank A B m0
                omega
              exact rank1_hankel_annihilates_xx1_left A B m0 hH_rk ha2 hb1
          | zero => simp
          | add m₁ m₂ _ _ ih1 ih2 => simp [add_mul, Finset.sum_add_distrib, ih1, ih2]
          | smul r m₁ _ ih =>
              simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]
      | zero => simp
      | add w₁ w₂ _ _ ih1 ih2 => simp [mul_add, Finset.sum_add_distrib, ih1, ih2]
      | smul r w₁ _ ih =>
          calc ∑ k : Fin (na + nb - 1), m k * (r • w₁) k
              = r * ∑ k : Fin (na + nb - 1), m k * w₁ k := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
                  simp only [Pi.smul_apply, smul_eq_mul]; ring
            _ = 0 := by rw [ih, mul_zero]
    have hd := horth_dim M S horth
    change Module.finrank (ZMod 2) A2 + Module.finrank (ZMod 2) B1 ≤ Module.finrank (ZMod 2) S + 1 at hsum
    have hA_le : Module.finrank (ZMod 2) A ≤ na := by simpa using Submodule.finrank_le A
    have hB_le : Module.finrank (ZMod 2) B ≤ nb := by simpa using Submodule.finrank_le B
    change Module.finrank (ZMod 2) M ≤ 3 * sa + 2 * sb + 3
    omega

/-! ### 3.4 Theorem 62.3: Cayley–Hamilton Degree-6 Box-Span Annihilator -/

/-- **Theorem 62.3 (Cayley–Hamilton Degree-6 Annihilator — A-side):**
For ANY `U ≤ Fin na → ZMod 2`, `V ≤ Fin nb → ZMod 2`, and `m : Fin (na + nb - 1) → ZMod 2`:
if `rk(H_m|_{U × V}) ≤ 2`, then `⟨m, Λ(x) · A · B⟩ = 0` for ALL `A ∈ U^(6)` and `B ∈ V^(2)`! -/
theorem rank2_hankel_annihilates_lambda_left {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2)
    (hrk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m)) ≤ 2)
    {a : Fin na → ZMod 2} (ha : a ∈ shiftSub na 6 U)
    {b : Fin nb → ZMod 2} (hb : b ∈ shiftSub nb 2 V) :
    mulInner na nb m (vecToPoly na (mulLambdaVec na a) * vecToPoly nb b) = 0 := by
  let H := hankelOnBox U V m
  -- Factor `H u v = Φ u 0 * Ψ v 0 + Φ u 1 * Ψ v 1` via a basis of `range H` (dim `d ≤ 2`).
  have hfac : ∃ (Φ : U →ₗ[ZMod 2] (Fin 2 → ZMod 2)) (Ψ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      ∀ u v, H u v = Φ u 0 * Ψ v 0 + Φ u 1 * Ψ v 1 := by
    let R := LinearMap.range H
    by_cases hR0 : R = ⊥
    · refine ⟨0, 0, fun u v => ?_⟩
      have hHu : H u = 0 := by
        have : H u ∈ R := ⟨u, rfl⟩
        rw [hR0, Submodule.mem_bot] at this; exact this
      simp [hHu]
    · rcases exists_mem_ne_zero_of_ne_bot hR0 with ⟨β₀, hβ₀R, hβ₀ne⟩
      by_cases hR1 : R = Submodule.span (ZMod 2) {β₀}
      · have hex0 : ∃ v₀ : V, β₀ v₀ = 1 := by
          by_contra h; push Not at h; apply hβ₀ne; ext v
          rcases z2_eq_zero_or_one (β₀ v) with h0 | h1
          · exact h0
          · exact absurd h1 (h v)
        rcases hex0 with ⟨v₀, hv₀⟩
        let Φ : U →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun u => ![H u v₀, 0]
            map_add' := fun u₁ u₂ => by ext i; fin_cases i <;> simp
            map_smul' := fun r u => by ext i; fin_cases i <;> simp }
        let Ψ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun v => ![β₀ v, 0]
            map_add' := fun v₁ v₂ => by ext i; fin_cases i <;> simp
            map_smul' := fun r v => by ext i; fin_cases i <;> simp }
        refine ⟨Φ, Ψ, fun u v => ?_⟩
        have hmem : H u ∈ Submodule.span (ZMod 2) {β₀} := hR1 ▸ ⟨u, rfl⟩
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        change H u v = H u v₀ * β₀ v + 0 * 0
        rw [← hc]; simp [hv₀]
      · -- `finrank R = 2`: pick `β₁ ∈ R \ span {β₀}`!
        have hex1 : ∃ β₁ ∈ R, β₁ ∉ Submodule.span (ZMod 2) {β₀} := by
          by_contra h; push Not at h; apply hR1
          apply le_antisymm h
          rw [Submodule.span_le, Set.singleton_subset_iff]; exact hβ₀R
        rcases hex1 with ⟨β₁, hβ₁R, hβ₁not⟩
        have hspan2 : R = Submodule.span (ZMod 2) {β₀, β₁} := by
          have hle : Submodule.span (ZMod 2) {β₀, β₁} ≤ R := by
            rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
          have hlt : Submodule.span (ZMod 2) {β₀} < Submodule.span (ZMod 2) {β₀, β₁} := by
            apply lt_of_le_of_ne (Submodule.span_mono (by simp))
            intro hEq
            exact hβ₁not (hEq.symm ▸ Submodule.subset_span (by simp))
          have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {β₀}) = 1 :=
            finrank_span_singleton hβ₀ne
          have h2 := Submodule.finrank_lt_finrank_of_lt hlt
          have hrk' : Module.finrank (ZMod 2) R ≤ 2 := hrk
          exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
        let Ψ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun v => ![β₀ v, β₁ v]
            map_add' := fun v₁ v₂ => by ext i; fin_cases i <;> simp
            map_smul' := fun r v => by ext i; fin_cases i <;> simp }
        have hΨ_surj : Function.Surjective Ψ := by
          by_contra hns
          have hlt : LinearMap.range Ψ < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
            hns (LinearMap.range_eq_top.mp htop)
          have hdim_lt : Module.finrank (ZMod 2) (LinearMap.range Ψ) < 2 := by
            have := Submodule.finrank_lt_finrank_of_lt hlt
            simpa [finrank_top, Module.finrank_fin_fun] using this
          let res : ((Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (LinearMap.range Ψ →ₗ[ZMod 2] ZMod 2) :=
            { toFun := fun f => f.comp (LinearMap.range Ψ).subtype
              map_add' := fun _ _ => by ext x; rfl
              map_smul' := fun _ _ => by ext x; rfl }
          have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker res) := by
            have hrn := LinearMap.finrank_range_add_finrank_ker res
            have hle1 : Module.finrank (ZMod 2) (LinearMap.range res) ≤
                Module.finrank (ZMod 2) (LinearMap.range Ψ →ₗ[ZMod 2] ZMod 2) := Submodule.finrank_le _
            have hd1 : Module.finrank (ZMod 2) ((Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) = 2 := by
              rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
            have hd2 : Module.finrank (ZMod 2) (LinearMap.range Ψ →ₗ[ZMod 2] ZMod 2) =
                Module.finrank (ZMod 2) (LinearMap.range Ψ) := Subspace.dual_finrank_eq
            omega
          have hker_ne : LinearMap.ker res ≠ ⊥ := fun hbot => by
            rw [hbot, finrank_bot] at hker_pos; omega
          rcases exists_mem_ne_zero_of_ne_bot hker_ne with ⟨ℓ, hℓker, hℓne⟩
          let c0 := ℓ ![1, 0]; let c1 := ℓ ![0, 1]
          have hc_rel : ∀ v : V, c0 * β₀ v + c1 * β₁ v = 0 := by
            intro v
            have h0 : ℓ (Ψ v) = 0 := LinearMap.congr_fun hℓker ⟨Ψ v, ⟨v, rfl⟩⟩
            have hΨv : Ψ v = β₀ v • ![1, 0] + β₁ v • ![0, 1] := by
              ext i; fin_cases i <;> simp [Ψ]
            rw [hΨv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
            simpa [c0, c1, mul_comm] using h0
          rcases z2_eq_zero_or_one c0 with hc0 | hc0 <;> rcases z2_eq_zero_or_one c1 with hc1 | hc1
          · apply hℓne; apply LinearMap.ext; intro y
            have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by ext i; fin_cases i <;> simp
            rw [hy, map_add, map_smul, map_smul]
            change y 0 • c0 + y 1 • c1 = 0; simp [hc0, hc1]
          · apply hβ₁not
            have hβ₁0 : β₁ = 0 := by ext v; simpa [hc0, hc1] using hc_rel v
            rw [hβ₁0]; exact Submodule.zero_mem _
          · apply hβ₀ne; ext v; simpa [hc0, hc1] using hc_rel v
          · apply hβ₁not
            have hEq : β₁ = β₀ := by
              ext v
              have h0 := hc_rel v; simp only [hc0, hc1, one_mul] at h0
              exact ((z2_eq_iff_add_eq_zero _ _).mpr h0).symm
            rw [hEq]; exact Submodule.subset_span rfl
        rcases hΨ_surj ![1, 0] with ⟨v₀, hv₀⟩
        rcases hΨ_surj ![0, 1] with ⟨v₁, hv₁⟩
        have hv₀0 : β₀ v₀ = 1 := congrFun hv₀ 0
        have hv₀1 : β₁ v₀ = 0 := congrFun hv₀ 1
        have hv₁0 : β₀ v₁ = 0 := congrFun hv₁ 0
        have hv₁1 : β₁ v₁ = 1 := congrFun hv₁ 1
        let Φ : U →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun u => ![H u v₀, H u v₁]
            map_add' := fun u₁ u₂ => by ext i; fin_cases i <;> simp
            map_smul' := fun r u => by ext i; fin_cases i <;> simp }
        refine ⟨Φ, Ψ, fun u v => ?_⟩
        have hmem : H u ∈ Submodule.span (ZMod 2) {β₀, β₁} := hspan2 ▸ ⟨u, rfl⟩
        rw [Submodule.mem_span_pair] at hmem
        rcases hmem with ⟨a₀, a₁, hEq⟩
        change H u v = H u v₀ * β₀ v + H u v₁ * β₁ v
        rw [← hEq]
        simp [hv₀0, hv₀1, hv₁0, hv₁1]
  rcases hfac with ⟨Φ, Ψ, hHfac⟩
  let inclV : ∀ k, shiftSub nb k V →ₗ[ZMod 2] V := fun k =>
    { toFun := fun v => ⟨v.1, shiftSub_le_self nb k V v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W : ℕ → Submodule (ZMod 2) (Fin 2 → ZMod 2) := fun k =>
    LinearMap.range (Ψ.comp (inclV k))
  have hW_mono : ∀ k₁ k₂, k₁ ≤ k₂ → W k₂ ≤ W k₁ := by
    rintro k₁ k₂ hk _ ⟨v, rfl⟩
    exact ⟨⟨v.1, shiftSub_mono hk V v.2⟩, rfl⟩
  have hW2_le_W1 : W 2 ≤ W 1 := hW_mono 1 2 (by omega)
  have hW1_le_W0 : W 1 ≤ W 0 := hW_mono 0 1 (by omega)
  have hmulLam_mem : mulLambdaVec na a ∈ U :=
    Submodule.add_mem U (Submodule.add_mem U (Submodule.add_mem U
      (ha.2 6 le_rfl) (ha.2 5 (by omega))) (ha.2 3 (by omega))) (ha.2 2 (by omega))
  by_cases hW2_bot : W 2 = ⊥
  · have hΨb : Ψ ⟨b, shiftSub_le_self nb 2 V hb⟩ = 0 := by
      have : Ψ ⟨b, shiftSub_le_self nb 2 V hb⟩ ∈ W 2 := ⟨⟨b, hb⟩, rfl⟩
      rw [hW2_bot, Submodule.mem_bot] at this; exact this
    have h0 := hHfac ⟨mulLambdaVec na a, hmulLam_mem⟩ ⟨b, shiftSub_le_self nb 2 V hb⟩
    rw [hΨb] at h0
    simpa [H, hankelOnBox] using h0
  have hW2_pos : 1 ≤ Module.finrank (ZMod 2) (W 2) := finrank_pos_of_ne_bot hW2_bot
  have hW0_le2 : Module.finrank (ZMod 2) (W 0) ≤ 2 := by
    simpa using Submodule.finrank_le (W 0)
  have hd21 := Submodule.finrank_mono hW2_le_W1
  have hd10 := Submodule.finrank_mono hW1_le_W0
  have hstab : ∃ k : ℕ, k ≤ 1 ∧ W (k + 1) = W k := by
    by_cases h21 : Module.finrank (ZMod 2) (W 2) = Module.finrank (ZMod 2) (W 1)
    · exact ⟨1, le_rfl, Submodule.eq_of_le_of_finrank_le hW2_le_W1 (by show Module.finrank (ZMod 2) (W 1) ≤ Module.finrank (ZMod 2) (W 2); omega)⟩
    · exact ⟨0, by omega, Submodule.eq_of_le_of_finrank_le hW1_le_W0 (by show Module.finrank (ZMod 2) (W 0) ≤ Module.finrank (ZMod 2) (W 1); omega)⟩
  rcases hstab with ⟨k, hk1, hWk_eq⟩
  have hWk_pos : 1 ≤ Module.finrank (ZMod 2) (W k) :=
    le_trans hW2_pos (Submodule.finrank_mono (hW_mono k 2 (by omega)))
  have hWk_le2 : Module.finrank (ZMod 2) (W k) ≤ 2 :=
    le_trans (Submodule.finrank_mono (hW_mono 0 k (Nat.zero_le k))) hW0_le2
  have hW2_le_Wk : W 2 ≤ W k := hW_mono k 2 (by omega)
  have hshift_comm : ∀ (u : Fin na → ZMod 2) (hu : u ∈ shiftSub na 1 U)
      (v : Fin nb → ZMod 2) (hv : v ∈ shiftSub nb 1 V),
      Φ ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ 0 * Ψ ⟨v, shiftSub_le_self nb 1 V hv⟩ 0 +
      Φ ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ 1 * Ψ ⟨v, shiftSub_le_self nb 1 V hv⟩ 1 =
      Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 0 * Ψ ⟨shiftVec nb 1 v, hv.2 1 le_rfl⟩ 0 +
      Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 1 * Ψ ⟨shiftVec nb 1 v, hv.2 1 le_rfl⟩ 1 := by
    intro u hu v hv
    rw [← hHfac, ← hHfac]
    change mulInner na nb m (vecToPoly na (shiftVec na 1 u) * vecToPoly nb v) =
      mulInner na nb m (vecToPoly na u * vecToPoly nb (shiftVec nb 1 v))
    rw [vecToPoly_shiftVec hu.1, vecToPoly_shiftVec hv.1]
    congr 1; ring
  have hdim_cases : Module.finrank (ZMod 2) (W k) = 1 ∨ Module.finrank (ZMod 2) (W k) = 2 := by omega
  rcases hdim_cases with hdim1 | hdim2
  · have hWk_ne : W (k + 1) ≠ ⊥ := by
      rw [hWk_eq]; intro hbot; rw [hbot, finrank_bot] at hdim1; omega
    rcases exists_mem_ne_zero_of_ne_bot hWk_ne with ⟨w₀, ⟨⟨b₀, hb₀⟩, hw₀_eq⟩, hw₀_ne⟩
    have hWk_span : W k = Submodule.span (ZMod 2) {w₀} := by
      apply (Submodule.eq_of_le_of_finrank_le _ _).symm
      · rw [Submodule.span_le, Set.singleton_subset_iff, ← hWk_eq]; exact ⟨⟨b₀, hb₀⟩, hw₀_eq⟩
      · rw [finrank_span_singleton hw₀_ne, hdim1]
    have hxb₀_mem : shiftVec nb 1 b₀ ∈ shiftSub nb k V :=
      shiftVec_mem_shiftSub (k := k) (s := 1) hb₀ le_rfl
    have hΨxb₀_mem : Ψ ⟨shiftVec nb 1 b₀, shiftSub_le_self nb k V hxb₀_mem⟩ ∈ Submodule.span (ZMod 2) {w₀} :=
      hWk_span ▸ ⟨⟨shiftVec nb 1 b₀, hxb₀_mem⟩, rfl⟩
    rw [Submodule.mem_span_singleton] at hΨxb₀_mem
    rcases hΨxb₀_mem with ⟨lam, hlam⟩
    have hb₀_1 : b₀ ∈ shiftSub nb 1 V := shiftSub_mono (by omega) V hb₀
    have heig : ∀ (u : Fin na → ZMod 2) (hu : u ∈ shiftSub na 1 U),
        Φ ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ 0 * w₀ 0 +
        Φ ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ 1 * w₀ 1 =
        lam * (Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 0 * w₀ 0 +
               Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 1 * w₀ 1) := by
      intro u hu
      have hsc := hshift_comm u hu b₀ hb₀_1
      have h1 : Ψ ⟨b₀, shiftSub_le_self nb 1 V hb₀_1⟩ = w₀ := hw₀_eq
      have h2 : Ψ ⟨shiftVec nb 1 b₀, hb₀_1.2 1 le_rfl⟩ = lam • w₀ := hlam.symm
      rw [h1, h2] at hsc
      simpa [Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm] using hsc
    -- Prove `Φ (mulLambdaVec na a) · w₀ = 0` for both `lam = 0` and `lam = 1`!
    have hΦ_w0 : Φ ⟨mulLambdaVec na a, hmulLam_mem⟩ 0 * w₀ 0 +
        Φ ⟨mulLambdaVec na a, hmulLam_mem⟩ 1 * w₀ 1 = 0 := by
      rcases z2_eq_zero_or_one lam with rfl | rfl
      · -- `lam = 0`: `mulLambdaVec na a = shiftVec na 1 u₀` where `u₀ = (X^5+X^4+X^2+X)·a ∈ U^(1)`!
        let u₀ := shiftVec na 5 a + shiftVec na 4 a + shiftVec na 2 a + shiftVec na 1 a
        have hu₀ : u₀ ∈ shiftSub na 1 U :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (shiftVec_mem_shiftSub (k := 1) (s := 5) ha le_rfl)
            (shiftVec_mem_shiftSub (k := 1) (s := 5) ha (by omega)))
            (shiftVec_mem_shiftSub (k := 1) (s := 5) ha (by omega)))
            (shiftVec_mem_shiftSub (k := 1) (s := 5) ha (by omega))
        have hEq : mulLambdaVec na a = shiftVec na 1 u₀ := by
          simp only [u₀, mulLambdaVec, LinearMap.add_apply, map_add]
          have c5 := LinearMap.congr_fun (shiftVec_comp na 1 5) a
          have c4 := LinearMap.congr_fun (shiftVec_comp na 1 4) a
          have c2 := LinearMap.congr_fun (shiftVec_comp na 1 2) a
          have c1 := LinearMap.congr_fun (shiftVec_comp na 1 1) a
          simp only [LinearMap.comp_apply] at c5 c4 c2 c1
          rw [c5, c4, c2, c1]
        have h1 := heig u₀ hu₀
        simp only [zero_mul] at h1
        have hsub : (⟨mulLambdaVec na a, hmulLam_mem⟩ : U) = ⟨shiftVec na 1 u₀, hu₀.2 1 le_rfl⟩ :=
          Subtype.ext hEq
        rw [hsub]; exact h1
      · -- `lam = 1`: `mulLambdaVec na a = shiftVec na 1 u₀ + u₀` where `u₀ = (X^5 + X^2)·a ∈ U^(1)`!
        let u₀ := shiftVec na 5 a + shiftVec na 2 a
        have hu₀ : u₀ ∈ shiftSub na 1 U :=
          Submodule.add_mem _
            (shiftVec_mem_shiftSub (k := 1) (s := 5) ha le_rfl)
            (shiftVec_mem_shiftSub (k := 1) (s := 5) ha (by omega))
        have hEq : mulLambdaVec na a = shiftVec na 1 u₀ + u₀ := by
          simp only [u₀, mulLambdaVec, LinearMap.add_apply, map_add]
          have c5 := LinearMap.congr_fun (shiftVec_comp na 1 5) a
          have c2 := LinearMap.congr_fun (shiftVec_comp na 1 2) a
          simp only [LinearMap.comp_apply] at c5 c2
          rw [c5, c2]
          ext i; simp only [Pi.add_apply]; ring
        have h1 := heig u₀ hu₀
        simp only [one_mul] at h1
        have hsub : (⟨mulLambdaVec na a, hmulLam_mem⟩ : U) =
            ⟨shiftVec na 1 u₀, hu₀.2 1 le_rfl⟩ + ⟨u₀, shiftSub_le_self na 1 U hu₀⟩ :=
          Subtype.ext hEq
        rw [hsub, map_add, Pi.add_apply, Pi.add_apply, add_mul, add_mul]
        calc _ = (Φ ⟨shiftVec na 1 u₀, hu₀.2 1 le_rfl⟩ 0 * w₀ 0 +
                  Φ ⟨shiftVec na 1 u₀, hu₀.2 1 le_rfl⟩ 1 * w₀ 1) +
                 (Φ ⟨u₀, shiftSub_le_self na 1 U hu₀⟩ 0 * w₀ 0 +
                  Φ ⟨u₀, shiftSub_le_self na 1 U hu₀⟩ 1 * w₀ 1) := by ring
          _ = 0 := by rw [h1, z2_add_self]
    -- Since `Ψ b ∈ W 2 ≤ W k = span {w₀}`, write `Ψ b = c • w₀`:
    have hΨb_mem : Ψ ⟨b, shiftSub_le_self nb 2 V hb⟩ ∈ Submodule.span (ZMod 2) {w₀} :=
      hWk_span ▸ hW2_le_Wk ⟨⟨b, hb⟩, rfl⟩
    rw [Submodule.mem_span_singleton] at hΨb_mem
    rcases hΨb_mem with ⟨c, hc⟩
    have h0 := hHfac ⟨mulLambdaVec na a, hmulLam_mem⟩ ⟨b, shiftSub_le_self nb 2 V hb⟩
    rw [← hc] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    change H ⟨mulLambdaVec na a, hmulLam_mem⟩ ⟨b, shiftSub_le_self nb 2 V hb⟩ = 0
    rw [h0]
    calc _ = c * (Φ ⟨mulLambdaVec na a, hmulLam_mem⟩ 0 * w₀ 0 +
                  Φ ⟨mulLambdaVec na a, hmulLam_mem⟩ 1 * w₀ 1) := by ring
      _ = 0 := by rw [hΦ_w0, mul_zero]
  · -- Subcase `dim W k = 2`: `W (k + 1) = W k = ⊤`, 2×2 Cayley–Hamilton kills `Φ (mulLambdaVec na a)`!
    have hWk_top : W (k + 1) = ⊤ := by
      rw [hWk_eq]
      exact Submodule.eq_top_of_finrank_eq (by simpa using hdim2)
    have hex0 : ∃ b₀ : shiftSub nb (k + 1) V, Ψ ⟨b₀.1, shiftSub_le_self nb (k + 1) V b₀.2⟩ = ![1, 0] := by
      have : (![1, 0] : Fin 2 → ZMod 2) ∈ W (k + 1) := hWk_top.symm ▸ trivial
      rcases this with ⟨b₀, hb₀⟩; exact ⟨b₀, hb₀⟩
    have hex1 : ∃ b₁ : shiftSub nb (k + 1) V, Ψ ⟨b₁.1, shiftSub_le_self nb (k + 1) V b₁.2⟩ = ![0, 1] := by
      have : (![0, 1] : Fin 2 → ZMod 2) ∈ W (k + 1) := hWk_top.symm ▸ trivial
      rcases this with ⟨b₁, hb₁⟩; exact ⟨b₁, hb₁⟩
    rcases hex0 with ⟨⟨b₀, hb₀⟩, hΨ0⟩
    rcases hex1 with ⟨⟨b₁, hb₁⟩, hΨ1⟩
    have hb₀_1 : b₀ ∈ shiftSub nb 1 V := shiftSub_mono (by omega) V hb₀
    have hb₁_1 : b₁ ∈ shiftSub nb 1 V := shiftSub_mono (by omega) V hb₁
    let t00 := Ψ ⟨shiftVec nb 1 b₀, hb₀_1.2 1 le_rfl⟩ 0
    let t01 := Ψ ⟨shiftVec nb 1 b₀, hb₀_1.2 1 le_rfl⟩ 1
    let t10 := Ψ ⟨shiftVec nb 1 b₁, hb₁_1.2 1 le_rfl⟩ 0
    let t11 := Ψ ⟨shiftVec nb 1 b₁, hb₁_1.2 1 le_rfl⟩ 1
    have hstep0 : ∀ (u : Fin na → ZMod 2) (hu : u ∈ shiftSub na 1 U),
        Φ ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ 0 =
          t00 * Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 0 + t01 * Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 1 := by
      intro u hu
      have hsc := hshift_comm u hu b₀ hb₀_1
      have hΨ0' : Ψ ⟨b₀, shiftSub_le_self nb 1 V hb₀_1⟩ = ![1, 0] := hΨ0
      rw [hΨ0'] at hsc
      simpa [t00, t01, mul_comm] using hsc
    have hstep1 : ∀ (u : Fin na → ZMod 2) (hu : u ∈ shiftSub na 1 U),
        Φ ⟨shiftVec na 1 u, hu.2 1 le_rfl⟩ 1 =
          t10 * Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 0 + t11 * Φ ⟨u, shiftSub_le_self na 1 U hu⟩ 1 := by
      intro u hu
      have hsc := hshift_comm u hu b₁ hb₁_1
      have hΨ1' : Ψ ⟨b₁, shiftSub_le_self nb 1 V hb₁_1⟩ = ![0, 1] := hΨ1
      rw [hΨ1'] at hsc
      simpa [t10, t11, mul_comm] using hsc
    -- 2×2 Cayley–Hamilton over `ZMod 2`: `T^2 + (t00 + t11)·T + (t00·t11 + t01·t10)·I = 0`!
    let tr : ZMod 2 := t00 + t11
    let det : ZMod 2 := t00 * t11 + t01 * t10
    have hCH : ∀ (u : Fin na → ZMod 2) (hu : u ∈ shiftSub na 2 U),
        Φ ⟨shiftVec na 2 u + tr • shiftVec na 1 u + det • u,
          Submodule.add_mem U (Submodule.add_mem U (hu.2 2 le_rfl)
            (Submodule.smul_mem U tr (hu.2 1 (by omega))))
            (Submodule.smul_mem U det (shiftSub_le_self na 2 U hu))⟩ = 0 := by
      intro u hu
      have hu1 : u ∈ shiftSub na 1 U := shiftSub_mono (by omega) U hu
      have hxu1 : shiftVec na 1 u ∈ shiftSub na 1 U :=
        shiftVec_mem_shiftSub (k := 1) (s := 1) hu le_rfl
      have hx2eq : shiftVec na 1 (shiftVec na 1 u) = shiftVec na 2 u :=
        LinearMap.congr_fun (shiftVec_comp na 1 1) u
      have hsub : (⟨shiftVec na 2 u + tr • shiftVec na 1 u + det • u,
          Submodule.add_mem U (Submodule.add_mem U (hu.2 2 le_rfl)
            (Submodule.smul_mem U tr (hu.2 1 (by omega))))
            (Submodule.smul_mem U det (shiftSub_le_self na 2 U hu))⟩ : U) =
          ⟨shiftVec na 1 (shiftVec na 1 u), hxu1.2 1 le_rfl⟩ +
          tr • ⟨shiftVec na 1 u, hu1.2 1 le_rfl⟩ +
          det • ⟨u, shiftSub_le_self na 1 U hu1⟩ := Subtype.ext (by simp [hx2eq])
      rw [hsub, map_add, map_add, map_smul, map_smul]
      ext i; fin_cases i
      · change Φ ⟨shiftVec na 1 (shiftVec na 1 u), hxu1.2 1 le_rfl⟩ 0 +
          tr * Φ ⟨shiftVec na 1 u, hu1.2 1 le_rfl⟩ 0 +
          det * Φ ⟨u, shiftSub_le_self na 1 U hu1⟩ 0 = 0
        rw [hstep0 (shiftVec na 1 u) hxu1, hstep0 u hu1, hstep1 u hu1]
        simp only [tr, det]
        ring_nf; simp [z2_two_eq_zero]
      · change Φ ⟨shiftVec na 1 (shiftVec na 1 u), hxu1.2 1 le_rfl⟩ 1 +
          tr * Φ ⟨shiftVec na 1 u, hu1.2 1 le_rfl⟩ 1 +
          det * Φ ⟨u, shiftSub_le_self na 1 U hu1⟩ 1 = 0
        rw [hstep1 (shiftVec na 1 u) hxu1, hstep0 u hu1, hstep1 u hu1]
        simp only [tr, det]
        ring_nf; simp [z2_two_eq_zero]
    -- Factor `Λ(X) = (X^2 + tr·X + det) · Q_{tr,det}(X)` with `deg Q ≤ 4`, so `Q·a ∈ U^(2)`!
    have hΦ_zero : Φ ⟨mulLambdaVec na a, hmulLam_mem⟩ = 0 := by
      have happly : ∀ (u₀ : Fin na → ZMod 2) (hu₀ : u₀ ∈ shiftSub na 2 U),
          mulLambdaVec na a = shiftVec na 2 u₀ + tr • shiftVec na 1 u₀ + det • u₀ →
          Φ ⟨mulLambdaVec na a, hmulLam_mem⟩ = 0 := by
        intro u₀ hu₀ hEq
        have hsub : (⟨mulLambdaVec na a, hmulLam_mem⟩ : U) =
            ⟨shiftVec na 2 u₀ + tr • shiftVec na 1 u₀ + det • u₀,
              Submodule.add_mem U (Submodule.add_mem U (hu₀.2 2 le_rfl)
                (Submodule.smul_mem U tr (hu₀.2 1 (by omega))))
                (Submodule.smul_mem U det (shiftSub_le_self na 2 U hu₀))⟩ := Subtype.ext hEq
        rw [hsub]; exact hCH u₀ hu₀
      rcases z2_eq_zero_or_one tr with htr | htr <;> rcases z2_eq_zero_or_one det with hdet | hdet
      · -- `X^2 * (X^4 + X^3 + X + 1)`
        let u₀ := shiftVec na 4 a + shiftVec na 3 a + shiftVec na 1 a + a
        have hu₀ : u₀ ∈ shiftSub na 2 U :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha le_rfl)
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha (by omega)))
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha (by omega)))
            (shiftSub_mono (by omega) U ha)
        refine happly u₀ hu₀ ?_
        rw [htr, hdet]; simp only [zero_smul, add_zero, u₀, mulLambdaVec, LinearMap.add_apply, map_add]
        have c4 := LinearMap.congr_fun (shiftVec_comp na 2 4) a
        have c3 := LinearMap.congr_fun (shiftVec_comp na 2 3) a
        have c1 := LinearMap.congr_fun (shiftVec_comp na 2 1) a
        simp only [LinearMap.comp_apply] at c4 c3 c1
        rw [c4, c3, c1]
      · -- `(X^2 + 1) * (X^4 + X^3 + X^2)`
        let u₀ := shiftVec na 4 a + shiftVec na 3 a + shiftVec na 2 a
        have hu₀ : u₀ ∈ shiftSub na 2 U :=
          Submodule.add_mem _ (Submodule.add_mem _
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha le_rfl)
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha (by omega)))
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha (by omega))
        refine happly u₀ hu₀ ?_
        rw [htr, hdet]; simp only [zero_smul, one_smul, add_zero, u₀, mulLambdaVec, LinearMap.add_apply, map_add]
        have c4 := LinearMap.congr_fun (shiftVec_comp na 2 4) a
        have c3 := LinearMap.congr_fun (shiftVec_comp na 2 3) a
        have c2 := LinearMap.congr_fun (shiftVec_comp na 2 2) a
        simp only [LinearMap.comp_apply] at c4 c3 c2
        rw [c4, c3, c2]
        ext i; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
      · -- `(X^2 + X) * (X^4 + X) = X^6 + X^5 + X^3 + X^2`
        let u₀ := shiftVec na 4 a + shiftVec na 1 a
        have hu₀ : u₀ ∈ shiftSub na 2 U :=
          Submodule.add_mem _
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha le_rfl)
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha (by omega))
        refine happly u₀ hu₀ ?_
        rw [htr, hdet]; simp only [zero_smul, one_smul, add_zero, u₀, mulLambdaVec, LinearMap.add_apply, map_add]
        have c24 := LinearMap.congr_fun (shiftVec_comp na 2 4) a
        have c21 := LinearMap.congr_fun (shiftVec_comp na 2 1) a
        have c14 := LinearMap.congr_fun (shiftVec_comp na 1 4) a
        have c11 := LinearMap.congr_fun (shiftVec_comp na 1 1) a
        simp only [LinearMap.comp_apply] at c24 c21 c14 c11
        rw [c24, c21, c14, c11]
        ext i; simp only [Pi.add_apply]; ring
      · -- `(X^2 + X + 1) * (X^4 + X^2)`
        let u₀ := shiftVec na 4 a + shiftVec na 2 a
        have hu₀ : u₀ ∈ shiftSub na 2 U :=
          Submodule.add_mem _
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha le_rfl)
            (shiftVec_mem_shiftSub (k := 2) (s := 4) ha (by omega))
        refine happly u₀ hu₀ ?_
        rw [htr, hdet]; simp only [one_smul, u₀, mulLambdaVec, LinearMap.add_apply, map_add]
        have c24 := LinearMap.congr_fun (shiftVec_comp na 2 4) a
        have c22 := LinearMap.congr_fun (shiftVec_comp na 2 2) a
        have c14 := LinearMap.congr_fun (shiftVec_comp na 1 4) a
        have c12 := LinearMap.congr_fun (shiftVec_comp na 1 2) a
        simp only [LinearMap.comp_apply] at c24 c22 c14 c12
        rw [c24, c22, c14, c12]
        ext i; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
    have h0 := hHfac ⟨mulLambdaVec na a, hmulLam_mem⟩ ⟨b, shiftSub_le_self nb 2 V hb⟩
    rw [hΦ_zero] at h0
    simpa [H, hankelOnBox] using h0

/-- **Theorem 62.3 (Symmetric B-side):** If `rk(H_m|_{U × V}) ≤ 2`, then `⟨m, A · Λ(x) B⟩ = 0`
for ALL `A ∈ U^(2)` and `B ∈ V^(6)`. -/
theorem rank2_hankel_annihilates_lambda_right {na nb : ℕ}
    (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2)
    (hrk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m)) ≤ 2)
    {a : Fin na → ZMod 2} (ha : a ∈ shiftSub na 2 U)
    {b : Fin nb → ZMod 2} (hb : b ∈ shiftSub nb 6 V) :
    mulInner na nb m (vecToPoly na a * vecToPoly nb (mulLambdaVec nb b)) = 0 := by
  let m' : Fin (nb + na - 1) → ZMod 2 := fun k => m ⟨k.1, by have := k.isLt; omega⟩
  have hinner : ∀ (p q : Polynomial (ZMod 2)),
      mulInner nb na m' (q * p) = mulInner na nb m (p * q) := by
    intro p q
    simp only [mulInner, LinearMap.coe_mk, AddHom.coe_mk, m', mul_comm q p]
    refine Finset.sum_equiv (finCongr (by omega)) (by simp) (fun i _ => rfl)
  have hflip_eq : hankelOnBox V U m' = (hankelOnBox U V m).flip := by
    ext v u; exact hinner (vecToPoly na u.1) (vecToPoly nb v.1)
  have hrk' : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox V U m')) ≤ 2 := by
    have hle := finrank_range_flip_le (hankelOnBox V U m')
    have hff : (hankelOnBox V U m').flip = hankelOnBox U V m := by
      rw [hflip_eq]; ext u v; rfl
    rw [hff] at hle
    exact le_trans hle hrk
  rw [← hinner]
  exact rank2_hankel_annihilates_lambda_left V U m' hrk' hb ha

/-! ## Section 4: Additive Ideal-Shift Drop-by-1 & Unconditional `MC(Mul_n) ≥ 2n + Ω(√n)` (Theorem 62.4) -/

/-! ### 4.1 `SlackClosed` Transport, Polynomial Support Bounds, & `mulPolyDual` -/

lemma slackClosed_of_linearEquiv
    {E₁ E₂ : Type}
    [AddCommGroup E₁] [Module (ZMod 2) E₁] [Fintype E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [Fintype E₂]
    (e : E₁ ≃ₗ[ZMod 2] E₂) {s : ℕ}
    {A₂ : Submodule (ZMod 2) (F2Fun E₂)}
    (hSlack₁ : SlackClosed s (A₂.map (pullAff 0 e.toLinearMap))) :
    SlackClosed s A₂ := by
  intro m W hChain hA₂W hdim
  have hAffW : affineSubspace E₂ ≤ W := gateChain_affine_le hChain
  have hAffMap : ∀ (S : Submodule (ZMod 2) (F2Fun E₂)), affineSubspace E₂ ≤ S →
      affineSubspace E₁ ≤ S.map (pullAff 0 e.toLinearMap) := by
    intro S hS f ⟨ℓ, c, hf⟩
    refine ⟨fun y => ℓ (e.symm y) + c, hS ⟨ℓ.comp e.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
    funext x
    simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (hf x).symm
  have hinj : Function.Injective (pullAff (0 : E₂) e.toLinearMap) := by
    intro f g h
    funext y
    have hx := congrFun h (e.symm y)
    simpa [pullAff] using hx
  have hChain₁ := gateChain_pullAff (0 : E₂) e.toLinearMap hChain
  have hW₁_eq : (affineSubspace E₁) ⊔ W.map (pullAff 0 e.toLinearMap) =
      W.map (pullAff 0 e.toLinearMap) := sup_eq_right.mpr (hAffMap W hAffW)
  rw [hW₁_eq] at hChain₁
  have hdimA : Module.finrank (ZMod 2) (A₂.map (pullAff 0 e.toLinearMap)) =
      Module.finrank (ZMod 2) A₂ := finrank_map_eq_of_inj _ hinj A₂
  have hdimW : Module.finrank (ZMod 2) (W.map (pullAff 0 e.toLinearMap)) =
      Module.finrank (ZMod 2) W := finrank_map_eq_of_inj _ hinj W
  exact hSlack₁ m (W.map (pullAff 0 e.toLinearMap)) hChain₁ (Submodule.map_mono hA₂W) (by omega)

lemma poly_coeff_zero_mul {R : Type*} [Semiring R] {p q : Polynomial R} {dp dq : ℕ}
    (hp : ∀ i, dp ≤ i → p.coeff i = 0) (hq : ∀ j, dq ≤ j → q.coeff j = 0)
    (hdp : 1 ≤ dp) (hdq : 1 ≤ dq) :
    ∀ k, dp + dq - 1 ≤ k → (p * q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : dp ≤ i
  · rw [hp i hi, zero_mul]
  · rw [hq j (by omega), mul_zero]

lemma poly_coeff_zero_pow {R : Type*} [Semiring R] {p : Polynomial R} {d : ℕ}
    (hp : ∀ i, d + 1 ≤ i → p.coeff i = 0) (r : ℕ) :
    ∀ k, r * d + 1 ≤ k → (p ^ r).coeff k = 0 := by
  induction r with
  | zero =>
      intro k hk
      rw [pow_zero, Polynomial.coeff_one]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
  | succ r ih =>
      intro k hk
      rw [pow_succ]
      have hmul : (r + 1) * d = r * d + d := by ring
      exact poly_coeff_zero_mul ih hp (by omega) (by omega) k (by omega)

lemma xx1_poly_coeff_zero :
    ∀ i, 3 ≤ i → ((Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)).coeff i) = 0 := by
  intro i hi
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, show i ≠ 2 by omega, show (1 : ℕ) ≠ i by omega]

lemma xx1_poly_ne_zero : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at h2

lemma lambda_poly_ne_zero :
    (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ≠ 0 := by
  intro h
  have h6 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 6) h
  simp [Polynomial.coeff_X_pow] at h6

lemma poly_exists_coeff_one_of_ne_zero {N : ℕ} {p : Polynomial (ZMod 2)}
    (hne : p ≠ 0) (hsupp : ∀ k, N ≤ k → p.coeff k = 0) :
    ∃ k : Fin N, p.coeff k.1 = 1 := by
  by_contra h
  push Not at h
  apply hne
  ext k
  by_cases hk : k < N
  · rcases z2_eq_zero_or_one (p.coeff k) with h0 | h1
    · exact h0
    · exact absurd h1 (h ⟨k, hk⟩)
  · exact hsupp k (by omega)

/-- Dual polynomial shift `P* : (Fin (na + nb - 1) → ZMod 2) →ₗ (Fin (na + nb - 1) → ZMod 2)`
satisfying `⟨P* m, W⟩ = ⟨m, P · W⟩` for all polynomials `W` supported on degrees `< na + nb - 1`. -/
noncomputable def mulPolyDual (na nb : ℕ) (P : Polynomial (ZMod 2)) :
    (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb - 1) → ZMod 2) where
  toFun m := fun k => mulInner na nb m (P * Polynomial.X ^ k.1)
  map_add' m₁ m₂ := by
    ext k; simp only [Pi.add_apply, mulInner, LinearMap.coe_mk, AddHom.coe_mk, add_mul,
      Finset.sum_add_distrib]
  map_smul' r m := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mulInner, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.mul_sum, mul_assoc]

lemma mulInner_mulPolyDual (na nb : ℕ) (P : Polynomial (ZMod 2))
    (m : Fin (na + nb - 1) → ZMod 2) (W : Polynomial (ZMod 2))
    (hW : ∀ k, na + nb - 1 ≤ k → W.coeff k = 0) :
    mulInner na nb (mulPolyDual na nb P m) W = mulInner na nb m (P * W) := by
  have hW_eq : W = ∑ k : Fin (na + nb - 1),
      Polynomial.C (W.coeff k.1) * (Polynomial.X ^ k.1 : Polynomial (ZMod 2)) := by
    ext j
    change W.coeff j = Polynomial.lcoeff (ZMod 2) j
      (∑ k : Fin (na + nb - 1), Polynomial.C (W.coeff k.1) * (Polynomial.X ^ k.1 : Polynomial (ZMod 2)))
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j < na + nb - 1
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (na + nb - 1))]
      · simp
      · intro k _ hkj
        have hne : j ≠ k.1 := fun h => hkj (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin (na + nb - 1))) h
    · rw [hW j (by omega)]
      symm; apply Finset.sum_eq_zero; intro k _
      have hne : j ≠ k.1 := by omega
      simp [hne]
  conv_rhs => rw [hW_eq, Finset.mul_sum, map_sum]
  simp only [mulInner, mulPolyDual, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro k _
  have hmul : P * (Polynomial.C (W.coeff k.1) * Polynomial.X ^ k.1) =
      Polynomial.C (W.coeff k.1) * (P * Polynomial.X ^ k.1) := by ring
  rw [hmul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coeff_C_mul]
  ring

/-! ### 4.2 Iterated `(X^2 + X)^p` Map & Additive Shift-Constraint Subspaces -/

def mulXX1VecPow (n : ℕ) : ℕ → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
  | 0 => LinearMap.id
  | p + 1 => (mulXX1Vec n).comp (mulXX1VecPow n p)

lemma mulXX1Vec_comm_shiftVec (n r : ℕ) :
    (mulXX1Vec n).comp (shiftVec n r) = (shiftVec n r).comp (mulXX1Vec n) := by
  apply LinearMap.ext; intro a
  simp only [LinearMap.comp_apply, mulXX1Vec, LinearMap.add_apply, map_add]
  have c2 := LinearMap.congr_fun (shiftVec_comp n 2 r) a
  have c1 := LinearMap.congr_fun (shiftVec_comp n 1 r) a
  have r2 := LinearMap.congr_fun (shiftVec_comp n r 2) a
  have r1 := LinearMap.congr_fun (shiftVec_comp n r 1) a
  simp only [LinearMap.comp_apply] at c2 c1 r2 r1
  rw [c2, c1, r2, r1, Nat.add_comm 2 r, Nat.add_comm 1 r]

lemma mulXX1VecPow_succ_right (n p : ℕ) :
    (mulXX1VecPow n p).comp (mulXX1Vec n) = mulXX1VecPow n (p + 1) := by
  induction p with
  | zero =>
      apply LinearMap.ext; intro a; rfl
  | succ p ih =>
      calc (mulXX1VecPow n (p + 1)).comp (mulXX1Vec n)
          = (mulXX1Vec n).comp ((mulXX1VecPow n p).comp (mulXX1Vec n)) := by
              apply LinearMap.ext; intro a; rfl
        _ = (mulXX1Vec n).comp (mulXX1VecPow n (p + 1)) := by rw [ih]
        _ = mulXX1VecPow n (p + 2) := rfl

lemma shiftVec_top_zero {n r d : ℕ} {a : Fin n → ZMod 2}
    (ha : ∀ i : Fin n, n - (d + r) ≤ i.1 → a i = 0) :
    ∀ i : Fin n, n - d ≤ i.1 → shiftVec n r a i = 0 := by
  intro i hi
  simp only [shiftVec, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hri
  · exact ha ⟨i.1 - r, by omega⟩ (show n - (d + r) ≤ i.1 - r by omega)
  · rfl

lemma mulXX1Vec_top_zero {n d : ℕ} {a : Fin n → ZMod 2}
    (ha : ∀ i : Fin n, n - (d + 2) ≤ i.1 → a i = 0) :
    ∀ i : Fin n, n - d ≤ i.1 → mulXX1Vec n a i = 0 := by
  intro i hi
  simp only [mulXX1Vec, LinearMap.add_apply, Pi.add_apply]
  have h2 := shiftVec_top_zero (r := 2) ha i hi
  have h1 := shiftVec_top_zero (r := 1) (fun j hj => ha j (by omega)) i hi
  rw [h2, h1, add_zero]

lemma mulLambdaVec_top_zero {n d : ℕ} {a : Fin n → ZMod 2}
    (ha : ∀ i : Fin n, n - (d + 6) ≤ i.1 → a i = 0) :
    ∀ i : Fin n, n - d ≤ i.1 → mulLambdaVec n a i = 0 := by
  intro i hi
  simp only [mulLambdaVec, LinearMap.add_apply, Pi.add_apply]
  have h6 := shiftVec_top_zero (r := 6) ha i hi
  have h5 := shiftVec_top_zero (r := 5) (fun j hj => ha j (by omega)) i hi
  have h3 := shiftVec_top_zero (r := 3) (fun j hj => ha j (by omega)) i hi
  have h2 := shiftVec_top_zero (r := 2) (fun j hj => ha j (by omega)) i hi
  rw [h6, h5, h3, h2]; simp

lemma mulXX1VecPow_top_zero {n p d : ℕ} {a : Fin n → ZMod 2}
    (ha : ∀ i : Fin n, n - (d + 2 * p) ≤ i.1 → a i = 0) :
    ∀ i : Fin n, n - d ≤ i.1 → mulXX1VecPow n p a i = 0 := by
  induction p generalizing d with
  | zero => simpa [mulXX1VecPow] using ha
  | succ p ih =>
      intro i hi
      change mulXX1Vec n (mulXX1VecPow n p a) i = 0
      refine mulXX1Vec_top_zero (d := d) ?_ i hi
      exact ih (d := d + 2) (fun j hj => ha j (by omega))

lemma vecToPoly_mulXX1VecPow {n p : ℕ} {a : Fin n → ZMod 2}
    (ha : ∀ i : Fin n, n - 2 * p ≤ i.1 → a i = 0) :
    vecToPoly n (mulXX1VecPow n p a) = (Polynomial.X ^ 2 + Polynomial.X) ^ p * vecToPoly n a := by
  induction p with
  | zero => simp [mulXX1VecPow]
  | succ p ih =>
      change vecToPoly n (mulXX1Vec n (mulXX1VecPow n p a)) = _
      have htop2 : ∀ i : Fin n, n - 2 ≤ i.1 → mulXX1VecPow n p a i = 0 :=
        mulXX1VecPow_top_zero (d := 2) (fun j hj => ha j (by omega))
      rw [vecToPoly_mulXX1Vec htop2, ih (fun j hj => ha j (by omega)), pow_succ']
      ring

/-- Additive shift-constraint subspace: vectors with top `d` coordinates zero and annihilated by
`f (shiftVec n r a) = 0` for every `(f, s) ∈ cons` and every `r ≤ s`. -/
def constraintSub (n d : ℕ) (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { a | (∀ i : Fin n, n - d ≤ i.1 → a i = 0) ∧
                   ∀ c ∈ cons, ∀ r ≤ c.2, c.1 (shiftVec n r a) = 0 }
  add_mem' := fun {a b} ha hb =>
    ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi],
     fun c hc r hr => by rw [map_add, map_add, ha.2 c hc r hr, hb.2 c hc r hr, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => by simp⟩
  smul_mem' := fun r {a} ha =>
    ⟨fun i hi => by simp [ha.1 i hi],
     fun c hc t ht => by rw [map_smul, map_smul, ha.2 c hc t ht, smul_zero]⟩

def consCost {n : ℕ} (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) : ℕ :=
  (cons.map (fun c => c.2 + 1)).sum

def shiftCons {n : ℕ} (k : ℕ)
    (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ) :=
  cons.map (fun c => (c.1, c.2 + k))

lemma shiftCons_length {n : ℕ} (k : ℕ)
    (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    (shiftCons k cons).length = cons.length := by
  simp [shiftCons]

lemma consCost_shiftCons {n : ℕ} (k : ℕ)
    (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    consCost (shiftCons k cons) = consCost cons + k * cons.length := by
  induction cons with
  | nil => simp [consCost, shiftCons]
  | cons c tl ih =>
      simp only [consCost, shiftCons, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih]; ring

lemma finrank_constraintSub_ge {n d : ℕ}
    (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    n ≤ Module.finrank (ZMod 2) (constraintSub n d cons) + d + consCost cons := by
  induction cons with
  | nil =>
      let m := min d n
      let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun a i => a ⟨n - m + i.1, by have := i.isLt; omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker : LinearMap.ker ψ = constraintSub n d [] := by
        ext a
        simp only [LinearMap.mem_ker, constraintSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, List.not_mem_nil, false_implies, implies_true,
          and_true]
        constructor
        · intro h i hi
          have hEq : i = ⟨n - m + (i.1 - (n - m)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hEq]
          exact congrFun h ⟨i.1 - (n - m), by have := i.isLt; omega⟩
        · intro h
          ext i
          exact h ⟨n - m + i.1, by have := i.isLt; omega⟩ (show n - d ≤ n - m + i.1 by omega)
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hker, Module.finrank_fin_fun] at hrn
      have hrange : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ m := by
        simpa using Submodule.finrank_le (LinearMap.range ψ)
      change n ≤ Module.finrank (ZMod 2) (constraintSub n d []) + d + 0
      omega
  | cons c tl ih =>
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (c.2 + 1) → ZMod 2) :=
        { toFun := fun a r => c.1 (shiftVec n r.1 a)
          map_add' := fun a b => by ext r; simp [map_add]
          map_smul' := fun r a => by ext t; simp [map_smul] }
      have hker : constraintSub n d tl ⊓ LinearMap.ker φ = constraintSub n d (c :: tl) := by
        ext a
        simp only [Submodule.mem_inf, LinearMap.mem_ker, constraintSub, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro ⟨⟨htop, htl⟩, hφ⟩
          refine ⟨htop, fun c' hc' r hr => ?_⟩
          rcases hc' with rfl | hmem
          · exact congrFun hφ ⟨r, by omega⟩
          · exact htl c' hmem r hr
        · rintro ⟨htop, hall⟩
          refine ⟨⟨htop, fun c' hc' => hall c' (Or.inr hc')⟩, ?_⟩
          ext r
          exact hall c (Or.inl rfl) r.1 (by omega)
      have hrn := finrank_map_add_finrank_inf_ker (constraintSub n d tl) φ
      rw [hker] at hrn
      have hmap : Module.finrank (ZMod 2) ((constraintSub n d tl).map φ) ≤ c.2 + 1 := by
        simpa using Submodule.finrank_le ((constraintSub n d tl).map φ)
      simp only [consCost, List.map_cons, List.sum_cons]
      change n ≤ Module.finrank (ZMod 2) (constraintSub n d tl) + d + (tl.map (fun x => x.2 + 1)).sum at ih
      omega

lemma constraintSub_shift_le {n d k : ℕ}
    (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    constraintSub n (d + k) (shiftCons k cons) ≤ shiftSub n k (constraintSub n d cons) := by
  intro a ha
  refine ⟨fun i hi => ha.1 i (by omega), fun t ht => ⟨?_, ?_⟩⟩
  · exact shiftVec_top_zero (fun i hi => ha.1 i (by omega))
  · intro c hc r hr
    have hc' : (c.1, c.2 + k) ∈ shiftCons k cons := List.mem_map.mpr ⟨c, hc, rfl⟩
    have hcomp := LinearMap.congr_fun (shiftVec_comp n r t) a
    simp only [LinearMap.comp_apply] at hcomp
    rw [hcomp]
    exact ha.2 (c.1, c.2 + k) hc' (r + t) (by omega)

lemma constraintSub_cons_le {n d : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)) :
    constraintSub n d ((f, 0) :: cons) ≤ constraintSub n d cons := fun _ ha =>
  ⟨ha.1, fun c hc => ha.2 c (List.mem_cons_of_mem _ hc)⟩

lemma constraintSub_cons_eval {n d : ℕ} {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    {cons : List (((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)} {a : Fin n → ZMod 2}
    (ha : a ∈ constraintSub n d ((f, 0) :: cons)) : f a = 0 := by
  have h0 := ha.2 (f, 0) (List.mem_cons_self ..) 0 le_rfl
  simpa [shiftVec_zero] using h0

/-! ### 4.3 Schedule Cost Functions & Master Additive Ideal-Shift Theorem (Theorem 62.4) -/

/-- Remaining equation + degree budget on side A for a schedule `(sched, baseA, lamA)`. -/
def remCostA : List Bool → Bool → Bool → ℕ → ℕ → ℕ → ℕ
  | [], baseA, lamA, dA, lenA, costA =>
      let sh := (if baseA then 2 else 1) + (if lamA then 6 else 2)
      dA + sh + costA + sh * lenA
  | s :: rest, baseA, lamA, dA, lenA, costA =>
      let da := if s then 2 else 1
      remCostA rest baseA lamA (dA + da) (lenA + 1) (1 + costA + da * lenA)

/-- Remaining equation + degree budget on side B for a schedule `(sched, baseA, lamA)`. -/
def remCostB : List Bool → Bool → Bool → ℕ → ℕ → ℕ → ℕ
  | [], baseA, lamA, dB, lenB, costB =>
      let sh := (if baseA then 1 else 2) + (if lamA then 2 else 6)
      dB + sh + costB + sh * lenB
  | s :: rest, baseA, lamA, dB, lenB, costB =>
      let db := if s then 1 else 2
      remCostB rest baseA lamA (dB + db) (lenB + 1) (1 + costB + db * lenB)

lemma remCostA_ge (sched : List Bool) (baseA lamA : Bool) (dA lenA costA : ℕ) :
    dA + costA ≤ remCostA sched baseA lamA dA lenA costA := by
  induction sched generalizing dA lenA costA with
  | nil => dsimp [remCostA]; omega
  | cons s rest ih =>
      dsimp [remCostA]
      have h := ih (dA + if s then 2 else 1) (lenA + 1) (1 + costA + (if s then 2 else 1) * lenA)
      omega

lemma remCostB_ge (sched : List Bool) (baseA lamA : Bool) (dB lenB costB : ℕ) :
    dB + costB ≤ remCostB sched baseA lamA dB lenB costB := by
  induction sched generalizing dB lenB costB with
  | nil => dsimp [remCostB]; omega
  | cons s rest ih =>
      dsimp [remCostB]
      have h := ih (dB + if s then 1 else 2) (lenB + 1) (1 + costB + (if s then 1 else 2) * lenB)
      omega

/-- Box inclusion map `(a, b) ↦ ((X^2+X)^{aPow} a, (X^2+X)^{bPow} b)`. -/
def boxPowMap {na nb : ℕ} (U : Submodule (ZMod 2) (Fin na → ZMod 2))
    (V : Submodule (ZMod 2) (Fin nb → ZMod 2)) (aPow bPow : ℕ) :
    (↥U × ↥V) →ₗ[ZMod 2] ((Fin na → ZMod 2) × (Fin nb → ZMod 2)) where
  toFun ab := (mulXX1VecPow na aPow ab.1.1, mulXX1VecPow nb bPow ab.2.1)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

lemma pullAff_boxPowMap_eq_mulPolyDual {na nb aPow bPow dA dB : ℕ}
    (hna : 1 ≤ na) (hnb : 1 ≤ nb)
    (consA : List (((Fin na → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ))
    (consB : List (((Fin nb → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ))
    (hpa : 2 * aPow ≤ dA) (hpb : 2 * bPow ≤ dB)
    (m : Fin (na + nb - 1) → ZMod 2) :
    pullAff 0 (boxPowMap (constraintSub na dA consA) (constraintSub nb dB consB) aPow bPow)
        (mulQuad na nb m) =
      pullAff 0 (boxIncl (constraintSub na dA consA) (constraintSub nb dB consB))
        (mulQuad na nb (mulPolyDual na nb ((Polynomial.X ^ 2 + Polynomial.X) ^ (aPow + bPow)) m)) := by
  funext ⟨a, b⟩
  simp only [pullAff, boxPowMap, boxIncl, mulQuad, LinearMap.coe_mk, AddHom.coe_mk, zero_add]
  have ha2 : ∀ i : Fin na, na - 2 * aPow ≤ i.1 → a.1 i = 0 := fun i hi => a.2.1 i (by omega)
  have hb2 : ∀ i : Fin nb, nb - 2 * bPow ≤ i.1 → b.1 i = 0 := fun i hi => b.2.1 i (by omega)
  rw [vecToPoly_mulXX1VecPow ha2, vecToPoly_mulXX1VecPow hb2]
  have hmul :
      ((Polynomial.X ^ 2 + Polynomial.X) ^ aPow * vecToPoly na a.1) *
        ((Polynomial.X ^ 2 + Polynomial.X) ^ bPow * vecToPoly nb b.1) =
      (Polynomial.X ^ 2 + Polynomial.X) ^ (aPow + bPow) * (vecToPoly na a.1 * vecToPoly nb b.1) := by
    rw [pow_add]; ring
  rw [hmul]
  have hsupp : ∀ k, na + nb - 1 ≤ k → (vecToPoly na a.1 * vecToPoly nb b.1).coeff k = 0 :=
    poly_coeff_zero_mul (fun i hi => by rw [vecToPoly_coeff, dite_eq_right (by omega)])
      (fun j hj => by rw [vecToPoly_coeff, dite_eq_right (by omega)]) hna hnb
  exact (mulInner_mulPolyDual na nb ((Polynomial.X ^ 2 + Polynomial.X) ^ (aPow + bPow)) m
    (vecToPoly na a.1 * vecToPoly nb b.1) hsupp).symm

/-- Auxiliary induction: for ANY schedule `(sched, baseA, lamA)` and ANY accumulated shift-constraints
whose remaining cost fits inside `(na, nb)`, the quadratic space on the product box
`constraintSub na dA consA × constraintSub nb dB consB` is `SlackClosed (sched.length + 1)`. -/
theorem polyMulF2_slackClosed_aux {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb)
    (sched : List Bool) (baseA lamA : Bool) :
    ∀ (aPow bPow dA dB : ℕ)
      (consA : List (((Fin na → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ))
      (consB : List (((Fin nb → ZMod 2) →ₗ[ZMod 2] ZMod 2) × ℕ)),
      2 * aPow ≤ dA → 2 * bPow ≤ dB →
      remCostA sched baseA lamA dA consA.length (consCost consA) < na →
      remCostB sched baseA lamA dB consB.length (consCost consB) < nb →
      let U := constraintSub na dA consA
      let V := constraintSub nb dB consB
      let q : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun (↥U × ↥V) :=
        (pullAff 0 (boxPowMap U V aPow bPow)).comp (mulQuad na nb)
      SlackClosed (sched.length + 1) ((affineSubspace (↥U × ↥V)) ⊔ LinearMap.range q) := by
  induction sched with
  | nil =>
      intro aPow bPow dA dB consA consB hpa hpb hcostA hcostB U V q
      dsimp only [remCostA, remCostB] at hcostA hcostB
      let daBase : ℕ := if baseA then 2 else 1
      let dbBase : ℕ := if baseA then 1 else 2
      let daLam : ℕ := if lamA then 6 else 2
      let dbLam : ℕ := if lamA then 2 else 6
      let Ubox := constraintSub na (dA + daBase) (shiftCons daBase consA)
      let Vbox := constraintSub nb (dB + dbBase) (shiftCons dbBase consB)
      have hUbox_sh : Ubox ≤ shiftSub na daBase U := constraintSub_shift_le consA
      have hVbox_sh : Vbox ≤ shiftSub nb dbBase V := constraintSub_shift_le consB
      let aPowBox : ℕ := aPow + if baseA then 1 else 0
      let bPowBox : ℕ := bPow + if baseA then 0 else 1
      let Lbox : (↥Ubox × ↥Vbox) →ₗ[ZMod 2] (↥U × ↥V) :=
        { toFun := fun ab =>
            if h : baseA then
              (⟨mulXX1Vec na ab.1.1, by
                  have hsh : ab.1.1 ∈ shiftSub na 2 U := by simpa [daBase, h] using hUbox_sh ab.1.2
                  exact Submodule.add_mem U (hsh.2 2 le_rfl) (hsh.2 1 (by omega))⟩,
               ⟨ab.2.1, shiftSub_le_self nb dbBase V (hVbox_sh ab.2.2)⟩)
            else
              (⟨ab.1.1, shiftSub_le_self na daBase U (hUbox_sh ab.1.2)⟩,
               ⟨mulXX1Vec nb ab.2.1, by
                  have hsh : ab.2.1 ∈ shiftSub nb 2 V := by simpa [dbBase, h] using hVbox_sh ab.2.2
                  exact Submodule.add_mem V (hsh.2 2 le_rfl) (hsh.2 1 (by omega))⟩)
          map_add' := fun x y => by
            split_ifs <;> ext <;> simp [map_add]
          map_smul' := fun r x => by
            split_ifs <;> ext <;> simp [map_smul] }
      have hcomp_box : (boxPowMap U V aPow bPow).comp Lbox = boxPowMap Ubox Vbox aPowBox bPowBox := by
        apply LinearMap.ext; rintro ⟨a, b⟩
        simp only [LinearMap.comp_apply, boxPowMap, Lbox, LinearMap.coe_mk, AddHom.coe_mk,
          aPowBox, bPowBox]
        split_ifs with h
        · simp only [add_zero, Prod.mk.injEq, and_true]
          exact LinearMap.congr_fun (mulXX1VecPow_succ_right na aPow) a.1
        · simp only [add_zero, Prod.mk.injEq, true_and]
          exact LinearMap.congr_fun (mulXX1VecPow_succ_right nb bPow) b.1
      have hqQuad : ∀ m : Fin (na + nb - 1) → ZMod 2, IsQuad (q m) := fun m =>
        pullAff_isQuad 0 (boxPowMap U V aPow bPow) (mulQuad_isQuad na nb m)
      have hBoxIso : ∀ f ∈ rk2Span ((affineSubspace (↥U × ↥V)) ⊔ LinearMap.range q),
          pullAff 0 Lbox f ∈ affineSubspace (↥Ubox × ↥Vbox) := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨aff0, haff0, f0, hf0, rfl⟩
        clear hf
        rw [map_add]
        refine Submodule.add_mem _ (pullAff_mem_affine 0 Lbox haff0) ?_
        induction hf0 using Submodule.span_induction with
        | mem g hg =>
            rcases hg with ⟨hgA, hgQ, hrk⟩
            rcases Submodule.mem_sup.mp hgA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
            rw [map_add]
            refine Submodule.add_mem _ (pullAff_mem_affine 0 Lbox haff) ?_
            have hqm_rk : quadRank (hqQuad m) ≤ 2 := by
              have hpol : polarForm (hqQuad m) = polarForm hgQ := by
                apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
                change polarVal (q m) x y = polarVal (aff + q m) x y
                rw [polarVal_add, polarVal_zero_of_mem_affine haff x y, zero_add]
              unfold quadRank; rw [hpol]; exact hrk
            let P : Polynomial (ZMod 2) := (Polynomial.X ^ 2 + Polynomial.X) ^ (aPow + bPow)
            let m' := mulPolyDual na nb P m
            have hqm_eq : q m = pullAff 0 (boxIncl U V) (mulQuad na nb m') :=
              pullAff_boxPowMap_eq_mulPolyDual hna hnb consA consB hpa hpb m
            have hrk_box : quadRank (pullAff_isQuad 0 (boxIncl U V) (mulQuad_isQuad na nb m')) ≤ 2 := by
              unfold quadRank at hqm_rk ⊢
              have hpol : polarForm (pullAff_isQuad 0 (boxIncl U V) (mulQuad_isQuad na nb m')) =
                  polarForm (hqQuad m) := by
                apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
                change polarVal (pullAff 0 (boxIncl U V) (mulQuad na nb m')) x y = polarVal (q m) x y
                rw [hqm_eq]
              rw [hpol]; exact hqm_rk
            have hH_rk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m')) ≤ 1 := by
              have h2 := two_mul_hankelRank_le_quadRank U V m'
              omega
            rw [mem_affine_iff_polarVal_zero]
            rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            rw [pullAff_polarVal 0 Lbox (hqQuad m)]
            change polarVal (q m) (Lbox (a₁, b₁)) (Lbox (a₂, b₂)) = 0
            rw [hqm_eq, pullAff_polarVal 0 (boxIncl U V) (mulQuad_isQuad na nb m'), mulQuad_polarVal]
            simp only [boxIncl, Lbox, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hb
            · have ha₁ : a₁.1 ∈ shiftSub na 2 U := by simpa [daBase, hb] using hUbox_sh a₁.2
              have ha₂ : a₂.1 ∈ shiftSub na 2 U := by simpa [daBase, hb] using hUbox_sh a₂.2
              have hb₁ : b₁.1 ∈ shiftSub nb 1 V := by simpa [dbBase, hb] using hVbox_sh b₁.2
              have hb₂ : b₂.1 ∈ shiftSub nb 1 V := by simpa [dbBase, hb] using hVbox_sh b₂.2
              rw [rank1_hankel_annihilates_xx1_left U V m' hH_rk ha₁ hb₂,
                  rank1_hankel_annihilates_xx1_left U V m' hH_rk ha₂ hb₁, add_zero]
            · have ha₁ : a₁.1 ∈ shiftSub na 1 U := by simpa [daBase, hb] using hUbox_sh a₁.2
              have ha₂ : a₂.1 ∈ shiftSub na 1 U := by simpa [daBase, hb] using hUbox_sh a₂.2
              have hb₁ : b₁.1 ∈ shiftSub nb 2 V := by simpa [dbBase, hb] using hVbox_sh b₁.2
              have hb₂ : b₂.1 ∈ shiftSub nb 2 V := by simpa [dbBase, hb] using hVbox_sh b₂.2
              rw [rank1_hankel_annihilates_xx1_right U V m' hH_rk ha₁ hb₂,
                  rank1_hankel_annihilates_xx1_right U V m' hH_rk ha₂ hb₁, add_zero]
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add f₁ f₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul r f₁ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
      -- Now build the Cayley–Hamilton nonzero witness inside `Ulam × Vlam`!
      let Ulam := constraintSub na (dA + daBase + daLam) (shiftCons daLam (shiftCons daBase consA))
      let Vlam := constraintSub nb (dB + dbBase + dbLam) (shiftCons dbLam (shiftCons dbBase consB))
      have hUlam_dim : 1 ≤ Module.finrank (ZMod 2) Ulam := by
        have h := finrank_constraintSub_ge (n := na) (d := dA + daBase + daLam)
          (shiftCons daLam (shiftCons daBase consA))
        change na ≤ Module.finrank (ZMod 2) Ulam + (dA + daBase + daLam) +
          consCost (shiftCons daLam (shiftCons daBase consA)) at h
        rw [consCost_shiftCons, shiftCons_length, consCost_shiftCons] at h
        dsimp only [daBase, daLam] at h hcostA
        cases baseA <;> cases lamA <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hcostA <;> omega
      have hVlam_dim : 1 ≤ Module.finrank (ZMod 2) Vlam := by
        have h := finrank_constraintSub_ge (n := nb) (d := dB + dbBase + dbLam)
          (shiftCons dbLam (shiftCons dbBase consB))
        change nb ≤ Module.finrank (ZMod 2) Vlam + (dB + dbBase + dbLam) +
          consCost (shiftCons dbLam (shiftCons dbBase consB)) at h
        rw [consCost_shiftCons, shiftCons_length, consCost_shiftCons] at h
        dsimp only [dbBase, dbLam] at h hcostB
        cases baseA <;> cases lamA <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hcostB <;> omega
      have hUlam_ne : Ulam ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUlam_dim; omega
      have hVlam_ne : Vlam ≠ ⊥ := fun h => by rw [h, finrank_bot] at hVlam_dim; omega
      rcases exists_mem_ne_zero_of_ne_bot hUlam_ne with ⟨a₀, ha₀_mem, ha₀_ne⟩
      rcases exists_mem_ne_zero_of_ne_bot hVlam_ne with ⟨b₀, hb₀_mem, hb₀_ne⟩
      have ha₀_sh : a₀ ∈ shiftSub na daLam Ubox := constraintSub_shift_le _ ha₀_mem
      have hb₀_sh : b₀ ∈ shiftSub nb dbLam Vbox := constraintSub_shift_le _ hb₀_mem
      let Pbox : Polynomial (ZMod 2) := (Polynomial.X ^ 2 + Polynomial.X) ^ (aPowBox + bPowBox)
      let W₀ : Polynomial (ZMod 2) :=
        if lamA then
          Pbox * (vecToPoly na (mulLambdaVec na a₀) * vecToPoly nb b₀)
        else
          Pbox * (vecToPoly na a₀ * vecToPoly nb (mulLambdaVec nb b₀))
      have hW₀_ne : W₀ ≠ 0 := by
        have hPne : Pbox ≠ 0 := pow_ne_zero _ xx1_poly_ne_zero
        have hane : vecToPoly na a₀ ≠ 0 := fun h => ha₀_ne (vecToPoly_injective na (by rw [h, map_zero]))
        have hbne : vecToPoly nb b₀ ≠ 0 := fun h => hb₀_ne (vecToPoly_injective nb (by rw [h, map_zero]))
        dsimp only [W₀]
        split_ifs with hl
        · have ha6 : ∀ i : Fin na, na - 6 ≤ i.1 → a₀ i = 0 := fun i hi =>
            ha₀_mem.1 i (by dsimp [daBase, daLam]; cases baseA <;> simp [hl] <;> omega)
          rw [vecToPoly_mulLambdaVec ha6]
          exact mul_ne_zero hPne (mul_ne_zero (mul_ne_zero lambda_poly_ne_zero hane) hbne)
        · have hb6 : ∀ i : Fin nb, nb - 6 ≤ i.1 → b₀ i = 0 := fun i hi =>
            hb₀_mem.1 i (by dsimp [dbBase, dbLam]; cases baseA <;> simp [hl] <;> omega)
          rw [vecToPoly_mulLambdaVec hb6]
          exact mul_ne_zero hPne (mul_ne_zero hane (mul_ne_zero lambda_poly_ne_zero hbne))
      have hW₀_supp : ∀ k, na + nb - 1 ≤ k → W₀.coeff k = 0 := by
        have hP_supp : ∀ k, 2 * (aPowBox + bPowBox) + 1 ≤ k → Pbox.coeff k = 0 := by
          have h := poly_coeff_zero_pow xx1_poly_coeff_zero (aPowBox + bPowBox)
          intro k hk; exact h k (by omega)
        have hda_lt : dA + daBase + daLam < na := by
          have := remCostA_ge [] baseA lamA dA consA.length (consCost consA)
          dsimp [daBase, daLam] at hcostA ⊢; cases baseA <;> cases lamA <;> simp at hcostA ⊢ <;> omega
        have hdb_lt : dB + dbBase + dbLam < nb := by
          have := remCostB_ge [] baseA lamA dB consB.length (consCost consB)
          dsimp [dbBase, dbLam] at hcostB ⊢; cases baseA <;> cases lamA <;> simp at hcostB ⊢ <;> omega
        have hpa_box : 2 * aPowBox ≤ dA + daBase := by
          dsimp [aPowBox, daBase]; cases baseA <;> simp <;> omega
        have hpb_box : 2 * bPowBox ≤ dB + dbBase := by
          dsimp [bPowBox, dbBase]; cases baseA <;> simp <;> omega
        dsimp only [W₀]
        split_ifs with hl
        · have ha_lam_top : ∀ i : Fin na, na - (dA + daBase) ≤ i.1 → mulLambdaVec na a₀ i = 0 :=
            mulLambdaVec_top_zero (fun i hi => ha₀_mem.1 i (by dsimp [daLam] at hi ⊢; simp [hl] at hi ⊢; omega))
          have ha_supp : ∀ i, na - (dA + daBase) ≤ i → (vecToPoly na (mulLambdaVec na a₀)).coeff i = 0 := by
            intro i hi; rw [vecToPoly_coeff]; split_ifs with hlt
            · exact ha_lam_top ⟨i, hlt⟩ hi
            · rfl
          have hb_supp : ∀ j, nb - (dB + dbBase + dbLam) ≤ j → (vecToPoly nb b₀).coeff j = 0 := by
            intro j hj; rw [vecToPoly_coeff]; split_ifs with hlt
            · exact hb₀_mem.1 ⟨j, hlt⟩ hj
            · rfl
          have hab_supp := poly_coeff_zero_mul ha_supp hb_supp (by omega) (by omega)
          intro k hk
          exact poly_coeff_zero_mul hP_supp hab_supp (by omega) (by omega) k (by omega)
        · have ha_supp : ∀ i, na - (dA + daBase + daLam) ≤ i → (vecToPoly na a₀).coeff i = 0 := by
            intro i hi; rw [vecToPoly_coeff]; split_ifs with hlt
            · exact ha₀_mem.1 ⟨i, hlt⟩ hi
            · rfl
          have hb_lam_top : ∀ i : Fin nb, nb - (dB + dbBase) ≤ i.1 → mulLambdaVec nb b₀ i = 0 :=
            mulLambdaVec_top_zero (fun i hi => hb₀_mem.1 i (by dsimp [dbLam] at hi ⊢; simp [hl] at hi ⊢; omega))
          have hb_supp : ∀ j, nb - (dB + dbBase) ≤ j → (vecToPoly nb (mulLambdaVec nb b₀)).coeff j = 0 := by
            intro j hj; rw [vecToPoly_coeff]; split_ifs with hlt
            · exact hb_lam_top ⟨j, hlt⟩ hj
            · rfl
          have hab_supp := poly_coeff_zero_mul ha_supp hb_supp (by omega) (by omega)
          intro k hk
          exact poly_coeff_zero_mul hP_supp hab_supp (by omega) (by omega) k (by omega)
      rcases poly_exists_coeff_one_of_ne_zero hW₀_ne hW₀_supp with ⟨k₀, hk₀⟩
      let ψ : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun m => mulInner na nb m W₀
          map_add' := fun m₁ m₂ => by
            simp only [mulInner, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul,
              Finset.sum_add_distrib]
          map_smul' := fun r m => by
            simp only [mulInner, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Finset.mul_sum, mul_assoc] }
      let m₀ : Fin (na + nb - 1) → ZMod 2 := Pi.single k₀ 1
      have hm₀ : ψ m₀ = 1 := by
        simp only [ψ, mulInner, LinearMap.coe_mk, AddHom.coe_mk, m₀]
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀]
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      have hAnn : ∀ m : Fin (na + nb - 1) → ZMod 2,
          quadRank (pullAff_isQuad 0 Lbox (hqQuad m)) ≤ 4 → ψ m = 0 := by
        intro m hrk4
        have hpa_box : 2 * aPowBox ≤ dA + daBase := by
          dsimp [aPowBox, daBase]; cases baseA <;> simp <;> omega
        have hpb_box : 2 * bPowBox ≤ dB + dbBase := by
          dsimp [bPowBox, dbBase]; cases baseA <;> simp <;> omega
        let mBox := mulPolyDual na nb Pbox m
        have hpull_eq : pullAff 0 Lbox (q m) =
            pullAff 0 (boxIncl Ubox Vbox) (mulQuad na nb mBox) := by
          have h1 : pullAff 0 Lbox (q m) = pullAff 0 (boxPowMap Ubox Vbox aPowBox bPowBox) (mulQuad na nb m) := by
            funext x
            have hx := LinearMap.congr_fun hcomp_box x
            simp only [LinearMap.comp_apply, pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add,
              q] at hx ⊢
            rw [hx]
          rw [h1]
          exact pullAff_boxPowMap_eq_mulPolyDual hna hnb
            (shiftCons daBase consA) (shiftCons dbBase consB) hpa_box hpb_box m
        have hrk4' : quadRank (pullAff_isQuad 0 (boxIncl Ubox Vbox) (mulQuad_isQuad na nb mBox)) ≤ 4 := by
          unfold quadRank at hrk4 ⊢
          have hpol : polarForm (pullAff_isQuad 0 (boxIncl Ubox Vbox) (mulQuad_isQuad na nb mBox)) =
              polarForm (pullAff_isQuad 0 Lbox (hqQuad m)) := by
            apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
            change polarVal (pullAff 0 (boxIncl Ubox Vbox) (mulQuad na nb mBox)) x y =
              polarVal (pullAff 0 Lbox (q m)) x y
            rw [hpull_eq]
          rw [hpol]; exact hrk4
        have hH_rk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox Ubox Vbox mBox)) ≤ 2 := by
          have h2 := two_mul_hankelRank_le_quadRank Ubox Vbox mBox
          omega
        change mulInner na nb m W₀ = 0
        dsimp only [W₀]
        split_ifs with hl
        · have hsupp_prod : ∀ k, na + nb - 1 ≤ k →
              (vecToPoly na (mulLambdaVec na a₀) * vecToPoly nb b₀).coeff k = 0 :=
            poly_coeff_zero_mul (fun i hi => by rw [vecToPoly_coeff, dite_eq_right (by omega)])
              (fun j hj => by rw [vecToPoly_coeff, dite_eq_right (by omega)]) hna hnb
          rw [← mulInner_mulPolyDual na nb Pbox m _ hsupp_prod]
          have ha6 : a₀ ∈ shiftSub na 6 Ubox := by simpa [daLam, hl] using ha₀_sh
          have hb2 : b₀ ∈ shiftSub nb 2 Vbox := by simpa [dbLam, hl] using hb₀_sh
          exact rank2_hankel_annihilates_lambda_left Ubox Vbox mBox hH_rk ha6 hb2
        · have hsupp_prod : ∀ k, na + nb - 1 ≤ k →
              (vecToPoly na a₀ * vecToPoly nb (mulLambdaVec nb b₀)).coeff k = 0 :=
            poly_coeff_zero_mul (fun i hi => by rw [vecToPoly_coeff, dite_eq_right (by omega)])
              (fun j hj => by rw [vecToPoly_coeff, dite_eq_right (by omega)]) hna hnb
          rw [← mulInner_mulPolyDual na nb Pbox m _ hsupp_prod]
          have ha2 : a₀ ∈ shiftSub na 2 Ubox := by simpa [daLam, hl] using ha₀_sh
          have hb6 : b₀ ∈ shiftSub nb 6 Vbox := by simpa [dbLam, hl] using hb₀_sh
          exact rank2_hankel_annihilates_lambda_right Ubox Vbox mBox hH_rk ha2 hb6
      have : Fintype (↥U × ↥V) := Fintype.ofFinite _
      have : Fintype (↥Ubox × ↥Vbox) := Fintype.ofFinite _
      exact slackClosed1_of_annihilator_box q hqQuad Lbox hBoxIso ψ m₀ hm₀ hAnn
  | cons side rest ih =>
      intro aPow bPow dA dB consA consB hpa hpb hcostA hcostB U V q
      let daStep : ℕ := if side then 2 else 1
      let dbStep : ℕ := if side then 1 else 2
      let Ubox := constraintSub na (dA + daStep) (shiftCons daStep consA)
      let Vbox := constraintSub nb (dB + dbStep) (shiftCons dbStep consB)
      have hUbox_sh : Ubox ≤ shiftSub na daStep U := constraintSub_shift_le consA
      have hVbox_sh : Vbox ≤ shiftSub nb dbStep V := constraintSub_shift_le consB
      let aPow' : ℕ := aPow + if side then 1 else 0
      let bPow' : ℕ := bPow + if side then 0 else 1
      let Lbox : (↥Ubox × ↥Vbox) →ₗ[ZMod 2] (↥U × ↥V) :=
        { toFun := fun ab =>
            if h : side then
              (⟨mulXX1Vec na ab.1.1, by
                  have hsh : ab.1.1 ∈ shiftSub na 2 U := by simpa [daStep, h] using hUbox_sh ab.1.2
                  exact Submodule.add_mem U (hsh.2 2 le_rfl) (hsh.2 1 (by omega))⟩,
               ⟨ab.2.1, shiftSub_le_self nb dbStep V (hVbox_sh ab.2.2)⟩)
            else
              (⟨ab.1.1, shiftSub_le_self na daStep U (hUbox_sh ab.1.2)⟩,
               ⟨mulXX1Vec nb ab.2.1, by
                  have hsh : ab.2.1 ∈ shiftSub nb 2 V := by simpa [dbStep, h] using hVbox_sh ab.2.2
                  exact Submodule.add_mem V (hsh.2 2 le_rfl) (hsh.2 1 (by omega))⟩)
          map_add' := fun x y => by split_ifs <;> ext <;> simp [map_add]
          map_smul' := fun r x => by split_ifs <;> ext <;> simp [map_smul] }
      have hcomp_box : (boxPowMap U V aPow bPow).comp Lbox = boxPowMap Ubox Vbox aPow' bPow' := by
        apply LinearMap.ext; rintro ⟨a, b⟩
        simp only [LinearMap.comp_apply, boxPowMap, Lbox, LinearMap.coe_mk, AddHom.coe_mk,
          aPow', bPow']
        split_ifs with h
        · simp only [add_zero, Prod.mk.injEq, and_true]
          exact LinearMap.congr_fun (mulXX1VecPow_succ_right na aPow) a.1
        · simp only [add_zero, Prod.mk.injEq, true_and]
          exact LinearMap.congr_fun (mulXX1VecPow_succ_right nb bPow) b.1
      have hqQuad : ∀ m : Fin (na + nb - 1) → ZMod 2, IsQuad (q m) := fun m =>
        pullAff_isQuad 0 (boxPowMap U V aPow bPow) (mulQuad_isQuad na nb m)
      let A_cur : Submodule (ZMod 2) (F2Fun (↥U × ↥V)) :=
        (affineSubspace (↥U × ↥V)) ⊔ LinearMap.range q
      have hAffA : affineSubspace (↥U × ↥V) ≤ A_cur := le_sup_left
      have hQuadA : A_cur ≤ quadSubspace (↥U × ↥V) := by
        apply sup_le (affineSubspace_le_quadSubspace _)
        rintro _ ⟨m, rfl⟩; exact hqQuad m
      have hBoxIso : ∀ f ∈ rk2Span A_cur, pullAff 0 Lbox f ∈ affineSubspace (↥Ubox × ↥Vbox) := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨aff0, haff0, f0, hf0, rfl⟩
        clear hf
        rw [map_add]
        refine Submodule.add_mem _ (pullAff_mem_affine 0 Lbox haff0) ?_
        induction hf0 using Submodule.span_induction with
        | mem g hg =>
            rcases hg with ⟨hgA, hgQ, hrk⟩
            rcases Submodule.mem_sup.mp hgA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
            rw [map_add]
            refine Submodule.add_mem _ (pullAff_mem_affine 0 Lbox haff) ?_
            have hqm_rk : quadRank (hqQuad m) ≤ 2 := by
              have hpol : polarForm (hqQuad m) = polarForm hgQ := by
                apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
                change polarVal (q m) x y = polarVal (aff + q m) x y
                rw [polarVal_add, polarVal_zero_of_mem_affine haff x y, zero_add]
              unfold quadRank; rw [hpol]; exact hrk
            let P : Polynomial (ZMod 2) := (Polynomial.X ^ 2 + Polynomial.X) ^ (aPow + bPow)
            let m' := mulPolyDual na nb P m
            have hqm_eq : q m = pullAff 0 (boxIncl U V) (mulQuad na nb m') :=
              pullAff_boxPowMap_eq_mulPolyDual hna hnb consA consB hpa hpb m
            have hrk_box : quadRank (pullAff_isQuad 0 (boxIncl U V) (mulQuad_isQuad na nb m')) ≤ 2 := by
              unfold quadRank at hqm_rk ⊢
              have hpol : polarForm (pullAff_isQuad 0 (boxIncl U V) (mulQuad_isQuad na nb m')) =
                  polarForm (hqQuad m) := by
                apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
                change polarVal (pullAff 0 (boxIncl U V) (mulQuad na nb m')) x y = polarVal (q m) x y
                rw [hqm_eq]
              rw [hpol]; exact hqm_rk
            have hH_rk : Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox U V m')) ≤ 1 := by
              have h2 := two_mul_hankelRank_le_quadRank U V m'
              omega
            rw [mem_affine_iff_polarVal_zero]
            rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            rw [pullAff_polarVal 0 Lbox (hqQuad m)]
            change polarVal (q m) (Lbox (a₁, b₁)) (Lbox (a₂, b₂)) = 0
            rw [hqm_eq, pullAff_polarVal 0 (boxIncl U V) (mulQuad_isQuad na nb m'), mulQuad_polarVal]
            simp only [boxIncl, Lbox, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hs
            · have ha₁ : a₁.1 ∈ shiftSub na 2 U := by simpa [daStep, hs] using hUbox_sh a₁.2
              have ha₂ : a₂.1 ∈ shiftSub na 2 U := by simpa [daStep, hs] using hUbox_sh a₂.2
              have hb₁ : b₁.1 ∈ shiftSub nb 1 V := by simpa [dbStep, hs] using hVbox_sh b₁.2
              have hb₂ : b₂.1 ∈ shiftSub nb 1 V := by simpa [dbStep, hs] using hVbox_sh b₂.2
              rw [rank1_hankel_annihilates_xx1_left U V m' hH_rk ha₁ hb₂,
                  rank1_hankel_annihilates_xx1_left U V m' hH_rk ha₂ hb₁, add_zero]
            · have ha₁ : a₁.1 ∈ shiftSub na 1 U := by simpa [daStep, hs] using hUbox_sh a₁.2
              have ha₂ : a₂.1 ∈ shiftSub na 1 U := by simpa [daStep, hs] using hUbox_sh a₂.2
              have hb₁ : b₁.1 ∈ shiftSub nb 2 V := by simpa [dbStep, hs] using hVbox_sh b₁.2
              have hb₂ : b₂.1 ∈ shiftSub nb 2 V := by simpa [dbStep, hs] using hVbox_sh b₂.2
              rw [rank1_hankel_annihilates_xx1_right U V m' hH_rk ha₁ hb₂,
                  rank1_hankel_annihilates_xx1_right U V m' hH_rk ha₂ hb₁, add_zero]
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add f₁ f₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul r f₁ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
      -- Show `¬ A_cur ≤ rk2Span A_cur` using a nonzero element of `Ubox × Vbox`!
      have hUbox_dim : 1 ≤ Module.finrank (ZMod 2) Ubox := by
        have h := finrank_constraintSub_ge (n := na) (d := dA + daStep) (shiftCons daStep consA)
        change na ≤ Module.finrank (ZMod 2) Ubox + (dA + daStep) +
          consCost (shiftCons daStep consA) at h
        rw [consCost_shiftCons] at h
        have hge := remCostA_ge rest baseA lamA (dA + daStep) (consA.length + 1)
          (1 + consCost consA + daStep * consA.length)
        dsimp only [remCostA] at hcostA
        change remCostA rest baseA lamA (dA + daStep) (consA.length + 1)
          (1 + consCost consA + daStep * consA.length) < na at hcostA
        omega
      have hVbox_dim : 1 ≤ Module.finrank (ZMod 2) Vbox := by
        have h := finrank_constraintSub_ge (n := nb) (d := dB + dbStep) (shiftCons dbStep consB)
        change nb ≤ Module.finrank (ZMod 2) Vbox + (dB + dbStep) +
          consCost (shiftCons dbStep consB) at h
        rw [consCost_shiftCons] at h
        have hge := remCostB_ge rest baseA lamA (dB + dbStep) (consB.length + 1)
          (1 + consCost consB + dbStep * consB.length)
        dsimp only [remCostB] at hcostB
        change remCostB rest baseA lamA (dB + dbStep) (consB.length + 1)
          (1 + consCost consB + dbStep * consB.length) < nb at hcostB
        omega
      have hProper : ¬ A_cur ≤ rk2Span A_cur := by
        intro hle
        have hUbox_ne : Ubox ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUbox_dim; omega
        have hVbox_ne : Vbox ≠ ⊥ := fun h => by rw [h, finrank_bot] at hVbox_dim; omega
        rcases exists_mem_ne_zero_of_ne_bot hUbox_ne with ⟨a₀, ha₀_mem, ha₀_ne⟩
        rcases exists_mem_ne_zero_of_ne_bot hVbox_ne with ⟨b₀, hb₀_mem, hb₀_ne⟩
        let P' : Polynomial (ZMod 2) := (Polynomial.X ^ 2 + Polynomial.X) ^ (aPow' + bPow')
        let W := P' * (vecToPoly na a₀ * vecToPoly nb b₀)
        have hW_ne : W ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ xx1_poly_ne_zero)
            (mul_ne_zero (fun h => ha₀_ne (vecToPoly_injective na (by rw [h, map_zero])))
              (fun h => hb₀_ne (vecToPoly_injective nb (by rw [h, map_zero]))))
        have hW_supp : ∀ k, na + nb - 1 ≤ k → W.coeff k = 0 := by
          have hP_supp : ∀ k, 2 * (aPow' + bPow') + 1 ≤ k → P'.coeff k = 0 := by
            have h := poly_coeff_zero_pow xx1_poly_coeff_zero (aPow' + bPow')
            intro k hk; exact h k (by omega)
          have hda_lt : dA + daStep < na := by
            have hge := remCostA_ge rest baseA lamA (dA + daStep) (consA.length + 1)
              (1 + consCost consA + daStep * consA.length)
            dsimp only [remCostA] at hcostA
            change remCostA rest baseA lamA (dA + daStep) (consA.length + 1)
              (1 + consCost consA + daStep * consA.length) < na at hcostA
            omega
          have hdb_lt : dB + dbStep < nb := by
            have hge := remCostB_ge rest baseA lamA (dB + dbStep) (consB.length + 1)
              (1 + consCost consB + dbStep * consB.length)
            dsimp only [remCostB] at hcostB
            change remCostB rest baseA lamA (dB + dbStep) (consB.length + 1)
              (1 + consCost consB + dbStep * consB.length) < nb at hcostB
            omega
          have ha_supp : ∀ i, na - (dA + daStep) ≤ i → (vecToPoly na a₀).coeff i = 0 := by
            intro i hi; rw [vecToPoly_coeff]; split_ifs with hlt
            · exact ha₀_mem.1 ⟨i, hlt⟩ hi
            · rfl
          have hb_supp : ∀ j, nb - (dB + dbStep) ≤ j → (vecToPoly nb b₀).coeff j = 0 := by
            intro j hj; rw [vecToPoly_coeff]; split_ifs with hlt
            · exact hb₀_mem.1 ⟨j, hlt⟩ hj
            · rfl
          have hpa' : 2 * aPow' ≤ dA + daStep := by
            dsimp [aPow', daStep]; cases side <;> simp <;> omega
          have hpb' : 2 * bPow' ≤ dB + dbStep := by
            dsimp [bPow', dbStep]; cases side <;> simp <;> omega
          have hab_supp := poly_coeff_zero_mul ha_supp hb_supp (by omega) (by omega)
          intro k hk
          exact poly_coeff_zero_mul hP_supp hab_supp (by omega) (by omega) k (by omega)
        rcases poly_exists_coeff_one_of_ne_zero hW_ne hW_supp with ⟨k₀, hk₀⟩
        let m₀ : Fin (na + nb - 1) → ZMod 2 := Pi.single k₀ 1
        have hAffBox := hBoxIso (q m₀) (hle (Submodule.mem_sup_right (LinearMap.mem_range_self q m₀)))
        have h0 := polarVal_zero_of_mem_affine hAffBox (⟨a₀, ha₀_mem⟩, 0) (0, ⟨b₀, hb₀_mem⟩)
        have hpa' : 2 * aPow' ≤ dA + daStep := by
          dsimp [aPow', daStep]; cases side <;> simp <;> omega
        have hpb' : 2 * bPow' ≤ dB + dbStep := by
          dsimp [bPow', dbStep]; cases side <;> simp <;> omega
        have hpull_eq : pullAff 0 Lbox (q m₀) =
            pullAff 0 (boxIncl Ubox Vbox) (mulQuad na nb (mulPolyDual na nb P' m₀)) := by
          have h1 : pullAff 0 Lbox (q m₀) = pullAff 0 (boxPowMap Ubox Vbox aPow' bPow') (mulQuad na nb m₀) := by
            funext x
            have hx := LinearMap.congr_fun hcomp_box x
            simp only [LinearMap.comp_apply, pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add,
              q] at hx ⊢
            rw [hx]
          rw [h1]
          exact pullAff_boxPowMap_eq_mulPolyDual hna hnb
            (shiftCons daStep consA) (shiftCons dbStep consB) hpa' hpb' m₀
        rw [hpull_eq, pullAff_polarVal 0 (boxIncl Ubox Vbox) (mulQuad_isQuad na nb _),
          mulQuad_polarVal] at h0
        simp only [boxIncl, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, map_zero,
          mul_zero, add_zero] at h0
        have hsupp_ab : ∀ k, na + nb - 1 ≤ k → (vecToPoly na a₀ * vecToPoly nb b₀).coeff k = 0 :=
          poly_coeff_zero_mul (fun i hi => by rw [vecToPoly_coeff, dite_eq_right (by omega)])
            (fun j hj => by rw [vecToPoly_coeff, dite_eq_right (by omega)]) hna hnb
        rw [mulInner_mulPolyDual na nb P' m₀ _ hsupp_ab] at h0
        have hval : mulInner na nb m₀ W = 1 := by
          simp only [mulInner, LinearMap.coe_mk, AddHom.coe_mk, m₀]
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        change mulInner na nb m₀ W = 0 at h0
        rw [hval] at h0
        exact absurd h0 (by decide)
      -- Apply the inductive drop-by-1 lemma!
      have : Fintype (↥U × ↥V) := Fintype.ofFinite _
      change SlackClosed ((rest.length + 1) + 1) A_cur
      refine slackClosed_succ_of_restrict (affineSubspace_le_rk2Span A_cur) hProper
        (rk2Span_isMulClosedIn hAffA hQuadA) (rest.length + 1) ?_
      intro u hu v hv _
      rcases hBoxIso u hu with ⟨ℓ, c₀, huEq⟩
      have hvAff := hBoxIso v hv
      -- Split `ℓ(a, b) = ℓ_A(a) + ℓ_B(b)` and extend to ambient functionals `f_new, g_new`!
      rcases Submodule.exists_isCompl Ubox with ⟨CA, hCA⟩
      rcases Submodule.exists_isCompl Vbox with ⟨CB, hCB⟩
      let ℓA : ↥Ubox →ₗ[ZMod 2] ZMod 2 := ℓ.comp (LinearMap.inl (ZMod 2) ↥Ubox ↥Vbox)
      let ℓB : ↥Vbox →ₗ[ZMod 2] ZMod 2 := ℓ.comp (LinearMap.inr (ZMod 2) ↥Ubox ↥Vbox)
      let f_new : (Fin na → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ℓA.comp (Ubox.projectionOnto CA hCA)
      let g_new : (Fin nb → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ℓB.comp (Vbox.projectionOnto CB hCB)
      let consA' := (f_new, 0) :: shiftCons daStep consA
      let consB' := (g_new, 0) :: shiftCons dbStep consB
      let U' := constraintSub na (dA + daStep) consA'
      let V' := constraintSub nb (dB + dbStep) consB'
      have hU'_le : U' ≤ Ubox := constraintSub_cons_le f_new _
      have hV'_le : V' ≤ Vbox := constraintSub_cons_le g_new _
      let incl' : (↥U' × ↥V') →ₗ[ZMod 2] (↥Ubox × ↥Vbox) :=
        { toFun := fun ab => (⟨ab.1.1, hU'_le ab.1.2⟩, ⟨ab.2.1, hV'_le ab.2.2⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Lstep : (↥U' × ↥V') →ₗ[ZMod 2] (↥U × ↥V) := Lbox.comp incl'
      have hℓ_zero : ∀ x : ↥U' × ↥V', ℓ (incl' x) = 0 := by
        rintro ⟨a, b⟩
        have hsplit : incl' (a, b) = LinearMap.inl (ZMod 2) ↥Ubox ↥Vbox ⟨a.1, hU'_le a.2⟩ +
            LinearMap.inr (ZMod 2) ↥Ubox ↥Vbox ⟨b.1, hV'_le b.2⟩ := by
          ext <;> simp [incl']
        rw [hsplit, map_add]
        have hf0 : ℓA ⟨a.1, hU'_le a.2⟩ = 0 := by
          have h1 := constraintSub_cons_eval a.2
          have hproj : Ubox.projectionOnto CA hCA a.1 = ⟨a.1, hU'_le a.2⟩ :=
            Submodule.projectionOnto_apply_left hCA ⟨a.1, hU'_le a.2⟩
          simpa [f_new, hproj] using h1
        have hg0 : ℓB ⟨b.1, hV'_le b.2⟩ = 0 := by
          have h1 := constraintSub_cons_eval b.2
          have hproj : Vbox.projectionOnto CB hCB b.1 = ⟨b.1, hV'_le b.2⟩ :=
            Submodule.projectionOnto_apply_left hCB ⟨b.1, hV'_le b.2⟩
          simpa [g_new, hproj] using h1
        change ℓA ⟨a.1, hU'_le a.2⟩ + ℓB ⟨b.1, hV'_le b.2⟩ = 0
        rw [hf0, hg0, add_zero]
      have : Fintype (↥U' × ↥V') := Fintype.ofFinite _
      refine ⟨↥U' × ↥V', inferInstance, inferInstance, inferInstance, 0, Lstep, ?_, ?_⟩
      · apply Submodule.mem_sup_left
        rcases hvAff with ⟨ℓv, cv, hvEq⟩
        refine ⟨c₀ • (ℓv.comp incl'), c₀ * cv, fun x => ?_⟩
        have hux : u (Lstep x) = c₀ := by
          have h1 := huEq (incl' x)
          rw [hℓ_zero x, zero_add] at h1
          simpa [pullAff, Lstep] using h1
        have hvx : v (Lstep x) = ℓv (incl' x) + cv := by
          simpa [pullAff, Lstep] using hvEq (incl' x)
        simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, Pi.mul_apply, hux, hvx,
          LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        ring
      · have hcomp_step : (boxPowMap U V aPow bPow).comp Lstep = boxPowMap U' V' aPow' bPow' := by
          apply LinearMap.ext; rintro ⟨a, b⟩
          have hx := LinearMap.congr_fun hcomp_box (incl' (a, b))
          simpa [Lstep, incl', boxPowMap] using hx
        let q' : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun (↥U' × ↥V') :=
          (pullAff 0 (boxPowMap U' V' aPow' bPow')).comp (mulQuad na nb)
        have hA'_eq : (affineSubspace (↥U' × ↥V')) ⊔ A_cur.map (pullAff 0 Lstep) =
            (affineSubspace (↥U' × ↥V')) ⊔ LinearMap.range q' := by
          have hq'_eq : (pullAff 0 Lstep).comp q = q' := by
            apply LinearMap.ext; intro m; funext x
            have hx := LinearMap.congr_fun hcomp_step x
            simp only [LinearMap.comp_apply, pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add,
              q, q'] at hx ⊢
            rw [hx]
          apply le_antisymm
          · apply sup_le le_sup_left
            rintro _ ⟨f, hf, rfl⟩
            rcases Submodule.mem_sup.mp hf with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
            rw [map_add]
            refine Submodule.add_mem_sup (pullAff_mem_affine 0 Lstep haff) ?_
            refine ⟨m, ?_⟩
            exact (LinearMap.congr_fun hq'_eq m).symm
          · apply sup_le le_sup_left
            rintro _ ⟨m, rfl⟩
            refine Submodule.mem_sup_right ⟨q m, Submodule.mem_sup_right ⟨m, rfl⟩, ?_⟩
            exact LinearMap.congr_fun hq'_eq m
        rw [hA'_eq]
        have hpa' : 2 * aPow' ≤ dA + daStep := by dsimp [aPow', daStep]; cases side <;> simp <;> omega
        have hpb' : 2 * bPow' ≤ dB + dbStep := by dsimp [bPow', dbStep]; cases side <;> simp <;> omega
        have hlenA' : consA'.length = consA.length + 1 := by simp [consA', shiftCons]
        have hlenB' : consB'.length = consB.length + 1 := by simp [consB', shiftCons]
        have hcostA' : consCost consA' = 1 + consCost consA + daStep * consA.length := by
          change (0 + 1) + consCost (shiftCons daStep consA) = 1 + consCost consA + daStep * consA.length
          rw [consCost_shiftCons]; omega
        have hcostB' : consCost consB' = 1 + consCost consB + dbStep * consB.length := by
          change (0 + 1) + consCost (shiftCons dbStep consB) = 1 + consCost consB + dbStep * consB.length
          rw [consCost_shiftCons]; omega
        have hremA' : remCostA rest baseA lamA (dA + daStep) consA'.length (consCost consA') < na := by
          rw [hlenA', hcostA']; exact hcostA
        have hremB' : remCostB rest baseA lamA (dB + dbStep) consB'.length (consCost consB') < nb := by
          rw [hlenB', hcostB']; exact hcostB
        exact ih aPow' bPow' (dA + daStep) (dB + dbStep) consA' consB' hpa' hpb' hremA' hremB'

/-- **Schedule-Parameterized `SlackClosed` for `polyMulF2 na nb`:**
If `remCostA sched baseA lamA 0 0 0 < na` and `remCostB sched baseA lamA 0 0 0 < nb`,
then `SlackClosed (sched.length + 1) (ambientSubspace (polyMulF2 na nb))`. -/
theorem polyMulF2_slackClosed_of_schedule {na nb : ℕ}
    (sched : List Bool) (baseA lamA : Bool)
    (hA : remCostA sched baseA lamA 0 0 0 < na)
    (hB : remCostB sched baseA lamA 0 0 0 < nb) :
    SlackClosed (sched.length + 1) (ambientSubspace (polyMulF2 na nb)) := by
  have hna : 1 ≤ na := by omega
  have hnb : 1 ≤ nb := by omega
  let U0 := constraintSub na 0 []
  let V0 := constraintSub nb 0 []
  have hU0_top : U0 = ⊤ := by
    rw [eq_top_iff]; intro a _; refine ⟨fun i hi => absurd i.isLt (by omega), by simp⟩
  have hV0_top : V0 = ⊤ := by
    rw [eq_top_iff]; intro b _; refine ⟨fun i hi => absurd i.isLt (by omega), by simp⟩
  let e : (↥U0 × ↥V0) ≃ₗ[ZMod 2] (Fin (na + nb) → ZMod 2) :=
    { toFun := fun ab => (splitPairEquiv na nb).symm (ab.1.1, ab.2.1)
      invFun := fun x =>
        (⟨(splitPairEquiv na nb x).1, hU0_top.symm ▸ Submodule.mem_top⟩,
         ⟨(splitPairEquiv na nb x).2, hV0_top.symm ▸ Submodule.mem_top⟩)
      left_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => map_add (splitPairEquiv na nb).symm (x.1.1, x.2.1) (y.1.1, y.2.1)
      map_smul' := fun r x => map_smul (splitPairEquiv na nb).symm r (x.1.1, x.2.1) }
  have hSlack0 := polyMulF2_slackClosed_aux hna hnb sched baseA lamA 0 0 0 0 [] []
    le_rfl le_rfl (by simpa [consCost] using hA) (by simpa [consCost] using hB)
  let q0 : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun (↥U0 × ↥V0) :=
    (pullAff 0 (boxPowMap U0 V0 0 0)).comp (mulQuad na nb)
  have hmap_eq : (ambientSubspace (polyMulF2 na nb)).map (pullAff 0 e.toLinearMap) =
      (affineSubspace (↥U0 × ↥V0)) ⊔ LinearMap.range q0 := by
    have hcoord : ∀ k : Fin (na + nb - 1),
        pullAff 0 e.toLinearMap
          (fun x : Fin (na + nb) → ZMod 2 => boolToZ2 (polyMulF2 na nb (fun i => z2ToBool (x i)) k)) =
          q0 (Pi.single k 1) := by
      intro k; funext ⟨a, b⟩
      simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe,
        q0, LinearMap.comp_apply, boxPowMap, mulXX1VecPow, LinearMap.id_apply, mulQuad, mulInner]
      rw [polyMulF2_eq_mulQuad_coord]
      have he : splitPairEquiv na nb (e (a, b)) = (a.1, b.1) := by
        simp [e]
      rw [he]
      symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      rcases Submodule.mem_sup.mp hf with ⟨aff, haff, g, hg, rfl⟩
      clear hf
      rw [map_add]
      refine Submodule.add_mem_sup (pullAff_mem_affine 0 e.toLinearMap haff) ?_
      induction hg using Submodule.span_induction with
      | mem g' hg' =>
          rcases hg' with ⟨k, rfl⟩
          exact ⟨Pi.single k 1, (hcoord k).symm⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add g₁ g₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
      | smul r g₁ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
    · apply sup_le
      · rintro f ⟨ℓ, c, hf⟩
        refine ⟨fun y => ℓ (e.symm y) + c,
          Submodule.mem_sup_left ⟨ℓ.comp e.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
        funext x; simp [pullAff, hf x]
      · rintro _ ⟨m, rfl⟩
        have hm : m = ∑ k : Fin (na + nb - 1), m k • Pi.single k (1 : ZMod 2) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hm, map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_smul, ← hcoord k, ← map_smul]
        exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)))
  have : Fintype (↥U0 × ↥V0) := Fintype.ofFinite _
  refine slackClosed_of_linearEquiv e ?_
  rw [hmap_eq]
  exact hSlack0

/-- **Unconditional Schedule-Parameterized Multiplicative Complexity Lower Bound for `Mul_{na, nb}`.** -/
theorem mc_polyMulF2_ge_of_schedule {na nb : ℕ}
    (sched : List Bool) (baseA lamA : Bool)
    (hA : remCostA sched baseA lamA 0 0 0 < na)
    (hB : remCostB sched baseA lamA 0 0 0 < nb)
    (C : MCCircuit (na + nb) (na + nb - 1)) (hC : C.computes (polyMulF2 na nb)) :
    na + nb + sched.length + 1 ≤ C.mcSize := by
  have hna : 1 ≤ na := by omega
  have hnb : 1 ≤ nb := by omega
  have hSlack := polyMulF2_slackClosed_of_schedule sched baseA lamA hA hB
  have hdim := ambientSubspace_polyMulF2_finrank hna hnb
  have hmc := mc_ge_of_slackClosed hSlack (le_of_eq hdim.symm) C hC
  omega

/-! ### 4.4 Explicit Closed-Form `Ω(√n)` Theorems & Concrete `N_0(k)` Corollaries -/

lemma remCostA_replicate_true (j d len cost : ℕ) :
    remCostA (List.replicate j true) true false d len cost =
      d + cost + j ^ 2 + (6 + 2 * len) * j + 4 * len + 4 := by
  induction j generalizing d len cost with
  | zero => simp [remCostA]; ring
  | succ j ih =>
      simp only [List.replicate_succ, remCostA, ↓reduceIte]
      rw [ih]
      ring

lemma two_mul_remCostB_replicate_true (j d len cost : ℕ) :
    2 * remCostB (List.replicate j true) true false d len cost =
      2 * d + 2 * cost + j ^ 2 + (17 + 2 * len) * j + 14 * len + 14 := by
  induction j generalizing d len cost with
  | zero => simp [remCostB]; ring
  | succ j ih =>
      simp only [List.replicate_succ, remCostB, ↓reduceIte]
      rw [ih]
      ring

/-- **Theorem 62.4a (Balanced Unconditional `MC(Mul_n) ≥ 2n + Ω(√n)` — Exact Closed Form):**
For ALL `j, n : ℕ`, if `j^2 + 6*j + 5 ≤ n` and `(j^2 + 17*j) / 2 + 8 ≤ n`, then EVERY
unrestricted non-bilinear `AND/XOR/1` circuit computing `Mul_n` requires at least
**`2 * n + j + 1`** `AND` gates! -/
theorem mc_polyMulF2Sym_balanced_sqrt {j n : ℕ}
    (hA : j ^ 2 + 6 * j + 5 ≤ n) (hB : (j ^ 2 + 17 * j) / 2 + 8 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + j + 1 ≤ C.mcSize := by
  have hremA : remCostA (List.replicate j true) true false 0 0 0 < n := by
    rw [remCostA_replicate_true]; omega
  have hremB : remCostB (List.replicate j true) true false 0 0 0 < n := by
    have h2 := two_mul_remCostB_replicate_true j 0 0 0
    have heven : Even (j ^ 2 + 17 * j) := by
      rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · refine ⟨2 * r ^ 2 + 17 * r, ?_⟩; ring
      · refine ⟨2 * r ^ 2 + 19 * r + 9, ?_⟩; ring
    rcases heven with ⟨q, hq⟩
    omega
  have hmc := mc_polyMulF2_ge_of_schedule (List.replicate j true) true false hremA hremB C hC
  simp only [List.length_replicate] at hmc
  omega

/-- Alternating schedule `[false, true]` repeated `m` times (length `2 * m`), achieving the leading
asymptotic slope `(2 / √3) · √n ≈ 1.1547 · √n` for this alternating schedule. -/
def altSched : ℕ → List Bool
  | 0 => []
  | m + 1 => false :: true :: altSched m

lemma altSched_length (m : ℕ) : (altSched m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altSched, ih]; omega

lemma remCostA_altSched (m d len cost : ℕ) :
    remCostA (altSched m) true false d len cost =
      d + cost + 3 * m ^ 2 + (3 * len + 12) * m + 4 * len + 4 := by
  induction m generalizing d len cost with
  | zero => simp [altSched, remCostA]; ring
  | succ m ih =>
      simp only [altSched, remCostA, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      ring

lemma remCostB_altSched (m d len cost : ℕ) :
    remCostB (altSched m) true false d len cost =
      d + cost + 3 * m ^ 2 + (3 * len + 17) * m + 7 * len + 7 := by
  induction m generalizing d len cost with
  | zero => simp [altSched, remCostB]; ring
  | succ m ih =>
      simp only [altSched, remCostB, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      ring

/-- **Theorem 62.4b (Alternating Unconditional `MC(Mul_n) ≥ 2n + (2/√3)·√n - O(1)`):**
For ALL `m, n : ℕ`, if `3 * m^2 + 17 * m + 8 ≤ n`, then EVERY unrestricted non-bilinear
`AND/XOR/1` circuit computing `Mul_n` requires at least **`2 * n + 2 * m + 1`** `AND` gates! -/
theorem mc_polyMulF2Sym_alternating_sqrt {m n : ℕ}
    (hn : 3 * m ^ 2 + 17 * m + 8 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 2 * m + 1 ≤ C.mcSize := by
  have hremA : remCostA (altSched m) true false 0 0 0 < n := by
    rw [remCostA_altSched]; omega
  have hremB : remCostB (altSched m) true false 0 0 0 < n := by
    rw [remCostB_altSched]; omega
  have hmc := mc_polyMulF2_ge_of_schedule (altSched m) true false hremA hremB C hC
  rw [altSched_length] at hmc
  omega

/-- Concrete sharpened `N_0(k)` thresholds (shattering Wave 37D's `N_0(2) = 259`, `N_0(3) = 2^{518}`, ...). -/
theorem mc_polyMulF2Sym_ge_2n_add_1 {n : ℕ} (hn : 8 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 1 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 0) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_2 {n : ℕ} (hn : 17 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 2 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 1) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_3 {n : ℕ} (hn : 27 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 3 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 2) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_4 {n : ℕ} (hn : 38 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 4 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 3) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_5 {n : ℕ} (hn : 50 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 5 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 4) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_6 {n : ℕ} (hn : 63 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 6 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 5) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_7 {n : ℕ} (hn : 77 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 7 ≤ C.mcSize :=
  mc_polyMulF2Sym_balanced_sqrt (j := 6) (by omega) (by omega) C hC

theorem mc_polyMulF2Sym_ge_2n_add_13 {n : ℕ} (hn : 218 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n + 13 ≤ C.mcSize :=
  mc_polyMulF2Sym_alternating_sqrt (m := 6) (by omega) C hC

/-! ## Section 5: Sharp Rectangular Hankel Rank-`≤ r` Subspace Theorem & Explicit Subspaces Complementary to Low-Rank Hankel Matrices (MRD Relative to the Hankel Space) -/

/-! ### 5.1 Rectangular Hankel & Toeplitz Matrices -/

/-- Rectangular `p × q` Hankel matrix `H_{p, q}(m)_{i, j} = m_{i + j}` over an arbitrary ring `F`. -/
def hankelMat (p q : ℕ) {F : Type*} (m : Fin (p + q - 1) → F) : Matrix (Fin p) (Fin q) F :=
  fun i j => m ⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩

/-- Rectangular `p × q` Toeplitz matrix `T_{p, q}(m)_{i, j} = m_{(p - 1 - i) + j}` over `F`. -/
def toeplitzMat (p q : ℕ) {F : Type*} (m : Fin (p + q - 1) → F) : Matrix (Fin p) (Fin q) F :=
  fun i j => m ⟨p - 1 - i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩

lemma toeplitzMat_rank_eq_hankelMat_rank (p q : ℕ) {F : Type*} [Field F]
    (m : Fin (p + q - 1) → F) :
    Matrix.rank (toeplitzMat p q m) = Matrix.rank (hankelMat p q m) := by
  let revLin : (Fin p → F) ≃ₗ[F] (Fin p → F) :=
    { toFun := fun v i => v (Fin.rev i)
      invFun := fun v i => v (Fin.rev i)
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : (toeplitzMat p q m).mulVecLin = revLin.toLinearMap.comp (hankelMat p q m).mulVecLin := by
    apply LinearMap.ext; intro x; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply,
      revLin, LinearMap.coe_mk, AddHom.coe_mk, toeplitzMat, hankelMat]
    apply Finset.sum_congr rfl; intro j _
    congr 2; apply Fin.ext; simp [Fin.val_rev]; omega
  unfold Matrix.rank
  rw [hcomp, LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq revLin _

/-- Field-general basis-free transpose rank bound: `finrank (range H) ≤ finrank (range H.flip)`. -/
lemma finrank_range_flip_le_field {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : U →ₗ[F] (V →ₗ[F] F)) :
    Module.finrank F (LinearMap.range H) ≤ Module.finrank F (LinearMap.range H.flip) := by
  let K := LinearMap.ker H.flip
  let ev : (V →ₗ[F] F) →ₗ[F] (K →ₗ[F] F) :=
    { toFun := fun φ => φ.comp K.subtype
      map_add' := fun _ _ => by apply LinearMap.ext; intro x; rfl
      map_smul' := fun _ _ => by apply LinearMap.ext; intro x; rfl }
  have hle : LinearMap.range H ≤ LinearMap.ker ev := by
    rintro _ ⟨u, rfl⟩
    apply LinearMap.ext; rintro ⟨v, hv⟩
    exact LinearMap.congr_fun hv u
  have hsurj : Function.Surjective ev := by
    intro φ
    rcases Submodule.exists_isCompl K with ⟨C, hC⟩
    refine ⟨φ.comp (K.projectionOnto C hC), ?_⟩
    apply LinearMap.ext; rintro ⟨v, hv⟩
    change φ (K.projectionOnto C hC v) = φ ⟨v, hv⟩
    congr 1; exact Submodule.projectionOnto_apply_left hC ⟨v, hv⟩
  have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn_ev
  have hd1 : Module.finrank F (V →ₗ[F] F) = Module.finrank F V := Subspace.dual_finrank_eq
  have hd2 : Module.finrank F (K →ₗ[F] F) = Module.finrank F K := Subspace.dual_finrank_eq
  have hrn_Ht := LinearMap.finrank_range_add_finrank_ker H.flip
  change Module.finrank F (LinearMap.range H.flip) + Module.finrank F K = Module.finrank F V at hrn_Ht
  have hmono := Submodule.finrank_mono hle
  omega

/-! ### 5.2 Explicit Rank-Distance Subspaces Relative to the Hankel Space from Degree-`(p + q - 1 - r)` Simple Field Extensions -/

/-- **General High-Rank Hankel Subspace Construction (MRD Relative to the Ambient Hankel Space):**
Given any field `F`, rectangular dimensions `p, q ≥ 1`, `r < min(p, q)`, and any degree-`d`
(`d = p + q - 1 - r`) extension field `K / F` with an element `θ : K` whose first `d` powers
`1, θ, ..., θ^{d-1}` are `F`-linearly independent, there exists an injective `F`-linear map
`Φ : K →ₗ[F] (Fin (p + q - 1) → F)` (an explicit `d`-dimensional subspace of the `(p + q - 1)`-dim
ambient Hankel space, distinct from full `p × q` matrix MRD codes) such that every nonzero
codeword `Φ α` (`α ≠ 0`) has `Matrix.rank (hankelMat p q (Φ α)) ≥ r + 1`. -/
theorem mrd_hankel_code_of_simple_extension
    {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (hrq : r < q)
    (θ : K) (hfin : Module.finrank F K = p + q - 1 - r)
    (hli : LinearIndependent F (fun i : Fin (p + q - 1 - r) => θ ^ i.1)) :
    ∃ Φ : K →ₗ[F] (Fin (p + q - 1) → F),
      Function.Injective Φ ∧
      ∀ α : K, α ≠ 0 → r + 1 ≤ Matrix.rank (hankelMat p q (Φ α)) := by
  let d := p + q - 1 - r
  have hd_pos : 1 ≤ d := by omega
  have hpd : p ≤ d := by omega
  have hqd : q ≤ d := by omega
  have hd_le : d ≤ p + q - 1 := by omega
  have hspan : ⊤ ≤ Submodule.span F (Set.range fun i : Fin d => θ ^ i.1) := by
    have htop : Submodule.span F (Set.range fun i : Fin d => θ ^ i.1) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfin])
    rw [htop]
  let b : Module.Basis (Fin d) F K := Module.Basis.mk hli hspan
  let lam : K →ₗ[F] F := b.coord ⟨0, by omega⟩
  have hlam1 : lam 1 = 1 := by
    have h0 : b ⟨0, by omega⟩ = (1 : K) := by simp [b]
    rw [← h0]
    simp [lam]
  let Φ : K →ₗ[F] (Fin (p + q - 1) → F) :=
    { toFun := fun α k => lam (α * θ ^ k.1)
      map_add' := fun α β => by ext k; simp [add_mul, map_add]
      map_smul' := fun c α => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_mul_assoc, map_smul] }
  refine ⟨Φ, ?_, ?_⟩
  · -- Injectivity of `Φ`:
    rw [injective_iff_map_eq_zero]
    intro α hα
    by_contra hne
    have hall : ∀ y : K, lam (α * y) = 0 := by
      intro y
      have hy : y ∈ Submodule.span F (Set.range fun i : Fin d => θ ^ i.1) := hspan Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem z hz =>
          rcases hz with ⟨i, rfl⟩
          have h := congrFun hα ⟨i.1, by omega⟩
          exact h
      | zero => simp
      | add y₁ y₂ _ _ ih1 ih2 => rw [mul_add, map_add, ih1, ih2, add_zero]
      | smul c y₁ _ ih => rw [mul_smul_comm, map_smul, ih, smul_zero]
    have h1 := hall α⁻¹
    rw [mul_inv_cancel₀ hne, hlam1] at h1
    exact one_ne_zero h1
  · -- Minimum Hankel rank `≥ r + 1` for all `α ≠ 0`:
    intro α hα
    let T : K →ₗ[F] (Fin p → F) :=
      { toFun := fun w i => lam (θ ^ i.1 * w)
        map_add' := fun w₁ w₂ => by ext i; simp [mul_add, map_add]
        map_smul' := fun c w => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul_comm, map_smul] }
    let BT : (Fin p → F) →ₗ[F] (K →ₗ[F] F) :=
      { toFun := fun c =>
          { toFun := fun w => ∑ i : Fin p, c i * T w i
            map_add' := fun w₁ w₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
            map_smul' := fun s w => by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _; ring }
        map_add' := fun c₁ c₂ => by
          apply LinearMap.ext; intro w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
            Finset.sum_add_distrib]
        map_smul' := fun s c => by
          apply LinearMap.ext; intro w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    have hBT_eval : ∀ (c : Fin p → F) (w : K), BT c w = lam ((∑ i : Fin p, c i • θ ^ i.1) * w) := by
      intro c w
      simp only [BT, T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, map_sum, smul_mul_assoc,
        map_smul, smul_eq_mul]
    have hBT_inj : Function.Injective BT := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let u : K := ∑ i : Fin p, c i • θ ^ i.1
      have hu0 : u = 0 := by
        by_contra hune
        have h1 := LinearMap.congr_fun hc u⁻¹
        rw [hBT_eval, mul_inv_cancel₀ hune, hlam1] at h1
        exact one_ne_zero h1
      let c' : Fin d → F := fun j => if h : j.1 < p then c ⟨j.1, h⟩ else 0
      have hsum' : ∑ j : Fin d, c' j • θ ^ j.1 = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 < p)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.1 < p), c' j • θ ^ j.1 = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [c', hj]
        rw [hzero, add_zero]
        have hEq : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < p), c' j • θ ^ j.1 =
            ∑ i : Fin p, c i • θ ^ i.1 := by
          refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.1, by omega⟩, by simp [i.isLt], rfl⟩)
            (fun j hj => by simp [c', (Finset.mem_filter.mp hj).2])
        rw [hEq]; exact hu0
      have hc'0 := Fintype.linearIndependent_iff.mp hli c' hsum'
      ext i
      have hi := hc'0 ⟨i.1, by omega⟩
      simpa [c', i.isLt] using hi
    -- Actually prove `hBT_inj` cleanly with `Finset.sum_eq_sum_of_ne_zero` / `Finset.sum_filter`!
    have hker_T_BT : LinearMap.ker T = LinearMap.ker BT.flip := by
      ext w
      simp only [LinearMap.mem_ker]
      constructor
      · intro hw; apply LinearMap.ext; intro c
        change ∑ i : Fin p, c i * T w i = 0
        simp [hw]
      · intro hw; ext i
        have hi := LinearMap.congr_fun hw (Pi.single i 1)
        change ∑ j : Fin p, ((Pi.single i (1 : F) : Fin p → F) j) * T w j = 0 at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa using hi
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hBT_rk : p ≤ Module.finrank F (LinearMap.range BT.flip) := by
      have h1 := finrank_range_flip_le_field BT
      have h2 := LinearMap.finrank_range_add_finrank_ker BT
      rw [LinearMap.ker_eq_bot.mpr hBT_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h2
      omega
    have hkerT_le : Module.finrank F (LinearMap.ker T) ≤ q - 1 - r := by
      have hrn1 := LinearMap.finrank_range_add_finrank_ker BT.flip
      rw [← hker_T_BT, hfin] at hrn1
      omega
    -- Map `ker (hankelMat p q (Φ α)).mulVecLin` injectively into `ker T` via `Ψ`!
    let Ψ : (Fin q → F) →ₗ[F] K :=
      { toFun := fun x => α * ∑ j : Fin q, x j • θ ^ j.1
        map_add' := fun x₁ x₂ => by simp [add_smul, Finset.sum_add_distrib, mul_add]
        map_smul' := fun s x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
            mul_smul_comm] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hsum0 : ∑ j : Fin q, x j • θ ^ j.1 = 0 := by
        change α * ∑ j : Fin q, x j • θ ^ j.1 = 0 at hx
        exact (mul_eq_zero.mp hx).resolve_left hα
      let x' : Fin d → F := fun k => if h : k.1 < q then x ⟨k.1, h⟩ else 0
      have hsum' : ∑ k : Fin d, x' k • θ ^ k.1 = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k.1 < q)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.1 < q), x' k • θ ^ k.1 = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [x', hk]
        rw [hzero, add_zero]
        have hEq : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.1 < q), x' k • θ ^ k.1 =
            ∑ j : Fin q, x j • θ ^ j.1 := by
          refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], rfl⟩)
            (fun k hk => by simp [x', (Finset.mem_filter.mp hk).2])
        rw [hEq, hsum0]
      have hx'0 := Fintype.linearIndependent_iff.mp hli x' hsum'
      ext j
      have hj := hx'0 ⟨j.1, by omega⟩
      simpa [x', j.isLt] using hj
    have hmap_le : (LinearMap.ker (hankelMat p q (Φ α)).mulVecLin).map Ψ ≤ LinearMap.ker T := by
      rintro _ ⟨x, hx, rfl⟩
      change x ∈ LinearMap.ker (hankelMat p q (Φ α)).mulVecLin at hx
      rw [LinearMap.mem_ker] at hx ⊢
      ext i
      have hxi := congrFun hx i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMat, Φ,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hxi
      simp only [T, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, map_sum, Finset.sum_apply,
        Pi.zero_apply]
      rw [← hxi]
      apply Finset.sum_congr rfl; intro j _
      have hmul : θ ^ i.1 * (α * (x j • θ ^ j.1)) = x j • (α * θ ^ (i.1 + j.1)) := by
        rw [mul_smul_comm, mul_smul_comm, pow_add]; ring_nf
      rw [hmul, map_smul, smul_eq_mul, mul_comm]
    have hkerH_le : Module.finrank F (LinearMap.ker (hankelMat p q (Φ α)).mulVecLin) ≤ q - 1 - r := by
      have h1 : Module.finrank F ((LinearMap.ker (hankelMat p q (Φ α)).mulVecLin).map Ψ) =
          Module.finrank F (LinearMap.ker (hankelMat p q (Φ α)).mulVecLin) :=
        (Submodule.equivMapOfInjective Ψ hΨ_inj _).symm.finrank_eq
      have h2 := Submodule.finrank_mono hmap_le
      omega
    have hrnH := LinearMap.finrank_range_add_finrank_ker (hankelMat p q (Φ α)).mulVecLin
    rw [Module.finrank_fin_fun] at hrnH
    unfold Matrix.rank
    omega

/-! ### 5.3 Galois Field Primitive-Element Instantiation & Sharp Rectangular Hankel Subspace Theorem -/

/-- Over ANY prime field `ZMod p_char` (in particular `𝔽₂ = ZMod 2`) and ANY `d ≥ 1`,
`GaloisField p_char d` supplies a degree-`d` extension with a primitive generator `θ` whose
first `d` powers `1, θ, ..., θ^{d-1}` are linearly independent over `ZMod p_char`. -/
lemma galoisField_simple_extension (p_char d : ℕ) [Fact p_char.Prime] (hd : 1 ≤ d) :
    ∃ θ : GaloisField p_char d,
      Module.finrank (ZMod p_char) (GaloisField p_char d) = d ∧
      LinearIndependent (ZMod p_char) (fun i : Fin d => θ ^ i.1) := by
  have : Fintype (GaloisField p_char d) := Fintype.ofFinite (GaloisField p_char d)
  have hcard : Fintype.card (GaloisField p_char d) = p_char ^ d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p_char d (by omega)
  have hfin : Module.finrank (ZMod p_char) (GaloisField p_char d) = d := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod p_char) (V := GaloisField p_char d)
    rw [hcard, ZMod.card p_char] at hpow
    exact (Nat.pow_right_injective (Fact.out : p_char.Prime).two_le hpow).symm
  rcases IsCyclic.exists_generator (α := (GaloisField p_char d)ˣ) with ⟨g, hg⟩
  let θ : GaloisField p_char d := g.1
  refine ⟨θ, hfin, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hex : ∃ i : Fin d, c i ≠ 0 := by
    by_contra h; push Not at h; exact hne (fun i => h i)
  let S_nz : Finset (Fin d) := Finset.univ.filter (fun i => c i ≠ 0)
  have hS_ne : S_nz.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m₀ : Fin d := S_nz.max' hS_ne
  have hm₀_ne : c m₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
  have hm₀_max : ∀ i : Fin d, m₀ < i → c i = 0 := by
    intro i hi
    by_contra hci
    have hmem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    exact absurd (Finset.le_max' S_nz i hmem) (not_le_of_gt hi)
  -- Express `θ ^ m₀.1` as a `ZMod p_char`-linear combination of `θ ^ i` (`i < m₀.1`)!
  let W : Submodule (ZMod p_char) (GaloisField p_char d) :=
    Submodule.span (ZMod p_char) (Set.range fun i : Fin m₀.1 => θ ^ i.1)
  have hθm₀_mem : θ ^ m₀.1 ∈ W := by
    have hsplit : ∑ i : Fin d, c i • θ ^ i.1 =
        c m₀ • θ ^ m₀.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin d => i < m₀), c i • θ ^ i.1 := by
      have hsub : ∑ i : Fin d, c i • θ ^ i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ m₀), c i • θ ^ i.1 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hni => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hni
        rw [hm₀_max i hni, zero_smul]
      rw [hsub]
      have hfilt : Finset.univ.filter (fun i : Fin d => i ≤ m₀) =
          insert m₀ (Finset.univ.filter (fun i : Fin d => i < m₀)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hfilt, Finset.sum_insert (by simp)]
    rw [hsplit] at hc
    have hpow_eq : θ ^ m₀.1 =
        (-(c m₀)⁻¹) • ∑ i ∈ Finset.univ.filter (fun i : Fin d => i < m₀), c i • θ ^ i.1 := by
      have h1 : c m₀ • θ ^ m₀.1 =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin d => i < m₀), c i • θ ^ i.1) :=
        eq_neg_of_add_eq_zero_left hc
      calc θ ^ m₀.1
          = (c m₀)⁻¹ • (c m₀ • θ ^ m₀.1) := by rw [smul_smul, inv_mul_cancel₀ hm₀_ne, one_smul]
        _ = (c m₀)⁻¹ • (-(∑ i ∈ Finset.univ.filter (fun i : Fin d => i < m₀), c i • θ ^ i.1)) := by
            rw [h1]
        _ = (-(c m₀)⁻¹) • ∑ i ∈ Finset.univ.filter (fun i : Fin d => i < m₀), c i • θ ^ i.1 := by
            rw [smul_neg, neg_smul]
    rw [hpow_eq]
    refine Submodule.smul_mem W _ (Submodule.sum_mem W fun i hi => ?_)
    have hlt : i.1 < m₀.1 := (Finset.mem_filter.mp hi).2
    exact Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨i.1, hlt⟩, rfl⟩)
  -- `W` is closed under multiplication by `θ`!
  have hW_mul : ∀ x ∈ W, θ * x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        rw [← pow_succ']
        by_cases hlt : i.1 + 1 < m₀.1
        · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt⟩, rfl⟩
        · have hEq : i.1 + 1 = m₀.1 := by omega
          rw [hEq]; exact hθm₀_mem
    | zero => rw [mul_zero]; exact Submodule.zero_mem W
    | add x₁ x₂ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem W ih1 ih2
    | smul r x₁ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem W r ih
  -- `m₀.1 ≥ 1` (since `m₀.1 = 0` gives `1 ∈ ⊥`, impossible!)
  have hm₀_pos : 1 ≤ m₀.1 := by
    by_contra h0
    have hm0 : m₀.1 = 0 := by omega
    have hWbot : W = ⊥ := by
      rw [eq_bot_iff]; rw [Submodule.span_le]
      rintro _ ⟨i, _⟩; exact absurd i.isLt (by omega)
    rw [hm0, pow_zero, hWbot, Submodule.mem_bot] at hθm₀_mem
    exact one_ne_zero hθm₀_mem
  have hθ_pow_mem : ∀ k : ℕ, θ ^ k ∈ W := by
    intro k
    induction k with
    | zero => exact Submodule.subset_span ⟨⟨0, hm₀_pos⟩, rfl⟩
    | succ k ih => rw [pow_succ']; exact hW_mul _ ih
  -- Since `g` generates `Kˣ`, EVERY `x : GaloisField p_char d` lies in `W`!
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Submodule.zero_mem W
    · rcases Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx)) with ⟨n, hn⟩
      have hord : 0 < orderOf g := orderOf_pos g
      have hinv : g ^ (orderOf g - 1) = g⁻¹ := by
        apply mul_left_cancel (a := g)
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one, mul_inv_cancel]
      have hex_nat : ∃ r : ℕ, g ^ r = g ^ n := by
        cases n with
        | ofNat k => exact ⟨k, by simp⟩
        | negSucc k =>
            refine ⟨(k + 1) * (orderOf g - 1), ?_⟩
            rw [mul_comm, pow_mul, hinv, inv_pow, zpow_negSucc]
      rcases hex_nat with ⟨r, hg_eq⟩
      have hx_eq : x = θ ^ r := by
        have h1 : (Units.mk0 x hx : GaloisField p_char d) = ((g ^ r : (GaloisField p_char d)ˣ) : GaloisField p_char d) := by
          rw [hg_eq, hn]
        simpa [θ] using h1
      rw [hx_eq]
      exact hθ_pow_mem r
  have hdim_le : Module.finrank (ZMod p_char) W ≤ m₀.1 := by
    let genMap : (Fin m₀.1 → ZMod p_char) →ₗ[ZMod p_char] GaloisField p_char d :=
      { toFun := fun v => ∑ i : Fin m₀.1, v i • θ ^ i.1
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hW_le : W ≤ LinearMap.range genMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      change ∑ j : Fin m₀.1, (Pi.single i (1 : ZMod p_char) : Fin m₀.1 → ZMod p_char) j • θ ^ j.1 = θ ^ i.1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1 := Submodule.finrank_mono hW_le
    have h2 : Module.finrank (ZMod p_char) (LinearMap.range genMap) ≤ m₀.1 := by
      simpa using LinearMap.finrank_range_le genMap
    exact le_trans h1 h2
  rw [hW_top, finrank_top, hfin] at hdim_le
  exact absurd hdim_le (not_le_of_gt m₀.isLt)

/-- **Theorem 62.5a (Sharp Rectangular Hankel Rank-`≤ r` Subspace Theorem over Prime Fields `𝔽_p`, incl. `𝔽₂`):**
For ANY prime `p_char` (in particular `ZMod 2`), ANY `1 ≤ p, q`, ANY `r < min(p, q)`, and ANY
linear subspace `V ≤ (Fin (p + q - 1) → ZMod p_char)` of Hankel matrices of rank `≤ r`:
**`Module.finrank (ZMod p_char) V ≤ r`**!! -/
theorem hankel_rank_le_subspace_finrank_le
    {p_char p q r : ℕ} [Fact p_char.Prime] (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (hrq : r < q)
    (V : Submodule (ZMod p_char) (Fin (p + q - 1) → ZMod p_char))
    (hV : ∀ m ∈ V, Matrix.rank (hankelMat p q m) ≤ r) :
    Module.finrank (ZMod p_char) V ≤ r := by
  let d := p + q - 1 - r
  rcases galoisField_simple_extension p_char d (by omega) with ⟨θ, hfin, hli⟩
  rcases mrd_hankel_code_of_simple_extension hp hq hrp hrq θ hfin hli with ⟨Φ, hΦ_inj, hΦ_rk⟩
  have hdisj : V ⊓ LinearMap.range Φ = ⊥ := by
    rw [eq_bot_iff]
    rintro m ⟨hmV, ⟨α, rfl⟩⟩
    by_cases hα : α = 0
    · simp [hα]
    · have hrk1 := hV (Φ α) hmV
      have hrk2 := hΦ_rk α hα
      omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.range Φ)
  rw [hdisj, finrank_bot, add_zero] at hsup
  have hΦ_dim : Module.finrank (ZMod p_char) (LinearMap.range Φ) = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.ker_eq_bot.mpr hΦ_inj, finrank_bot, add_zero, hfin] at hrn
    exact hrn
  have hle : Module.finrank (ZMod p_char) ↥(V ⊔ LinearMap.range Φ) ≤ p + q - 1 := by
    simpa using Submodule.finrank_le (V ⊔ LinearMap.range Φ)
  omega

/-- **Theorem 62.5b (Sharpness of `dim V ≤ r`):**
Over ANY field `F` and for ALL `1 ≤ p, q`, `r < min(p, q)`, there exists a subspace
`V ≤ (Fin (p + q - 1) → F)` with **`Module.finrank F V = r`** such that every `m ∈ V` has
`Matrix.rank (hankelMat p q m) ≤ r`. -/
theorem hankel_rank_le_subspace_sharp {F : Type*} [Field F]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (_hrq : r < q) :
    ∃ V : Submodule F (Fin (p + q - 1) → F),
      Module.finrank F V = r ∧ ∀ m ∈ V, Matrix.rank (hankelMat p q m) ≤ r := by
  let V : Submodule F (Fin (p + q - 1) → F) :=
    { carrier := { m | ∀ k : Fin (p + q - 1), r ≤ k.1 → m k = 0 }
      add_mem' := fun {a b} ha hb k hk => by simp [ha k hk, hb k hk]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {a} ha k hk => by simp [ha k hk] }
  refine ⟨V, ?_, ?_⟩
  · let e : (Fin r → F) ≃ₗ[F] ↥V :=
      { toFun := fun v =>
          ⟨fun k => if h : k.1 < r then v ⟨k.1, h⟩ else 0,
           fun k hk => by simp [show ¬ k.1 < r by omega]⟩
        invFun := fun m i => m.1 ⟨i.1, by omega⟩
        left_inv := fun v => by ext i; simp [i.isLt]
        right_inv := fun ⟨m, hm⟩ => by
          apply Subtype.ext; ext k
          dsimp only
          split_ifs with hlt
          · rfl
          · exact (hm k (by omega)).symm
        map_add' := fun u v => by
          apply Subtype.ext; ext k
          change (if h : k.1 < r then (u + v) ⟨k.1, h⟩ else 0) =
            (if h : k.1 < r then u ⟨k.1, h⟩ else 0) + (if h : k.1 < r then v ⟨k.1, h⟩ else 0)
          split_ifs with hlt <;> simp
        map_smul' := fun c u => by
          apply Subtype.ext; ext k
          change (if h : k.1 < r then (c • u) ⟨k.1, h⟩ else 0) =
            c * (if h : k.1 < r then u ⟨k.1, h⟩ else 0)
          split_ifs with hlt <;> simp }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  · intro m hm
    let W : Submodule F (Fin p → F) :=
      { carrier := { v | ∀ i : Fin p, r ≤ i.1 → v i = 0 }
        add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c {a} ha i hi => by simp [ha i hi] }
    have hrange_le : LinearMap.range (hankelMat p q m).mulVecLin ≤ W := by
      rintro _ ⟨x, rfl⟩ i hi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMat]
      apply Finset.sum_eq_zero; intro j _
      have h0 : m ⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ = 0 :=
        hm ⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ (by dsimp; omega)
      rw [h0, zero_mul]
    have hW_dim : Module.finrank F W = r := by
      let eW : (Fin r → F) ≃ₗ[F] ↥W :=
        { toFun := fun v =>
            ⟨fun i => if h : i.1 < r then v ⟨i.1, h⟩ else 0,
             fun i hi => by simp [show ¬ i.1 < r by omega]⟩
          invFun := fun w i => w.1 ⟨i.1, by omega⟩
          left_inv := fun v => by ext i; simp [i.isLt]
          right_inv := fun ⟨w, hw⟩ => by
            apply Subtype.ext; ext i; dsimp only
            split_ifs with hlt
            · rfl
            · exact (hw i (by omega)).symm
          map_add' := fun u v => by
            apply Subtype.ext; ext i
            change (if h : i.1 < r then (u + v) ⟨i.1, h⟩ else 0) =
              (if h : i.1 < r then u ⟨i.1, h⟩ else 0) + (if h : i.1 < r then v ⟨i.1, h⟩ else 0)
            split_ifs with hlt <;> simp
          map_smul' := fun c u => by
            apply Subtype.ext; ext i
            change (if h : i.1 < r then (c • u) ⟨i.1, h⟩ else 0) =
              c * (if h : i.1 < r then u ⟨i.1, h⟩ else 0)
            split_ifs with hlt <;> simp }
      rw [← LinearEquiv.finrank_eq eW, Module.finrank_fin_fun]
    unfold Matrix.rank
    rw [← hW_dim]
    exact Submodule.finrank_mono hrange_le

/-- **Theorem 62.5c (Sharp Rectangular Toeplitz Rank-`≤ r` Subspace Corollary):**
Every rectangular Toeplitz rank-`≤ r` subspace over `ZMod p_char` (`r < min(p, q)`) has `dim ≤ r`. -/
theorem toeplitz_rank_le_subspace_finrank_le
    {p_char p q r : ℕ} [Fact p_char.Prime] (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (hrq : r < q)
    (V : Submodule (ZMod p_char) (Fin (p + q - 1) → ZMod p_char))
    (hV : ∀ m ∈ V, Matrix.rank (toeplitzMat p q m) ≤ r) :
    Module.finrank (ZMod p_char) V ≤ r :=
  hankel_rank_le_subspace_finrank_le hp hq hrp hrq V (fun m hm => by
    rw [← toeplitzMat_rank_eq_hankelMat_rank]; exact hV m hm)

/-- **Flanders `B_{22} ≠ 0` Counterexample over `𝔽₂` (`n = 5, r = 2`):**
On `5 × 5` binary Hankel matrices, `u = e_0 + e_8` (`0x101`) and `v = (1,1,1,1,1,1,1,1,0)` (`0xFF`)
span a `2`-dimensional rank-`≤ 2` Hankel subspace in which `e_1 ∈ ker(H_5(u))` yet
`e_1ᵀ H_5(v) e_1 = 1 ≠ 0` — demonstrating why Flanders' `B_{22} = 0` proof step (valid for `|F| > r`)
fails over `𝔽₂`, motivating the alternative MRD Hankel subspace argument proved above. -/
theorem flanders_f2_b22_counterexample :
    let u : Fin 9 → ZMod 2 := fun k => if k.1 = 0 ∨ k.1 = 8 then 1 else 0
    let v : Fin 9 → ZMod 2 := fun k => if k.1 < 8 then 1 else 0
    let e1 : Fin 5 → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
    Matrix.rank (hankelMat 5 5 u) ≤ 2 ∧
    Matrix.rank (hankelMat 5 5 v) ≤ 2 ∧
    Matrix.rank (hankelMat 5 5 (u + v)) ≤ 2 ∧
    (hankelMat 5 5 u).mulVec e1 = 0 ∧
    dotProduct e1 ((hankelMat 5 5 v).mulVec e1) = 1 := by
  intro u v e1
  have hrank_le_two : ∀ (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) (c1 c2 : Fin 5 → ZMod 2),
      (∀ x : Fin 5 → ZMod 2, ∃ a b : ZMod 2, M.mulVec x = a • c1 + b • c2) →
      Matrix.rank M ≤ 2 := by
    intro M c1 c2 hgen
    let g : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
      { toFun := fun ab => ab 0 • c1 + ab 1 • c2
        map_add' := fun a b => by simp [add_smul]; abel
        map_smul' := fun r a => by simp [smul_add, smul_smul] }
    have hle : LinearMap.range M.mulVecLin ≤ LinearMap.range g := by
      rintro _ ⟨x, rfl⟩
      rcases hgen x with ⟨a, b, hEq⟩
      refine ⟨fun i => if i = 0 then a else b, ?_⟩
      simpa [g] using hEq.symm
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank (ZMod 2) (LinearMap.range g) ≤ 2 := by
      simpa using LinearMap.finrank_range_le g
    exact le_trans h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hrank_le_two (hankelMat 5 5 u) (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨4, by omega⟩ 1) fun x =>
      ⟨x 0, x 4, ?_⟩
    ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hankelMat, u]
  · refine hrank_le_two (hankelMat 5 5 v) (fun _ => 1) (Pi.single ⟨4, by omega⟩ 1) fun x =>
      ⟨x 0 + x 1 + x 2 + x 3 + x 4, x 4, ?_⟩
    ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hankelMat, v]
    ring_nf; simp [z2_two_eq_zero]
  · refine hrank_le_two (hankelMat 5 5 (u + v)) (fun _ => 1) (Pi.single ⟨0, by omega⟩ 1) fun x =>
      ⟨x 0 + x 1 + x 2 + x 3 + x 4, x 0, ?_⟩
    ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hankelMat, u, v]
    ring_nf; simp [z2_two_eq_zero]
  · ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, hankelMat, u, e1, Pi.single_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hankelMat, v, e1, Pi.single_apply]

/-! ## Section 6: Daykin's Exact Hankel Rank Spectrum (`|H_n(≤ r)| = 4^r` for `r < n`), Non-Bilinear Arbitrary-Depth `deg ≤ 2` Coding Floor (Asymptotic Slope `≈ 2.19169`), & `MC_{deg ≤ 2}(Mul_4) ≥ 9` -/

/-! ### 6.1 Symmetric 1-Border Rank Analysis & Daykin's Exact Spectrum `|H_n(≤ r)| = 4^r` (`r < n`) -/

lemma dotProduct_mulVec_symm {N : ℕ} {M : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hSym : M.transpose = M) (u w : Fin N → ZMod 2) :
    dotProduct (M.mulVec u) w = dotProduct u (M.mulVec w) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hij : M j i = M i j := by
    have := congrFun (congrFun hSym i) j
    exact this
  rw [hij]; ring

/-- For any symmetric `N × N` binary matrix `M`, `v ∈ range M` iff `v` is orthogonal to `ker M`. -/
lemma symMatrix_mem_range_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hSym : M.transpose = M) (v : Fin N → ZMod 2) :
    v ∈ LinearMap.range M.mulVecLin ↔ ∀ w ∈ LinearMap.ker M.mulVecLin, dotProduct v w = 0 := by
  let K := LinearMap.ker M.mulVecLin
  let ev : (Fin N → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u =>
        { toFun := fun w => dotProduct u w.1
          map_add' := fun w₁ w₂ => by simp [dotProduct_add]
          map_smul' := fun r w => by simp [dotProduct_smul] }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro w; simp [add_dotProduct]
      map_smul' := fun r u => by
        apply LinearMap.ext; intro w; simp [smul_dotProduct] }
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker ev := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; rintro ⟨w, hw⟩
    change dotProduct (M.mulVec u) w = 0
    rw [dotProduct_mulVec_symm hSym u w]
    have hw0 : M.mulVec w = 0 := hw
    rw [hw0, dotProduct_zero]
  have hsurj : Function.Surjective ev := by
    intro φ
    rcases Submodule.exists_isCompl K with ⟨C, hC⟩
    let φExt : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (K.projectionOnto C hC)
    refine ⟨fun i => φExt (Pi.single i 1), ?_⟩
    apply LinearMap.ext; rintro ⟨w, hw⟩
    have hw_exp : w = ∑ i : Fin N, w i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change ∑ i : Fin N, φExt (Pi.single i 1) * w i = φ ⟨w, hw⟩
    have h1 : φExt w = ∑ i : Fin N, φExt (Pi.single i 1) * w i := by
      conv_lhs => rw [hw_exp, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← h1]
    change φ (K.projectionOnto C hC w) = φ ⟨w, hw⟩
    congr 1; exact Submodule.projectionOnto_apply_left hC ⟨w, hw⟩
  have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at hrn_ev
  have hrn_M := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hrn_M
  change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) + Module.finrank (ZMod 2) K = N at hrn_M
  have hEq : LinearMap.range M.mulVecLin = LinearMap.ker ev :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [hEq, LinearMap.mem_ker]
  constructor
  · intro hv w hw
    exact LinearMap.congr_fun hv ⟨w, hw⟩
  · intro h
    apply LinearMap.ext; rintro ⟨w, hw⟩
    exact h w hw

/-- Symmetric 1-border extension `[[A, c], [cᵀ, y]]` of an `N × N` matrix `A`. -/
def symBorder {N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) (y : ZMod 2) : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2) :=
  fun i j =>
    if hi : i.1 < N then
      if hj : j.1 < N then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else c ⟨i.1, hi⟩
    else
      if hj : j.1 < N then c ⟨j.1, hj⟩ else y

lemma symBorder_transpose {N : ℕ} {A : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hSym : A.transpose = A) (c : Fin N → ZMod 2) (y : ZMod 2) :
    (symBorder A c y).transpose = symBorder A c y := by
  ext i j
  simp only [Matrix.transpose_apply, symBorder]
  split_ifs with hj hi hi
  · exact congrFun (congrFun hSym ⟨i.1, hi⟩) ⟨j.1, hj⟩
  · rfl
  · rfl
  · rfl

/-- Linear equivalence splitting `Fin (N + 1) → ZMod 2` into `(Fin N → ZMod 2) × ZMod 2`. -/
def splitLastEquiv (N : ℕ) : (Fin (N + 1) → ZMod 2) ≃ₗ[ZMod 2] ((Fin N → ZMod 2) × ZMod 2) where
  toFun w := (fun i => w i.castSucc, w (Fin.last N))
  invFun p i := if h : i.1 < N then p.1 ⟨i.1, h⟩ else p.2
  left_inv w := by
    ext i; dsimp only; split_ifs with h
    · rfl
    · have hEq : i = Fin.last N := Fin.ext (by simp [Fin.last]; omega)
      rw [hEq]
  right_inv p := by
    ext i
    · simp [Fin.castSucc]
    · simp [Fin.last]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma symBorder_mulVec_split {N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) (y : ZMod 2) (w : Fin (N + 1) → ZMod 2) :
    (symBorder A c y).mulVec w = 0 ↔
      A.mulVec (splitLastEquiv N w).1 + (splitLastEquiv N w).2 • c = 0 ∧
      dotProduct c (splitLastEquiv N w).1 + (splitLastEquiv N w).2 * y = 0 := by
  let w0 : Fin N → ZMod 2 := (splitLastEquiv N w).1
  let wl : ZMod 2 := (splitLastEquiv N w).2
  have hrow : ∀ i : Fin (N + 1),
      (symBorder A c y).mulVec w i =
        if hi : i.1 < N then
          (A.mulVec w0 + wl • c) ⟨i.1, hi⟩
        else
          dotProduct c w0 + wl * y := by
    intro i
    have hnot : ¬ (Fin.last N).1 < N := by simp
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, symBorder]
    by_cases hi : i.1 < N
    · simp only [hi, hnot, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, w0, wl, splitLastEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        simp [Fin.val_castSucc, j.isLt]
      · ring
    · simp only [hi, hnot, ↓reduceDIte, w0, wl, splitLastEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        simp [Fin.val_castSucc, j.isLt]
      · ring
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun h i.castSucc
      rw [hrow i.castSucc] at hi
      simpa [Fin.val_castSucc, i.isLt] using hi
    · have hl := congrFun h (Fin.last N)
      rw [hrow (Fin.last N)] at hl
      simpa [Fin.val_last] using hl
  · rintro ⟨h1, h2⟩
    ext i
    rw [hrow i]
    split_ifs with hi
    · exact congrFun h1 ⟨i.1, hi⟩
    · exact h2

/-- **Symmetric 1-Border Rank & Last-Vector Membership Trichotomy:**
For any symmetric `A : Matrix (Fin N) (Fin N) (ZMod 2)`, `c : Fin N → ZMod 2`, and `y : ZMod 2`:
1. If `c ∉ range A`, then `rk(symBorder A c y) = rk A + 2` and `e_N ∈ range(symBorder A c y)`.
2. If `c = A u` and `y = u · c`, then `rk(symBorder A c y) = rk A` and `e_N ∉ range(symBorder A c y)`.
3. If `c = A u` and `y ≠ u · c`, then `rk(symBorder A c y) = rk A + 1` and `e_N ∈ range(symBorder A c y)`. -/
lemma symBorder_rank_and_last {N : ℕ} {A : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hSym : A.transpose = A) (c : Fin N → ZMod 2) (y : ZMod 2) :
    (c ∉ LinearMap.range A.mulVecLin →
      Matrix.rank (symBorder A c y) = Matrix.rank A + 2 ∧
      Pi.single (Fin.last N) (1 : ZMod 2) ∈ LinearMap.range (symBorder A c y).mulVecLin) ∧
    (∀ u : Fin N → ZMod 2, A.mulVec u = c →
      (y = dotProduct u c →
        Matrix.rank (symBorder A c y) = Matrix.rank A ∧
        Pi.single (Fin.last N) (1 : ZMod 2) ∉ LinearMap.range (symBorder A c y).mulVecLin) ∧
      (y ≠ dotProduct u c →
        Matrix.rank (symBorder A c y) = Matrix.rank A + 1 ∧
        Pi.single (Fin.last N) (1 : ZMod 2) ∈ LinearMap.range (symBorder A c y).mulVecLin)) := by
  let C := symBorder A c y
  have hCsym : C.transpose = C := symBorder_transpose hSym c y
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnC := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_fin_fun] at hrnA hrnC
  have hdot_last : ∀ w : Fin (N + 1) → ZMod 2,
      dotProduct (Pi.single (Fin.last N) (1 : ZMod 2)) w = (splitLastEquiv N w).2 := by
    intro w
    simp only [dotProduct, splitLastEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ (Fin.last N)) h
  constructor
  · intro hc_not
    have hwl0 : ∀ w ∈ LinearMap.ker C.mulVecLin, (splitLastEquiv N w).2 = 0 := by
      intro w hw
      have h1 := ((symBorder_mulVec_split A c y w).mp hw).1
      rcases z2_eq_zero_or_one (splitLastEquiv N w).2 with h0 | h1'
      · exact h0
      · exfalso; apply hc_not
        refine ⟨(splitLastEquiv N w).1, ?_⟩
        rw [h1', one_smul] at h1
        ext i; exact (z2_eq_iff_add_eq_zero _ _).mpr (congrFun h1 i)
    have hlast_mem : Pi.single (Fin.last N) (1 : ZMod 2) ∈ LinearMap.range C.mulVecLin := by
      rw [symMatrix_mem_range_iff hCsym]
      intro w hw; rw [hdot_last w]; exact hwl0 w hw
    let dotC : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => dotProduct c v
        map_add' := fun u v => dotProduct_add c u v
        map_smul' := fun r u => by simp [dotProduct_smul] }
    have hker_eq : ↥(LinearMap.ker A.mulVecLin ⊓ LinearMap.ker dotC) ≃ₗ[ZMod 2] ↥(LinearMap.ker C.mulVecLin) :=
      { toFun := fun w =>
          ⟨(splitLastEquiv N).symm (w.1, 0), by
            change C.mulVec ((splitLastEquiv N).symm (w.1, 0)) = 0
            rw [symBorder_mulVec_split]
            simp only [LinearEquiv.apply_symm_apply, zero_smul, add_zero, zero_mul]
            exact ⟨w.2.1, w.2.2⟩⟩
        invFun := fun w =>
          ⟨(splitLastEquiv N w.1).1, by
            have h0 := hwl0 w.1 w.2
            have hsp := (symBorder_mulVec_split A c y w.1).mp w.2
            rw [h0, zero_smul, add_zero, zero_mul, add_zero] at hsp
            exact ⟨hsp.1, hsp.2⟩⟩
        left_inv := fun ⟨w, hw⟩ => by apply Subtype.ext; simp
        right_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          dsimp only
          have h0 := hwl0 w hw
          have hpair : ((splitLastEquiv N w).1, (0 : ZMod 2)) = splitLastEquiv N w := by
            ext <;> simp [h0]
          rw [hpair, LinearEquiv.symm_apply_apply]
        map_add' := fun u v => by
          apply Subtype.ext; exact map_add (splitLastEquiv N).symm (u.1, 0) (v.1, 0)
        map_smul' := fun r u => by
          apply Subtype.ext; exact map_smul (splitLastEquiv N).symm r (u.1, 0) }
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker C.mulVecLin) + 1 =
        Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
      have hmap_ne : (LinearMap.ker A.mulVecLin).map dotC ≠ ⊥ := by
        intro hbot
        apply hc_not
        rw [symMatrix_mem_range_iff hSym]
        intro w hw
        have hmem : dotC w ∈ (LinearMap.ker A.mulVecLin).map dotC := Submodule.mem_map_of_mem hw
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      have hmap_dim : Module.finrank (ZMod 2) ((LinearMap.ker A.mulVecLin).map dotC) = 1 := by
        have hpos := finrank_pos_of_ne_bot hmap_ne
        have hle : Module.finrank (ZMod 2) ((LinearMap.ker A.mulVecLin).map dotC) ≤ 1 := by
          simpa using Submodule.finrank_le ((LinearMap.ker A.mulVecLin).map dotC)
        omega
      have hrn_dot := finrank_map_add_finrank_inf_ker (LinearMap.ker A.mulVecLin) dotC
      rw [LinearEquiv.finrank_eq hker_eq] at hrn_dot
      omega
    refine ⟨?_, hlast_mem⟩
    change Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) + 2
    omega
  · intro u hu
    have hdot_u : ∀ w0 : Fin N → ZMod 2, A.mulVec w0 = 0 → dotProduct c w0 = 0 := by
      intro w0 hw0
      rw [← hu, dotProduct_mulVec_symm hSym, hw0, dotProduct_zero]
    constructor
    · intro hy
      have hlast_not : Pi.single (Fin.last N) (1 : ZMod 2) ∉ LinearMap.range C.mulVecLin := by
        rw [symMatrix_mem_range_iff hCsym]
        push Not
        refine ⟨(splitLastEquiv N).symm (u, 1), ?_, ?_⟩
        · change C.mulVec ((splitLastEquiv N).symm (u, 1)) = 0
          rw [symBorder_mulVec_split]
          simp only [LinearEquiv.apply_symm_apply, one_smul, one_mul, hu, hy]
          refine ⟨by ext i; simp, ?_⟩
          rw [dotProduct_comm, z2_add_self]
        · rw [hdot_last]; simp
      have hker_eq : (↥(LinearMap.ker A.mulVecLin) × ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker C.mulVecLin :=
        { toFun := fun p =>
            ⟨(splitLastEquiv N).symm (p.1.1 + p.2 • u, p.2), by
              change C.mulVec ((splitLastEquiv N).symm (p.1.1 + p.2 • u, p.2)) = 0
              rw [symBorder_mulVec_split]
              simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hu, hy]
              have hw0 : A.mulVec p.1.1 = 0 := p.1.2
              rw [hw0, zero_add, mod_z2_add_self, dotProduct_add, dotProduct_smul,
                hdot_u p.1.1 hw0, zero_add, smul_eq_mul, dotProduct_comm c u]
              exact ⟨rfl, by ring_nf; simp [z2_two_eq_zero]⟩⟩
          invFun := fun w =>
            (⟨(splitLastEquiv N w.1).1 + (splitLastEquiv N w.1).2 • u, by
              have h1 := ((symBorder_mulVec_split A c y w.1).mp w.2).1
              change A.mulVec ((splitLastEquiv N w.1).1 + (splitLastEquiv N w.1).2 • u) = 0
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu]
              exact h1⟩,
             (splitLastEquiv N w.1).2)
          left_inv := fun ⟨⟨w0, hw0⟩, wl⟩ => by
            ext i
            · simp only [LinearEquiv.apply_symm_apply, Pi.add_apply, add_assoc, z2_add_self, add_zero]
            · simp
          right_inv := fun ⟨w, hw⟩ => by
            apply Subtype.ext
            have hpair : ((splitLastEquiv N w).1 + (splitLastEquiv N w).2 • u +
                (splitLastEquiv N w).2 • u, (splitLastEquiv N w).2) = splitLastEquiv N w := by
              ext i
              · simp [add_assoc]
              · rfl
            simp only [hpair, LinearEquiv.symm_apply_apply]
          map_add' := fun p q => by
            apply Subtype.ext
            have h1 : (p.1.1 + q.1.1 + (p.2 + q.2) • u, p.2 + q.2) =
                (p.1.1 + p.2 • u, p.2) + (q.1.1 + q.2 • u, q.2) := by
              ext i
              · simp only [Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              · rfl
            change (splitLastEquiv N).symm (p.1.1 + q.1.1 + (p.2 + q.2) • u, p.2 + q.2) =
              (splitLastEquiv N).symm (p.1.1 + p.2 • u, p.2) +
              (splitLastEquiv N).symm (q.1.1 + q.2 • u, q.2)
            rw [h1, map_add]
          map_smul' := fun r p => by
            apply Subtype.ext
            have h1 : (r • p.1.1 + (r * p.2) • u, r * p.2) = r • (p.1.1 + p.2 • u, p.2) := by
              ext i
              · simp only [Prod.smul_fst, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
              · rfl
            change (splitLastEquiv N).symm (r • p.1.1 + (r * p.2) • u, r * p.2) =
              r • (splitLastEquiv N).symm (p.1.1 + p.2 • u, p.2)
            rw [h1, map_smul] }
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker C.mulVecLin) =
          Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) + 1 := by
        rw [← LinearEquiv.finrank_eq hker_eq, Module.finrank_prod, Module.finrank_self]
      refine ⟨?_, hlast_not⟩
      change Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin)
      omega
    · intro hy
      have hwl0 : ∀ w ∈ LinearMap.ker C.mulVecLin, (splitLastEquiv N w).2 = 0 := by
        intro w hw
        have hsp := (symBorder_mulVec_split A c y w).mp hw
        have hw0 : A.mulVec ((splitLastEquiv N w).1 + (splitLastEquiv N w).2 • u) = 0 := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu]; exact hsp.1
        have h0 := hdot_u _ hw0
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm c u] at h0
        have hsum : (splitLastEquiv N w).2 * (dotProduct u c + y) = 0 := by
          have h2 := hsp.2
          have hadd : (dotProduct c (splitLastEquiv N w).1 + (splitLastEquiv N w).2 * dotProduct u c) +
              (dotProduct c (splitLastEquiv N w).1 + (splitLastEquiv N w).2 * y) = 0 := by
            rw [h0, h2, add_zero]
          have heq : (splitLastEquiv N w).2 * (dotProduct u c + y) =
              (dotProduct c (splitLastEquiv N w).1 + (splitLastEquiv N w).2 * dotProduct u c) +
              (dotProduct c (splitLastEquiv N w).1 + (splitLastEquiv N w).2 * y) := by
            ring_nf; simp [z2_two_eq_zero]
          rw [heq, hadd]
        have hne : dotProduct u c + y ≠ 0 := fun h => hy ((z2_eq_iff_add_eq_zero _ _).mpr h).symm
        exact (mul_eq_zero.mp hsum).resolve_right hne
      have hlast_mem : Pi.single (Fin.last N) (1 : ZMod 2) ∈ LinearMap.range C.mulVecLin := by
        rw [symMatrix_mem_range_iff hCsym]
        intro w hw; rw [hdot_last w]; exact hwl0 w hw
      have hker_eq : LinearMap.ker A.mulVecLin ≃ₗ[ZMod 2] LinearMap.ker C.mulVecLin :=
        { toFun := fun w =>
            ⟨(splitLastEquiv N).symm (w.1, 0), by
              change C.mulVec ((splitLastEquiv N).symm (w.1, 0)) = 0
              rw [symBorder_mulVec_split]
              simp only [LinearEquiv.apply_symm_apply, zero_smul, add_zero, zero_mul]
              exact ⟨w.2, hdot_u w.1 w.2⟩⟩
          invFun := fun w =>
            ⟨(splitLastEquiv N w.1).1, by
              have h0 := hwl0 w.1 w.2
              have hsp := (symBorder_mulVec_split A c y w.1).mp w.2
              rw [h0, zero_smul, add_zero] at hsp
              exact hsp.1⟩
          left_inv := fun ⟨w, hw⟩ => by apply Subtype.ext; simp
          right_inv := fun ⟨w, hw⟩ => by
            apply Subtype.ext
            dsimp only
            have h0 := hwl0 w hw
            have hpair : ((splitLastEquiv N w).1, (0 : ZMod 2)) = splitLastEquiv N w := by
              ext <;> simp [h0]
            rw [hpair, LinearEquiv.symm_apply_apply]
          map_add' := fun a b => by
            apply Subtype.ext; exact map_add (splitLastEquiv N).symm (a.1, 0) (b.1, 0)
          map_smul' := fun r a => by
            apply Subtype.ext; exact map_smul (splitLastEquiv N).symm r (a.1, 0) }
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker C.mulVecLin) =
          Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) :=
        (LinearEquiv.finrank_eq hker_eq).symm
      refine ⟨?_, hlast_mem⟩
      change Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) + 1
      omega

/-- Extension of a length-`(2n + 1)` Hankel vector by two bits `(x, y)` to length `2n + 3`. -/
def hankelExt (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) (x y : ZMod 2) :
    Fin (2 * (n + 1) + 1) → ZMod 2 :=
  fun k => if h1 : k.1 < 2 * n + 1 then m ⟨k.1, h1⟩ else if k.1 = 2 * n + 1 then x else y

def hankelExtEquiv (n : ℕ) :
    ((Fin (2 * n + 1) → ZMod 2) × (ZMod 2 × ZMod 2)) ≃ (Fin (2 * (n + 1) + 1) → ZMod 2) where
  toFun p := hankelExt n p.1 p.2.1 p.2.2
  invFun m := (fun k => m ⟨k.1, by omega⟩, (m ⟨2 * n + 1, by omega⟩, m ⟨2 * n + 2, by omega⟩))
  left_inv := fun ⟨m, x, y⟩ => by
    ext k
    · simp [hankelExt, k.isLt]
    · simp [hankelExt]
    · simp [hankelExt]
  right_inv m := by
    ext k; dsimp only [hankelExt]
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext h2.symm
    · congr 1; apply Fin.ext; dsimp only; have := k.isLt; omega

/-- Square `(n + 1) × (n + 1)` binary Hankel matrix indexed by `Fin (2 * n + 1) → ZMod 2`. -/
def hankelSq (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  fun i j => m ⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩

/-- The border column `colExt n m x` appended when growing `H_{n+1}(m)` to `H_{n+2}(hankelExt n m x y)`. -/
def colExt (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) (x : ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i => if h : i.1 < n then m ⟨n + 1 + i.1, by omega⟩ else x

lemma hankelSq_symm (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) :
    (hankelSq n m).transpose = hankelSq n m := by
  ext i j
  simp only [Matrix.transpose_apply, hankelSq]
  congr 1; apply Fin.ext; dsimp only; omega

lemma hankelSq_succ_eq_symBorder (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) (x y : ZMod 2) :
    hankelSq (n + 1) (hankelExt n m x y) =
      symBorder (hankelSq n m) (colExt n m x) y := by
  ext i j
  simp only [hankelSq, symBorder, hankelExt, colExt]
  split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; dsimp only; omega)

/-- Type-II predicate used in this formalization: the standard basis vector `e_n` lies in the column space of `H_{n+1}(m)`. -/
def IsTypeII (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) : Prop :=
  Pi.single (Fin.last n) (1 : ZMod 2) ∈ LinearMap.range (hankelSq n m).mulVecLin

lemma hankel_shiftRight1_mulVec {n : ℕ} (m : Fin (2 * n + 1) → ZMod 2)
    {w : Fin (n + 1) → ZMod 2} (hw : (hankelSq n m).mulVec w = 0)
    (hwlast : w (Fin.last n) = 0) :
    let wShift : Fin (n + 1) → ZMod 2 := fun j => if h : 1 ≤ j.1 then w ⟨j.1 - 1, by omega⟩ else 0
    (∀ i : Fin (n + 1), i.1 < n → (hankelSq n m).mulVec wShift i = 0) ∧
    (hankelSq n m).mulVec wShift (Fin.last n) = dotProduct (colExt n m 0) w := by
  intro wShift
  have hsum_shift : ∀ i : Fin (n + 1),
      (hankelSq n m).mulVec wShift i =
        ∑ j : Fin n, m ⟨i.1 + j.1 + 1, by omega⟩ * w j.castSucc := by
    intro i
    have h0 : ¬ (1 : ℕ) ≤ 0 := by omega
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, wShift, hankelSq, Fin.val_zero,
      h0, ↓reduceDIte, mul_zero, zero_add]
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.val_succ, Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel]
    congr 1
  constructor
  · intro i hi
    rw [hsum_shift i]
    have hi1 := congrFun hw ⟨i.1 + 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hankelSq, hwlast, mul_zero,
      add_zero, Pi.zero_apply] at hi1
    rw [← hi1]
    apply Finset.sum_congr rfl; intro j _
    congr 1; congr 1; apply Fin.ext; simp [Fin.val_castSucc]; omega
  · rw [hsum_shift (Fin.last n)]
    simp only [dotProduct, Fin.sum_univ_castSucc, hwlast, mul_zero, add_zero, colExt]
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.val_last]
    congr 1; congr 1; apply Fin.ext; dsimp only; omega

/-- **Hankel Column-Membership Trichotomy:**
For `A = H_{n+1}(m)`:
1. Type II with `rk A < n + 1`: NEITHER `colExt n m 0` nor `colExt n m 1` lies in `range A`.
2. Type I (`¬ IsTypeII n m`): EXACTLY ONE `x₀ : ZMod 2` has `colExt n m x₀ ∈ range A`.
3. Full rank (`rk A = n + 1`): BOTH `colExt n m 0` and `colExt n m 1` lie in `range A`. -/
lemma hankel_colExt_trichotomy {n : ℕ} (m : Fin (2 * n + 1) → ZMod 2) :
    let A := hankelSq n m
    (IsTypeII n m → Matrix.rank A < n + 1 → ∀ x : ZMod 2, colExt n m x ∉ LinearMap.range A.mulVecLin) ∧
    (¬ IsTypeII n m → ∃ x₀ : ZMod 2,
      colExt n m x₀ ∈ LinearMap.range A.mulVecLin ∧
      colExt n m (x₀ + 1) ∉ LinearMap.range A.mulVecLin) ∧
    (Matrix.rank A = n + 1 → ∀ x : ZMod 2, colExt n m x ∈ LinearMap.range A.mulVecLin) := by
  intro A
  have hSym : A.transpose = A := hankelSq_symm n m
  have hdiff : ∀ x : ZMod 2, colExt n m x + colExt n m (x + 1) = Pi.single (Fin.last n) (1 : ZMod 2) := by
    intro x; ext i; simp only [Pi.add_apply, colExt, Pi.single_apply]
    split_ifs with h1 h2 h2
    · exfalso; have := congrArg Fin.val h2; simp [Fin.last] at this; omega
    · exact z2_add_self _
    · rw [← add_assoc, z2_add_self, zero_add]
    · exfalso; apply h2; exact Fin.ext (by simp [Fin.last]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hII hrk x hmem
    -- Since `eLast ∈ range A` and `colExt x ∈ range A`, `colExt 0 ∈ range A`!
    have h0_mem : colExt n m 0 ∈ LinearMap.range A.mulVecLin := by
      rcases z2_eq_zero_or_one x with rfl | rfl
      · exact hmem
      · have hEq : colExt n m 0 = colExt n m 1 + Pi.single (Fin.last n) 1 := by
          have hd := hdiff 0; rw [zero_add] at hd
          ext i; have := congrFun hd i; simp only [Pi.add_apply] at this
          exact (z2_eq_iff_add_eq_zero _ _).mpr (by simp only [Pi.add_apply]; rw [← add_assoc, this, z2_add_self])
        rw [hEq]; exact Submodule.add_mem _ hmem hII
    have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      unfold Matrix.rank at hrk; omega
    -- Every `w ∈ ker A` has `w (Fin.last n) = 0`, AND `shiftRight1 w ∈ ker A`!
    have hlast0 : ∀ w ∈ LinearMap.ker A.mulVecLin, w (Fin.last n) = 0 := by
      intro w hw
      have h0 := (symMatrix_mem_range_iff hSym _).mp hII w hw
      simp only [dotProduct] at h0
      rw [Finset.sum_eq_single (Fin.last n)] at h0
      · simpa using h0
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ (Fin.last n)) h
    have hshift_ker : ∀ w ∈ LinearMap.ker A.mulVecLin,
        (fun j : Fin (n + 1) => if h : 1 ≤ j.1 then w ⟨j.1 - 1, by omega⟩ else 0) ∈ LinearMap.ker A.mulVecLin := by
      intro w hw
      have hs := hankel_shiftRight1_mulVec m hw (hlast0 w hw)
      have hdot0 : dotProduct (colExt n m 0) w = 0 := (symMatrix_mem_range_iff hSym _).mp h0_mem w hw
      change A.mulVec _ = 0
      ext i
      by_cases hi : i.1 < n
      · exact hs.1 i hi
      · have hEq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [hEq, hs.2, hdot0]; rfl
    rcases exists_mem_ne_zero_of_ne_bot hker_ne with ⟨w, hw, hwne⟩
    have hex_i : ∃ i : Fin (n + 1), w i ≠ 0 := by
      by_contra h; push Not at h; exact hwne (funext h)
    -- Iterate `shiftRight1` `n - i` times to push `w i ≠ 0` to `Fin.last n`, contradicting `hlast0`!
    have hiter : ∀ k : ℕ, ∀ v ∈ LinearMap.ker A.mulVecLin,
        ∀ i : Fin (n + 1), (hik : i.1 + k ≤ n) → v i ≠ 0 →
        ∃ v' ∈ LinearMap.ker A.mulVecLin, v' ⟨i.1 + k, by omega⟩ ≠ 0 := by
      intro k
      induction k with
      | zero => intro v hv i _ hvi; exact ⟨v, hv, hvi⟩
      | succ k ih =>
          intro v hv i hik hvi
          let v1 : Fin (n + 1) → ZMod 2 := fun j => if h : 1 ≤ j.1 then v ⟨j.1 - 1, by omega⟩ else 0
          have hv1 : v1 ∈ LinearMap.ker A.mulVecLin := hshift_ker v hv
          have hv1_ne : v1 ⟨i.1 + 1, by omega⟩ ≠ 0 := by simpa [v1] using hvi
          rcases ih v1 hv1 ⟨i.1 + 1, by omega⟩ (by dsimp only; omega) hv1_ne with ⟨v', hv', hv'ne⟩
          refine ⟨v', hv', ?_⟩
          have hfin : (⟨i.1 + (k + 1), by omega⟩ : Fin (n + 1)) = ⟨i.1 + 1 + k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]; exact hv'ne
    rcases hex_i with ⟨i, hi⟩
    rcases hiter (n - i.1) w hw i (by omega) hi with ⟨v', hv', hv'ne⟩
    have hlast_eq : (⟨i.1 + (n - i.1), by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp [Fin.last]; omega)
    rw [hlast_eq, hlast0 v' hv'] at hv'ne
    exact hv'ne rfl
  · intro hnotII
    rw [IsTypeII, symMatrix_mem_range_iff hSym] at hnotII
    push Not at hnotII
    rcases hnotII with ⟨u₀, hu₀_ker, hu₀_dot⟩
    have hu₀_last : u₀ (Fin.last n) = 1 := by
      simp only [dotProduct] at hu₀_dot
      rw [Finset.sum_eq_single (Fin.last n)] at hu₀_dot
      · simp only [Pi.single_eq_same, one_mul] at hu₀_dot
        rcases z2_eq_zero_or_one (u₀ (Fin.last n)) with h0 | h1
        · exact absurd h0 hu₀_dot
        · exact h1
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ (Fin.last n)) h
    let x₀ : ZMod 2 := dotProduct (colExt n m 0) u₀
    have hdot_zero_last : ∀ w ∈ LinearMap.ker A.mulVecLin, w (Fin.last n) = 0 →
        dotProduct (colExt n m 0) w = 0 := by
      intro w hw hwlast
      let wShift : Fin (n + 1) → ZMod 2 := fun j => if h : 1 ≤ j.1 then w ⟨j.1 - 1, by omega⟩ else 0
      have hs := hankel_shiftRight1_mulVec m hw hwlast
      have h0 : dotProduct (A.mulVec wShift) u₀ = 0 := by
        rw [dotProduct_mulVec_symm hSym]
        have hu0 : A.mulVec u₀ = 0 := hu₀_ker
        rw [hu0, dotProduct_zero]
      simp only [dotProduct] at h0
      rw [Finset.sum_eq_single (Fin.last n)] at h0
      · rw [hs.2, hu₀_last, mul_one] at h0; exact h0
      · intro i _ hi
        have hlt : i.1 < n := by
          have := i.isLt
          have hne : i.1 ≠ n := fun h => hi (Fin.ext (by simpa [Fin.last] using h))
          omega
        rw [hs.1 i hlt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ (Fin.last n)) h
    have hx₀_mem : colExt n m x₀ ∈ LinearMap.range A.mulVecLin := by
      rw [symMatrix_mem_range_iff hSym]
      intro w hw
      have hcol : colExt n m x₀ = colExt n m 0 + x₀ • Pi.single (Fin.last n) 1 := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, colExt, Pi.single_apply]
        split_ifs with h1 h2 h2
        · exfalso; have := congrArg Fin.val h2; simp [Fin.last] at this; omega
        · simp
        · simp
        · exfalso; apply h2; exact Fin.ext (by simp [Fin.last]; omega)
      rw [hcol, add_dotProduct, smul_dotProduct, smul_eq_mul]
      have hlast_dot : dotProduct (Pi.single (Fin.last n) (1 : ZMod 2)) w = w (Fin.last n) := by
        simp only [dotProduct]; rw [Finset.sum_eq_single (Fin.last n)]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ (Fin.last n)) h
      rw [hlast_dot]
      rcases z2_eq_zero_or_one (w (Fin.last n)) with hw0 | hw1
      · rw [hw0, mul_zero, add_zero]; exact hdot_zero_last w hw hw0
      · have hwu : w + u₀ ∈ LinearMap.ker A.mulVecLin := Submodule.add_mem _ hw hu₀_ker
        have hwu_last : (w + u₀) (Fin.last n) = 0 := by simp [hw1, hu₀_last]
        have h0 := hdot_zero_last (w + u₀) hwu hwu_last
        rw [dotProduct_add] at h0
        rw [hw1, mul_one]; exact h0
    refine ⟨x₀, hx₀_mem, fun hmem1 => ?_⟩
    have hlast_mem : Pi.single (Fin.last n) (1 : ZMod 2) ∈ LinearMap.range A.mulVecLin := by
      rw [← hdiff x₀]; exact Submodule.add_mem _ hx₀_mem hmem1
    have h0 := (symMatrix_mem_range_iff hSym _).mp hlast_mem u₀ hu₀_ker
    exact hu₀_dot h0
  · intro hrk x
    have htop : LinearMap.range A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk)
    rw [htop]; exact Submodule.mem_top

/-- Exact Daykin counts for Type I (`¬ IsTypeII`) and Type II (`IsTypeII`) `(n+1)×(n+1)` binary Hankel matrices. -/
noncomputable def daykinCntI (n k : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun m : Fin (2 * n + 1) → ZMod 2 =>
    Matrix.rank (hankelSq n m) = k ∧ ¬ IsTypeII n m).card

noncomputable def daykinCntII (n k : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun m : Fin (2 * n + 1) → ZMod 2 =>
    Matrix.rank (hankelSq n m) = k ∧ IsTypeII n m).card

lemma hankelExt_card_filter (n : ℕ) (P : (Fin (2 * (n + 1) + 1) → ZMod 2) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ m : Fin (2 * n + 1) → ZMod 2,
        (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => P (hankelExt n m xy.1 xy.2)).card := by
  classical
  have h1 : (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : (Fin (2 * n + 1) → ZMod 2) × (ZMod 2 × ZMod 2) =>
        P (hankelExtEquiv n p)).card := by
    refine Finset.card_bij (fun m _ => (hankelExtEquiv n).symm m)
      (fun m hm => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hm ⊢; exact hm)
      (fun _ _ _ _ h => (hankelExtEquiv n).symm.injective h)
      (fun p hp => ⟨hankelExtEquiv n p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
        (hankelExtEquiv n).symm_apply_apply p⟩)
  rw [h1, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.card_filter]
  rfl

private lemma daykin_fiber_I (n k : ℕ) (m : Fin (2 * n + 1) → ZMod 2) :
    open Classical in
    (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 =>
      Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
      ¬ IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)).card =
    (if Matrix.rank (hankelSq n m) = k ∧ ¬ IsTypeII n m then 1 else 0) +
    (if Matrix.rank (hankelSq n m) = n + 1 ∧ k = n + 1 then 2 else 0) := by
  classical
  have hSym : (hankelSq n m).transpose = hankelSq n m := hankelSq_symm n m
  have htri := hankel_colExt_trichotomy m
  have hrk_le : Matrix.rank (hankelSq n m) ≤ n + 1 := by
    unfold Matrix.rank; simpa using Submodule.finrank_le (LinearMap.range (hankelSq n m).mulVecLin)
  have hcard_pair : ∀ (x₀ y₀ : ZMod 2),
      (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => xy.1 = x₀ ∧ xy.2 = y₀).card = 1 := by
    intro x₀ y₀
    have hEq : (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => xy.1 = x₀ ∧ xy.2 = y₀) = {(x₀, y₀)} := by
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [hEq, Finset.card_singleton]
  by_cases hfull : Matrix.rank (hankelSq n m) = n + 1
  · have hII : IsTypeII n m := by
      have htop : LinearMap.range (hankelSq n m).mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hfull)
      change _ ∈ LinearMap.range (hankelSq n m).mulVecLin; rw [htop]; exact Submodule.mem_top
    rcases htri.2.2 hfull 0 with ⟨u0, hu0⟩
    rcases htri.2.2 hfull 1 with ⟨u1, hu1⟩
    have hstep : ∀ xy : ZMod 2 × ZMod 2,
        (Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
         ¬ IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) ↔
        (k = n + 1 ∧
         ((xy.1 = 0 ∧ xy.2 = dotProduct u0 (colExt n m 0)) ∨
          (xy.1 = 1 ∧ xy.2 = dotProduct u1 (colExt n m 1)))) := by
      intro ⟨x, y⟩
      have hsb := symBorder_rank_and_last hSym (colExt n m x) y
      rw [hankelSq_succ_eq_symBorder]
      rcases z2_eq_zero_or_one x with rfl | rfl
      · by_cases hy : y = dotProduct u0 (colExt n m 0)
        · rcases (hsb.2 u0 hu0).1 hy with ⟨hr, hnot⟩
          have hnot' : ¬ IsTypeII (n + 1) (hankelExt n m 0 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hnot
          rw [hr, hfull]
          constructor
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, Or.inl ⟨rfl, hy⟩⟩
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, hnot'⟩
        · rcases (hsb.2 u0 hu0).2 hy with ⟨_, hmem⟩
          have hmem' : IsTypeII (n + 1) (hankelExt n m 0 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
          constructor
          · rintro ⟨_, hnot⟩; exact absurd hmem' hnot
          · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
            · exact absurd h hy
            · dsimp only at h; exact absurd h (by decide)
      · by_cases hy : y = dotProduct u1 (colExt n m 1)
        · rcases (hsb.2 u1 hu1).1 hy with ⟨hr, hnot⟩
          have hnot' : ¬ IsTypeII (n + 1) (hankelExt n m 1 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hnot
          rw [hr, hfull]
          constructor
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, Or.inr ⟨rfl, hy⟩⟩
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, hnot'⟩
        · rcases (hsb.2 u1 hu1).2 hy with ⟨_, hmem⟩
          have hmem' : IsTypeII (n + 1) (hankelExt n m 1 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
          constructor
          · rintro ⟨_, hnot⟩; exact absurd hmem' hnot
          · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · dsimp only at h; exact absurd h (by decide)
            · exact absurd h hy
    rw [Finset.filter_congr (fun xy _ => hstep xy)]
    simp only [hII, not_true_eq_false, and_false, ↓reduceIte, zero_add, hfull, true_and]
    by_cases hk : k = n + 1
    · subst hk; simp only [true_and, ↓reduceIte]
      have hEq : (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 =>
          (xy.1 = 0 ∧ xy.2 = dotProduct u0 (colExt n m 0)) ∨
          (xy.1 = 1 ∧ xy.2 = dotProduct u1 (colExt n m 1))) =
          {(0, dotProduct u0 (colExt n m 0)), (1, dotProduct u1 (colExt n m 1))} := by
        ext ⟨x, y⟩; simp [Prod.ext_iff]
      rw [hEq, Finset.card_pair]
      intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Prod.fst h
      exact absurd h01 (by decide)
    · simp [hk]
  · have hlt : Matrix.rank (hankelSq n m) < n + 1 := by omega
    by_cases hII : IsTypeII n m
    · have hnone : ∀ xy : ZMod 2 × ZMod 2,
          ¬ (Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
             ¬ IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) := by
        rintro ⟨x, y⟩ ⟨_, hnot⟩
        have hmem := ((symBorder_rank_and_last hSym (colExt n m x) y).1 (htri.1 hII hlt x)).2
        have hmem' : IsTypeII (n + 1) (hankelExt n m x y) := by
          unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
        exact hnot hmem'
      have hfilt : (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 =>
          Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
          ¬ IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) = ∅ := by
        ext xy; simp [hnone xy]
      rw [hfilt, Finset.card_empty]
      simp [hII, hfull]
    · rcases htri.2.1 hII with ⟨x₀, ⟨u₀, hu₀⟩, hnot1⟩
      have hstep : ∀ xy : ZMod 2 × ZMod 2,
          (Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
           ¬ IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) ↔
          (Matrix.rank (hankelSq n m) = k ∧ xy.1 = x₀ ∧ xy.2 = dotProduct u₀ (colExt n m x₀)) := by
        intro ⟨x, y⟩
        have hsb := symBorder_rank_and_last hSym (colExt n m x) y
        rw [hankelSq_succ_eq_symBorder]
        by_cases hx : x = x₀
        · subst hx
          by_cases hy : y = dotProduct u₀ (colExt n m x)
          · rcases (hsb.2 u₀ hu₀).1 hy with ⟨hr, hnot⟩
            have hnot' : ¬ IsTypeII (n + 1) (hankelExt n m x y) := by
              unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hnot
            rw [hr]
            constructor
            · rintro ⟨hk, _⟩; exact ⟨hk, rfl, hy⟩
            · rintro ⟨hk, _⟩; exact ⟨hk, hnot'⟩
          · rcases (hsb.2 u₀ hu₀).2 hy with ⟨_, hmem⟩
            have hmem' : IsTypeII (n + 1) (hankelExt n m x y) := by
              unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
            constructor
            · rintro ⟨_, hnot⟩; exact absurd hmem' hnot
            · rintro ⟨_, _, h⟩; exact absurd h hy
        · have hx1 : x = x₀ + 1 := by
            rcases z2_eq_zero_or_one x with rfl | rfl <;>
            rcases z2_eq_zero_or_one x₀ with rfl | rfl <;> simp_all
          subst hx1
          have hmem := (hsb.1 hnot1).2
          have hmem' : IsTypeII (n + 1) (hankelExt n m (x₀ + 1) y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
          constructor
          · rintro ⟨_, hnot⟩; exact absurd hmem' hnot
          · rintro ⟨_, h, _⟩; exact absurd h hx
      rw [Finset.filter_congr (fun xy _ => hstep xy)]
      simp only [hfull, false_and, ↓reduceIte, add_zero, hII, not_false_eq_true, and_true]
      by_cases hrk : Matrix.rank (hankelSq n m) = k
      · simp only [hrk, true_and, ↓reduceIte]; exact hcard_pair x₀ (dotProduct u₀ (colExt n m x₀))
      · simp [hrk]

private lemma daykin_fiber_II (n k : ℕ) (m : Fin (2 * n + 1) → ZMod 2) :
    open Classical in
    (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 =>
      Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
      IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)).card =
    (if Matrix.rank (hankelSq n m) + 1 = k ∧ ¬ IsTypeII n m then 1 else 0) +
    (if Matrix.rank (hankelSq n m) + 2 = k ∧ ¬ IsTypeII n m then 2 else 0) +
    (if Matrix.rank (hankelSq n m) + 2 = k ∧ IsTypeII n m ∧
        Matrix.rank (hankelSq n m) < n + 1 then 4 else 0) +
    (if Matrix.rank (hankelSq n m) = n + 1 ∧ k = n + 2 then 2 else 0) := by
  classical
  have hSym : (hankelSq n m).transpose = hankelSq n m := hankelSq_symm n m
  have htri := hankel_colExt_trichotomy m
  have hrk_le : Matrix.rank (hankelSq n m) ≤ n + 1 := by
    unfold Matrix.rank; simpa using Submodule.finrank_le (LinearMap.range (hankelSq n m).mulVecLin)
  by_cases hfull : Matrix.rank (hankelSq n m) = n + 1
  · have hII : IsTypeII n m := by
      have htop : LinearMap.range (hankelSq n m).mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hfull)
      change _ ∈ LinearMap.range (hankelSq n m).mulVecLin; rw [htop]; exact Submodule.mem_top
    rcases htri.2.2 hfull 0 with ⟨u0, hu0⟩
    rcases htri.2.2 hfull 1 with ⟨u1, hu1⟩
    have hstep : ∀ xy : ZMod 2 × ZMod 2,
        (Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
         IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) ↔
        (k = n + 2 ∧
         ((xy.1 = 0 ∧ xy.2 ≠ dotProduct u0 (colExt n m 0)) ∨
          (xy.1 = 1 ∧ xy.2 ≠ dotProduct u1 (colExt n m 1)))) := by
      intro ⟨x, y⟩
      have hsb := symBorder_rank_and_last hSym (colExt n m x) y
      rw [hankelSq_succ_eq_symBorder]
      rcases z2_eq_zero_or_one x with rfl | rfl
      · by_cases hy : y = dotProduct u0 (colExt n m 0)
        · rcases (hsb.2 u0 hu0).1 hy with ⟨_, hnot⟩
          have hnot' : ¬ IsTypeII (n + 1) (hankelExt n m 0 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hnot
          constructor
          · rintro ⟨_, hmem⟩; exact absurd hmem hnot'
          · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
            · exact absurd hy h
            · dsimp only at h; exact absurd h (by decide)
        · rcases (hsb.2 u0 hu0).2 hy with ⟨hr, hmem⟩
          have hmem' : IsTypeII (n + 1) (hankelExt n m 0 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
          rw [hr, hfull]
          constructor
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, Or.inl ⟨rfl, hy⟩⟩
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, hmem'⟩
      · by_cases hy : y = dotProduct u1 (colExt n m 1)
        · rcases (hsb.2 u1 hu1).1 hy with ⟨_, hnot⟩
          have hnot' : ¬ IsTypeII (n + 1) (hankelExt n m 1 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hnot
          constructor
          · rintro ⟨_, hmem⟩; exact absurd hmem hnot'
          · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · dsimp only at h; exact absurd h (by decide)
            · exact absurd hy h
        · rcases (hsb.2 u1 hu1).2 hy with ⟨hr, hmem⟩
          have hmem' : IsTypeII (n + 1) (hankelExt n m 1 y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
          rw [hr, hfull]
          constructor
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, Or.inr ⟨rfl, hy⟩⟩
          · rintro ⟨hk, _⟩; exact ⟨hk.symm, hmem'⟩
    rw [Finset.filter_congr (fun xy _ => hstep xy)]
    simp only [hII, not_true_eq_false, and_false, ↓reduceIte, hfull, lt_self_iff_false, zero_add,
      true_and]
    by_cases hk : k = n + 2
    · subst hk; simp only [true_and, ↓reduceIte]
      have hEq : (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 =>
          (xy.1 = 0 ∧ xy.2 ≠ dotProduct u0 (colExt n m 0)) ∨
          (xy.1 = 1 ∧ xy.2 ≠ dotProduct u1 (colExt n m 1))) =
          {(0, dotProduct u0 (colExt n m 0) + 1), (1, dotProduct u1 (colExt n m 1) + 1)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        rcases z2_eq_zero_or_one x with rfl | rfl <;>
        rcases z2_eq_zero_or_one y with rfl | rfl <;>
        rcases z2_eq_zero_or_one (dotProduct u0 (colExt n m 0)) with h0 | h0 <;>
        rcases z2_eq_zero_or_one (dotProduct u1 (colExt n m 1)) with h1 | h1 <;>
        simp [h0, h1]
      rw [hEq, Finset.card_pair]
      intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Prod.fst h
      exact absurd h01 (by decide)
    · simp [hk]
  · have hlt : Matrix.rank (hankelSq n m) < n + 1 := by omega
    by_cases hII : IsTypeII n m
    · have hstep : ∀ xy : ZMod 2 × ZMod 2,
          (Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
           IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) ↔
          Matrix.rank (hankelSq n m) + 2 = k := by
        intro ⟨x, y⟩
        rcases (symBorder_rank_and_last hSym (colExt n m x) y).1 (htri.1 hII hlt x) with ⟨hr, hmem⟩
        have hmem' : IsTypeII (n + 1) (hankelExt n m x y) := by
          unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
        rw [hankelSq_succ_eq_symBorder, hr]
        exact ⟨fun h => h.1, fun h => ⟨h, hmem'⟩⟩
      rw [Finset.filter_congr (fun xy _ => hstep xy)]
      simp only [hII, not_true_eq_false, and_false, ↓reduceIte, hfull, false_and, add_zero,
        zero_add, hlt, and_true]
      by_cases hk : Matrix.rank (hankelSq n m) + 2 = k
      · simp [hk]
      · simp [hk]
    · rcases htri.2.1 hII with ⟨x₀, ⟨u₀, hu₀⟩, hnot1⟩
      have hstep : ∀ xy : ZMod 2 × ZMod 2,
          (Matrix.rank (hankelSq (n + 1) (hankelExt n m xy.1 xy.2)) = k ∧
           IsTypeII (n + 1) (hankelExt n m xy.1 xy.2)) ↔
          ((Matrix.rank (hankelSq n m) + 1 = k ∧ xy.1 = x₀ ∧ xy.2 = dotProduct u₀ (colExt n m x₀) + 1) ∨
           (Matrix.rank (hankelSq n m) + 2 = k ∧ xy.1 = x₀ + 1)) := by
        intro ⟨x, y⟩
        have hsb := symBorder_rank_and_last hSym (colExt n m x) y
        rw [hankelSq_succ_eq_symBorder]
        by_cases hx : x = x₀
        · subst hx
          have hxne : x ≠ x + 1 := by rcases z2_eq_zero_or_one x with rfl | rfl <;> decide
          by_cases hy : y = dotProduct u₀ (colExt n m x)
          · rcases (hsb.2 u₀ hu₀).1 hy with ⟨_, hnot⟩
            have hnot' : ¬ IsTypeII (n + 1) (hankelExt n m x y) := by
              unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hnot
            have hy1 : y ≠ dotProduct u₀ (colExt n m x) + 1 := by
              rw [hy]; rcases z2_eq_zero_or_one (dotProduct u₀ (colExt n m x)) with h0 | h0 <;> simp [h0]
            constructor
            · rintro ⟨_, hmem⟩; exact absurd hmem hnot'
            · rintro (⟨_, _, h⟩ | ⟨_, h⟩)
              · exact absurd h hy1
              · exact absurd h hxne
          · rcases (hsb.2 u₀ hu₀).2 hy with ⟨hr, hmem⟩
            have hmem' : IsTypeII (n + 1) (hankelExt n m x y) := by
              unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
            have hy1 : y = dotProduct u₀ (colExt n m x) + 1 := by
              rcases z2_eq_zero_or_one y with rfl | rfl <;>
              rcases z2_eq_zero_or_one (dotProduct u₀ (colExt n m x)) with h0 | h0 <;> simp_all
            rw [hr]
            constructor
            · rintro ⟨hk, _⟩; exact Or.inl ⟨hk, rfl, hy1⟩
            · rintro (⟨hk, _, _⟩ | ⟨_, h⟩)
              · exact ⟨hk, hmem'⟩
              · exact absurd h hxne
        · have hx1 : x = x₀ + 1 := by
            rcases z2_eq_zero_or_one x with rfl | rfl <;>
            rcases z2_eq_zero_or_one x₀ with rfl | rfl <;> simp_all
          subst hx1
          rcases hsb.1 hnot1 with ⟨hr, hmem⟩
          have hmem' : IsTypeII (n + 1) (hankelExt n m (x₀ + 1) y) := by
            unfold IsTypeII; rw [hankelSq_succ_eq_symBorder]; exact hmem
          rw [hr]
          constructor
          · rintro ⟨hk, _⟩; exact Or.inr ⟨hk, rfl⟩
          · rintro (⟨_, h, _⟩ | ⟨hk, _⟩)
            · exact absurd h hx
            · exact ⟨hk, hmem'⟩
      rw [Finset.filter_congr (fun xy _ => hstep xy)]
      simp only [hII, not_false_eq_true, and_true, false_and, and_false, ↓reduceIte, add_zero, hfull]
      by_cases hk1 : Matrix.rank (hankelSq n m) + 1 = k
      · have hk2 : Matrix.rank (hankelSq n m) + 2 ≠ k := by omega
        simp only [hk1, hk2, true_and, false_and, or_false, ↓reduceIte, add_zero]
        have hEq : (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 =>
            xy.1 = x₀ ∧ xy.2 = dotProduct u₀ (colExt n m x₀) + 1) =
            {(x₀, dotProduct u₀ (colExt n m x₀) + 1)} := by
          ext ⟨x, y⟩; simp [Prod.ext_iff]
        rw [hEq, Finset.card_singleton]
      · by_cases hk2 : Matrix.rank (hankelSq n m) + 2 = k
        · simp only [hk1, hk2, false_and, true_and, false_or, ↓reduceIte, zero_add]
          have hEq : (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => xy.1 = x₀ + 1) =
              {(x₀ + 1, 0), (x₀ + 1, 1)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]
            rcases z2_eq_zero_or_one y with rfl | rfl <;> simp
          rw [hEq, Finset.card_pair]
          intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Prod.snd h
          exact absurd h01 (by decide)
        · simp [hk1, hk2]

/-- **Daykin's Exact Hankel Rank Spectrum Theorem (1960):**
For every `n : ℕ` (`(n+1) × (n+1)` binary Hankel matrices):
- `daykinCntI n 0 = 1`, `daykinCntII n 0 = 0`;
- for `1 ≤ k ≤ n`: `daykinCntI n k = 2 * 4^(k-1)` and `daykinCntII n k = 4^(k-1)`;
- `daykinCntI n (n+1) = 0` and `daykinCntII n (n+1) = 4^n`;
- for `k > n + 1`: `daykinCntI n k = 0` and `daykinCntII n k = 0`. -/
theorem daykin_exact_spectrum (n : ℕ) :
    daykinCntI n 0 = 1 ∧ daykinCntII n 0 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ n → daykinCntI n k = 2 * 4 ^ (k - 1) ∧ daykinCntII n k = 4 ^ (k - 1)) ∧
    daykinCntI n (n + 1) = 0 ∧ daykinCntII n (n + 1) = 4 ^ n ∧
    (∀ k, n + 1 < k → daykinCntI n k = 0 ∧ daykinCntII n k = 0) := by
  classical
  induction n with
  | zero =>
      have hrk0 : ∀ m : Fin 1 → ZMod 2, Matrix.rank (hankelSq 0 m) = if m 0 = 0 then 0 else 1 := by
        intro m
        rcases z2_eq_zero_or_one (m 0) with hm | hm
        · have h0 : (hankelSq 0 m).mulVecLin = 0 := by
            apply LinearMap.ext; intro x; ext i; fin_cases i
            simp [Matrix.mulVec, dotProduct, hankelSq, hm]
          unfold Matrix.rank; rw [h0, LinearMap.range_zero, finrank_bot]; simp [hm]
        · have htop : LinearMap.range (hankelSq 0 m).mulVecLin = ⊤ := by
            rw [eq_top_iff]; intro v _
            refine ⟨v, ?_⟩
            ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, hankelSq, hm]
          unfold Matrix.rank; rw [htop, finrank_top, Module.finrank_fin_fun]; simp [hm]
      have hII0 : ∀ m : Fin 1 → ZMod 2, IsTypeII 0 m ↔ m 0 = 1 := by
        intro m
        rcases z2_eq_zero_or_one (m 0) with hm | hm
        · have h0 : (hankelSq 0 m).mulVecLin = 0 := by
            apply LinearMap.ext; intro x; ext i; fin_cases i
            simp [Matrix.mulVec, dotProduct, hankelSq, hm]
          simp only [IsTypeII, h0, LinearMap.range_zero, Submodule.mem_bot, hm]
          constructor
          · intro h; have := congrFun h 0; simp [Fin.last] at this
          · intro h; exact absurd h (by decide)
        · have htop : LinearMap.range (hankelSq 0 m).mulVecLin = ⊤ := by
            rw [eq_top_iff]; intro v _
            refine ⟨v, ?_⟩; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, hankelSq, hm]
          simp [IsTypeII, htop, hm]
      have hcard_eq : ∀ b : ZMod 2, (Finset.univ.filter fun m : Fin 1 → ZMod 2 => m 0 = b).card = 1 := by
        intro b
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 => m 0 = b) = {fun _ => b} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; ext i; fin_cases i; exact h
          · intro h; rw [h]
        rw [hEq, Finset.card_singleton]
      refine ⟨?_, ?_, fun k h1 h0 => by omega, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
      · unfold daykinCntI
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 =>
            Matrix.rank (hankelSq 0 m) = 0 ∧ ¬ IsTypeII 0 m) =
            Finset.univ.filter fun m : Fin 1 → ZMod 2 => m 0 = 0 := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrk0, hII0]
          rcases z2_eq_zero_or_one (m 0) with h | h <;> simp [h]
        rw [hEq, hcard_eq 0]
      · unfold daykinCntII
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 =>
            Matrix.rank (hankelSq 0 m) = 0 ∧ IsTypeII 0 m) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hrk0, hII0]
          rcases z2_eq_zero_or_one (m 0) with h | h <;> simp [h]
        rw [hEq, Finset.card_empty]
      · unfold daykinCntI
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 =>
            Matrix.rank (hankelSq 0 m) = 1 ∧ ¬ IsTypeII 0 m) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hrk0, hII0]
          rcases z2_eq_zero_or_one (m 0) with h | h <;> simp [h]
        rw [hEq, Finset.card_empty]
      · unfold daykinCntII
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 =>
            Matrix.rank (hankelSq 0 m) = 1 ∧ IsTypeII 0 m) =
            Finset.univ.filter fun m : Fin 1 → ZMod 2 => m 0 = 1 := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrk0, hII0]
          rcases z2_eq_zero_or_one (m 0) with h | h <;> simp [h]
        rw [hEq, hcard_eq 1]; simp
      · unfold daykinCntI
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 =>
            Matrix.rank (hankelSq 0 m) = k ∧ ¬ IsTypeII 0 m) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hrk0]
          rcases z2_eq_zero_or_one (m 0) with h | h <;> simp [h] <;> omega
        rw [hEq, Finset.card_empty]
      · unfold daykinCntII
        have hEq : (Finset.univ.filter fun m : Fin 1 → ZMod 2 =>
            Matrix.rank (hankelSq 0 m) = k ∧ IsTypeII 0 m) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hrk0]
          rcases z2_eq_zero_or_one (m 0) with h | h <;> simp [h] <;> omega
        rw [hEq, Finset.card_empty]
  | succ n ih =>
      rcases ih with ⟨hI0, hII0, hmid, hItop, hIItop, hhi⟩
      have hfibI := daykin_fiber_I n
      have hfibII := daykin_fiber_II n
      -- Sum `hfibI` and `hfibII` over all `m : Fin (2*n + 1) → ZMod 2`!
      have hrecI : ∀ k : ℕ, daykinCntI (n + 1) k =
          daykinCntI n k + (if k = n + 1 then 2 * daykinCntII n (n + 1) else 0) := by
        intro k
        unfold daykinCntI
        rw [hankelExt_card_filter]
        simp_rw [hfibI k, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.card_filter]
        · by_cases hk : k = n + 1
          · subst hk; simp only [and_true, ↓reduceIte]
            have hfullII : ∀ m : Fin (2 * n + 1) → ZMod 2,
                Matrix.rank (hankelSq n m) = n + 1 → IsTypeII n m := by
              intro m hm
              have htop : LinearMap.range (hankelSq n m).mulVecLin = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hm)
              change _ ∈ LinearMap.range _; rw [htop]; exact Submodule.mem_top
            unfold daykinCntII
            rw [Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            by_cases hm : Matrix.rank (hankelSq n m) = n + 1
            · simp [hm, hfullII m hm]
            · simp [hm]
          · simp [hk]
      have hrecII : ∀ k : ℕ, daykinCntII (n + 1) k =
          (if 1 ≤ k then daykinCntI n (k - 1) else 0) +
          (if 2 ≤ k then 2 * daykinCntI n (k - 2) else 0) +
          (if 2 ≤ k ∧ k - 2 < n + 1 then 4 * daykinCntII n (k - 2) else 0) +
          (if k = n + 2 then 2 * daykinCntII n (n + 1) else 0) := by
        intro k
        unfold daykinCntII
        rw [hankelExt_card_filter]
        simp_rw [hfibII k, Finset.sum_add_distrib]
        congr 1; congr 1; congr 1
        · by_cases hk : 1 ≤ k
          · simp only [hk, ↓reduceIte]; unfold daykinCntI; rw [Finset.card_filter]
            apply Finset.sum_congr rfl; intro m _
            have hiff : (Matrix.rank (hankelSq n m) + 1 = k) ↔
                (Matrix.rank (hankelSq n m) = k - 1) := by omega
            simp [hiff]
          · simp only [hk, ↓reduceIte]; apply Finset.sum_eq_zero; intro m _; simp [show ¬ Matrix.rank (hankelSq n m) + 1 = k by omega]
        · by_cases hk : 2 ≤ k
          · simp only [hk, ↓reduceIte]; unfold daykinCntI; rw [Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            have hiff : (Matrix.rank (hankelSq n m) + 2 = k) ↔
                (Matrix.rank (hankelSq n m) = k - 2) := by omega
            simp only [hiff]; split_ifs <;> rfl
          · simp only [hk, ↓reduceIte]; apply Finset.sum_eq_zero; intro m _; simp [show ¬ Matrix.rank (hankelSq n m) + 2 = k by omega]
        · by_cases hk : 2 ≤ k ∧ k - 2 < n + 1
          · simp only [hk.1, hk.2, and_self, ↓reduceIte]; rw [Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            have hiff : (Matrix.rank (hankelSq n m) + 2 = k ∧ IsTypeII n m ∧
                Matrix.rank (hankelSq n m) < n + 1) ↔
                (Matrix.rank (hankelSq n m) = k - 2 ∧ IsTypeII n m) :=
              ⟨fun ⟨h1, h2, _⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2, by omega⟩⟩
            simp only [hiff]; split_ifs <;> rfl
          · simp only [hk, ↓reduceIte]; apply Finset.sum_eq_zero; intro m _
            have hno : ¬ (Matrix.rank (hankelSq n m) + 2 = k ∧ IsTypeII n m ∧
                Matrix.rank (hankelSq n m) < n + 1) := fun ⟨h1, _, h3⟩ => hk ⟨by omega, by omega⟩
            simp only [hno, ↓reduceIte]
        · by_cases hk : k = n + 2
          · subst hk; simp only [and_true, ↓reduceIte]
            have hfullII : ∀ m : Fin (2 * n + 1) → ZMod 2,
                Matrix.rank (hankelSq n m) = n + 1 → IsTypeII n m := by
              intro m hm
              have htop : LinearMap.range (hankelSq n m).mulVecLin = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hm)
              change _ ∈ LinearMap.range _; rw [htop]; exact Submodule.mem_top
            rw [Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            by_cases hm : Matrix.rank (hankelSq n m) = n + 1
            · simp [hm, hfullII m hm]
            · simp [hm]
          · simp [hk]
      -- Verify all 6 closed-form clauses for `n + 1`!
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrecI 0]; simp [hI0]
      · rw [hrecII 0]; simp
      · intro k hk1 hkn1
        constructor
        · rw [hrecI k]
          rcases Nat.eq_or_lt_of_le hkn1 with rfl | hlt
          · simp [hItop, hIItop]
          · simp only [show k ≠ n + 1 by omega, ↓reduceIte, add_zero]
            exact (hmid k hk1 (by omega)).1
        · rw [hrecII k]
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
          · simp [hI0]
          · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
            · -- `k = 2` (so `n ≥ 1`):
              have h1 : daykinCntI n 1 = 2 := by
                have := (hmid 1 le_rfl (by omega)).1; simpa using this
              simp only [show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, show 2 - 2 < n + 1 by omega,
                show (2 : ℕ) ≠ n + 2 by omega, and_self, ↓reduceIte, h1, hI0, hII0]
              norm_num
            · -- `3 ≤ k ≤ n + 1`:
              have hm1 := hmid (k - 1) (by omega) (by omega)
              have hm2 := hmid (k - 2) (by omega) (by omega)
              simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, show k - 2 < n + 1 by omega,
                show k ≠ n + 2 by omega, and_self, ↓reduceIte, add_zero, hm1.1, hm2.1, hm2.2]
              have hpow : 4 ^ (k - 1) = 4 * 4 ^ (k - 2) := by
                rw [← pow_succ']; congr 1; omega
              have hpow2 : 4 ^ (k - 2) = 4 * 4 ^ (k - 3) := by
                rw [← pow_succ']; congr 1; omega
              have heq1 : k - 1 - 1 = k - 2 := by omega
              have heq2 : k - 2 - 1 = k - 3 := by omega
              rw [heq1, heq2]
              omega
      · rw [hrecI (n + 2)]
        simp [(hhi (n + 2) (by omega)).1]
      · rw [hrecII (n + 2)]
        simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, Nat.add_sub_cancel,
          show n < n + 1 by omega, show n + 2 - 1 = n + 1 by omega, and_self, ↓reduceIte,
          hItop, hIItop, zero_add]
        cases n with
        | zero => simp [hI0, hII0]
        | succ m =>
            have hm := hmid (m + 1) (by omega) le_rfl
            rw [hm.1, hm.2]
            have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
            have hpow2 : 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by rw [pow_succ']
            simp only [Nat.add_sub_cancel]
            omega
      · intro k hk
        constructor
        · rw [hrecI k]
          simp only [show k ≠ n + 1 by omega, ↓reduceIte, add_zero]
          exact (hhi k (by omega)).1
        · rw [hrecII k]
          have h1 : daykinCntI n (k - 1) = 0 := (hhi (k - 1) (by omega)).1
          have h2 : daykinCntI n (k - 2) = 0 := by
            rcases Nat.eq_or_lt_of_le (show n + 1 ≤ k - 2 by omega) with hEq | hlt
            · rw [← hEq]; exact hItop
            · exact (hhi (k - 2) hlt).1
          simp [h1, h2, show ¬ k - 2 < n + 1 by omega, show k ≠ n + 2 by omega]

/-- **Daykin Exact Cumulative Count (`|H_n(≤ r)| = 4^r`):**
For ALL `1 ≤ n` and ALL `r < n`, the exact number of binary `n × n` Hankel matrices of rank `≤ r`
is **`4 ^ r`**! -/
theorem card_hankel_rank_le {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    open Classical in
    (Finset.univ.filter fun m : Fin (n + n - 1) → ZMod 2 =>
      Matrix.rank (hankelMat n n m) ≤ r).card = 4 ^ r := by
  classical
  cases n with
  | zero => omega
  | succ n' =>
      have hspec := daykin_exact_spectrum n'
      have hsum_eq : ∀ s ≤ n',
          (Finset.univ.filter fun m : Fin (2 * n' + 1) → ZMod 2 =>
            Matrix.rank (hankelSq n' m) ≤ s).card = 4 ^ s := by
        intro s hs
        induction s with
        | zero =>
            have hsplit : (Finset.univ.filter fun m : Fin (2 * n' + 1) → ZMod 2 =>
                Matrix.rank (hankelSq n' m) ≤ 0).card =
                daykinCntI n' 0 + daykinCntII n' 0 := by
              unfold daykinCntI daykinCntII
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, Nat.le_zero]
                tauto
              · rw [Finset.disjoint_filter]; intro m _ h1 h2; exact h1.2 h2.2
            rw [hsplit, hspec.1, hspec.2.1]; simp
        | succ s ih =>
            have hsplit : (Finset.univ.filter fun m : Fin (2 * n' + 1) → ZMod 2 =>
                Matrix.rank (hankelSq n' m) ≤ s + 1).card =
                (Finset.univ.filter fun m : Fin (2 * n' + 1) → ZMod 2 =>
                  Matrix.rank (hankelSq n' m) ≤ s).card +
                (daykinCntI n' (s + 1) + daykinCntII n' (s + 1)) := by
              unfold daykinCntI daykinCntII
              rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
              · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union]
                constructor
                · intro h
                  rcases Nat.eq_or_lt_of_le h with hEq | hlt
                  · right; by_cases hII : IsTypeII n' m
                    · right; exact ⟨hEq, hII⟩
                    · left; exact ⟨hEq, hII⟩
                  · left; omega
                · rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
              · rw [Finset.disjoint_left]; intro m hm1 hm2
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
                rcases hm2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
              · rw [Finset.disjoint_filter]; intro m _ h1 h2; exact h1.2 h2.2
            rw [hsplit, ih (by omega)]
            have hm := hspec.2.2.1 (s + 1) (by omega) hs
            rw [hm.1, hm.2, Nat.add_sub_cancel]
            rw [pow_succ']; ring
      have hcast : (Finset.univ.filter fun m : Fin ((n' + 1) + (n' + 1) - 1) → ZMod 2 =>
            Matrix.rank (hankelMat (n' + 1) (n' + 1) m) ≤ r).card =
          (Finset.univ.filter fun m : Fin (2 * n' + 1) → ZMod 2 =>
            Matrix.rank (hankelSq n' m) ≤ r).card := by
        refine Finset.card_bij (fun m _ => fun k => m ⟨k.1, by omega⟩)
          (fun m hm => ?_)
          (fun m₁ _ m₂ _ h => by
            ext k; have := congrFun h ⟨k.1, by omega⟩; exact this)
          (fun m hm => ⟨fun k => m ⟨k.1, by omega⟩, ?_, by ext k; rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          have hmat : hankelSq n' (fun k : Fin (2 * n' + 1) => m ⟨k.1, by omega⟩) =
              hankelMat (n' + 1) (n' + 1) m := by ext i j; rfl
          rw [hmat]; exact hm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          have hmat : hankelMat (n' + 1) (n' + 1) (fun k : Fin ((n' + 1) + (n' + 1) - 1) => m ⟨k.1, by omega⟩) =
              hankelSq n' m := by ext i j; rfl
          rw [hmat]; exact hm
      rw [hcast]
      exact hsum_eq r (by omega)

/-! ### 6.2 Arbitrary-Depth Non-Bilinear `deg ≤ 2` / Degree-`≥ 3` Gate Decomposition via Theorem 62.1 -/

/-- Hamming weight of a binary vector `v : Fin m → ZMod 2`. -/
def hammingWeight {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin m => v i ≠ 0).card

lemma hammingWeight_add_le {m : ℕ} (u v : Fin m → ZMod 2) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  have hsub : (Finset.univ.filter fun i : Fin m => (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin m => u i ≠ 0) ∪
      (Finset.univ.filter fun i : Fin m => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra h; push Not at h
    rw [h.1, h.2, add_zero] at hi; exact hi rfl
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Number of gates in an `MCProgram` that touch degree `≥ 3` (either an input or the output
of the `AND` gate fails `IsQuad`). For an arbitrary-depth non-bilinear `deg ≤ 2` circuit
(every intermediate wire has ANF degree `≤ 2`), `deg3GateCount = 0`. -/
noncomputable def MCProgram.deg3GateCount {d : ℕ} : {m : ℕ} → MCProgram d m → ℕ
  | _, .nil => 0
  | _, .snoc prev gate =>
      open Classical in
      let u : F2Fun (Fin d → ZMod 2) :=
        fun x => boolToZ2 (gate.left.eval (prev.evalWires (fun j => z2ToBool (x j))))
      let v : F2Fun (Fin d → ZMod 2) :=
        fun x => boolToZ2 (gate.right.eval (prev.evalWires (fun j => z2ToBool (x j))))
      prev.deg3GateCount + (if IsQuad u ∧ IsQuad v ∧ IsQuad (u * v) then 0 else 1)

lemma MCProgram.deg3GateCount_le {d m : ℕ} (P : MCProgram d m) : P.deg3GateCount ≤ m := by
  induction P with
  | nil => exact le_rfl
  | @snoc k prev gate ih =>
      unfold MCProgram.deg3GateCount
      dsimp only
      split_ifs <;> omega

/-- An arbitrary-depth non-bilinear `deg ≤ 2` circuit: every wire has ANF degree `≤ 2`. -/
def IsDeg2Program {d m : ℕ} (P : MCProgram d m) : Prop :=
  ∀ i : Fin (d + m),
    IsQuad (fun x : Fin d → ZMod 2 => boolToZ2 (P.evalWires (fun j => z2ToBool (x j)) i))

lemma MCProgram.deg3GateCount_eq_zero_of_isDeg2 {d m : ℕ} {P : MCProgram d m}
    (h : IsDeg2Program P) : P.deg3GateCount = 0 := by
  induction P with
  | nil => rfl
  | @snoc k prev gate ih =>
      have hprev : IsDeg2Program prev := by
        intro i
        have hi := h i.castSucc
        simpa [MCProgram.evalWires] using hi
      have hih := ih hprev
      have hprev_quad : ∀ i : Fin (d + k),
          (fun x : Fin d → ZMod 2 => boolToZ2 (prev.evalWires (fun j => z2ToBool (x j)) i)) ∈
            quadSubspace (Fin d → ZMod 2) := hprev
      have hu : IsQuad (fun x : Fin d → ZMod 2 =>
          boolToZ2 (gate.left.eval (prev.evalWires (fun j => z2ToBool (x j))))) :=
        mcAffine_eval_mem (affineSubspace_le_quadSubspace _) prev.evalWires hprev_quad gate.left
      have hv : IsQuad (fun x : Fin d → ZMod 2 =>
          boolToZ2 (gate.right.eval (prev.evalWires (fun j => z2ToBool (x j))))) :=
        mcAffine_eval_mem (affineSubspace_le_quadSubspace _) prev.evalWires hprev_quad gate.right
      have huv : IsQuad ((fun x : Fin d → ZMod 2 =>
          boolToZ2 (gate.left.eval (prev.evalWires (fun j => z2ToBool (x j))))) *
          (fun x : Fin d → ZMod 2 =>
          boolToZ2 (gate.right.eval (prev.evalWires (fun j => z2ToBool (x j)))))) := by
        have hlast := h (Fin.last (d + k))
        have hEq : (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) (Fin.last (d + k)))) =
            (fun x : Fin d → ZMod 2 =>
              boolToZ2 (gate.left.eval (prev.evalWires (fun j => z2ToBool (x j))))) *
            (fun x : Fin d → ZMod 2 =>
              boolToZ2 (gate.right.eval (prev.evalWires (fun j => z2ToBool (x j))))) := by
          funext x; simp [MCProgram.evalWires]
        rw [← hEq]; exact hlast
      conv_lhs => unfold MCProgram.deg3GateCount; dsimp only
      simp only [hu, hv, huv, and_self, ↓reduceIte, hih, add_zero]

/-- **Structural Gate Decomposition via Theorem 62.1 (`sharp_quad_prod_rigidity`):**
For ANY unrestricted `MCProgram d m` with `m_hi := P.deg3GateCount` and `m_low := m - m_hi`,
there exist `m_low` rank-`≤ 2` quadratic generators `q : Fin m_low → F2Fun (Fin d → ZMod 2)`
and `m_hi` arbitrary functions `h : Fin m_hi → F2Fun (Fin d → ZMod 2)` such that every wire of `P`
lies in `Aff ⊔ span(q) ⊔ span(h)`. -/
theorem mcProgram_rk2_deg3_decomposition {d m : ℕ} (P : MCProgram d m) :
    ∃ (q : Fin (m - P.deg3GateCount) → F2Fun (Fin d → ZMod 2))
      (hq : ∀ t, IsQuad (q t))
      (_hrk : ∀ t, quadRank (hq t) ≤ 2)
      (h : Fin P.deg3GateCount → F2Fun (Fin d → ZMod 2)),
      ∀ i : Fin (d + m),
        (fun x : Fin d → ZMod 2 => boolToZ2 (P.evalWires (fun j => z2ToBool (x j)) i)) ∈
          (affineSubspace (Fin d → ZMod 2)) ⊔
            Submodule.span (ZMod 2) (Set.range q) ⊔
            Submodule.span (ZMod 2) (Set.range h) := by
  classical
  induction P with
  | nil =>
      refine ⟨Fin.elim0, fun t => t.elim0, fun t => t.elim0, Fin.elim0, fun i => ?_⟩
      apply Submodule.mem_sup_left; apply Submodule.mem_sup_left
      refine ⟨LinearMap.proj (Fin.cast (Nat.add_zero d) i), 0, fun x => ?_⟩
      simp [MCProgram.evalWires]
  | @snoc k prev gate ih =>
      rcases ih with ⟨q, hq, hrk, h, hwires⟩
      let Wprev := (affineSubspace (Fin d → ZMod 2)) ⊔
        Submodule.span (ZMod 2) (Set.range q) ⊔
        Submodule.span (ZMod 2) (Set.range h)
      have hAffW : affineSubspace (Fin d → ZMod 2) ≤ Wprev := le_trans le_sup_left le_sup_left
      let u : F2Fun (Fin d → ZMod 2) :=
        fun x => boolToZ2 (gate.left.eval (prev.evalWires (fun j => z2ToBool (x j))))
      let v : F2Fun (Fin d → ZMod 2) :=
        fun x => boolToZ2 (gate.right.eval (prev.evalWires (fun j => z2ToBool (x j))))
      have huW : u ∈ Wprev := mcAffine_eval_mem hAffW prev.evalWires hwires gate.left
      have hvW : v ∈ Wprev := mcAffine_eval_mem hAffW prev.evalWires hwires gate.right
      have hle_k : prev.deg3GateCount ≤ k := prev.deg3GateCount_le
      have hlast_eq : (fun x : Fin d → ZMod 2 =>
          boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) (Fin.last (d + k)))) =
          u * v := by funext x; simp [MCProgram.evalWires, u, v]
      by_cases hquad : IsQuad u ∧ IsQuad v ∧ IsQuad (u * v)
      · have hcnt : (MCProgram.snoc prev gate).deg3GateCount = prev.deg3GateCount := by
          conv_lhs => unfold MCProgram.deg3GateCount; dsimp only
          change prev.deg3GateCount + (if IsQuad u ∧ IsQuad v ∧ IsQuad (u * v) then 0 else 1) = prev.deg3GateCount
          simp only [hquad.1, hquad.2.1, hquad.2.2, and_self, ↓reduceIte, add_zero]
        have hlow : (k + 1) - (MCProgram.snoc prev gate).deg3GateCount =
            (k - prev.deg3GateCount) + 1 := by omega
        -- By Theorem 62.1 (`sharp_quad_prod_rigidity`), EITHER `u * v ∈ Wprev` (append `0`) OR `quadRank(u * v) ≤ 2` (append `u * v`)!
        let newQ : F2Fun (Fin d → ZMod 2) :=
          if u * v ∈ Wprev then 0 else u * v
        have hnewQ_quad : IsQuad newQ := by
          dsimp only [newQ]; split_ifs
          · exact isQuad_zero
          · exact hquad.2.2
        have hnewQ_rk : quadRank hnewQ_quad ≤ 2 := by
          by_cases hmem : u * v ∈ Wprev
          · have h0 : polarForm hnewQ_quad = 0 := by
              apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
              simp [polarForm, polarVal, newQ, hmem]
            rw [quadRank, (altRank_eq_zero_iff _).mpr h0]; exact Nat.zero_le 2
          · have hEq : newQ = u * v := by simp [newQ, hmem]
            rw [quadRank_congr hnewQ_quad hquad.2.2 hEq]
            rcases sharp_quad_prod_rigidity hquad.1 hquad.2.1 hquad.2.2 with
              h0 | hu1 | hv1 | hxor | hrk2
            · exfalso; apply hmem; rw [h0]; exact Submodule.zero_mem _
            · exfalso; apply hmem; rw [hu1]; exact huW
            · exfalso; apply hmem; rw [hv1]; exact hvW
            · exfalso; apply hmem; rw [hxor]
              exact Submodule.add_mem _ (Submodule.add_mem _ huW hvW)
                (hAffW ⟨0, 1, fun _ => by simp⟩)
            · exact hrk2
        let q' : Fin ((k + 1) - (MCProgram.snoc prev gate).deg3GateCount) → F2Fun (Fin d → ZMod 2) :=
          fun t => if ht : t.1 < k - prev.deg3GateCount then q ⟨t.1, ht⟩ else newQ
        let h' : Fin (MCProgram.snoc prev gate).deg3GateCount → F2Fun (Fin d → ZMod 2) :=
          fun t => h ⟨t.1, by omega⟩
        have hq' : ∀ t, IsQuad (q' t) := fun t => by
          dsimp only [q']; split_ifs with ht
          · exact hq ⟨t.1, ht⟩
          · exact hnewQ_quad
        have hrk' : ∀ t, quadRank (hq' t) ≤ 2 := fun t => by
          by_cases ht : t.1 < k - prev.deg3GateCount
          · have h1 : q' t = q ⟨t.1, ht⟩ := by simp [q', ht]
            rw [quadRank_congr (hq' t) (hq ⟨t.1, ht⟩) h1]; exact hrk ⟨t.1, ht⟩
          · have h1 : q' t = newQ := by simp [q', ht]
            rw [quadRank_congr (hq' t) hnewQ_quad h1]; exact hnewQ_rk
        have hWprev_le : Wprev ≤ (affineSubspace (Fin d → ZMod 2)) ⊔
            Submodule.span (ZMod 2) (Set.range q') ⊔
            Submodule.span (ZMod 2) (Set.range h') := by
          apply sup_le
          · apply sup_le (le_trans le_sup_left le_sup_left)
            rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            apply Submodule.mem_sup_left; apply Submodule.mem_sup_right
            refine Submodule.subset_span ⟨⟨t.1, by omega⟩, ?_⟩
            simp [q', t.isLt]
          · rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            apply Submodule.mem_sup_right
            refine Submodule.subset_span ⟨⟨t.1, by omega⟩, rfl⟩
        refine ⟨q', hq', hrk', h', fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · change (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) (Fin.last (d + k)))) ∈ _
          rw [hlast_eq]
          by_cases hmem : u * v ∈ Wprev
          · exact hWprev_le hmem
          · apply Submodule.mem_sup_left; apply Submodule.mem_sup_right
            refine Submodule.subset_span ⟨⟨k - prev.deg3GateCount, by omega⟩, ?_⟩
            simp [q', newQ, hmem]
        · intro j
          have hj : (fun x : Fin d → ZMod 2 =>
              boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun r => z2ToBool (x r)) j.castSucc)) =
              (fun x : Fin d → ZMod 2 =>
                boolToZ2 (prev.evalWires (fun r => z2ToBool (x r)) j)) := by
            funext x; simp [MCProgram.evalWires]
          rw [hj]; exact hWprev_le (hwires j)
      · have hcnt : (MCProgram.snoc prev gate).deg3GateCount = prev.deg3GateCount + 1 := by
          conv_lhs => unfold MCProgram.deg3GateCount; dsimp only
          change prev.deg3GateCount + (if IsQuad u ∧ IsQuad v ∧ IsQuad (u * v) then 0 else 1) = prev.deg3GateCount + 1
          simp only [hquad, ↓reduceIte]
        let q' : Fin ((k + 1) - (MCProgram.snoc prev gate).deg3GateCount) → F2Fun (Fin d → ZMod 2) :=
          fun t => q ⟨t.1, by omega⟩
        let h' : Fin (MCProgram.snoc prev gate).deg3GateCount → F2Fun (Fin d → ZMod 2) :=
          fun t => if ht : t.1 < prev.deg3GateCount then h ⟨t.1, ht⟩ else u * v
        have hq' : ∀ t, IsQuad (q' t) := fun t => hq ⟨t.1, by omega⟩
        have hrk' : ∀ t, quadRank (hq' t) ≤ 2 := fun t => hrk ⟨t.1, by omega⟩
        have hWprev_le : Wprev ≤ (affineSubspace (Fin d → ZMod 2)) ⊔
            Submodule.span (ZMod 2) (Set.range q') ⊔
            Submodule.span (ZMod 2) (Set.range h') := by
          apply sup_le
          · apply sup_le (le_trans le_sup_left le_sup_left)
            rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            apply Submodule.mem_sup_left; apply Submodule.mem_sup_right
            exact Submodule.subset_span ⟨⟨t.1, by omega⟩, rfl⟩
          · rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            apply Submodule.mem_sup_right
            refine Submodule.subset_span ⟨⟨t.1, by omega⟩, ?_⟩
            simp [h', t.isLt]
        refine ⟨q', hq', hrk', h', fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · change (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun j => z2ToBool (x j)) (Fin.last (d + k)))) ∈ _
          rw [hlast_eq]
          apply Submodule.mem_sup_right
          refine Submodule.subset_span ⟨⟨prev.deg3GateCount, by omega⟩, ?_⟩
          simp [h']
        · intro j
          have hj : (fun x : Fin d → ZMod 2 =>
              boolToZ2 ((MCProgram.snoc prev gate).evalWires (fun r => z2ToBool (x r)) j.castSucc)) =
              (fun x : Fin d → ZMod 2 =>
                boolToZ2 (prev.evalWires (fun r => z2ToBool (x r)) j)) := by
            funext x; simp [MCProgram.evalWires]
          rw [hj]; exact hWprev_le (hwires j)

/-- Helper: `hankelMat n n m` has the exact same rank as `hankelOnBox ⊤ ⊤ m`. -/
lemma hankelMat_rank_eq_hankelOnBox_top {n : ℕ} (m : Fin (n + n - 1) → ZMod 2) :
    Matrix.rank (hankelMat n n m) =
      Module.finrank (ZMod 2) (LinearMap.range (hankelOnBox (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤ m)) := by
  let H := hankelOnBox (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤ m
  let eOut : ((⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun φ i => φ ⟨Pi.single i 1, Submodule.mem_top⟩
      invFun := fun v =>
        { toFun := fun b => ∑ j : Fin n, v j * b.1 j
          map_add' := fun b₁ b₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r b => by simp [Finset.mul_sum, mul_left_comm] }
      left_inv := fun φ => by
        apply LinearMap.ext; rintro ⟨b, _⟩
        have hb : (⟨b, Submodule.mem_top⟩ : ↥(⊤ : Submodule (ZMod 2) (Fin n → ZMod 2))) =
            ∑ j : Fin n, b j • ⟨Pi.single j 1, Submodule.mem_top⟩ := by
          apply Subtype.ext; ext i; simp [Finset.sum_apply, Pi.single_apply]
        change ∑ j : Fin n, φ ⟨Pi.single j 1, Submodule.mem_top⟩ * b j = φ ⟨b, Submodule.mem_top⟩
        conv_rhs => rw [hb, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_smul, smul_eq_mul, mul_comm]
      right_inv := fun v => by
        ext i
        change ∑ j : Fin n, v j * (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j = v i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : (hankelMat n n m).mulVecLin =
      (eOut.toLinearMap.comp H).comp Submodule.topEquiv.symm.toLinearMap := by
    apply LinearMap.ext; intro b; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hankelMat, LinearMap.comp_apply,
      LinearEquiv.coe_coe, eOut, LinearMap.coe_mk, AddHom.coe_mk, H,
      hankelOnBox, mulInner, Submodule.topEquiv]
    change ∑ j : Fin n, m ⟨i.1 + j.1, _⟩ * b j =
      ∑ k : Fin (n + n - 1), m k * (vecToPoly n b * vecToPoly n (Pi.single i 1)).coeff k.1
    rw [vecToPoly_single, mul_comm (vecToPoly n b)]
    have hcoeff : ∀ k : Fin (n + n - 1),
        (Polynomial.X ^ i.1 * vecToPoly n b).coeff k.1 =
          if h : i.1 ≤ k.1 ∧ k.1 - i.1 < n then b ⟨k.1 - i.1, h.2⟩ else 0 := by
      intro k
      rw [Polynomial.coeff_X_pow_mul', vecToPoly_coeff]
      split_ifs with h1 h2 <;> simp_all
    simp_rw [hcoeff]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + n - 1) => i.1 ≤ k.1 ∧ k.1 - i.1 < n)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + n - 1) => ¬ (i.1 ≤ k.1 ∧ k.1 - i.1 < n)),
        m k * (if h : i.1 ≤ k.1 ∧ k.1 - i.1 < n then b ⟨k.1 - i.1, h.2⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k hk => ⟨k.1 - i.1, (Finset.mem_filter.mp hk).2.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := (Finset.mem_filter.mp hk₁).2.1
        have h2 := (Finset.mem_filter.mp hk₂).2.1
        have hv : k₁.1 - i.1 = k₂.1 - i.1 := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk => by
        have h1 := (Finset.mem_filter.mp hk).2
        simp only [h1]
        congr 2; apply Fin.ext; dsimp only; omega)
  unfold Matrix.rank
  rw [hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq]

/-- **Linear-Code Extraction from ANY Unrestricted `MCCircuit` Computing `Mul_n`:**
For any `n ≥ 1` and any circuit `C : MCCircuit (n + n) (n + n - 1)` computing `polyMulF2Sym n`,
with `m_hi := C.prog.deg3GateCount` and `m_low := C.mcSize - m_hi`, there exists a binary linear
code `C_code ≤ (Fin m_low → ZMod 2)` such that:
1. `2 * n - 1 ≤ Module.finrank (ZMod 2) C_code + m_hi`, AND
2. For ALL `r < n`, `(Finset.univ.filter fun v : Fin m_low → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ r).card ≤ 4 ^ r`! -/
theorem circuit_to_hankel_weight_code {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    open Classical in
    let m_hi := C.prog.deg3GateCount
    let m_low := C.mcSize - m_hi
    ∃ C_code : Submodule (ZMod 2) (Fin m_low → ZMod 2),
      2 * n - 1 ≤ Module.finrank (ZMod 2) C_code + m_hi ∧
      ∀ r < n, (Finset.univ.filter fun v : Fin m_low → ZMod 2 =>
        v ∈ C_code ∧ hammingWeight v ≤ r).card ≤ 4 ^ r := by
  classical
  intro m_hi m_low
  rcases mcProgram_rk2_deg3_decomposition C.prog with ⟨q, hq, hrk, h, hwires⟩
  let Aff := affineSubspace (Fin (n + n) → ZMod 2)
  let Qspan := Submodule.span (ZMod 2) (Set.range q)
  let Hspan := Submodule.span (ZMod 2) (Set.range h)
  let Lspace := Aff ⊔ Qspan
  let Qmap : (Fin (n + n - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun (Fin (n + n) → ZMod 2) :=
    (pullAff 0 (splitPairEquiv n n).toLinearMap).comp (mulQuad n n)
  -- Every `Qmap m` lies in `Lspace ⊔ Hspan`:
  have hQ_le : LinearMap.range Qmap ≤ Lspace ⊔ Hspan := by
    rintro _ ⟨m, rfl⟩
    have hEq : Qmap m = ∑ k : Fin (n + n - 1), m k •
        (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (polyMulF2Sym n (fun i => z2ToBool (x i)) k)) := by
      funext x
      simp only [Qmap, LinearMap.comp_apply, pullAff, mulQuad, mulInner, LinearMap.coe_mk,
        AddHom.coe_mk, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [polyMulF2_eq_mulQuad_coord]; rfl
    rw [hEq]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have hk_eq : (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (polyMulF2Sym n (fun i => z2ToBool (x i)) k)) =
        (fun x : Fin (n + n) → ZMod 2 => boolToZ2 ((C.outputs k).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
      funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) k).symm
    rw [hk_eq]
    exact mcAffine_eval_mem (le_trans le_sup_left le_sup_left) C.prog.evalWires hwires (C.outputs k)
  -- `Qmap` is injective modulo `Aff`:
  have hQ_not_aff : ∀ m : Fin (n + n - 1) → ZMod 2, m ≠ 0 → Qmap m ∉ Aff := by
    intro m hm hAff
    have hex : ∃ k : Fin (n + n - 1), m k = 1 := by
      by_contra h0; push Not at h0; apply hm; ext k
      rcases z2_eq_zero_or_one (m k) with h0' | h1'
      · exact h0'
      · exact absurd h1' (h0 k)
    rcases hex with ⟨k, hk⟩
    let i0 : Fin n := ⟨min k.1 (n - 1), by omega⟩
    let j0 : Fin n := ⟨k.1 - min k.1 (n - 1), by have := k.isLt; omega⟩
    have hij : i0.1 + j0.1 = k.1 := by dsimp [i0, j0]; omega
    let x1 := (splitPairEquiv n n).symm (Pi.single i0 1, 0)
    let x2 := (splitPairEquiv n n).symm (0, Pi.single j0 1)
    have h0 := polarVal_zero_of_mem_affine hAff x1 x2
    have hval : polarVal (Qmap m) x1 x2 = m k := by
      have hp := pullAff_polarVal 0 (splitPairEquiv n n).toLinearMap (mulQuad_isQuad n n m) x1 x2
      change polarVal (Qmap m) x1 x2 = polarVal (mulQuad n n m) (splitPairEquiv n n x1) (splitPairEquiv n n x2) at hp
      rw [hp, mulQuad_polarVal]
      have hx1 : splitPairEquiv n n x1 = (Pi.single i0 1, 0) := (splitPairEquiv n n).apply_symm_apply _
      have hx2 : splitPairEquiv n n x2 = (0, Pi.single j0 1) := (splitPairEquiv n n).apply_symm_apply _
      rw [hx1, hx2]
      simp only [map_zero, mul_zero, add_zero, vecToPoly_single, ← pow_add, hij,
        mulInner, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; have hne : r.1 ≠ k.1 := fun h => hrk (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hval, hk] at h0; exact absurd h0 (by decide)
  -- Quotient out `Lspace` to obtain `M0 := { m | Qmap m ∈ Lspace }` of dim `≥ (2n - 1) - m_hi`:
  let π := (Submodule.mkQ Lspace).comp Qmap
  let M0 := LinearMap.ker π
  have hM0_dim : 2 * n - 1 ≤ Module.finrank (ZMod 2) M0 + m_hi := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [Module.finrank_fin_fun] at hrn
    let genH0 : (Fin m_hi → ZMod 2) →ₗ[ZMod 2] F2Fun (Fin (n + n) → ZMod 2) :=
      { toFun := fun v => ∑ t : Fin m_hi, v t • h t
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    let genH : (Fin m_hi → ZMod 2) →ₗ[ZMod 2] (F2Fun (Fin (n + n) → ZMod 2) ⧸ Lspace) :=
      (Submodule.mkQ Lspace).comp genH0
    have hπ_le : LinearMap.range π ≤ LinearMap.range genH := by
      rintro _ ⟨m, rfl⟩
      have hm : Qmap m ∈ Lspace ⊔ Hspan := hQ_le ⟨m, rfl⟩
      rcases Submodule.mem_sup.mp hm with ⟨l, hl, g, hg, hEq⟩
      have hg_mem : Submodule.mkQ Lspace g ∈ LinearMap.range genH := by
        clear hEq hl hm
        induction hg using Submodule.span_induction with
        | mem z hz =>
            rcases hz with ⟨t, rfl⟩
            refine ⟨Pi.single t 1, ?_⟩
            simp only [genH, genH0, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            congr 1
            rw [Finset.sum_eq_single t]
            · simp
            · intro j _ hjt; simp [Pi.single_eq_of_ne hjt]
            · intro h; exact absurd (Finset.mem_univ t) h
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add g₁ g₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul r g₁ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
      have hmk : π m = Submodule.mkQ Lspace g := by
        change Submodule.mkQ Lspace (Qmap m) = _
        have hl0 : Submodule.mkQ Lspace l = 0 :=
          LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hl)
        rw [← hEq, map_add, hl0, zero_add]
      rw [hmk]; exact hg_mem
    have h1 := Submodule.finrank_mono hπ_le
    have h2 : Module.finrank (ZMod 2) (LinearMap.range genH) ≤ m_hi := by
      simpa using LinearMap.finrank_range_le genH
    change Module.finrank (ZMod 2) (LinearMap.range π) + Module.finrank (ZMod 2) M0 = n + n - 1 at hrn
    omega
  -- Construct a section of `Gq : (Fin m_low → ZMod 2) →ₗ (F2Fun ⧸ Aff)` on `M0`:
  let Gq : (Fin m_low → ZMod 2) →ₗ[ZMod 2] F2Fun (Fin (n + n) → ZMod 2) :=
    { toFun := fun v => ∑ t : Fin m_low, v t • q t
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  let φ : (Fin m_low → ZMod 2) →ₗ[ZMod 2] (F2Fun (Fin (n + n) → ZMod 2) ⧸ Aff) :=
    (Submodule.mkQ Aff).comp Gq
  rcases Submodule.exists_isCompl (LinearMap.ker φ) with ⟨S_sec, hS_sec⟩
  let φ_res : ↥S_sec →ₗ[ZMod 2] LinearMap.range φ :=
    { toFun := fun v => ⟨φ v.1, ⟨v.1, rfl⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add φ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul φ _ _ }
  have hφ_bij : Function.Bijective φ_res := by
    constructor
    · intro a b hab
      have h0 : φ (a.1 - b.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hab)
      have hmem : a.1 - b.1 ∈ LinearMap.ker φ ⊓ S_sec :=
        ⟨h0, Submodule.sub_mem S_sec a.2 b.2⟩
      rw [hS_sec.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · rintro ⟨_, ⟨v, rfl⟩⟩
      have htop : v ∈ LinearMap.ker φ ⊔ S_sec := by rw [hS_sec.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨k, hk, s, hs, rfl⟩
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      change φ s = φ (k + s)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let φ_inv : LinearMap.range φ ≃ₗ[ZMod 2] ↥S_sec := (LinearEquiv.ofBijective φ_res hφ_bij).symm
  have hM0_in_φ : ∀ m ∈ M0, Submodule.mkQ Aff (Qmap m) ∈ LinearMap.range φ := by
    intro m hm
    have hL : Qmap m ∈ Lspace := (Submodule.Quotient.mk_eq_zero Lspace).mp hm
    rcases Submodule.mem_sup.mp hL with ⟨a, ha, g, hg, hEq⟩
    have hg_mem : Submodule.mkQ Aff g ∈ LinearMap.range φ := by
      clear hEq ha hL hm
      induction hg using Submodule.span_induction with
      | mem z hz =>
          rcases hz with ⟨t, rfl⟩
          refine ⟨Pi.single t 1, ?_⟩
          simp only [φ, Gq, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          rw [Finset.sum_eq_single t]
          · simp
          · intro j _ hjt; simp [Pi.single_eq_of_ne hjt]
          · intro h; exact absurd (Finset.mem_univ t) h
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add g₁ g₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
      | smul r g₁ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
    rw [← hEq, map_add]
    change Submodule.Quotient.mk a + Submodule.Quotient.mk g ∈ LinearMap.range φ
    rw [(Submodule.Quotient.mk_eq_zero Aff).mpr ha, zero_add]
    exact hg_mem
  let enc : ↥M0 →ₗ[ZMod 2] (Fin m_low → ZMod 2) :=
    { toFun := fun m => (φ_inv ⟨Submodule.mkQ Aff (Qmap m.1), hM0_in_φ m.1 m.2⟩).1
      map_add' := fun a b => by
        have h1 : (⟨Submodule.mkQ Aff (Qmap (a.1 + b.1)), hM0_in_φ _ (Submodule.add_mem M0 a.2 b.2)⟩ : LinearMap.range φ) =
            ⟨Submodule.mkQ Aff (Qmap a.1), hM0_in_φ a.1 a.2⟩ +
            ⟨Submodule.mkQ Aff (Qmap b.1), hM0_in_φ b.1 b.2⟩ := by
          apply Subtype.ext; simp [map_add]
        change (φ_inv ⟨Submodule.mkQ Aff (Qmap (a.1 + b.1)), hM0_in_φ _ (Submodule.add_mem M0 a.2 b.2)⟩).1 = _
        rw [h1, map_add]; rfl
      map_smul' := fun r a => by
        have h1 : (⟨Submodule.mkQ Aff (Qmap (r • a.1)), hM0_in_φ _ (Submodule.smul_mem M0 r a.2)⟩ : LinearMap.range φ) =
            r • ⟨Submodule.mkQ Aff (Qmap a.1), hM0_in_φ a.1 a.2⟩ := by
          apply Subtype.ext; simp [map_smul]
        change (φ_inv ⟨Submodule.mkQ Aff (Qmap (r • a.1)), hM0_in_φ _ (Submodule.smul_mem M0 r a.2)⟩).1 = _
        rw [h1, map_smul]; rfl }
  have henc_cong : ∀ m : ↥M0, Qmap m.1 + Gq (enc m) ∈ Aff := by
    intro m
    have hφ_eq : φ (enc m) = Submodule.mkQ Aff (Qmap m.1) := by
      have h1 := (LinearEquiv.ofBijective φ_res hφ_bij).apply_symm_apply
        ⟨Submodule.mkQ Aff (Qmap m.1), hM0_in_φ m.1 m.2⟩
      exact congrArg Subtype.val h1
    have h0 : Submodule.mkQ Aff (Qmap m.1 + Gq (enc m)) = 0 := by
      rw [map_add]; change Submodule.mkQ Aff (Qmap m.1) + φ (enc m) = 0
      rw [hφ_eq, mod_z2_add_self]
    exact (Submodule.Quotient.mk_eq_zero Aff).mp h0
  have henc_inj : Function.Injective enc := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    apply Subtype.ext
    by_contra hne
    have hAff := henc_cong m
    rw [hm, map_zero, add_zero] at hAff
    exact hQ_not_aff m.1 hne hAff
  -- Rank-weight bound: for every `m : ↥M0`, `Matrix.rank (hankelMat n n m.1) ≤ hammingWeight (enc m)`!
  have hrk_le_wt : ∀ m : ↥M0, Matrix.rank (hankelMat n n m.1) ≤ hammingWeight (enc m) := by
    intro m
    have hQm_quad : IsQuad (Qmap m.1) := pullAff_isQuad 0 (splitPairEquiv n n).toLinearMap (mulQuad_isQuad n n m.1)
    have hGq_quad : IsQuad (Gq (enc m)) := by
      change IsQuad (∑ t : Fin m_low, enc m t • q t)
      have hmem : ∑ t : Fin m_low, enc m t • q t ∈ quadSubspace (Fin (n + n) → ZMod 2) :=
        Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hq t)
      exact hmem
    have hpol_eq : polarForm hQm_quad = polarForm hGq_quad := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      have h0 := polarVal_zero_of_mem_affine (henc_cong m) x y
      rw [polarVal_add] at h0
      exact (z2_eq_iff_add_eq_zero _ _).mpr h0
    -- Bound `quadRank hGq_quad ≤ 2 * hammingWeight (enc m)` by induction on support:
    have hGq_rk : quadRank hGq_quad ≤ 2 * hammingWeight (enc m) := by
      have hsub : ∀ (S : Finset (Fin m_low)),
          let fS : F2Fun (Fin (n + n) → ZMod 2) := ∑ t ∈ S, enc m t • q t
          have hfS : IsQuad fS := Submodule.sum_mem (quadSubspace _) fun t _ =>
            Submodule.smul_mem (quadSubspace _) _ (hq t)
          quadRank hfS ≤ 2 * (S.filter fun t => enc m t ≠ 0).card := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            dsimp only
            have hf0 : IsQuad (∑ t ∈ (∅ : Finset (Fin m_low)), enc m t • q t) :=
              Submodule.sum_mem (quadSubspace _) fun t _ =>
                Submodule.smul_mem (quadSubspace _) (enc m t) (hq t)
            have h0 : polarForm hf0 = 0 := by
              apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
              simp [polarForm, polarVal]
            unfold quadRank
            rw [(altRank_eq_zero_iff _).mpr h0]
            exact Nat.zero_le _
        | @insert t S ht ih =>
            dsimp only at ih ⊢
            let fS : F2Fun (Fin (n + n) → ZMod 2) := ∑ j ∈ S, enc m j • q j
            have hfS : IsQuad fS := Submodule.sum_mem (quadSubspace _) fun j _ =>
              Submodule.smul_mem (quadSubspace _) _ (hq j)
            let fIns : F2Fun (Fin (n + n) → ZMod 2) := ∑ j ∈ insert t S, enc m j • q j
            have hfIns : IsQuad fIns := Submodule.sum_mem (quadSubspace _) fun j _ =>
              Submodule.smul_mem (quadSubspace _) _ (hq j)
            rw [Finset.filter_insert]
            rcases z2_eq_zero_or_one (enc m t) with h0 | h1
            · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
              have hEq : fIns = fS := by
                simp [fIns, fS, Finset.sum_insert ht, h0]
              rw [quadRank_congr hfIns hfS hEq]; exact ih
            · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (by simp [ht])]
              have hEq : fIns = q t + fS := by
                simp [fIns, fS, Finset.sum_insert ht, h1]
              have hpol_add : polarForm hfIns = polarForm (hq t) + polarForm hfS := by
                apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
                change polarVal fIns a b = polarVal (q t) a b + polarVal fS a b
                rw [hEq, polarVal_add]
              have hadd_le : quadRank hfIns ≤ quadRank (hq t) + quadRank hfS := by
                unfold quadRank; rw [hpol_add]
                exact altRank_add_le (polarForm (hq t)) (polarForm hfS)
              have ht_rk := hrk t
              have hfilt_eq : (S.filter fun t => enc m t ≠ 0).card =
                  (S.filter fun x => ¬ enc m x = 0).card := rfl
              omega
      exact hsub Finset.univ
    -- Relate `quadRank hQm_quad` to `2 * Matrix.rank (hankelMat n n m.1)`:
    have h2rk : 2 * Matrix.rank (hankelMat n n m.1) ≤ quadRank hQm_quad := by
      rw [hankelMat_rank_eq_hankelOnBox_top m.1]
      have h2 := two_mul_hankelRank_le_quadRank
        (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤ m.1
      let eTop : (↥(⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ×
          ↥(⊤ : Submodule (ZMod 2) (Fin n → ZMod 2))) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
        { toFun := fun ab => (splitPairEquiv n n).symm (ab.1.1, ab.2.1)
          map_add' := fun a b => map_add (splitPairEquiv n n).symm (a.1.1, a.2.1) (b.1.1, b.2.1)
          map_smul' := fun r a => map_smul (splitPairEquiv n n).symm r (a.1.1, a.2.1) }
      have hpol_pull : polarForm (pullAff_isQuad 0 (boxIncl (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤)
          (mulQuad_isQuad n n m.1)) = pullBilin eTop (polarForm hQm_quad) := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change polarVal (pullAff 0 (boxIncl ⊤ ⊤) (mulQuad n n m.1)) x y =
          polarVal (pullAff 0 (splitPairEquiv n n).toLinearMap (mulQuad n n m.1)) (eTop x) (eTop y)
        rw [pullAff_polarVal 0 (boxIncl ⊤ ⊤) (mulQuad_isQuad n n m.1),
          pullAff_polarVal 0 (splitPairEquiv n n).toLinearMap (mulQuad_isQuad n n m.1)]
        have hx : splitPairEquiv n n (eTop x) = (x.1.1, x.2.1) := (splitPairEquiv n n).apply_symm_apply _
        have hy : splitPairEquiv n n (eTop y) = (y.1.1, y.2.1) := (splitPairEquiv n n).apply_symm_apply _
        change polarVal (mulQuad n n m.1) (x.1.1, x.2.1) (y.1.1, y.2.1) =
          polarVal (mulQuad n n m.1) (splitPairEquiv n n (eTop x)) (splitPairEquiv n n (eTop y))
        rw [hx, hy]
      have hle_qr : quadRank (pullAff_isQuad 0 (boxIncl (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤)
          (mulQuad_isQuad n n m.1)) ≤ quadRank hQm_quad := by
        unfold quadRank; rw [hpol_pull]; exact altRank_pullBilin_le eTop _
      omega
    have hqr_eq : quadRank hQm_quad = quadRank hGq_quad := by unfold quadRank; rw [hpol_eq]
    omega
  -- Return `C_code := LinearMap.range enc`!
  refine ⟨LinearMap.range enc, ?_, ?_⟩
  · have hdim_enc : Module.finrank (ZMod 2) (LinearMap.range enc) = Module.finrank (ZMod 2) M0 := by
      have h1 : Module.finrank (ZMod 2) (LinearMap.range enc) =
          Module.finrank (ZMod 2) ↥(⊤ : Submodule (ZMod 2) ↥M0) := by
        rw [← Submodule.map_top]
        exact (Submodule.equivMapOfInjective enc henc_inj ⊤).symm.finrank_eq
      rw [h1, finrank_top]
    omega
  · intro r hr
    let S_code := Finset.univ.filter fun v : Fin m_low → ZMod 2 =>
      v ∈ LinearMap.range enc ∧ hammingWeight v ≤ r
    let S_hank := Finset.univ.filter fun m : Fin (n + n - 1) → ZMod 2 =>
      Matrix.rank (hankelMat n n m) ≤ r
    let dec : (Fin m_low → ZMod 2) → (Fin (n + n - 1) → ZMod 2) :=
      fun v => if h : v ∈ LinearMap.range enc then (LinearMap.mem_range.mp h).choose.1 else 0
    have hcard_le : S_code.card ≤ S_hank.card := by
      refine Finset.card_le_card_of_injOn dec ?_ ?_
      · intro v hv
        simp only [S_code, S_hank, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hv ⊢
        simp only [dec, dite_eq_left hv.1]
        have hrk_m := hrk_le_wt (LinearMap.mem_range.mp hv.1).choose
        rw [(LinearMap.mem_range.mp hv.1).choose_spec] at hrk_m
        exact le_trans hrk_m hv.2
      · intro v₁ hv₁ v₂ hv₂ hEq
        simp only [S_code, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hv₁ hv₂
        simp only [dec, dite_eq_left hv₁.1, dite_eq_left hv₂.1] at hEq
        have hsub : (LinearMap.mem_range.mp hv₁.1).choose = (LinearMap.mem_range.mp hv₂.1).choose :=
          Subtype.ext hEq
        calc v₁ = enc (LinearMap.mem_range.mp hv₁.1).choose := (LinearMap.mem_range.mp hv₁.1).choose_spec.symm
          _ = enc (LinearMap.mem_range.mp hv₂.1).choose := by rw [hsub]
          _ = v₂ := (LinearMap.mem_range.mp hv₂.1).choose_spec
    exact le_trans hcard_le (le_of_eq (card_hankel_rank_le hn hr))

/-! ### 6.3 Zero-Float Integer Binomial Sphere-Packing Floor (Asymptotic Slope `2 / (5 - log₂ 17) ≈ 2.19169`) -/

lemma choose_mul_16_pow_le_mode (m i : ℕ) (hi : i ≤ m) :
    m.choose i * 16 ^ (m - i) ≤ m.choose (m / 17) * 16 ^ (m - m / 17) := by
  let t := m / 17
  have hstep_up : ∀ j, j < t → m.choose j * 16 ^ (m - j) ≤ m.choose (j + 1) * 16 ^ (m - (j + 1)) := by
    intro j hj
    have hjm : j < m := by omega
    have hpow : 16 ^ (m - j) = 16 * 16 ^ (m - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hch : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
      Nat.choose_succ_right_eq m j
    have h16 : 16 * (j + 1) ≤ m - j := by omega
    rw [hpow]
    have hmul : (m.choose j * (16 * 16 ^ (m - (j + 1)))) * (j + 1) ≤
        (m.choose (j + 1) * 16 ^ (m - (j + 1))) * (j + 1) := by
      calc (m.choose j * (16 * 16 ^ (m - (j + 1)))) * (j + 1)
          = m.choose j * (16 * (j + 1)) * 16 ^ (m - (j + 1)) := by ring
        _ ≤ m.choose j * (m - j) * 16 ^ (m - (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16)
        _ = (m.choose (j + 1) * (j + 1)) * 16 ^ (m - (j + 1)) := by rw [← hch]
        _ = (m.choose (j + 1) * 16 ^ (m - (j + 1))) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
  have hstep_down : ∀ j, t ≤ j → j < m →
      m.choose (j + 1) * 16 ^ (m - (j + 1)) ≤ m.choose j * 16 ^ (m - j) := by
    intro j htj hjm
    have hpow : 16 ^ (m - j) = 16 * 16 ^ (m - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hch : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
      Nat.choose_succ_right_eq m j
    have h16 : m - j ≤ 16 * (j + 1) := by omega
    rw [hpow]
    have hmul : (m.choose (j + 1) * 16 ^ (m - (j + 1))) * (j + 1) ≤
        (m.choose j * (16 * 16 ^ (m - (j + 1)))) * (j + 1) := by
      calc (m.choose (j + 1) * 16 ^ (m - (j + 1))) * (j + 1)
          = (m.choose (j + 1) * (j + 1)) * 16 ^ (m - (j + 1)) := by ring
        _ = m.choose j * (m - j) * 16 ^ (m - (j + 1)) := by rw [hch]
        _ ≤ m.choose j * (16 * (j + 1)) * 16 ^ (m - (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16)
        _ = (m.choose j * (16 * 16 ^ (m - (j + 1)))) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
  by_cases hit : i ≤ t
  · have hup : ∀ d, i + d ≤ t → m.choose i * 16 ^ (m - i) ≤ m.choose (i + d) * 16 ^ (m - (i + d)) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
          intro hle
          exact le_trans (ih (by omega)) (hstep_up (i + d) (by omega))
    have h := hup (t - i) (by omega)
    rw [Nat.add_sub_cancel' hit] at h; exact h
  · have hdn : ∀ d, t + d ≤ m → m.choose (t + d) * 16 ^ (m - (t + d)) ≤ m.choose t * 16 ^ (m - t) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
          intro hle
          exact le_trans (hstep_down (t + d) (by omega) (by omega)) (ih (by omega))
    have h := hdn (i - t) (by omega)
    rw [Nat.add_sub_cancel' (by omega : t ≤ i)] at h; exact h

lemma pow_17_le_mode (m : ℕ) :
    17 ^ m ≤ (m + 1) * (m.choose (m / 17) * 16 ^ (m - m / 17)) := by
  have hbin : 17 ^ m = ∑ i ∈ Finset.range (m + 1), m.choose i * 16 ^ (m - i) := by
    have h := add_pow (1 : ℕ) 16 m
    simp only [one_pow, one_mul, Nat.cast_id] at h
    calc 17 ^ m = (1 + 16) ^ m := rfl
      _ = ∑ i ∈ Finset.range (m + 1), 16 ^ (m - i) * m.choose i := h
      _ = ∑ i ∈ Finset.range (m + 1), m.choose i * 16 ^ (m - i) := by
          apply Finset.sum_congr rfl; intro i _; ring
  rw [hbin]
  calc ∑ i ∈ Finset.range (m + 1), m.choose i * 16 ^ (m - i)
      ≤ ∑ _i ∈ Finset.range (m + 1), (m.choose (m / 17) * 16 ^ (m - m / 17)) :=
        Finset.sum_le_sum fun i hi => choose_mul_16_pow_le_mode m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (m + 1) * (m.choose (m / 17) * 16 ^ (m - m / 17)) := by simp

lemma card_hammingBall_ge_choose (m t : ℕ) :
    m.choose t ≤ (Finset.univ.filter fun v : Fin m → ZMod 2 => hammingWeight v ≤ t).card := by
  have hcard : (Finset.powersetCard t (Finset.univ : Finset (Fin m))).card = m.choose t := by
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun S i => if i ∈ S then (1 : ZMod 2) else 0) ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and] at hS ⊢
    have hwt : hammingWeight (fun i : Fin m => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
      unfold hammingWeight
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi <;> simp [hi]
    rw [hwt, hS.2]
  · intro S₁ _ S₂ _ hEq
    ext i
    have hi := congrFun hEq i
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

/-- **Theorem 62.6a (Zero-Float Integer Binomial Sphere-Packing Floor — Non-Bilinear Arbitrary-Depth `deg ≤ 2` & Degree-`≥ 3` Tradeoff):**
For ANY `n ≥ 1` and ANY unrestricted non-bilinear `MCCircuit (n + n) (n + n - 1)` computing `Mul_n`
with `m_hi := C.prog.deg3GateCount` degree-`≥ 3`-touching gates and `m_low := C.mcSize - m_hi`
purely quadratic gates, if `2 * (m_low / 17) < n`, then:
**`17 ^ m_low * 2 ^ (2 * n - 1) ≤ (m_low + 1) * 16 ^ m_low * 2 ^ C.mcSize`**!

In particular, for every arbitrary-depth non-bilinear `deg ≤ 2` circuit (`m_hi = 0`, `m_low = C.mcSize`)
satisfying `2 * (C.mcSize / 17) < n`, `17 ^ m * 2 ^ (2 * n - 1) ≤ (m + 1) * 32 ^ m`, yielding
`m ≥ (2 / (5 - log₂ 17)) · n - O(log n)` (where `2 / (5 - log₂ 17) ≈ 2.19169`);
and for any unrestricted circuit of size `m = (2 + ε) n` with `2 * (m_low / 17) < n`,
`m_hi ≥ (2 - O(ε)) n` gates must touch degree `≥ 3`. -/
theorem deg2_mc_integer_binomial_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (ht_lt : 2 * ((C.mcSize - C.prog.deg3GateCount) / 17) < n) :
    let m_low := C.mcSize - C.prog.deg3GateCount
    17 ^ m_low * 2 ^ (2 * n - 1) ≤ (m_low + 1) * 16 ^ m_low * 2 ^ C.mcSize := by
  classical
  intro m_low
  let m_hi := C.prog.deg3GateCount
  have hm_sum : m_low + m_hi = C.mcSize := Nat.sub_add_cancel C.prog.deg3GateCount_le
  rcases circuit_to_hankel_weight_code hn C hC with ⟨C_code, hdim_code, hwt_code⟩
  let t := m_low / 17
  let B_t := Finset.univ.filter fun v : Fin m_low → ZMod 2 => hammingWeight v ≤ t
  let Q := (Fin m_low → ZMod 2) ⧸ C_code
  have : Fintype Q := Fintype.ofFinite Q
  -- Partition `B_t` by cosets of `C_code` via `Submodule.mkQ C_code`:
  have hcoset_bound : B_t.card ≤ Fintype.card Q * 16 ^ t := by
    have hsum : B_t.card = ∑ q : Q, (B_t.filter fun v => Submodule.mkQ C_code v = q).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := Submodule.mkQ C_code) (s := B_t)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      exact h
    rw [hsum]
    calc ∑ q : Q, (B_t.filter fun v => Submodule.mkQ C_code v = q).card
        ≤ ∑ _q : Q, 16 ^ t := by
          refine Finset.sum_le_sum fun q _ => ?_
          let Fq := B_t.filter fun v => Submodule.mkQ C_code v = q
          by_cases hne : Fq.Nonempty
          · rcases hne with ⟨v₀, hv₀⟩
            have hv₀B : v₀ ∈ B_t := (Finset.mem_filter.mp hv₀).1
            have hv₀q : Submodule.mkQ C_code v₀ = q := (Finset.mem_filter.mp hv₀).2
            have hle : Fq.card ≤
                (Finset.univ.filter fun c : Fin m_low → ZMod 2 =>
                  c ∈ C_code ∧ hammingWeight c ≤ 2 * t).card := by
              refine Finset.card_le_card_of_injOn (fun v => v + v₀) ?_ ?_
              · intro v hv
                simp only [Fq, B_t, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hv hv₀B ⊢
                refine ⟨?_, ?_⟩
                · have hmk0 : Submodule.mkQ C_code (v + v₀) = 0 := by
                    rw [map_add, hv.2, hv₀q, mod_z2_add_self]
                  exact (Submodule.Quotient.mk_eq_zero C_code).mp hmk0
                · have htri := hammingWeight_add_le v v₀
                  omega
              · intro v₁ _ v₂ _ hEq
                dsimp only at hEq
                calc v₁ = v₁ + (v₀ + v₀) := by rw [mod_z2_add_self, add_zero]
                  _ = (v₁ + v₀) + v₀ := by rw [add_assoc]
                  _ = (v₂ + v₀) + v₀ := by rw [hEq]
                  _ = v₂ + (v₀ + v₀) := by rw [add_assoc]
                  _ = v₂ := by rw [mod_z2_add_self, add_zero]
            have h4 : 4 ^ (2 * t) = 16 ^ t := by rw [pow_mul]; rfl
            exact le_trans hle (h4 ▸ hwt_code (2 * t) ht_lt)
          · change Fq.card ≤ 16 ^ t
            rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      _ = Fintype.card Q * 16 ^ t := by simp
  have hcard_Q : Fintype.card Q = 2 ^ (m_low - Module.finrank (ZMod 2) C_code) := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q)
    rw [ZMod.card 2] at hpow
    have hq := Submodule.finrank_quotient_add_finrank C_code
    rw [Module.finrank_fin_fun] at hq
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) C_code = m_low at hq
    rw [hpow]; congr 1; omega
  have hchoose_le : m_low.choose t ≤ 2 ^ (m_low - Module.finrank (ZMod 2) C_code) * 16 ^ t := by
    rw [← hcard_Q]
    exact le_trans (card_hammingBall_ge_choose m_low t) hcoset_bound
  have h17 := pow_17_le_mode m_low
  have hpow16 : 16 ^ t * 16 ^ (m_low - t) = 16 ^ m_low := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self m_low 17)]
  have hstep1 : 17 ^ m_low ≤
      (m_low + 1) * 16 ^ m_low * 2 ^ (m_low - Module.finrank (ZMod 2) C_code) := by
    calc 17 ^ m_low
        ≤ (m_low + 1) * (m_low.choose t * 16 ^ (m_low - t)) := h17
      _ ≤ (m_low + 1) * ((2 ^ (m_low - Module.finrank (ZMod 2) C_code) * 16 ^ t) * 16 ^ (m_low - t)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hchoose_le)
      _ = (m_low + 1) * (16 ^ t * 16 ^ (m_low - t)) * 2 ^ (m_low - Module.finrank (ZMod 2) C_code) := by ring
      _ = (m_low + 1) * 16 ^ m_low * 2 ^ (m_low - Module.finrank (ZMod 2) C_code) := by rw [hpow16]
  have hk_le : Module.finrank (ZMod 2) C_code ≤ m_low := by
    simpa using Submodule.finrank_le C_code
  have hpow2_eq : 2 ^ (m_low - Module.finrank (ZMod 2) C_code) * 2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi =
      2 ^ C.mcSize := by
    rw [← pow_add, Nat.sub_add_cancel hk_le, ← pow_add, hm_sum]
  have hpow2_le : 2 ^ (2 * n - 1) ≤ 2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hdim_code
  calc 17 ^ m_low * 2 ^ (2 * n - 1)
      ≤ 17 ^ m_low * (2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) :=
        Nat.mul_le_mul_left _ hpow2_le
    _ ≤ ((m_low + 1) * 16 ^ m_low * 2 ^ (m_low - Module.finrank (ZMod 2) C_code)) *
          (2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) :=
        Nat.mul_le_mul_right _ hstep1
    _ = (m_low + 1) * 16 ^ m_low *
          (2 ^ (m_low - Module.finrank (ZMod 2) C_code) * 2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) := by ring
    _ = (m_low + 1) * 16 ^ m_low * 2 ^ C.mcSize := by rw [hpow2_eq]

/-- Corollary for arbitrary-depth non-bilinear `deg ≤ 2` circuits (`IsDeg2Program C.prog`)
satisfying `2 * (C.mcSize / 17) < n`:
`17 ^ C.mcSize * 2 ^ (2 * n - 1) ≤ (C.mcSize + 1) * 32 ^ C.mcSize`. -/
theorem deg2_program_mc_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdeg2 : IsDeg2Program C.prog) (ht_lt : 2 * (C.mcSize / 17) < n) :
    17 ^ C.mcSize * 2 ^ (2 * n - 1) ≤ (C.mcSize + 1) * 32 ^ C.mcSize := by
  have h0 : C.prog.deg3GateCount = 0 := MCProgram.deg3GateCount_eq_zero_of_isDeg2 hdeg2
  have h := deg2_mc_integer_binomial_floor hn C hC (by simpa [h0] using ht_lt)
  simp only [h0, Nat.sub_zero] at h
  have h32 : 16 ^ C.mcSize * 2 ^ C.mcSize = 32 ^ C.mcSize := by
    rw [← mul_pow]; norm_num
  calc 17 ^ C.mcSize * 2 ^ (2 * n - 1)
      ≤ (C.mcSize + 1) * 16 ^ C.mcSize * 2 ^ C.mcSize := h
    _ = (C.mcSize + 1) * (16 ^ C.mcSize * 2 ^ C.mcSize) := by ring
    _ = (C.mcSize + 1) * 32 ^ C.mcSize := by rw [h32]

/-! ### 6.4 Lower Bound `MC_{deg ≤ 2}(Mul_4) ≥ 9` (Weight-Restricted `[8, 7]` Binary Code Impossibility) -/

/-- **`MC_{deg ≤ 2}(Mul_4) ≥ 9` (`mul4_deg2_mc_ge_nine`):**
Every arbitrary-depth non-bilinear `deg ≤ 2` circuit (`IsDeg2Program C.prog`) computing `Mul_4`
requires at least `9` `AND` gates, ruling out `[8, 7]` binary linear codes satisfying both Daykin
weight-count bounds (`|{c ∈ C : wt(c) ≤ 1}| ≤ 4` and `|{c ∈ C : wt(c) ≤ 2}| ≤ 16`). Combined with
the external 9-gate Karatsuba upper bound, this matches `MC_{deg ≤ 2}(Mul_4) = 9`. -/
theorem mul4_deg2_mc_ge_nine
    (C : MCCircuit (4 + 4) (4 + 4 - 1)) (hC : C.computes (polyMulF2Sym 4))
    (hdeg2 : IsDeg2Program C.prog) :
    9 ≤ C.mcSize := by
  classical
  by_contra hlt
  push Not at hlt
  have h0 : C.prog.deg3GateCount = 0 := MCProgram.deg3GateCount_eq_zero_of_isDeg2 hdeg2
  rcases circuit_to_hankel_weight_code (n := 4) (by omega) C hC with ⟨C_code, hdim, hwt⟩
  let m := C.mcSize - C.prog.deg3GateCount
  have hm_eq : m = C.mcSize := by omega
  change 2 * 4 - 1 ≤ Module.finrank (ZMod 2) C_code + C.prog.deg3GateCount at hdim
  have hle_m : Module.finrank (ZMod 2) C_code ≤ m := by
    simpa [m] using Submodule.finrank_le C_code
  have hm_ge7 : 7 ≤ m := by omega
  have hinj_single : Function.Injective (fun i : Fin m => (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2)) := by
    intro i j hij
    by_contra hne
    have h1 := congrFun hij i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact absurd h1 (by decide)
  have hwt_single : ∀ i : Fin m, hammingWeight (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) = 1 := by
    intro i
    unfold hammingWeight
    have hEq : (Finset.univ.filter fun j : Fin m =>
        (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) j ≠ 0) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Pi.single_apply]
      split_ifs with hji <;> simp [hji]
    rw [hEq, Finset.card_singleton]
  -- Helper: if `C_code = ⊤`, then `1 + m ≤ |{v ∈ C_code | wt v ≤ 1}| ≤ 4`!
  have hnot_top : C_code ≠ ⊤ := by
    intro htop
    have h1 := hwt 1 (by omega)
    have hcard : 1 + m ≤ (Finset.univ.filter fun v : Fin m → ZMod 2 =>
        v ∈ C_code ∧ hammingWeight v ≤ 1).card := by
      have hsub : insert (0 : Fin m → ZMod 2)
          (Finset.univ.image fun i : Fin m => Pi.single i (1 : ZMod 2)) ⊆
          Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ 1 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter] at hv ⊢
        rcases hv with rfl | ⟨i, rfl⟩
        · exact ⟨Submodule.zero_mem _, by simp [hammingWeight]⟩
        · exact ⟨htop.symm ▸ Submodule.mem_top, by rw [hwt_single i]⟩
      have h0_not : (0 : Fin m → ZMod 2) ∉
          Finset.univ.image (fun i : Fin m => Pi.single i (1 : ZMod 2)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        have := congrFun hi i; simp at this
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hinj_single,
        Finset.card_univ, Fintype.card_fin] at hc
      omega
    change (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ 1).card ≤ 4 ^ 1 at h1
    omega
  -- Therefore `m = 8` and `Module.finrank (ZMod 2) C_code = 7` (codim 1)!
  have hm8 : m = 8 := by
    by_contra hne8
    have hm7 : m = 7 := by omega
    have htop : C_code = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    exact hnot_top htop
  have hdim7 : Module.finrank (ZMod 2) C_code = 7 := by
    by_contra hne7
    have hdim8 : Module.finrank (ZMod 2) C_code = 8 := by omega
    have htop : C_code = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; change _ = m; omega)
    exact hnot_top htop
  -- Extract the unique nonzero parity-check vector `p : Fin m → ZMod 2` with `C_code = ker (dot p)`:
  rcases Submodule.exists_isCompl C_code with ⟨L, hL⟩
  have hL_dim : Module.finrank (ZMod 2) L = 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq C_code L
    rw [hL.sup_eq_top, hL.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsup
    change m = Module.finrank (ZMod 2) C_code + Module.finrank (ZMod 2) L at hsup
    omega
  have hL_ne : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL_dim; omega
  rcases exists_mem_ne_zero_of_ne_bot hL_ne with ⟨uL, huL, huL_ne⟩
  let φL : ↥L →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => if v.1 = 0 then 0 else 1
      map_add' := fun a b => by
        have hmemL : ∀ x : ↥L, x.1 = 0 ∨ x.1 = uL := by
          intro x
          by_cases hx0 : x.1 = 0
          · exact Or.inl hx0
          · right
            have hspan : Submodule.span (ZMod 2) {uL} = L := by
              refine Submodule.eq_of_le_of_finrank_le
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL)) ?_
              have hne : Submodule.span (ZMod 2) {uL} ≠ ⊥ := fun h =>
                huL_ne ((Submodule.mem_bot (ZMod 2)).mp (h ▸ Submodule.subset_span rfl))
              have hpos := finrank_pos_of_ne_bot hne
              omega
            have hx_span : x.1 ∈ Submodule.span (ZMod 2) {uL} := hspan.symm ▸ x.2
            rcases Submodule.mem_span_singleton.mp hx_span with ⟨r, hr⟩
            rcases z2_eq_zero_or_one r with rfl | rfl
            · simp at hr; exact absurd hr.symm hx0
            · simpa using hr.symm
        rcases hmemL a with ha | ha <;> rcases hmemL b with hb | hb <;>
          simp [ha, hb, huL_ne, mod_z2_add_self]
      map_smul' := fun r a => by
        rcases z2_eq_zero_or_one r with rfl | rfl <;> simp }
  let hcheck : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φL.comp (L.projectionOnto C_code hL.symm)
  have hker_eq : LinearMap.ker hcheck = C_code := by
    ext v
    simp only [LinearMap.mem_ker, hcheck, LinearMap.comp_apply, φL, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h0'
      have hp0 : (L.projectionOnto C_code hL.symm v).1 = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at h0'
        exact absurd h0' (by decide)
      have hv_split : v ∈ L ⊔ C_code := by rw [hL.symm.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_split with ⟨l, hl, c, hc, rfl⟩
      have hproj : L.projectionOnto C_code hL.symm (l + c) = ⟨l, hl⟩ := by
        rw [map_add, Submodule.projectionOnto_apply_left hL.symm ⟨l, hl⟩,
          Submodule.projectionOnto_apply_right hL.symm ⟨c, hc⟩, add_zero]
      rw [hproj] at hp0; dsimp only at hp0; rw [hp0, zero_add]; exact hc
    · intro hv
      rw [Submodule.projectionOnto_apply_right hL.symm ⟨v, hv⟩]; simp
  let p : Fin m → ZMod 2 := fun i => hcheck (Pi.single i 1)
  have hhcheck_dot : ∀ v : Fin m → ZMod 2, hcheck v = dotProduct p v := by
    intro v
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [dotProduct, p]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  let S0 : Finset (Fin m) := Finset.univ.filter fun i => p i = 0
  let S1 : Finset (Fin m) := Finset.univ.filter fun i => p i = 1
  have hS01 : S0.card + S1.card = 8 := by
    have hun : S0 ∪ S1 = Finset.univ := by
      ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (z2_eq_zero_or_one (p i))
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]; intro i _ h0' h1'; rw [h0'] at h1'; exact absurd h1' (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin, hm8]
  -- Count weight `≤ 1` codewords: `{0} ∪ { e_i | i ∈ S0 }` (`size = 1 + S0.card ≤ 4`):
  have hS0_le3 : S0.card ≤ 3 := by
    have h1 := hwt 1 (by omega)
    let T1 : Finset (Fin m → ZMod 2) :=
      insert 0 (S0.image fun i => Pi.single i (1 : ZMod 2))
    have hT1_sub : T1 ⊆ Finset.univ.filter fun v : Fin m → ZMod 2 =>
        v ∈ C_code ∧ hammingWeight v ≤ 1 := by
      intro v hv
      simp only [T1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
      rcases hv with rfl | ⟨i, hi, rfl⟩
      · exact ⟨Submodule.zero_mem _, by simp [hammingWeight]⟩
      · have hpi : p i = 0 := (Finset.mem_filter.mp hi).2
        have hmem : Pi.single i (1 : ZMod 2) ∈ C_code := by
          rw [← hker_eq, LinearMap.mem_ker]; exact hpi
        exact ⟨hmem, by rw [hwt_single i]⟩
    have h0_not : (0 : Fin m → ZMod 2) ∉ S0.image (fun i => Pi.single i (1 : ZMod 2)) := by
      simp only [Finset.mem_image, not_exists, not_and]; intro i _ hi
      have := congrFun hi i; simp at this
    have hc := Finset.card_le_card hT1_sub
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hinj_single] at hc
    change (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ 1).card ≤ 4 ^ 1 at h1
    omega
  -- Count weight `≤ 2` codewords: `T1 ∪ { e_i + e_j | {i,j} ∈ powersetCard 2 S0 ∪ powersetCard 2 S1 }`!
  have h2 := hwt 2 (by omega)
  let P2 : Finset (Finset (Fin m)) := S0.powersetCard 2 ∪ S1.powersetCard 2
  let indVec : Finset (Fin m) → (Fin m → ZMod 2) :=
    fun s i => if i ∈ s then 1 else 0
  let T1 : Finset (Fin m → ZMod 2) :=
    insert 0 (S0.image fun i => Pi.single i (1 : ZMod 2))
  let T2 : Finset (Fin m → ZMod 2) := P2.image indVec
  have hT12_sub : T1 ∪ T2 ⊆ Finset.univ.filter fun v : Fin m → ZMod 2 =>
      v ∈ C_code ∧ hammingWeight v ≤ 2 := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with hv1 | hv2
    · simp only [T1, Finset.mem_insert, Finset.mem_image] at hv1
      rcases hv1 with rfl | ⟨i, hi, rfl⟩
      · exact ⟨Submodule.zero_mem _, by simp [hammingWeight]⟩
      · have hpi : p i = 0 := (Finset.mem_filter.mp hi).2
        have hmem : Pi.single i (1 : ZMod 2) ∈ C_code := by
          rw [← hker_eq, LinearMap.mem_ker]; exact hpi
        exact ⟨hmem, by rw [hwt_single i]; omega⟩
    · simp only [T2, P2, Finset.mem_image, Finset.mem_union, Finset.mem_powersetCard] at hv2
      rcases hv2 with ⟨s, hs, rfl⟩
      have hwt_s : hammingWeight (indVec s) = s.card := by
        unfold hammingWeight
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, indVec]
        split_ifs with hi <;> simp [hi]
      have hmem : indVec s ∈ C_code := by
        rw [← hker_eq, LinearMap.mem_ker, hhcheck_dot]
        rcases hs with ⟨hs0, hsc⟩ | ⟨hs1, hsc⟩
        · simp only [dotProduct, indVec]
          apply Finset.sum_eq_zero; intro i _
          split_ifs with hi
          · have hpi : p i = 0 := (Finset.mem_filter.mp (hs0 hi)).2
            simp [hpi]
          · simp
        · rcases Finset.card_eq_two.mp hsc with ⟨a, b, hab, rfl⟩
          have hpa : p a = 1 := (Finset.mem_filter.mp (hs1 (by simp))).2
          have hpb : p b = 1 := (Finset.mem_filter.mp (hs1 (by simp))).2
          simp only [dotProduct, indVec]
          have hsum : ∑ i : Fin m, p i * (if i ∈ ({a, b} : Finset _) then (1 : ZMod 2) else 0) =
              p a + p b := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ ({a, b} : Finset _))]
            have h0' : ∑ i ∈ Finset.univ.filter (fun i => i ∉ ({a, b} : Finset _)),
                p i * (if i ∈ ({a, b} : Finset _) then (1 : ZMod 2) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
            rw [h0', add_zero]
            have hf : Finset.univ.filter (fun i => i ∈ ({a, b} : Finset _)) = {a, b} := by
              ext i; simp
            rw [hf, Finset.sum_pair hab]; simp
          rw [hsum, hpa, hpb, z2_add_self]
      rcases hs with ⟨_, hsc⟩ | ⟨_, hsc⟩ <;> exact ⟨hmem, by omega⟩
  have hdisj_T12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hwt1 : hammingWeight v ≤ 1 := by
      simp only [T1, Finset.mem_insert, Finset.mem_image] at hv1
      rcases hv1 with rfl | ⟨i, _, rfl⟩
      · simp [hammingWeight]
      · rw [hwt_single i]
    have hwt2 : hammingWeight v = 2 := by
      simp only [T2, P2, Finset.mem_image, Finset.mem_union, Finset.mem_powersetCard] at hv2
      rcases hv2 with ⟨s, hs, rfl⟩
      have hwt_s : hammingWeight (indVec s) = s.card := by
        unfold hammingWeight; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, indVec]
        split_ifs with hi <;> simp [hi]
      rcases hs with ⟨_, hsc⟩ | ⟨_, hsc⟩ <;> omega
    omega
  have hcard_T1 : T1.card = 1 + S0.card := by
    have h0_not : (0 : Fin m → ZMod 2) ∉ S0.image (fun i => Pi.single i (1 : ZMod 2)) := by
      simp only [Finset.mem_image, not_exists, not_and]; intro i _ hi
      have := congrFun hi i; simp at this
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hinj_single]; omega
  have hcard_T2 : T2.card = S0.card.choose 2 + S1.card.choose 2 := by
    have hinj : Function.Injective indVec := by
      intro s₁ s₂ hEq; ext i
      have hi := congrFun hEq i
      by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp_all [indVec]
    have hdisj_P : Disjoint (S0.powersetCard 2) (S1.powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro s hs0 hs1
      rw [Finset.mem_powersetCard] at hs0 hs1
      rcases Finset.card_eq_two.mp hs0.2 with ⟨a, _, _, rfl⟩
      have hpa0 : p a = 0 := (Finset.mem_filter.mp (hs0.1 (by simp))).2
      have hpa1 : p a = 1 := (Finset.mem_filter.mp (hs1.1 (by simp))).2
      rw [hpa0] at hpa1; exact absurd hpa1 (by decide)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_union_of_disjoint hdisj_P,
      Finset.card_powersetCard, Finset.card_powersetCard]
  have htot := Finset.card_le_card hT12_sub
  rw [Finset.card_union_of_disjoint hdisj_T12, hcard_T1, hcard_T2] at htot
  change (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ 2).card ≤ 4 ^ 2 at h2
  have h16 : 1 + S0.card + (S0.card.choose 2 + S1.card.choose 2) ≤ 16 := le_trans htot h2
  -- Exhaustive case split on `S0.card ∈ {0, 1, 2, 3}` (giving `29, 23, 19, 17 > 16`)!
  have hS0_cases : S0.card = 0 ∨ S0.card = 1 ∨ S0.card = 2 ∨ S0.card = 3 := by omega
  rcases hS0_cases with h0' | h1' | h2' | h3'
  · have hS1 : S1.card = 8 := by omega
    rw [h0', hS1] at h16; exact absurd h16 (by decide)
  · have hS1 : S1.card = 7 := by omega
    rw [h1', hS1] at h16; exact absurd h16 (by decide)
  · have hS1 : S1.card = 6 := by omega
    rw [h2', hS1] at h16; exact absurd h16 (by decide)
  · have hS1 : S1.card = 5 := by omega
    rw [h3', hS1] at h16; exact absurd h16 (by decide)

end MulMCAllN.HankelBounds
