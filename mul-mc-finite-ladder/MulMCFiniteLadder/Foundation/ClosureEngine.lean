module

public import MulMCFiniteLadder.Foundation.QuadRigidity

/-!
# General Multiplicative Closure Engine & 1-Slack Obstruction

Formalizes:
1. Abstract multiplicative closure (`ambientSubspace`, `IsMulClosedIn`, `mulCloseStep`,
   `mulClosure`), the 0-slack obstruction (`mc_ge_of_mulClosed_proper`), and the 1-slack
   obstruction (`mc_ge_of_oneSlack_closure`, `b2_nonlinear_ge_of_oneSlack_closure`).
2. `rk2Closure_isMulClosedIn` via `quad_prod_rigidity`.
3. Bipartite ANF degree-3/degree-4 separation and symplectic `altMat` rank.
4. Double-rational place geometry (`Q*`, `Q₆`) and the unified 1-slack certificate theorem
   `mulAsym_mc_ge_r1_add_two` / `mulAsym_b2_nonlinear_ge_r1_add_two`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Foundation

open MulMCFiniteLadder

open scoped BigOperators Matrix

/-! ## Section 1: General Multiplicative Closure Engine & 1-Slack Obstruction -/

/-! ### 1.1 Abstract Multiplicative Closure (`mc_ge_of_mulClosed_proper`, `mc_ge_of_oneSlack_closure`) -/

/-- The ambient `𝔽₂`-subspace `affineSubspace d ⊔ span(F)` spanned by all affine functions and all
`r₁` output coordinates of `F : (Fin d → Bool) → Fin r₁ → Bool`. -/
def ambientSubspace {d r₁ : ℕ} (F : (Fin d → Bool) → Fin r₁ → Bool) :
    Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin r₁ => boolFunToZ2 (fun x => F x j))

/-- A subspace `V` is multiplicatively closed inside `A` iff every pointwise product `u * v ∈ A`
of elements `u, v ∈ V` already belongs to `V`. -/
def IsMulClosedIn {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u * v ∈ A → u * v ∈ V

/-- One step of multiplicative closure inside `A`. -/
def mulCloseStep {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Submodule (ZMod 2) (F2Fun d) :=
  V ⊔ Submodule.span (ZMod 2) { f : F2Fun d | ∃ u ∈ V, ∃ v ∈ V, u * v = f ∧ f ∈ A }

/-- Iterated multiplicative closure inside `A`. -/
def mulClosure {d : ℕ} (A V₀ : Submodule (ZMod 2) (F2Fun d)) : ℕ → Submodule (ZMod 2) (F2Fun d)
  | 0 => V₀
  | k + 1 => mulCloseStep A (mulClosure A V₀ k)

theorem mulCloseStep_eq_self_of_isMulClosedIn {d : ℕ} {A V : Submodule (ZMod 2) (F2Fun d)}
    (h : IsMulClosedIn A V) : mulCloseStep A V = V := by
  apply le_antisymm _ le_sup_left
  apply sup_le le_rfl
  apply Submodule.span_le.mpr
  rintro f ⟨u, hu, v, hv, rfl, hA⟩
  exact h u hu v hv hA

theorem mulClosure_eq_self_of_isMulClosedIn {d : ℕ} {A V : Submodule (ZMod 2) (F2Fun d)}
    (h : IsMulClosedIn A V) : ∀ k : ℕ, mulClosure A V k = V
  | 0 => rfl
  | k + 1 => by
      simp only [mulClosure, mulClosure_eq_self_of_isMulClosedIn h k]
      exact mulCloseStep_eq_self_of_isMulClosedIn h

theorem z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2_add_self_m5 (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem z2_mul_self_m5 (a : ZMod 2) : a * a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem f2fun_add_self_m5 {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self_m5 (f x)

private theorem f2fun_mul_self_m5 {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self_m5 (f x)

theorem boolToZ2_inj_m5 {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem finrank_span_range_le_m5 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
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

private theorem finrank_mcProgramWireSpace_le {d g : ℕ} (P : MCProgram d g) :
    Module.finrank (ZMod 2) (mcProgramWireSpace P) ≤ d + 1 + g := by
  unfold mcProgramWireSpace
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace d)
    (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P)))
  have h2 := affineSubspace_finrank_le d
  have h3 := finrank_span_range_le_m5 (mcProgramGateFuns P)
  omega

private theorem ambientSubspace_le_wireSpace {d r₁ : ℕ}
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

private theorem all_gates_mem_of_isMulClosedIn {d g : ℕ} (P : MCProgram d g)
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
          have hlt : s.val < k := by rw [← ht]; exact hs
          exact ih s.val hlt s rfl
        have hmemA : mcProgramGateFuns P t ∈ A :=
          hWire (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))
        rw [hprod] at hmemA ⊢
        exact hClosed u (hpre hu) v (hpre hv) hmemA
  apply sup_le hAff
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact hgate t

private theorem finrank_sup_span_singleton_of_not_mem {d : ℕ}
    (A : Submodule (ZMod 2) (F2Fun d)) {g : F2Fun d} (hg : g ∉ A) :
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

/-- **Zero-Slack Multiplicative Closure Obstruction (`mc_ge_of_mulClosed_proper`, Theorem 1A):**
If `Vstar ≥ affineSubspace d` is multiplicatively closed inside `ambientSubspace F` yet does not
contain `ambientSubspace F`, and `finrank (ambientSubspace F) = d + 1 + r₁`, then EVERY unrestricted
`MCCircuit d r₁` computing `F` satisfies `r₁ + 1 ≤ C.mcSize`. -/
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
  have hsz : C.mcSize = r₁ := by omega
  have hEq : ambientSubspace F = mcProgramWireSpace C.program :=
    Submodule.eq_of_le_of_finrank_le hA_le (by omega)
  have hW_le_V : mcProgramWireSpace C.program ≤ Vstar :=
    all_gates_mem_of_isMulClosedIn C.program hAff (le_of_eq hEq.symm) hClosed
  exact hProper (hA_le.trans hW_le_V)

/-- Full-`B₂` nonlinear-gate transfer of `mc_ge_of_mulClosed_proper`. -/
theorem b2_nonlinear_ge_of_mulClosed_proper {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 1 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_mulClosed_proper F Vstar hAff hClosed hProper hIndep M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- **1-Slack Multiplicative Closure Obstruction (`mc_ge_of_oneSlack_closure`, Theorem 1B):**
Let `Vstar ≥ affineSubspace d` be multiplicatively closed inside `ambientSubspace F` with
`finrank (ambientSubspace F) = d + 1 + r₁` and `¬ ambientSubspace F ≤ Vstar`.
If for EVERY pair `u, v ∈ Vstar` with `u * v ∉ ambientSubspace F` there exists a subspace `W`
containing `Vstar ⊔ span {u * v}` that is multiplicatively closed inside `ambientSubspace F ⊔ span {u * v}`
yet does not contain `ambientSubspace F`, then EVERY unrestricted `MCCircuit d r₁` computing `F`
satisfies **`r₁ + 2 ≤ C.mcSize`** (zero Hasse-jet peeling required!). -/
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
  let g : F2Fun d := mcProgramGateFuns C.program t₀
  obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program t₀
  have hpre : affineSubspace d ⊔
      Submodule.span (ZMod 2) (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₀.val}) ≤
      Vstar := by
    apply sup_le hAff
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hmin s hs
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
  have huv_not_A : u * v ∉ ambientSubspace F := by rwa [← hprod]
  obtain ⟨W, hVW, hWClosed, hWProper⟩ := hOneSlack u huV v hvV huv_not_A
  rw [← hprod] at hVW hWClosed
  have hW_le : mcProgramWireSpace C.program ≤ W :=
    all_gates_mem_of_isMulClosedIn C.program (hAff.trans (le_sup_left.trans hVW))
      (le_of_eq hWire_eq) hWClosed
  exact hWProper (hA_le.trans hW_le)

/-- Full-`B₂` nonlinear-gate transfer of `mc_ge_of_oneSlack_closure`. -/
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

/-- Rank-`≤ 2` quadratic closure of any subspace `A ≤ polySubspace d 2`: the span of `affineSubspace d`
together with all rank-`≤ 2` products `a * b ∈ A` (`a, b ∈ affineSubspace d`). -/
def rk2Closure {d : ℕ} (A : Submodule (ZMod 2) (F2Fun d)) : Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2) { f : F2Fun d | f ∈ A ∧ ∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ f = a * b }

/-- **Universal Quadratic-Rigidity Closure Lemma (`rk2Closure_isMulClosedIn`):**
For EVERY subspace `A ≤ polySubspace d 2` containing `affineSubspace d`, `rk2Closure A` is
automatically multiplicatively closed inside `A` (5-line consequence of `quad_prod_rigidity`)! -/
theorem rk2Closure_isMulClosedIn {d : ℕ} {A : Submodule (ZMod 2) (F2Fun d)}
    (hAff : affineSubspace d ≤ A) (hP2 : A ≤ polySubspace d 2) :
    IsMulClosedIn A (rk2Closure A) := by
  have hle : rk2Closure A ≤ A := by
    apply sup_le hAff
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, _⟩
    exact hfA
  intro u hu v hv huvA
  rcases quad_prod_rigidity u v (hP2 (hle hu)) (hP2 (hle hv)) (hP2 huvA) with
    ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨huvA, a, b, ha, hb, heq⟩)
  · rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
      (Submodule.smul_mem _ β hv))
      (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace d)))

/-! ### 1.2 Asymmetric Binary Polynomial Multiplication, Bipartite ANF, & Symplectic `altMat` Rank -/


theorem polyMulF2Asym_5_5 : polyMulF2Asym 5 5 = polyMulF2 5 := rfl

/-- The `r`-th output coordinate of `polyMulF2Asym na nb` as an element of `F2Fun (na + nb)`. -/
def mulOutFun (na nb : ℕ) (r : Fin (na + nb - 1)) : F2Fun (na + nb) :=
  boolFunToZ2 (fun x => polyMulF2Asym na nb x r)

/-- Linear combination of the outputs of `polyMulF2Asym na nb` with coefficient vector `m`. -/
def mulQuadMask (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) : F2Fun (na + nb) :=
  ∑ r : Fin (na + nb - 1), m r • mulOutFun na nb r

/-- Homogeneous linear form `x ↦ ∑ k, w k * x_k` in `F2Fun d`. -/
def linForm {d : ℕ} (w : Fin d → ZMod 2) : F2Fun d :=
  fun x => ∑ k : Fin d, w k * boolToZ2 (x k)

/-- Constant-`c` function in `F2Fun d`. -/
def constFun {d : ℕ} (c : ZMod 2) : F2Fun d := fun _ => c

/-- Hankel entry `m_{i + j}` for `i : Fin na`, `j : Fin nb`. -/
def hankelEntry (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) (i : Fin na) (j : Fin nb) : ZMod 2 :=
  m ⟨i.val + j.val, by omega⟩

theorem castAdd_ne_natAdd {na nb : ℕ} (i : Fin na) (j : Fin nb) :
    Fin.castAdd nb i ≠ Fin.natAdd na j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem monomialEvalZ2_singleton {d : ℕ} (k : Fin d) (x : Fin d → Bool) :
    monomialEvalZ2 ({k} : Finset (Fin d)) x = boolToZ2 (x k) := by
  simp [monomialEvalZ2]

private theorem monomialEvalZ2_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (x : Fin d → Bool) :
    monomialEvalZ2 ({a, b} : Finset (Fin d)) x = boolToZ2 (x a) * boolToZ2 (x b) := by
  simp [monomialEvalZ2, hab]

private theorem monomialEvalZ2_mul {d : ℕ} (S T : Finset (Fin d)) :
    monomialEvalZ2 S * monomialEvalZ2 T = monomialEvalZ2 (S ∪ T) := by
  classical
  funext x
  simp only [Pi.mul_apply, monomialEvalZ2]
  rw [← Finset.prod_union_inter]
  have hsq : (∏ i ∈ S ∩ T, boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) =
      ∏ i ∈ S ∩ T, boolToZ2 (x i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => z2_mul_self_m5 _
  have hsub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub]
  calc (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) *
        (∏ i ∈ S ∩ T, boolToZ2 (x i))
      = (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) *
          ((∏ i ∈ S ∩ T, boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i))) := by ring
    _ = (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) := by rw [hsq]

theorem anfCoeffAt_eq_zero_of_mem_polySubspace {k d : ℕ} {S : Finset (Fin k)}
    (hS : d < S.card) {f : F2Fun k} (hf : f ∈ polySubspace k d) :
    anfCoeffAt S f = 0 :=
  LinearMap.mem_ker.mp (((polySubspace_le_ker_iff_kills_f2Degree (anfCoeffAt S)).mpr
    (fun _ hg => anfCoeffAt_eq_zero_of_f2Degree_le hS hg)) hf)

private theorem anfCoeffAt_monomialEvalZ2 {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if T = S then 1 else 0 := by
  classical
  by_cases hsub : T ⊆ S
  · by_cases heq : T = S
    · subst heq
      simp only [↓reduceIte]
      change ∑ x ∈ f2Cube T, ∏ i ∈ T, boolToZ2 (x i) = 1
      let ind : Fin d → Bool := fun j => decide (j ∈ T)
      have hind_mem : ind ∈ f2Cube T := by
        simp [f2Cube, ind]
      rw [Finset.sum_eq_single ind]
      · refine Finset.prod_eq_one fun i hi => ?_
        simp [ind, hi, boolToZ2]
      · intro x hx hne
        have hex : ∃ i ∈ T, x i = false := by
          by_contra hall
          push Not at hall
          apply hne
          funext j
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
      apply boolToZ2_inj_m5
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

private theorem mulOutFun_eq_sum (na nb : ℕ) (r : Fin (na + nb - 1)) :
    mulOutFun na nb r =
      ∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = r.val then (1 : ZMod 2) else 0) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  split_ifs <;> simp

private theorem mulQuadMask_eq_sum (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelEntry na nb m i j •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulQuadMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mulOutFun_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : (∑ r : Fin (na + nb - 1),
      m r * ((if i.val + j.val = r.val then (1 : ZMod 2) else 0) *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x)) =
      hankelEntry na nb m i j *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x := by
    rw [Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1))]
    · simp [hankelEntry]
    · intro r _ hr
      have hne : i.val + j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hsingle

private theorem linForm_eq_sum {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w = ∑ k : Fin d, w k • monomialEvalZ2 ({k} : Finset (Fin d)) := by
  funext x
  simp [linForm, monomialEvalZ2_singleton]

private theorem linForm_mem_affineSubspace {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ affineSubspace d := by
  have heq : linForm w = ∑ k : Fin d, w k • (fun x : Fin d → Bool => boolToZ2 (x k)) := by
    funext x; simp [linForm]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coord_mem_affineSubspace d k)

private theorem constFun_mem_affineSubspace {d : ℕ} (c : ZMod 2) :
    constFun (d := d) c ∈ affineSubspace d := by
  have heq : constFun (d := d) c = c • (1 : F2Fun d) := by funext x; simp [constFun]
  rw [heq]
  exact Submodule.smul_mem _ _ (one_mem_affineSubspace d)

private theorem affineSubspace_eq_const_add_linForm {d : ℕ} {f : F2Fun d}
    (hf : f ∈ affineSubspace d) :
    ∃ (c : ZMod 2) (w : Fin d → ZMod 2), f = constFun c + linForm w := by
  refine Submodule.span_induction (p := fun u _ => ∃ c w, u = constFun c + linForm w)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · refine ⟨1, 0, ?_⟩
      funext x; simp [affineBasis, constFun, linForm]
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

private theorem mulQuadMask_mem_polySubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ polySubspace (na + nb) 2 := by
  rw [mulQuadMask_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace ?_)
  exact (Finset.card_le_two)

private theorem ambientSubspace_mulAsym_le_polySubspace (na nb : ℕ) :
    ambientSubspace (polyMulF2Asym na nb) ≤ polySubspace (na + nb) 2 := by
  apply sup_le (affineSubspace_le_polySubspace (by omega))
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  have heq : boolFunToZ2 (fun x => polyMulF2Asym na nb x r) = mulQuadMask na nb (Pi.single r 1) := by
    unfold mulQuadMask mulOutFun
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only
  rw [heq]
  exact mulQuadMask_mem_polySubspace na nb _

private theorem mulQuadMask_mem_ambientSubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ ambientSubspace (polyMulF2Asym na nb) := by
  unfold mulQuadMask
  refine Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self r)))

private theorem ambientSubspace_mulAsym_decomp {na nb : ℕ} {f : F2Fun (na + nb)}
    (hf : f ∈ ambientSubspace (polyMulF2Asym na nb)) :
    ∃ (m : Fin (na + nb - 1) → ZMod 2) (a : F2Fun (na + nb)),
      a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hqm : ∃ m : Fin (na + nb - 1) → ZMod 2, q = mulQuadMask na nb m := by
    refine Submodule.span_induction (p := fun u _ => ∃ m, u = mulQuadMask na nb m) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      unfold mulQuadMask mulOutFun
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    · exact ⟨0, by simp [mulQuadMask]⟩
    · rintro u v _ _ ⟨mu, rfl⟩ ⟨mv, rfl⟩
      exact ⟨mu + mv, by simp [mulQuadMask, add_smul, Finset.sum_add_distrib]⟩
    · rintro c u _ ⟨mu, rfl⟩
      exact ⟨c • mu, by simp [mulQuadMask, Finset.smul_sum, smul_smul]⟩
  obtain ⟨m, rfl⟩ := hqm
  exact ⟨m, a, ha, add_comm a _⟩

private theorem mulQuadMask_add (na nb : ℕ) (m₁ m₂ : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m₁ + mulQuadMask na nb m₂ = mulQuadMask na nb (m₁ + m₂) := by
  simp [mulQuadMask, add_smul, Finset.sum_add_distrib]

private theorem mulQuadMask_zero (na nb : ℕ) :
    mulQuadMask na nb 0 = 0 := by
  simp [mulQuadMask]

/-- Exact 4-term bipartite degree-4 ANF formula for `mulQuadMask m₁ * mulQuadMask m₂`. -/
private theorem anfCoeffAt_mulQuadMask_mul_mulQuadMask {na nb : ℕ}
    (m₁ m₂ : Fin (na + nb - 1) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
        Finset (Fin (na + nb)))
      (mulQuadMask na nb m₁ * mulQuadMask na nb m₂) =
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ := by
  classical
  set S : Finset (Fin (na + nb)) :=
    {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m₁ * mulQuadMask na nb m₂ =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ i' : Fin na, ∑ j' : Fin nb,
        (hankelEntry na nb m₁ i j * hankelEntry na nb m₂ i' j') •
          monomialEvalZ2
            ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
              Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, mulQuadMask_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2
    ext k; simp [or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i i' : Fin na) (j j' : Fin nb),
      ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
        Finset (Fin (na + nb))) = S ↔
      ((i = i₁ ∧ i' = i₂) ∨ (i = i₂ ∧ i' = i₁)) ∧ ((j = j₁ ∧ j' = j₂) ∨ (j = j₂ ∧ j' = j₁)) := by
    intro i i' j j'
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
          Finset (Fin (na + nb))) ↔ x ∈ S := fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
        (castAdd_ne_natAdd _ _).symm, Fin.castAdd_inj, Fin.natAdd_inj, or_false, false_or] at ha1 ha2 hb1 hb2
      constructor
      · rcases ha1 with rfl | rfl <;> rcases ha2 with h2 | h2
        · exact absurd h2.symm hi
        · exact Or.inl ⟨rfl, h2.symm⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd h2.symm hi
      · rcases hb1 with rfl | rfl <;> rcases hb2 with h2 | h2
        · exact absurd h2.symm hj
        · exact Or.inl ⟨rfl, h2.symm⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd h2.symm hj
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (ext k; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  have hsum_pair : ∀ (i : Fin na) (j : Fin nb),
      (∑ i' : Fin na, ∑ j' : Fin nb,
        hankelEntry na nb m₁ i j * hankelEntry na nb m₂ i' j' *
          if ((i = i₁ ∧ i' = i₂) ∨ (i = i₂ ∧ i' = i₁)) ∧
             ((j = j₁ ∧ j' = j₂) ∨ (j = j₂ ∧ j' = j₁)) then (1 : ZMod 2) else 0) =
      if i = i₁ ∧ j = j₁ then hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂
      else if i = i₁ ∧ j = j₂ then hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁
      else if i = i₂ ∧ j = j₁ then hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂
      else if i = i₂ ∧ j = j₂ then hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁
      else 0 := by
    intro i j
    by_cases h1 : i = i₁
    · subst h1
      by_cases h2 : j = j₁
      · subst h2
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single j₂]
          · simp
          · intro j' _ hj'; simp [hj, hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi, hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h3 : j = j₂
        · subst h3
          simp only [h2, and_false, ↓reduceIte, and_self]
          rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single j₁]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi, hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [h2, h3]
    · by_cases h1' : i = i₂
      · subst h1'
        by_cases h2 : j = j₁
        · subst h2
          simp only [h1, false_and, ↓reduceIte, and_self]
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single j₂]
            · simp
            · intro j' _ hj'; simp [hj, hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h3 : j = j₂
          · subst h3
            simp only [h1, h2, false_and, and_false, ↓reduceIte, and_self]
            rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single j₁]
              · simp
              · intro j' _ hj'; simp [hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [h2, h3]
      · simp [h1, h1']
  simp_rw [hsum_pair]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_add j₁ j₂ hj, Finset.sum_eq_add j₁ j₂ hj]
    · simp [hi.symm, hj, hj.symm]; ring
    · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact 2-term A-side degree-3 ANF formula for `mulQuadMask m * linForm w`. -/
theorem anfCoeffAt_mulQuadMask_mul_linForm_A {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) (j₀ : Fin nb) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₁ j₀ * w (Fin.castAdd nb i₂) +
      hankelEntry na nb m i₂ j₀ * w (Fin.castAdd nb i₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, linForm_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      j = j₀ ∧ ((i = i₁ ∧ k = Fin.castAdd nb i₂) ∨ (i = i₂ ∧ k = Fin.castAdd nb i₁)) := by
    intro i j k
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hja : j = j₀ := by
        have hmemj := (hmem (Fin.natAdd na j)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, (castAdd_ne_natAdd _ _).symm,
          false_or] at hmemj
        exact Fin.ext (by have := congrArg Fin.val hmemj; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
        Fin.castAdd_inj, false_or] at ha1 ha2
      refine ⟨hja, ?_⟩
      rcases ha1 with rfl | hk1
      · rcases ha2 with h12 | hk2
        · exact absurd h12.symm hi
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases ha2 with rfl | hk2
        · exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (Fin.castAdd_inj.mp (hk1.trans hk2.symm)) hi
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single (Fin.castAdd nb i₂), Finset.sum_eq_single (Fin.castAdd nb i₁)]
      · simp
      · intro k _ hk; simp [hi.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hi, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact 2-term B-side degree-3 ANF formula for `mulQuadMask m * linForm w`. -/
theorem anfCoeffAt_mulQuadMask_mul_linForm_B {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    (i₀ : Fin na) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₀ j₁ * w (Fin.natAdd na j₂) +
      hankelEntry na nb m i₀ j₂ * w (Fin.natAdd na j₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, linForm_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      i = i₀ ∧ ((j = j₁ ∧ k = Fin.natAdd na j₂) ∨ (j = j₂ ∧ k = Fin.natAdd na j₁)) := by
    intro i j k
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      have hia : i = i₀ := by
        have hmemi := (hmem (Fin.castAdd nb i)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
          or_false, Fin.castAdd_inj] at hmemi
        exact hmemi
      have hnat_inj : ∀ {x y : Fin nb}, Fin.natAdd na x = Fin.natAdd na y → x = y := fun h =>
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton,
        (castAdd_ne_natAdd _ _).symm, false_or] at hb1 hb2
      refine ⟨hia, ?_⟩
      rcases hb1 with hb1' | hk1
      · have rfl1 := hnat_inj hb1'; subst rfl1
        rcases hb2 with hb2' | hk2
        · exact absurd (hnat_inj hb2').symm hj
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases hb2 with hb2' | hk2
        · have rfl2 := hnat_inj hb2'; subst rfl2
          exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (hnat_inj (hk1.trans hk2.symm)) hj
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_add j₁ j₂ hj]
    · rw [Finset.sum_eq_single (Fin.natAdd na j₂), Finset.sum_eq_single (Fin.natAdd na j₁)]
      · simp
      · intro k _ hk; simp [hj.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hj, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; refine Finset.sum_eq_zero fun k _ => by simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pure-Algebraic Rank-1 Lemma (`mul_rank1_of_deg3_mul_lin_zero`):**
If `mulQuadMask na nb m * linForm w ∈ polySubspace (na + nb) 2` for some nonzero `w ≠ 0`, then
EVERY `2×2` Hankel minor of `m` vanishes! -/
private theorem mul_rank1_of_deg3_mul_lin_zero {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2) (hw : w ≠ 0)
    (hdeg2 : mulQuadMask na nb m * linForm w ∈ polySubspace (na + nb) 2)
    (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb) :
    hankelEntry na nb m i₁ j₁ * hankelEntry na nb m i₂ j₂ +
    hankelEntry na nb m i₁ j₂ * hankelEntry na nb m i₂ j₁ = 0 := by
  by_cases hi : i₁ = i₂
  · subst hi; rw [mul_comm (hankelEntry na nb m i₁ j₁)]; exact z2_add_self_m5 _
  by_cases hj : j₁ = j₂
  · subst hj; exact z2_add_self_m5 _
  have hA : ∀ (a b : Fin na) (j : Fin nb),
      hankelEntry na nb m a j * w (Fin.castAdd nb b) =
      hankelEntry na nb m b j * w (Fin.castAdd nb a) := by
    intro a b j
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard : 2 < ({Fin.castAdd nb a, Fin.castAdd nb b, Fin.natAdd na j} :
          Finset (Fin (na + nb))).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [castAdd_ne_natAdd]
        · simp [hab, castAdd_ne_natAdd, Fin.castAdd_inj]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg2
      rw [anfCoeffAt_mulQuadMask_mul_linForm_A m w hab j] at h0
      have hadd := congrArg (· + hankelEntry na nb m b j * w (Fin.castAdd nb a)) h0
      simpa [add_assoc, z2_add_self_m5] using hadd
  have hB : ∀ (i : Fin na) (a b : Fin nb),
      hankelEntry na nb m i a * w (Fin.natAdd na b) =
      hankelEntry na nb m i b * w (Fin.natAdd na a) := by
    intro i a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard : 2 < ({Fin.castAdd nb i, Fin.natAdd na a, Fin.natAdd na b} :
          Finset (Fin (na + nb))).card := by
        have hnat_ne : Fin.natAdd na a ≠ Fin.natAdd na b := fun h =>
          hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hnat_ne]
        · simp [castAdd_ne_natAdd]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg2
      rw [anfCoeffAt_mulQuadMask_mul_linForm_B m w i hab] at h0
      have hadd := congrArg (· + hankelEntry na nb m i b * w (Fin.natAdd na a)) h0
      simpa [add_assoc, z2_add_self_m5] using hadd
  have hex : ∃ k : Fin (na + nb), w k = 1 := by
    by_contra hall
    push Not at hall
    apply hw; funext k
    rcases z2_eq_zero_or_one (w k) with h0 | h1
    · exact h0
    · exact absurd h1 (hall k)
  obtain ⟨k, hk⟩ := hex
  by_cases hlt : k.val < na
  · let i₀ : Fin na := ⟨k.val, hlt⟩
    have hkeq : k = Fin.castAdd nb i₀ := Fin.ext rfl
    have hk' : w (Fin.castAdd nb i₀) = 1 := hkeq ▸ hk
    have e1 := hA i₁ i₀ j₁; rw [hk', mul_one] at e1
    have e2 := hA i₂ i₀ j₂; rw [hk', mul_one] at e2
    have e3 := hA i₁ i₀ j₂; rw [hk', mul_one] at e3
    have e4 := hA i₂ i₀ j₁; rw [hk', mul_one] at e4
    rw [e1, e2, e3, e4]
    have hcomm : hankelEntry na nb m i₀ j₁ * w (Fin.castAdd nb i₁) *
        (hankelEntry na nb m i₀ j₂ * w (Fin.castAdd nb i₂)) =
        hankelEntry na nb m i₀ j₂ * w (Fin.castAdd nb i₁) *
        (hankelEntry na nb m i₀ j₁ * w (Fin.castAdd nb i₂)) := by ring
    rw [hcomm]; exact z2_add_self_m5 _
  · let j₀ : Fin nb := ⟨k.val - na, by omega⟩
    have hkeq : k = Fin.natAdd na j₀ := Fin.ext (by simp [j₀]; omega)
    have hk' : w (Fin.natAdd na j₀) = 1 := hkeq ▸ hk
    have e1 := hB i₁ j₁ j₀; rw [hk', mul_one] at e1
    have e2 := hB i₂ j₂ j₀; rw [hk', mul_one] at e2
    have e3 := hB i₁ j₂ j₀; rw [hk', mul_one] at e3
    have e4 := hB i₂ j₁ j₀; rw [hk', mul_one] at e4
    rw [e1, e2, e3, e4]
    have hcomm : hankelEntry na nb m i₁ j₀ * w (Fin.natAdd na j₁) *
        (hankelEntry na nb m i₂ j₀ * w (Fin.natAdd na j₂)) =
        hankelEntry na nb m i₁ j₀ * w (Fin.natAdd na j₂) *
        (hankelEntry na nb m i₂ j₀ * w (Fin.natAdd na j₁)) := by ring
    rw [hcomm]; exact z2_add_self_m5 _

/-- Exact `d × d` alternating matrix `(parallelogramFunctional i j f)` of `f : F2Fun d`. -/
def altMat {d : ℕ} (f : F2Fun d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => parallelogramFunctional i j f

/-- Column space of a `d × d` matrix over `ZMod 2`. -/
def colSpace {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) : Submodule (ZMod 2) (Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j : Fin d => fun i : Fin d => M i j)

/-- Rank bound predicate `finrank (colSpace M) ≤ k`. -/
def HasAltRankLe {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) (colSpace M) ≤ k

theorem altMat_add {d : ℕ} (f g : F2Fun d) :
    altMat (f + g) = altMat f + altMat g := by
  ext i j; simp [altMat]

private theorem altMat_smul {d : ℕ} (c : ZMod 2) (f : F2Fun d) :
    altMat (c • f) = c • altMat f := by
  ext i j; simp [altMat]

private theorem altMat_eq_zero_of_affine {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d) :
    altMat a = 0 := by
  ext i j
  exact parallelogramFunctional_eq_zero_of_affine i j ha

private theorem altMat_symm {d : ℕ} (f : F2Fun d) (i j : Fin d) :
    altMat f i j = altMat f j i := by
  simp only [altMat, Matrix.of_apply, parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hbv : basisVec2 i j = basisVec2 j i := by
    funext k; simp [basisVec2, Bool.xor_comm]
  rw [hbv]; ring

private theorem parallelogramFunctional_monomialPair {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (a b : Fin d) :
    parallelogramFunctional a b
      (monomialEvalZ2 ({p, q} : Finset (Fin d))) =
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

theorem altMat_mulQuadMask_AA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₁) (Fin.castAdd nb i₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [castAdd_ne_natAdd]

theorem altMat_mulQuadMask_BB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₁ j₂ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₁) (Fin.natAdd na j₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [(castAdd_ne_natAdd _ _).symm]

theorem altMat_mulQuadMask_AB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₀ : Fin na) (j₀ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₀) (Fin.natAdd na j₀) =
      hankelEntry na nb m i₀ j₀ := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j₀)]
      simp
    · intro j _ hj
      rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j)]
      simp [hj.symm, castAdd_ne_natAdd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
    simp [hi.symm, castAdd_ne_natAdd]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem altMat_mulQuadMask_BA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₀ : Fin nb) (i₀ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₀) (Fin.castAdd nb i₀) =
      hankelEntry na nb m i₀ j₀ := by
  rw [altMat_symm, altMat_mulQuadMask_AB]

private theorem ambientSubspace_mulAsym_finrank {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2Asym na nb)) =
      (na + nb) + 1 + (na + nb - 1) := by
  let V := (Fin (na + nb - 1) → ZMod 2) × ZMod 2 × (Fin (na + nb) → ZMod 2)
  let φ : V →ₗ[ZMod 2] ambientSubspace (polyMulF2Asym na nb) :=
    { toFun := fun p =>
        ⟨mulQuadMask na nb p.1 + constFun p.2.1 + linForm p.2.2,
          Submodule.add_mem _ (Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb p.1)
            (Submodule.mem_sup_left (constFun_mem_affineSubspace p.2.1)))
            (Submodule.mem_sup_left (linForm_mem_affineSubspace p.2.2))⟩
      map_add' := fun p q => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) + linForm (p.2.2 + q.2.2)) x =
          (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x +
          (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (r • p.1) + constFun (d := na + nb) (r * p.2.1) + linForm (r • p.2.2)) x =
          r * (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hfun : mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) +
          linForm (p.2.2 + q.2.2) = 0 := by
        have hval := congrArg Subtype.val hpq
        funext x
        have hx : (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x =
            (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x := congrFun hval x
        have hadd := congrArg (· + (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x) hx
        rw [z2_add_self_m5] at hadd
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd ⊢
        rw [← hadd]; ring
      have hm : p.1 + q.1 = 0 := by
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hfun
        rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
          altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt
        simpa [altMat] using halt
      rw [hm, mulQuadMask_zero, zero_add] at hfun
      have hc : p.2.1 + q.2.1 = 0 := by
        have h0 := congrFun hfun (fun _ => false)
        simpa [constFun, linForm, boolToZ2] using h0
      rw [hc] at hfun
      have hw : p.2.2 + q.2.2 = 0 := by
        funext k
        have hk := congrFun hfun (basisVec k)
        simp only [Pi.add_apply, constFun, linForm, zero_add, Pi.zero_apply, basisVec] at hk
        rw [Finset.sum_eq_single k] at hk
        · simpa [boolToZ2] using hk
        · intro j _ hjk; simp [hjk, boolToZ2]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 : p.1 = q.1 := by
        funext r
        have := congrFun hm r
        have hadd := congrArg (· + q.1 r) this
        simpa [add_assoc, z2_add_self_m5] using hadd
      have h2 : p.2.1 = q.2.1 := by
        have hadd := congrArg (· + q.2.1) hc
        simpa [add_assoc, z2_add_self_m5] using hadd
      have h3 : p.2.2 = q.2.2 := by
        funext k
        have := congrFun hw k
        have hadd := congrArg (· + q.2.2 k) this
        simpa [add_assoc, z2_add_self_m5] using hadd
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨f, hf⟩
      obtain ⟨m, a, ha, rfl⟩ := ambientSubspace_mulAsym_decomp hf
      obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
      exact ⟨(m, c, w), by apply Subtype.ext; simp [φ, add_assoc]⟩
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [← heq]
  simp only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]
  omega

private theorem colSpace_add_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) (ZMod 2)) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := rfl
  dsimp only
  rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))

theorem hasAltRankLe_add {d k₁ k₂ : ℕ} {M N : Matrix (Fin d) (Fin d) (ZMod 2)}
    (h1 : HasAltRankLe k₁ M) (h2 : HasAltRankLe k₂ N) :
    HasAltRankLe (k₁ + k₂) (M + N) := by
  unfold HasAltRankLe at h1 h2 ⊢
  have hle := Submodule.finrank_mono (colSpace_add_le M N)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace M) (colSpace N)
  omega

private theorem colSpace_altMat_aff_mul_aff {d : ℕ} {a b : F2Fun d}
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
  dsimp only
  rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem hasAltRankLe_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    HasAltRankLe 2 (altMat (a * b)) := by
  unfold HasAltRankLe
  have hle := Submodule.finrank_mono (colSpace_altMat_aff_mul_aff ha hb)
  set va : Fin d → ZMod 2 := fun i => a (basisVec i) + a (fun _ => false)
  set vb : Fin d → ZMod 2 := fun i => b (basisVec i) + b (fun _ => false)
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({va, vb} : Set (Fin d → ZMod 2))) ≤ 2 := by
    have hrange : ({va, vb} : Set (Fin d → ZMod 2)) = Set.range ![va, vb] := by
      ext v; simp; tauto
    rw [hrange]
    exact finrank_span_range_le_m5 ![va, vb]
  exact hle.trans h2

private theorem finrank_colSpace_ge_of_submatrix_det_ne_zero {d : ℕ} {ι : Type*}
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

theorem finrank_colSpace_altMat_ge_of_hankel_det_ne_zero {na nb k : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (rs : Fin k → Fin na) (cs : Fin k → Fin nb)
    (hdet : (Matrix.of fun u v : Fin k => hankelEntry na nb m (rs u) (cs v)).det ≠ 0) :
    2 * k ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb m))) := by
  let H : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)
  let idx : Fin k ⊕ Fin k → Fin (na + nb) := Sum.elim (Fin.castAdd nb ∘ rs) (Fin.natAdd na ∘ cs)
  have hsub : (altMat (mulQuadMask na nb m)).submatrix idx idx = Matrix.fromBlocks 0 H Hᵀ 0 := by
    ext x y
    cases x <;> cases y <;>
      simp [idx, H, Matrix.submatrix_apply, Matrix.fromBlocks, altMat_mulQuadMask_AA,
        altMat_mulQuadMask_BB, altMat_mulQuadMask_AB, altMat_mulQuadMask_BA]
  have hswap : ((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
      (Equiv.sumComm (Fin k) (Fin k)) id = Matrix.fromBlocks Hᵀ 0 0 H := by
    rw [hsub]
    ext x y
    cases x <;> cases y <;> simp [Matrix.submatrix_apply, Matrix.fromBlocks]
  have hdet_swap :
      (((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
        (Equiv.sumComm (Fin k) (Fin k)) id).det ≠ 0 := by
    rw [hswap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose]
    exact mul_ne_zero hdet hdet
  have hdet_full : ((altMat (mulQuadMask na nb m)).submatrix idx idx).det ≠ 0 := by
    intro h0
    rw [Matrix.det_permute (Equiv.sumComm (Fin k) (Fin k)), h0, mul_zero] at hdet_swap
    exact hdet_swap rfl
  have hge := finrank_colSpace_ge_of_submatrix_det_ne_zero (altMat (mulQuadMask na nb m)) idx idx hdet_full
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp; omega
  rwa [hcard] at hge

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
  rw [hEq]
  exact le_sup_right

private theorem mem_colSpace_and_ne_zero_of_eq_sum_two_prods {d : ℕ} {f : F2Fun d}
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
    have hrange : ({m, a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![m, a, b, c] := by
      ext v; simp; tauto
    rw [hrange]
    exact finrank_span_range_le_m5 ![m, a, b, c]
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
      have hrange3 : ({a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![a, b, c] := by
        ext v; simp; tauto
      exact (Submodule.finrank_mono hsub).trans (by rw [hrange3]; exact finrank_span_range_le_m5 ![a, b, c])
    rw [hEq] at hM; omega
  · rw [hEq]
    exact Submodule.subset_span (by simp)

/-! ### 1.3 Rational-Place Geometry (`Q*`, `Q₆`) & Unified 1-Slack Engine (`mulAsym_mc_ge_r1_add_two`) -/

/-- The 3 rational-place evaluation masks `C(0), C(∞), C(1)` in `Fin (na + nb - 1) → ZMod 2`. -/
def placeMaskC (na nb : ℕ) (p : Fin 3) : Fin (na + nb - 1) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun r => if r.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun r => if r.val = na + nb - 2 then 1 else 0
  | ⟨2, _⟩ => fun _ => 1

/-- The 3 rational-place Hasse-derivative masks `C'(0), C'(∞), C'(1)` in `Fin (na + nb - 1) → ZMod 2`. -/
def placeMaskCp (na nb : ℕ) (p : Fin 3) : Fin (na + nb - 1) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun r => if r.val = 1 then 1 else 0
  | ⟨1, _⟩ => fun r => if r.val = na + nb - 3 then 1 else 0
  | ⟨2, _⟩ => fun r => if r.val % 2 = 1 then 1 else 0

/-- Linear combination in the 3-dim rational-place space `Q*`. -/
def qStarMask (na nb : ℕ) (α : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  ∑ p : Fin 3, α p • placeMaskC na nb p

/-- Linear combination in the 3-dim Hasse-derivative space `Q' = span{C'(p)}`. -/
def qCpMask (na nb : ℕ) (β : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  ∑ p : Fin 3, β p • placeMaskCp na nb p

/-- Linear combination in the 6-dim double-rational space `Q₆ = span{C(p), C'(p)}`. -/
def q6Mask (na nb : ℕ) (α β : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  (∑ p : Fin 3, α p • placeMaskC na nb p) + (∑ p : Fin 3, β p • placeMaskCp na nb p)

/-- Rational-place linear forms `a_p, b_p, a'_p, b'_p` (`p ∈ {0, ∞, 1}`) on `Fin (na + nb)`. -/
def placeVecA (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na - 1 then 1 else 0
  | ⟨2, _⟩ => fun k => if k.val < na then 1 else 0

def placeVecB (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = na then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na + nb - 1 then 1 else 0
  | ⟨2, _⟩ => fun k => if na ≤ k.val then 1 else 0

def placeVecAp (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = 1 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na - 2 then 1 else 0
  | ⟨2, _⟩ => fun k => if k.val < na ∧ k.val % 2 = 1 then 1 else 0

def placeVecBp (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = na + 1 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na + nb - 2 then 1 else 0
  | ⟨2, _⟩ => fun k => if na ≤ k.val ∧ (k.val - na) % 2 = 1 then 1 else 0

/-- Rational subspace `V* = Aff ⊔ Q*` inside `F2Fun (na + nb)`. -/
def VstarSubspace (na nb : ℕ) : Submodule (ZMod 2) (F2Fun (na + nb)) :=
  affineSubspace (na + nb) ⊔
    Submodule.span (ZMod 2) (Set.range fun p : Fin 3 => mulQuadMask na nb (placeMaskC na nb p))

/-- Double-rational subspace `V₆ = Aff ⊔ Q₆` inside `F2Fun (na + nb)`. -/
def V6Subspace (na nb : ℕ) : Submodule (ZMod 2) (F2Fun (na + nb)) :=
  VstarSubspace na nb ⊔
    Submodule.span (ZMod 2) (Set.range fun p : Fin 3 => mulQuadMask na nb (placeMaskCp na nb p))

private theorem linForm_add {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm (u + v) = linForm u + linForm v := by
  funext x
  simp only [linForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem linForm_smul {d : ℕ} (c : ZMod 2) (u : Fin d → ZMod 2) :
    linForm (c • u) = c • linForm u := by
  funext x
  simp only [linForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem linForm_zero {d : ℕ} : linForm (0 : Fin d → ZMod 2) = 0 := by
  funext x; simp [linForm]

private theorem linForm_split_sum {na nb : ℕ} (u v : Fin (na + nb) → ZMod 2)
    (hu : ∀ j : Fin nb, u (Fin.natAdd na j) = 0)
    (hv : ∀ i : Fin na, v (Fin.castAdd nb i) = 0) :
    linForm u * linForm v =
      ∑ i : Fin na, ∑ j : Fin nb,
        (u (Fin.castAdd nb i) * v (Fin.natAdd na j)) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  have h1 : linForm u x = ∑ i : Fin na, u (Fin.castAdd nb i) * boolToZ2 (x (Fin.castAdd nb i)) := by
    unfold linForm
    rw [Fin.sum_univ_add]
    have h0 : (∑ j : Fin nb, u (Fin.natAdd na j) * boolToZ2 (x (Fin.natAdd na j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hu j, zero_mul]
    rw [h0, add_zero]
  have h2 : linForm v x = ∑ j : Fin nb, v (Fin.natAdd na j) * boolToZ2 (x (Fin.natAdd na j)) := by
    unfold linForm
    rw [Fin.sum_univ_add]
    have h0 : (∑ i : Fin na, v (Fin.castAdd nb i) * boolToZ2 (x (Fin.castAdd nb i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hv i, zero_mul]
    rw [h0, zero_add]
  rw [Pi.mul_apply, h1, h2, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  ring

private theorem placeC_eq_mul {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskC na nb p) =
      linForm (placeVecA na nb p) * linForm (placeVecB na nb p) := by
  rw [mulQuadMask_eq_sum, linForm_split_sum]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    fin_cases p
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · have : i.val + j.val = 0 := by omega
        have : na + j.val = na := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        have : na + j.val ≠ na := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        have : na + j.val ≠ na := by omega
        simp_all
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      have hi_le : i.val ≤ na - 1 := by omega
      have hj_le : j.val ≤ nb - 1 := by omega
      by_cases hi : i.val = na - 1 <;> by_cases hj : j.val = nb - 1
      · have : i.val + j.val = na + nb - 2 := by omega
        have : na + j.val = na + nb - 1 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        have : na + j.val ≠ na + nb - 1 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        have : na + j.val ≠ na + nb - 1 := by omega
        simp_all
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      have h1 : i.val < na := i.isLt
      have h2 : na ≤ na + j.val := by omega
      simp [h1, h2]
  · intro j; fin_cases p <;> simp [placeVecA] <;> omega
  · intro i; fin_cases p <;> simp [placeVecB] <;> omega

private theorem placeCp_eq_mul {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskCp na nb p) =
      linForm (placeVecA na nb p) * linForm (placeVecBp na nb p) +
      linForm (placeVecAp na nb p) * linForm (placeVecB na nb p) := by
  rw [mulQuadMask_eq_sum, linForm_split_sum, linForm_split_sum]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    fin_cases p
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        first
        | omega
        | (have : (i.val + j.val = 1) ↔ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
           have : (na + j.val = na + 1) ↔ j.val = 1 := by omega
           have : (na + j.val = na) ↔ j.val = 0 := by omega
           simp_all)
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      have hi_le : i.val ≤ na - 1 := by omega
      have hj_le : j.val ≤ nb - 1 := by omega
      by_cases hi1 : i.val = na - 1 <;> by_cases hi2 : i.val = na - 2 <;>
        by_cases hj1 : j.val = nb - 1 <;> by_cases hj2 : j.val = nb - 2 <;>
        first
        | omega
        | (have : (i.val + j.val = na + nb - 3) ↔
              (i.val = na - 1 ∧ j.val = nb - 2) ∨ (i.val = na - 2 ∧ j.val = nb - 1) := by omega
           have : (na + j.val = na + nb - 2) ↔ j.val = nb - 2 := by omega
           have : (na + j.val = na + nb - 1) ↔ j.val = nb - 1 := by omega
           simp_all)
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      have hi : i.val < na := i.isLt
      have hj : na ≤ na + j.val := by omega
      simp only [Nat.add_sub_cancel_left]
      by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
      · have : (i.val + j.val) % 2 ≠ 1 := by omega
        simp [hi, hj, hio, hjo, this]; decide
      · have : (i.val + j.val) % 2 = 1 := by omega
        simp [hi, hj, hio, hjo, this]
      · have : (i.val + j.val) % 2 = 1 := by omega
        simp [hi, hj, hio, hjo, this]
      · have : (i.val + j.val) % 2 ≠ 1 := by omega
        simp [hi, hj, hio, hjo, this]
  · intro j; fin_cases p <;> simp [placeVecAp] <;> omega
  · intro i; fin_cases p <;> simp [placeVecB] <;> omega
  · intro j; fin_cases p <;> simp [placeVecA] <;> omega
  · intro i; fin_cases p <;> simp [placeVecBp] <;> omega

private theorem placeC_mul_placeCp {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskC na nb p) * mulQuadMask na nb (placeMaskCp na nb p) =
      linForm (placeVecAp na nb p + placeVecBp na nb p) * mulQuadMask na nb (placeMaskC na nb p) := by
  rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p, linForm_add]
  set a := linForm (placeVecA na nb p)
  set b := linForm (placeVecB na nb p)
  set a' := linForm (placeVecAp na nb p)
  set b' := linForm (placeVecBp na nb p)
  calc a * b * (a * b' + a' * b)
      = (a * a) * b * b' + a * (b * b) * a' := by ring
    _ = a * b * b' + a * b * a' := by rw [f2fun_mul_self_m5 a, f2fun_mul_self_m5 b]
    _ = (a' + b') * (a * b) := by ring

private theorem ratLin_mul_placeC {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (p : Fin 3) (cA cB : ZMod 2) :
    linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) *
      mulQuadMask na nb (placeMaskC na nb p) =
      (cA + cB) • mulQuadMask na nb (placeMaskC na nb p) := by
  rw [placeC_eq_mul hna hnb p, linForm_add, linForm_smul, linForm_smul]
  set a := linForm (placeVecA na nb p)
  set b := linForm (placeVecB na nb p)
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha : a x * a x = a x := z2_mul_self_m5 (a x)
  have hb : b x * b x = b x := z2_mul_self_m5 (b x)
  calc (cA * a x + cB * b x) * (a x * b x)
      = cA * (a x * a x) * b x + cB * a x * (b x * b x) := by ring
    _ = cA * a x * b x + cB * a x * b x := by rw [ha, hb]
    _ = (cA + cB) * (a x * b x) := by ring

private theorem ratLin_mul_placeCp {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (p : Fin 3) (cA cB : ZMod 2) :
    ∃ (q : F2Fun (na + nb)) (w' : Fin (na + nb) → ZMod 2),
      q ∈ V6Subspace na nb ∧
      linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) *
        mulQuadMask na nb (placeMaskCp na nb p) =
        q + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm w' +
        linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) *
          mulQuadMask na nb (placeMaskC na nb p) := by
  rcases z2_eq_zero_or_one cA with rfl | rfl <;> rcases z2_eq_zero_or_one cB with rfl | rfl
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    simp [linForm_zero]
  · refine ⟨0, placeVecAp na nb p, Submodule.zero_mem _, ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [zero_smul, one_smul, zero_add]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc b * (a * b' + a' * b)
        = b * a * b' + a' * (b * b) := by ring
      _ = b * a * b' + a' * b := by rw [f2fun_mul_self_m5 b]
      _ = b * a' + b' * (a * b) := by ring
  · refine ⟨0, placeVecBp na nb p, Submodule.zero_mem _, ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [zero_smul, one_smul, add_zero]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc a * (a * b' + a' * b)
        = (a * a) * b' + a' * (a * b) := by ring
      _ = 0 + a * b' + a' * (a * b) := by rw [f2fun_mul_self_m5 a, zero_add]
  · refine ⟨mulQuadMask na nb (placeMaskCp na nb p), 0,
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p)), ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [one_smul, linForm_add, linForm_zero, mul_zero, add_zero]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc (a + b) * (a * b' + a' * b)
        = (a * a) * b' + a' * (a * b) + b' * (a * b) + a' * (b * b) := by ring
      _ = a * b' + a' * (a * b) + b' * (a * b) + a' * b := by
            rw [f2fun_mul_self_m5 a, f2fun_mul_self_m5 b]
      _ = (a * b' + a' * b) + (a' + b') * (a * b) := by ring

private theorem Vstar_le_V6 (na nb : ℕ) : VstarSubspace na nb ≤ V6Subspace na nb := le_sup_left

private theorem V6_le_ambient (na nb : ℕ) :
    V6Subspace na nb ≤ ambientSubspace (polyMulF2Asym na nb) := by
  apply sup_le
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact mulQuadMask_mem_ambientSubspace na nb _
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact mulQuadMask_mem_ambientSubspace na nb _

theorem z2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have hadd := congrArg (· + b) h
  simpa [add_assoc, z2_add_self_m5] using hadd

private theorem mulQuadMask_smul (na nb : ℕ) (r : ZMod 2) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb (r • m) = r • mulQuadMask na nb m := by
  funext x
  unfold mulQuadMask
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem mulQuadMask_qStar_mem_Vstar (na nb : ℕ) (α : Fin 3 → ZMod 2) :
    mulQuadMask na nb (qStarMask na nb α) ∈ VstarSubspace na nb := by
  have heq : mulQuadMask na nb (qStarMask na nb α) =
      ∑ p : Fin 3, α p • mulQuadMask na nb (placeMaskC na nb p) := by
    funext x
    unfold qStarMask mulQuadMask
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p)))

private theorem mulQuadMask_q6_mem_V6 (na nb : ℕ) (α β : Fin 3 → ZMod 2) :
    mulQuadMask na nb (q6Mask na nb α β) ∈ V6Subspace na nb := by
  have heq : mulQuadMask na nb (q6Mask na nb α β) =
      mulQuadMask na nb (qStarMask na nb α) +
        ∑ p : Fin 3, β p • mulQuadMask na nb (placeMaskCp na nb p) := by
    unfold q6Mask qStarMask
    rw [← mulQuadMask_add]
    congr 1
    funext x
    unfold mulQuadMask
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α))
    (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p))))

private theorem Vstar_decomp {na nb : ℕ} {f : F2Fun (na + nb)} (hf : f ∈ VstarSubspace na nb) :
    ∃ (α : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin (na + nb) → ZMod 2),
      f = mulQuadMask na nb (qStarMask na nb α) + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  have hqa : ∃ α : Fin 3 → ZMod 2, q = mulQuadMask na nb (qStarMask na nb α) := by
    refine Submodule.span_induction (p := fun u _ => ∃ α, u = mulQuadMask na nb (qStarMask na nb α))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      apply congrArg (mulQuadMask na nb)
      unfold qStarMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · exact ⟨0, by simp [qStarMask, mulQuadMask_zero]⟩
    · rintro u v _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
      refine ⟨α₁ + α₂, ?_⟩
      rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
      unfold qStarMask; simp [add_smul, Finset.sum_add_distrib]
    · rintro r u _ ⟨α, rfl⟩
      refine ⟨r • α, ?_⟩
      rw [← mulQuadMask_smul]
      apply congrArg (mulQuadMask na nb)
      unfold qStarMask
      simp [Finset.smul_sum, smul_smul]
  obtain ⟨α, rfl⟩ := hqa
  exact ⟨α, c, w, by funext x; simp only [Pi.add_apply]; ring⟩

private theorem V6_decomp {na nb : ℕ} {f : F2Fun (na + nb)} (hf : f ∈ V6Subspace na nb) :
    ∃ (α β : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin (na + nb) → ZMod 2),
      f = mulQuadMask na nb (q6Mask na nb α β) + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, q, hq, rfl⟩
  obtain ⟨α, c, w, rfl⟩ := Vstar_decomp hu
  have hqb : ∃ β : Fin 3 → ZMod 2, q = mulQuadMask na nb (qCpMask na nb β) := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ β, v = mulQuadMask na nb (qCpMask na nb β))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      apply congrArg (mulQuadMask na nb)
      unfold qCpMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · exact ⟨0, by simp [qCpMask, mulQuadMask_zero]⟩
    · rintro u₁ u₂ _ _ ⟨β₁, rfl⟩ ⟨β₂, rfl⟩
      refine ⟨β₁ + β₂, ?_⟩
      rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
      unfold qCpMask; simp [add_smul, Finset.sum_add_distrib]
    · rintro r v _ ⟨β, rfl⟩
      refine ⟨r • β, ?_⟩
      rw [← mulQuadMask_smul]
      apply congrArg (mulQuadMask na nb)
      unfold qCpMask; simp [Finset.smul_sum, smul_smul]
  obtain ⟨β, rfl⟩ := hqb
  refine ⟨α, β, c, w, ?_⟩
  unfold q6Mask qStarMask qCpMask
  rw [← mulQuadMask_add]
  funext x; simp only [Pi.add_apply]; ring

/-- Elementary `GL₂(𝔽₂)` re-basising on a 2-plane in `ZMod 2`:
if `(r₁, r₂)` are two distinct elements of `{q₁, q₂, q₁ + q₂}`, then replacing `(u, v)` by
`(u', v')` with quadratic parts `(r₁, r₂)` shifts `u * v` by an element of `{0, u, v}`. -/
private theorem gl2_rebasis {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]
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
      _ = u + u * v := by rw [f2fun_mul_self_m5 u]
      _ = u * v + u := by ring
  have h2 : (u + v) * v = u * v + v := by
    calc (u + v) * v = u * v + v * v := by ring
      _ = u * v + v := by rw [f2fun_mul_self_m5 v]
  rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with h | h | h
  · exact absurd h.symm hne
  · subst h; exact ⟨ℓ₁, ℓ₂, 0, Or.inl rfl, by simp [u, v]⟩
  · subst h
    refine ⟨ℓ₁, ℓ₁ + ℓ₂, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, h1, add_assoc, f2fun_add_self_m5 u, add_zero]
  · subst h; exact ⟨ℓ₂, ℓ₁, 0, Or.inl rfl, by simp [u, v, mul_comm]⟩
  · exact absurd h.symm hne
  · subst h
    refine ⟨ℓ₂, ℓ₁ + ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, mul_comm v (u + v), h2, add_assoc, f2fun_add_self_m5 v, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₁, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, mul_comm (u + v) u, h1, add_assoc, f2fun_add_self_m5 u, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, h2, add_assoc, f2fun_add_self_m5 v, add_zero]
  · exact absurd h.symm hne

/-- The 4-way structural classification of normalized Type-L degree-4 matching pairs `(α₁, α₂)` in `Q*`
and `(γ₁, δ₁, γ₂, δ₂)` in `Q₆`. -/
def TypeLMatched (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2) : Prop :=
  -- A1: q₁ = 0, q₃ = 0
  (α₁ = 0 ∧ γ₁ = 0 ∧ δ₁ = 0) ∨
  -- A2: q₁ = 0, span{q₃, q₄} = span{C(p), C'(p)}
  (α₁ = 0 ∧ ∃ p : Fin 3,
    ((Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    (((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₁, δ₁) ∨
     ((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₂, δ₂) ∨
     ((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₁ + γ₂, δ₁ + δ₂))) ∨
  -- B1: q₁, q₂ indep, span{q₃, q₄} = span{q₁, q₂}
  (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂ ∧
    ((α₁, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (α₁, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (α₁, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    ((α₂, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (α₂, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (α₂, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂))) ∨
  -- B2: q₁, q₂ indep, ∃ p and x ∈ span{q₁, q₂} \ {0, C(p)} with span{q₃, q₄} = span{C(p), x + C'(p)}
  (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂ ∧ ∃ (p : Fin 3) (x : Fin 3 → ZMod 2),
    x ≠ Pi.single p 1 ∧
    (Pi.single p 1 = α₁ ∨ Pi.single p 1 = α₂ ∨ Pi.single p 1 = α₁ + α₂) ∧
    (x = α₁ ∨ x = α₂ ∨ x = α₁ + α₂) ∧
    ((Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    ((x, Pi.single p 1) = (γ₁, δ₁) ∨
     (x, Pi.single p 1) = (γ₂, δ₂) ∨
     (x, Pi.single p 1) = (γ₁ + γ₂, δ₁ + δ₂)))

/-- Self-contained algebraic certificate for **Theorem 1B (1-Slack Multiplicative Closure)** on
`polyMulF2Asym na nb`, unconditionally yielding `MC(Mul_{na, nb}) ≥ (na + nb - 1) + 2 = na + nb + 1`! -/
structure MulAsymOneSlackCert (na nb : ℕ) : Prop where
  hna : 2 ≤ na
  hnb : 2 ≤ nb
  hNotQ6 : ∃ r₀ : Fin (na + nb - 1), ∀ α β : Fin 3 → ZMod 2, q6Mask na nb α β ≠ Pi.single r₀ 1
  hMinors2 : ∀ m : Fin (na + nb - 1) → ZMod 2,
    (∀ α : Fin 3 → ZMod 2, m ≠ qStarMask na nb α) →
    ∃ (rs : Fin 2 → Fin na) (cs : Fin 2 → Fin nb),
      (Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)).det ≠ 0
  hCase1 : ∀ (g : F2Fun (na + nb)),
    g ∈ polySubspace (na + nb) 2 →
    g ∉ ambientSubspace (polyMulF2Asym na nb) →
    HasAltRankLe 2 (altMat g) →
    ∃ Λ : Fin (na + nb - 1) → ZMod 2, Λ ≠ 0 ∧
      ∀ m : Fin (na + nb - 1) → ZMod 2,
        (HasAltRankLe 2 (altMat (mulQuadMask na nb m)) ∨
         HasAltRankLe 2 (altMat (mulQuadMask na nb m + g))) →
        dotProduct Λ m = 0
  hTypeF_deg4 : ∀ (m : Fin (na + nb - 1) → ZMod 2) (α β : Fin 3 → ZMod 2),
    (∀ α' β', m ≠ q6Mask na nb α' β') →
    q6Mask na nb α β ≠ 0 →
    ∃ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      hankelEntry na nb m i₁ j₁ * hankelEntry na nb (q6Mask na nb α β) i₂ j₂ +
      hankelEntry na nb m i₁ j₂ * hankelEntry na nb (q6Mask na nb α β) i₂ j₁ +
      hankelEntry na nb m i₂ j₁ * hankelEntry na nb (q6Mask na nb α β) i₁ j₂ +
      hankelEntry na nb m i₂ j₂ * hankelEntry na nb (q6Mask na nb α β) i₁ j₁ ≠ 0
  hTypeL_deg4 : ∀ (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2),
    (α₁ = 0 ∨ (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂)) →
    ((γ₁ = 0 ∧ δ₁ = 0) ∨ ((γ₁, δ₁) ≠ (0, 0) ∧ (γ₂, δ₂) ≠ (0, 0) ∧ (γ₁, δ₁) ≠ (γ₂, δ₂))) →
    (∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb (qStarMask na nb α₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₂ +
      hankelEntry na nb (qStarMask na nb α₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₁ +
      hankelEntry na nb (qStarMask na nb α₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₂ +
      hankelEntry na nb (qStarMask na nb α₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₁ =
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₂ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₁ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₂ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₁) →
    TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂
  hTypeL_deg3 : ∀ (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ : Fin (na + nb) → ZMod 2)
    (β : Fin 3 → ZMod 2),
    ((∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
      linForm L₃ * mulQuadMask na nb (∑ p : Fin 3, β p • placeMaskCp na nb p)) ∈
      polySubspace (na + nb) 2 →
    (β = 0 → ∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (∀ p : Fin 3, β = Pi.single p 1 → ∃ cA cB : ZMod 2,
      L₃ = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (β ≠ 0 → (∀ p : Fin 3, β ≠ Pi.single p 1) → L₃ = 0)
  hTypeL_rat_no_rk4 : ∀ (m : Fin (na + nb - 1) → ZMod 2) (p : Fin 3) (cA cB : ZMod 2),
    (∀ α β, m ≠ q6Mask na nb α β) →
    HasAltRankLe 4 (altMat (mulQuadMask na nb m)) →
    (cA • placeVecA na nb p + cB • placeVecB na nb p) ≠ 0 →
    (cA • placeVecA na nb p + cB • placeVecB na nb p) ∉ colSpace (altMat (mulQuadMask na nb m))

private theorem mulQuadMask_mem_Vstar_of_rk2 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (m : Fin (na + nb - 1) → ZMod 2) (hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m))) :
    ∃ α : Fin 3 → ZMod 2, m = qStarMask na nb α := by
  by_contra hnot
  push Not at hnot
  obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 m hnot
  have hge := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m rs cs hdet
  unfold HasAltRankLe at hrk
  omega

private theorem mulAsym_zeroSlack_closed {na nb : ℕ} (cert : MulAsymOneSlackCert na nb) :
    IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb)) (VstarSubspace na nb) := by
  have hle : VstarSubspace na nb ≤ polySubspace (na + nb) 2 :=
    ((Vstar_le_V6 na nb).trans (V6_le_ambient na nb)).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
  intro u hu v hv huvA
  rcases quad_prod_rigidity u v (hle hu) (hle hv) (ambientSubspace_mulAsym_le_polySubspace na nb huvA) with
    ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
  · obtain ⟨m, aff, haff, hdeq⟩ := ambientSubspace_mulAsym_decomp huvA
    have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
      rw [← heq, hdeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
    have hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m)) := by
      rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
    obtain ⟨α, rfl⟩ := mulQuadMask_mem_Vstar_of_rk2 cert m hrk
    rw [hdeq]
    exact Submodule.add_mem _ (mulQuadMask_qStar_mem_Vstar na nb α) (Submodule.mem_sup_left haff)
  · rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
      (Submodule.smul_mem _ β hv))
      (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace (na + nb))))

private theorem mulAsym_not_ambient_le_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {g : F2Fun (na + nb)} (hg : g ∉ ambientSubspace (polyMulF2Asym na nb)) :
    ¬ ambientSubspace (polyMulF2Asym na nb) ≤ V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g} := by
  intro hle
  obtain ⟨r₀, hr₀⟩ := cert.hNotQ6
  have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈
      V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g} :=
    hle (mulQuadMask_mem_ambientSubspace na nb _)
  rcases Submodule.mem_sup.mp hmem with ⟨v₆, hv₆, sg, hsg, heq⟩
  rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
  rcases z2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, add_zero] at heq
    obtain ⟨α, β, cc, ww, hdec⟩ := V6_decomp hv₆
    rw [hdec] at heq
    have hdiff : mulQuadMask na nb (q6Mask na nb α β + Pi.single r₀ 1) + constFun cc + linForm ww = 0 := by
      rw [← mulQuadMask_add]
      have hadd := congrArg (· + mulQuadMask na nb (Pi.single r₀ 1)) heq
      rw [f2fun_add_self_m5] at hadd
      funext x
      have hx := congrFun hadd x
      simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
      rw [← hx]; ring
    apply hr₀ α β
    funext r
    have hna : 1 ≤ na := by have := cert.hna; omega
    have hnb : 1 ≤ nb := by have := cert.hnb; omega
    have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
      by_cases hlt : r.val < nb
      · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
      · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
    obtain ⟨i, j, hij⟩ := hpair
    have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hdiff
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
      hankelEntry] at halt
    have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
    rw [hreq] at halt
    have h0 : q6Mask na nb α β r + Pi.single (M := fun _ => ZMod 2) r₀ 1 r = 0 := by
      simpa [altMat] using halt
    have hadd := congrArg (· + Pi.single (M := fun _ => ZMod 2) r₀ 1 r) h0
    simpa [add_assoc, z2_add_self_m5] using hadd
  · rw [one_smul] at heq
    have hgA : g ∈ ambientSubspace (polyMulF2Asym na nb) := by
      have hsum : g = mulQuadMask na nb (Pi.single r₀ 1) + v₆ := by
        have hadd := congrArg (· + v₆) heq
        funext x
        have hx := congrFun hadd x
        simp only [Pi.add_apply] at hx ⊢
        calc g x = v₆ x + g x + v₆ x := by rw [add_comm (v₆ x) (g x), add_assoc, z2_add_self_m5, add_zero]
          _ = mulQuadMask na nb (Pi.single r₀ 1) x + v₆ x := hx
      rw [hsum]
      exact Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb _) (V6_le_ambient na nb hv₆)
    exact hg hgA

private theorem mulAsym_case1_oneSlack {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v : F2Fun (na + nb)} (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hg_notA : u * v ∉ ambientSubspace (polyMulF2Asym na nb))
    (hg_deg2 : u * v ∈ polySubspace (na + nb) 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun (na + nb)),
      VstarSubspace na nb ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb) ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ ambientSubspace (polyMulF2Asym na nb) ≤ W := by
  set g := u * v
  set A := ambientSubspace (polyMulF2Asym na nb)
  set Ag := A ⊔ Submodule.span (ZMod 2) {g}
  have hV_p2 : VstarSubspace na nb ≤ polySubspace (na + nb) 2 :=
    ((Vstar_le_V6 na nb).trans (V6_le_ambient na nb)).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
  have hg_prod : ∃ a b : F2Fun (na + nb), a ∈ affineSubspace (na + nb) ∧ b ∈ affineSubspace (na + nb) ∧ g = a * b := by
    rcases quad_prod_rigidity u v (hV_p2 hu) (hV_p2 hv) hg_deg2 with h | ⟨α, β, c, heq⟩
    · exact h
    · exfalso; apply hg_notA
      apply (Vstar_le_V6 na nb).trans (V6_le_ambient na nb)
      change u * v ∈ VstarSubspace na nb
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
        (Submodule.smul_mem _ β hv))
        (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace (na + nb))))
  obtain ⟨ga, gb, hga, hgb, hgeq⟩ := hg_prod
  have hgrk2 : HasAltRankLe 2 (altMat g) := by rw [hgeq]; exact hasAltRankLe_aff_mul_aff hga hgb
  obtain ⟨Λ, hΛne, hΛkill⟩ := cert.hCase1 g hg_deg2 hg_notA hgrk2
  refine ⟨rk2Closure Ag, ?_, ?_, ?_⟩
  · apply sup_le
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨?_, linForm (placeVecA na nb p),
        linForm (placeVecB na nb p), linForm_mem_affineSubspace _, linForm_mem_affineSubspace _,
        placeC_eq_mul cert.hna cert.hnb p⟩)
      exact Submodule.mem_sup_left (mulQuadMask_mem_ambientSubspace na nb _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨Submodule.mem_sup_right (Submodule.subset_span rfl), ga, gb, hga, hgb, hgeq⟩)
  · apply rk2Closure_isMulClosedIn (le_sup_left.trans le_sup_left)
    apply sup_le (ambientSubspace_mulAsym_le_polySubspace na nb)
    rw [Submodule.span_singleton_le_iff_mem]; exact hg_deg2
  · -- Show `rk2Closure Ag ≤ H_Λ ⊔ span {g}`, so `¬ A ≤ rk2Closure Ag`.
    let HΛ : Submodule (ZMod 2) (F2Fun (na + nb)) :=
      affineSubspace (na + nb) ⊔
        Submodule.span (ZMod 2) { f : F2Fun (na + nb) | ∃ m, f = mulQuadMask na nb m ∧ dotProduct Λ m = 0 }
    have hW_le : rk2Closure Ag ≤ HΛ ⊔ Submodule.span (ZMod 2) {g} := by
      apply sup_le (le_sup_left.trans le_sup_left)
      apply Submodule.span_le.mpr
      rintro f ⟨hfAg, a, b, ha, hb, rfl⟩
      rcases Submodule.mem_sup.mp hfAg with ⟨fA, hfA, sg, hsg, hfeq⟩
      obtain ⟨m, aff, haff, rfl⟩ := ambientSubspace_mulAsym_decomp hfA
      rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
      have hdot : dotProduct Λ m = 0 := by
        apply hΛkill m
        rcases z2_eq_zero_or_one c with rfl | rfl
        · left
          rw [zero_smul, add_zero] at hfeq
          have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
            rw [← hfeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        · right
          rw [one_smul] at hfeq
          have halt : altMat (mulQuadMask na nb m + g) = altMat (a * b) := by
            have hsum : mulQuadMask na nb m + g = a * b + aff := by
              have hadd := congrArg (· + aff) hfeq
              funext x
              have hx := congrFun hadd x
              simp only [Pi.add_apply] at hx ⊢
              calc mulQuadMask na nb m x + g x =
                    mulQuadMask na nb m x + aff x + g x + aff x := by
                      rw [add_assoc (mulQuadMask na nb m x), add_comm (aff x) (g x), ← add_assoc,
                        add_assoc _ (aff x) (aff x), z2_add_self_m5, add_zero]
                _ = (a * b) x + aff x := hx
            rw [hsum, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
      rw [← hfeq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl, hdot⟩))
          (Submodule.mem_sup_left haff)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
    intro hAle
    have hA_HΛ : A ≤ HΛ ⊔ Submodule.span (ZMod 2) {g} := hAle.trans hW_le
    have hHΛ_le_A : HΛ ≤ A := by
      apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl, _⟩
      exact mulQuadMask_mem_ambientSubspace na nb m
    have hex : ∃ r₀ : Fin (na + nb - 1), Λ r₀ = 1 := by
      by_contra hall; push Not at hall
      apply hΛne; funext r
      rcases z2_eq_zero_or_one (Λ r) with h0 | h1
      · exact h0
      · exact absurd h1 (hall r)
    obtain ⟨r₀, hr₀⟩ := hex
    have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈ HΛ ⊔ Submodule.span (ZMod 2) {g} :=
      hA_HΛ (mulQuadMask_mem_ambientSubspace na nb _)
    rcases Submodule.mem_sup.mp hmem with ⟨h, hh, sg, hsg, heq⟩
    rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, add_zero] at heq
      -- Every element of `HΛ` has `dotProduct Λ m = 0`, contradicting `Λ r₀ = 1`.
      have hHΛ_dot : ∀ f ∈ HΛ, ∃ m a, a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a ∧ dotProduct Λ m = 0 := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
        have hq' : ∃ m, q = mulQuadMask na nb m ∧ dotProduct Λ m = 0 := by
          refine Submodule.span_induction
            (p := fun v _ => ∃ m, v = mulQuadMask na nb m ∧ dotProduct Λ m = 0) ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩
          · exact ⟨0, (mulQuadMask_zero na nb).symm, by simp [dotProduct]⟩
          · rintro u₁ u₂ _ _ ⟨m₁, rfl, h1⟩ ⟨m₂, rfl, h2⟩
            exact ⟨m₁ + m₂, mulQuadMask_add na nb m₁ m₂, by rw [dotProduct_add, h1, h2, add_zero]⟩
          · rintro r v _ ⟨m, rfl, hm⟩
            refine ⟨r • m, ?_, by rw [dotProduct_smul, hm, smul_zero]⟩
            unfold mulQuadMask; simp [Finset.smul_sum, smul_smul]
        obtain ⟨m, rfl, hm⟩ := hq'
        exact ⟨m, a, ha, add_comm a _, hm⟩
      obtain ⟨m, a, ha, hmeq, hmdot⟩ := hHΛ_dot h hh
      rw [hmeq] at heq
      have hmeq' : m = Pi.single r₀ 1 := by
        have hna : 1 ≤ na := by have := cert.hna; omega
        have hnb : 1 ≤ nb := by have := cert.hnb; omega
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) heq
        rw [altMat_add, altMat_eq_zero_of_affine ha] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt; exact halt
      rw [hmeq'] at hmdot
      have hdot1 : dotProduct Λ (Pi.single r₀ 1) = Λ r₀ := by
        unfold dotProduct
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      rw [hdot1, hr₀] at hmdot
      exact absurd hmdot (by decide)
    · rw [one_smul] at heq
      have hgA : g ∈ A := by
        have hsum : g = mulQuadMask na nb (Pi.single r₀ 1) + h := by
          have hadd := congrArg (· + h) heq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply] at hx ⊢
          calc g x = h x + g x + h x := by rw [add_comm (h x) (g x), add_assoc, z2_add_self_m5, add_zero]
            _ = mulQuadMask na nb (Pi.single r₀ 1) x + h x := hx
        rw [hsum]
        exact Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb _) (hHΛ_le_A hh)
      exact hg_notA hgA

private theorem mul_polySubspace_le_add {d k₁ k₂ k₃ : ℕ} (hk : k₁ + k₂ ≤ k₃) {f g : F2Fun d}
    (hf : f ∈ polySubspace d k₁) (hg : g ∈ polySubspace d k₂) :
    f * g ∈ polySubspace d k₃ := by
  refine Submodule.span_induction
    (p := fun u _ => u * g ∈ polySubspace d k₃) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => monomialEvalZ2 S * v ∈ polySubspace d k₃) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨T, hT, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le S T).trans (by omega))
    · simp
    · intro v₁ v₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro r v _ hv; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  · simp
  · intro u₁ u₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

private theorem polySubspace_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    polySubspace d k₁ ≤ polySubspace d k₂ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hk)

/-- **Type-F Closure Lemma:** if `(x₀ + g) * y₀ = f ∈ A_F` (`x₀, y₀ ∈ V₆`, `g ∉ A_F`), then `f ∈ V₆`! -/
private theorem mulAsym_typeF_mem_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {g x₀ y₀ f : F2Fun (na + nb)}
    (hg_notA : g ∉ ambientSubspace (polyMulF2Asym na nb))
    (hx₀ : x₀ ∈ V6Subspace na nb) (hy₀ : y₀ ∈ V6Subspace na nb)
    (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hprod : (x₀ + g) * y₀ = f) :
    f ∈ V6Subspace na nb := by
  have hkill : f * (y₀ + 1) = 0 := by
    rw [← hprod]
    calc (x₀ + g) * y₀ * (y₀ + 1)
        = (x₀ + g) * (y₀ * y₀ + y₀) := by ring
      _ = (x₀ + g) * (y₀ + y₀) := by rw [f2fun_mul_self_m5 y₀]
      _ = (x₀ + g) * 0 := by rw [f2fun_add_self_m5 y₀]
      _ = 0 := mul_zero _
  obtain ⟨fm, faff, hfaff, hfeq⟩ := ambientSubspace_mulAsym_decomp hfA
  have hy1 : y₀ + 1 ∈ V6Subspace na nb :=
    Submodule.add_mem _ hy₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _)))
  obtain ⟨α, β, c, w, hy1eq⟩ := V6_decomp hy1
  by_cases hq : q6Mask na nb α β ≠ 0
  · -- Degree-4 separation on `mulQuadMask fm * mulQuadMask (q6Mask α β)`.
    have hdeg3 : mulQuadMask na nb fm * mulQuadMask na nb (q6Mask na nb α β) ∈
        polySubspace (na + nb) 3 := by
      have hexpand : mulQuadMask na nb fm * mulQuadMask na nb (q6Mask na nb α β) =
          f * (y₀ + 1) +
            mulQuadMask na nb fm * (constFun c + linForm w) +
            faff * (y₀ + 1) := by
        rw [hfeq, hy1eq]
        funext x
        simp only [Pi.mul_apply, Pi.add_apply]
        have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self_m5
        have hstep :
            (mulQuadMask na nb fm x + faff x) *
              (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) +
            mulQuadMask na nb fm x * (constFun c x + linForm w x) +
            faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) =
            mulQuadMask na nb fm x * mulQuadMask na nb (q6Mask na nb α β) x +
            (mulQuadMask na nb fm x * (constFun c x + linForm w x) +
              mulQuadMask na nb fm x * (constFun c x + linForm w x)) +
            (faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) +
              faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x)) := by ring
        rw [hstep, h2, h2, add_zero, add_zero]
      rw [hexpand, hkill, zero_add]
      refine Submodule.add_mem _ ?_ ?_
      · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb fm)
          (affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _
            (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)))
      · have hy1_p2 : y₀ + 1 ∈ polySubspace (na + nb) 2 :=
          ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hy1)
        exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl hfaff) hy1_p2
    have hfm_q6 : ∃ α' β', fm = q6Mask na nb α' β' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hne⟩ := cert.hTypeF_deg4 fm α β hnot hq
      have hcard : 3 < ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
          Finset (Fin (na + nb))).card := by
        have hnat_ne : Fin.natAdd na j₁ ≠ Fin.natAdd na j₂ := fun h =>
          hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hnat_ne]
        · simp [castAdd_ne_natAdd]
        · simp [hi, castAdd_ne_natAdd, Fin.castAdd_inj]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg3
      rw [anfCoeffAt_mulQuadMask_mul_mulQuadMask fm (q6Mask na nb α β) hi hj] at h0
      exact hne h0
    obtain ⟨α', β', rfl⟩ := hfm_q6
    rw [hfeq]
    exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb α' β')
      (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
  · push Not at hq
    rw [hq, mulQuadMask_zero, zero_add] at hy1eq
    by_cases hw : w ≠ 0
    · -- `mulQuadMask fm * linForm w ∈ polySubspace d 2` → rank-1 Hankel → `fm ∈ Q* ≤ Q_6`!
      have hdeg2 : mulQuadMask na nb fm * linForm w ∈ polySubspace (na + nb) 2 := by
        have hexpand : mulQuadMask na nb fm * linForm w =
            f * (y₀ + 1) + mulQuadMask na nb fm * constFun c + faff * (y₀ + 1) := by
          rw [hfeq, hy1eq]
          funext x
          simp only [Pi.mul_apply, Pi.add_apply]
          have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self_m5
          have hstep :
              (mulQuadMask na nb fm x + faff x) * (constFun c x + linForm w x) +
              mulQuadMask na nb fm x * constFun c x +
              faff x * (constFun c x + linForm w x) =
              mulQuadMask na nb fm x * linForm w x +
              (mulQuadMask na nb fm x * constFun c x + mulQuadMask na nb fm x * constFun c x) +
              (faff x * (constFun c x + linForm w x) + faff x * (constFun c x + linForm w x)) := by ring
          rw [hstep, h2, h2, add_zero, add_zero]
        rw [hexpand, hkill, zero_add]
        refine Submodule.add_mem _ ?_ ?_
        · have hsmul : mulQuadMask na nb fm * constFun c = c • mulQuadMask na nb fm := by
            funext x; simp [constFun, mul_comm]
          rw [hsmul]
          exact Submodule.smul_mem _ c (mulQuadMask_mem_polySubspace na nb fm)
        · have hy1_aff : y₀ + 1 ∈ affineSubspace (na + nb) := by
            rw [hy1eq]
            exact Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)
          exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl hfaff)
            (affineSubspace_le_polySubspace le_rfl hy1_aff)
      have hfm_qstar : ∃ α' : Fin 3 → ZMod 2, fm = qStarMask na nb α' := by
        by_contra hnot; push Not at hnot
        obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 fm hnot
        have hdet0 : (Matrix.of fun u v : Fin 2 => hankelEntry na nb fm (rs u) (cs v)).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply]
          have hsub : hankelEntry na nb fm (rs 0) (cs 0) * hankelEntry na nb fm (rs 1) (cs 1) -
              hankelEntry na nb fm (rs 0) (cs 1) * hankelEntry na nb fm (rs 1) (cs 0) =
              hankelEntry na nb fm (rs 0) (cs 0) * hankelEntry na nb fm (rs 1) (cs 1) +
              hankelEntry na nb fm (rs 0) (cs 1) * hankelEntry na nb fm (rs 1) (cs 0) := by
            have hneg : ∀ a : ZMod 2, -a = a := fun a => by rcases z2_eq_zero_or_one a with rfl | rfl <;> decide
            rw [sub_eq_add_neg, hneg]
          rw [hsub]
          exact mul_rank1_of_deg3_mul_lin_zero fm w hw hdeg2 (rs 0) (rs 1) (cs 0) (cs 1)
        exact hdet hdet0
      obtain ⟨α', rfl⟩ := hfm_qstar
      rw [hfeq]
      exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α'))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
    · push Not at hw
      rw [hw, linForm_zero, add_zero] at hy1eq
      rcases z2_eq_zero_or_one c with rfl | rfl
      · -- `y₀ + 1 = 0` ⇒ `y₀ = 1` ⇒ `x₀ + g = f` ⇒ `g ∈ A_F`, contradiction!
        have hy1_1 : y₀ = 1 := by
          have hadd := congrArg (· + (1 : F2Fun (na + nb))) hy1eq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply, Pi.one_apply, constFun, zero_add] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self_m5, add_zero]
            _ = 1 := hx
        rw [hy1_1, mul_one] at hprod
        have hgA : g ∈ ambientSubspace (polyMulF2Asym na nb) := by
          have hsum : g = f + x₀ := by
            have hadd := congrArg (· + x₀) hprod
            funext x
            have hx := congrFun hadd x
            simp only [Pi.add_apply] at hx ⊢
            calc g x = x₀ x + g x + x₀ x := by rw [add_comm (x₀ x) (g x), add_assoc, z2_add_self_m5, add_zero]
              _ = f x + x₀ x := hx
          rw [hsum]
          exact Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)
        exact absurd hgA hg_notA
      · -- `y₀ + 1 = 1` ⇒ `y₀ = 0` ⇒ `f = 0 ∈ V₆`!
        have hy0 : y₀ = 0 := by
          have hadd := congrArg (· + (1 : F2Fun (na + nb))) hy1eq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply, Pi.one_apply, constFun, Pi.zero_apply] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self_m5, add_zero]
            _ = 1 + 1 := hx
            _ = 0 := z2_add_self_m5 1
        rw [hy0, mul_zero] at hprod
        rw [← hprod]
        exact Submodule.zero_mem _

/-- Helper: if `f + v₆ = linForm m * linForm ℓ_a + linForm ℓ_b * linForm ℓ_c` for a rational linear
vector `m = cA • placeVecA p + cB • placeVecB p` and `f ∈ A_F`, `v₆ ∈ V₆`, then `f ∈ V₆`! -/
private theorem mulAsym_typeL_finish {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {f v₆ : F2Fun (na + nb)} (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hv₆ : v₆ ∈ V6Subspace na nb)
    (p : Fin 3) (cA cB : ZMod 2) (ℓa ℓb ℓc : Fin (na + nb) → ZMod 2)
    (heq : f + v₆ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm ℓa +
      linForm ℓb * linForm ℓc) :
    f ∈ V6Subspace na nb := by
  have hfvA : f + v₆ ∈ ambientSubspace (polyMulF2Asym na nb) :=
    Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆)
  obtain ⟨fm, faff, hfaff, hdec⟩ := ambientSubspace_mulAsym_decomp hfvA
  have hfv_V6 : f + v₆ ∈ V6Subspace na nb := by
    by_cases hq6 : ∃ α β, fm = q6Mask na nb α β
    · obtain ⟨α, β, rfl⟩ := hq6
      rw [hdec]
      exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb α β)
        (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
    · exfalso
      push Not at hq6
      have hnotQstar : ∀ α : Fin 3 → ZMod 2, fm ≠ qStarMask na nb α := by
        intro α h; exact hq6 α 0 (by simpa [q6Mask, qStarMask] using h)
      obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 fm hnotQstar
      have hge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb fm))) :=
        finrank_colSpace_altMat_ge_of_hankel_det_ne_zero fm rs cs hdet
      have halt : altMat (mulQuadMask na nb fm) =
          altMat (linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm ℓa +
            linForm ℓb * linForm ℓc) := by
        rw [← heq, hdec, altMat_add, altMat_eq_zero_of_affine hfaff, add_zero]
      have hrk4 : HasAltRankLe 4 (altMat (mulQuadMask na nb fm)) := by
        rw [halt, altMat_add]
        exact hasAltRankLe_add
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
      obtain ⟨hm_ne, hm_mem⟩ := mem_colSpace_and_ne_zero_of_eq_sum_two_prods halt hge4
      exact cert.hTypeL_rat_no_rk4 fm p cA cB hq6 hrk4 hm_ne hm_mem
  have hf_eq : f = (f + v₆) + v₆ := by rw [add_assoc, f2fun_add_self_m5 v₆, add_zero]
  rw [hf_eq]
  exact Submodule.add_mem _ hfv_V6 hv₆

/-- Helper: if `∑_p linForm (L p) * C(p) ∈ polySubspace d 2` (`pm = 0`), then it belongs to `Vstar ≤ V₆`
AND every `L p` is rational! -/
private theorem mulAsym_deg3_pm0_collapse {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (L : Fin 3 → Fin (na + nb) → ZMod 2)
    (hp2 : (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) ∈
      polySubspace (na + nb) 2) :
    (∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) ∈ V6Subspace na nb := by
  have hp2' : (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
      linForm 0 * mulQuadMask na nb (∑ p : Fin 3, (0 : ZMod 2) • placeMaskCp na nb p) ∈
      polySubspace (na + nb) 2 := by
    simpa [linForm_zero] using hp2
  have hrat := (cert.hTypeL_deg3 L 0 0 hp2').1 rfl
  refine ⟨hrat, ?_⟩
  refine Submodule.sum_mem _ fun p _ => ?_
  obtain ⟨cA, cB, hLp⟩ := hrat p
  rw [hLp, ratLin_mul_placeC cert.hna cert.hnb p cA cB]
  exact Submodule.smul_mem _ _
    (Vstar_le_V6 na nb (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p))))

/-- Helper: handle a single-place `C'(p)` cubic term `(∑_r linForm (L r) * C(r)) + linForm L₃ * C'(p) + Q₂ = f'`! -/
private theorem mulAsym_typeL_single_Cp {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {f : F2Fun (na + nb)} (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (p : Fin 3) (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ ℓ₁ ℓ₂ ℓ₄ : Fin (na + nb) → ZMod 2)
    (v₆ : F2Fun (na + nb)) (hv₆ : v₆ ∈ V6Subspace na nb)
    (heq : f + v₆ = (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
      linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p) +
      linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄) :
    f ∈ V6Subspace na nb := by
  have hcubic_p2 :
      (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm L₃ * mulQuadMask na nb (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) ∈
      polySubspace (na + nb) 2 := by
    have hsum_single : (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) =
        placeMaskCp na nb p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum_single]
    have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p) =
        (f + v₆) + linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄ := by
      rw [heq]
      funext x; simp only [Pi.add_apply]
      have h2 := z2_add_self_m5
      set S := (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x
      set T := (linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p)) x
      set Q1 := (linForm ℓ₁ * linForm ℓ₂) x
      set Q2 := (linForm L₃ * linForm ℓ₄) x
      calc S + T
          = S + T + (Q1 + Q1) + (Q2 + Q2) := by rw [h2 Q1, h2 Q2, add_zero, add_zero]
        _ = (S + T + Q1 + Q2) + Q1 + Q2 := by ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact ambientSubspace_mulAsym_le_polySubspace na nb
        (Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  obtain ⟨cA, cB, hL₃⟩ := (cert.hTypeL_deg3 L L₃ (Pi.single p 1) hcubic_p2).2.1 p rfl
  obtain ⟨qp, w', hqp, hred⟩ := ratLin_mul_placeCp cert.hna cert.hnb p cA cB
  rw [hL₃, hred] at heq
  let L' : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
    L r + if r = p then cA • placeVecAp na nb p + cB • placeVecBp na nb p else 0
  have hsumL' :
      (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) =
      (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) *
          mulQuadMask na nb (placeMaskC na nb p) := by
    simp only [L', linForm_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, linForm_add, add_mul]
    · intro r _ hr; simp [hr, linForm_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hL'_p2 : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
      polySubspace (na + nb) 2 := by
    have hrew : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) =
        (f + v₆) + qp + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm (w' + ℓ₄) +
        linForm ℓ₁ * linForm ℓ₂ := by
      rw [heq, hsumL', linForm_add w' ℓ₄]
      funext x; simp only [Pi.add_apply, Pi.mul_apply]
      have h2 := z2_add_self_m5
      set S := (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x
      set m := linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x
      set m' := linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
          mulQuadMask na nb (placeMaskC na nb p) x
      set Q1 := linForm ℓ₁ x * linForm ℓ₂ x
      calc S + m'
          = S + m' + (qp x + qp x) + (m * linForm w' x + m * linForm w' x) +
            (m * linForm ℓ₄ x + m * linForm ℓ₄ x) + (Q1 + Q1) := by
              rw [h2, h2, h2, h2, add_zero, add_zero, add_zero, add_zero]
        _ = (S + (qp x + m * linForm w' x + m') + Q1 + m * linForm ℓ₄ x) + qp x +
            m * (linForm w' x + linForm ℓ₄ x) + Q1 := by ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact ambientSubspace_mulAsym_le_polySubspace na nb
        (Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆))
    · exact ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hqp)
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  have hsumL'_V6 : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
      V6Subspace na nb := (mulAsym_deg3_pm0_collapse cert L' hL'_p2).2
  set v₆' := v₆ + qp + ∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)
  have hv₆' : v₆' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Submodule.add_mem _ hv₆ hqp) hsumL'_V6
  apply mulAsym_typeL_finish cert hfA hv₆' p cA cB (w' + ℓ₄) ℓ₁ ℓ₂
  rw [linForm_add w' ℓ₄]
  have hadd := congrArg (· + qp + ∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) heq
  rw [hsumL'] at hadd
  funext x
  have hx := congrFun hadd x
  simp only [Pi.add_apply, Pi.mul_apply, v₆'] at hx ⊢
  have h2 := z2_add_self_m5
  calc f x + (v₆ x + qp x + (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) x)
      = (f x + v₆ x) + qp x + ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
            mulQuadMask na nb (placeMaskC na nb p) x) := by rw [hsumL']; simp only [Pi.add_apply, Pi.mul_apply]; ring
    _ = ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          (qp x + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * linForm w' x +
            linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x) +
          linForm ℓ₁ x * linForm ℓ₂ x +
          linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * linForm ℓ₄ x) +
          qp x + ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
            mulQuadMask na nb (placeMaskC na nb p) x) := hx
    _ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * (linForm w' x + linForm ℓ₄ x) +
          linForm ℓ₁ x * linForm ℓ₂ x +
          ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
           (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x) +
          (qp x + qp x) +
          (linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x +
           linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x) := by ring
    _ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * (linForm w' x + linForm ℓ₄ x) +
          linForm ℓ₁ x * linForm ℓ₂ x := by rw [h2, h2, h2, add_zero, add_zero, add_zero]

/-- **Type-L Closure Lemma:** if `u * v + x₀ * y₀ = f ∈ A_F` (`u, v ∈ V*`, `x₀, y₀ ∈ V₆`,
`u * v ∉ polySubspace d 2`), then `f ∈ V₆`! -/
private theorem mulAsym_typeL_mem_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v x₀ y₀ f : F2Fun (na + nb)}
    (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hx₀ : x₀ ∈ V6Subspace na nb) (hy₀ : y₀ ∈ V6Subspace na nb)
    (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hg_notp2 : u * v ∉ polySubspace (na + nb) 2)
    (hsum : u * v + x₀ * y₀ = f) :
    f ∈ V6Subspace na nb := by
  -- Step 1: Strip constants from u, v, x₀, y₀ (shifting `f` by an element of `V₆`).
  obtain ⟨α₁, c₁, w₁, hu_eq⟩ := Vstar_decomp hu
  obtain ⟨α₂, c₂, w₂, hv_eq⟩ := Vstar_decomp hv
  obtain ⟨γ₁, δ₁, c₃, w₃, hx_eq⟩ := V6_decomp hx₀
  obtain ⟨γ₂, δ₂, c₄, w₄, hy_eq⟩ := V6_decomp hy₀
  let u' := mulQuadMask na nb (qStarMask na nb α₁) + linForm w₁
  let v' := mulQuadMask na nb (qStarMask na nb α₂) + linForm w₂
  let x' := mulQuadMask na nb (q6Mask na nb γ₁ δ₁) + linForm w₃
  let y' := mulQuadMask na nb (q6Mask na nb γ₂ δ₂) + linForm w₄
  have hu'V : u' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α₁))
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₁)))
  have hv'V : v' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α₂))
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₂)))
  have hx'V : x' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb γ₁ δ₁)
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₃)))
  have hy'V : y' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb γ₂ δ₂)
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₄)))
  have hconst_prod : ∀ (A B : F2Fun (na + nb)) (ca cb : ZMod 2),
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
  let s_const : F2Fun (na + nb) :=
    (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄))
  have hs_const_V : s_const ∈ V6Subspace na nb :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy'V) (Submodule.smul_mem _ _ hx'V))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))
  have huv'_notp2 : u' * v' ∉ polySubspace (na + nb) 2 := by
    intro hp2
    apply hg_notp2
    rw [hsh1]
    exact Submodule.add_mem _ hp2
      (ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))))
  -- Step 2: Normalize `(α₁, α₂)` and `((γ₁, δ₁), (γ₂, δ₂))` via swap / shear.
  have hnorm_Qstar : ∃ (a₁ a₂ : Fin 3 → ZMod 2) (l₁ l₂ : Fin (na + nb) → ZMod 2) (shA : F2Fun (na + nb)),
      (a₁ = 0 ∨ (a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂)) ∧ shA ∈ V6Subspace na nb ∧
      u' * v' = (mulQuadMask na nb (qStarMask na nb a₁) + linForm l₁) *
                (mulQuadMask na nb (qStarMask na nb a₂) + linForm l₂) + shA := by
    by_cases h1 : α₁ = 0
    · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inl h1, Submodule.zero_mem _, by simp [u', v']⟩
    · by_cases h2 : α₂ = 0
      · exact ⟨α₂, α₁, w₂, w₁, 0, Or.inl h2, Submodule.zero_mem _, by simp [u', v', mul_comm]⟩
      · by_cases h12 : α₁ = α₂
        · refine ⟨0, α₂, w₁ + w₂, w₂, v', Or.inl rfl, hv'V, ?_⟩
          have hsum_uv : mulQuadMask na nb (qStarMask na nb 0) + linForm (w₁ + w₂) = u' + v' := by
            dsimp only [u', v']
            rw [h12, linForm_add]
            have hq0 : qStarMask na nb 0 = 0 := by simp [qStarMask]
            rw [hq0, mulQuadMask_zero, zero_add]
            funext z
            simp only [Pi.add_apply]
            have h2 := z2_add_self_m5 (mulQuadMask na nb (qStarMask na nb α₂) z)
            calc linForm w₁ z + linForm w₂ z
                = (mulQuadMask na nb (qStarMask na nb α₂) z + mulQuadMask na nb (qStarMask na nb α₂) z) +
                    (linForm w₁ z + linForm w₂ z) := by rw [h2, zero_add]
              _ = (mulQuadMask na nb (qStarMask na nb α₂) z + linForm w₁ z) +
                    (mulQuadMask na nb (qStarMask na nb α₂) z + linForm w₂ z) := by ring
          rw [hsum_uv]
          calc u' * v' = u' * v' + (v' + v') := by rw [f2fun_add_self_m5 v', add_zero]
            _ = (u' * v' + v' * v') + v' := by rw [f2fun_mul_self_m5 v']; ring
            _ = (u' + v') * v' + v' := by ring
        · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [u', v']⟩
  have hnorm_Q6 : ∃ (g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2) (l₃ l₄ : Fin (na + nb) → ZMod 2) (shB : F2Fun (na + nb)),
      ((g₁ = 0 ∧ d₁ = 0) ∨ ((g₁, d₁) ≠ (0, 0) ∧ (g₂, d₂) ≠ (0, 0) ∧ (g₁, d₁) ≠ (g₂, d₂))) ∧
      shB ∈ V6Subspace na nb ∧
      x' * y' = (mulQuadMask na nb (q6Mask na nb g₁ d₁) + linForm l₃) *
                (mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₄) + shB := by
    by_cases h1 : (γ₁, δ₁) = (0, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact ⟨0, 0, γ₂, δ₂, w₃, w₄, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y']⟩
    · by_cases h2 : (γ₂, δ₂) = (0, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨0, 0, γ₁, δ₁, w₄, w₃, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y', mul_comm]⟩
      · by_cases h12 : (γ₁, δ₁) = (γ₂, δ₂)
        · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
          refine ⟨0, 0, γ₁, δ₁, w₃ + w₄, w₄, y', Or.inl ⟨rfl, rfl⟩, hy'V, ?_⟩
          have hsum_xy : mulQuadMask na nb (q6Mask na nb 0 0) + linForm (w₃ + w₄) = x' + y' := by
            dsimp only [x', y']
            rw [linForm_add]
            have hq0 : q6Mask na nb 0 0 = 0 := by simp [q6Mask]
            rw [hq0, mulQuadMask_zero, zero_add]
            funext z; simp only [Pi.add_apply]
            have h2 := z2_add_self_m5 (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z)
            calc linForm w₃ z + linForm w₄ z
                = (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z) +
                    (linForm w₃ z + linForm w₄ z) := by rw [h2, zero_add]
              _ = (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + linForm w₃ z) +
                    (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + linForm w₄ z) := by ring
          rw [hsum_xy]
          calc x' * y' = x' * y' + (y' + y') := by rw [f2fun_add_self_m5 y', add_zero]
            _ = (x' * y' + y' * y') + y' := by rw [f2fun_mul_self_m5 y']; ring
            _ = (x' + y') * y' + y' := by ring
        · exact ⟨γ₁, δ₁, γ₂, δ₂, w₃, w₄, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [x', y']⟩
  obtain ⟨a₁, a₂, l₁, l₂, shA, ha_norm, hshA_V, hshA_eq⟩ := hnorm_Qstar
  obtain ⟨g₁, d₁, g₂, d₂, l₃, l₄, shB, hg_norm, hshB_V, hshB_eq⟩ := hnorm_Q6
  set U := mulQuadMask na nb (qStarMask na nb a₁) + linForm l₁
  set V := mulQuadMask na nb (qStarMask na nb a₂) + linForm l₂
  set X := mulQuadMask na nb (q6Mask na nb g₁ d₁) + linForm l₃
  set Y := mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₄
  set sh0 := s_const + shA + shB
  have hsh0_V : sh0 ∈ V6Subspace na nb := Submodule.add_mem _ (Submodule.add_mem _ hs_const_V hshA_V) hshB_V
  have hUV_notp2 : U * V ∉ polySubspace (na + nb) 2 := by
    intro hp2; apply huv'_notp2
    rw [hshA_eq]
    exact Submodule.add_mem _ hp2 (ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hshA_V))
  have hUVXY : f + sh0 = U * V + X * Y := by
    rw [← hsum, hsh1, hsh2, hshA_eq, hshB_eq]
    funext z; simp only [Pi.add_apply, sh0, s_const]
    have h2 := z2_add_self_m5
    have hcancel : ∀ p q : ZMod 2, p + q + q = p := fun p q => by rw [add_assoc, h2, add_zero]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  -- Step 3: Extract bipartite deg-4 matching `deg4(a₁, a₂) = deg4((g₁,d₁), (g₂,d₂))`!
  have hdeg4 : ∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb (qStarMask na nb a₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb a₂) i₂ j₂ +
      hankelEntry na nb (qStarMask na nb a₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb a₂) i₂ j₁ +
      hankelEntry na nb (qStarMask na nb a₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb a₂) i₁ j₂ +
      hankelEntry na nb (qStarMask na nb a₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb a₂) i₁ j₁ =
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₂ j₂ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₂ j₁ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₁ j₂ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₁ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hq4_p3 : mulQuadMask na nb (qStarMask na nb a₁) * mulQuadMask na nb (qStarMask na nb a₂) +
        mulQuadMask na nb (q6Mask na nb g₁ d₁) * mulQuadMask na nb (q6Mask na nb g₂ d₂) ∈
        polySubspace (na + nb) 3 := by
      have hrew : mulQuadMask na nb (qStarMask na nb a₁) * mulQuadMask na nb (qStarMask na nb a₂) +
          mulQuadMask na nb (q6Mask na nb g₁ d₁) * mulQuadMask na nb (q6Mask na nb g₂ d₂) =
          (f + sh0) +
          (mulQuadMask na nb (qStarMask na nb a₁) * linForm l₂ +
            linForm l₁ * mulQuadMask na nb (qStarMask na nb a₂) + linForm l₁ * linForm l₂) +
          (mulQuadMask na nb (q6Mask na nb g₁ d₁) * linForm l₄ +
            linForm l₃ * mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₃ * linForm l₄) := by
        rw [hUVXY]
        funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V, X, Y]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hrew]
      have h23 : polySubspace (na + nb) 2 ≤ polySubspace (na + nb) 3 := polySubspace_mono (by omega)
      have h1_p1 : ∀ w, linForm w ∈ polySubspace (na + nb) 1 :=
        fun w => affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace w)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact h23 (ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V)))
      · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₂)
        · rw [mul_comm]; exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₁)
        · exact mul_polySubspace_le_add (by omega) (h1_p1 l₁) (h1_p1 l₂)
      · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₄)
        · rw [mul_comm]; exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₃)
        · exact mul_polySubspace_le_add (by omega) (h1_p1 l₃) (h1_p1 l₄)
    have hcard : 3 < ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
        Finset (Fin (na + nb))).card := by
      have hnat_ne : Fin.natAdd na j₁ ≠ Fin.natAdd na j₂ := fun h =>
        hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hnat_ne]
      · simp [castAdd_ne_natAdd]
      · simp [hi, castAdd_ne_natAdd, Fin.castAdd_inj]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hq4_p3
    rw [map_add, anfCoeffAt_mulQuadMask_mul_mulQuadMask _ _ hi hj,
      anfCoeffAt_mulQuadMask_mul_mulQuadMask _ _ hi hj] at h0
    exact z2_eq_of_add_eq_zero h0
  -- Linear embeddings for `gl2_rebasis` on `Q*` and `Q₆`.
  let embQstar : (Fin 3 → ZMod 2) →ₗ[ZMod 2] F2Fun (na + nb) :=
    { toFun := fun α => mulQuadMask na nb (qStarMask na nb α)
      map_add' := fun α β => by
        rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb); unfold qStarMask; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        dsimp only [RingHom.id_apply]
        rw [← mulQuadMask_smul]; apply congrArg (mulQuadMask na nb)
        unfold qStarMask; simp [Finset.smul_sum, smul_smul] }
  let embQ6 : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] F2Fun (na + nb) :=
    { toFun := fun p => mulQuadMask na nb (q6Mask na nb p.1 p.2)
      map_add' := fun p q => by
        rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
        unfold q6Mask; simp [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r p => by
        dsimp only [RingHom.id_apply]
        rw [← mulQuadMask_smul]; apply congrArg (mulQuadMask na nb)
        unfold q6Mask; simp [smul_add, Finset.smul_sum, smul_smul] }
  have hQstar_sum : ∀ (w : Fin (na + nb) → ZMod 2) (α : Fin 3 → ZMod 2),
      linForm w * mulQuadMask na nb (qStarMask na nb α) =
        ∑ p : Fin 3, linForm (α p • w) * mulQuadMask na nb (placeMaskC na nb p) := by
    intro w α
    have hq : mulQuadMask na nb (qStarMask na nb α) =
        ∑ p : Fin 3, α p • mulQuadMask na nb (placeMaskC na nb p) := by
      funext z; unfold qStarMask mulQuadMask
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [linForm_smul, smul_mul_assoc, mul_smul_comm]
  -- Step 4: Branch on the 4 exhaustive cases of `cert.hTypeL_deg4`!
  rcases cert.hTypeL_deg4 a₁ a₂ g₁ d₁ g₂ d₂ ha_norm hg_norm hdeg4 with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, p, hp1, hp2⟩ |
    ⟨ha1, ha2, ha12, hb1, hb2⟩ |
    ⟨ha1, ha2, ha12, p, x, hx_ne, hp_inA, hx_inA, hp_inB, hx_inB⟩
  · -- **Branch A1 (`a₁ = 0, g₁ = 0, d₁ = 0`):**
    have ha2_ne : a₂ ≠ 0 := by
      intro h0; apply hUV_notp2
      simp only [U, V, h0, qStarMask, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        mulQuadMask_zero, zero_add]
      exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r => a₂ r • l₁ + g₂ r • l₃
    have hexpand : f + sh0 =
        (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) +
        linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
      rw [hUVXY]
      have hU : U = linForm l₁ := by simp [U, qStarMask, mulQuadMask_zero]
      have hX : X = linForm l₃ := by simp [X, q6Mask, mulQuadMask_zero]
      have hY : Y = mulQuadMask na nb (qStarMask na nb g₂) +
          mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) + linForm l₄ := by
        simp only [Y, q6Mask, qStarMask, ← mulQuadMask_add]
      rw [hU, hX, hY]
      simp only [V, L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      ring
    by_cases hd0 : d₂ = 0
    · -- `d₂ = 0`: `pm = 0` collapse!
      rw [hd0] at hexpand
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mulQuadMask_zero, mul_zero,
        add_zero] at hexpand
      have hL_p2 : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
          polySubspace (na + nb) 2 := by
        have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
            (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
          rw [hexpand]; funext z; simp only [Pi.add_apply]
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hrew]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact ambientSubspace_mulAsym_le_polySubspace na nb
            (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))
        · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      obtain ⟨hL_rat, hL_V6⟩ := mulAsym_deg3_pm0_collapse cert L hL_p2
      have hex_p : ∃ p : Fin 3, a₂ p = 1 := by
        by_contra hall; push Not at hall
        apply ha2_ne; funext r
        rcases z2_eq_zero_or_one (a₂ r) with h0 | h1
        · exact h0
        · exact absurd h1 (hall r)
      obtain ⟨p, hp⟩ := hex_p
      obtain ⟨cA, cB, hLp⟩ := hL_rat p
      set sh1 := sh0 + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)
      have hsh1_V : sh1 ∈ V6Subspace na nb := Submodule.add_mem _ hsh0_V hL_V6
      have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
        have hadd := congrArg (· + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) hexpand
        funext z; have hz := congrFun hadd z
        simp only [Pi.add_apply, sh1] at hz ⊢
        have h2 := z2_add_self_m5
        calc f z + (sh0 z + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z)
            = (f z + sh0 z) + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z := by ring
          _ = _ := hz
          _ = linForm l₁ z * linForm l₂ z + linForm l₃ z * linForm l₄ z +
              ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z +
               (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z) := by
                simp only [Pi.mul_apply]; ring
          _ = linForm l₁ z * linForm l₂ z + linForm l₃ z * linForm l₄ z := by rw [h2, add_zero]
      rcases z2_eq_zero_or_one (g₂ p) with hg2p | hg2p
      · -- `L p = l₁` is rational!
        have hl1 : l₁ = cA • placeVecA na nb p + cB • placeVecB na nb p := by
          simpa [L, hp, hg2p] using hLp
        rw [hl1] at hquad
        exact mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₂ l₃ l₄ hquad
      · -- `L p = l₁ + l₃` is rational ⇒ `l₁*l₂ + l₃*l₄ = (l₁+l₃)*l₄ + l₁*(l₂+l₄)`!
        have hl13 : l₁ + l₃ = cA • placeVecA na nb p + cB • placeVecB na nb p := by
          simpa [L, hp, hg2p] using hLp
        apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₄ l₁ (l₂ + l₄)
        rw [hquad, ← hl13, linForm_add, linForm_add]
        funext z; simp only [Pi.add_apply, Pi.mul_apply]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · by_cases hd1 : ∃ p : Fin 3, d₂ = Pi.single p 1
      · obtain ⟨p, rfl⟩ := hd1
        have hsum_single : (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) =
            placeMaskCp na nb p := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ p) h
        rw [hsum_single] at hexpand
        exact mulAsym_typeL_single_Cp cert hfA p L l₃ l₁ l₂ l₄ sh0 hsh0_V hexpand
      · -- `d₂` has weight `≥ 2`: `l₃ = 0` ⇒ `X = 0` ⇒ `U * V = f + sh0 ∈ polySubspace d 2`, contradiction!
        push Not at hd1
        have hcubic_p2 :
            (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
              linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) ∈
            polySubspace (na + nb) 2 := by
          have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
              linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) =
              (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
            rw [hexpand]; funext z; simp only [Pi.add_apply]
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
          rw [hrew]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact ambientSubspace_mulAsym_le_polySubspace na nb
              (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))
          · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        have hl3_0 : l₃ = 0 := (cert.hTypeL_deg3 L l₃ d₂ hcubic_p2).2.2 hd0 hd1
        have hX0 : X = 0 := by simp [X, hl3_0, q6Mask, mulQuadMask_zero, linForm_zero]
        rw [hX0, zero_mul, add_zero] at hUVXY
        exact absurd (hUVXY ▸ ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))) hUV_notp2
  · -- **Branch A2 (`a₁ = 0`, `span{q₃, q₄} = span{C(p), C'(p)}`):**
    have hne : (Pi.single p (1 : ZMod 2), (0 : Fin 3 → ZMod 2)) ≠ ((0 : Fin 3 → ZMod 2), Pi.single p 1) := by
      intro h; have h1 := congrFun (Prod.mk.inj h).1 p; simp at h1
    obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (0, Pi.single p 1) l₃ l₄ hp1 hp2 hne
    have hshR_V : shR ∈ V6Subspace na nb := by
      rcases hshR_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hC_p : embQ6 (Pi.single p 1, 0) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (q6Mask na nb (Pi.single p 1) 0) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    have hCp_p : embQ6 (0, Pi.single p 1) = mulQuadMask na nb (placeMaskCp na nb p) := by
      change mulQuadMask na nb (q6Mask na nb 0 (Pi.single p 1)) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    rw [hC_p, hCp_p] at hre
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
      a₂ r • l₁ + if r = p then placeVecAp na nb p + placeVecBp na nb p + l₄' else 0
    have hL_sum : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
        linForm l₁ * mulQuadMask na nb (qStarMask na nb a₂) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) := by
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, linForm_add, add_mul]
      · intro r _ hr; simp [hr, linForm_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    apply mulAsym_typeL_single_Cp cert hfA p L l₃' l₁ l₂ l₄' (sh0 + shR) (Submodule.add_mem _ hsh0_V hshR_V)
    rw [hL_sum, ← add_assoc, hUVXY]
    have hU : U = linForm l₁ := by simp [U, qStarMask, mulQuadMask_zero]
    have hXY : X * Y = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') + shR := hre
    rw [hU, hXY]
    have hmul : (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') =
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) +
        linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
        linForm l₃' * linForm l₄' := by
      rw [linForm_add]
      calc (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
            (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄')
          = mulQuadMask na nb (placeMaskC na nb p) * mulQuadMask na nb (placeMaskCp na nb p) +
            linForm l₄' * mulQuadMask na nb (placeMaskC na nb p) +
            linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
            linForm l₃' * linForm l₄' := by ring
        _ = _ := by rw [placeC_mul_placeCp cert.hna cert.hnb p]; ring
    rw [hmul]
    funext z; simp only [Pi.add_apply, Pi.mul_apply, V]
    ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
  · -- **Branch B1 (`a₁, a₂` indep, `span{q₃, q₄} = span{a₁, a₂}`):**
    have hne : (a₁, (0 : Fin 3 → ZMod 2)) ≠ (a₂, (0 : Fin 3 → ZMod 2)) := fun h =>
      ha12 (Prod.mk.inj h).1
    obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (a₁, 0) (a₂, 0) l₃ l₄ hb1 hb2 hne
    have hshR_V : shR ∈ V6Subspace na nb := by
      rcases hshR_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hA1 : embQ6 (a₁, 0) = mulQuadMask na nb (qStarMask na nb a₁) := by
      change mulQuadMask na nb (q6Mask na nb a₁ 0) = _; simp [q6Mask, qStarMask]
    have hA2 : embQ6 (a₂, 0) = mulQuadMask na nb (qStarMask na nb a₂) := by
      change mulQuadMask na nb (q6Mask na nb a₂ 0) = _; simp [q6Mask, qStarMask]
    rw [hA1, hA2] at hre
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r => a₁ r • (l₂ + l₄') + a₂ r • (l₁ + l₃')
    have hL_eq : f + (sh0 + shR) =
        (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
      rw [← add_assoc, hUVXY]
      have hXY : X * Y = (mulQuadMask na nb (qStarMask na nb a₁) + linForm l₃') *
          (mulQuadMask na nb (qStarMask na nb a₂) + linForm l₄') + shR := hre
      rw [hXY]
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    have hL_p2 : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
        polySubspace (na + nb) 2 := by
      have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
          (f + (sh0 + shR)) + linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
        rw [hL_eq]; funext z; simp only [Pi.add_apply]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hrew]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb (Submodule.add_mem _ hsh0_V hshR_V)))
      · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    obtain ⟨hL_rat, hL_V6⟩ := mulAsym_deg3_pm0_collapse cert L hL_p2
    set sh1 := (sh0 + shR) + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)
    have hsh1_V : sh1 ∈ V6Subspace na nb := Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshR_V) hL_V6
    have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
      have hadd := congrArg (· + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) hL_eq
      funext z; have hz := congrFun hadd z
      simp only [Pi.add_apply, sh1] at hz ⊢
      have h2 := z2_add_self_m5
      calc f z + (sh0 z + shR z + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z)
          = f z + (sh0 z + shR z) + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z := by ring
        _ = _ := hz
        _ = linForm l₁ z * linForm l₂ z + linForm l₃' z * linForm l₄' z +
            ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z +
             (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z) := by
              simp only [Pi.mul_apply]; ring
        _ = linForm l₁ z * linForm l₂ z + linForm l₃' z * linForm l₄' z := by rw [h2, add_zero]
    -- Since `a₁ ≠ a₂`, there exists `p : Fin 3` where `a₁ p ≠ a₂ p`!
    have hex_diff : ∃ p : Fin 3, a₁ p ≠ a₂ p := by
      by_contra hall; push Not at hall
      exact ha12 (funext hall)
    obtain ⟨p, hdiff⟩ := hex_diff
    obtain ⟨cA, cB, hLp⟩ := hL_rat p
    rcases z2_eq_zero_or_one (a₁ p) with h1 | h1 <;> rcases z2_eq_zero_or_one (a₂ p) with h2 | h2
    · exact absurd (h1.trans h2.symm) hdiff
    · -- `L p = l₁ + l₃'` is rational!
      have hl13 : l₁ + l₃' = cA • placeVecA na nb p + cB • placeVecB na nb p := by
        simpa [L, h1, h2] using hLp
      apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₄' l₁ (l₂ + l₄')
      rw [hquad, ← hl13, linForm_add, linForm_add]
      funext z; simp only [Pi.add_apply, Pi.mul_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · -- `L p = l₂ + l₄'` is rational!
      have hl24 : l₂ + l₄' = cA • placeVecA na nb p + cB • placeVecB na nb p := by
        simpa [L, h1, h2] using hLp
      apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₃' (l₁ + l₃') l₂
      rw [hquad, ← hl24, linForm_add, linForm_add]
      funext z; simp only [Pi.add_apply, Pi.mul_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · exact absurd (h1.trans h2.symm) hdiff
  · -- **Branch B2 (`q₁ = q₃ = C(p)`, `q₂ = x`, `q₄ = x + C'(p)`):**
    obtain ⟨l₁', l₂', shRA, hshRA_cases, hreA⟩ :=
      gl2_rebasis embQstar a₁ a₂ (Pi.single p 1) x l₁ l₂ hp_inA hx_inA hx_ne.symm
    have hneB : (Pi.single p (1 : ZMod 2), (0 : Fin 3 → ZMod 2)) ≠ (x, Pi.single p 1) := by
      intro h; have h1 := congrFun (Prod.mk.inj h).2 p; simp at h1
    obtain ⟨l₃', l₄', shRB, hshRB_cases, hreB⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (x, Pi.single p 1) l₃ l₄ hp_inB hx_inB hneB
    have hshRA_V : shRA ∈ V6Subspace na nb := by
      rcases hshRA_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb a₁))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₁)))
      · exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb a₂))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₂)))
    have hshRB_V : shRB ∈ V6Subspace na nb := by
      rcases hshRB_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hA_Cp : embQstar (Pi.single p 1) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (qStarMask na nb (Pi.single p 1)) = _
      apply congrArg (mulQuadMask na nb); unfold qStarMask; simp
    have hB_Cp : embQ6 (Pi.single p 1, 0) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (q6Mask na nb (Pi.single p 1) 0) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    have hB_xCp : embQ6 (x, Pi.single p 1) =
        mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) := by
      change mulQuadMask na nb (q6Mask na nb x (Pi.single p 1)) = _
      unfold q6Mask qStarMask
      rw [← mulQuadMask_add]; congr 1
      apply congrArg (mulQuadMask na nb)
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hA_Cp] at hreA
    rw [hB_Cp, hB_xCp] at hreB
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
      x r • (l₁' + l₃') + if r = p then placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄' else 0
    have hL_sum : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
        linForm (l₁' + l₃') * mulQuadMask na nb (qStarMask na nb x) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) := by
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, linForm_add, add_mul]
      · intro r _ hr; simp [hr, linForm_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    apply mulAsym_typeL_single_Cp cert hfA p L l₃' l₁' l₂' l₄' (sh0 + shRA + shRB)
      (Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshRA_V) hshRB_V)
    rw [hL_sum]
    have hUV : U * V = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
        (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') + shRA := hreA
    have hXY : X * Y = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') +
        shRB := hreB
    have hcomb : f + (sh0 + shRA + shRB) = (U * V + shRA) + (X * Y + shRB) := by
      rw [← add_assoc, ← add_assoc, hUVXY]
      funext z; simp only [Pi.add_apply]; ring
    rw [hcomb, hUV, hXY]
    have hprod_cancel :
        (mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
          (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') +
        (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
          (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') =
        linForm (l₁' + l₃') * mulQuadMask na nb (qStarMask na nb x) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) +
        linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
        linForm l₁' * linForm l₂' + linForm l₃' * linForm l₄' := by
      have hCCp := placeC_mul_placeCp cert.hna cert.hnb p
      rw [linForm_add] at hCCp
      rw [linForm_add, linForm_add, linForm_add, linForm_add]
      funext z
      have hCCpz := congrFun hCCp z
      simp only [Pi.add_apply, Pi.mul_apply] at hCCpz ⊢
      have heq1 :
          (mulQuadMask na nb (placeMaskC na nb p) z + linForm l₁' z) *
            (mulQuadMask na nb (qStarMask na nb x) z + linForm l₂' z) +
          (mulQuadMask na nb (placeMaskC na nb p) z + linForm l₃' z) *
            (mulQuadMask na nb (qStarMask na nb x) z + mulQuadMask na nb (placeMaskCp na nb p) z +
              linForm l₄' z) =
          (linForm l₁' z + linForm l₃' z) * mulQuadMask na nb (qStarMask na nb x) z +
          mulQuadMask na nb (placeMaskC na nb p) z * mulQuadMask na nb (placeMaskCp na nb p) z +
          (linForm l₂' z + linForm l₄' z) * mulQuadMask na nb (placeMaskC na nb p) z +
          linForm l₃' z * mulQuadMask na nb (placeMaskCp na nb p) z +
          linForm l₁' z * linForm l₂' z + linForm l₃' z * linForm l₄' z +
          (2 : ZMod 2) * (mulQuadMask na nb (placeMaskC na nb p) z *
            mulQuadMask na nb (qStarMask na nb x) z) := by ring
      rw [heq1, hCCpz, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
      ring
    funext z
    have hpc := congrFun hprod_cancel z
    simp only [Pi.add_apply, Pi.mul_apply] at hpc ⊢
    have h2 := z2_add_self_m5
    calc _ = ((mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
                (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') +
              (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
                (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) +
                  linForm l₄')) z + (shRA z + shRA z) + (shRB z + shRB z) := by
                simp only [Pi.add_apply, Pi.mul_apply]; ring
      _ = _ := by rw [h2, h2, add_zero, add_zero]; simp only [Pi.add_apply, Pi.mul_apply]; exact hpc

private theorem mulAsym_case2_oneSlack {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v : F2Fun (na + nb)} (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hg_notA : u * v ∉ ambientSubspace (polyMulF2Asym na nb))
    (hg_notp2 : u * v ∉ polySubspace (na + nb) 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun (na + nb)),
      VstarSubspace na nb ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb) ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ ambientSubspace (polyMulF2Asym na nb) ≤ W := by
  set g := u * v
  set W := V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g}
  refine ⟨W, sup_le_sup_right (Vstar_le_V6 na nb) _, ?_, mulAsym_not_ambient_le_V6 cert hg_notA⟩
  intro x hx y hy hxy
  rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, sx, hsx, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsx with ⟨α, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, sy, hsy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsy with ⟨β, rfl⟩
  rcases Submodule.mem_sup.mp hxy with ⟨f, hfA, sf, hsf, hfeq⟩
  rcases Submodule.mem_span_singleton.mp hsf with ⟨γ, rfl⟩
  have hmem_of_fV6 : f ∈ V6Subspace na nb → f + γ • g ∈ W := fun hfV =>
    Submodule.add_mem _ (Submodule.mem_sup_left hfV)
      (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.subset_span rfl)))
  rw [← hfeq]
  apply hmem_of_fV6
  rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
  · -- `α = 0, β = 0`: `x₀ * y₀ = f + γ • g`.
    simp only [zero_smul, add_zero] at hfeq
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · -- `γ = 0`: `f = x₀ * y₀ ∈ A_F` (`quad_prod_rigidity` + `hMinors2`!).
      rw [zero_smul, add_zero] at hfeq
      have hV6_p2 : V6Subspace na nb ≤ polySubspace (na + nb) 2 :=
        (V6_le_ambient na nb).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
      rcases quad_prod_rigidity x₀ y₀ (hV6_p2 hx₀) (hV6_p2 hy₀)
          (hfeq ▸ ambientSubspace_mulAsym_le_polySubspace na nb hfA) with
        ⟨a, b, ha, hb, heq⟩ | ⟨c₁, c₂, c₃, heq⟩
      · obtain ⟨m, aff, haff, hdeq⟩ := ambientSubspace_mulAsym_decomp hfA
        have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
          rw [← heq, ← hfeq, hdeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
        have hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m)) := by
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        obtain ⟨α', rfl⟩ := mulQuadMask_mem_Vstar_of_rk2 cert m hrk
        rw [hdeq]
        exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α'))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left haff))
      · rw [hfeq, heq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ c₁ hx₀)
          (Submodule.smul_mem _ c₂ hy₀))
          (Submodule.smul_mem _ c₃ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
    · -- `γ = 1`: `u * v + x₀ * y₀ = f ∈ A_F` (**Type L**!).
      rw [one_smul] at hfeq
      have hsum : u * v + x₀ * y₀ = f := by
        have hadd := congrArg (· + g) hfeq
        funext z; have hz := congrFun hadd z
        simp only [Pi.add_apply, g] at hz ⊢
        calc (u * v) z + (x₀ * y₀) z = (x₀ * y₀) z + (u * v) z := by ring
          _ = f z + (u * v) z + (u * v) z := hz.symm
          _ = f z := by rw [add_assoc, z2_add_self_m5, add_zero]
      exact mulAsym_typeL_mem_V6 cert hu hv hx₀ hy₀ hfA hg_notp2 hsum
  · -- `α = 0, β = 1`: `x₀ * (y₀ + g) = f + γ • g` (**Type F**!).
    simp only [zero_smul, add_zero, one_smul] at hfeq
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      rw [mul_comm] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hy₀ hx₀ hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (y₀ + g) * (x₀ + 1) = f + y₀ := by
        calc (y₀ + g) * (x₀ + 1) = x₀ * (y₀ + g) + (y₀ + g) := by ring
          _ = (f + g) + (y₀ + g) := by rw [← hfeq]
          _ = f + y₀ + (g + g) := by ring
          _ = f + y₀ := by rw [f2fun_add_self_m5 g, add_zero]
      have hfyV : f + y₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hy₀
          (Submodule.add_mem _ hx₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hy₀)) hred
      have hf_eq : f = (f + y₀) + y₀ := by rw [add_assoc, f2fun_add_self_m5 y₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfyV hy₀
  · -- `α = 1, β = 0`: `(x₀ + g) * y₀ = f + γ • g` (**Type F**!).
    simp only [zero_smul, add_zero, one_smul] at hfeq
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hx₀ hy₀ hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (x₀ + g) * (y₀ + 1) = f + x₀ := by
        calc (x₀ + g) * (y₀ + 1) = (x₀ + g) * y₀ + (x₀ + g) := by ring
          _ = (f + g) + (x₀ + g) := by rw [← hfeq]
          _ = f + x₀ + (g + g) := by ring
          _ = f + x₀ := by rw [f2fun_add_self_m5 g, add_zero]
      have hfxV : f + x₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hx₀
          (Submodule.add_mem _ hy₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)) hred
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self_m5 x₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfxV hx₀
  · -- `α = 1, β = 1`: `(x₀ + g) * (y₀ + g) = (x₀ + g) * (x₀ + y₀ + 1)` (**Type F**!).
    simp only [one_smul] at hfeq
    have hdiag : (x₀ + g) * (y₀ + g) = (x₀ + g) * (x₀ + y₀ + 1) := by
      calc (x₀ + g) * (y₀ + g) = x₀ * y₀ + x₀ * g + g * y₀ + g * g := by ring
        _ = x₀ * y₀ + x₀ * g + g * y₀ + g := by rw [f2fun_mul_self_m5 g]
        _ = x₀ * x₀ + x₀ + x₀ * y₀ + x₀ * g + g * y₀ + g := by
              rw [f2fun_mul_self_m5 x₀, f2fun_add_self_m5 x₀, zero_add]
        _ = (x₀ + g) * (x₀ + y₀ + 1) := by ring
    rw [hdiag] at hfeq
    have hxy1_V : x₀ + y₀ + 1 ∈ V6Subspace na nb :=
      Submodule.add_mem _ (Submodule.add_mem _ hx₀ hy₀)
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _)))
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hx₀ hxy1_V hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (x₀ + g) * (x₀ + y₀) = f + x₀ := by
        have h1 : x₀ + y₀ = (x₀ + y₀ + 1) + 1 := by
          rw [add_assoc, f2fun_add_self_m5 (1 : F2Fun (na + nb)), add_zero]
        rw [h1]
        calc (x₀ + g) * (x₀ + y₀ + 1 + 1) = (x₀ + g) * (x₀ + y₀ + 1) + (x₀ + g) := by ring
          _ = (f + g) + (x₀ + g) := by rw [← hfeq]
          _ = f + x₀ + (g + g) := by ring
          _ = f + x₀ := by rw [f2fun_add_self_m5 g, add_zero]
      have hfxV : f + x₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hx₀ (Submodule.add_mem _ hx₀ hy₀)
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)) hred
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self_m5 x₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfxV hx₀

/-- **Unified 1-Slack Multiplicative Complexity Floor (`mulAsym_mc_ge_r1_add_two`):**
Any `MulAsymOneSlackCert na nb` unconditionally proves `na + nb + 1 ≤ C.mcSize` (i.e. `r₁ + 2 ≤ MC`)
for EVERY unrestricted-depth `MCCircuit (na + nb) (na + nb - 1)` computing `polyMulF2Asym na nb`! -/
theorem mulAsym_mc_ge_r1_add_two {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (C : MCCircuit (na + nb) (na + nb - 1))
    (hC : ∀ x, C.eval x = polyMulF2Asym na nb x) :
    (na + nb - 1) + 2 ≤ C.mcSize := by
  have hProper : ¬ ambientSubspace (polyMulF2Asym na nb) ≤ VstarSubspace na nb := by
    intro hle
    have hnot := mulAsym_not_ambient_le_V6 cert (g := fun _ => 0)
    -- Directly use `cert.hNotQ6`:
    obtain ⟨r₀, hr₀⟩ := cert.hNotQ6
    have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈ VstarSubspace na nb :=
      hle (mulQuadMask_mem_ambientSubspace na nb _)
    obtain ⟨α, c, w, heq⟩ := Vstar_decomp hmem
    apply hr₀ α 0
    have hna : 1 ≤ na := by have := cert.hna; omega
    have hnb : 1 ≤ nb := by have := cert.hnb; omega
    funext r
    have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
      by_cases hlt : r.val < nb
      · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
      · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
    obtain ⟨i, j, hij⟩ := hpair
    have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) heq
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
      hankelEntry] at halt
    have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
    rw [hreq] at halt
    simpa [q6Mask, qStarMask] using halt.symm
  refine mc_ge_of_oneSlack_closure (polyMulF2Asym na nb) (VstarSubspace na nb)
    le_sup_left (mulAsym_zeroSlack_closed cert) hProper
    (ambientSubspace_mulAsym_finrank (by have := cert.hna; omega) (by have := cert.hnb; omega))
    ?_ C hC
  intro u hu v hv huv_notA
  by_cases hp2 : u * v ∈ polySubspace (na + nb) 2
  · exact mulAsym_case1_oneSlack cert hu hv huv_notA hp2
  · exact mulAsym_case2_oneSlack cert hu hv huv_notA hp2

/-- Full-`B₂` transfer of `mulAsym_mc_ge_r1_add_two`. -/
theorem mulAsym_b2_nonlinear_ge_r1_add_two {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (C : B2Circuit (na + nb) (na + nb - 1))
    (hC : ∀ x, C.eval x = polyMulF2Asym na nb x) :
    (na + nb - 1) + 2 ≤ C.nonlinearGateCount := by
  let M : MCCircuit (na + nb) (na + nb - 1) := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = polyMulF2Asym na nb x := fun x =>
    (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mulAsym_mc_ge_r1_add_two cert M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h


end MulMCFiniteLadder.Foundation
