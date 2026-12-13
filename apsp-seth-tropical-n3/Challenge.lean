module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
/-! Statement interface for the headline theorems in `Solution`. -/

@[expose] public section
set_option warn.sorry false

namespace ApspSethTropical
open scoped BigOperators Classical

/-! ## Tropical circuit bounds -/
abbrev MatVar (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def minPlusMulInt {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i k : Fin n) : ℤ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => A i j + B j k)
inductive TropicalGate (n : ℕ) (idx : ℕ) where
  | varA (i j : Fin n)
  | varB (j k : Fin n)
  | const (c : ℤ)
  | shift (w : Fin idx) (c : ℤ)
  | minGate (l r : Fin idx)
  | addGate (l r : Fin idx)
structure TropicalCircuit (n : ℕ) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, TropicalGate n g.val
  out : Fin n → Fin n → Fin numGates
def TropicalCircuit.evalAux {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) : ∀ (g : ℕ), g < C.numGates → ℤ
  | g, hg => match C.gates ⟨g, hg⟩ with
    | .varA i j => A i j
    | .varB j k => B j k
    | .const c => c
    | .shift w c => C.evalAux A B w.val (Nat.lt_trans w.isLt hg) + c
    | .minGate l r =>
      min (C.evalAux A B l.val (Nat.lt_trans l.isLt hg))
          (C.evalAux A B r.val (Nat.lt_trans r.isLt hg))
    | .addGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) +
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
termination_by g => g
def TropicalCircuit.eval {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) (g : Fin C.numGates) : ℤ := C.evalAux A B g.val g.isLt
def TropicalCircuit.isAddGate {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with | .addGate _ _ => true | _ => false
def TropicalCircuit.isMinGate {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with | .minGate _ _ => true | _ => false
def TropicalCircuit.addCount {n : ℕ} (C : TropicalCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true)).card
def TropicalCircuit.minCount {n : ℕ} (C : TropicalCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true)).card
def TropicalCircuit.ComputesMinPlusMM {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n) : Prop :=
  ∀ (A B : Fin n → Fin n → ℤ) (i k : Fin n), C.eval A B (C.out i k) = minPlusMulInt hn A B i k
theorem minPlusMM_tropical_add_ge_cube {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : n ^ 3 ≤ C.addCount := by sorry
theorem minPlusMM_tropical_total_ge {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : 2 * n ^ 3 - n ^ 2 ≤ C.addCount + C.minCount := by sorry

/-! ## Monotone arithmetic circuit bound -/
def matMulNat {n : ℕ} (A B : Fin n → Fin n → ℕ) (i k : Fin n) : ℕ := ∑ j : Fin n, A i j * B j k
inductive MonoArithGate (n : ℕ) (idx : ℕ) where
  | varA (i j : Fin n)
  | varB (j k : Fin n)
  | const (c : ℕ)
  | scale (w : Fin idx) (c : ℕ)
  | addGate (l r : Fin idx)
  | mulGate (l r : Fin idx)
structure MonoArithCircuit (n : ℕ) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, MonoArithGate n g.val
  out : Fin n → Fin n → Fin numGates
def MonoArithCircuit.evalAux {n : ℕ} (C : MonoArithCircuit n)
    (A B : Fin n → Fin n → ℕ) : ∀ (g : ℕ), g < C.numGates → ℕ
  | g, hg => match C.gates ⟨g, hg⟩ with
    | .varA i j => A i j
    | .varB j k => B j k
    | .const c => c
    | .scale w c => c * C.evalAux A B w.val (Nat.lt_trans w.isLt hg)
    | .addGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) +
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
    | .mulGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) *
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
termination_by g => g
def MonoArithCircuit.eval {n : ℕ} (C : MonoArithCircuit n)
    (A B : Fin n → Fin n → ℕ) (g : Fin C.numGates) : ℕ := C.evalAux A B g.val g.isLt
def MonoArithCircuit.isMulGate {n : ℕ} (C : MonoArithCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with | .mulGate _ _ => true | _ => false
def MonoArithCircuit.mulCount {n : ℕ} (C : MonoArithCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isMulGate g = true)).card
def MonoArithCircuit.ComputesMM {n : ℕ} (C : MonoArithCircuit n) : Prop :=
  ∀ (A B : Fin n → Fin n → ℕ) (i k : Fin n), C.eval A B (C.out i k) = matMulNat A B i k
theorem mm_monotone_arith_mul_ge_cube {n : ℕ} (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : n ^ 3 ≤ C.mulCount := by sorry

/-! ## Monotone Boolean circuit bounds -/
def bmm {r p q : ℕ} (A : Fin r → Fin p → Bool) (B : Fin p → Fin q → Bool) (i : Fin r) (k : Fin q) : Bool :=
  Finset.univ.fold (· || ·) false (fun j : Fin p => A i j && B j k)
inductive MonoBoolGate (ι : Type*) (idx : ℕ) where
  | input (v : ι)
  | const (b : Bool)
  | orGate (l r : Fin idx)
  | andGate (l r : Fin idx)
structure MonoBoolCircuit (ι : Type*) (outIdx : Type*) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, MonoBoolGate ι g.val
  out : outIdx → Fin numGates
def MonoBoolCircuit.evalAux {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) : ∀ (g : ℕ), g < C.numGates → Bool
  | g, hg => match C.gates ⟨g, hg⟩ with
    | .input v => x v
    | .const b => b
    | .orGate l r =>
      C.evalAux x l.val (Nat.lt_trans l.isLt hg) ||
      C.evalAux x r.val (Nat.lt_trans r.isLt hg)
    | .andGate l r =>
      C.evalAux x l.val (Nat.lt_trans l.isLt hg) &&
      C.evalAux x r.val (Nat.lt_trans r.isLt hg)
termination_by g => g
def MonoBoolCircuit.eval {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) (g : Fin C.numGates) : Bool := C.evalAux x g.val g.isLt
def MonoBoolCircuit.isAndGate {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (g : Fin C.numGates) : Bool :=
  match C.gates g with | .andGate _ _ => true | _ => false
def MonoBoolCircuit.andCount {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card
theorem bmm_monotone_and_ge_sq {n : ℕ} (hn : 0 < n)
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hC : ∀ (A B : Fin n → Fin n → Bool) (i k : Fin n),
      C.eval (Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)) (C.out (i, k)) = bmm A B i k) :
    n ^ 2 ≤ C.andCount := by sorry
def MonoBoolCircuit.toMonoArith {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) : MonoArithCircuit n where
  numGates := C.numGates
  gates := fun g => match C.gates g with
    | .input (Sum.inl (i, j)) => .varA i j
    | .input (Sum.inr (j, k)) => .varB j k
    | .const false => .const 0
    | .const true => .const 1
    | .orGate l r => .addGate l r
    | .andGate l r => .mulGate l r
  out := fun i k => C.out (i, k)
theorem bmm_formal_monomial_and_ge_cube {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hFaithful : C.toMonoArith.ComputesMM) : n ^ 3 ≤ C.andCount := by sorry

/-! ## Strassen separation -/
def strassenRecMulCount : ℕ → ℕ := Nat.rec 1 (fun _ count => 7 * count)
theorem strassen_recursive_beats_monotone_cube {k : ℕ} (hk : 1 ≤ k)
    (Ct : TropicalCircuit (2 ^ k)) (hCt : Ct.ComputesMinPlusMM (Nat.two_pow_pos k))
    (Cm : MonoArithCircuit (2 ^ k)) (hCm : Cm.ComputesMM) :
    strassenRecMulCount k < Ct.addCount ∧ strassenRecMulCount k < Cm.mulCount := by sorry

/-! ## APSP reductions -/
abbrev TropMat (α β : Type*) := α → β → WithTop ℤ
def minPlusMul {α β γ : Type*} [Fintype β] (A : TropMat α β) (B : TropMat β γ) : TropMat α γ :=
  fun i k => Finset.univ.inf (fun j => A i j + B j k)
def tropId (α : Type*) [DecidableEq α] : TropMat α α := fun i j => if i = j then (0 : WithTop ℤ) else ⊤
def tropMin {α β : Type*} (A B : TropMat α β) : TropMat α β := fun i j => min (A i j) (B i j)
inductive DWalk (V : Type*) : V → V → Type _ where
  | nil (u : V) : DWalk V u u
  | cons {u v w : V} (rest : DWalk V v w) : DWalk V u w
def DWalk.length {V : Type*} : ∀ {u v : V}, DWalk V u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons rest => rest.length + 1
def DWalk.weight {V : Type*} (W : TropMat V V) : ∀ {u v : V}, DWalk V u v → WithTop ℤ
  | _, _, .nil _ => 0
  | u, _, @DWalk.cons _ _ v _ rest => W u v + rest.weight W
def NoNegCycle {V : Type*} (W : TropMat V V) : Prop :=
  ∀ (x : V) (c : DWalk V x x), (0 : WithTop ℤ) ≤ c.weight W
def distAtMost {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) : ℕ → TropMat V V
  | 0 => tropId V
  | k + 1 => tropMin (distAtMost W k) (minPlusMul (distAtMost W k) W)
def apspDist {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) : TropMat V V :=
  distAtMost W (Fintype.card V - 1)
def tripartiteWeight {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    TropMat (Fin 3 × Fin n) (Fin 3 × Fin n) := fun u v =>
    if u.1 = 0 ∧ v.1 = 1 then A u.2 v.2
    else if u.1 = 1 ∧ v.1 = 2 then B u.2 v.2
    else ⊤
def tropLoop {V : Type*} [DecidableEq V] (W : TropMat V V) : TropMat V V := tropMin (tropId V) W
def tropicalSqPow {V : Type*} [Fintype V] (M : TropMat V V) : ℕ → TropMat V V
  | 0 => M
  | r + 1 => minPlusMul (tropicalSqPow M r) (tropicalSqPow M r)
def blockAPSP {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : TropMat (α ⊕ β) (α ⊕ β)) : TropMat (α ⊕ β) (α ⊕ β) :=
  let A : TropMat α α := fun u v => W (Sum.inl u) (Sum.inl v)
  let B : TropMat α β := fun u v => W (Sum.inl u) (Sum.inr v)
  let C : TropMat β α := fun u v => W (Sum.inr u) (Sum.inl v)
  let D : TropMat β β := fun u v => W (Sum.inr u) (Sum.inr v)
  let E : TropMat α α := apspDist A                        -- Recursive APSP #1
  let P₁ : TropMat α β := minPlusMul E B                   -- MinPlusMM #1
  let P₂ : TropMat β α := minPlusMul C E                   -- MinPlusMM #2
  let F : TropMat β β := tropMin D (minPlusMul C P₁)       -- MinPlusMM #3 (Schur complement)
  let H : TropMat β β := apspDist F                        -- Recursive APSP #2
  let X₁₂ : TropMat α β := minPlusMul P₁ H                 -- MinPlusMM #4
  let X₂₁ : TropMat β α := minPlusMul H P₂                 -- MinPlusMM #5
  let X₁₁ : TropMat α α := tropMin E (minPlusMul X₁₂ P₂)   -- MinPlusMM #6
  fun x y => match x, y with
    | Sum.inl u, Sum.inl v => X₁₁ u v
    | Sum.inl u, Sum.inr v => X₁₂ u v
    | Sum.inr u, Sum.inl v => X₂₁ u v
    | Sum.inr u, Sum.inr v => H u v
def HasNegTriangle {n : ℕ} (A B C : Fin n → Fin n → ℤ) : Prop := ∃ i j k : Fin n, A i j + B j k + C k i < 0
def vwwBlockA {b s : ℕ} (A : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ : Fin b) :
    Fin s → Fin s → ℤ := fun u v => A (p, u) (ℓ, v)
def vwwBlockB {b s : ℕ} (B : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (ℓ q : Fin b) :
    Fin s → Fin s → ℤ := fun v w => B (ℓ, v) (q, w)
def vwwBlockNegT {b s : ℕ} (T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p q : Fin b) :
    Fin s → Fin s → ℤ := fun w u => - T (p, u) (q, w)
theorem apsp_minPlusMM_negTriangle_subcubic_web :
    (∀ (n : ℕ) (A B : TropMat (Fin n) (Fin n)) (i k : Fin n),
      NoNegCycle (tripartiteWeight A B) ∧
      apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k) ∧
    (∀ (n r : ℕ) (W : TropMat (Fin n) (Fin n)),
      NoNegCycle W → n - 1 ≤ 2 ^ r → tropicalSqPow (tropLoop W) r = apspDist W) ∧
    (∀ (m k : ℕ) (W : TropMat (Fin m ⊕ Fin k) (Fin m ⊕ Fin k)),
      NoNegCycle W → blockAPSP W = apspDist W) ∧
    (∀ (n : ℕ) (hn : 0 < n) (A B C : Fin n → Fin n → ℤ),
      HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0) ∧
    (∀ (b s : ℕ) (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b),
      HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
        ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w)) := by sorry

/-! ## SAT and Orthogonal Vectors -/
abbrev Literal (n : ℕ) : Type := Fin n × Bool
abbrev Clause (n : ℕ) : Type := Finset (Literal n)
abbrev CNF (n m : ℕ) : Type := Fin m → Clause n
def evalLit {n : ℕ} (α : Fin n → Bool) (l : Literal n) : Bool := (α l.1 == l.2)
def evalClause {n : ℕ} (C : Clause n) (α : Fin n → Bool) : Prop := ∃ l ∈ C, evalLit α l = true
def evalCNF {n m : ℕ} (Φ : CNF n m) (α : Fin n → Bool) : Prop := ∀ c : Fin m, evalClause (Φ c) α
def IsSatisfiable {n m : ℕ} (Φ : CNF n m) : Prop := ∃ α : Fin n → Bool, evalCNF Φ α
def HasOrthogonalPair {ι₁ ι₂ : Type*} {m : ℕ}
    (U : ι₁ → Fin m → Bool) (V : ι₂ → Fin m → Bool) : Prop :=
  ∃ (a : ι₁) (b : ι₂), ∀ c : Fin m, (U a c && V b c) = false
def leftSat {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂)) (α : Fin n₁ → Bool) : Prop :=
  ∃ l ∈ C, ∃ h : l.1.val < n₁, (α ⟨l.1.val, h⟩ == l.2) = true
def rightSat {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂)) (β : Fin n₂ → Bool) : Prop :=
  ∃ l ∈ C, ∃ h : ¬(l.1.val < n₁),
    (β ⟨l.1.val - n₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_gt h) l.1.isLt⟩ == l.2) = true
noncomputable def leftOVVec {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    (Fin n₁ → Bool) → Fin m → Bool := fun α c => !decide (leftSat (Φ c) α)
noncomputable def rightOVVec {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    (Fin n₂ → Bool) → Fin m → Bool := fun β c => !decide (rightSat (Φ c) β)
theorem seth_to_ov_exact_equivalence {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    IsSatisfiable Φ ↔ HasOrthogonalPair (leftOVVec Φ) (rightOVVec Φ) := by sorry
noncomputable def assignEquivFin (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Fintype.equivFin (Fin k → Bool)).trans (finCongr (by simp [Fintype.card_pi, Fintype.card_bool]))
noncomputable def padIndex {n₁ n₂ : ℕ} (_h : n₁ ≤ n₂) (i : Fin (2 ^ n₂)) : Fin (2 ^ n₁) :=
  if hi : i.val < 2 ^ n₁ then ⟨i.val, hi⟩ else ⟨0, Nat.two_pow_pos n₁⟩
noncomputable def sethToOV_U {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    Fin (2 ^ n₂) → Fin m → Bool := fun i c => leftOVVec Φ ((assignEquivFin n₁).symm (padIndex h i)) c
noncomputable def sethToOV_V {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    Fin (2 ^ n₂) → Fin m → Bool := fun j c => rightOVVec Φ ((assignEquivFin n₂).symm j) c

/-! ## Diameter reductions -/
inductive OVVert (N m : ℕ) : Type
  | vA : Fin N → OVVert N m
  | vB : Fin N → OVVert N m
  | vC : Fin m → OVVert N m
  | hubA : OVVert N m
  | hubB : OVVert N m
  deriving DecidableEq
def ovAdj {N m : ℕ} (U V : Fin N → Fin m → Bool) : OVVert N m → OVVert N m → Prop
  | .hubA, .vA _ | .vA _, .hubA => True
  | .hubA, .vC _ | .vC _, .hubA => True
  | .hubA, .hubB | .hubB, .hubA => True
  | .hubB, .vB _ | .vB _, .hubB => True
  | .hubB, .vC _ | .vC _, .hubB => True
  | .vA a, .vC c | .vC c, .vA a => U a c = true
  | .vB b, .vC c | .vC c, .vB b => V b c = true
  | _, _ => False
def ovGraph {N m : ℕ} (U V : Fin N → Fin m → Bool) : SimpleGraph (OVVert N m) where
  Adj := ovAdj U V
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩
theorem ov_iff_diameter_eq_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    HasOrthogonalPair U V ↔ (ovGraph U V).diam = 3 := by sorry
theorem not_ov_iff_diameter_eq_two {N m : ℕ} (hN : 0 < N) (U V : Fin N → Fin m → Bool) :
    ¬HasOrthogonalPair U V ↔ (ovGraph U V).diam = 2 := by sorry
theorem sat_iff_ovGraph_diameter_eq_three {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    (IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 3) ∧
    (¬IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 2) := by sorry
theorem diameter_2_vs_3_subquadratic_refutes_seth
    {T_Diam T_SAT : ℕ → ℕ → ℝ} {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hDiam : ∀ (M : ℕ), 1 ≤ M → T_Diam M M ≤ C * (M : ℝ) ^ (2 - ε))
    (hRed : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2 * (2 ^ (n - n / 2)) * m + 2 * (2 ^ (n - n / 2)) + 2 * m + 1 ∧
        T_SAT n m ≤ T_Diam M M) :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ (98 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ (2 : ℝ) := by sorry
end ApspSethTropical
