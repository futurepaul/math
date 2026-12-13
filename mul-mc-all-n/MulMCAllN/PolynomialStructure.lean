module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

/-!
# Wave 39C — Infinite-Family Super-`2n` Multiplicative Complexity Lower Bounds for Binary Polynomial Multiplication `Mul_n`

100% Mathlib-self-contained formalization of:
1. **Theorem 55.1 (`sharp_quad_prod_rigidity`):** For all `d : ℕ` and quadratic Boolean functions
   `u, v ∈ polySubspace d 2`, `u * v ∈ polySubspace d 2 → ∃ δ ∈ ({0, u, v} : Set _), polarRank (u * v + δ) ≤ 2`
   (purely symbolic proof for all `d`, using a symbolic Pfaffian argument on `Fin 4 → ZMod 2`).
2. **Theorem 55.2 (`slackClosed1_of_rankBounded_qtrap`):** Universal rank-bounded 1-slack closure
   criterion for arbitrary quadratic maps over `𝔽₂`, plus inductive `k`-fold Homomorphism Drop-by-1
   (`slackClosed_succ_of_homomorphism_drop`).
3. **Theorem 55.3A (`hankel_span_dim_le_D`):** Hankel rank-`≤ r` span bound
   `finrank (hankelLowRankSpan na nb r) ≤ 2 ^ (r + 1) + r - 2` (for `r < min na nb`) via the
   universal annihilator `P_r(X) = ∏_{m=1}^r (X ^ (2 ^ m) + X)` and Frobenius–Kronecker Hankel recurrence.
4. **Theorem 55.3B (`polyMulF2_mc_ge_two_n_plus_one_of_ge_18` & Zero-Gap `polyMulF2_mc_ge_two_n_plus_one`):**
   `∀ n ≥ 4, 2 * n + 1 ≤ C.mcSize` for every unrestricted `MCCircuit (n + n) (2 * n - 1)` computing `polyMulF2 n`.
5. **Theorem 55.3C (`polyMulF2_mc_ge_two_n_plus_two`):** Orbit-free `∀ n ≥ 69, 2 * n + 2 ≤ C.mcSize`
   via `D(6) = 132` and direct-sum independence of the four 4D place spaces `W_0, W_∞, W_1, W_{𝔽_4}`.
6. **Theorem 55.3D (`polyMulF2_mc_unbounded_slack`):** Unconditional unbounded-slack lower bound
   for `Mul_n`: `∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 * n + k ≤ C.mcSize`.
7. **Full-`B₂` Transfers** (`polyMulF2_b2Circuit_ge_two_n_plus_one`, `polyMulF2_b2Circuit_ge_two_n_plus_two`,
   `polyMulF2_b2Circuit_unbounded_slack`) and **Explicit `22`-AND CRT Upper Bound** (`polyMulF2_7_mc_le_22`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCAllN.PolynomialBounds

open scoped BigOperators Matrix

/-! ## Section 1: Standalone `MCCircuit`, `B2Circuit`, `B2 → MC` Bridge, & `polyMulF2` -/

/-! ### 1.1 `Bool ↔ ZMod 2` Conversion -/

/-- Map `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Map `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def z2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

theorem z2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases z2_eq_zero_or_one x with rfl | rfl <;> decide

theorem z2_mul_self (x : ZMod 2) : x * x = x := by
  rcases z2_eq_zero_or_one x with rfl | rfl <;> decide

private theorem z2_neg_eq (x : ZMod 2) : -x = x := by
  rcases z2_eq_zero_or_one x with rfl | rfl <;> decide

private theorem z2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, z2_neg_eq]

theorem z2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  rcases z2_eq_zero_or_one x with rfl | rfl <;>
    rcases z2_eq_zero_or_one y with rfl | rfl <;> simp_all

@[simp] theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZ2_z2ToBool (x : ZMod 2) : boolToZ2 (z2ToBool x) = x := by
  rcases z2_eq_zero_or_one x with rfl | rfl <;> decide

theorem boolToZ2_injective {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem z2ToBool_injective {a b : ZMod 2} (h : z2ToBool a = z2ToBool b) : a = b := by
  have := congrArg boolToZ2 h
  simpa using this

@[simp] theorem boolToZ2_false : boolToZ2 false = 0 := rfl
@[simp] theorem boolToZ2_true : boolToZ2 true = 1 := rfl

theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem boolToZ2_not (a : Bool) : boolToZ2 (!a) = 1 + boolToZ2 a := by
  cases a <;> decide

/-! ### 1.2 `MCAffine`, `MCGate`, `MCProgram`, & `MCCircuit` (Structurally Identical to `LayerSliceMCFloor`) -/

/-- An `𝔽₂`-affine linear form `c ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

namespace MCAffine

/-- Evaluate an `MCAffine k` over `ZMod 2`. -/
def evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

/-- Evaluate an `MCAffine k` as a `Bool`. -/
def eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

theorem boolToZ2_eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) :
    boolToZ2 (a.eval v) = a.evalZ2 v :=
  boolToZ2_z2ToBool _

/-- Constant affine form. -/
def constForm {k : ℕ} (c : Bool) : MCAffine k :=
  ⟨c, fun _ => false⟩

/-- Single coordinate affine form `v i`. -/
def var {k : ℕ} (i : Fin k) : MCAffine k :=
  ⟨false, fun j => decide (j = i)⟩

/-- Negate an affine form (`!a(v)`). -/
def not {k : ℕ} (a : MCAffine k) : MCAffine k :=
  ⟨!a.const, a.mask⟩

/-- XOR (sum in `𝔽₂`) of two affine forms. -/
def add {k : ℕ} (a b : MCAffine k) : MCAffine k :=
  ⟨xor a.const b.const, fun i => xor (a.mask i) (b.mask i)⟩

/-- Embed an affine form on `k` wires into `k + 1` wires (ignoring the new last wire). -/
def castSucc {k : ℕ} (a : MCAffine k) : MCAffine (k + 1) :=
  ⟨a.const, Fin.lastCases false a.mask⟩

@[simp] theorem eval_constForm {k : ℕ} (c : Bool) (v : Fin k → Bool) :
    (constForm c).eval v = c := by
  unfold eval evalZ2 constForm
  have hsum : (∑ i : Fin k, boolToZ2 false * boolToZ2 (v i)) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => ?_
    simp
  rw [hsum, add_zero]
  exact z2ToBool_boolToZ2 c

@[simp] theorem eval_var {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (var i).eval v = v i := by
  unfold eval evalZ2 var
  have hterm : ∀ j : Fin k, boolToZ2 (decide (j = i)) * boolToZ2 (v j) =
      if j = i then boolToZ2 (v i) else 0 := fun j => by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

@[simp] theorem eval_add {k : ℕ} (a b : MCAffine k) (v : Fin k → Bool) :
    (a.add b).eval v = xor (a.eval v) (b.eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_eval, boolToZ2_xor, boolToZ2_eval, boolToZ2_eval]
  unfold evalZ2 add
  rw [boolToZ2_xor]
  have hsum :
      (∑ i : Fin k, boolToZ2 (xor (a.mask i) (b.mask i)) * boolToZ2 (v i)) =
      (∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)) +
      (∑ i : Fin k, boolToZ2 (b.mask i) * boolToZ2 (v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boolToZ2_xor, add_mul]
  rw [hsum]
  ring

@[simp] theorem eval_not {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) :
    a.not.eval v = !(a.eval v) := by
  have h1 : a.not = (constForm true).add a := by
    rcases a with ⟨c, m⟩
    unfold not add constForm
    congr 1
    · cases c <;> rfl
    · funext i; exact (Bool.false_xor (m i)).symm
  rw [h1, eval_add, eval_constForm]
  cases a.eval v <;> rfl

@[simp] theorem eval_castSucc {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) (b : Bool) :
    a.castSucc.eval (Fin.snoc v b) = a.eval v := by
  unfold eval evalZ2 castSucc
  congr 2
  rw [Fin.sum_univ_castSucc]
  simp

end MCAffine

/-- A single `AND` gate in a multiplicative-complexity circuit, multiplying two arbitrary
`𝔽₂`-affine forms over the `n` primary inputs and `g` earlier `AND` gates. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Straight-line acyclic multiplicative-complexity program with `g` `AND` gates on `n` inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Multi-output multiplicative-complexity circuit (`MC` model): `mcSize` `AND` gates plus
completely free `𝔽₂`-affine (`XOR`/`XNOR`/`NOT`/const) wiring at every gate input and output. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate all `n + g` wires (the `n` primary inputs followed by the `g` `AND` gates) of an
`MCProgram n g` on input `x : Fin n → Bool`. -/
def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

/-- Evaluate an `MCCircuit n m` on input `x : Fin n → Bool`. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

/-- Predicate asserting that `C : MCCircuit n m` computes `F : (Fin n → Bool) → Fin m → Bool`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

theorem MCProgram.allWires_input {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (x : Fin n → Bool) (i : Fin n),
      P.allWires x ⟨i.val, by omega⟩ = x i
  | 0, .empty, _, _ => rfl
  | g + 1, .gate prev line, x, i => by
      have hi : i.val < n + g := by omega
      have hi2 : i.val < n + (g + 1) := by omega
      have hcast : (⟨i.val, hi2⟩ : Fin (n + (g + 1))) = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
      change (Fin.snoc (α := fun _ => Bool) (prev.allWires x)
        (line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x))) ⟨i.val, hi2⟩ = x i
      rw [hcast, Fin.snoc_castSucc]
      exact prev.allWires_input x i

/-! ### 1.3 Full-16-Gate `B2Circuit` & Exact `b2Circuit_to_mcCircuit` Bridge -/

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Returns `true` iff `op` genuinely depends on BOTH Boolean arguments. -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Returns `true` iff `op` is an essential affine linear binary operation (`XOR` or `XNOR`, excluding constants and projections). -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Returns `true` iff `op` is a quadratic (`AND`-type) binary operation. -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- A wire in a `B_2` circuit with `n` primary inputs and `g` earlier gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Embed a wire from `g` gates into `g + 1` gates. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- A single unit-cost `B_2` gate reading two strictly earlier wires. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Map the input wires of a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Straight-line acyclic `B_2` program of `g` unit-cost gates on `n` Boolean inputs. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Multi-output Boolean circuit over the full 16-gate binary basis `B_2`. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

/-- Evaluate every gate in a `B2Program` on input vector `x : Fin n → Bool`. -/
def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

/-- Evaluate any wire (input or gate) in a `B2Program`. -/
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

/-- Evaluate a `B2Circuit n m` on `x : Fin n → Bool`. -/
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-- Predicate asserting that `C : B2Circuit n m` computes `F`. -/
def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Inspect gate `u` of `P`, with its input wires cast into `B2Wire n g`. -/
def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases
        (line.mapWires B2Wire.castSucc)
        (fun u => (prev.lines u).mapWires B2Wire.castSucc)

/-- Nonlinear (`AND`-type) gate indices in a `B2Program`. -/
def B2Program.nonlinearGates {n g : ℕ} (P : B2Program n g) : Finset (Fin g) :=
  Finset.univ.filter fun u => isAndTypeB2Op (P.lines u).op = true

/-- Number of nonlinear (`AND`-type) gates in `P`. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  P.nonlinearGates.card

/-- Number of nonlinear (`AND`-type) gates in a `B2Circuit`. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

private theorem B2Program.nonlinearGateCount_gate {n g : ℕ} (P : B2Program n g)
    (line : B2Gate n g) :
    (P.gate line).nonlinearGateCount =
      P.nonlinearGateCount + if isAndTypeB2Op line.op then 1 else 0 := by
  unfold B2Program.nonlinearGateCount B2Program.nonlinearGates
  have hcard :
      (Finset.univ.filter (fun u : Fin (g + 1) => isAndTypeB2Op ((P.gate line).lines u).op = true)).card =
      ∑ u : Fin (g + 1), if isAndTypeB2Op ((P.gate line).lines u).op = true then 1 else 0 := by
    rw [Finset.card_filter]
  have hcard' :
      (Finset.univ.filter (fun u : Fin g => isAndTypeB2Op (P.lines u).op = true)).card =
      ∑ u : Fin g, if isAndTypeB2Op (P.lines u).op = true then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard, hcard', Fin.sum_univ_castSucc]
  simp [B2Program.lines, B2Gate.mapWires]

private theorem nonAndType_b2Op_affine (op : B2Op) (h : isAndTypeB2Op op = false) (a b : Bool) :
    op a b =
      xor (op false false)
        (xor ((op true false != op false false) && a)
             ((op false true != op false false) && b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

def andTypeConst (op : B2Op) : Bool :=
  if op false false == op false true then op false false else op true false

def andTypeFlipL (op : B2Op) : Bool :=
  !(op false false == op false true)

def andTypeFlipR (op : B2Op) : Bool :=
  !(op false false == op true false)

private theorem andType_b2Op_explicit (op : B2Op) (h : isAndTypeB2Op op = true) (a b : Bool) :
    op a b = xor (andTypeConst op) ((xor (andTypeFlipL op) a) && (xor (andTypeFlipR op) b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  unfold andTypeConst andTypeFlipL andTypeFlipR
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

structure B2ToMCAcc (n g : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  env : B2Wire n g → MCAffine (n + mcSize)

def b2WireLastCases {n g : ℕ} {α : Type*} (lastVal : α) (prev : B2Wire n g → α) :
    B2Wire n (g + 1) → α
  | .input i => prev (.input i)
  | .gate u => Fin.lastCases lastVal (fun u' => prev (.gate u')) u

def b2ProgramToMCAcc {n : ℕ} : ∀ {g : ℕ}, B2Program n g → B2ToMCAcc n g
  | 0, .empty =>
      { mcSize := 0
        program := .empty
        env := fun w => match w with | .input i => MCAffine.var i | .gate u => Fin.elim0 u }
  | _ + 1, .gate prev line =>
      let acc := b2ProgramToMCAcc prev
      let aL := acc.env line.left
      let aR := acc.env line.right
      if isAndTypeB2Op line.op then
        let gL := if andTypeFlipL line.op then aL.not else aL
        let gR := if andTypeFlipR line.op then aR.not else aR
        let outAff0 : MCAffine (n + (acc.mcSize + 1)) :=
          MCAffine.var (Fin.last (n + acc.mcSize))
        let outAff := if andTypeConst line.op then outAff0.not else outAff0
        { mcSize := acc.mcSize + 1
          program := acc.program.gate ⟨gL, gR⟩
          env := b2WireLastCases outAff (fun w => (acc.env w).castSucc) }
      else
        let c0 := MCAffine.constForm (line.op false false)
        let termL := if line.op true false != line.op false false then aL else MCAffine.constForm false
        let termR := if line.op false true != line.op false false then aR else MCAffine.constForm false
        let outAff := c0.add (termL.add termR)
        { mcSize := acc.mcSize
          program := acc.program
          env := b2WireLastCases outAff acc.env }

private theorem b2ProgramToMCAcc_mcSize {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g), (b2ProgramToMCAcc P).mcSize = P.nonlinearGateCount
  | 0, .empty => by
      simp [b2ProgramToMCAcc, B2Program.nonlinearGateCount, B2Program.nonlinearGates]
  | _ + 1, .gate prev line => by
      rw [B2Program.nonlinearGateCount_gate]
      unfold b2ProgramToMCAcc
      dsimp only
      split_ifs with h <;> simp [h, b2ProgramToMCAcc_mcSize prev]

private theorem b2ProgramToMCAcc_sound {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (w : B2Wire n g),
      ((b2ProgramToMCAcc P).env w).eval ((b2ProgramToMCAcc P).program.allWires x) = P.trace x w
  | 0, .empty, x, w => by
      cases w with
      | input i => simp [b2ProgramToMCAcc, MCProgram.allWires, B2Program.trace]
      | gate u => exact Fin.elim0 u
  | _ + 1, .gate prev line, x, w => by
      have ihL := b2ProgramToMCAcc_sound prev x line.left
      have ihR := b2ProgramToMCAcc_sound prev x line.right
      by_cases h : isAndTypeB2Op line.op = true
      · have hacc : b2ProgramToMCAcc (prev.gate line) =
            let acc := b2ProgramToMCAcc prev
            let aL := acc.env line.left
            let aR := acc.env line.right
            let gL := if andTypeFlipL line.op then aL.not else aL
            let gR := if andTypeFlipR line.op then aR.not else aR
            let outAff0 : MCAffine (n + (acc.mcSize + 1)) :=
              MCAffine.var (Fin.last (n + acc.mcSize))
            let outAff := if andTypeConst line.op then outAff0.not else outAff0
            { mcSize := acc.mcSize + 1
              program := acc.program.gate ⟨gL, gR⟩
              env := b2WireLastCases outAff (fun w => (acc.env w).castSucc) } := by
          rw [b2ProgramToMCAcc]; simp only [h, ↓reduceIte]
        rw [hacc]; dsimp only
        cases w with
        | input i =>
            change ((b2ProgramToMCAcc prev).env (.input i)).castSucc.eval (Fin.snoc _ _) = x i
            rw [MCAffine.eval_castSucc]
            exact b2ProgramToMCAcc_sound prev x (.input i)
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace, B2Program.eval]
                have htr : line.op
                    (match line.left with | .input i => x i | .gate u => prev.eval x u)
                    (match line.right with | .input i => x i | .gate u => prev.eval x u) =
                    line.op (prev.trace x line.left) (prev.trace x line.right) := by
                  cases line.left <;> cases line.right <;> rfl
                rw [htr, andType_b2Op_explicit line.op h]
                have hvar :
                    (MCAffine.var (Fin.last (n + (b2ProgramToMCAcc prev).mcSize))).eval
                      (Fin.snoc ((b2ProgramToMCAcc prev).program.allWires x)
                        ((if andTypeFlipL line.op then ((b2ProgramToMCAcc prev).env line.left).not
                          else (b2ProgramToMCAcc prev).env line.left).eval
                            ((b2ProgramToMCAcc prev).program.allWires x) &&
                         (if andTypeFlipR line.op then ((b2ProgramToMCAcc prev).env line.right).not
                          else (b2ProgramToMCAcc prev).env line.right).eval
                            ((b2ProgramToMCAcc prev).program.allWires x))) =
                    (xor (andTypeFlipL line.op) (prev.trace x line.left) &&
                     xor (andTypeFlipR line.op) (prev.trace x line.right)) := by
                  rw [MCAffine.eval_var, Fin.snoc_last]
                  congr 1
                  · cases andTypeFlipL line.op <;> simp [ihL]
                  · cases andTypeFlipR line.op <;> simp [ihR]
                cases hc : andTypeConst line.op
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]; exact hvar
                · simp only [↓reduceIte, Bool.true_xor, MCAffine.eval_not]; exact congrArg (!·) hvar
            | cast u' =>
                simp only [b2WireLastCases, Fin.lastCases_castSucc, MCProgram.allWires]
                rw [MCAffine.eval_castSucc]
                simpa [B2Program.trace, B2Program.eval] using b2ProgramToMCAcc_sound prev x (.gate u')
      · have hf : isAndTypeB2Op line.op = false := by
          cases hval : isAndTypeB2Op line.op <;> simp_all
        have hacc : b2ProgramToMCAcc (prev.gate line) =
            let acc := b2ProgramToMCAcc prev
            let aL := acc.env line.left
            let aR := acc.env line.right
            let c0 := MCAffine.constForm (line.op false false)
            let termL := if line.op true false != line.op false false then aL else MCAffine.constForm false
            let termR := if line.op false true != line.op false false then aR else MCAffine.constForm false
            let outAff := c0.add (termL.add termR)
            { mcSize := acc.mcSize
              program := acc.program
              env := b2WireLastCases outAff acc.env } := by
          rw [b2ProgramToMCAcc]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [hacc]; dsimp only
        cases w with
        | input i => exact b2ProgramToMCAcc_sound prev x (.input i)
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace, B2Program.eval]
                have htr : line.op
                    (match line.left with | .input i => x i | .gate u => prev.eval x u)
                    (match line.right with | .input i => x i | .gate u => prev.eval x u) =
                    line.op (prev.trace x line.left) (prev.trace x line.right) := by
                  cases line.left <;> cases line.right <;> rfl
                rw [htr,
                  nonAndType_b2Op_affine line.op hf (prev.trace x line.left) (prev.trace x line.right)]
                rw [MCAffine.eval_add, MCAffine.eval_add, MCAffine.eval_constForm]
                congr 1; congr 1
                · cases (line.op true false != line.op false false) <;> simp [ihL]
                · cases (line.op false true != line.op false false) <;> simp [ihR]
            | cast u' =>
                simp only [b2WireLastCases, Fin.lastCases_castSucc]
                simpa [B2Program.trace, B2Program.eval] using b2ProgramToMCAcc_sound prev x (.gate u')

/-- Exact forward compiler `B2Circuit n m → MCCircuit n m` with `mcSize = C.nonlinearGateCount`. -/
def b2Circuit_to_mcCircuit {n m : ℕ} (C : B2Circuit n m) : MCCircuit n m :=
  let acc := b2ProgramToMCAcc C.program
  ⟨acc.mcSize, acc.program, fun j => acc.env (C.outputs j)⟩

theorem b2Circuit_to_mcCircuit_eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) :
    (b2Circuit_to_mcCircuit C).eval x = C.eval x := by
  funext j
  exact b2ProgramToMCAcc_sound C.program x (C.outputs j)

theorem b2Circuit_to_mcCircuit_mcSize {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_mcCircuit C).mcSize = C.nonlinearGateCount :=
  b2ProgramToMCAcc_mcSize C.program

/-! ### 1.4 Binary Polynomial Multiplication (`polyMulF2` & `polyMulF2Asym`) -/

/-- Asymmetric binary polynomial multiplication `𝔽₂[t]_{<na} × 𝔽₂[t]_{<nb} → 𝔽₂[t]_{<na+nb-1}`. -/
def polyMulF2Asym (na nb : ℕ) (z : Fin (na + nb) → Bool) (r : Fin (na + nb - 1)) : Bool :=
  z2ToBool (∑ i : Fin na, ∑ j : Fin nb,
    if i.val + j.val = r.val then
      boolToZ2 (z (Fin.castAdd nb i)) * boolToZ2 (z (Fin.natAdd na j))
    else 0)

/-- Binary polynomial multiplication `𝔽₂[t]_{<n} × 𝔽₂[t]_{<n} → 𝔽₂[t]_{<2n-1}`, structurally
identical to `WalshDivisibilityMCFloor.polyMulF2`. -/
def polyMulF2 (n : ℕ) (z : Fin (n + n) → Bool) (r : Fin (2 * n - 1)) : Bool :=
  z2ToBool (∑ i : Fin n, ∑ j : Fin n,
    if i.val + j.val = r.val then
      boolToZ2 (z (Fin.castAdd n i)) * boolToZ2 (z (Fin.natAdd n j))
    else 0)

theorem polyMulF2Asym_diag (n : ℕ) (z : Fin (n + n) → Bool) (r : Fin (2 * n - 1)) :
    polyMulF2 n z r = polyMulF2Asym n n z (r.cast (by omega)) := by
  unfold polyMulF2 polyMulF2Asym
  rfl

/-! ## Section 2: `𝔽₂`-Boolean Functions, ANF Polynomials, Polar Forms, & Symplectic Normal Form -/

/-- Boolean functions on `d` variables represented directly on `Fin d → ZMod 2`. -/
abbrev Z2Fun (d : ℕ) : Type := (Fin d → ZMod 2) → ZMod 2

/-- Convert `Fin d → Bool` to `Fin d → ZMod 2`. -/
def vecBoolToZ2 {d : ℕ} (x : Fin d → Bool) : Fin d → ZMod 2 := fun i => boolToZ2 (x i)

/-- Convert `Fin d → ZMod 2` to `Fin d → Bool`. -/
def vecZ2ToBool {d : ℕ} (x : Fin d → ZMod 2) : Fin d → Bool := fun i => z2ToBool (x i)

@[simp] theorem vecBoolToZ2_vecZ2ToBool {d : ℕ} (x : Fin d → ZMod 2) :
    vecBoolToZ2 (vecZ2ToBool x) = x := by
  funext i; exact boolToZ2_z2ToBool (x i)

@[simp] theorem vecZ2ToBool_vecBoolToZ2 {d : ℕ} (x : Fin d → Bool) :
    vecZ2ToBool (vecBoolToZ2 x) = x := by
  funext i; exact z2ToBool_boolToZ2 (x i)

private theorem z2fun_add_self {d : ℕ} (f : Z2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self (f x)

theorem z2fun_mul_self {d : ℕ} (f : Z2Fun d) : f * f = f := by
  funext x; exact z2_mul_self (f x)

private theorem z2fun_sub_eq_add {d : ℕ} (f g : Z2Fun d) : f - g = f + g := by
  funext x; exact z2_sub_eq_add (f x) (g x)

/-! ### 2.1 Algebraic Normal Form (ANF) & Degree-`≤ k` Subspaces -/

/-- Indicator vector of a subset `T : Finset (Fin d)` in `Fin d → ZMod 2`. -/
def indVec {d : ℕ} (T : Finset (Fin d)) : Fin d → ZMod 2 :=
  fun i => if i ∈ T then 1 else 0

/-- Squarefree monomial `∏_{i ∈ S} x_i` as a function in `Z2Fun d`. -/
def monomial {d : ℕ} (S : Finset (Fin d)) : Z2Fun d :=
  fun x => ∏ i ∈ S, x i

/-- ANF (Möbius) coefficient of `f` on monomial `S`. -/
def anfCoeff {d : ℕ} (f : Z2Fun d) (S : Finset (Fin d)) : ZMod 2 :=
  ∑ T ∈ S.powerset, f (indVec T)

theorem monomial_mul {d : ℕ} (S T : Finset (Fin d)) :
    monomial S * monomial T = monomial (S ∪ T) := by
  funext x
  change (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i
  have h1 : (∏ i ∈ S, x i) * (∏ i ∈ T, x i) =
      (∏ i ∈ S ∪ T, x i) * (∏ i ∈ S ∩ T, x i) := by
    rw [Finset.prod_union_inter]
  rw [h1]
  have h2 : (∏ i ∈ S ∪ T, x i) * (∏ i ∈ S ∩ T, x i) =
      ∏ i ∈ S ∪ T, if i ∈ S ∩ T then x i * x i else x i := by
    have hsub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
    have hf1 : (S ∪ T).filter (fun i => i ∈ S ∩ T) = S ∩ T :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
    have hsplitL : (∏ i ∈ S ∪ T, x i) =
        (∏ i ∈ (S ∪ T).filter (fun i => i ∈ S ∩ T), x i) *
        (∏ i ∈ (S ∪ T).filter (fun i => ¬ i ∈ S ∩ T), x i) :=
      (Finset.prod_filter_mul_prod_filter_not (S ∪ T) (fun i => i ∈ S ∩ T) _).symm
    have hsplitR : (∏ i ∈ S ∪ T, if i ∈ S ∩ T then x i * x i else x i) =
        (∏ i ∈ (S ∪ T).filter (fun i => i ∈ S ∩ T), if i ∈ S ∩ T then x i * x i else x i) *
        (∏ i ∈ (S ∪ T).filter (fun i => ¬ i ∈ S ∩ T), if i ∈ S ∩ T then x i * x i else x i) :=
      (Finset.prod_filter_mul_prod_filter_not (S ∪ T) (fun i => i ∈ S ∩ T) _).symm
    have hl : (∏ i ∈ (S ∪ T).filter (fun i => i ∈ S ∩ T), if i ∈ S ∩ T then x i * x i else x i) =
        (∏ i ∈ (S ∪ T).filter (fun i => i ∈ S ∩ T), x i) * (∏ i ∈ S ∩ T, x i) := by
      rw [hf1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => by simp [hi]
    have hr : (∏ i ∈ (S ∪ T).filter (fun i => ¬ i ∈ S ∩ T), if i ∈ S ∩ T then x i * x i else x i) =
        ∏ i ∈ (S ∪ T).filter (fun i => ¬ i ∈ S ∩ T), x i := by
      refine Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ S ∩ T := (Finset.mem_filter.mp hi).2
        simp [hni]
    rw [hsplitL, hsplitR, hl, hr]; ring
  rw [h2]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact z2_mul_self (x i)
  · rfl

theorem monomial_eval_eq_ite {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ZMod 2) :
    monomial S x = if S ⊆ Finset.univ.filter (fun i => x i = 1) then 1 else 0 := by
  unfold monomial
  by_cases hsub : S ⊆ Finset.univ.filter (fun i => x i = 1)
  · simp only [hsub, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    exact (Finset.mem_filter.mp (hsub hi)).2
  · simp only [hsub, ↓reduceIte]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨i, hiS, hni⟩
    have hx0 : x i = 0 := by
      rcases z2_eq_zero_or_one (x i) with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hni
    exact Finset.prod_eq_zero hiS hx0

private theorem z2_sum_powerset_card {d : ℕ} (A : Finset (Fin d)) :
    (∑ _S ∈ A.powerset, (1 : ZMod 2)) = if A = ∅ then 1 else 0 := by
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
  by_cases hA : A = ∅
  · subst hA; simp
  · simp only [hA, ↓reduceIte]
    have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [Nat.cast_pow, Nat.cast_ofNat, h2, zero_pow (by omega)]

/-- Exact ANF (Möbius) inversion over `𝔽₂`. -/
theorem anf_expansion {d : ℕ} (f : Z2Fun d) (x : Fin d → ZMod 2) :
    ∑ S : Finset (Fin d), anfCoeff f S * monomial S x = f x := by
  let X : Finset (Fin d) := Finset.univ.filter (fun i => x i = 1)
  have hx : x = indVec X := by
    funext i
    unfold indVec X
    rcases z2_eq_zero_or_one (x i) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [monomial_eval_eq_ite]
  have h1 : (∑ S : Finset (Fin d), anfCoeff f S * (if S ⊆ X then 1 else 0)) =
      ∑ S ∈ X.powerset, anfCoeff f S := by
    have hmul : ∀ S : Finset (Fin d), anfCoeff f S * (if S ⊆ X then (1 : ZMod 2) else 0) =
        if S ⊆ X then anfCoeff f S else 0 := fun S => by split_ifs <;> simp
    simp_rw [hmul]
    rw [← Finset.sum_filter]
    congr 1; ext S; simp
  rw [h1]
  unfold anfCoeff
  have hswap : (∑ S ∈ X.powerset, ∑ T ∈ S.powerset, f (indVec T)) =
      ∑ T ∈ X.powerset, f (indVec T) * ∑ _S ∈ (X \ T).powerset, (1 : ZMod 2) := by
    have hstep1 : (∑ S ∈ X.powerset, ∑ T ∈ S.powerset, f (indVec T)) =
        ∑ S ∈ X.powerset, ∑ T ∈ X.powerset, if T ⊆ S then f (indVec T) else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h => h.2⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (X.powerset.filter (fun S => T ⊆ S)).card = (X \ T).powerset.card := by
      refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact Finset.sdiff_subset_sdiff hS.1 le_rfl
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        refine ⟨U ∪ T, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hTX, Finset.subset_union_right⟩
        · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint)
    rw [hcard, mul_comm]
  rw [hswap]
  simp_rw [z2_sum_powerset_card]
  have hterm : ∀ T ∈ X.powerset, f (indVec T) * (if X \ T = ∅ then (1 : ZMod 2) else 0) =
      if T = X then f (indVec X) else 0 := by
    intro T hT
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    by_cases hEq : T = X
    · subst hEq; simp
    · have hne : X \ T ≠ ∅ := by
        intro hemp
        exact hEq (Finset.Subset.antisymm hTX (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [hEq, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hx]

theorem anfCoeff_add {d : ℕ} (f g : Z2Fun d) (S : Finset (Fin d)) :
    anfCoeff (f + g) S = anfCoeff f S + anfCoeff g S := by
  unfold anfCoeff
  rw [← Finset.sum_add_distrib]
  rfl

theorem anfCoeff_smul {d : ℕ} (c : ZMod 2) (f : Z2Fun d) (S : Finset (Fin d)) :
    anfCoeff (c • f) S = c * anfCoeff f S := by
  unfold anfCoeff
  rw [Finset.mul_sum]
  rfl

theorem anfCoeff_monomial {d : ℕ} (S U : Finset (Fin d)) :
    anfCoeff (monomial S) U = if S = U then 1 else 0 := by
  unfold anfCoeff
  have hev : ∀ T : Finset (Fin d), monomial S (indVec T) = if S ⊆ T then 1 else 0 := fun T => by
    rw [monomial_eval_eq_ite]
    have hfilt : Finset.univ.filter (fun i : Fin d => indVec T i = 1) = T := by
      ext i; unfold indVec; by_cases hi : i ∈ T <;> simp [hi]
    rw [hfilt]
  simp_rw [hev]
  by_cases hSU : S ⊆ U
  · have hfilt : (∑ T ∈ U.powerset, if S ⊆ T then (1 : ZMod 2) else 0) =
        ∑ _T ∈ (U \ S).powerset, (1 : ZMod 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
      congr 1
      refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 le_rfl
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, heq]
      · intro V hV
        simp only [Finset.mem_powerset] at hV
        refine ⟨V ∪ S, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hV.trans Finset.sdiff_subset) hSU, Finset.subset_union_right⟩
        · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hV Finset.sdiff_disjoint)
    rw [hfilt, z2_sum_powerset_card]
    by_cases heq : S = U
    · subst heq; simp
    · have hne : U \ S ≠ ∅ := fun h => heq (Finset.Subset.antisymm hSU (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [heq, hne]
  · have hne : S ≠ U := fun h => hSU (h ▸ le_rfl)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hnot : ¬ S ⊆ T := fun h => hSU (h.trans (Finset.mem_powerset.mp hT))
    simp [hnot]

theorem anfCoeff_linear_comb {d : ℕ} (c : Finset (Fin d) → ZMod 2) (U : Finset (Fin d)) :
    anfCoeff (fun x => ∑ S : Finset (Fin d), c S * monomial S x) U = c U := by
  have hfn : (fun x => ∑ S : Finset (Fin d), c S * monomial S x) =
      ∑ S : Finset (Fin d), c S • monomial S := by
    funext x; simp
  rw [hfn]
  have hlin : ∀ (s : Finset (Finset (Fin d))),
      anfCoeff (∑ S ∈ s, c S • monomial S) U = ∑ S ∈ s, c S * anfCoeff (monomial S) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [anfCoeff]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, anfCoeff_add, anfCoeff_smul, ih, Finset.sum_insert ha]
  rw [hlin]
  simp_rw [anfCoeff_monomial]
  simp

/-- The `𝔽₂`-subspace of Boolean functions on `d` variables of ANF degree `≤ k`. -/
def polySubspace (d k : ℕ) : Submodule (ZMod 2) (Z2Fun d) where
  carrier := { f : Z2Fun d | ∀ S : Finset (Fin d), k < S.card → anfCoeff f S = 0 }
  zero_mem' := fun S _ => by simp [anfCoeff]
  add_mem' := fun hf hg S hS => by rw [anfCoeff_add, hf S hS, hg S hS, add_zero]
  smul_mem' := fun c f hf S hS => by rw [anfCoeff_smul, hf S hS, mul_zero]

/-- The `𝔽₂`-subspace of affine functions (`polySubspace d 1`). -/
abbrev affineSubspace (d : ℕ) : Submodule (ZMod 2) (Z2Fun d) := polySubspace d 1

theorem polySubspace_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    polySubspace d k₁ ≤ polySubspace d k₂ :=
  fun _ hf S hS => hf S (lt_of_le_of_lt h hS)

theorem monomial_mem_polySubspace {d k : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ k) :
    monomial S ∈ polySubspace d k := by
  intro U hU
  rw [anfCoeff_monomial]
  have hne : S ≠ U := fun h => by subst h; omega
  simp [hne]

theorem const_mem_affineSubspace {d : ℕ} (c : ZMod 2) :
    (fun _ : Fin d → ZMod 2 => c) ∈ affineSubspace d := by
  have h : (fun _ : Fin d → ZMod 2 => c) = c • monomial (∅ : Finset (Fin d)) := by
    funext x; simp [monomial]
  rw [h]
  exact (affineSubspace d).smul_mem c (monomial_mem_polySubspace (by simp))

theorem coord_mem_affineSubspace {d : ℕ} (i : Fin d) :
    (fun x : Fin d → ZMod 2 => x i) ∈ affineSubspace d := by
  have h : (fun x : Fin d → ZMod 2 => x i) = monomial ({i} : Finset (Fin d)) := by
    funext x; simp [monomial]
  rw [h]
  exact monomial_mem_polySubspace (by simp)

theorem anf_expansion_polySubspace {d k : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d k) :
    f = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ k),
      anfCoeff f S • monomial S := by
  funext x
  rw [← anf_expansion f x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) => S.card ≤ k)]
  have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => ¬ S.card ≤ k),
      anfCoeff f S * monomial S x) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hgt : k < S.card := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2
    rw [hf S hgt, zero_mul]
  rw [hzero, add_zero]

theorem mul_mem_polySubspace {d k₁ k₂ : ℕ} {f g : Z2Fun d}
    (hf : f ∈ polySubspace d k₁) (hg : g ∈ polySubspace d k₂) :
    f * g ∈ polySubspace d (k₁ + k₂) := by
  rw [anf_expansion_polySubspace hf, anf_expansion_polySubspace hg]
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun S hS => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun T hT => ?_
  have hSk : S.card ≤ k₁ := (Finset.mem_filter.mp hS).2
  have hTk : T.card ≤ k₂ := (Finset.mem_filter.mp hT).2
  have hprod : (anfCoeff f S • monomial S) * (anfCoeff g T • monomial T) =
      (anfCoeff f S * anfCoeff g T) • monomial (S ∪ T) := by
    rw [← monomial_mul]; funext x; simp; ring
  rw [hprod]
  exact (polySubspace d (k₁ + k₂)).smul_mem _
    (monomial_mem_polySubspace ((Finset.card_union_le S T).trans (Nat.add_le_add hSk hTk)))

theorem mem_affineSubspace_iff {d : ℕ} (f : Z2Fun d) :
    f ∈ affineSubspace d ↔ ∃ (c : ZMod 2) (w : Fin d → ZMod 2),
      f = fun x => c + ∑ i : Fin d, w i * x i := by
  constructor
  · intro hf
    refine ⟨anfCoeff f ∅, fun i => anfCoeff f {i}, ?_⟩
    funext x
    have hex := congrFun (anf_expansion_polySubspace hf) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hex
    rw [hex]
    have hdecomp : Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 1) =
        insert ∅ (Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hcard
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
          exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [hdecomp, Finset.sum_insert]
    · rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
      simp [monomial]
    · simp
  · rintro ⟨c, w, rfl⟩
    have h1 : (fun x : Fin d → ZMod 2 => c + ∑ i : Fin d, w i * x i) =
        (fun _ => c) + ∑ i : Fin d, w i • (fun x => x i) := by
      funext x; simp
    rw [h1]
    exact (affineSubspace d).add_mem (const_mem_affineSubspace c)
      (Submodule.sum_mem _ fun i _ => (affineSubspace d).smul_mem _ (coord_mem_affineSubspace i))

theorem finrank_affineSubspace (d : ℕ) :
    Module.finrank (ZMod 2) (affineSubspace d) = d + 1 := by
  let ψ : (ZMod 2 × (Fin d → ZMod 2)) →ₗ[ZMod 2] Z2Fun d :=
    { toFun := fun p x => p.1 + ∑ i : Fin d, p.2 i * x i
      map_add' := fun p q => by funext x; simp [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r p => by
        funext x
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum, mul_assoc] }
  have hrange : LinearMap.range ψ = affineSubspace d := by
    ext f
    simp only [LinearMap.mem_range, mem_affineSubspace_iff]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp.symm⟩, fun ⟨c, w, h⟩ => ⟨(c, w), h.symm⟩⟩
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, w⟩ h
    have hc : c = 0 := by
      have h0 := congrFun h 0
      simpa [ψ] using h0
    subst hc
    have hw : w = 0 := by
      funext i
      have hi := congrFun h (Pi.single i 1)
      have hsum : (∑ j : Fin d, w j * (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) j) = w i := by
        simp [Pi.single_apply]
      simpa [ψ, hsum] using hi
    subst hw; rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]
  simp [add_comm]

theorem comp_affine_mem_polySubspace {d' d k : ℕ} {f : Z2Fun d}
    (hf : f ∈ polySubspace d k)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2) :
    (fun x => f (L x + t)) ∈ polySubspace d' k := by
  have hcoord : ∀ i : Fin d, (fun x : Fin d' → ZMod 2 => (L x + t) i) ∈ affineSubspace d' := by
    intro i
    rw [mem_affineSubspace_iff]
    refine ⟨t i, fun j => L (Pi.single j 1) i, ?_⟩
    funext x
    have hx : x = ∑ j : Fin d', x j • Pi.single j (1 : ZMod 2) := by
      funext r; simp [Pi.single_apply]
    conv_lhs => rw [Pi.add_apply, hx, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hmon : ∀ S : Finset (Fin d), (fun x => monomial S (L x + t)) ∈ polySubspace d' S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        have h1 : (fun _ : Fin d' → ZMod 2 => (1 : ZMod 2)) = monomial (∅ : Finset (Fin d')) := by
          funext _; simp [monomial]
        simpa [monomial, h1] using monomial_mem_polySubspace (d := d') (k := 0) (S := ∅) (by simp)
    | @insert a s ha ih =>
        have heq : (fun x => monomial (insert a s) (L x + t)) =
            (fun x => (L x + t) a) * (fun x => monomial s (L x + t)) := by
          funext x; simp [monomial, Finset.prod_insert ha]
        rw [heq, Finset.card_insert_of_notMem ha, add_comm]
        exact mul_mem_polySubspace (hcoord a) ih
  rw [anf_expansion_polySubspace hf]
  have hsum : (fun x => (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ k),
      anfCoeff f S • monomial S) (L x + t)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ k),
        anfCoeff f S • (fun x => monomial S (L x + t)) := by
    funext x; simp
  rw [hsum]
  exact Submodule.sum_mem _ fun S hS =>
    (polySubspace d' k).smul_mem _
      (polySubspace_mono (Finset.mem_filter.mp hS).2 (hmon S))

/-! ### 2.2 Polar Alternating Bilinear Forms, `polarRank`, & Rank Interlacing -/

/-- Discrete second derivative `f(x + a + b) + f(x + a) + f(x + b) + f(x)` evaluated at `x = 0`. -/
def polarVal {d : ℕ} (f : Z2Fun d) (a b : Fin d → ZMod 2) : ZMod 2 :=
  f (a + b) + f a + f b + f 0

/-- For `f ∈ polySubspace d 2`, its discrete second derivative is independent of the basepoint `x`
and equals the explicit alternating bilinear form `∑_{i < j} c_{ij} (a_i b_j + a_j b_i)`. -/
theorem polarVal_quadratic_formula {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (x a b : Fin d → ZMod 2) :
    f (x + a + b) + f (x + a) + f (x + b) + f x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        anfCoeff f S * (monomial S (a + b) + monomial S a + monomial S b) := by
  have hstep : ∀ (g : Z2Fun d), g ∈ polySubspace d 2 →
      ∀ (s : Finset (Finset (Fin d))),
      (∀ S ∈ s, S.card ≤ 2) →
      (∑ S ∈ s, anfCoeff g S * (monomial S (x + a + b) + monomial S (x + a) +
        monomial S (x + b) + monomial S x)) =
      ∑ S ∈ s.filter (fun S => S.card = 2),
        anfCoeff g S * (monomial S (a + b) + monomial S a + monomial S b) := by
    intro g _ s hs
    rw [← Finset.sum_filter_add_sum_filter_not s (fun S => S.card = 2)]
    have hzero : (∑ S ∈ s.filter (fun S => ¬ S.card = 2),
        anfCoeff g S * (monomial S (x + a + b) + monomial S (x + a) +
          monomial S (x + b) + monomial S x)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hle : S.card ≤ 2 := hs S (Finset.mem_filter.mp hS).1
      have hne : S.card ≠ 2 := (Finset.mem_filter.mp hS).2
      have h1 : S.card = 0 ∨ S.card = 1 := by omega
      rcases h1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        simp only [monomial, Finset.prod_empty]
        have : (1 : ZMod 2) + 1 + 1 + 1 = 0 := by decide
        rw [this, mul_zero]
      · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
        simp only [monomial, Finset.prod_singleton, Pi.add_apply]
        have hlin : (x i + a i + b i) + (x i + a i) + (x i + b i) + x i = 0 := by
          have : (x i + a i + b i) + (x i + a i) + (x i + b i) + x i =
              (x i + x i) + (x i + x i) + (a i + a i) + (b i + b i) := by ring
          rw [this, z2_add_self, z2_add_self, z2_add_self, z2_add_self]; simp
        rw [hlin, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
    have hpair : ∀ y : Fin d → ZMod 2, monomial ({i, j} : Finset (Fin d)) y = y i * y j := fun y => by
      simp [monomial, Finset.prod_pair hij]
    simp_rw [hpair, Pi.add_apply]
    congr 1
    have h2 : ∀ z : ZMod 2, z + z = 0 := z2_add_self
    calc (x i + a i + b i) * (x j + a j + b j) + (x i + a i) * (x j + a j) +
          (x i + b i) * (x j + b j) + x i * x j
        = (x i * x j + x i * x j) + (x i * x j + x i * x j) +
          (x i * a j + x i * a j) + (x i * b j + x i * b j) +
          (a i * x j + a i * x j) + (b i * x j + b i * x j) +
          (a i * a j + a i * a j) + (b i * b j + b i * b j) +
          (a i * b j + b i * a j) := by ring
      _ = a i * b j + b i * a j := by simp only [h2, zero_add]
      _ = (a i * a j + a i * a j) + (b i * b j + b i * b j) + (a i * b j + b i * a j) := by
          simp only [h2, zero_add]
      _ = (a i + b i) * (a j + b j) + a i * a j + b i * b j := by ring
  have hex := anf_expansion_polySubspace hf
  have hfev : ∀ y, f y = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 2),
      anfCoeff f S * monomial S y := fun y => by
    have := congrFun hex y; simpa using this
  rw [hfev (x + a + b), hfev (x + a), hfev (x + b), hfev x]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hfact :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 2),
        (anfCoeff f S * monomial S (x + a + b) + anfCoeff f S * monomial S (x + a) +
          anfCoeff f S * monomial S (x + b) + anfCoeff f S * monomial S x)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 2),
        anfCoeff f S * (monomial S (x + a + b) + monomial S (x + a) +
          monomial S (x + b) + monomial S x) := by
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hfact, hstep f hf _ (fun S hS => (Finset.mem_filter.mp hS).2)]
  congr 1
  ext S; simp; omega

theorem polarVal_pair_formula {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (a b : Fin d → ZMod 2) :
    polarVal f a b =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        anfCoeff f S * (monomial S (a + b) + monomial S a + monomial S b) := by
  have h := polarVal_quadratic_formula hf 0 a b
  simpa [polarVal] using h

theorem polarVal_shift {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (x a b : Fin d → ZMod 2) :
    f (x + a + b) + f (x + a) + f (x + b) + f x = polarVal f a b := by
  rw [polarVal_quadratic_formula hf x a b, polarVal_pair_formula hf a b]

theorem polarVal_pair_eval {d : ℕ} (S : Finset (Fin d)) {i j : Fin d} (hij : i ≠ j)
    (hS : S = {i, j}) (a b : Fin d → ZMod 2) :
    monomial S (a + b) + monomial S a + monomial S b = a i * b j + a j * b i := by
  subst hS
  have hpair : ∀ y : Fin d → ZMod 2, monomial ({i, j} : Finset (Fin d)) y = y i * y j := fun y => by
    simp [monomial, Finset.prod_pair hij]
  simp_rw [hpair, Pi.add_apply]
  have h2 := z2_add_self
  calc (a i + b i) * (a j + b j) + a i * a j + b i * b j
      = (a i * a j + a i * a j) + (b i * b j + b i * b j) + (a i * b j + a j * b i) := by ring
    _ = a i * b j + a j * b i := by simp only [h2, zero_add]

theorem polarVal_add_left {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (a₁ a₂ b : Fin d → ZMod 2) :
    polarVal f (a₁ + a₂) b = polarVal f a₁ b + polarVal f a₂ b := by
  rw [polarVal_pair_formula hf, polarVal_pair_formula hf, polarVal_pair_formula hf,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
  simp_rw [polarVal_pair_eval _ hij rfl]
  simp only [Pi.add_apply]; ring

theorem polarVal_add_right {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (a b₁ b₂ : Fin d → ZMod 2) :
    polarVal f a (b₁ + b₂) = polarVal f a b₁ + polarVal f a b₂ := by
  have hsym : ∀ u v, polarVal f u v = polarVal f v u := fun u v => by
    unfold polarVal; rw [add_comm u v]; ring
  rw [hsym, polarVal_add_left hf, hsym b₁, hsym b₂]

theorem polarVal_self {d : ℕ} (f : Z2Fun d) (a : Fin d → ZMod 2) :
    polarVal f a a = 0 := by
  unfold polarVal
  have haa : a + a = 0 := by funext i; exact z2_add_self (a i)
  rw [haa]
  have h2 := z2_add_self
  calc f 0 + f a + f a + f 0 = (f 0 + f 0) + (f a + f a) := by ring
    _ = 0 := by simp [h2]

theorem polarVal_symm {d : ℕ} (f : Z2Fun d) (a b : Fin d → ZMod 2) :
    polarVal f a b = polarVal f b a := by
  unfold polarVal; rw [add_comm a b]; ring

/-- Polar alternating bilinear map `polarForm f` associated to any `f ∈ Z2Fun d` (specifically
bilinear via `anfCoeff f {i, j}` so it is defined unconditionally for ALL `f : Z2Fun d`, and agrees
with `polarVal f` whenever `f ∈ polySubspace d 2`!). -/
def polarForm {d : ℕ} (f : Z2Fun d) :
    (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun a :=
    { toFun := fun b =>
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
          anfCoeff f S * (monomial S (a + b) + monomial S a + monomial S b)
      map_add' := fun b₁ b₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
        simp_rw [polarVal_pair_eval _ hij rfl]
        simp only [Pi.add_apply]; ring
      map_smul' := fun r b => by
        rcases z2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply, smul_eq_mul, zero_mul]
          refine Finset.sum_eq_zero fun S hS => ?_
          rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
          rw [polarVal_pair_eval _ hij rfl]; simp
        · simp }
  map_add' a₁ a₂ := by
    refine LinearMap.ext fun b => ?_
    change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        anfCoeff f S * (monomial S (a₁ + a₂ + b) + monomial S (a₁ + a₂) + monomial S b)) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        anfCoeff f S * (monomial S (a₁ + b) + monomial S a₁ + monomial S b)) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        anfCoeff f S * (monomial S (a₂ + b) + monomial S a₂ + monomial S b))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
    simp_rw [polarVal_pair_eval _ hij rfl]
    simp only [Pi.add_apply]; ring
  map_smul' r a := by
    refine LinearMap.ext fun b => ?_
    rcases z2_eq_zero_or_one r with rfl | rfl
    · change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
          anfCoeff f S * (monomial S (0 • a + b) + monomial S (0 • a) + monomial S b)) = 0 * _
      rw [zero_mul]
      refine Finset.sum_eq_zero fun S hS => ?_
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
      rw [polarVal_pair_eval _ hij rfl]; simp
    · simp

theorem polarForm_eq_polarVal {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (a b : Fin d → ZMod 2) :
    polarForm f a b = polarVal f a b :=
  (polarVal_pair_formula hf a b).symm

theorem polarForm_self {d : ℕ} (f : Z2Fun d) (a : Fin d → ZMod 2) :
    polarForm f a a = 0 := by
  change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
    anfCoeff f S * (monomial S (a + a) + monomial S a + monomial S a) = 0
  refine Finset.sum_eq_zero fun S hS => ?_
  rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
  rw [polarVal_pair_eval _ hij rfl]
  have : a i * a j + a j * a i = a i * a j + a i * a j := by ring
  rw [this, z2_add_self, mul_zero]

theorem polarForm_symm {d : ℕ} (f : Z2Fun d) (a b : Fin d → ZMod 2) :
    polarForm f a b = polarForm f b a := by
  change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff f S * (monomial S (a + b) + monomial S a + monomial S b) =
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff f S * (monomial S (b + a) + monomial S b + monomial S a)
  refine Finset.sum_congr rfl fun S hS => ?_
  rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨i, j, hij, rfl⟩
  rw [polarVal_pair_eval _ hij rfl, polarVal_pair_eval _ hij rfl]
  ring

theorem polarForm_add {d : ℕ} (f g : Z2Fun d) :
    polarForm (f + g) = polarForm f + polarForm g := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff (f + g) S * (monomial S (a + b) + monomial S a + monomial S b)) =
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff f S * (monomial S (a + b) + monomial S a + monomial S b)) +
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff g S * (monomial S (a + b) + monomial S a + monomial S b))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [anfCoeff_add, add_mul]

theorem polarForm_smul {d : ℕ} (c : ZMod 2) (f : Z2Fun d) :
    polarForm (c • f) = c • polarForm f := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff (c • f) S * (monomial S (a + b) + monomial S a + monomial S b)) =
    c * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff f S * (monomial S (a + b) + monomial S a + monomial S b)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [anfCoeff_smul, mul_assoc]

theorem polarForm_basis {d : ℕ} (f : Z2Fun d) {i j : Fin d} (hij : i ≠ j) :
    polarForm f (Pi.single i 1) (Pi.single j 1) = anfCoeff f {i, j} := by
  change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2), _ = _
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      anfCoeff f S * (monomial S (Pi.single i 1 + Pi.single j 1) +
        monomial S (Pi.single i 1) + monomial S (Pi.single j 1)) =
      if S = {i, j} then anfCoeff f {i, j} else 0 := by
    intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2 with ⟨p, q, hpq, rfl⟩
    rw [polarVal_pair_eval _ hpq rfl]
    by_cases heq : ({p, q} : Finset (Fin d)) = {i, j}
    · simp only [heq, ↓reduceIte]
      have hcases : (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by
        have hp : p ∈ ({i, j} : Finset (Fin d)) := heq ▸ Finset.mem_insert_self p {q}
        have hq : q ∈ ({i, j} : Finset (Fin d)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hpq
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hpq
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hij, Ne.symm hij]
      · simp [hij, Ne.symm hij]
    · simp only [heq, ↓reduceIte]
      have hzero : (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) p *
          (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) q +
          (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) q *
          (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) p = 0 := by
        by_cases h1 : p = i ∧ q = j
        · exact absurd (by rw [h1.1, h1.2]) heq
        · by_cases h2 : q = i ∧ p = j
          · exact absurd (by rw [h2.1, h2.2, Finset.pair_comm]) heq
          · have ht1 : (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) p *
                (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) q = 0 := by
              by_cases hpi : p = i
              · have hqj : q ≠ j := fun h => h1 ⟨hpi, h⟩
                simp [Pi.single_apply, hqj]
              · simp [Pi.single_apply, hpi]
            have ht2 : (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) q *
                (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) p = 0 := by
              by_cases hqi : q = i
              · have hpj : p ≠ j := fun h => h2 ⟨hqi, h⟩
                simp [Pi.single_apply, hpj]
              · simp [Pi.single_apply, hqi]
            rw [ht1, ht2, add_zero]
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.card_pair hij]

theorem polarForm_eq_zero_iff_mem_affine {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2) :
    polarForm f = 0 ↔ f ∈ affineSubspace d := by
  constructor
  · intro h0 S hS
    by_cases h2 : S.card = 2
    · rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, rfl⟩
      rw [← polarForm_basis f hij, h0]; simp
    · exact hf S (by omega)
  · intro haff
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    change polarForm f a b = 0
    rw [polarForm_eq_polarVal (polySubspace_mono (by omega) haff)]
    rw [polarVal_pair_formula (polySubspace_mono (by omega) haff)]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hgt : 1 < S.card := by have := (Finset.mem_filter.mp hS).2; omega
    rw [haff S hgt, zero_mul]

/-- The alternating polar rank `rk_{𝔽₂}(S_f)` of a function `f ∈ Z2Fun d`. -/
noncomputable def polarRank {d : ℕ} (f : Z2Fun d) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (polarForm f))

theorem polarRank_eq_zero_of_affine {d : ℕ} {f : Z2Fun d} (hf : f ∈ affineSubspace d) :
    polarRank f = 0 := by
  unfold polarRank
  rw [(polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hf)).mpr hf]
  simp

theorem polarRank_add_le {d : ℕ} (f g : Z2Fun d) :
    polarRank (f + g) ≤ polarRank f + polarRank g := by
  unfold polarRank
  rw [polarForm_add]
  have hle : LinearMap.range (polarForm f + polarForm g) ≤
      LinearMap.range (polarForm f) ⊔ LinearMap.range (polarForm g) := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (polarForm f)) (LinearMap.range (polarForm g))
  have hmono := Submodule.finrank_mono hle
  omega

theorem polarRank_add_affine {d : ℕ} (f : Z2Fun d) {a : Z2Fun d} (ha : a ∈ affineSubspace d) :
    polarRank (f + a) = polarRank f := by
  unfold polarRank
  rw [polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) ha)).mpr ha,
    add_zero]

theorem polarRank_smul_le {d : ℕ} (c : ZMod 2) (f : Z2Fun d) :
    polarRank (c • f) ≤ polarRank f := by
  rcases z2_eq_zero_or_one c with rfl | rfl
  · unfold polarRank; rw [polarForm_smul, zero_smul, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _
  · simp

theorem polarForm_comp_affine {d' d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (a b : Fin d' → ZMod 2) :
    polarForm (fun x => f (L x + t)) a b = polarForm f (L a) (L b) := by
  have hcomp : (fun x => f (L x + t)) ∈ polySubspace d' 2 := comp_affine_mem_polySubspace hf L t
  rw [polarForm_eq_polarVal hcomp, polarForm_eq_polarVal hf]
  change f (L (a + b) + t) + f (L a + t) + f (L b + t) + f (L 0 + t) = polarVal f (L a) (L b)
  have h1 : L (a + b) + t = t + L a + L b := by rw [map_add]; abel
  have h2 : L a + t = t + L a := add_comm _ _
  have h3 : L b + t = t + L b := add_comm _ _
  have h4 : L 0 + t = t := by simp
  rw [h1, h2, h3, h4]
  exact polarVal_shift hf t (L a) (L b)

/-! ### 2.3 Rank-Nullity & Alternating Rank Interlacing -/

private theorem finrank_range_le_finrank_range_comp_add_finrank_ker
    {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (A : U →ₗ[ZMod 2] V) (B : V →ₗ[ZMod 2] W) :
    Module.finrank (ZMod 2) (LinearMap.range A) ≤
      Module.finrank (ZMod 2) (LinearMap.range (B.comp A)) +
      Module.finrank (ZMod 2) (LinearMap.ker B) := by
  let B' : LinearMap.range A →ₗ[ZMod 2] W := B.comp (LinearMap.range A).subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker B'
  have hr_eq : LinearMap.range B' = LinearMap.range (B.comp A) := by
    ext w
    simp [B', LinearMap.mem_range]
  have hk_le : Module.finrank (ZMod 2) (LinearMap.ker B') ≤
      Module.finrank (ZMod 2) (LinearMap.ker B) := by
    let incl : LinearMap.ker B' →ₗ[ZMod 2] LinearMap.ker B :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y h
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker B => z.1) h
    exact LinearMap.finrank_le_finrank_of_injective hinj
  rw [hr_eq] at hrk
  omega

/-- **Alternating Rank Interlacing:** Restricting a quadratic function `f ∈ polySubspace d 2`
to an affine subspace `x ↦ L x + t` of codimension `c` (`d ≤ d' + c`, `L` injective) drops its
polar rank by at most `2 * c`. -/
theorem polarRank_le_polarRank_comp_add_two_mul_codim {d' d c : ℕ}
    {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (hL : Function.Injective L) (hcod : d ≤ d' + c) :
    polarRank f ≤ polarRank (fun x => f (L x + t)) + 2 * c := by
  let M := polarForm f
  let M' := polarForm (fun x => f (L x + t))
  have hfac : M' = L.dualMap.comp (M.comp L) := by
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    exact polarForm_comp_affine hf L t a b
  have hker_dual : Module.finrank (ZMod 2) (LinearMap.ker L.dualMap) ≤ c := by
    have hsurj : Function.Surjective L.dualMap := LinearMap.dualMap_surjective_iff.mpr hL
    have hrk := LinearMap.finrank_range_add_finrank_ker L.dualMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
    omega
  -- Step 1: rk(M ∘ L) ≤ rk(L* ∘ M ∘ L) + c
  have h1 : Module.finrank (ZMod 2) (LinearMap.range (M.comp L)) ≤ polarRank (fun x => f (L x + t)) + c := by
    have hstep := finrank_range_le_finrank_range_comp_add_finrank_ker (M.comp L) L.dualMap
    have hM' : polarRank (fun x => f (L x + t)) = Module.finrank (ZMod 2) (LinearMap.range (L.dualMap.comp (M.comp L))) := by
      unfold polarRank; exact congrArg (fun T => Module.finrank (ZMod 2) (LinearMap.range T)) hfac
    rw [hM']
    exact hstep.trans (Nat.add_le_add_left hker_dual _)
  -- Step 2: rk(L* ∘ M) = rk(M ∘ L) by symmetry of `M`
  have hsym_rk : Module.finrank (ZMod 2) (LinearMap.range (L.dualMap.comp M)) =
      Module.finrank (ZMod 2) (LinearMap.range (M.comp L)) := by
    let eV : (Fin d → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
      Module.evalEquiv (ZMod 2) (Fin d → ZMod 2)
    have hcomp : (M.comp L).dualMap.comp eV.toLinearMap = L.dualMap.comp M := by
      refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
      change M (L v) u = M u (L v)
      exact polarForm_symm f (L v) u
    have hrg : Module.finrank (ZMod 2) (LinearMap.range (L.dualMap.comp M)) =
        Module.finrank (ZMod 2) (LinearMap.range (M.comp L).dualMap) := by
      rw [← hcomp]
      have : LinearMap.range ((M.comp L).dualMap.comp eV.toLinearMap) =
          LinearMap.range (M.comp L).dualMap := by
        rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
      rw [this]
    rw [hrg]
    have hrk1 := LinearMap.finrank_range_add_finrank_ker (M.comp L).dualMap
    have hker : LinearMap.ker (M.comp L).dualMap = (LinearMap.range (M.comp L)).dualAnnihilator := by
      ext φ
      simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range]
      constructor
      · intro hφ y ⟨x, hx⟩
        rw [← hx]
        exact congrFun (congrArg DFunLike.coe hφ) x
      · intro hφ
        refine LinearMap.ext fun x => ?_
        exact hφ _ ⟨x, rfl⟩
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (M.comp L))
    rw [← hker] at hann
    have hdual_eq :
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =
        Module.finrank (ZMod 2) ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
      Subspace.dual_finrank_eq
    rw [hdual_eq] at hrk1
    omega
  -- Step 3: rk(M) ≤ rk(L* ∘ M) + c
  have h2 : polarRank f ≤ Module.finrank (ZMod 2) (LinearMap.range (L.dualMap.comp M)) + c := by
    have hstep := finrank_range_le_finrank_range_comp_add_finrank_ker M L.dualMap
    change Module.finrank (ZMod 2) (LinearMap.range M) ≤
      Module.finrank (ZMod 2) (LinearMap.range (L.dualMap.comp M)) + c
    exact hstep.trans (Nat.add_le_add_left hker_dual _)
  omega

theorem polarRank_comp_affine_le {d' d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2) :
    polarRank (fun x => f (L x + t)) ≤ polarRank f := by
  let M := polarForm f
  let M' := polarForm (fun x => f (L x + t))
  have hfac : M' = L.dualMap.comp (M.comp L) := by
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    exact polarForm_comp_affine hf L t a b
  unfold polarRank
  change Module.finrank (ZMod 2) (LinearMap.range M') ≤
    Module.finrank (ZMod 2) (LinearMap.range M)
  rw [hfac]
  calc Module.finrank (ZMod 2) (LinearMap.range (L.dualMap.comp (M.comp L)))
      ≤ Module.finrank (ZMod 2) (LinearMap.range (M.comp L)) := by
        rw [LinearMap.range_comp]
        exact Submodule.finrank_map_le _ _
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range M) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range L M)

theorem polarRank_comp_affineEquiv {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (E : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2) :
    polarRank (fun x => f (E x + t)) = polarRank f := by
  apply le_antisymm
  · exact polarRank_comp_affine_le hf E.toLinearMap t
  · have h := polarRank_le_polarRank_comp_add_two_mul_codim (c := 0) hf E.toLinearMap t E.injective (by omega)
    omega

/-! ### 2.4 Symplectic Normal Form for Alternating Forms Over `ZMod 2` -/

/-- Canonical rank-`2r` symplectic bilinear form on `Fin d → ZMod 2` (for `2 * r ≤ d`). -/
def sympForm (d r : ℕ) (hr : 2 * r ≤ d) (x y : Fin d → ZMod 2) : ZMod 2 :=
  ∑ a : Fin r,
    (x ⟨2 * a.val, by omega⟩ * y ⟨2 * a.val + 1, by omega⟩ +
     x ⟨2 * a.val + 1, by omega⟩ * y ⟨2 * a.val, by omega⟩)

/-- **Symplectic Basis Decomposition Over `ZMod 2`:** Every alternating bilinear form `B` on an
`n`-dimensional `ZMod 2`-vector space `V` admits an explicit symplectic isomorphism `E : (Fin n → ZMod 2) ≃ₗ V`
reducing `B` to `sympForm n r` with `Module.finrank (ZMod 2) (LinearMap.range B) = 2 * r`. -/
theorem exists_symplectic_basis_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V],
    Module.finrank (ZMod 2) V = n →
    ∀ (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
    (∀ x, B x x = 0) →
    ∃ (r : ℕ) (hr : 2 * r ≤ n) (E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] V),
      ∀ x y : Fin n → ZMod 2, B (E x) (E y) = sympForm n r hr x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim B halt
    have hsym : ∀ x y, B x y = B y x := fun x y => by
      have h0 := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
      exact (z2_eq_of_add_eq_zero h0).symm
    by_cases hB0 : B = 0
    · refine ⟨0, by omega, (Module.finBasisOfFinrankEq (ZMod 2) V hdim).equivFun.symm, ?_⟩
      intro x y
      simp [hB0, sympForm]
    · have hex : ∃ u v : V, B u v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hB0
        exact LinearMap.ext fun u => LinearMap.ext fun v => hall u v
      rcases hex with ⟨u, v, huv_ne⟩
      have huv : B u v = 1 := by
        rcases z2_eq_zero_or_one (B u v) with h0 | h1
        · exact absurd h0 huv_ne
        · exact h1
      have hvu : B v u = 1 := by rw [hsym, huv]
      let H : Submodule (ZMod 2) V := Submodule.span (ZMod 2) ({u, v} : Set V)
      let W : Submodule (ZMod 2) V := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
      have hdisj : Disjoint H W := by
        rw [Submodule.disjoint_def]
        intro x hxH hxW
        have hxH' : ∃ a b : ZMod 2, a • u + b • v = x := by
          rw [Submodule.mem_span_pair] at hxH
          exact hxH
        rcases hxH' with ⟨a, b, rfl⟩
        have h1 : B u (a • u + b • v) = 0 := hxW.1
        have h2 : B v (a • u + b • v) = 0 := hxW.2
        rw [map_add, map_smul, map_smul, halt u, huv] at h1
        rw [map_add, map_smul, map_smul, hvu, halt v] at h2
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at h1 h2
        subst h1; subst h2; simp
      have hsup : H ⊔ W = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let w : V := x + B v x • u + B u x • v
        have hw : w ∈ W := by
          constructor
          · change B u (x + B v x • u + B u x • v) = 0
            simp only [map_add, map_smul, halt u, huv, smul_eq_mul, mul_zero, mul_one, add_zero]
            exact z2_add_self (B u x)
          · change B v (x + B v x • u + B u x • v) = 0
            simp only [map_add, map_smul, hvu, halt v, smul_eq_mul, mul_one, mul_zero, add_zero]
            exact z2_add_self (B v x)
        have hh : (B v x • u + B u x • v) ∈ H :=
          H.add_mem (H.smul_mem _ (Submodule.subset_span (by simp)))
            (H.smul_mem _ (Submodule.subset_span (by simp)))
        have hx_eq : x = (B v x • u + B u x • v) + w := by
          dsimp only [w]
          have hadd : ∀ z : V, z + z = 0 := fun z => by
            have := add_smul (1 : ZMod 2) 1 z
            have h2 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h2, zero_smul, one_smul] at this
            exact this.symm
          calc x = x + 0 := (add_zero x).symm
            _ = x + ((B v x • u + B u x • v) + (B v x • u + B u x • v)) := by rw [hadd]
            _ = (B v x • u + B u x • v) + (x + B v x • u + B u x • v) := by abel
        rw [hx_eq]
        exact Submodule.add_mem_sup hh hw
      -- `finrank H = 2`
      let eH : (Fin 2 → ZMod 2) →ₗ[ZMod 2] H :=
        { toFun := fun c => ⟨c 0 • u + c 1 • v,
            H.add_mem (H.smul_mem _ (Submodule.subset_span (by simp)))
              (H.smul_mem _ (Submodule.subset_span (by simp)))⟩
          map_add' := fun a b => by ext; simp [add_smul]; abel
          map_smul' := fun r a => by ext; simp [smul_add, smul_smul] }
      have heH_bij : Function.Bijective eH := by
        constructor
        · rw [injective_iff_map_eq_zero]
          intro c hc
          have hval : c 0 • u + c 1 • v = 0 := congrArg Subtype.val hc
          have h1 : B u (c 0 • u + c 1 • v) = 0 := by rw [hval, map_zero]
          have h2 : B v (c 0 • u + c 1 • v) = 0 := by rw [hval, map_zero]
          rw [map_add, map_smul, map_smul, halt u, huv] at h1
          rw [map_add, map_smul, map_smul, hvu, halt v] at h2
          simp only [smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          funext i; fin_cases i <;> assumption
        · rintro ⟨x, hx⟩
          rw [Submodule.mem_span_pair] at hx
          rcases hx with ⟨a, b, rfl⟩
          refine ⟨![a, b], ?_⟩
          ext; simp [eH]
      have hdimH : Module.finrank (ZMod 2) H = 2 := by
        have := (LinearEquiv.ofBijective eH heH_bij).finrank_eq
        simpa using this.symm
      have hdimHW := Submodule.finrank_sup_add_finrank_inf_eq H W
      rw [hsup, finrank_top, hdim, hdisj.eq_bot, finrank_bot, add_zero, hdimH] at hdimHW
      have hn2 : 2 ≤ n := by omega
      let m := n - 2
      have hdimW : Module.finrank (ZMod 2) W = m := by omega
      let BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => (B x.1).comp W.subtype
          map_add' := fun x y => by ext z; simp
          map_smul' := fun r x => by ext z; simp }
      have hBW_alt : ∀ x : W, BW x x = 0 := fun x => halt x.1
      obtain ⟨r', hr', EW, hEW⟩ := ih m (by omega) hdimW BW hBW_alt
      -- Assemble `E : (Fin n → ZMod 2) ≃ₗ V` by putting `u, v` at indices `0, 1` and `EW` at `2..n-1`
      let eSplit : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) × (Fin m → ZMod 2) :=
        { toFun := fun x => (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨j.val + 2, by omega⟩)
          invFun := fun p idx =>
            if hlt : idx.val < 2 then p.1 ⟨idx.val, hlt⟩ else p.2 ⟨idx.val - 2, by omega⟩
          left_inv := fun x => by
            funext idx
            by_cases hlt : idx.val < 2
            · simp [hlt]
            · simp only [hlt, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
          right_inv := fun p => by
            ext i
            · simp [i.isLt]
            · have : ¬ (i.val + 2 < 2) := by omega
              simp [this]
          map_add' := fun x y => by ext i <;> rfl
          map_smul' := fun r x => by ext i <;> rfl }
      let eHW : (H × W) ≃ₗ[ZMod 2] V :=
        (Submodule.prodEquivOfIsCompl H W (isCompl_iff.mpr ⟨hdisj, codisjoint_iff.mpr hsup⟩))
      let E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] V :=
        eSplit.trans (((LinearEquiv.ofBijective eH heH_bij).prodCongr EW).trans eHW)
      refine ⟨r' + 1, by omega, E, ?_⟩
      intro x y
      have hEx : E x = x ⟨0, by omega⟩ • u + x ⟨1, by omega⟩ • v + (EW (fun j => x ⟨j.val + 2, by omega⟩)).1 := by
        simp [E, eSplit, eHW, eH, add_assoc]
      have hEy : E y = y ⟨0, by omega⟩ • u + y ⟨1, by omega⟩ • v + (EW (fun j => y ⟨j.val + 2, by omega⟩)).1 := by
        simp [E, eSplit, eHW, eH, add_assoc]
      rw [hEx, hEy]
      set wx := EW (fun j => x ⟨j.val + 2, by omega⟩)
      set wy := EW (fun j => y ⟨j.val + 2, by omega⟩)
      have huwy : B u wy.1 = 0 := wy.2.1
      have hvwy : B v wy.1 = 0 := wy.2.2
      have hwxu : B wx.1 u = 0 := by rw [hsym]; exact wx.2.1
      have hwxv : B wx.1 v = 0 := by rw [hsym]; exact wx.2.2
      have hBexp :
          B (x ⟨0, by omega⟩ • u + x ⟨1, by omega⟩ • v + wx.1)
            (y ⟨0, by omega⟩ • u + y ⟨1, by omega⟩ • v + wy.1) =
          (x ⟨0, by omega⟩ * y ⟨1, by omega⟩ + x ⟨1, by omega⟩ * y ⟨0, by omega⟩) +
          BW wx wy := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          halt u, halt v, huv, hvu, huwy, hvwy, hwxu, hwxv, mul_zero, mul_one, zero_add, add_zero]
        change y ⟨0, by omega⟩ * x ⟨1, by omega⟩ + y ⟨1, by omega⟩ * x ⟨0, by omega⟩ + BW wx wy =
          x ⟨0, by omega⟩ * y ⟨1, by omega⟩ + x ⟨1, by omega⟩ * y ⟨0, by omega⟩ + BW wx wy
        ring
      rw [hBexp, hEW]
      unfold sympForm
      rw [Fin.sum_univ_succ]
      congr 1

/-- Bilinear `LinearMap` packaging `sympForm d r`. -/
def sympFormLM {d r : ℕ} (hr : 2 * r ≤ d) :
    (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x :=
    { toFun := fun y => sympForm d r hr x y
      map_add' := fun y₁ y₂ => by
        unfold sympForm; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun c y => by
        unfold sympForm; simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
        refine Finset.sum_congr rfl fun a _ => by ring }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y => ?_
    change sympForm d r hr (x₁ + x₂) y = sympForm d r hr x₁ y + sympForm d r hr x₂ y
    unfold sympForm; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
  map_smul' c x := by
    refine LinearMap.ext fun y => ?_
    change sympForm d r hr (c • x) y = c * sympForm d r hr x y
    unfold sympForm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Exact rank of `sympFormLM hr` is `2 * r`. -/
theorem finrank_range_sympForm {d r : ℕ} (hr : 2 * r ≤ d) :
    Module.finrank (ZMod 2) (LinearMap.range (sympFormLM hr)) = 2 * r := by
  let B := sympFormLM hr
  have hker : LinearMap.ker B =
      Submodule.span (ZMod 2) (Set.image (fun k : Fin (d - 2 * r) =>
        (Pi.single ⟨2 * r + k.val, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2)) Set.univ) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have hzero : ∀ i : Fin d, i.val < 2 * r → x i = 0 := by
        intro i hi
        by_cases hev : i.val % 2 = 0
        · let a : Fin r := ⟨i.val / 2, by omega⟩
          have h0 : B x (Pi.single ⟨2 * a.val + 1, by omega⟩ 1) = 0 := by rw [hx]; simp
          have hval : B x (Pi.single ⟨2 * a.val + 1, by omega⟩ 1) = x ⟨2 * a.val, by omega⟩ := by
            change ∑ b : Fin r, _ = _
            have hterm : ∀ b : Fin r,
                (x ⟨2 * b.val, by omega⟩ * (Pi.single ⟨2 * a.val + 1, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val + 1, by omega⟩ +
                 x ⟨2 * b.val + 1, by omega⟩ * (Pi.single ⟨2 * a.val + 1, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val, by omega⟩) =
                if b = a then x ⟨2 * a.val, by omega⟩ else 0 := fun b => by
              have hne : (⟨2 * b.val, by omega⟩ : Fin d) ≠ ⟨2 * a.val + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
              by_cases hba : b = a
              · subst hba; simp
              · have hne2 : (⟨2 * b.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * a.val + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; apply hba; apply Fin.ext; omega
                simp [hba, Pi.single_eq_of_ne hne2]
            simp_rw [hterm]; simp
          rw [hval] at h0
          have hi_eq : i = ⟨2 * a.val, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          rwa [hi_eq]
        · let a : Fin r := ⟨i.val / 2, by omega⟩
          have h0 : B x (Pi.single ⟨2 * a.val, by omega⟩ 1) = 0 := by rw [hx]; simp
          have hval : B x (Pi.single ⟨2 * a.val, by omega⟩ 1) = x ⟨2 * a.val + 1, by omega⟩ := by
            change ∑ b : Fin r, _ = _
            have hterm : ∀ b : Fin r,
                (x ⟨2 * b.val, by omega⟩ * (Pi.single ⟨2 * a.val, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val + 1, by omega⟩ +
                 x ⟨2 * b.val + 1, by omega⟩ * (Pi.single ⟨2 * a.val, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val, by omega⟩) =
                if b = a then x ⟨2 * a.val + 1, by omega⟩ else 0 := fun b => by
              have hne : (⟨2 * b.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * a.val, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [Pi.single_eq_of_ne hne, mul_zero, zero_add]
              by_cases hba : b = a
              · subst hba; simp
              · have hne2 : (⟨2 * b.val, by omega⟩ : Fin d) ≠ ⟨2 * a.val, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; apply hba; apply Fin.ext; omega
                simp [hba, Pi.single_eq_of_ne hne2]
            simp_rw [hterm]; simp
          rw [hval] at h0
          have hi_eq : i = ⟨2 * a.val + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          rwa [hi_eq]
      have hx_eq : x = ∑ k : Fin (d - 2 * r),
          x ⟨2 * r + k.val, by omega⟩ •
            (Pi.single ⟨2 * r + k.val, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i.val < 2 * r
        · rw [hzero i hi]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : i ≠ ⟨2 * r + k.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        · let k0 : Fin (d - 2 * r) := ⟨i.val - 2 * r, by omega⟩
          have hterm : ∀ k : Fin (d - 2 * r),
              x ⟨2 * r + k.val, by omega⟩ * (if i = ⟨2 * r + k.val, by omega⟩ then (1 : ZMod 2) else 0) =
              if k = k0 then x i else 0 := fun k => by
            by_cases hk : k = k0
            · subst hk
              have hi_eq : i = ⟨2 * r + k0.val, by omega⟩ := Fin.ext (by dsimp [k0]; omega)
              simp [hi_eq]
            · have hne : i ≠ ⟨2 * r + k.val, by omega⟩ := by
                intro h; apply hk; apply Fin.ext
                have := congrArg Fin.val h; dsimp [k0] at *; omega
              simp [hk, hne]
          simp_rw [hterm]; simp
      rw [hx_eq]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩)
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, _, rfl⟩
        refine LinearMap.ext fun y => ?_
        change ∑ a : Fin r, _ = 0
        refine Finset.sum_eq_zero fun a _ => ?_
        dsimp only
        have h1 : (⟨2 * a.val, by omega⟩ : Fin d) ≠ ⟨2 * r + k.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * a.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * r + k.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; simp
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, hx, smul_zero]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker B) = d - 2 * r := by
    rw [hker]
    let basisVec : Fin (d - 2 * r) → (Fin d → ZMod 2) :=
      fun k => Pi.single ⟨2 * r + k.val, by omega⟩ 1
    let ψ : (Fin (d - 2 * r) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun c => ∑ k : Fin (d - 2 * r), c k • basisVec k
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }
    have hr : LinearMap.range ψ = Submodule.span (ZMod 2) (Set.image basisVec Set.univ) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        change ∑ k : Fin (d - 2 * r), c k • basisVec k ∈
          Submodule.span (ZMod 2) (Set.image basisVec Set.univ)
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨k, _, rfl⟩
        refine ⟨Pi.single k 1, ?_⟩
        change ∑ j : Fin (d - 2 * r), (Pi.single k (1 : ZMod 2) : Fin (d - 2 * r) → ZMod 2) j • basisVec j = basisVec k
        simp [Pi.single_apply]
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      funext k
      have hk : (∑ j : Fin (d - 2 * r), c j • basisVec j) ⟨2 * r + k.val, by omega⟩ = 0 :=
        congrFun hc ⟨2 * r + k.val, by omega⟩
      simp only [basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hk
      have hterm : ∀ j : Fin (d - 2 * r),
          c j * (if (⟨2 * r + k.val, by omega⟩ : Fin d) = ⟨2 * r + j.val, by omega⟩ then (1 : ZMod 2) else 0) =
          if j = k then c k else 0 := fun j => by
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (⟨2 * r + k.val, by omega⟩ : Fin d) ≠ ⟨2 * r + j.val, by omega⟩ := by
            intro h; apply hjk; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          simp [hjk, hne]
      simp_rw [hterm] at hk
      simpa using hk
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image basisVec Set.univ)) = d - 2 * r
    rw [← hr, LinearMap.finrank_range_of_inj hinj]
    simp
  have hrk := LinearMap.finrank_range_add_finrank_ker B
  rw [hker_dim, Module.finrank_fin_fun] at hrk
  change Module.finrank (ZMod 2) (LinearMap.range B) = 2 * r
  omega

/-- Symplectic normal form for `polarForm f` on `Fin d → ZMod 2`: gives exact `r` with
`polarRank f = 2 * r` and a linear equivalence `E` putting `polarForm f` in standard form. -/
theorem exists_symplectic_normal_form {d : ℕ} (f : Z2Fun d) :
    ∃ (r : ℕ) (hr : 2 * r ≤ d) (E : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)),
      polarRank f = 2 * r ∧
      ∀ x y : Fin d → ZMod 2, polarForm f (E x) (E y) = sympForm d r hr x y := by
  obtain ⟨r, hr, E, hE⟩ :=
    exists_symplectic_basis_aux d (Module.finrank_fin_fun (ZMod 2)) (polarForm f) (polarForm_self f)
  refine ⟨r, hr, E, ?_, hE⟩
  let B := sympFormLM hr
  have hfac : B = E.toLinearMap.dualMap.comp ((polarForm f).comp E.toLinearMap) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact (hE x y).symm
  have hrg : Module.finrank (ZMod 2) (LinearMap.range B) = polarRank f := by
    rw [hfac]
    have h1 : LinearMap.range ((polarForm f).comp E.toLinearMap) = LinearMap.range (polarForm f) := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [LinearMap.range_comp, h1]
    have hinj : Function.Injective E.toLinearMap.dualMap :=
      LinearMap.dualMap_injective_iff.mpr E.surjective
    let T : LinearMap.range (polarForm f) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin d → ZMod 2) :=
      E.toLinearMap.dualMap.comp (LinearMap.range (polarForm f)).subtype
    have hT_range : LinearMap.range T = Submodule.map E.toLinearMap.dualMap (LinearMap.range (polarForm f)) := by
      ext φ; simp [T, LinearMap.mem_range, Submodule.mem_map]
    rw [← hT_range]
    exact LinearMap.finrank_range_of_inj (hinj.comp Subtype.val_injective)
  rw [← hrg]
  exact finrank_range_sympForm hr

theorem even_polarRank {d : ℕ} (f : Z2Fun d) : Even (polarRank f) := by
  obtain ⟨r, _, _, hrk, _⟩ := exists_symplectic_normal_form f
  exact ⟨r, by omega⟩

/-- **Quadratic Symplectic Normal Form:** Every `f ∈ polySubspace d 2` of polar rank `2 * r`
transforms under a linear equivalence `E` into `(∑ a : Fin r, x_{2a} * x_{2a+1}) + affine`. -/
theorem exists_quadratic_normal_form {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2) :
    ∃ (r : ℕ) (hr : 2 * r ≤ d) (E : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
      (aff : Z2Fun d),
      polarRank f = 2 * r ∧
      aff ∈ affineSubspace d ∧
      ∀ x : Fin d → ZMod 2,
        f (E x) = (∑ a : Fin r, x ⟨2 * a.val, by omega⟩ * x ⟨2 * a.val + 1, by omega⟩) + aff x := by
  obtain ⟨r, hr, E, hrk, hE⟩ := exists_symplectic_normal_form f
  let q0 : Z2Fun d := fun x => ∑ a : Fin r, x ⟨2 * a.val, by omega⟩ * x ⟨2 * a.val + 1, by omega⟩
  have hq0_mem : q0 ∈ polySubspace d 2 := by
    have heq : q0 = ∑ a : Fin r,
        (fun x : Fin d → ZMod 2 => x ⟨2 * a.val, by omega⟩) *
        (fun x : Fin d → ZMod 2 => x ⟨2 * a.val + 1, by omega⟩) := by
      funext x; simp [q0]
    rw [heq]
    exact Submodule.sum_mem _ fun a _ =>
      mul_mem_polySubspace (coord_mem_affineSubspace _) (coord_mem_affineSubspace _)
  have hq0_pol : ∀ x y, polarForm q0 x y = sympForm d r hr x y := by
    intro x y
    rw [polarForm_eq_polarVal hq0_mem]
    unfold polarVal q0 sympForm
    simp only [Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 := z2_add_self
    calc (x ⟨2 * a.val, by omega⟩ + y ⟨2 * a.val, by omega⟩) *
            (x ⟨2 * a.val + 1, by omega⟩ + y ⟨2 * a.val + 1, by omega⟩) +
          x ⟨2 * a.val, by omega⟩ * x ⟨2 * a.val + 1, by omega⟩ +
          y ⟨2 * a.val, by omega⟩ * y ⟨2 * a.val + 1, by omega⟩
        = (x ⟨2 * a.val, by omega⟩ * x ⟨2 * a.val + 1, by omega⟩ +
            x ⟨2 * a.val, by omega⟩ * x ⟨2 * a.val + 1, by omega⟩) +
          (y ⟨2 * a.val, by omega⟩ * y ⟨2 * a.val + 1, by omega⟩ +
            y ⟨2 * a.val, by omega⟩ * y ⟨2 * a.val + 1, by omega⟩) +
          (x ⟨2 * a.val, by omega⟩ * y ⟨2 * a.val + 1, by omega⟩ +
            x ⟨2 * a.val + 1, by omega⟩ * y ⟨2 * a.val, by omega⟩) := by ring
      _ = x ⟨2 * a.val, by omega⟩ * y ⟨2 * a.val + 1, by omega⟩ +
            x ⟨2 * a.val + 1, by omega⟩ * y ⟨2 * a.val, by omega⟩ := by simp only [h2, zero_add]
  let fE : Z2Fun d := fun x => f (E x)
  have hfE_mem : fE ∈ polySubspace d 2 := by
    simpa [fE] using comp_affine_mem_polySubspace hf E.toLinearMap 0
  let aff : Z2Fun d := fE + q0
  have haff_pol : polarForm aff = 0 := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change polarForm (fE + q0) x y = 0
    rw [polarForm_add, LinearMap.add_apply, LinearMap.add_apply, hq0_pol]
    have hcomp : polarForm fE x y = polarForm f (E x) (E y) := by
      simpa [fE] using polarForm_comp_affine hf E.toLinearMap 0 x y
    rw [hcomp, hE]
    exact z2_add_self _
  have haff_mem : aff ∈ affineSubspace d :=
    (polarForm_eq_zero_iff_mem_affine ((polySubspace d 2).add_mem hfE_mem hq0_mem)).mp haff_pol
  refine ⟨r, hr, E, aff, hrk, haff_mem, fun x => ?_⟩
  change f (E x) = q0 x + (f (E x) + q0 x)
  calc f (E x) = f (E x) + (q0 x + q0 x) := by rw [z2_add_self, add_zero]
    _ = q0 x + (f (E x) + q0 x) := by ring

/-- **Lagrangian Affine Coset Lemma:** If `f ∈ polySubspace d 2` has `polarRank f = 2 * r` and
is NOT identically `1` (`∃ x₀, f x₀ = 0`), then there exists an injective affine embedding
`x ↦ L x + t` of codimension `c ≤ r + 1` (`d' + c = d`) on which `f` vanishes identically! -/
theorem exists_lagrangian_affine_zero {d : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (hnot1 : ∃ x₀, f x₀ = 0) :
    ∃ (d' c : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2),
      d' + c = d ∧
      2 * c ≤ polarRank f + 2 ∧
      Function.Injective L ∧
      (∀ x : Fin d' → ZMod 2, f (L x + t) = 0) := by
  obtain ⟨x₀, hx₀⟩ := hnot1
  obtain ⟨r, hr, E, aff, hrk, haff, hfE⟩ := exists_quadratic_normal_form hf
  let y₀ : Fin d → ZMod 2 := E.symm x₀
  -- Subspace `U := {y | ∀ a : Fin r, y (2a) = 0}` has codimension `r` (`d₁ = d - r`).
  let U : Submodule (ZMod 2) (Fin d → ZMod 2) :=
    { carrier := { y | ∀ a : Fin r, y ⟨2 * a.val, by omega⟩ = 0 }
      zero_mem' := fun _ => rfl
      add_mem' := fun hx hy a => by simp [hx a, hy a]
      smul_mem' := fun c x hx a => by simp [hx a] }
  -- Define linear functional `ℓ : U →ₗ ZMod 2` measuring `f (E (y + y₀))`!
  rcases (mem_affineSubspace_iff aff).mp haff with ⟨c₀, w, haff_eq⟩
  let ℓ : U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u =>
        (∑ a : Fin r, y₀ ⟨2 * a.val, by omega⟩ * u.1 ⟨2 * a.val + 1, by omega⟩) +
        ∑ i : Fin d, w i * u.1 i
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun s u => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
  -- Check that for EVERY `u ∈ U`, `f (E (u.1 + y₀)) = ℓ u`!
  have hf_on_U : ∀ u : U, f (E (u.1 + y₀)) = ℓ u := by
    intro u
    have h0 : f (E y₀) = 0 := by simpa [y₀] using hx₀
    have he1 := hfE (u.1 + y₀)
    have he0 := hfE y₀
    have hdiff : f (E (u.1 + y₀)) = f (E (u.1 + y₀)) + f (E y₀) := by rw [h0, add_zero]
    rw [hdiff, he1, he0, haff_eq]
    have hsum1 :
        (∑ a : Fin r, (u.1 + y₀) ⟨2 * a.val, by omega⟩ * (u.1 + y₀) ⟨2 * a.val + 1, by omega⟩) +
        (∑ a : Fin r, y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩) =
        ∑ a : Fin r, y₀ ⟨2 * a.val, by omega⟩ * u.1 ⟨2 * a.val + 1, by omega⟩ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hu0 : u.1 ⟨2 * a.val, by omega⟩ = 0 := u.2 a
      simp only [Pi.add_apply, hu0, zero_add]
      have h2 := z2_add_self (y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩)
      calc y₀ ⟨2 * a.val, by omega⟩ * (u.1 ⟨2 * a.val + 1, by omega⟩ + y₀ ⟨2 * a.val + 1, by omega⟩) +
            y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩
          = y₀ ⟨2 * a.val, by omega⟩ * u.1 ⟨2 * a.val + 1, by omega⟩ +
            (y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩ +
              y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩) := by ring
        _ = y₀ ⟨2 * a.val, by omega⟩ * u.1 ⟨2 * a.val + 1, by omega⟩ := by rw [h2, add_zero]
    have hsum2 :
        (c₀ + ∑ i : Fin d, w i * (u.1 + y₀) i) + (c₀ + ∑ i : Fin d, w i * y₀ i) =
        ∑ i : Fin d, w i * u.1 i := by
      have hc2 := z2_add_self c₀
      have hs : (∑ i : Fin d, w i * (u.1 + y₀) i) + (∑ i : Fin d, w i * y₀ i) =
          ∑ i : Fin d, w i * u.1 i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply]
        calc w i * (u.1 i + y₀ i) + w i * y₀ i
            = w i * u.1 i + (w i * y₀ i + w i * y₀ i) := by ring
          _ = w i * u.1 i := by rw [z2_add_self, add_zero]
      calc (c₀ + ∑ i : Fin d, w i * (u.1 + y₀) i) + (c₀ + ∑ i : Fin d, w i * y₀ i)
          = (c₀ + c₀) + ((∑ i : Fin d, w i * (u.1 + y₀) i) + (∑ i : Fin d, w i * y₀ i)) := by ring
        _ = ∑ i : Fin d, w i * u.1 i := by rw [hc2, zero_add, hs]
    calc ((∑ a : Fin r, (u.1 + y₀) ⟨2 * a.val, by omega⟩ * (u.1 + y₀) ⟨2 * a.val + 1, by omega⟩) +
            (c₀ + ∑ i : Fin d, w i * (u.1 + y₀) i)) +
          ((∑ a : Fin r, y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩) +
            (c₀ + ∑ i : Fin d, w i * y₀ i))
        = ((∑ a : Fin r, (u.1 + y₀) ⟨2 * a.val, by omega⟩ * (u.1 + y₀) ⟨2 * a.val + 1, by omega⟩) +
            (∑ a : Fin r, y₀ ⟨2 * a.val, by omega⟩ * y₀ ⟨2 * a.val + 1, by omega⟩)) +
          ((c₀ + ∑ i : Fin d, w i * (u.1 + y₀) i) + (c₀ + ∑ i : Fin d, w i * y₀ i)) := by ring
      _ = ℓ u := by rw [hsum1, hsum2]; rfl
  -- Compute `finrank U ≥ d - r` via kernel of projection onto the `r` even coordinates
  let proj : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun y a => y ⟨2 * a.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hU_eq : U = LinearMap.ker proj := by
    ext y; simp [U, proj, funext_iff]
  have hdimU : d - r ≤ Module.finrank (ZMod 2) U := by
    have hrk := LinearMap.finrank_range_add_finrank_ker proj
    have hle : Module.finrank (ZMod 2) (LinearMap.range proj) ≤ r := by
      calc Module.finrank (ZMod 2) (LinearMap.range proj)
          ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := Submodule.finrank_le _
        _ = r := by simp
    rw [← hU_eq, Module.finrank_fin_fun] at hrk
    omega
  -- `K := LinearMap.ker ℓ` has `finrank K ≥ finrank U - 1 ≥ d - (r + 1)`
  let K : Submodule (ZMod 2) U := LinearMap.ker ℓ
  have hdimK_ge : d - (r + 1) ≤ Module.finrank (ZMod 2) K := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    have hle : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range ℓ)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := by simp
    have hKeq : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.ker ℓ) := rfl
    omega
  let d' := Module.finrank (ZMod 2) K
  have hd'_le : d' ≤ d := by
    calc d' ≤ Module.finrank (ZMod 2) U := Submodule.finrank_le K
      _ ≤ Module.finrank (ZMod 2) (Fin d → ZMod 2) := Submodule.finrank_le U
      _ = d := by simp
  let K' : Submodule (ZMod 2) (Fin d → ZMod 2) := K.map U.subtype
  have hdimK' : Module.finrank (ZMod 2) K' = d' :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype Subtype.val_injective K).symm
  let eK' : (Fin d' → ZMod 2) ≃ₗ[ZMod 2] K' :=
    (Module.finBasisOfFinrankEq (ZMod 2) K' hdimK').equivFun.symm
  let L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    E.toLinearMap.comp (K'.subtype.comp eK'.toLinearMap)
  have hLinj : Function.Injective L :=
    E.injective.comp (Subtype.val_injective.comp eK'.injective)
  refine ⟨d', d - d', L, x₀, by omega, by omega, hLinj, ?_⟩
  intro x
  rcases (Submodule.mem_map.mp (eK' x).2) with ⟨u, huK, huEq⟩
  have hxE : L x + x₀ = E (u.1 + y₀) := by
    change E (eK' x).1 + x₀ = E (u.1 + y₀)
    rw [← huEq]
    simp [map_add, y₀]
  rw [hxE, hf_on_U u]
  exact huK

/-! ## Section 3: Discrete Derivatives, Exterior Wedge Lemmas (Lemma E1), & Sharp `quad_prod_rigidity` (Theorem 55.1) -/

/-! ### 3.1 Discrete Derivatives & Leibniz Degree Reduction -/

/-- First discrete derivative `D_a f (x) = f(x + a) + f(x)` over `𝔽₂`. -/
def dDeriv {d : ℕ} (a : Fin d → ZMod 2) (f : Z2Fun d) : Z2Fun d :=
  fun x => f (x + a) + f x

theorem dDeriv_add {d : ℕ} (a : Fin d → ZMod 2) (f g : Z2Fun d) :
    dDeriv a (f + g) = dDeriv a f + dDeriv a g := by
  funext x; unfold dDeriv; simp only [Pi.add_apply]; ring

theorem dDeriv_smul {d : ℕ} (a : Fin d → ZMod 2) (c : ZMod 2) (f : Z2Fun d) :
    dDeriv a (c • f) = c • dDeriv a f := by
  funext x; unfold dDeriv; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dDeriv_zero_of_polySubspace_zero {d : ℕ} (a : Fin d → ZMod 2) {f : Z2Fun d}
    (hf : f ∈ polySubspace d 0) : dDeriv a f = 0 := by
  have hconst : f = fun _ => anfCoeff f ∅ := by
    funext x
    have hex := congrFun (anf_expansion_polySubspace hf) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hex
    rw [hex]
    have hfilt : Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 0) = {∅} := by
      ext S; simp
    rw [hfilt]; simp [monomial]
  rw [hconst]
  funext x; exact z2_add_self _

theorem dDeriv_mem_polySubspace {d k : ℕ} (a : Fin d → ZMod 2) {f : Z2Fun d}
    (hf : f ∈ polySubspace d (k + 1)) : dDeriv a f ∈ polySubspace d k := by
  have hmon : ∀ S : Finset (Fin d), dDeriv a (monomial S) ∈ polySubspace d (S.card - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        have h0 : monomial (∅ : Finset (Fin d)) ∈ polySubspace d 0 := monomial_mem_polySubspace (by simp)
        rw [dDeriv_zero_of_polySubspace_zero a h0]; exact (polySubspace d _).zero_mem
    | @insert i s hi ih =>
        have hprod : monomial (insert i s) = (fun x => x i) * monomial s := by
          funext x; simp [monomial, Finset.prod_insert hi]
        have hleib : dDeriv a ((fun x => x i) * monomial s) =
            a i • monomial s + (fun x => x i) * dDeriv a (monomial s) + a i • dDeriv a (monomial s) := by
          funext x
          unfold dDeriv
          simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          generalize x i = xi, a i = ai, monomial s x = m0, monomial s (x + a) = m1
          fin_cases xi <;> fin_cases ai <;> fin_cases m0 <;> fin_cases m1 <;> decide
        rw [hprod, hleib, Finset.card_insert_of_notMem hi, Nat.add_sub_cancel]
        have h1 : a i • monomial s ∈ polySubspace d s.card :=
          (polySubspace d s.card).smul_mem _ (monomial_mem_polySubspace le_rfl)
        have h2 : (fun x => x i) * dDeriv a (monomial s) ∈ polySubspace d s.card := by
          by_cases hs : s.card = 0
          · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
            subst hs0
            have h0 : monomial (∅ : Finset (Fin d)) ∈ polySubspace d 0 := monomial_mem_polySubspace (by simp)
            rw [dDeriv_zero_of_polySubspace_zero a h0, mul_zero]
            exact (polySubspace d 0).zero_mem
          · have hdeg : 1 + (s.card - 1) ≤ s.card := by omega
            exact polySubspace_mono hdeg (mul_mem_polySubspace (coord_mem_affineSubspace i) ih)
        have h3 : a i • dDeriv a (monomial s) ∈ polySubspace d s.card :=
          (polySubspace d s.card).smul_mem _ (polySubspace_mono (Nat.sub_le _ _) ih)
        exact (polySubspace d s.card).add_mem ((polySubspace d s.card).add_mem h1 h2) h3
  rw [anf_expansion_polySubspace hf]
  have hlin : ∀ s : Finset (Finset (Fin d)),
      dDeriv a (∑ S ∈ s, anfCoeff f S • monomial S) =
        ∑ S ∈ s, anfCoeff f S • dDeriv a (monomial S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => funext x; simp [dDeriv]
    | @insert S s hS ih => rw [Finset.sum_insert hS, dDeriv_add, dDeriv_smul, ih, Finset.sum_insert hS]
  rw [hlin]
  refine Submodule.sum_mem _ fun S hS => ?_
  have hcard : S.card ≤ k + 1 := (Finset.mem_filter.mp hS).2
  exact (polySubspace d k).smul_mem _ (polySubspace_mono (by omega) (hmon S))

theorem dDeriv_leibniz {d : ℕ} (a : Fin d → ZMod 2) (f g : Z2Fun d) :
    dDeriv a (f * g) = dDeriv a f * g + f * dDeriv a g + dDeriv a f * dDeriv a g := by
  funext x
  unfold dDeriv
  simp only [Pi.mul_apply, Pi.add_apply]
  generalize f x = f0, f (x + a) = f1, g x = g0, g (x + a) = g1
  fin_cases f0 <;> fin_cases f1 <;> fin_cases g0 <;> fin_cases g1 <;> decide

theorem dDeriv_second_eq_polarForm {d : ℕ} (a b : Fin d → ZMod 2) {f : Z2Fun d}
    (hf : f ∈ polySubspace d 2) :
    dDeriv a (dDeriv b f) = fun _ => polarForm f a b := by
  funext x
  unfold dDeriv
  rw [polarForm_eq_polarVal hf, ← polarVal_shift hf x a b]
  have heq : x + a + b = x + b + a := by abel
  rw [heq]; ring

theorem dDeriv_affine_eq_const {d : ℕ} (a : Fin d → ZMod 2) {f : Z2Fun d}
    (hf : f ∈ affineSubspace d) :
    dDeriv a f = fun _ => f a + f 0 := by
  rcases (mem_affineSubspace_iff f).mp hf with ⟨c, w, rfl⟩
  funext x
  unfold dDeriv
  simp only [Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have h1 : (∑ i : Fin d, w i * (x i + a i)) = (∑ i : Fin d, w i * x i) + (∑ i : Fin d, w i * a i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
  rw [h1]
  have h2 := z2_add_self
  calc (c + ((∑ i, w i * x i) + ∑ i, w i * a i)) + (c + ∑ i, w i * x i)
      = (c + c) + ((∑ i, w i * x i) + ∑ i, w i * x i) + ∑ i, w i * a i := by ring
    _ = ∑ i, w i * a i := by simp only [h2, zero_add]
    _ = (c + c) + ∑ i, w i * a i := by rw [h2, zero_add]
    _ = c + (∑ i, w i * a i) + c := by ring

theorem dDeriv_mul_const_left {d : ℕ} (a : Fin d → ZMod 2) (c : ZMod 2) (g : Z2Fun d) :
    dDeriv a ((fun _ => c) * g) = (fun _ => c) * dDeriv a g := by
  funext x; unfold dDeriv; simp only [Pi.mul_apply]; ring

theorem dDeriv_mul_const_right {d : ℕ} (a : Fin d → ZMod 2) (f : Z2Fun d) (c : ZMod 2) :
    dDeriv a (f * (fun _ => c)) = dDeriv a f * (fun _ => c) := by
  funext x; unfold dDeriv; simp only [Pi.mul_apply]; ring

/-! ### 3.2 Exterior Wedge Forms `wedge12` & `wedge22`, & Lemma E1 -/

/-- Exterior product `ℓ ∧ B` of a linear form `ℓ` and a bilinear form `B` over `𝔽₂`. -/
def wedge12 {d : ℕ} (ℓ : (Fin d → ZMod 2) → ZMod 2)
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x₁ x₂ x₃ : Fin d → ZMod 2) : ZMod 2 :=
  ℓ x₁ * B x₂ x₃ + ℓ x₂ * B x₁ x₃ + ℓ x₃ * B x₁ x₂

/-- Exterior product `B₁ ∧ B₂` of two bilinear forms `B₁, B₂` over `𝔽₂`. -/
def wedge22 {d : ℕ}
    (B₁ B₂ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x₁ x₂ x₃ x₄ : Fin d → ZMod 2) : ZMod 2 :=
  B₁ x₁ x₂ * B₂ x₃ x₄ + B₁ x₃ x₄ * B₂ x₁ x₂ +
  B₁ x₁ x₃ * B₂ x₂ x₄ + B₁ x₂ x₄ * B₂ x₁ x₃ +
  B₁ x₁ x₄ * B₂ x₂ x₃ + B₁ x₂ x₃ * B₂ x₁ x₄

/-- The 3rd discrete derivative of `(affine) * (quadratic)` is `wedge12`. -/
theorem dDeriv3_affine_mul_quad {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ affineSubspace d) (hv : v ∈ polySubspace d 2)
    (x₁ x₂ x₃ : Fin d → ZMod 2) :
    dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (u * v))) =
      fun _ => wedge12 (fun a => u a + u 0) (polarForm v) x₁ x₂ x₃ := by
  have hDu : ∀ a, dDeriv a u = fun _ => u a + u 0 := fun a => dDeriv_affine_eq_const a hu
  have hD2v : ∀ a b, dDeriv a (dDeriv b v) = fun _ => polarForm v a b :=
    fun a b => dDeriv_second_eq_polarForm a b hv
  have hD1 : dDeriv x₃ (u * v) =
      (fun _ => u x₃ + u 0) * v + u * dDeriv x₃ v + (fun _ => u x₃ + u 0) * dDeriv x₃ v := by
    rw [dDeriv_leibniz, hDu x₃]
  have hD2 : dDeriv x₂ (dDeriv x₃ (u * v)) =
      (fun _ => u x₃ + u 0) * dDeriv x₂ v +
      (fun _ => u x₂ + u 0) * dDeriv x₃ v +
      u * (fun _ => polarForm v x₂ x₃) +
      ((fun _ => u x₂ + u 0) * (fun _ => polarForm v x₂ x₃) +
       (fun _ => u x₃ + u 0) * (fun _ => polarForm v x₂ x₃)) := by
    rw [hD1, dDeriv_add, dDeriv_add, dDeriv_mul_const_left, dDeriv_mul_const_left,
      dDeriv_leibniz x₂ u (dDeriv x₃ v), hDu x₂, hD2v x₂ x₃]
    funext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hconst_kill : ∀ (c₁ c₂ : ZMod 2),
      dDeriv x₁ ((fun _ : Fin d → ZMod 2 => c₁) * (fun _ => c₂)) = 0 := fun c₁ c₂ =>
    dDeriv_zero_of_polySubspace_zero x₁ (by
      have : (fun _ : Fin d → ZMod 2 => c₁) * (fun _ => c₂) = (c₁ * c₂) • monomial (∅ : Finset (Fin d)) := by
        funext _; simp [monomial]
      rw [this]; exact (polySubspace d 0).smul_mem _ (monomial_mem_polySubspace (by simp)))
  rw [hD2, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add,
    dDeriv_mul_const_left, dDeriv_mul_const_left, dDeriv_mul_const_right,
    hD2v x₁ x₂, hD2v x₁ x₃, hDu x₁, hconst_kill, hconst_kill]
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, add_zero]
  unfold wedge12
  ring

/-- The 4th discrete derivative of `(quadratic) * (quadratic)` is `wedge22`. -/
theorem dDeriv4_quad_mul_quad {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ polySubspace d 2) (hv : v ∈ polySubspace d 2)
    (x₁ x₂ x₃ x₄ : Fin d → ZMod 2) :
    dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (dDeriv x₄ (u * v)))) =
      fun _ => wedge22 (polarForm u) (polarForm v) x₁ x₂ x₃ x₄ := by
  have hDu_aff : ∀ a, dDeriv a u ∈ affineSubspace d := fun a => dDeriv_mem_polySubspace a hu
  have hDv_aff : ∀ a, dDeriv a v ∈ affineSubspace d := fun a => dDeriv_mem_polySubspace a hv
  have hD2u : ∀ a b, dDeriv a (dDeriv b u) = fun _ => polarForm u a b :=
    fun a b => dDeriv_second_eq_polarForm a b hu
  have hD2v : ∀ a b, dDeriv a (dDeriv b v) = fun _ => polarForm v a b :=
    fun a b => dDeriv_second_eq_polarForm a b hv
  have hD3_aff_aff : ∀ (p q : Z2Fun d), p ∈ affineSubspace d → q ∈ affineSubspace d →
      dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (p * q))) = 0 := fun p q hp hq => by
    have h2 : p * q ∈ polySubspace d 2 := mul_mem_polySubspace hp hq
    exact dDeriv_zero_of_polySubspace_zero x₁
      (dDeriv_mem_polySubspace x₂ (dDeriv_mem_polySubspace x₃ h2))
  -- Expand `dDeriv x₄ (u * v)` and apply `dDeriv x₁ ∘ dDeriv x₂ ∘ dDeriv x₃`
  rw [dDeriv_leibniz x₄ u v, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add]
  rw [hD3_aff_aff (dDeriv x₄ u) (dDeriv x₄ v) (hDu_aff x₄) (hDv_aff x₄), add_zero]
  have hterm1 : dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (dDeriv x₄ u * v))) =
      fun _ => wedge12 (fun a => dDeriv x₄ u a + dDeriv x₄ u 0) (polarForm v) x₁ x₂ x₃ :=
    dDeriv3_affine_mul_quad (hDu_aff x₄) hv x₁ x₂ x₃
  have hterm2 : dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (u * dDeriv x₄ v))) =
      fun _ => wedge12 (fun a => dDeriv x₄ v a + dDeriv x₄ v 0) (polarForm u) x₁ x₂ x₃ := by
    rw [mul_comm u (dDeriv x₄ v)]
    exact dDeriv3_affine_mul_quad (hDv_aff x₄) hu x₁ x₂ x₃
  rw [hterm1, hterm2]
  have hDu_val : ∀ a, dDeriv x₄ u a + dDeriv x₄ u 0 = polarForm u a x₄ := fun a => by
    have h := congrFun (hD2u a x₄) 0
    simpa [dDeriv] using h
  have hDv_val : ∀ a, dDeriv x₄ v a + dDeriv x₄ v 0 = polarForm v a x₄ := fun a => by
    have h := congrFun (hD2v a x₄) 0
    simpa [dDeriv] using h
  funext x
  simp only [Pi.add_apply, wedge12, hDu_val, hDv_val]
  unfold wedge22
  have hs_u : ∀ a b, polarForm u a b = polarForm u b a := polarForm_symm u
  have hs_v : ∀ a b, polarForm v a b = polarForm v b a := polarForm_symm v
  rw [hs_u x₃ x₄, hs_v x₃ x₄, hs_u x₂ x₄, hs_v x₂ x₄, hs_u x₁ x₄, hs_v x₁ x₄,
    hs_u x₁ x₃, hs_v x₁ x₃, hs_u x₁ x₂, hs_v x₁ x₂, hs_u x₂ x₃, hs_v x₂ x₃]
  ring

theorem wedge22_eq_zero_of_mul_mem_poly3 {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ polySubspace d 2) (hv : v ∈ polySubspace d 2)
    (huv : u * v ∈ polySubspace d 3) (x₁ x₂ x₃ x₄ : Fin d → ZMod 2) :
    wedge22 (polarForm u) (polarForm v) x₁ x₂ x₃ x₄ = 0 := by
  have h0 : dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (dDeriv x₄ (u * v)))) = 0 :=
    dDeriv_zero_of_polySubspace_zero x₁
      (dDeriv_mem_polySubspace x₂ (dDeriv_mem_polySubspace x₃ (dDeriv_mem_polySubspace x₄ huv)))
  have h4 := dDeriv4_quad_mul_quad hu hv x₁ x₂ x₃ x₄
  rw [h0] at h4
  exact (congrFun h4 0).symm

theorem wedge12_eq_zero_of_mul_mem_poly2 {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ affineSubspace d) (hv : v ∈ polySubspace d 2)
    (huv : u * v ∈ polySubspace d 2) (x₁ x₂ x₃ : Fin d → ZMod 2) :
    wedge12 (fun a => u a + u 0) (polarForm v) x₁ x₂ x₃ = 0 := by
  have h0 : dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (u * v))) = 0 :=
    dDeriv_zero_of_polySubspace_zero x₁
      (dDeriv_mem_polySubspace x₂ (dDeriv_mem_polySubspace x₃ huv))
  have h3 := dDeriv3_affine_mul_quad hu hv x₁ x₂ x₃
  rw [h0] at h3
  exact (congrFun h3 0).symm

/-- If `ℓ ≠ 0` is a linear functional and `ℓ ∧ polarForm v = 0`, then `polarRank v ≤ 2`. -/
theorem polarRank_le_two_of_wedge12_eq_zero {d : ℕ}
    {ℓ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hℓ : ℓ ≠ 0)
    {v : Z2Fun d} (hv : v ∈ polySubspace d 2)
    (hw : ∀ x₁ x₂ x₃, wedge12 ℓ (polarForm v) x₁ x₂ x₃ = 0) :
    polarRank v ≤ 2 := by
  have hex : ∃ w₀, ℓ w₀ = 1 := by
    by_contra hall
    push Not at hall
    apply hℓ; refine LinearMap.ext fun x => ?_
    rcases z2_eq_zero_or_one (ℓ x) with h0 | h1
    · exact h0
    · exact absurd h1 (hall x)
  rcases hex with ⟨w₀, hw₀⟩
  let K := LinearMap.ker ℓ
  have hdimK : Module.finrank (ZMod 2) K = d - 1 := by
    have hsurj : LinearMap.range ℓ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      rcases z2_eq_zero_or_one c with rfl | rfl
      · exact ⟨0, map_zero ℓ⟩
      · exact ⟨w₀, hw₀⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrk
    have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := by simp
    change Module.finrank (ZMod 2) (LinearMap.ker ℓ) = d - 1
    omega
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hw0' : w₀ = 0 := funext fun i => Fin.elim0 i
    rw [hw0', map_zero] at hw₀
    exact absurd hw₀ (by decide)
  let eK : (Fin (d - 1) → ZMod 2) ≃ₗ[ZMod 2] K :=
    (Module.finBasisOfFinrankEq (ZMod 2) K hdimK).equivFun.symm
  let L : (Fin (d - 1) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := K.subtype.comp eK.toLinearMap
  have hLinj : Function.Injective L := Subtype.val_injective.comp eK.injective
  have hzero : polarForm (fun x => v (L x + 0)) = 0 := by
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    rw [polarForm_comp_affine hv L 0 a b]
    have ha : ℓ (L a) = 0 := (eK a).2
    have hb : ℓ (L b) = 0 := (eK b).2
    have h := hw w₀ (L a) (L b)
    unfold wedge12 at h
    simpa [hw₀, ha, hb] using h
  have hrk0 : polarRank (fun x => v (L x + 0)) = 0 := by
    unfold polarRank; rw [hzero]; simp
  have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1) hv L 0 hLinj (by omega)
  omega

/-- Helper: evaluate `sympForm d r hr` on a matched symplectic basis pair `(2a, 2a+1)`. -/
private theorem sympForm_single_pair {d r : ℕ} (hr : 2 * r ≤ d) (a : Fin r) :
    sympForm d r hr (Pi.single ⟨2 * a.val, by omega⟩ 1) (Pi.single ⟨2 * a.val + 1, by omega⟩ 1) = 1 := by
  unfold sympForm
  have hterm : ∀ b : Fin r,
      ((Pi.single ⟨2 * a.val, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val, by omega⟩ *
        (Pi.single ⟨2 * a.val + 1, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val + 1, by omega⟩ +
       (Pi.single ⟨2 * a.val, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val + 1, by omega⟩ *
        (Pi.single ⟨2 * a.val + 1, by omega⟩ (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * b.val, by omega⟩) =
      if b = a then 1 else 0 := fun b => by
    have hne : (⟨2 * b.val + 1, by omega⟩ : Fin d) ≠ ⟨2 * a.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Pi.single_eq_of_ne hne, zero_mul, add_zero]
    by_cases hba : b = a
    · subst hba; simp
    · have hne1 : (⟨2 * b.val, by omega⟩ : Fin d) ≠ ⟨2 * a.val, by omega⟩ := by
        intro h; apply hba; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      simp [hba, Pi.single_eq_of_ne hne1]
  simp_rw [hterm]; simp

/-- Helper: `sympForm d r hr` vanishes on any non-matched pair `(i, j)`. -/
private theorem sympForm_single_eq_zero {d r : ℕ} (hr : 2 * r ≤ d) {i j : Fin d}
    (hno : ∀ a : Fin r, ¬ ((i.val = 2 * a.val ∧ j.val = 2 * a.val + 1) ∨
        (i.val = 2 * a.val + 1 ∧ j.val = 2 * a.val))) :
    sympForm d r hr (Pi.single i 1) (Pi.single j 1) = 0 := by
  unfold sympForm
  refine Finset.sum_eq_zero fun a _ => ?_
  have ht1 : (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * a.val, by omega⟩ *
      (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * a.val + 1, by omega⟩ = 0 := by
    by_cases h1 : (⟨2 * a.val, by omega⟩ : Fin d) = i
    · have h2 : (⟨2 * a.val + 1, by omega⟩ : Fin d) ≠ j := by
        intro h; apply hno a; exact Or.inl ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h).symm⟩
      rw [Pi.single_eq_of_ne h2, mul_zero]
    · rw [Pi.single_eq_of_ne h1, zero_mul]
  have ht2 : (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * a.val + 1, by omega⟩ *
      (Pi.single j (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * a.val, by omega⟩ = 0 := by
    by_cases h1 : (⟨2 * a.val + 1, by omega⟩ : Fin d) = i
    · have h2 : (⟨2 * a.val, by omega⟩ : Fin d) ≠ j := by
        intro h; apply hno a; exact Or.inr ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h).symm⟩
      rw [Pi.single_eq_of_ne h2, mul_zero]
    · rw [Pi.single_eq_of_ne h1, zero_mul]
  rw [ht1, ht2, add_zero]

/-- **Lemma E1 (Exterior Kernel Lemma Over `𝔽₂`):** Let `f, g ∈ polySubspace d 2` satisfy
`wedge22 (polarForm f) (polarForm g) = 0`:
1. If `polarRank g = 2`, then `polarRank f ≤ 4`.
2. If `polarRank g = 4`, then `LinearMap.ker (polarForm g) ≤ LinearMap.ker (polarForm f)` (hence `polarRank f ≤ 4`).
3. If `6 ≤ polarRank g`, then `polarForm f = 0 ∨ polarForm f = polarForm g`. -/
theorem lemma_E1_rank_eq_two {d : ℕ} {f g : Z2Fun d}
    (hf : f ∈ polySubspace d 2)
    (hrkg : polarRank g = 2)
    (hw : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm f) (polarForm g) x₁ x₂ x₃ x₄ = 0) :
    polarRank f ≤ 4 := by
  obtain ⟨r, hr, E, hrkE, hE⟩ := exists_symplectic_normal_form g
  have hr1 : r = 1 := by omega
  subst hr1
  let L0 : (Fin (d - 2) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun z i => if h : 2 ≤ i.val then z ⟨i.val - 2, by omega⟩ else 0
      map_add' := fun z₁ z₂ => by
        funext i; by_cases h : 2 ≤ i.val <;> simp [h]
      map_smul' := fun c z => by
        funext i; by_cases h : 2 ≤ i.val <;> simp [h] }
  let L : (Fin (d - 2) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := E.toLinearMap.comp L0
  have hLinj : Function.Injective L := by
    refine E.injective.comp ?_
    intro z₁ z₂ h
    funext k
    have hk := congrFun h ⟨k.val + 2, by omega⟩
    have hge : 2 ≤ k.val + 2 := by omega
    simpa [L0, hge] using hk
  have hzero_on_L : polarForm (fun x => f (L x + 0)) = 0 := by
    have hbasis : ∀ i j : Fin (d - 2),
        polarForm f (E (Pi.single ⟨i.val + 2, by omega⟩ 1))
          (E (Pi.single ⟨j.val + 2, by omega⟩ 1)) = 0 := by
      intro i j
      let e0 : Fin d → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      let e1 : Fin d → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
      let ei : Fin d → ZMod 2 := Pi.single ⟨i.val + 2, by omega⟩ 1
      let ej : Fin d → ZMod 2 := Pi.single ⟨j.val + 2, by omega⟩ 1
      have h := hw (E e0) (E e1) (E ei) (E ej)
      unfold wedge22 at h
      simp_rw [hE] at h
      have hg01 : sympForm d 1 hr e0 e1 = 1 := sympForm_single_pair hr ⟨0, by omega⟩
      have hg0i : sympForm d 1 hr e0 ei = 0 := sympForm_single_eq_zero hr (by rintro ⟨av, hav⟩ (⟨_, h2⟩ | ⟨_, h2⟩) <;> dsimp at h2 <;> omega)
      have hg0j : sympForm d 1 hr e0 ej = 0 := sympForm_single_eq_zero hr (by rintro ⟨av, hav⟩ (⟨_, h2⟩ | ⟨_, h2⟩) <;> dsimp at h2 <;> omega)
      have hg1i : sympForm d 1 hr e1 ei = 0 := sympForm_single_eq_zero hr (by rintro ⟨av, hav⟩ (⟨_, h2⟩ | ⟨_, h2⟩) <;> dsimp at h2 <;> omega)
      have hg1j : sympForm d 1 hr e1 ej = 0 := sympForm_single_eq_zero hr (by rintro ⟨av, hav⟩ (⟨_, h2⟩ | ⟨_, h2⟩) <;> dsimp at h2 <;> omega)
      have hgij : sympForm d 1 hr ei ej = 0 := sympForm_single_eq_zero hr (by rintro ⟨av, hav⟩ (⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp at h1 <;> omega)
      simpa [hg01, hg0i, hg0j, hg1i, hg1j, hgij] using h
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    rw [polarForm_comp_affine hf L 0 a b]
    have hL_sum : ∀ v : Fin (d - 2) → ZMod 2,
        L v = ∑ i : Fin (d - 2), v i • E (Pi.single ⟨i.val + 2, by omega⟩ 1) := by
      intro v
      simp_rw [← map_smul]
      rw [← map_sum]
      change E (L0 v) = E _
      congr 1; funext idx
      simp only [L0, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      by_cases hge : 2 ≤ idx.val
      · simp only [hge, ↓reduceDIte]
        let k0 : Fin (d - 2) := ⟨idx.val - 2, by omega⟩
        have hterm : ∀ i : Fin (d - 2),
            v i * (if idx = ⟨i.val + 2, by omega⟩ then (1 : ZMod 2) else 0) =
            if i = k0 then v k0 else 0 := fun i => by
          by_cases hik : i = k0
          · subst hik; have : idx = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp [k0]; omega); simp [this]
          · have : idx ≠ ⟨i.val + 2, by omega⟩ := fun he => hik (Fin.ext (by have := congrArg Fin.val he; dsimp [k0] at *; omega))
            simp [hik, this]
        simp_rw [hterm]; simp [k0]
      · simp only [hge, ↓reduceDIte]
        symm; refine Finset.sum_eq_zero fun i _ => ?_
        have : idx ≠ ⟨i.val + 2, by omega⟩ := fun he => by have := congrArg Fin.val he; dsimp at this; omega
        simp [this]
    rw [hL_sum a, hL_sum b, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hbasis i j, mul_zero, mul_zero]
  have hrk0 : polarRank (fun x => f (L x + 0)) = 0 := by
    unfold polarRank; rw [hzero_on_L]; simp
  have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 2) hf L 0 hLinj (by omega)
  omega

theorem lemma_E1_rank_eq_four {d : ℕ} {f g : Z2Fun d}
    (hrkg : polarRank g = 4)
    (hw : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm f) (polarForm g) x₁ x₂ x₃ x₄ = 0) :
    LinearMap.ker (polarForm g) ≤ LinearMap.ker (polarForm f) := by
  obtain ⟨r, hr, E, hrkE, hE⟩ := exists_symplectic_normal_form g
  have hr2 : r = 2 := by omega
  subst hr2
  have hbasis_zero : ∀ (i j : Fin d), 4 ≤ j.val →
      polarForm f (E (Pi.single i 1)) (E (Pi.single j 1)) = 0 := by
    intro i j hj
    have hex_pair : ∃ a : Fin 2, i.val ≠ 2 * a.val ∧ i.val ≠ 2 * a.val + 1 := by
      by_cases hi : i.val < 2
      · exact ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      · exact ⟨⟨0, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    rcases hex_pair with ⟨a, hia0, hia1⟩
    let ea0 : Fin d → ZMod 2 := Pi.single ⟨2 * a.val, by omega⟩ 1
    let ea1 : Fin d → ZMod 2 := Pi.single ⟨2 * a.val + 1, by omega⟩ 1
    let ei : Fin d → ZMod 2 := Pi.single i 1
    let ej : Fin d → ZMod 2 := Pi.single j 1
    have h := hw (E ea0) (E ea1) (E ei) (E ej)
    unfold wedge22 at h
    simp_rw [hE] at h
    have hga : sympForm d 2 hr ea0 ea1 = 1 := sympForm_single_pair hr a
    have hga0i : sympForm d 2 hr ea0 ei = 0 := sympForm_single_eq_zero hr (by
      rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
    have hga0j : sympForm d 2 hr ea0 ej = 0 := sympForm_single_eq_zero hr (by
      rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
    have hga1i : sympForm d 2 hr ea1 ei = 0 := sympForm_single_eq_zero hr (by
      rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
    have hga1j : sympForm d 2 hr ea1 ej = 0 := sympForm_single_eq_zero hr (by
      rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
    have hgij : sympForm d 2 hr ei ej = 0 := sympForm_single_eq_zero hr (by
      rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
    simpa [hga, hga0i, hga0j, hga1i, hga1j, hgij] using h
  intro w hw_ker
  let y := E.symm w
  have hy_lt : ∀ k : Fin d, k.val < 4 → y k = 0 := by
    intro k hk
    let partner : Fin d := if hk2 : k.val % 2 = 0 then ⟨k.val + 1, by omega⟩ else ⟨k.val - 1, by omega⟩
    have h0 : polarForm g (E y) (E (Pi.single partner 1)) = 0 := by
      have : E y = w := E.apply_symm_apply w
      rw [this, hw_ker]; simp
    rw [hE] at h0
    have hval : sympForm d 2 hr y (Pi.single partner 1) = y k := by
      unfold sympForm
      let a₀ : Fin 2 := ⟨k.val / 2, by omega⟩
      have hterm : ∀ a : Fin 2,
          (y ⟨2 * a.val, by omega⟩ * (Pi.single partner (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * a.val + 1, by omega⟩ +
           y ⟨2 * a.val + 1, by omega⟩ * (Pi.single partner (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * a.val, by omega⟩) =
          if a = a₀ then y k else 0 := fun a => by
        by_cases ha : a = a₀
        · subst ha
          simp only [↓reduceIte]
          by_cases hev : k.val % 2 = 0
          · have hp : partner = ⟨2 * a₀.val + 1, by omega⟩ := Fin.ext (by dsimp [partner, a₀]; simp only [hev, ↓reduceDIte]; omega)
            have hk' : k = ⟨2 * a₀.val, by omega⟩ := Fin.ext (by dsimp [a₀]; omega)
            have hne : (⟨2 * a₀.val, by omega⟩ : Fin d) ≠ partner := by rw [hp]; intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Pi.single_eq_of_ne hne, mul_zero, add_zero, hp, Pi.single_eq_same, hk', mul_one]
          · have hp : partner = ⟨2 * a₀.val, by omega⟩ := Fin.ext (by dsimp [partner, a₀]; simp only [hev, ↓reduceDIte]; omega)
            have hk' : k = ⟨2 * a₀.val + 1, by omega⟩ := Fin.ext (by dsimp [a₀]; omega)
            have hne : (⟨2 * a₀.val + 1, by omega⟩ : Fin d) ≠ partner := by rw [hp]; intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, hp, Pi.single_eq_same, hk', mul_one]
        · simp only [ha, ↓reduceIte]
          have h1 : (⟨2 * a.val + 1, by omega⟩ : Fin d) ≠ partner := by
            intro h; apply ha; apply Fin.ext; have hv := congrArg Fin.val h
            by_cases hk2 : k.val % 2 = 0 <;> simp [partner, a₀, hk2] at hv ⊢ <;> omega
          have h2 : (⟨2 * a.val, by omega⟩ : Fin d) ≠ partner := by
            intro h; apply ha; apply Fin.ext; have hv := congrArg Fin.val h
            by_cases hk2 : k.val % 2 = 0 <;> simp [partner, a₀, hk2] at hv ⊢ <;> omega
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; simp
      simp_rw [hterm]; simp
    rw [hval] at h0; exact h0
  refine LinearMap.ext fun z => ?_
  change polarForm f w z = 0
  let u := E.symm z
  have hw_eq : w = ∑ j : Fin d, y j • E (Pi.single j 1) := by
    calc w = E y := (E.apply_symm_apply w).symm
      _ = E (∑ j : Fin d, y j • Pi.single j 1) := by congr 1; funext idx; simp [Pi.single_apply]
      _ = ∑ j : Fin d, y j • E (Pi.single j 1) := by rw [map_sum]; simp_rw [map_smul]
  have hz_eq : z = ∑ i : Fin d, u i • E (Pi.single i 1) := by
    calc z = E u := (E.apply_symm_apply z).symm
      _ = E (∑ i : Fin d, u i • Pi.single i 1) := by congr 1; funext idx; simp [Pi.single_apply]
      _ = ∑ i : Fin d, u i • E (Pi.single i 1) := by rw [map_sum]; simp_rw [map_smul]
  rw [hw_eq, hz_eq, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < 4
  · rw [hy_lt j hj, zero_mul, mul_zero]
  · rw [polarForm_symm f (E (Pi.single j 1)) (E (Pi.single i 1)), hbasis_zero i j (by omega),
      mul_zero, mul_zero]

theorem lemma_E1_rank_eq_four_le {d : ℕ} {f g : Z2Fun d}
    (hrkg : polarRank g = 4)
    (hw : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm f) (polarForm g) x₁ x₂ x₃ x₄ = 0) :
    polarRank f ≤ 4 := by
  have hker := lemma_E1_rank_eq_four hrkg hw
  have h1 := LinearMap.finrank_range_add_finrank_ker (polarForm f)
  have h2 := LinearMap.finrank_range_add_finrank_ker (polarForm g)
  have hmono := Submodule.finrank_mono hker
  unfold polarRank at hrkg ⊢
  omega

theorem lemma_E1_rank_ge_six {d : ℕ} {f g : Z2Fun d}
    (hrkg : 6 ≤ polarRank g)
    (hw : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm f) (polarForm g) x₁ x₂ x₃ x₄ = 0) :
    polarForm f = 0 ∨ polarForm f = polarForm g := by
  obtain ⟨r, hr, E, hrkE, hE⟩ := exists_symplectic_normal_form g
  have hr3 : 3 ≤ r := by omega
  let lam : ZMod 2 := polarForm f (E (Pi.single ⟨0, by omega⟩ 1)) (E (Pi.single ⟨1, by omega⟩ 1))
  have hbasis : ∀ i j : Fin d,
      polarForm f (E (Pi.single i 1)) (E (Pi.single j 1)) =
        lam * sympForm d r hr (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    by_cases hpair : ∃ a : Fin r, (i.val = 2 * a.val ∧ j.val = 2 * a.val + 1) ∨
        (i.val = 2 * a.val + 1 ∧ j.val = 2 * a.val)
    · rcases hpair with ⟨a, ha⟩
      have hsym_val : sympForm d r hr (Pi.single i 1) (Pi.single j 1) = 1 := by
        rcases ha with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : i = ⟨2 * a.val, by omega⟩ := Fin.ext hi
          have hj' : j = ⟨2 * a.val + 1, by omega⟩ := Fin.ext hj
          rw [hi', hj']; exact sympForm_single_pair hr a
        · have hi' : i = ⟨2 * a.val + 1, by omega⟩ := Fin.ext hi
          have hj' : j = ⟨2 * a.val, by omega⟩ := Fin.ext hj
          rw [hi', hj']
          have hsym : sympForm d r hr (Pi.single ⟨2 * a.val + 1, by omega⟩ 1) (Pi.single ⟨2 * a.val, by omega⟩ 1) =
              sympForm d r hr (Pi.single ⟨2 * a.val, by omega⟩ 1) (Pi.single ⟨2 * a.val + 1, by omega⟩ 1) := by
            rw [← hE, ← hE, polarForm_symm]
          rw [hsym]; exact sympForm_single_pair hr a
      rw [hsym_val, mul_one]
      by_cases ha0 : a.val = 0
      · rcases ha with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj' : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi', hj']
        · have hi' : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi', hj', polarForm_symm]
      · let e0 : Fin d → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
        let e1 : Fin d → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
        let ea0 : Fin d → ZMod 2 := Pi.single ⟨2 * a.val, by omega⟩ 1
        let ea1 : Fin d → ZMod 2 := Pi.single ⟨2 * a.val + 1, by omega⟩ 1
        have h := hw (E e0) (E e1) (E ea0) (E ea1)
        unfold wedge22 at h
        simp_rw [hE] at h
        have hg01 : sympForm d r hr e0 e1 = 1 := sympForm_single_pair hr ⟨0, by omega⟩
        have hga : sympForm d r hr ea0 ea1 = 1 := sympForm_single_pair hr a
        have hg0a0 : sympForm d r hr e0 ea0 = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
        have hg0a1 : sympForm d r hr e0 ea1 = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
        have hg1a0 : sympForm d r hr e1 ea0 = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
        have hg1a1 : sympForm d r hr e1 ea1 = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
        have heq_sum : polarForm f (E e0) (E e1) + polarForm f (E ea0) (E ea1) = 0 := by
          simpa [hg01, hga, hg0a0, hg0a1, hg1a0, hg1a1] using h
        have hval := (z2_eq_of_add_eq_zero heq_sum).symm
        rcases ha with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : i = ⟨2 * a.val, by omega⟩ := Fin.ext hi
          have hj' : j = ⟨2 * a.val + 1, by omega⟩ := Fin.ext hj
          rw [hi', hj']; exact hval
        · have hi' : i = ⟨2 * a.val + 1, by omega⟩ := Fin.ext hi
          have hj' : j = ⟨2 * a.val, by omega⟩ := Fin.ext hj
          rw [hi', hj', polarForm_symm]; exact hval
    · have hno : ∀ a : Fin r, ¬ ((i.val = 2 * a.val ∧ j.val = 2 * a.val + 1) ∨
          (i.val = 2 * a.val + 1 ∧ j.val = 2 * a.val)) := fun a ha => hpair ⟨a, ha⟩
      rw [sympForm_single_eq_zero hr hno, mul_zero]
      have hex_c : ∃ c : Fin r,
          i.val ≠ 2 * c.val ∧ i.val ≠ 2 * c.val + 1 ∧
          j.val ≠ 2 * c.val ∧ j.val ≠ 2 * c.val + 1 := by
        by_cases h0 : i.val / 2 ≠ 0 ∧ j.val / 2 ≠ 0
        · exact ⟨⟨0, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        · by_cases h1 : i.val / 2 ≠ 1 ∧ j.val / 2 ≠ 1
          · exact ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
          · exact ⟨⟨2, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      rcases hex_c with ⟨c, hic0, hic1, hjc0, hjc1⟩
      let ec0 : Fin d → ZMod 2 := Pi.single ⟨2 * c.val, by omega⟩ 1
      let ec1 : Fin d → ZMod 2 := Pi.single ⟨2 * c.val + 1, by omega⟩ 1
      let ei : Fin d → ZMod 2 := Pi.single i 1
      let ej : Fin d → ZMod 2 := Pi.single j 1
      have h := hw (E ec0) (E ec1) (E ei) (E ej)
      unfold wedge22 at h
      simp_rw [hE] at h
      have hgc : sympForm d r hr ec0 ec1 = 1 := sympForm_single_pair hr c
      have hgc0i : sympForm d r hr ec0 ei = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
      have hgc0j : sympForm d r hr ec0 ej = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
      have hgc1i : sympForm d r hr ec1 ei = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
      have hgc1j : sympForm d r hr ec1 ej = 0 := sympForm_single_eq_zero hr (by rintro ⟨bv, hbv⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp at h1 h2 <;> omega)
      have hgij : sympForm d r hr ei ej = 0 := sympForm_single_eq_zero hr hno
      simpa [hgc, hgc0i, hgc0j, hgc1i, hgc1j, hgij] using h
  have hfull : polarForm f = lam • polarForm g := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    let a := E.symm x
    let b := E.symm y
    have hx_eq : x = ∑ i : Fin d, a i • E (Pi.single i 1) := by
      calc x = E a := (E.apply_symm_apply x).symm
        _ = E (∑ i : Fin d, a i • Pi.single i 1) := by congr 1; funext idx; simp [Pi.single_apply]
        _ = ∑ i : Fin d, a i • E (Pi.single i 1) := by rw [map_sum]; simp_rw [map_smul]
    have hy_eq : y = ∑ j : Fin d, b j • E (Pi.single j 1) := by
      calc y = E b := (E.apply_symm_apply y).symm
        _ = E (∑ j : Fin d, b j • Pi.single j 1) := by congr 1; funext idx; simp [Pi.single_apply]
        _ = ∑ j : Fin d, b j • E (Pi.single j 1) := by rw [map_sum]; simp_rw [map_smul]
    change polarForm f x y = lam * polarForm g x y
    rw [hx_eq, hy_eq, map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbasis i j, hE]; ring
  rcases z2_eq_zero_or_one lam with h0 | h1
  · left; rw [hfull, h0, zero_smul]
  · right; rw [hfull, h1, one_smul]

/-! ### 3.3 Theorem 55.1 — Symbolic `sharp_quad_prod_rigidity` for All `d : ℕ` -/

/-- Translation invariance helper: if `u, v ∈ polySubspace d 2` have linearly independent polar forms
(`polarForm u ≠ 0`, `polarForm v ≠ 0`, `polarForm u ≠ polarForm v`) and `u * v ∈ polySubspace d 2`,
then `u` and `v` are both invariant under translation by `ker (polarForm u) ⊓ ker (polarForm v)`! -/
private theorem quad_prod_ker_invariant {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ polySubspace d 2) (hv : v ∈ polySubspace d 2)
    (huv : u * v ∈ polySubspace d 2)
    (hu0 : polarForm u ≠ 0) (hv0 : polarForm v ≠ 0) (huv_ne : polarForm u ≠ polarForm v)
    {w : Fin d → ZMod 2}
    (hwu : w ∈ LinearMap.ker (polarForm u)) (hwv : w ∈ LinearMap.ker (polarForm v)) :
    dDeriv w u = 0 ∧ dDeriv w v = 0 := by
  have hDu_const : ∃ α : ZMod 2, dDeriv w u = fun _ => α := by
    refine ⟨dDeriv w u 0, ?_⟩
    funext x
    have h := congrFun (dDeriv_second_eq_polarForm x w hu) 0
    have hker : polarForm u x w = 0 := by rw [polarForm_symm, hwu]; simp
    rw [hker] at h
    unfold dDeriv at h ⊢
    simpa [zero_add] using z2_eq_of_add_eq_zero h
  have hDv_const : ∃ β : ZMod 2, dDeriv w v = fun _ => β := by
    refine ⟨dDeriv w v 0, ?_⟩
    funext x
    have h := congrFun (dDeriv_second_eq_polarForm x w hv) 0
    have hker : polarForm v x w = 0 := by rw [polarForm_symm, hwv]; simp
    rw [hker] at h
    unfold dDeriv at h ⊢
    simpa [zero_add] using z2_eq_of_add_eq_zero h
  rcases hDu_const with ⟨α, hα⟩
  rcases hDv_const with ⟨β, hβ⟩
  -- `dDeriv w (u * v) = α • v + β • u + const` is affine, so its polarForm is `0`!
  have haff : dDeriv w (u * v) ∈ affineSubspace d := dDeriv_mem_polySubspace w huv
  have hpol0 : polarForm (dDeriv w (u * v)) = 0 :=
    (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff
  have hexp : dDeriv w (u * v) = α • v + β • u + (fun _ => α * β) := by
    rw [dDeriv_leibniz, hα, hβ]
    funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, polarForm_add, polarForm_add, polarForm_smul, polarForm_smul,
    (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) (const_mem_affineSubspace _))).mpr
      (const_mem_affineSubspace _), add_zero] at hpol0
  rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
  · exact ⟨hα, hβ⟩
  · simp at hpol0; exact absurd hpol0 hu0
  · simp at hpol0; exact absurd hpol0 hv0
  · simp only [one_smul] at hpol0
    have heq : polarForm u = polarForm v := by
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      have h := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hpol0) a)) b
      exact (z2_eq_of_add_eq_zero h).symm
    exact absurd heq huv_ne

/-- Pointwise algebraic normal form expansion of `(x₀ x₁ + x₂ x₃ + c) * v` on `Fin 4 → ZMod 2`. -/
private theorem z2_fin4_canonical_mul_eq (x0 x1 x2 x3 c q01 q02 q03 q12 q13 q23 l0 l1 l2 l3 d0 : ZMod 2) :
    (x0 * x1 + x2 * x3 + c) *
      (q01 * (x0 * x1) + q02 * (x0 * x2) + q03 * (x0 * x3) +
       q12 * (x1 * x2) + q13 * (x1 * x3) + q23 * (x2 * x3) +
       l0 * x0 + l1 * x1 + l2 * x2 + l3 * x3 + d0) =
    (q01 + q23) * (x0 * x1 * x2 * x3) +
    (q02 + q12 + l2) * (x0 * x1 * x2) +
    (q03 + q13 + l3) * (x0 * x1 * x3) +
    (q02 + q03 + l0) * (x0 * x2 * x3) +
    (q12 + q13 + l1) * (x1 * x2 * x3) +
    (q01 + l0 + l1 + d0 + c * q01) * (x0 * x1) +
    (q23 + l2 + l3 + d0 + c * q23) * (x2 * x3) +
    (c * q02) * (x0 * x2) + (c * q03) * (x0 * x3) +
    (c * q12) * (x1 * x2) + (c * q13) * (x1 * x3) +
    (c * l0) * x0 + (c * l1) * x1 + (c * l2) * x2 + (c * l3) * x3 + (c * d0) := by
  rcases z2_eq_zero_or_one x0 with rfl | rfl <;>
  rcases z2_eq_zero_or_one x1 with rfl | rfl <;>
  rcases z2_eq_zero_or_one x2 with rfl | rfl <;>
  rcases z2_eq_zero_or_one x3 with rfl | rfl <;> ring

/-- **Symbolic Pfaffian Proof on `Fin 4 → ZMod 2`:**
For `u(x) = x₀ x₁ + x₂ x₃ + c` and any `v ∈ polySubspace 4 2` with `u * v ∈ polySubspace 4 2`,
at least one of `δ ∈ {0, u}` satisfies `polarRank (u * v + δ) ≤ 2`. -/
private theorem sharp_quad_prod_rigidity_fin4_canonical (c : ZMod 2) {v : Z2Fun 4}
    (hv : v ∈ polySubspace 4 2)
    (huv : (fun x : Fin 4 → ZMod 2 => x 0 * x 1 + x 2 * x 3 + c) * v ∈ polySubspace 4 2) :
    let u : Z2Fun 4 := fun x => x 0 * x 1 + x 2 * x 3 + c
    polarRank (u * v) ≤ 2 ∨ polarRank (u * v + u) ≤ 2 := by
  intro u
  let q01 : ZMod 2 := anfCoeff v {0, 1}
  let q02 : ZMod 2 := anfCoeff v {0, 2}
  let q03 : ZMod 2 := anfCoeff v {0, 3}
  let q12 : ZMod 2 := anfCoeff v {1, 2}
  let q13 : ZMod 2 := anfCoeff v {1, 3}
  let q23 : ZMod 2 := anfCoeff v {2, 3}
  let l0 : ZMod 2 := anfCoeff v {0}
  let l1 : ZMod 2 := anfCoeff v {1}
  let l2 : ZMod 2 := anfCoeff v {2}
  let l3 : ZMod 2 := anfCoeff v {3}
  let d0 : ZMod 2 := anfCoeff v ∅
  have hv_eq : ∀ x : Fin 4 → ZMod 2,
      v x = q01 * (x 0 * x 1) + q02 * (x 0 * x 2) + q03 * (x 0 * x 3) +
            q12 * (x 1 * x 2) + q13 * (x 1 * x 3) + q23 * (x 2 * x 3) +
            l0 * x 0 + l1 * x 1 + l2 * x 2 + l3 * x 3 + d0 := by
    intro x
    have hex := congrFun (anf_expansion_polySubspace hv) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hex
    rw [hex]
    have hset : Finset.univ.filter (fun S : Finset (Fin 4) => S.card ≤ 2) =
        {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
      decide
    rw [hset]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      monomial, Finset.prod_empty, Finset.prod_singleton, Finset.prod_insert,
      Fin.reduceEq, not_false_eq_true, or_self, mul_one, q01, q02, q03, q12, q13, q23,
      l0, l1, l2, l3, d0, show (∅ : Finset (Fin 4)) ≠ {0} by decide,
      show (∅ : Finset (Fin 4)) ≠ {1} by decide, show (∅ : Finset (Fin 4)) ≠ {2} by decide,
      show (∅ : Finset (Fin 4)) ≠ {3} by decide, show (∅ : Finset (Fin 4)) ≠ {0, 1} by decide,
      show (∅ : Finset (Fin 4)) ≠ {0, 2} by decide, show (∅ : Finset (Fin 4)) ≠ {0, 3} by decide,
      show (∅ : Finset (Fin 4)) ≠ {1, 2} by decide, show (∅ : Finset (Fin 4)) ≠ {1, 3} by decide,
      show (∅ : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {1} by decide, show ({0} : Finset (Fin 4)) ≠ {2} by decide,
      show ({0} : Finset (Fin 4)) ≠ {3} by decide, show ({0} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({0} : Finset (Fin 4)) ≠ {0, 2} by decide, show ({0} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {2} by decide, show ({1} : Finset (Fin 4)) ≠ {3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 1} by decide, show ({1} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 3} by decide, show ({1} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({1} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({1} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {3} by decide, show ({2} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({2} : Finset (Fin 4)) ≠ {0, 2} by decide, show ({2} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({2} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({3} : Finset (Fin 4)) ≠ {0, 1} by decide, show ({3} : Finset (Fin 4)) ≠ {0, 2} by decide,
      show ({3} : Finset (Fin 4)) ≠ {0, 3} by decide, show ({3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({3} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({3} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide, show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide, show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
      not_false_eq_true, or_self]
    ring
  have huv_eq : u * v =
      (q01 + q23) • monomial ({0, 1, 2, 3} : Finset (Fin 4)) +
      (q02 + q12 + l2) • monomial ({0, 1, 2} : Finset (Fin 4)) +
      (q03 + q13 + l3) • monomial ({0, 1, 3} : Finset (Fin 4)) +
      (q02 + q03 + l0) • monomial ({0, 2, 3} : Finset (Fin 4)) +
      (q12 + q13 + l1) • monomial ({1, 2, 3} : Finset (Fin 4)) +
      (q01 + l0 + l1 + d0 + c * q01) • monomial ({0, 1} : Finset (Fin 4)) +
      (q23 + l2 + l3 + d0 + c * q23) • monomial ({2, 3} : Finset (Fin 4)) +
      (c * q02) • monomial ({0, 2} : Finset (Fin 4)) +
      (c * q03) • monomial ({0, 3} : Finset (Fin 4)) +
      (c * q12) • monomial ({1, 2} : Finset (Fin 4)) +
      (c * q13) • monomial ({1, 3} : Finset (Fin 4)) +
      (c * l0) • monomial ({0} : Finset (Fin 4)) +
      (c * l1) • monomial ({1} : Finset (Fin 4)) +
      (c * l2) • monomial ({2} : Finset (Fin 4)) +
      (c * l3) • monomial ({3} : Finset (Fin 4)) +
      (c * d0) • monomial (∅ : Finset (Fin 4)) := by
    funext x
    change (x 0 * x 1 + x 2 * x 3 + c) * v x = _
    rw [hv_eq x, z2_fin4_canonical_mul_eq]
    have hm4 : monomial ({0, 1, 2, 3} : Finset (Fin 4)) x = x 0 * x 1 * x 2 * x 3 := by
      simp [monomial, Finset.prod_insert]; ring
    have hm012 : monomial ({0, 1, 2} : Finset (Fin 4)) x = x 0 * x 1 * x 2 := by
      simp [monomial, Finset.prod_insert]; ring
    have hm013 : monomial ({0, 1, 3} : Finset (Fin 4)) x = x 0 * x 1 * x 3 := by
      simp [monomial, Finset.prod_insert]; ring
    have hm023 : monomial ({0, 2, 3} : Finset (Fin 4)) x = x 0 * x 2 * x 3 := by
      simp [monomial, Finset.prod_insert]; ring
    have hm123 : monomial ({1, 2, 3} : Finset (Fin 4)) x = x 1 * x 2 * x 3 := by
      simp [monomial, Finset.prod_insert]; ring
    have hm01 : monomial ({0, 1} : Finset (Fin 4)) x = x 0 * x 1 := by simp [monomial]
    have hm23 : monomial ({2, 3} : Finset (Fin 4)) x = x 2 * x 3 := by simp [monomial]
    have hm02 : monomial ({0, 2} : Finset (Fin 4)) x = x 0 * x 2 := by simp [monomial]
    have hm03 : monomial ({0, 3} : Finset (Fin 4)) x = x 0 * x 3 := by simp [monomial]
    have hm12 : monomial ({1, 2} : Finset (Fin 4)) x = x 1 * x 2 := by simp [monomial]
    have hm13 : monomial ({1, 3} : Finset (Fin 4)) x = x 1 * x 3 := by simp [monomial]
    have hm0 : monomial ({0} : Finset (Fin 4)) x = x 0 := by simp [monomial]
    have hm1 : monomial ({1} : Finset (Fin 4)) x = x 1 := by simp [monomial]
    have hm2 : monomial ({2} : Finset (Fin 4)) x = x 2 := by simp [monomial]
    have hm3 : monomial ({3} : Finset (Fin 4)) x = x 3 := by simp [monomial]
    have hmE : monomial (∅ : Finset (Fin 4)) x = 1 := by simp [monomial]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm4, hm012, hm013, hm023, hm123,
      hm01, hm23, hm02, hm03, hm12, hm13, hm0, hm1, hm2, hm3, hmE, mul_one]
  -- Extract the 5 degree-3/4 equations from `huv : u * v ∈ polySubspace 4 2`!
  have h4 : q01 + q23 = 0 := by
    have h := huv {0, 1, 2, 3} (by decide)
    rw [huv_eq] at h
    simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial] at h
    simpa [show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show ({3} : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide,
      show (∅ : Finset (Fin 4)) ≠ {0, 1, 2, 3} by decide] using h
  have h3a : q02 + q12 + l2 = 0 := by
    have h := huv {0, 1, 2} (by decide)
    rw [huv_eq] at h
    simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial] at h
    simpa [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({2} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show (∅ : Finset (Fin 4)) ≠ {0, 1, 2} by decide] using h
  have h3b : q03 + q13 + l3 = 0 := by
    have h := huv {0, 1, 3} (by decide)
    rw [huv_eq] at h
    simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial] at h
    simpa [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show ({3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
      show (∅ : Finset (Fin 4)) ≠ {0, 1, 3} by decide] using h
  have h3c : q02 + q03 + l0 = 0 := by
    have h := huv {0, 2, 3} (by decide)
    rw [huv_eq] at h
    simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial] at h
    simpa [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show ({3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
      show (∅ : Finset (Fin 4)) ≠ {0, 2, 3} by decide] using h
  have h3d : q12 + q13 + l1 = 0 := by
    have h := huv {1, 2, 3} (by decide)
    rw [huv_eq] at h
    simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial] at h
    simpa [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({0} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show ({3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
      show (∅ : Finset (Fin 4)) ≠ {1, 2, 3} by decide] using h
  -- Deduce `q23 = q01` and `l0 + l1 = l2 + l3`, hence `anfCoeff (u*v) {0,1} = anfCoeff (u*v) {2,3}`!
  have hq23 : q23 = q01 := (z2_eq_of_add_eq_zero h4).symm
  have hl01_eq_l23 : l0 + l1 = l2 + l3 := by
    have hl0 : l0 = q02 + q03 := (z2_eq_of_add_eq_zero h3c).symm
    have hl1 : l1 = q12 + q13 := (z2_eq_of_add_eq_zero h3d).symm
    have hl2 : l2 = q02 + q12 := (z2_eq_of_add_eq_zero h3a).symm
    have hl3 : l3 = q03 + q13 := (z2_eq_of_add_eq_zero h3b).symm
    rw [hl0, hl1, hl2, hl3]; ring
  -- Pfaffian helper on `Fin 4 → ZMod 2`: if `p01 * p23 + p02 * p13 + p03 * p12 = 0`, then `polarRank f ≤ 2`!
  have hpfaff : ∀ f : Z2Fun 4,
      anfCoeff f {0, 1} * anfCoeff f {2, 3} +
      anfCoeff f {0, 2} * anfCoeff f {1, 3} +
      anfCoeff f {0, 3} * anfCoeff f {1, 2} = 0 →
      polarRank f ≤ 2 := by
    intro f hpf
    -- Show `polarRank f < 4` by exhibiting a nonzero vector in `ker (polarForm f)` when `polarForm f ≠ 0`!
    by_cases hf0 : polarForm f = 0
    · unfold polarRank; rw [hf0, LinearMap.range_zero, finrank_bot]; omega
    · have hex_ker : ∃ w : Fin 4 → ZMod 2, w ≠ 0 ∧ w ∈ LinearMap.ker (polarForm f) := by
        let a := anfCoeff f {0, 1}
        let b := anfCoeff f {0, 2}
        let c' := anfCoeff f {0, 3}
        let d' := anfCoeff f {1, 2}
        let e := anfCoeff f {1, 3}
        let f' := anfCoeff f {2, 3}
        have hpol_eval : ∀ w : Fin 4 → ZMod 2,
            (polarForm f w (Pi.single 0 1) = a * w 1 + b * w 2 + c' * w 3) ∧
            (polarForm f w (Pi.single 1 1) = a * w 0 + d' * w 2 + e * w 3) ∧
            (polarForm f w (Pi.single 2 1) = b * w 0 + d' * w 1 + f' * w 3) ∧
            (polarForm f w (Pi.single 3 1) = c' * w 0 + e * w 1 + f' * w 2) := by
          intro w
          have hw_sum : w = ∑ i : Fin 4, w i • Pi.single i 1 := by
            funext idx; simp [Pi.single_apply]
          have hpair : ∀ (i j : Fin 4), i ≠ j →
              polarForm f (Pi.single i 1) (Pi.single j 1) = anfCoeff f {i, j} :=
            fun i j hij => polarForm_basis f hij
          have h00 : polarForm f (Pi.single 0 1) (Pi.single 0 1) = 0 := polarForm_self f _
          have h11 : polarForm f (Pi.single 1 1) (Pi.single 1 1) = 0 := polarForm_self f _
          have h22 : polarForm f (Pi.single 2 1) (Pi.single 2 1) = 0 := polarForm_self f _
          have h33 : polarForm f (Pi.single 3 1) (Pi.single 3 1) = 0 := polarForm_self f _
          refine ⟨?_, ?_, ?_, ?_⟩
          · conv_lhs => rw [hw_sum]
            rw [Fin.sum_univ_four]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              h00, hpair 1 0 (by decide), hpair 2 0 (by decide), hpair 3 0 (by decide),
              show ({1, 0} : Finset (Fin 4)) = {0, 1} by decide,
              show ({2, 0} : Finset (Fin 4)) = {0, 2} by decide,
              show ({3, 0} : Finset (Fin 4)) = {0, 3} by decide]
            simp only [a, b, c']; ring
          · conv_lhs => rw [hw_sum]
            rw [Fin.sum_univ_four]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              h11, hpair 0 1 (by decide), hpair 2 1 (by decide), hpair 3 1 (by decide),
              show ({2, 1} : Finset (Fin 4)) = {1, 2} by decide,
              show ({3, 1} : Finset (Fin 4)) = {1, 3} by decide]
            simp only [a, d', e]; ring
          · conv_lhs => rw [hw_sum]
            rw [Fin.sum_univ_four]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              h22, hpair 0 2 (by decide), hpair 1 2 (by decide), hpair 3 2 (by decide),
              show ({3, 2} : Finset (Fin 4)) = {2, 3} by decide]
            simp only [b, d', f']; ring
          · conv_lhs => rw [hw_sum]
            rw [Fin.sum_univ_four]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              h33, hpair 0 3 (by decide), hpair 1 3 (by decide), hpair 2 3 (by decide)]
            simp only [c', e, f']; ring
        have hker_of_eq : ∀ w : Fin 4 → ZMod 2,
            a * w 1 + b * w 2 + c' * w 3 = 0 →
            a * w 0 + d' * w 2 + e * w 3 = 0 →
            b * w 0 + d' * w 1 + f' * w 3 = 0 →
            c' * w 0 + e * w 1 + f' * w 2 = 0 →
            w ∈ LinearMap.ker (polarForm f) := by
          intro w h0 h1 h2 h3
          refine LinearMap.ext fun z => ?_
          have hz_sum : z = ∑ j : Fin 4, z j • Pi.single j 1 := by
            funext idx; simp [Pi.single_apply]
          change polarForm f w z = 0
          rw [hz_sum, Fin.sum_univ_four]
          simp only [map_add, map_smul, smul_eq_mul, (hpol_eval w).1, (hpol_eval w).2.1,
            (hpol_eval w).2.2.1, (hpol_eval w).2.2.2, h0, h1, h2, h3, mul_zero, add_zero]
        -- The 4 Pfaffian-adjugate vectors `v0 = ![0, f', e, d']`, `v1 = ![f', 0, c', b]`,
        -- `v2 = ![e, c', 0, a]`, `v3 = ![d', b, a, 0]` all lie in `ker (polarForm f)`!
        have hv0_ker : ![0, f', e, d'] ∈ LinearMap.ker (polarForm f) := by
          apply hker_of_eq <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · simpa [a, b, c', d', e, f'] using hpf
          · have : d' * e + e * d' = d' * e + d' * e := by ring
            rw [mul_zero, zero_add, this, z2_add_self]
          · have : d' * f' + f' * d' = d' * f' + d' * f' := by ring
            rw [mul_zero, zero_add, this, z2_add_self]
          · have : e * f' + f' * e = e * f' + e * f' := by ring
            rw [mul_zero, zero_add, this, z2_add_self]
        have hv1_ker : ![f', 0, c', b] ∈ LinearMap.ker (polarForm f) := by
          apply hker_of_eq <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · have : b * c' + c' * b = b * c' + b * c' := by ring
            rw [mul_zero, zero_add, this, z2_add_self]
          · simpa [a, b, c', d', e, f', mul_comm, add_comm, add_left_comm, add_assoc] using hpf
          · have : b * f' + f' * b = b * f' + b * f' := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
          · have : c' * f' + f' * c' = c' * f' + c' * f' := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
        have hv2_ker : ![e, c', 0, a] ∈ LinearMap.ker (polarForm f) := by
          apply hker_of_eq <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · have : a * c' + c' * a = a * c' + a * c' := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
          · have : a * e + e * a = a * e + a * e := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
          · simpa [a, b, c', d', e, f', mul_comm, add_comm, add_left_comm, add_assoc] using hpf
          · have : c' * e + e * c' = c' * e + c' * e := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
        have hv3_ker : ![d', b, a, 0] ∈ LinearMap.ker (polarForm f) := by
          apply hker_of_eq <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · have : a * b + b * a = a * b + a * b := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
          · have : a * d' + d' * a = a * d' + a * d' := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
          · have : b * d' + d' * b = b * d' + b * d' := by ring
            rw [mul_zero, add_zero, this, z2_add_self]
          · simpa [a, b, c', d', e, f', mul_comm, add_comm, add_left_comm, add_assoc] using hpf
        by_cases ha0 : a ≠ 0
        · exact ⟨![d', b, a, 0], fun h => ha0 (congrFun h 2), hv3_ker⟩
        · by_cases hb0 : b ≠ 0
          · exact ⟨![d', b, a, 0], fun h => hb0 (congrFun h 1), hv3_ker⟩
          · by_cases hc0 : c' ≠ 0
            · exact ⟨![e, c', 0, a], fun h => hc0 (congrFun h 1), hv2_ker⟩
            · by_cases hd0 : d' ≠ 0
              · exact ⟨![d', b, a, 0], fun h => hd0 (congrFun h 0), hv3_ker⟩
              · by_cases he0 : e ≠ 0
                · exact ⟨![e, c', 0, a], fun h => he0 (congrFun h 0), hv2_ker⟩
                · by_cases hf0' : f' ≠ 0
                  · exact ⟨![0, f', e, d'], fun h => hf0' (congrFun h 1), hv0_ker⟩
                  · push Not at ha0 hb0 hc0 hd0 he0 hf0'
                    exfalso; apply hf0
                    refine LinearMap.ext fun w => ?_
                    exact hker_of_eq w (by simp [ha0, hb0, hc0]) (by simp [ha0, hd0, he0])
                      (by simp [hb0, hd0, hf0']) (by simp [hc0, he0, hf0'])
      rcases hex_ker with ⟨w, hw_ne, hw_ker⟩
      have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (polarForm f)) := by
        have hle : Submodule.span (ZMod 2) {w} ≤ LinearMap.ker (polarForm f) :=
          Submodule.span_singleton_le_iff_mem _ _ |>.mpr hw_ker
        have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) = 1 :=
          finrank_span_singleton hw_ne
        have := Submodule.finrank_mono hle
        omega
      have hrk := LinearMap.finrank_range_add_finrank_ker (polarForm f)
      rw [Module.finrank_fin_fun] at hrk
      obtain ⟨r, hr_even⟩ := even_polarRank f
      unfold polarRank at hr_even ⊢
      omega
  -- Compute the Pfaffians of `u * v` and `u * v + u`: they differ by `1`!
  have hu_anf :
      anfCoeff u {0, 1} = 1 ∧ anfCoeff u {2, 3} = 1 ∧
      anfCoeff u {0, 2} = 0 ∧ anfCoeff u {0, 3} = 0 ∧
      anfCoeff u {1, 2} = 0 ∧ anfCoeff u {1, 3} = 0 := by
    have hu_eq : u = (1 : ZMod 2) • monomial ({0, 1} : Finset (Fin 4)) +
        (1 : ZMod 2) • monomial ({2, 3} : Finset (Fin 4)) +
        c • monomial (∅ : Finset (Fin 4)) := by
      funext x; simp [u, monomial]
    rw [hu_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial]
      fin_cases c <;> decide
  let α : ZMod 2 := q01 + l0 + l1 + d0 + c * q01
  have huv_p :
      anfCoeff (u * v) {0, 1} = α ∧ anfCoeff (u * v) {2, 3} = α ∧
      anfCoeff (u * v) {0, 2} = c * q02 ∧ anfCoeff (u * v) {0, 3} = c * q03 ∧
      anfCoeff (u * v) {1, 2} = c * q12 ∧ anfCoeff (u * v) {1, 3} = c * q13 := by
    have extract : ∀ (T : Finset (Fin 4)), anfCoeff (u * v) T =
        (q01 + q23) * (if ({0, 1, 2, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (q02 + q12 + l2) * (if ({0, 1, 2} : Finset (Fin 4)) = T then 1 else 0) +
        (q03 + q13 + l3) * (if ({0, 1, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (q02 + q03 + l0) * (if ({0, 2, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (q12 + q13 + l1) * (if ({1, 2, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (q01 + l0 + l1 + d0 + c * q01) * (if ({0, 1} : Finset (Fin 4)) = T then 1 else 0) +
        (q23 + l2 + l3 + d0 + c * q23) * (if ({2, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (c * q02) * (if ({0, 2} : Finset (Fin 4)) = T then 1 else 0) +
        (c * q03) * (if ({0, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (c * q12) * (if ({1, 2} : Finset (Fin 4)) = T then 1 else 0) +
        (c * q13) * (if ({1, 3} : Finset (Fin 4)) = T then 1 else 0) +
        (c * l0) * (if ({0} : Finset (Fin 4)) = T then 1 else 0) +
        (c * l1) * (if ({1} : Finset (Fin 4)) = T then 1 else 0) +
        (c * l2) * (if ({2} : Finset (Fin 4)) = T then 1 else 0) +
        (c * l3) * (if ({3} : Finset (Fin 4)) = T then 1 else 0) +
        (c * d0) * (if (∅ : Finset (Fin 4)) = T then 1 else 0) := fun T => by
      rw [huv_eq]; simp only [anfCoeff_add, anfCoeff_smul, anfCoeff_monomial]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [extract]; dsimp only [α]
      simp [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({1, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({0} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({1} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({2} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show ({3} : Finset (Fin 4)) ≠ {0, 1} by decide,
        show (∅ : Finset (Fin 4)) ≠ {0, 1} by decide]
    · rw [extract]
      have hsimpl : anfCoeff (u * v) {2, 3} = q23 + l2 + l3 + d0 + c * q23 := by
        rw [extract]
        simp [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0, 1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0, 1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0, 2, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({1, 2, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({0} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({1} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({2} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show ({3} : Finset (Fin 4)) ≠ {2, 3} by decide,
          show (∅ : Finset (Fin 4)) ≠ {2, 3} by decide]
      rw [← extract, hsimpl, hq23]
      calc q01 + l2 + l3 + d0 + c * q01 = q01 + (l2 + l3) + d0 + c * q01 := by ring
        _ = q01 + (l0 + l1) + d0 + c * q01 := by rw [hl01_eq_l23]
        _ = α := by dsimp [α]; ring
    · rw [extract]
      simp [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({1, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({1} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({2} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({3} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show (∅ : Finset (Fin 4)) ≠ {0, 2} by decide]
    · rw [extract]
      simp [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({1, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({1} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show (∅ : Finset (Fin 4)) ≠ {0, 3} by decide]
    · rw [extract]
      simp [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({1, 2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({1, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({1} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({2} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show (∅ : Finset (Fin 4)) ≠ {1, 2} by decide]
    · rw [extract]
      simp [show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({1, 2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({1} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show (∅ : Finset (Fin 4)) ≠ {1, 3} by decide]
  let pf0 : ZMod 2 := α * α + (c * q02) * (c * q13) + (c * q03) * (c * q12)
  rcases z2_eq_zero_or_one pf0 with hpf0 | hpf1
  · left
    apply hpfaff
    rw [huv_p.1, huv_p.2.1, huv_p.2.2.1, huv_p.2.2.2.1, huv_p.2.2.2.2.1, huv_p.2.2.2.2.2]
    exact hpf0
  · right
    apply hpfaff
    simp only [anfCoeff_add, huv_p.1, huv_p.2.1, huv_p.2.2.1, huv_p.2.2.2.1,
      huv_p.2.2.2.2.1, huv_p.2.2.2.2.2, hu_anf.1, hu_anf.2.1, hu_anf.2.2.1,
      hu_anf.2.2.2.1, hu_anf.2.2.2.2.1, hu_anf.2.2.2.2.2, add_zero]
    have hsq : (α + 1) * (α + 1) = α * α + 1 := by
      have h2 := z2_add_self α
      calc (α + 1) * (α + 1) = α * α + (α + α) + 1 := by ring
        _ = α * α + 1 := by rw [h2, add_zero]
    rw [hsq]
    calc α * α + 1 + c * q02 * (c * q13) + c * q03 * (c * q12)
        = pf0 + 1 := by dsimp [pf0]; ring
      _ = 1 + 1 := by rw [hpf1]
      _ = 0 := by decide

/-- Helper: descending `K`-invariant functions to `Fin k → ZMod 2` where `k = d - finrank K`. -/
private theorem polarRank_le_of_ker_invariant {d : ℕ} {f : Z2Fun d}
    (hf : f ∈ polySubspace d 2) (K : Submodule (ZMod 2) (Fin d → ZMod 2))
    (hinv : ∀ w ∈ K, dDeriv w f = 0) :
    polarRank f ≤ d - Module.finrank (ZMod 2) K := by
  have hle : K ≤ LinearMap.ker (polarForm f) := by
    intro w hw
    refine LinearMap.ext fun y => ?_
    change polarForm f w y = 0
    rw [polarForm_eq_polarVal hf]
    have h1 := congrFun (hinv w hw) y
    have h2 := congrFun (hinv w hw) 0
    unfold dDeriv at h1 h2
    unfold polarVal
    rw [add_comm w y]
    calc f (y + w) + f w + f y + f 0 = (f (y + w) + f y) + (f (0 + w) + f 0) := by rw [zero_add]; ring
      _ = 0 + 0 := by rw [h1, h2]; rfl
      _ = 0 := by simp
  have hrk := LinearMap.finrank_range_add_finrank_ker (polarForm f)
  rw [Module.finrank_fin_fun] at hrk
  have hmono := Submodule.finrank_mono hle
  unfold polarRank
  omega

/-- Helper: Case 2 of `sharp_quad_prod_rigidity` (`u` affine, `v` quadratic). -/
theorem sharp_quad_prod_rigidity_affine_left {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ affineSubspace d) (_hv : v ∈ polySubspace d 2)
    (huv : u * v ∈ polySubspace d 2) :
    polarRank (u * v) ≤ 2 ∨ polarRank (u * v + v) ≤ 2 := by
  rcases (mem_affineSubspace_iff u).mp hu with ⟨c, w, rfl⟩
  by_cases hw : w = 0
  · subst hw
    rcases z2_eq_zero_or_one c with rfl | rfl
    · left
      have h0 : (fun x : Fin d → ZMod 2 => (0 : ZMod 2) + ∑ i : Fin d, (0 : Fin d → ZMod 2) i * x i) * v = 0 := by
        funext x; simp
      rw [h0]; exact (polarRank_eq_zero_of_affine (affineSubspace d).zero_mem).le.trans (by omega)
    · right
      have h1 : (fun x : Fin d → ZMod 2 => (1 : ZMod 2) + ∑ i : Fin d, (0 : Fin d → ZMod 2) i * x i) * v + v = 0 := by
        funext x; simp [z2_add_self]
      rw [h1]; exact (polarRank_eq_zero_of_affine (affineSubspace d).zero_mem).le.trans (by omega)
  · left
    -- `u` is non-constant affine, so `{x | u x = 0}` is a non-empty affine hyperplane (codim `1`)!
    have hex : ∃ x₀ : Fin d → ZMod 2, (c + ∑ i : Fin d, w i * x₀ i) = 0 := by
      have hex_i : ∃ i : Fin d, w i = 1 := by
        by_contra hall; push Not at hall
        apply hw; funext i
        rcases z2_eq_zero_or_one (w i) with h0 | h1
        · exact h0
        · exact absurd h1 (hall i)
      rcases hex_i with ⟨i₀, hi₀⟩
      refine ⟨c • Pi.single i₀ 1, ?_⟩
      have hsum : (∑ i : Fin d, w i * (c • Pi.single i₀ (1 : ZMod 2) : Fin d → ZMod 2) i) = c := by
        simp [Pi.single_apply, hi₀]
      rw [hsum, z2_add_self]
    obtain ⟨d', c', L, t, hdim, hcod, hLinj, hzero⟩ :=
      exists_lagrangian_affine_zero (polySubspace_mono (by omega) hu) hex
    have hcod1 : c' ≤ 1 := by
      have hrk0 : polarRank (fun x : Fin d → ZMod 2 => c + ∑ i, w i * x i) = 0 :=
        polarRank_eq_zero_of_affine hu
      omega
    have hcomp0 : (fun x : Fin d' → ZMod 2 =>
        ((fun y : Fin d → ZMod 2 => c + ∑ i, w i * y i) * v) (L x + t)) = 0 := by
      funext x; simp only [Pi.mul_apply, hzero x, zero_mul, Pi.zero_apply]
    have hrk_comp : polarRank (fun x : Fin d' → ZMod 2 =>
        ((fun y : Fin d → ZMod 2 => c + ∑ i, w i * y i) * v) (L x + t)) = 0 := by
      rw [hcomp0]; exact polarRank_eq_zero_of_affine (affineSubspace d').zero_mem
    have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := c') huv L t hLinj (by omega)
    omega

/-- **Theorem 55.1 (`sharp_quad_prod_rigidity`):**
For EVERY `d : ℕ` and EVERY `u, v ∈ polySubspace d 2`, if `u * v ∈ polySubspace d 2`, then
there exists `δ ∈ ({0, u, v} : Set (Z2Fun d))` such that `polarRank (u * v + δ) ≤ 2`!
(100% purely symbolic proof for all `d : ℕ`, zero brute-force enumeration!) -/
theorem sharp_quad_prod_rigidity {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ polySubspace d 2) (hv : v ∈ polySubspace d 2)
    (huv : u * v ∈ polySubspace d 2) :
    ∃ δ : Z2Fun d, (δ = 0 ∨ δ = u ∨ δ = v) ∧ polarRank (u * v + δ) ≤ 2 := by
  -- Helper for the equal-polar-form subcase (`polarForm u = polarForm v`)!
  have heq_pol : polarForm u = polarForm v →
      ∃ δ : Z2Fun d, (δ = 0 ∨ δ = u ∨ δ = v) ∧ polarRank (u * v + δ) ≤ 2 := by
    intro hpol
    have hdiff_aff : u + v ∈ affineSubspace d := by
      rw [← polarForm_eq_zero_iff_mem_affine ((polySubspace d 2).add_mem hu hv),
        polarForm_add, hpol]
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      exact z2_add_self _
    have h1_aff : (fun _ : Fin d → ZMod 2 => (1 : ZMod 2)) + (u + v) ∈ affineSubspace d :=
      (affineSubspace d).add_mem (const_mem_affineSubspace 1) hdiff_aff
    have hprod_eq : u * v = ((fun _ => 1) + (u + v)) * u := by
      funext x
      simp only [Pi.mul_apply, Pi.add_apply]
      have hsq := z2_mul_self (u x)
      have h2 := z2_add_self (u x)
      calc u x * v x = (u x + u x) + v x * u x := by rw [h2, zero_add]; ring
        _ = u x + u x * u x + v x * u x := by rw [hsq]
        _ = (1 + (u x + v x)) * u x := by ring
    have huv' : ((fun _ => 1) + (u + v)) * u ∈ polySubspace d 2 := by rwa [← hprod_eq]
    rcases sharp_quad_prod_rigidity_affine_left h1_aff hu huv' with h0 | h1
    · exact ⟨0, Or.inl rfl, by simpa [hprod_eq] using h0⟩
    · exact ⟨u, Or.inr (Or.inl rfl), by simpa [hprod_eq] using h1⟩
  -- Helper when `polarRank u = 4`, `polarRank v ∈ {2, 4}`, `polarForm u ≠ polarForm v`!
  have hcase5 : ∀ {a b : Z2Fun d}, a ∈ polySubspace d 2 → b ∈ polySubspace d 2 →
      a * b ∈ polySubspace d 2 → polarRank a = 4 → polarRank b ≠ 0 → polarForm a ≠ polarForm b →
      ∃ δ : Z2Fun d, (δ = 0 ∨ δ = a) ∧ polarRank (a * b + δ) ≤ 2 := by
    intro a b ha hb hab hrka hrkb hne
    have hw : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm b) (polarForm a) x₁ x₂ x₃ x₄ = 0 :=
      fun x₁ x₂ x₃ x₄ => wedge22_eq_zero_of_mul_mem_poly3 hb ha
        (by rw [mul_comm]; exact polySubspace_mono (by omega) hab) x₁ x₂ x₃ x₄
    have hker_le : LinearMap.ker (polarForm a) ≤ LinearMap.ker (polarForm b) :=
      lemma_E1_rank_eq_four hrka hw
    have ha0 : polarForm a ≠ 0 := by
      intro h; unfold polarRank at hrka; rw [h, LinearMap.range_zero, finrank_bot] at hrka; omega
    have hb0 : polarForm b ≠ 0 := by
      intro h; apply hrkb; unfold polarRank; rw [h, LinearMap.range_zero, finrank_bot]
    have hinv : ∀ w ∈ LinearMap.ker (polarForm a), dDeriv w a = 0 ∧ dDeriv w b = 0 :=
      fun w hw => quad_prod_ker_invariant ha hb hab ha0 hb0 hne hw (hker_le hw)
    -- Put `a` in symplectic normal form `a (E x) = x₀ x₁ + x₂ x₃ + aff x`!
    obtain ⟨r, hr, E, aff, hrkE, haff, haE⟩ := exists_quadratic_normal_form ha
    have hr2 : r = 2 := by omega
    subst hr2
    rcases (mem_affineSubspace_iff aff).mp haff with ⟨c0, w0, haff_eq⟩
    -- Notice: for EVERY `k ≥ 4`, `E (Pi.single k 1) ∈ ker (polarForm a)`!
    have hker_tail : ∀ k : Fin d, 4 ≤ k.val → E (Pi.single k 1) ∈ LinearMap.ker (polarForm a) := by
      intro k hk
      refine LinearMap.ext fun z => ?_
      change polarForm a (E (Pi.single k 1)) z = 0
      rw [← E.apply_symm_apply z]
      have hcomp := polarForm_comp_affine ha E.toLinearMap 0 (Pi.single k 1) (E.symm z)
      have haE_pol : polarForm (fun x => a (E x)) (Pi.single k 1) (E.symm z) = 0 := by
        have hq : (fun x => a (E x)) =
            (fun x : Fin d → ZMod 2 => x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨2, by omega⟩ * x ⟨3, by omega⟩) + aff := by
          funext x; rw [haE x, Fin.sum_univ_two]; rfl
        rw [hq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff,
          add_zero]
        have hq_mem : (fun x : Fin d → ZMod 2 =>
            x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨2, by omega⟩ * x ⟨3, by omega⟩) ∈ polySubspace d 2 :=
          (polySubspace d 2).add_mem
            (mul_mem_polySubspace (coord_mem_affineSubspace _) (coord_mem_affineSubspace _))
            (mul_mem_polySubspace (coord_mem_affineSubspace _) (coord_mem_affineSubspace _))
        rw [polarForm_eq_polarVal hq_mem]
        unfold polarVal
        have hk0 : (⟨0, by omega⟩ : Fin d) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hk1 : (⟨1, by omega⟩ : Fin d) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hk2 : (⟨2, by omega⟩ : Fin d) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hk3 : (⟨3, by omega⟩ : Fin d) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1,
          Pi.single_eq_of_ne hk2, Pi.single_eq_of_ne hk3, zero_add, mul_zero, add_zero]
        exact z2_add_self _
      have hcomp' : polarForm (fun x => a (E x)) (Pi.single k 1) (E.symm z) =
          polarForm a (E (Pi.single k 1)) (E (E.symm z)) := by simpa using hcomp
      exact hcomp'.symm.trans haE_pol
    -- Translation `t₀ := (w0 1, w0 0, w0 3, w0 2, 0, ..., 0)` kills the 4 linear terms of `a ∘ E`!
    let t₀ : Fin d → ZMod 2 := fun i =>
      if i.val = 0 then w0 ⟨1, by omega⟩
      else if i.val = 1 then w0 ⟨0, by omega⟩
      else if i.val = 2 then w0 ⟨3, by omega⟩
      else if i.val = 3 then w0 ⟨2, by omega⟩
      else 0
    -- Embed `Fin 4 → ZMod 2` into the first 4 coordinates of `Fin d → ZMod 2` via `ι` and project via `π`!
    let ι : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun z i => if hi : i.val < 4 then z ⟨i.val, hi⟩ else 0
        map_add' := fun z₁ z₂ => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun s z => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    let π : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      { toFun := fun x i => x ⟨i.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htail_inv : ∀ (f : Z2Fun d), (∀ k : Fin d, 4 ≤ k.val → dDeriv (E (Pi.single k 1)) f = 0) →
        ∀ x : Fin d → ZMod 2, f (E (x + t₀)) = f (E (ι (π x) + t₀)) := by
      intro f hf_inv x
      -- `x - ι (π x) = ∑_{k ≥ 4} x k • Pi.single k 1`!
      have hdiff : ∀ (s : Finset (Fin d)), (∀ k ∈ s, 4 ≤ k.val) →
          ∀ y : Fin d → ZMod 2, f (E (y + ∑ k ∈ s, x k • Pi.single k 1)) = f (E y) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => intro y; simp
        | @insert k s hk ih =>
            intro y
            rw [Finset.sum_insert hk]
            have hstep : f (E (y + (x k • Pi.single k 1 + ∑ j ∈ s, x j • Pi.single j 1))) =
                f (E ((y + ∑ j ∈ s, x j • Pi.single j 1) + x k • Pi.single k 1)) := by
              congr 2; abel
            rw [hstep]
            have hxk : f (E ((y + ∑ j ∈ s, x j • Pi.single j 1) + x k • Pi.single k 1)) =
                f (E (y + ∑ j ∈ s, x j • Pi.single j 1)) := by
              rcases z2_eq_zero_or_one (x k) with h0 | h1
              · simp [h0]
              · rw [h1, one_smul, map_add]
                have hd0 := congrFun (hf_inv k (hs k (Finset.mem_insert_self k s)))
                  (E (y + ∑ j ∈ s, x j • Pi.single j 1))
                unfold dDeriv at hd0
                exact z2_eq_of_add_eq_zero hd0
            rw [hxk]
            exact ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) y
      have hxeq : x + t₀ = (ι (π x) + t₀) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => 4 ≤ k.val), x k • Pi.single k 1 := by
        funext i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ι, π,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i.val < 4
        · simp only [hi, ↓reduceDIte]
          have h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin d => 4 ≤ k.val),
              x k * if i = k then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hge : 4 ≤ k.val := (Finset.mem_filter.mp hk).2
            have hne : i ≠ k := fun h => by subst h; omega
            simp [hne]
          rw [h0, add_zero]
        · simp only [hi, ↓reduceDIte, zero_add]
          have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin d => 4 ≤ k.val),
              x k * (if i = k then (1 : ZMod 2) else 0) = if k = i then x i else 0 := fun k _ => by
            by_cases hki : k = i
            · subst hki; simp
            · have hne : i ≠ k := Ne.symm hki; simp [hki, hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          have himem : i ∈ Finset.univ.filter (fun k : Fin d => 4 ≤ k.val) := by simp; omega
          simp only [himem, ↓reduceIte]; ring
      rw [hxeq]
      exact hdiff _ (fun k hk => (Finset.mem_filter.mp hk).2) (ι (π x) + t₀)
    -- Define the 4-variable restrictions `a4, b4 : Z2Fun 4`!
    let a4 : Z2Fun 4 := fun z => a (E (ι z) + E t₀)
    let b4 : Z2Fun 4 := fun z => b (E (ι z) + E t₀)
    have hb4_mem : b4 ∈ polySubspace 4 2 := comp_affine_mem_polySubspace hb (E.toLinearMap.comp ι) (E t₀)
    have hab4_mem : a4 * b4 ∈ polySubspace 4 2 :=
      comp_affine_mem_polySubspace hab (E.toLinearMap.comp ι) (E t₀)
    -- Show `w0 k = 0` for `4 ≤ k.val` (from `a`-invariance)!
    have hw0_tail : ∀ k : Fin d, 4 ≤ k.val → w0 k = 0 := by
      intro k hk
      have hd0 := congrFun (hinv _ (hker_tail k hk)).1 (E 0)
      unfold dDeriv at hd0
      rw [← map_add, zero_add] at hd0
      rw [haE (Pi.single k 1), haE 0, haff_eq] at hd0
      have hq0 : (∑ p : Fin 2, (Pi.single k (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * p.val, by omega⟩ *
          (Pi.single k (1 : ZMod 2) : Fin d → ZMod 2) ⟨2 * p.val + 1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hne : (⟨2 * p.val, by omega⟩ : Fin d) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne, zero_mul]
      have hsumk : (∑ i : Fin d, w0 i * (Pi.single k (1 : ZMod 2) : Fin d → ZMod 2) i) = w0 k := by
        simp [Pi.single_apply]
      dsimp only at hd0
      rw [hq0, hsumk] at hd0
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero] at hd0
      have : (c0 + w0 k) + c0 = w0 k := by
        calc (c0 + w0 k) + c0 = (c0 + c0) + w0 k := by ring
          _ = w0 k := by rw [z2_add_self, zero_add]
      rwa [this] at hd0
    -- Compute `a4 z = z 0 * z 1 + z 2 * z 3 + c_eff`!
    let c_eff : ZMod 2 :=
      w0 ⟨1, by omega⟩ * w0 ⟨0, by omega⟩ + w0 ⟨3, by omega⟩ * w0 ⟨2, by omega⟩ + c0
    have ha4_eq : a4 = fun z : Fin 4 → ZMod 2 => z 0 * z 1 + z 2 * z 3 + c_eff := by
      funext z
      change a (E (ι z) + E t₀) = _
      rw [← map_add, haE (ι z + t₀), Fin.sum_univ_two, haff_eq]
      dsimp only
      have hlin : (∑ i : Fin d, w0 i * (ι z + t₀) i) =
          w0 ⟨0, by omega⟩ * (z 0 + w0 ⟨1, by omega⟩) +
          w0 ⟨1, by omega⟩ * (z 1 + w0 ⟨0, by omega⟩) +
          w0 ⟨2, by omega⟩ * (z 2 + w0 ⟨3, by omega⟩) +
          w0 ⟨3, by omega⟩ * (z 3 + w0 ⟨2, by omega⟩) := by
        have hsplit : (∑ i : Fin d, w0 i * (ι z + t₀) i) =
            ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin d)),
              w0 i * (ι z + t₀) i := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
          have hge : 4 ≤ i.val := by
            by_contra hlt
            apply hni
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            rcases this with h | h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
          rw [hw0_tail i hge, zero_mul]
        rw [hsplit]
        have hne01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne03 : (⟨0, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne13 : (⟨1, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne23 : (⟨2, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
            Finset.sum_insert (by simp [hne12, hne13]),
            Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
        simp only [Pi.add_apply, ι, t₀, LinearMap.coe_mk, AddHom.coe_mk,
          show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega,
          show (2 : ℕ) < 4 by omega, show (3 : ℕ) < 4 by omega, ↓reduceDIte, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
        simp only [add_assoc]
        rfl
      rw [hlin]
      simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, zero_add, Pi.add_apply,
        ι, t₀, LinearMap.coe_mk, AddHom.coe_mk, show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega,
        show (2 : ℕ) < 4 by omega, show (3 : ℕ) < 4 by omega, ↓reduceDIte, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
      have h2 := z2_add_self
      dsimp only [c_eff]
      calc (z 0 + w0 ⟨1, by omega⟩) * (z 1 + w0 ⟨0, by omega⟩) +
            (z 2 + w0 ⟨3, by omega⟩) * (z 3 + w0 ⟨2, by omega⟩) +
            (c0 + (w0 ⟨0, by omega⟩ * (z 0 + w0 ⟨1, by omega⟩) +
              w0 ⟨1, by omega⟩ * (z 1 + w0 ⟨0, by omega⟩) +
              w0 ⟨2, by omega⟩ * (z 2 + w0 ⟨3, by omega⟩) +
              w0 ⟨3, by omega⟩ * (z 3 + w0 ⟨2, by omega⟩)))
          = z 0 * z 1 + z 2 * z 3 + (w0 ⟨1, by omega⟩ * w0 ⟨0, by omega⟩ +
              w0 ⟨3, by omega⟩ * w0 ⟨2, by omega⟩ + c0) +
            (w0 ⟨0, by omega⟩ * z 0 + w0 ⟨0, by omega⟩ * z 0) +
            (w0 ⟨1, by omega⟩ * z 1 + w0 ⟨1, by omega⟩ * z 1) +
            (w0 ⟨2, by omega⟩ * z 2 + w0 ⟨2, by omega⟩ * z 2) +
            (w0 ⟨3, by omega⟩ * z 3 + w0 ⟨3, by omega⟩ * z 3) +
            (w0 ⟨0, by omega⟩ * w0 ⟨1, by omega⟩ + w0 ⟨0, by omega⟩ * w0 ⟨1, by omega⟩) +
            (w0 ⟨2, by omega⟩ * w0 ⟨3, by omega⟩ + w0 ⟨2, by omega⟩ * w0 ⟨3, by omega⟩) := by ring
        _ = z 0 * z 1 + z 2 * z 3 + (w0 ⟨1, by omega⟩ * w0 ⟨0, by omega⟩ +
              w0 ⟨3, by omega⟩ * w0 ⟨2, by omega⟩ + c0) := by simp only [h2, add_zero]
    -- Apply our symbolic Pfaffian theorem on `Fin 4 → ZMod 2` without unfolding `a4`!
    have h4 : polarRank (a4 * b4) ≤ 2 ∨ polarRank (a4 * b4 + a4) ≤ 2 := by
      have hab4_canon : (fun z : Fin 4 → ZMod 2 => z 0 * z 1 + z 2 * z 3 + c_eff) * b4 ∈ polySubspace 4 2 :=
        ha4_eq ▸ hab4_mem
      have h4_canon := sharp_quad_prod_rigidity_fin4_canonical c_eff hb4_mem hab4_canon
      simpa [← ha4_eq] using h4_canon
    -- Lift the rank bound back from `Fin 4 → ZMod 2` to `Fin d → ZMod 2` via `π`!
    have hlift : ∀ (f : Z2Fun d) (f4 : Z2Fun 4), f ∈ polySubspace d 2 → f4 ∈ polySubspace 4 2 →
        (∀ x : Fin d → ZMod 2, f (E x + E t₀) = f4 (π x)) →
        polarRank f ≤ polarRank f4 := by
      intro f f4 hf hf4 hrel
      rw [← polarRank_comp_affineEquiv hf E (E t₀)]
      have heq : (fun x => f (E x + E t₀)) = (fun x => f4 (π x + 0)) := by
        funext x; simpa using hrel x
      rw [heq]
      exact polarRank_comp_affine_le hf4 π 0
    have ha_rel : ∀ x : Fin d → ZMod 2, a (E x + E t₀) = a4 (π x) := fun x => by
      rw [← map_add, htail_inv a (fun k hk => (hinv _ (hker_tail k hk)).1) x, map_add]
    have hb_rel : ∀ x : Fin d → ZMod 2, b (E x + E t₀) = b4 (π x) := fun x => by
      rw [← map_add, htail_inv b (fun k hk => (hinv _ (hker_tail k hk)).2) x, map_add]
    have ha4_mem : a4 ∈ polySubspace 4 2 := comp_affine_mem_polySubspace ha (E.toLinearMap.comp ι) (E t₀)
    rcases h4 with h0 | h1
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [add_zero]
      exact (hlift (a * b) (a4 * b4) hab hab4_mem
        (fun x => by simp only [Pi.mul_apply, ha_rel x, hb_rel x])).trans h0
    · refine ⟨a, Or.inr rfl, ?_⟩
      exact (hlift (a * b + a) (a4 * b4 + a4)
        ((polySubspace d 2).add_mem hab ha) ((polySubspace 4 2).add_mem hab4_mem ha4_mem)
        (fun x => by simp only [Pi.add_apply, Pi.mul_apply, ha_rel x, hb_rel x])).trans h1
  -- Main case split on `(polarRank u, polarRank v)`!
  obtain ⟨ru, hru⟩ := even_polarRank u
  obtain ⟨rv, hrv⟩ := even_polarRank v
  by_cases hu0 : polarRank u = 0
  · have hu_aff : u ∈ affineSubspace d := by
      rw [← polarForm_eq_zero_iff_mem_affine hu]
      unfold polarRank at hu0
      have hbot : LinearMap.range (polarForm u) = ⊥ := Submodule.finrank_eq_zero.mp hu0
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      have : polarForm u a ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ LinearMap.mem_range_self _ a
      rw [Submodule.mem_bot] at this; rw [this]; rfl
    rcases sharp_quad_prod_rigidity_affine_left hu_aff hv huv with h0 | h1
    · exact ⟨0, Or.inl rfl, by simpa using h0⟩
    · exact ⟨v, Or.inr (Or.inr rfl), h1⟩
  · by_cases hv0 : polarRank v = 0
    · have hv_aff : v ∈ affineSubspace d := by
        rw [← polarForm_eq_zero_iff_mem_affine hv]
        unfold polarRank at hv0
        have hbot : LinearMap.range (polarForm v) = ⊥ := Submodule.finrank_eq_zero.mp hv0
        refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
        have : polarForm v a ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ LinearMap.mem_range_self _ a
        rw [Submodule.mem_bot] at this; rw [this]; rfl
      have hvu : v * u ∈ polySubspace d 2 := by rwa [mul_comm]
      rcases sharp_quad_prod_rigidity_affine_left hv_aff hu hvu with h0 | h1
      · exact ⟨0, Or.inl rfl, by simpa [mul_comm] using h0⟩
      · exact ⟨u, Or.inr (Or.inl rfl), by simpa [mul_comm] using h1⟩
    · by_cases hpol_eq : polarForm u = polarForm v
      · exact heq_pol hpol_eq
      · -- Both `polarRank u ≥ 2` and `polarRank v ≥ 2`, and `polarForm u ≠ polarForm v`!
        have hw_uv : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm u) (polarForm v) x₁ x₂ x₃ x₄ = 0 :=
          fun x₁ x₂ x₃ x₄ => wedge22_eq_zero_of_mul_mem_poly3 hu hv (polySubspace_mono (by omega) huv) x₁ x₂ x₃ x₄
        have hw_vu : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm v) (polarForm u) x₁ x₂ x₃ x₄ = 0 :=
          fun x₁ x₂ x₃ x₄ => wedge22_eq_zero_of_mul_mem_poly3 hv hu
            (by rw [mul_comm]; exact polySubspace_mono (by omega) huv) x₁ x₂ x₃ x₄
        by_cases hu6 : 6 ≤ polarRank u
        · rcases lemma_E1_rank_ge_six hu6 hw_vu with h0 | heq
          · exfalso; apply hv0; unfold polarRank; rw [h0]; simp
          · exact absurd heq.symm hpol_eq
        · by_cases hv6 : 6 ≤ polarRank v
          · rcases lemma_E1_rank_ge_six hv6 hw_uv with h0 | heq
            · exfalso; apply hu0; unfold polarRank; rw [h0]; simp
            · exact absurd heq hpol_eq
          · by_cases hu4 : polarRank u = 4
            · rcases hcase5 hu hv huv hu4 hv0 hpol_eq with ⟨δ, hδ, hrk⟩
              exact ⟨δ, by rcases hδ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl), hrk⟩
            · by_cases hv4 : polarRank v = 4
              · have hvu : v * u ∈ polySubspace d 2 := by rwa [mul_comm]
                rcases hcase5 hv hu hvu hv4 hu0 (Ne.symm hpol_eq) with ⟨δ, hδ, hrk⟩
                exact ⟨δ, by rcases hδ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl),
                  by simpa [mul_comm] using hrk⟩
              · -- Case 4: `polarRank u = 2`, `polarRank v = 2`, `polarForm u ≠ polarForm v`!
                have hu2 : polarRank u = 2 := by omega
                have hv2 : polarRank v = 2 := by omega
                -- Show `codim (ker u ⊓ ker v) ≤ 3`, so `polarRank (u * v) ≤ 3`, hence `≤ 2` (even)!
                set K := LinearMap.ker (polarForm u) ⊓ LinearMap.ker (polarForm v)
                have hinv : ∀ w ∈ K, dDeriv w (u * v) = 0 := by
                  intro w hw
                  have ha0 : polarForm u ≠ 0 := fun h => hu0 (by unfold polarRank; rw [h, LinearMap.range_zero, finrank_bot])
                  have hb0 : polarForm v ≠ 0 := fun h => hv0 (by unfold polarRank; rw [h, LinearMap.range_zero, finrank_bot])
                  have ⟨hdu, hdv⟩ := quad_prod_ker_invariant hu hv huv ha0 hb0 hpol_eq hw.1 hw.2
                  rw [dDeriv_leibniz, hdu, hdv]; simp
                have hcod_K : d - Module.finrank (ZMod 2) K ≤ 3 := by
                  -- Suppose `d - finrank K = 4`: then `ker u ⊔ ker v = ⊤`!
                  have hku_raw := LinearMap.finrank_range_add_finrank_ker (polarForm u)
                  rw [Module.finrank_fin_fun] at hku_raw
                  have hkv_raw := LinearMap.finrank_range_add_finrank_ker (polarForm v)
                  rw [Module.finrank_fin_fun] at hkv_raw
                  unfold polarRank at hu2 hv2
                  have hd2 : 2 ≤ d := by omega
                  have hku : Module.finrank (ZMod 2) (LinearMap.ker (polarForm u)) = d - 2 := by omega
                  have hkv : Module.finrank (ZMod 2) (LinearMap.ker (polarForm v)) = d - 2 := by omega
                  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
                    (LinearMap.ker (polarForm u)) (LinearMap.ker (polarForm v))
                  change Module.finrank (ZMod 2) ↥(LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v)) +
                    Module.finrank (ZMod 2) K =
                    Module.finrank (ZMod 2) (LinearMap.ker (polarForm u)) +
                    Module.finrank (ZMod 2) (LinearMap.ker (polarForm v)) at hsum
                  have htop_le : Module.finrank (ZMod 2)
                      ↥(LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v)) ≤ d := by
                    calc _ ≤ Module.finrank (ZMod 2) (Fin d → ZMod 2) := Submodule.finrank_le _
                      _ = d := by simp
                  by_contra hgt
                  -- Then `finrank (ker u ⊔ ker v) = d`, i.e., `ker u ⊔ ker v = ⊤`!
                  have hsup_top : LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v) = ⊤ := by
                    apply Submodule.eq_top_of_finrank_eq
                    rw [Module.finrank_fin_fun]; omega
                  -- Pick `x₁, x₂ ∈ ker (polarForm v)` with `polarForm u x₁ x₂ = 1`, and
                  -- `x₃, x₄ ∈ ker (polarForm u)` with `polarForm v x₃ x₄ = 1`!
                  have hex_u : ∃ x₁ ∈ LinearMap.ker (polarForm v), ∃ x₂ ∈ LinearMap.ker (polarForm v),
                      polarForm u x₁ x₂ = 1 := by
                    by_contra hno
                    push Not at hno
                    have hu_zero : polarForm u = 0 := by
                      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
                      have ha_mem : a ∈ LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v) := by
                        rw [hsup_top]; trivial
                      have hb_mem : b ∈ LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v) := by
                        rw [hsup_top]; trivial
                      rcases Submodule.mem_sup.mp ha_mem with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
                      rcases Submodule.mem_sup.mp hb_mem with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
                      have h11 : polarForm u a₁ b₁ = 0 := by rw [ha₁]; simp
                      have h12 : polarForm u a₁ b₂ = 0 := by rw [ha₁]; simp
                      have h21 : polarForm u a₂ b₁ = 0 := by rw [polarForm_symm, hb₁]; simp
                      have h22 : polarForm u a₂ b₂ = 0 := by
                        rcases z2_eq_zero_or_one (polarForm u a₂ b₂) with h0 | h1'
                        · exact h0
                        · exact absurd h1' (hno a₂ ha₂ b₂ hb₂)
                      change polarForm u (a₁ + a₂) (b₁ + b₂) = 0
                      simp only [map_add, LinearMap.add_apply, h11, h12, h21, h22, add_zero]
                    rw [hu_zero, LinearMap.range_zero, finrank_bot] at hu2; omega
                  have hex_v : ∃ x₃ ∈ LinearMap.ker (polarForm u), ∃ x₄ ∈ LinearMap.ker (polarForm u),
                      polarForm v x₃ x₄ = 1 := by
                    by_contra hno
                    push Not at hno
                    have hv_zero : polarForm v = 0 := by
                      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
                      have ha_mem : a ∈ LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v) := by
                        rw [hsup_top]; trivial
                      have hb_mem : b ∈ LinearMap.ker (polarForm u) ⊔ LinearMap.ker (polarForm v) := by
                        rw [hsup_top]; trivial
                      rcases Submodule.mem_sup.mp ha_mem with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
                      rcases Submodule.mem_sup.mp hb_mem with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
                      have h11 : polarForm v a₁ b₁ = 0 := by
                        rcases z2_eq_zero_or_one (polarForm v a₁ b₁) with h0 | h1'
                        · exact h0
                        · exact absurd h1' (hno a₁ ha₁ b₁ hb₁)
                      have h12 : polarForm v a₁ b₂ = 0 := by rw [polarForm_symm, hb₂]; simp
                      have h21 : polarForm v a₂ b₁ = 0 := by rw [ha₂]; simp
                      have h22 : polarForm v a₂ b₂ = 0 := by rw [ha₂]; simp
                      change polarForm v (a₁ + a₂) (b₁ + b₂) = 0
                      simp only [map_add, LinearMap.add_apply, h11, h12, h21, h22, add_zero]
                    rw [hv_zero, LinearMap.range_zero, finrank_bot] at hv2; omega
                  rcases hex_u with ⟨x₁, hx₁, x₂, hx₂, hu12⟩
                  rcases hex_v with ⟨x₃, hx₃, x₄, hx₄, hv34⟩
                  have h := hw_uv x₁ x₂ x₃ x₄
                  unfold wedge22 at h
                  have hz1 : polarForm u x₃ x₄ = 0 := by rw [hx₃]; simp
                  have hz2 : polarForm u x₁ x₃ = 0 := by rw [polarForm_symm, hx₃]; simp
                  have hz3 : polarForm u x₂ x₄ = 0 := by rw [polarForm_symm, hx₄]; simp
                  have hz4 : polarForm u x₁ x₄ = 0 := by rw [polarForm_symm, hx₄]; simp
                  have hz5 : polarForm u x₂ x₃ = 0 := by rw [polarForm_symm, hx₃]; simp
                  rw [hu12, hv34, hz1, hz2, hz3, hz4, hz5] at h
                  simp at h
                have hrk_le3 : polarRank (u * v) ≤ 3 :=
                  (polarRank_le_of_ker_invariant huv K hinv).trans hcod_K
                obtain ⟨r, hr_even⟩ := even_polarRank (u * v)
                refine ⟨0, Or.inl rfl, ?_⟩
                rw [add_zero]; omega

/-! ## Section 4: Multiplicative Closure, `SlackClosed s`, Homomorphism Drop-by-1, & Theorem 55.2 -/

/-! ### 4.1 Wire Spaces, `ambientSubspace`, `IsMulClosedIn`, & `SlackClosed` -/

/-- The `𝔽₂`-function computed by wire `idx : Fin (n + g)` of `P : MCProgram n g`. -/
def mcProgramWireFun {n g : ℕ} (P : MCProgram n g) (idx : Fin (n + g)) : Z2Fun n :=
  fun x => boolToZ2 (P.allWires (vecZ2ToBool x) idx)

/-- The `𝔽₂`-function computed by gate `t : Fin g` of `P : MCProgram n g`. -/
def mcProgramGateFun {n g : ℕ} (P : MCProgram n g) (t : Fin g) : Z2Fun n :=
  mcProgramWireFun P ⟨n + t.val, by omega⟩

/-- The wire space `affineSubspace n ⊔ span {gate 0, ..., gate (g-1)}` of `P : MCProgram n g`. -/
def mcProgramWireSpace {n g : ℕ} (P : MCProgram n g) : Submodule (ZMod 2) (Z2Fun n) :=
  affineSubspace n ⊔ Submodule.span (ZMod 2) (Set.range (mcProgramGateFun P))

/-- Ambient subspace `affineSubspace d ⊔ span(F)` of a multi-output map `F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2`. -/
def ambientSubspace {d r₁ : ℕ} (F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2) :
    Submodule (ZMod 2) (Z2Fun d) :=
  affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.range fun j : Fin r₁ => fun x => F x j)

/-- A subspace `V` is multiplicatively closed inside `A` iff every `u, v ∈ V` with `u * v ∈ A`
already satisfies `u * v ∈ V`. -/
def IsMulClosedIn {d : ℕ} (A V : Submodule (ZMod 2) (Z2Fun d)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u * v ∈ A → u * v ∈ V

private theorem finrank_span_range_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range ψ = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change ∑ i : Fin m, c i • v i ∈ Submodule.span (ZMod 2) (Set.range v)
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [ψ]⟩
  rw [← hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

theorem finrank_mcProgramWireSpace_le {n g : ℕ} (P : MCProgram n g) :
    Module.finrank (ZMod 2) (mcProgramWireSpace P) ≤ n + 1 + g := by
  unfold mcProgramWireSpace
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace n)
    (Submodule.span (ZMod 2) (Set.range (mcProgramGateFun P)))
  have h1 := finrank_affineSubspace n
  have h2 := finrank_span_range_le (mcProgramGateFun P)
  omega

private theorem mcAffine_eval_mem_subspace {n g : ℕ} (a : MCAffine (n + g)) (P : MCProgram n g)
    {V : Submodule (ZMod 2) (Z2Fun n)} (hAff : affineSubspace n ≤ V)
    (hGates : ∀ t : Fin g, mcProgramGateFun P t ∈ V) :
    (fun x : Fin n → ZMod 2 => boolToZ2 (a.eval (P.allWires (vecZ2ToBool x)))) ∈ V := by
  have heq : (fun x : Fin n → ZMod 2 => boolToZ2 (a.eval (P.allWires (vecZ2ToBool x)))) =
      (fun _ => boolToZ2 a.const) +
      ∑ i : Fin (n + g), boolToZ2 (a.mask i) • mcProgramWireFun P i := by
    funext x
    rw [MCAffine.boolToZ2_eval]
    simp [MCAffine.evalZ2, mcProgramWireFun]
  rw [heq]
  refine V.add_mem (hAff (const_mem_affineSubspace _)) (Submodule.sum_mem _ fun i _ => V.smul_mem _ ?_)
  by_cases hi : i.val < n
  · have hwi : mcProgramWireFun P i = fun x => x ⟨i.val, hi⟩ := by
      funext x
      unfold mcProgramWireFun
      have hi' : P.allWires (vecZ2ToBool x) i = P.allWires (vecZ2ToBool x) ⟨(⟨i.val, hi⟩ : Fin n).val, by omega⟩ :=
        congrArg (P.allWires (vecZ2ToBool x)) (Fin.ext rfl)
      rw [hi', P.allWires_input (vecZ2ToBool x) ⟨i.val, hi⟩]
      exact boolToZ2_z2ToBool _
    rw [hwi]
    exact hAff (coord_mem_affineSubspace _)
  · let t : Fin g := ⟨i.val - n, by omega⟩
    have hwi : mcProgramWireFun P i = mcProgramGateFun P t := by
      unfold mcProgramGateFun
      congr 1; apply Fin.ext; dsimp [t]; omega
    rw [hwi]
    exact hGates t

theorem mcProgram_gate_is_prod_earlier {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      ∃ u v : Z2Fun n,
        u ∈ affineSubspace n ⊔
          Submodule.span (ZMod 2) (Set.image (mcProgramGateFun P) { s : Fin g | s.val < t.val }) ∧
        v ∈ affineSubspace n ⊔
          Submodule.span (ZMod 2) (Set.image (mcProgramGateFun P) { s : Fin g | s.val < t.val }) ∧
        mcProgramGateFun P t = u * v
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      let Vprev : Submodule (ZMod 2) (Z2Fun n) :=
        affineSubspace n ⊔
          Submodule.span (ZMod 2) (Set.image (mcProgramGateFun (prev.gate line)) { s : Fin (g + 1) | s.val < t.val })
      have hcast_eq : ∀ s : Fin g, mcProgramGateFun (prev.gate line) s.castSucc = mcProgramGateFun prev s := by
        intro s; funext x
        simp only [mcProgramGateFun, mcProgramWireFun, MCProgram.allWires]
        rw [show (⟨n + s.castSucc.val, _⟩ : Fin (n + (g + 1))) =
            Fin.castSucc (⟨n + s.val, Nat.add_lt_add_left s.isLt n⟩ : Fin (n + g)) from Fin.ext rfl,
          Fin.snoc_castSucc]
      cases t using Fin.lastCases with
      | last =>
          let u : Z2Fun n := fun x => boolToZ2 (line.lhs.eval (prev.allWires (vecZ2ToBool x)))
          let v : Z2Fun n := fun x => boolToZ2 (line.rhs.eval (prev.allWires (vecZ2ToBool x)))
          have hgates : ∀ s : Fin g, mcProgramGateFun prev s ∈ Vprev := fun s => by
            rw [← hcast_eq s]
            exact Submodule.mem_sup_right (Submodule.subset_span ⟨s.castSucc, by simp [Fin.val_last], rfl⟩)
          refine ⟨u, v, mcAffine_eval_mem_subspace line.lhs prev le_sup_left hgates,
            mcAffine_eval_mem_subspace line.rhs prev le_sup_left hgates, ?_⟩
          funext x
          simp only [mcProgramGateFun, mcProgramWireFun, MCProgram.allWires]
          rw [show (⟨n + (Fin.last g).val, _⟩ : Fin (n + (g + 1))) = Fin.last (n + g) from
              Fin.ext (by simp [Fin.val_last])]
          have hsn : Fin.snoc (α := fun _ => Bool) (prev.allWires (vecZ2ToBool x))
              (line.lhs.eval (prev.allWires (vecZ2ToBool x)) && line.rhs.eval (prev.allWires (vecZ2ToBool x)))
              (Fin.last (n + g)) =
              (line.lhs.eval (prev.allWires (vecZ2ToBool x)) && line.rhs.eval (prev.allWires (vecZ2ToBool x))) :=
            Fin.snoc_last (α := fun _ => Bool)
              (line.lhs.eval (prev.allWires (vecZ2ToBool x)) && line.rhs.eval (prev.allWires (vecZ2ToBool x)))
              (prev.allWires (vecZ2ToBool x))
          rw [hsn, boolToZ2_and]
          rfl
      | cast t' =>
          obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier prev t'
          have hle : affineSubspace n ⊔
              Submodule.span (ZMod 2) (Set.image (mcProgramGateFun prev) { s : Fin g | s.val < t'.val }) ≤ Vprev := by
            apply sup_le le_sup_left
            rw [Submodule.span_le]
            rintro _ ⟨s, hs, rfl⟩
            rw [← hcast_eq s]
            exact Submodule.mem_sup_right (Submodule.subset_span ⟨s.castSucc, hs, rfl⟩)
          exact ⟨u, v, hle hu, hle hv, (hcast_eq t').trans hprod⟩

theorem ambientSubspace_le_wireSpace {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (C : MCCircuit d r₁) (hC : C.computes F) :
    ambientSubspace (fun x j => boolToZ2 (F (vecZ2ToBool x) j)) ≤ mcProgramWireSpace C.program := by
  apply sup_le le_sup_left
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  dsimp only
  have heq : (fun x : Fin d → ZMod 2 => boolToZ2 (F (vecZ2ToBool x) j)) =
      fun x => boolToZ2 ((C.outputs j).eval (C.program.allWires (vecZ2ToBool x))) := by
    funext x
    have := congrFun (hC (vecZ2ToBool x)) j
    change boolToZ2 (F (vecZ2ToBool x) j) = boolToZ2 (C.eval (vecZ2ToBool x) j)
    rw [this]
  rw [heq]
  exact mcAffine_eval_mem_subspace (C.outputs j) C.program le_sup_left
    (fun t => Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))

/-- **Abstract `s`-Slack Closure Predicate (`SlackClosed s F`):**
There exists NO sequence of `g` `AND` gates `z_0, ..., z_{g-1}` (`z_t = u_t * v_t` with
`u_t, v_t ∈ affineSubspace d ⊔ span {z_0, ..., z_{t-1}}`) whose wire space
`W = affineSubspace d ⊔ span {z_0, ..., z_{g-1}}` satisfies BOTH
`ambientSubspace F ≤ W` AND `finrank W ≤ finrank (ambientSubspace F) + s`.
(Using abstract gate sequences avoids any syntax/circuit-rebuilding boilerplate under affine pullbacks!) -/
def IsGateSeq {d g : ℕ} (z : Fin g → Z2Fun d) : Prop :=
  ∀ t : Fin g, ∃ u v : Z2Fun d,
    u ∈ affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.image z { s : Fin g | s.val < t.val }) ∧
    v ∈ affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.image z { s : Fin g | s.val < t.val }) ∧
    z t = u * v

/-- Wire space spanned by `affineSubspace d` and a gate sequence `z : Fin g → Z2Fun d`. -/
def gateSeqSpace {d g : ℕ} (z : Fin g → Z2Fun d) : Submodule (ZMod 2) (Z2Fun d) :=
  affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.range z)

/-- `SlackClosed s F` holds iff no `IsGateSeq z` has `ambientSubspace F ≤ gateSeqSpace z` and
`finrank (gateSeqSpace z) ≤ finrank (ambientSubspace F) + s`. -/
def SlackClosed {d r₁ : ℕ} (s : ℕ) (F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2) : Prop :=
  ∀ {g : ℕ} (z : Fin g → Z2Fun d),
    IsGateSeq z →
    ambientSubspace F ≤ gateSeqSpace z →
    Module.finrank (ZMod 2) (gateSeqSpace z) ≤ Module.finrank (ZMod 2) (ambientSubspace F) + s →
    False

theorem all_gates_mem_of_isMulClosedIn {d g : ℕ} {z : Fin g → Z2Fun d} (hz : IsGateSeq z)
    {A V : Submodule (ZMod 2) (Z2Fun d)}
    (hAff : affineSubspace d ≤ V)
    (hWire : gateSeqSpace z ≤ A)
    (hClosed : IsMulClosedIn A V) :
    gateSeqSpace z ≤ V := by
  have hgate : ∀ t : Fin g, z t ∈ V := by
    intro t
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | ind k ih =>
        obtain ⟨u, v, hu, hv, hprod⟩ := hz t
        have hpre : affineSubspace d ⊔
            Submodule.span (ZMod 2) (Set.image z { s : Fin g | s.val < t.val }) ≤ V := by
          apply sup_le hAff
          rw [Submodule.span_le]
          rintro _ ⟨s, hs, rfl⟩
          exact ih s.val (by rw [← ht]; exact hs) s rfl
        have hmemA : z t ∈ A := hWire (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))
        rw [hprod] at hmemA ⊢
        exact hClosed u (hpre hu) v (hpre hv) hmemA
  apply sup_le hAff
  rw [Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact hgate t

/-- **Fundamental Bridge (`mc_ge_of_slackClosed`):**
If `SlackClosed s F` and `finrank (ambientSubspace F) = d + 1 + r₁`, then EVERY unrestricted
`MCCircuit d r₁` computing `F` satisfies `r₁ + s + 1 ≤ C.mcSize`! -/
theorem mc_ge_of_slackClosed {d r₁ s : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hSlack : SlackClosed s (fun x j => boolToZ2 (F (vecZ2ToBool x) j)))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace (fun x j => boolToZ2 (F (vecZ2ToBool x) j))) = d + 1 + r₁)
    (C : MCCircuit d r₁) (hC : C.computes F) :
    r₁ + s + 1 ≤ C.mcSize := by
  by_contra hlt
  have hle : C.mcSize ≤ r₁ + s := by omega
  have hA_le : ambientSubspace (fun x j => boolToZ2 (F (vecZ2ToBool x) j)) ≤
      gateSeqSpace (mcProgramGateFun C.program) :=
    ambientSubspace_le_wireSpace F C hC
  have hW_rk : Module.finrank (ZMod 2) (gateSeqSpace (mcProgramGateFun C.program)) ≤
      d + 1 + C.mcSize :=
    finrank_mcProgramWireSpace_le C.program
  exact hSlack (mcProgramGateFun C.program) (mcProgram_gate_is_prod_earlier C.program)
    hA_le (by omega)

/-- Full-`B₂` nonlinear-gate transfer of `mc_ge_of_slackClosed`. -/
theorem b2_nonlinear_ge_of_slackClosed {d r₁ s : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hSlack : SlackClosed s (fun x j => boolToZ2 (F (vecZ2ToBool x) j)))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace (fun x j => boolToZ2 (F (vecZ2ToBool x) j))) = d + 1 + r₁)
    (C : B2Circuit d r₁) (hC : C.computes F) :
    r₁ + s + 1 ≤ C.nonlinearGateCount := by
  let M := b2Circuit_to_mcCircuit C
  have hM : M.computes F := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_slackClosed F hSlack hIndep M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ### 4.2 Rank-Bounded Subspaces `Vstar` / `Vtrap`, Theorem 55.2, & Homomorphism Drop-by-1 -/

/-- `Vtrap A R := span { f ∈ A | polarRank f ≤ R }`. -/
def Vtrap {d : ℕ} (A : Submodule (ZMod 2) (Z2Fun d)) (R : ℕ) : Submodule (ZMod 2) (Z2Fun d) :=
  Submodule.span (ZMod 2) { f : Z2Fun d | f ∈ A ∧ polarRank f ≤ R }

/-- `Vstar A := Vtrap A 2 = span { f ∈ A | polarRank f ≤ 2 }`. -/
abbrev Vstar {d : ℕ} (A : Submodule (ZMod 2) (Z2Fun d)) : Submodule (ZMod 2) (Z2Fun d) :=
  Vtrap A 2

theorem Vtrap_le {d : ℕ} (A : Submodule (ZMod 2) (Z2Fun d)) (R : ℕ) : Vtrap A R ≤ A := by
  rw [Vtrap, Submodule.span_le]
  intro f hf; exact hf.1

theorem Vtrap_mono {d : ℕ} (A : Submodule (ZMod 2) (Z2Fun d)) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    Vtrap A R₁ ≤ Vtrap A R₂ := by
  rw [Vtrap, Submodule.span_le]
  intro f hf; exact Submodule.subset_span ⟨hf.1, hf.2.trans h⟩

theorem affineSubspace_le_Vtrap {d : ℕ} {A : Submodule (ZMod 2) (Z2Fun d)}
    (hAff : affineSubspace d ≤ A) (R : ℕ) :
    affineSubspace d ≤ Vtrap A R := by
  intro f hf
  exact Submodule.subset_span ⟨hAff hf, by rw [polarRank_eq_zero_of_affine hf]; omega⟩

/-- **Multiplicative Closure of `Vstar A` Inside Any Quadratic `A ≤ polySubspace d 2`:**
Immediate from `sharp_quad_prod_rigidity`. -/
theorem Vstar_isMulClosedIn {d : ℕ} {A : Submodule (ZMod 2) (Z2Fun d)}
    (hQuad : A ≤ polySubspace d 2) :
    IsMulClosedIn A (Vstar A) := by
  intro u hu v hv huvA
  obtain ⟨δ, hδ, hrk⟩ := sharp_quad_prod_rigidity (hQuad (Vtrap_le A 2 hu))
    (hQuad (Vtrap_le A 2 hv)) (hQuad huvA)
  have hδV : δ ∈ Vstar A := by
    rcases hδ with rfl | rfl | rfl
    · exact (Vstar A).zero_mem
    · exact hu
    · exact hv
  have hshift : u * v + δ ∈ Vstar A :=
    Submodule.subset_span ⟨A.add_mem huvA (Vtrap_le A 2 hδV), hrk⟩
  have heq : u * v = (u * v + δ) + δ := by
    funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
  rw [heq]
  exact (Vstar A).add_mem hshift hδV

/-- Helper: finrank of `A ⊔ span {g}` is `finrank A + 1` when `g ∉ A`. -/
theorem finrank_sup_span_singleton {d : ℕ} (A : Submodule (ZMod 2) (Z2Fun d))
    {g : Z2Fun d} (hg : g ∉ A) :
    Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) A + 1 := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    apply le_antisymm _ bot_le
    intro x ⟨hxA, hxg⟩
    rcases Submodule.mem_span_singleton.mp hxg with ⟨c, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hxA; exact absurd hxA hg
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g}) = 1 :=
    finrank_span_singleton hg0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {g})
  rw [hinf, finrank_bot, add_zero, hspan] at hsum
  exact hsum

/-- Helper: if `V ≤ A`, `¬ A ≤ V`, and `g ∉ A`, then `¬ A ≤ V ⊔ span {g}`. -/
theorem not_le_sup_span_singleton {d : ℕ} {V A : Submodule (ZMod 2) (Z2Fun d)}
    (hVle : V ≤ A) (hVlt : ¬ A ≤ V) {g : Z2Fun d} (hg : g ∉ A) :
    ¬ A ≤ V ⊔ Submodule.span (ZMod 2) {g} := by
  intro hle
  apply hVlt
  intro a haA
  rcases Submodule.mem_sup.mp (hle haA) with ⟨v, hvV, w, hw, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rcases z2_eq_zero_or_one c with rfl | rfl
  · simpa using hvV
  · rw [one_smul] at haA
    have hgA : g ∈ A := by
      have : g = (v + g) + v := by
        funext x; simp only [Pi.add_apply]
        calc g x = g x + (v x + v x) := by rw [z2_add_self, add_zero]
          _ = v x + g x + v x := by ring
      rw [this]
      exact A.add_mem haA (hVle hvV)
    exact absurd hgA hg

/-- Helper: extracting the first escape gate `g₁ = u₀ * v₀ ∉ A` from any gate sequence covering `A`
when `Vstar A < A`. -/
theorem exists_first_escape_gate {d g : ℕ} {A : Submodule (ZMod 2) (Z2Fun d)}
    (hAff : affineSubspace d ≤ A) (hQuad : A ≤ polySubspace d 2)
    (hProper : ¬ A ≤ Vstar A)
    {z : Fin g → Z2Fun d} (hz : IsGateSeq z) (hA_le : A ≤ gateSeqSpace z) :
    ∃ (u₀ v₀ : Z2Fun d), u₀ ∈ Vstar A ∧ v₀ ∈ Vstar A ∧
      u₀ * v₀ ∈ gateSeqSpace z ∧ u₀ * v₀ ∉ A := by
  have hex : ∃ k : ℕ, ∃ hk : k < g, z ⟨k, hk⟩ ∉ Vstar A := by
    by_contra hall
    push Not at hall
    have hW_le : gateSeqSpace z ≤ Vstar A := by
      apply sup_le (affineSubspace_le_Vtrap hAff 2)
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hall t.val t.isLt
    exact hProper (hA_le.trans hW_le)
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hnotV⟩ := Nat.find_spec hex
  have hmin : ∀ s : Fin g, s.val < k₀ → z s ∈ Vstar A := by
    intro s hs
    by_contra hns
    exact Nat.find_min hex hs ⟨s.isLt, hns⟩
  obtain ⟨u₀, v₀, hu₀, hv₀, hprod⟩ := hz ⟨k₀, hk₀⟩
  have hpre : affineSubspace d ⊔
      Submodule.span (ZMod 2) (Set.image z { s : Fin g | s.val < k₀ }) ≤ Vstar A := by
    apply sup_le (affineSubspace_le_Vtrap hAff 2)
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hmin s hs
  have huV : u₀ ∈ Vstar A := hpre hu₀
  have hvV : v₀ ∈ Vstar A := hpre hv₀
  have hmemW : u₀ * v₀ ∈ gateSeqSpace z := by
    rw [← hprod]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k₀, hk₀⟩, rfl⟩)
  have hnotA : u₀ * v₀ ∉ A := by
    intro hmemA
    have hmemV : u₀ * v₀ ∈ Vstar A := Vstar_isMulClosedIn hQuad u₀ huV v₀ hvV hmemA
    rw [← hprod] at hmemV
    exact hnotV hmemV
  exact ⟨u₀, v₀, huV, hvV, hmemW, hnotA⟩

/-- **Theorem 55.2 (`slackClosed1_of_rankBounded_qtrap`):**
For ANY quadratic map `F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2` (`A := ambientSubspace F ≤ polySubspace d 2`),
if there exist `R_min, R_trap : ℕ` with:
  1. `4 ≤ R_trap` and `R_min + 4 ≤ R_trap`,
  2. `∀ u ∈ Vstar A, ∀ v ∈ Vstar A, ∃ w ∈ ({u, v, u + v + 1} : Set (Z2Fun d)), polarRank w ≤ R_min`,
  3. `Module.finrank (ZMod 2) (Vtrap A R_trap) < Module.finrank (ZMod 2) A`,
then **`SlackClosed 1 F`** holds unconditionally! -/
theorem slackClosed1_of_rankBounded_qtrap {d r₁ : ℕ}
    (F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2)
    (hQuad : ambientSubspace F ≤ polySubspace d 2)
    (R_min R_trap : ℕ)
    (hR4 : 4 ≤ R_trap)
    (hRmin4 : R_min + 4 ≤ R_trap)
    (hRmin : ∀ u ∈ Vstar (ambientSubspace F), ∀ v ∈ Vstar (ambientSubspace F),
      ∃ w : Z2Fun d, (w = u ∨ w = v ∨ w = u + v + (fun _ => 1)) ∧ polarRank w ≤ R_min)
    (hDim : Module.finrank (ZMod 2) (Vtrap (ambientSubspace F) R_trap) <
      Module.finrank (ZMod 2) (ambientSubspace F)) :
    SlackClosed 1 F := by
  set A := ambientSubspace F
  have hAff : affineSubspace d ≤ A := le_sup_left
  set V_trap := Vtrap A R_trap
  have hVtrap_le : V_trap ≤ A := Vtrap_le A R_trap
  have hVtrap_proper : ¬ A ≤ V_trap := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  have hVstar_le_Vtrap : Vstar A ≤ V_trap := Vtrap_mono A (by omega)
  have hVstar_proper : ¬ A ≤ Vstar A := fun hle => hVtrap_proper (hle.trans hVstar_le_Vtrap)
  intro g_sz z hz hA_le hW_rk
  change A ≤ gateSeqSpace z at hA_le
  change Module.finrank (ZMod 2) (gateSeqSpace z) ≤ Module.finrank (ZMod 2) A + 1 at hW_rk
  obtain ⟨u₀, v₀, hu₀, hv₀, hgW, hgA⟩ := exists_first_escape_gate hAff hQuad hVstar_proper hz hA_le
  set g := u₀ * v₀
  have hAg_le_W : A ⊔ Submodule.span (ZMod 2) {g} ≤ gateSeqSpace z :=
    sup_le hA_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hgW)
  have hAg_rk : Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) A + 1 :=
    finrank_sup_span_singleton A hgA
  have hW_eq : gateSeqSpace z = A ⊔ Submodule.span (ZMod 2) {g} :=
    (Submodule.eq_of_le_of_finrank_le hAg_le_W (by omega)).symm
  -- Split on `deg(g) ≤ 2` vs `deg(g) ≥ 3`!
  by_cases hg_quad : g ∈ polySubspace d 2
  · -- **Case 1 (`deg(g) ≤ 2`, via `sharp_quad_prod_rigidity`):**
    obtain ⟨δ, hδ, hrk_g'⟩ := sharp_quad_prod_rigidity
      (hQuad (Vtrap_le A 2 hu₀)) (hQuad (Vtrap_le A 2 hv₀)) hg_quad
    have hδV : δ ∈ V_trap := by
      rcases hδ with rfl | rfl | rfl
      · exact V_trap.zero_mem
      · exact hVstar_le_Vtrap hu₀
      · exact hVstar_le_Vtrap hv₀
    set g' := g + δ
    have hg'_quad : g' ∈ polySubspace d 2 := (polySubspace d 2).add_mem hg_quad (hQuad (hVtrap_le hδV))
    have hg'_notA : g' ∉ A := by
      intro hmem
      apply hgA
      have : g = g' + δ := by funext x; simp only [g', Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
      rw [this]; exact A.add_mem hmem (hVtrap_le hδV)
    have hW_eq' : gateSeqSpace z = A ⊔ Submodule.span (ZMod 2) {g'} := by
      rw [hW_eq]
      apply le_antisymm
      · apply sup_le le_sup_left
        rw [Submodule.span_singleton_le_iff_mem]
        have : g = δ + g' := by
          funext x; simp only [g', Pi.add_apply]
          rw [add_comm (g x), ← add_assoc, z2_add_self, zero_add]
        rw [this]
        exact Submodule.add_mem_sup (hVtrap_le hδV) (Submodule.subset_span rfl)
      · apply sup_le le_sup_left
        rw [Submodule.span_singleton_le_iff_mem]
        have : g' = δ + g := by funext x; simp only [g', Pi.add_apply]; ring
        rw [this]
        exact Submodule.add_mem_sup (hVtrap_le hδV) (Submodule.subset_span rfl)
    let W_trap := V_trap ⊔ Submodule.span (ZMod 2) {g'}
    have hW_trap_le_quad : W_trap ≤ polySubspace d 2 :=
      sup_le (hVtrap_le.trans hQuad) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg'_quad)
    have hW_le_quad : gateSeqSpace z ≤ polySubspace d 2 := by
      rw [hW_eq']; exact sup_le hQuad (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg'_quad)
    have hclosed : IsMulClosedIn (gateSeqSpace z) W_trap := by
      intro x hx y hy hxyW
      obtain ⟨δ', hδ', hrk_xy⟩ := sharp_quad_prod_rigidity
        (hW_trap_le_quad hx) (hW_trap_le_quad hy) (hW_le_quad hxyW)
      have hδ'_Wtrap : δ' ∈ W_trap := by
        rcases hδ' with rfl | rfl | rfl
        · exact W_trap.zero_mem
        · exact hx
        · exact hy
      have hxyδ'_W : x * y + δ' ∈ A ⊔ Submodule.span (ZMod 2) {g'} := by
        rw [← hW_eq']
        have hWtrap_le_W : W_trap ≤ gateSeqSpace z := by
          rw [hW_eq']; exact sup_le (hVtrap_le.trans le_sup_left) le_sup_right
        exact (gateSeqSpace z).add_mem hxyW (hWtrap_le_W hδ'_Wtrap)
      rcases Submodule.mem_sup.mp hxyδ'_W with ⟨f, hfA, w, hw, hsum⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have hf_eq : f = (x * y + δ') + c • g' := by
        funext pt
        have h := congrFun hsum pt
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at h ⊢
        calc f pt = (f pt + c * g' pt) + c * g' pt := by rw [add_assoc, z2_add_self, add_zero]
          _ = x pt * y pt + δ' pt + c * g' pt := by rw [h]
      have hf_rk : polarRank f ≤ R_trap := by
        rw [hf_eq]
        calc polarRank ((x * y + δ') + c • g')
            ≤ polarRank (x * y + δ') + polarRank (c • g') := polarRank_add_le _ _
          _ ≤ 2 + polarRank g' := Nat.add_le_add hrk_xy (polarRank_smul_le c g')
          _ ≤ 2 + 2 := Nat.add_le_add_left hrk_g' 2
          _ ≤ R_trap := hR4
      have hf_Vtrap : f ∈ V_trap := Submodule.subset_span ⟨hfA, hf_rk⟩
      have hxyδ'_Wtrap : x * y + δ' ∈ W_trap := by
        rw [← hsum]
        exact Submodule.add_mem_sup hf_Vtrap (Submodule.smul_mem _ c (Submodule.subset_span rfl))
      have hxy_eq : x * y = (x * y + δ') + δ' := by
        funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
      rw [hxy_eq]
      exact W_trap.add_mem hxyδ'_Wtrap hδ'_Wtrap
    have hW_le_Wtrap : gateSeqSpace z ≤ W_trap :=
      all_gates_mem_of_isMulClosedIn hz ((affineSubspace_le_Vtrap hAff R_trap).trans le_sup_left)
        le_rfl hclosed
    exact not_le_sup_span_singleton hVtrap_le hVtrap_proper hg'_notA (hA_le.trans hW_le_Wtrap)
  · -- **Case 2 (`deg(g) ≥ 3`):**
    let W_trap := V_trap ⊔ Submodule.span (ZMod 2) {g}
    have hclosed : IsMulClosedIn (gateSeqSpace z) W_trap := by
      intro X hX Y hY hXY_W
      rcases Submodule.mem_sup.mp hX with ⟨x₀, hx₀, wx, hwx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hwx with ⟨α, rfl⟩
      rcases Submodule.mem_sup.mp hY with ⟨y₀, hy₀, wy, hwy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hwy with ⟨β, rfl⟩
      rw [hW_eq] at hXY_W
      rcases Submodule.mem_sup.mp hXY_W with ⟨f, hfA, wf, hwf, hXY_eq⟩
      rcases Submodule.mem_span_singleton.mp hwf with ⟨γ, rfl⟩
      -- Helper for Type F: `(x₁ + g) * y₁ = f₁ + γ₁ • g` implies `f₁ ∈ V_trap`!
      have hTypeF : ∀ (x₁ y₁ : Z2Fun d) (f₁ : Z2Fun d) (γ₁ : ZMod 2),
          x₁ ∈ V_trap → y₁ ∈ V_trap → f₁ ∈ A →
          (x₁ + g) * y₁ = f₁ + γ₁ • g → f₁ ∈ V_trap := by
        intro x₁ y₁ f₁ γ₁ hx₁ hy₁ hf₁ heq
        -- Reduce `γ₁ = 1` to `γ₁ = 0` by replacing `y₁` with `y₁ + 1` and `f₁` with `f₁ + x₁`!
        let y' : Z2Fun d := y₁ + γ₁ • (fun _ => 1)
        let f' : Z2Fun d := f₁ + γ₁ • x₁
        have hy'V : y' ∈ V_trap :=
          V_trap.add_mem hy₁ (V_trap.smul_mem γ₁ (affineSubspace_le_Vtrap hAff R_trap (const_mem_affineSubspace 1)))
        have hf'A : f' ∈ A := A.add_mem hf₁ (A.smul_mem γ₁ (hVtrap_le hx₁))
        have hmul_eq : (x₁ + g) * y' = f' := by
          funext pt
          have h := congrFun heq pt
          simp only [y', f', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h ⊢
          rcases z2_eq_zero_or_one γ₁ with rfl | rfl
          · simpa using h
          · simp only [one_mul] at h ⊢
            have h2 := z2_add_self (g pt)
            calc (x₁ pt + g pt) * (y₁ pt + 1) = (x₁ pt + g pt) * y₁ pt + x₁ pt + g pt := by ring
              _ = (f₁ pt + g pt) + x₁ pt + g pt := by rw [h]
              _ = f₁ pt + x₁ pt + (g pt + g pt) := by ring
              _ = f₁ pt + x₁ pt := by rw [h2, add_zero]
        -- Multiply by `y' + 1`: since `y' * (y' + 1) = 0`, we get `f' * (y' + 1) = 0`!
        let yp1 : Z2Fun d := y' + fun _ => 1
        have hfy0 : f' * yp1 = 0 := by
          funext pt
          have h := congrFun hmul_eq pt
          simp only [yp1, Pi.mul_apply, Pi.add_apply, Pi.zero_apply]
          rw [← h]
          have hsq := z2_mul_self (y' pt)
          have h2 := z2_add_self (y' pt)
          calc (x₁ pt + g pt) * y' pt * (y' pt + 1)
              = (x₁ pt + g pt) * (y' pt * y' pt + y' pt) := by ring
            _ = (x₁ pt + g pt) * (y' pt + y' pt) := by rw [hsq]
            _ = 0 := by rw [h2, mul_zero]
        have hyp1_ne : yp1 ≠ 0 := by
          intro h0
          have hy'1 : y' = fun _ => 1 := by
            funext pt
            have h := congrFun h0 pt
            exact z2_eq_of_add_eq_zero h
          rw [hy'1] at hmul_eq
          apply hgA
          have hg_eq : g = f' + x₁ := by
            funext pt
            have h := congrFun hmul_eq pt
            simp only [Pi.mul_apply, Pi.add_apply, mul_one] at h ⊢
            calc g pt = (x₁ pt + g pt) + x₁ pt := by rw [add_comm (x₁ pt), add_assoc, z2_add_self, add_zero]
              _ = f' pt + x₁ pt := by rw [h]
          rw [hg_eq]; exact A.add_mem hf'A (hVtrap_le hx₁)
        have hf'_Vtrap : f' ∈ V_trap := by
          have hyp1_quad : yp1 ∈ polySubspace d 2 :=
            (polySubspace d 2).add_mem (hQuad (hVtrap_le hy'V))
              (polySubspace_mono (by omega) (const_mem_affineSubspace 1))
          have hf'_quad : f' ∈ polySubspace d 2 := hQuad hf'A
          have h0_quad : f' * yp1 ∈ polySubspace d 2 := by rw [hfy0]; exact (polySubspace d 2).zero_mem
          by_cases hrk0 : polarRank yp1 = 0
          · have hyp1_aff : yp1 ∈ affineSubspace d := by
              rw [← polarForm_eq_zero_iff_mem_affine hyp1_quad]
              unfold polarRank at hrk0
              have hbot := Submodule.finrank_eq_zero.mp hrk0
              refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
              have : polarForm yp1 a ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ LinearMap.mem_range_self _ a
              rw [Submodule.mem_bot] at this; rw [this]; rfl
            rcases (mem_affineSubspace_iff yp1).mp hyp1_aff with ⟨c1, w1, hyp1_eq⟩
            by_cases hw1 : w1 = 0
            · subst hw1
              rcases z2_eq_zero_or_one c1 with rfl | rfl
              · exfalso; apply hyp1_ne; rw [hyp1_eq]; funext x; simp
              · have hf'0 : f' = 0 := by
                  funext pt
                  have h := congrFun hfy0 pt
                  rw [hyp1_eq] at h
                  simpa using h
                rw [hf'0]; exact V_trap.zero_mem
            · let ℓ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
                { toFun := fun a => ∑ i : Fin d, w1 i * a i
                  map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
                  map_smul' := fun r a => by
                    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => by ring }
              have hℓ_ne : ℓ ≠ 0 := by
                intro h0; apply hw1; funext i
                have hi := congrFun (congrArg DFunLike.coe h0) (Pi.single i 1)
                simpa [ℓ, Pi.single_apply] using hi
              have hℓ_eq : ∀ a, yp1 a + yp1 0 = ℓ a := fun a => by
                rw [hyp1_eq]
                simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
                  Finset.sum_const_zero, add_zero]
                calc (c1 + ∑ i, w1 i * a i) + c1 = (c1 + c1) + ∑ i, w1 i * a i := by ring
                  _ = ∑ i, w1 i * a i := by rw [z2_add_self, zero_add]
              have hw12 : ∀ x₁ x₂ x₃, wedge12 ℓ (polarForm f') x₁ x₂ x₃ = 0 := fun x₁ x₂ x₃ => by
                have h := wedge12_eq_zero_of_mul_mem_poly2 hyp1_aff hf'_quad
                  (by rw [mul_comm]; exact h0_quad) x₁ x₂ x₃
                simpa [wedge12, hℓ_eq] using h
              have hrk_f' : polarRank f' ≤ 2 := polarRank_le_two_of_wedge12_eq_zero hℓ_ne hf'_quad hw12
              exact Submodule.subset_span ⟨hf'A, hrk_f'.trans (by omega)⟩
          · -- `polarRank yp1 ≥ 2`! Apply Lemma E1 to `wedge22 (polarForm f') (polarForm yp1) = 0`!
            have hw22 : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm f') (polarForm yp1) x₁ x₂ x₃ x₄ = 0 :=
              fun x₁ x₂ x₃ x₄ => wedge22_eq_zero_of_mul_mem_poly3 hf'_quad hyp1_quad
                (polySubspace_mono (by omega) h0_quad) x₁ x₂ x₃ x₄
            obtain ⟨ry, hry⟩ := even_polarRank yp1
            by_cases hrk6 : 6 ≤ polarRank yp1
            · rcases lemma_E1_rank_ge_six hrk6 hw22 with h0 | heq
              · have hf'_rk : polarRank f' = 0 := by unfold polarRank; rw [h0]; simp
                exact Submodule.subset_span ⟨hf'A, by omega⟩
              · have hdiff_pol : polarForm (f' + yp1) = 0 := by
                  rw [polarForm_add, heq]
                  refine LinearMap.ext fun a => LinearMap.ext fun b => z2_add_self _
                have hdiff_aff : f' + yp1 ∈ affineSubspace d :=
                  (polarForm_eq_zero_iff_mem_affine ((polySubspace d 2).add_mem hf'_quad hyp1_quad)).mp hdiff_pol
                have hf'_eq : f' = (f' + yp1) + (y' + fun _ => 1) := by
                  funext pt; simp only [yp1, Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
                rw [hf'_eq]
                exact V_trap.add_mem (affineSubspace_le_Vtrap hAff R_trap hdiff_aff)
                  (V_trap.add_mem hy'V (affineSubspace_le_Vtrap hAff R_trap (const_mem_affineSubspace 1)))
            · by_cases hrk2 : polarRank yp1 = 2
              · exact Submodule.subset_span ⟨hf'A, (lemma_E1_rank_eq_two hf'_quad hrk2 hw22).trans hR4⟩
              · have hrk4 : polarRank yp1 = 4 := by omega
                exact Submodule.subset_span ⟨hf'A, (lemma_E1_rank_eq_four_le hrk4 hw22).trans hR4⟩
        -- Recover `f₁ = f' + γ₁ • x₁ ∈ V_trap`!
        have hf1_eq : f₁ = f' + γ₁ • x₁ := by
          funext pt; simp only [f', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [add_assoc, z2_add_self, add_zero]
        rw [hf1_eq]
        exact V_trap.add_mem hf'_Vtrap (V_trap.smul_mem γ₁ hx₁)
      -- Now finish all 4 cases of `(α, β)`!
      suffices hfV : f ∈ V_trap by
        rw [← hXY_eq]
        exact Submodule.add_mem_sup hfV (Submodule.smul_mem _ γ (Submodule.subset_span rfl))
      rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
      · -- `(α, β) = (0, 0)`: `x₀ * y₀ = f + γ • g`
        simp only [zero_smul, add_zero] at hXY_eq
        rcases z2_eq_zero_or_one γ with rfl | rfl
        · -- `γ = 0`: `x₀ * y₀ = f ∈ A ≤ polySubspace d 2`
          simp only [zero_smul, add_zero] at hXY_eq
          obtain ⟨δ, hδ, hrk⟩ := sharp_quad_prod_rigidity
            (hQuad (hVtrap_le hx₀)) (hQuad (hVtrap_le hy₀)) (hXY_eq ▸ hQuad hfA)
          have hδV : δ ∈ V_trap := by
            rcases hδ with rfl | rfl | rfl
            · exact V_trap.zero_mem
            · exact hx₀
            · exact hy₀
          have hfδ : f + δ ∈ V_trap :=
            Submodule.subset_span ⟨A.add_mem hfA (hVtrap_le hδV), by rw [hXY_eq]; exact hrk.trans (by omega)⟩
          have hf_eq : f = (f + δ) + δ := by funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
          rw [hf_eq]; exact V_trap.add_mem hfδ hδV
        · -- `γ = 1` [Type L]: `x₀ * y₀ = f + u₀ * v₀`!
          simp only [one_smul] at hXY_eq
          obtain ⟨w₀, hw₀_mem, hw₀_rk⟩ := hRmin u₀ hu₀ v₀ hv₀
          have hw₀_quad : w₀ ∈ polySubspace d 2 := by
            rcases hw₀_mem with rfl | rfl | rfl
            · exact hQuad (Vtrap_le A 2 hu₀)
            · exact hQuad (Vtrap_le A 2 hv₀)
            · exact (polySubspace d 2).add_mem
                ((polySubspace d 2).add_mem (hQuad (Vtrap_le A 2 hu₀)) (hQuad (Vtrap_le A 2 hv₀)))
                (polySubspace_mono (by omega) (const_mem_affineSubspace 1))
          have hw₀_not1 : ∃ z₀, w₀ z₀ = 0 := by
            by_contra hall
            push Not at hall
            have hw1 : w₀ = fun _ => 1 := by
              funext pt; rcases z2_eq_zero_or_one (w₀ pt) with h0 | h1
              · exact absurd h0 (hall pt)
              · exact h1
            apply hgA
            rcases hw₀_mem with rfl | rfl | rfl
            · have : g = v₀ := by funext pt; simp [g, hw1]
              rw [this]; exact Vtrap_le A 2 hv₀
            · have : g = u₀ := by funext pt; simp [g, hw1]
              rw [this]; exact Vtrap_le A 2 hu₀
            · have huv_eq : u₀ = v₀ := by
                funext pt
                have h := congrFun hw1 pt
                simp only [Pi.add_apply] at h
                have : u₀ pt + v₀ pt = 0 := by
                  calc u₀ pt + v₀ pt = (u₀ pt + v₀ pt + 1) + 1 := by rw [add_assoc, z2_add_self, add_zero]
                    _ = 1 + 1 := by rw [h]
                    _ = 0 := by decide
                exact z2_eq_of_add_eq_zero this
              have : g = u₀ := by rw [show g = u₀ * v₀ from rfl, ← huv_eq, z2fun_mul_self]
              rw [this]; exact Vtrap_le A 2 hu₀
          obtain ⟨d', c', L, t, hdim, hcod, hLinj, hzero⟩ := exists_lagrangian_affine_zero hw₀_quad hw₀_not1
          have hg_zero : ∀ x : Fin d' → ZMod 2, g (L x + t) = 0 := by
            intro x
            have hzx := hzero x
            rcases hw₀_mem with rfl | rfl | rfl
            · simp [g, hzx]
            · simp [g, hzx]
            · simp only [Pi.add_apply] at hzx
              have hvu : v₀ (L x + t) = u₀ (L x + t) + 1 := by
                have : u₀ (L x + t) + 1 + v₀ (L x + t) = 0 := by
                  calc u₀ (L x + t) + 1 + v₀ (L x + t) = u₀ (L x + t) + v₀ (L x + t) + 1 := by ring
                    _ = 0 := hzx
                exact (z2_eq_of_add_eq_zero this).symm
              change u₀ (L x + t) * v₀ (L x + t) = 0
              rw [hvu, mul_add, mul_one, z2_mul_self, z2_add_self]
          let x₀' : Z2Fun d' := fun x => x₀ (L x + t)
          let y₀' : Z2Fun d' := fun x => y₀ (L x + t)
          let f' : Z2Fun d' := fun x => f (L x + t)
          have hprod' : x₀' * y₀' = f' := by
            funext x
            have h := congrFun hXY_eq (L x + t)
            simp only [x₀', y₀', f', Pi.mul_apply, Pi.add_apply, hg_zero x, add_zero] at h ⊢
            exact h.symm
          obtain ⟨δ', hδ', hrk'⟩ := sharp_quad_prod_rigidity
            (comp_affine_mem_polySubspace (hQuad (hVtrap_le hx₀)) L t)
            (comp_affine_mem_polySubspace (hQuad (hVtrap_le hy₀)) L t)
            (hprod' ▸ comp_affine_mem_polySubspace (hQuad hfA) L t)
          -- Pick the matching `δ ∈ {0, x₀, y₀} ⊆ V_trap`!
          have hex_δ : ∃ δ ∈ V_trap, polarRank (fun x => (f + δ) (L x + t)) ≤ 2 := by
            rw [hprod'] at hrk'
            rcases hδ' with rfl | rfl | rfl
            · exact ⟨0, V_trap.zero_mem, by simpa [f'] using hrk'⟩
            · exact ⟨x₀, hx₀, hrk'⟩
            · exact ⟨y₀, hy₀, hrk'⟩
          rcases hex_δ with ⟨δ, hδV, hrk_comp⟩
          have hfδ_quad : f + δ ∈ polySubspace d 2 := (polySubspace d 2).add_mem (hQuad hfA) (hQuad (hVtrap_le hδV))
          have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := c') hfδ_quad L t hLinj (by omega)
          have hfδ_rk : polarRank (f + δ) ≤ R_trap := by omega
          have hfδ_Vtrap : f + δ ∈ V_trap := Submodule.subset_span ⟨A.add_mem hfA (hVtrap_le hδV), hfδ_rk⟩
          have hf_eq : f = (f + δ) + δ := by funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
          rw [hf_eq]; exact V_trap.add_mem hfδ_Vtrap hδV
      · -- `(α, β) = (0, 1)`: symmetric to `(1, 0)`!
        simp only [zero_smul, one_smul, add_zero] at hXY_eq
        exact hTypeF y₀ x₀ f γ hy₀ hx₀ hfA (by rw [mul_comm]; exact hXY_eq.symm)
      · -- `(α, β) = (1, 0)` [Type F]!
        simp only [zero_smul, one_smul, add_zero] at hXY_eq
        exact hTypeF x₀ y₀ f γ hx₀ hy₀ hfA hXY_eq.symm
      · -- `(α, β) = (1, 1)`: Boolean idempotence `(x₀ + g)(y₀ + g) = (x₀ + g)(x₀ + y₀ + 1)`!
        simp only [one_smul] at hXY_eq
        have hidem : (x₀ + g) * (x₀ + y₀ + fun _ => 1) = f + γ • g := by
          rw [hXY_eq]
          funext pt
          simp only [Pi.mul_apply, Pi.add_apply]
          rcases z2_eq_zero_or_one (x₀ pt) with h1 | h1 <;>
          rcases z2_eq_zero_or_one (y₀ pt) with h2 | h2 <;>
          rcases z2_eq_zero_or_one (g pt) with h3 | h3 <;>
          (rw [h1, h2, h3]; rfl)
        have hy'_V : x₀ + y₀ + (fun _ => 1) ∈ V_trap :=
          V_trap.add_mem (V_trap.add_mem hx₀ hy₀)
            (affineSubspace_le_Vtrap hAff R_trap (const_mem_affineSubspace 1))
        exact hTypeF x₀ (x₀ + y₀ + fun _ => 1) f γ hx₀ hy'_V hfA hidem
    have hW_le_Wtrap : gateSeqSpace z ≤ W_trap :=
      all_gates_mem_of_isMulClosedIn hz ((affineSubspace_le_Vtrap hAff R_trap).trans le_sup_left)
        le_rfl hclosed
    exact not_le_sup_span_singleton hVtrap_le hVtrap_proper hgA (hA_le.trans hW_le_Wtrap)

/-- **Inductive `k`-Fold Homomorphism Drop-by-1 Theorem (`slackClosed_succ_of_homomorphism_drop`):**
Let `F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2` be quadratic (`ambientSubspace F ≤ polySubspace d 2`)
with `¬ ambientSubspace F ≤ Vstar (ambientSubspace F)`.
If for EVERY pair `u₁, v₁ ∈ Vstar (ambientSubspace F)` with `u₁ * v₁ ∉ ambientSubspace F`,
there exists an injective affine map `x ↦ L x + t` (`L : (Fin d' → ZMod 2) →ₗ (Fin d → ZMod 2)`)
such that:
  1. `(fun x => (u₁ * v₁) (L x + t)) ∈ ambientSubspace (fun x j => F (L x + t) j)`, AND
  2. `SlackClosed s (fun x j => F (L x + t) j)` holds,
then **`SlackClosed (s + 1) F`** holds! -/
theorem slackClosed_succ_of_homomorphism_drop {d r₁ s : ℕ}
    (F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2)
    (hQuad : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ Vstar (ambientSubspace F))
    (hDrop : ∀ u₁ ∈ Vstar (ambientSubspace F), ∀ v₁ ∈ Vstar (ambientSubspace F),
      u₁ * v₁ ∉ ambientSubspace F →
      ∃ (d' : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2),
        Function.Injective L ∧
        (fun x => (u₁ * v₁) (L x + t)) ∈ ambientSubspace (fun x j => F (L x + t) j) ∧
        SlackClosed s (fun x j => F (L x + t) j)) :
    SlackClosed (s + 1) F := by
  intro g_sz z hz hA_le hW_rk
  let A := ambientSubspace F
  obtain ⟨u₁, v₁, hu₁, hv₁, hgW, hgA⟩ :=
    exists_first_escape_gate (le_sup_left : affineSubspace d ≤ A) hQuad hProper hz hA_le
  obtain ⟨d', L, t, hLinj, hg_in_A', hSlack'⟩ := hDrop u₁ hu₁ v₁ hv₁ hgA
  -- Define pullback ring homomorphism `ρ : Z2Fun d →ₗ Z2Fun d'`, `ρ f x = f (L x + t)`!
  let ρ : Z2Fun d →ₗ[ZMod 2] Z2Fun d' :=
    { toFun := fun f x => f (L x + t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hρ_mul : ∀ f g : Z2Fun d, ρ (f * g) = ρ f * ρ g := fun _ _ => rfl
  -- Since `L` is injective, `ρ` maps `affineSubspace d` SURJECTIVELY onto `affineSubspace d'`!
  have hρ_aff : (affineSubspace d).map ρ = affineSubspace d' := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact comp_affine_mem_polySubspace hf L t
    · intro f' hf'
      rcases (mem_affineSubspace_iff f').mp hf' with ⟨c', w', rfl⟩
      -- Because `L` is injective, `L.dualMap` is surjective, so `w'` lifts to `w : Fin d → ZMod 2`!
      let w'LM : (Fin d' → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => ∑ i : Fin d', w' i * x i
          map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      obtain ⟨wLM, hwLM⟩ := (LinearMap.dualMap_surjective_iff.mpr hLinj) w'LM
      let w : Fin d → ZMod 2 := fun i => wLM (Pi.single i 1)
      let f : Z2Fun d := fun y => (c' + wLM t) + ∑ i : Fin d, w i * y i
      refine ⟨f, (mem_affineSubspace_iff f).mpr ⟨c' + wLM t, w, rfl⟩, ?_⟩
      funext x
      change (c' + wLM t) + ∑ i : Fin d, w i * (L x + t) i = c' + ∑ j : Fin d', w' j * x j
      have hw_eval : ∀ y : Fin d → ZMod 2, (∑ i : Fin d, w i * y i) = wLM y := fun y => by
        have hy : y = ∑ i : Fin d, y i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
        conv_rhs => rw [hy, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [w, mul_comm]
      rw [hw_eval (L x + t), map_add]
      have hLx : wLM (L x) = ∑ j : Fin d', w' j * x j := by
        have h := congrFun (congrArg DFunLike.coe hwLM) x
        simpa [w'LM] using h
      rw [hLx]
      have h2 := z2_add_self (wLM t)
      calc (c' + wLM t) + ((∑ j, w' j * x j) + wLM t)
          = c' + (∑ j, w' j * x j) + (wLM t + wLM t) := by ring
        _ = c' + ∑ j, w' j * x j := by rw [h2, add_zero]
  -- Pull back the gate sequence `z` along `ρ`!
  let z' : Fin g_sz → Z2Fun d' := fun i => ρ (z i)
  have hz' : IsGateSeq z' := by
    intro k
    obtain ⟨u, v, hu, hv, hprod⟩ := hz k
    refine ⟨ρ u, ρ v, ?_, ?_, ?_⟩
    · have hmem : ρ u ∈ (affineSubspace d ⊔
          Submodule.span (ZMod 2) (Set.image z { s : Fin g_sz | s.val < k.val })).map ρ :=
        Submodule.mem_map_of_mem hu
      rw [Submodule.map_sup, hρ_aff, Submodule.map_span, ← Set.image_comp] at hmem
      exact hmem
    · have hmem : ρ v ∈ (affineSubspace d ⊔
          Submodule.span (ZMod 2) (Set.image z { s : Fin g_sz | s.val < k.val })).map ρ :=
        Submodule.mem_map_of_mem hv
      rw [Submodule.map_sup, hρ_aff, Submodule.map_span, ← Set.image_comp] at hmem
      exact hmem
    · simp only [z', hprod, hρ_mul]
  have hW'_eq : gateSeqSpace z' = (gateSeqSpace z).map ρ := by
    unfold gateSeqSpace
    rw [Submodule.map_sup, hρ_aff, Submodule.map_span, ← Set.range_comp]
    rfl
  let F' : (Fin d' → ZMod 2) → Fin r₁ → ZMod 2 := fun x j => F (L x + t) j
  have hA'_eq : ambientSubspace F' = A.map ρ := by
    change ambientSubspace F' = (ambientSubspace F).map ρ
    unfold ambientSubspace
    rw [Submodule.map_sup, hρ_aff, Submodule.map_span, ← Set.range_comp]
    rfl
  -- Now compute the exact dimension drop via `A₁ := A ⊔ span {u₁ * v₁} ≤ gateSeqSpace z`!
  let A₁ : Submodule (ZMod 2) (Z2Fun d) := A ⊔ Submodule.span (ZMod 2) {u₁ * v₁}
  have hA₁_le_W : A₁ ≤ gateSeqSpace z :=
    sup_le hA_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hgW)
  have hA₁_rk : Module.finrank (ZMod 2) A₁ = Module.finrank (ZMod 2) A + 1 :=
    finrank_sup_span_singleton A hgA
  have hA₁_map : A₁.map ρ = ambientSubspace F' := by
    rw [Submodule.map_sup, ← hA'_eq, Submodule.map_span, Set.image_singleton]
    exact sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg_in_A')
  -- Rank-nullity on `ρ` restricted to `gateSeqSpace z` and to `A₁`!
  let ρW := ρ.comp (gateSeqSpace z).subtype
  let ρA₁ := ρ.comp A₁.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker ρW
  have h2 := LinearMap.finrank_range_add_finrank_ker ρA₁
  have hrW : LinearMap.range ρW = gateSeqSpace z' := by
    rw [hW'_eq]; ext y; simp [ρW, LinearMap.mem_range, Submodule.mem_map]
  have hrA₁ : LinearMap.range ρA₁ = ambientSubspace F' := by
    rw [← hA₁_map]; ext y; simp [ρA₁, LinearMap.mem_range, Submodule.mem_map]
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker ρA₁) ≤
      Module.finrank (ZMod 2) (LinearMap.ker ρW) := by
    let incl : LinearMap.ker ρA₁ →ₗ[ZMod 2] LinearMap.ker ρW :=
      { toFun := fun v => ⟨⟨v.1.1, hA₁_le_W v.1.2⟩, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x y h
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun u : LinearMap.ker ρW => u.1.1) h
    exact LinearMap.finrank_le_finrank_of_injective hinj
  rw [hrW] at h1
  rw [hrA₁] at h2
  have hA'_le_W' : ambientSubspace F' ≤ gateSeqSpace z' := by
    rw [hA'_eq, hW'_eq]; exact Submodule.map_mono hA_le
  have hW'_rk : Module.finrank (ZMod 2) (gateSeqSpace z') ≤
      Module.finrank (ZMod 2) (ambientSubspace F') + s := by
    change Module.finrank (ZMod 2) (gateSeqSpace z) ≤ Module.finrank (ZMod 2) A + (s + 1) at hW_rk
    omega
  exact hSlack' z' hz' hA'_le_W' hW'_rk

/-! ## Section 5: Theorem 55.3A — Exact Hankel Span Dimension Bound `D(r) = 2^(r+1) + r - 2` -/

/-! ### 5.1 Rectangular Hankel Matrices & Universal Annihilator `P_r(X) = ∏_{m=1}^r (X^(2^m) + X)` -/

/-- Rectangular `na × nb` Hankel matrix over `ZMod 2` generated by `m : Fin (na + nb - 1) → ZMod 2`. -/
def hankelMat (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    Matrix (Fin na) (Fin nb) (ZMod 2) :=
  fun i j => m ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Subspace of `Fin (na + nb - 1) → ZMod 2` spanned by all Hankel masks of matrix rank `≤ r`. -/
def hankelLowRankSpan (na nb r : ℕ) : Submodule (ZMod 2) (Fin (na + nb - 1) → ZMod 2) :=
  Submodule.span (ZMod 2) { m : Fin (na + nb - 1) → ZMod 2 | Matrix.rank (hankelMat na nb m) ≤ r }

/-- Explicit upper bound `D(r) = 2^(r+1) + r - 2` on `finrank (hankelLowRankSpan na nb r)`
whenever `r < min na nb` (proved in `hankel_span_dim_le_D`). -/
def D_hankel (r : ℕ) : ℕ :=
  2 ^ (r + 1) + r - 2

theorem D_hankel_zero : D_hankel 0 = 0 := by decide
theorem D_hankel_one : D_hankel 1 = 3 := by decide
theorem D_hankel_two : D_hankel 2 = 8 := by decide
theorem D_hankel_three : D_hankel 3 = 17 := by decide
theorem D_hankel_four : D_hankel 4 = 34 := by decide
theorem D_hankel_five : D_hankel 5 = 67 := by decide
theorem D_hankel_six : D_hankel 6 = 132 := by decide

theorem D_hankel_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : D_hankel r₁ ≤ D_hankel r₂ := by
  unfold D_hankel
  have hpow : 2 ^ (r₁ + 1) ≤ 2 ^ (r₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Universal Hankel annihilator `P_r(X) = ∏_{m=1}^r (X^(2^m) + X) ∈ (ZMod 2)[X]`. -/
noncomputable def universalHankelAnnihilator (r : ℕ) : Polynomial (ZMod 2) :=
  ∏ m ∈ Finset.Icc 1 r, (Polynomial.X ^ (2 ^ m) + Polynomial.X)

private theorem X_pow_two_pow_add_X_monic {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ m) + Polynomial.X).Monic := by
  apply Polynomial.monic_X_pow_add
  have h2m : 1 < 2 ^ m := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  rw [Polynomial.degree_X]
  exact_mod_cast h2m

private theorem X_pow_two_pow_add_X_natDegree {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ m) + Polynomial.X).natDegree = 2 ^ m := by
  have h2m : 1 < 2 ^ m := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hlt : (Polynomial.X : Polynomial (ZMod 2)).natDegree <
      ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ m)).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact h2m
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem universalHankelAnnihilator_monic (r : ℕ) :
    (universalHankelAnnihilator r).Monic := by
  unfold universalHankelAnnihilator
  exact Polynomial.monic_prod_of_monic _ _ fun m hm =>
    X_pow_two_pow_add_X_monic (Finset.mem_Icc.mp hm).1

private theorem sum_Icc_two_pow (r : ℕ) :
    ∑ m ∈ Finset.Icc 1 r, 2 ^ m = 2 ^ (r + 1) - 2 := by
  induction r with
  | zero => simp
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hge : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      omega

theorem universalHankelAnnihilator_natDegree (r : ℕ) :
    (universalHankelAnnihilator r).natDegree = 2 ^ (r + 1) - 2 := by
  unfold universalHankelAnnihilator
  rw [Polynomial.natDegree_prod_of_monic _ _ fun m hm =>
    X_pow_two_pow_add_X_monic (Finset.mem_Icc.mp hm).1]
  have hcongr : ∑ m ∈ Finset.Icc 1 r, ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ m) + Polynomial.X).natDegree =
      ∑ m ∈ Finset.Icc 1 r, 2 ^ m :=
    Finset.sum_congr rfl fun m hm => X_pow_two_pow_add_X_natDegree (Finset.mem_Icc.mp hm).1
  rw [hcongr, sum_Icc_two_pow]

/-- Every irreducible polynomial `p ∈ (ZMod 2)[X]` of degree `d` divides `X^(2^(j*d)) + X` for all `j ≥ 1`. -/
private theorem irreducible_dvd_X_pow_two_pow_mul_add_X {p : Polynomial (ZMod 2)}
    (hp : Irreducible p) {j : ℕ} (hj : 1 ≤ j) :
    p ∣ (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (j * p.natDegree)) + Polynomial.X := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hfact : Fact (Irreducible p) := ⟨hp⟩
  let _ : Field (AdjoinRoot p) := AdjoinRoot.instField
  let pb := AdjoinRoot.powerBasisAux hp_ne
  let _ : Fintype (AdjoinRoot p) := Fintype.ofEquiv (Fin p.natDegree → ZMod 2) pb.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := by
    rw [Fintype.card_congr pb.equivFun.toEquiv, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  let α : AdjoinRoot p := AdjoinRoot.root p
  have hpow1 : α ^ (2 ^ p.natDegree) = α := by
    have h := FiniteField.pow_card α
    rwa [hcard] at h
  have hpowj : ∀ k : ℕ, 1 ≤ k → α ^ (2 ^ (k * p.natDegree)) = α := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simpa using hpow1
        · have hm1 : 1 ≤ m := by omega
          have hexp : 2 ^ ((m + 1) * p.natDegree) = 2 ^ (m * p.natDegree) * 2 ^ p.natDegree := by
            rw [← pow_add]; congr 1; ring
          rw [hexp, pow_mul, ih hm1, hpow1]
  rw [← AdjoinRoot.mk_eq_zero]
  rw [map_add, map_pow, AdjoinRoot.mk_X]
  change α ^ (2 ^ (j * p.natDegree)) + α = 0
  rw [hpowj j hj]
  have h2 : (2 : AdjoinRoot p) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of p) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  calc α + α = 2 * α := (two_mul α).symm
    _ = 0 := by rw [h2, zero_mul]

/-- Every nonzero polynomial `f ∈ (ZMod 2)[X]` of `natDegree ≤ r` divides `universalHankelAnnihilator r`. -/
theorem dvd_universalHankelAnnihilator {r : ℕ} {f : Polynomial (ZMod 2)}
    (hf0 : f ≠ 0) (hdeg : f.natDegree ≤ r) :
    f ∣ universalHankelAnnihilator r := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        have hconst : f = 1 := by
          have hc := Polynomial.eq_C_of_natDegree_eq_zero hn
          have hne : f.coeff 0 ≠ 0 := by
            intro h0; apply hf0; rw [hc, h0, map_zero]
          rcases z2_eq_zero_or_one (f.coeff 0) with h0 | h1
          · exact absurd h0 hne
          · rw [hc, h1, map_one]
        rw [hconst]; exact one_dvd _
      · have hnotu : ¬ IsUnit f := by
          intro hu
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hf0
        have hp_pos : 1 ≤ p.natDegree := by
          by_contra hlt
          have hp0 : p.natDegree = 0 := by omega
          have hpc : p = 1 := by
            have hc := Polynomial.eq_C_of_natDegree_eq_zero hp0
            have hne : p.coeff 0 ≠ 0 := fun h0 => hp_irred.ne_zero (by rw [hc, h0, map_zero])
            rcases z2_eq_zero_or_one (p.coeff 0) with h0 | h1
            · exact absurd h0 hne
            · rw [hc, h1, map_one]
          exact hp_irred.not_isUnit (hpc ▸ isUnit_one)
        have hex_not : ∃ k : ℕ, ¬ p ^ (k + 1) ∣ f := by
          refine ⟨f.natDegree, fun hd => ?_⟩
          have hle := Polynomial.natDegree_le_of_dvd hd hf0
          rw [Polynomial.natDegree_pow] at hle
          have : (f.natDegree + 1) * 1 ≤ (f.natDegree + 1) * p.natDegree :=
            Nat.mul_le_mul_left _ hp_pos
          omega
        classical
        let e : ℕ := Nat.find hex_not
        have hnot_succ : ¬ p ^ (e + 1) ∣ f := Nat.find_spec hex_not
        have he_pos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          rw [he0, zero_add, pow_one] at hnot_succ
          exact hnot_succ hp_dvd
        have hpe_dvd : p ^ e ∣ f := by
          have hlt : e - 1 < e := by omega
          have h := Nat.find_min hex_not hlt
          push Not at h
          have heq : e - 1 + 1 = e := by omega
          rwa [heq] at h
        rcases hpe_dvd with ⟨g, hfg⟩
        have hg0 : g ≠ 0 := by
          intro hg; apply hf0; rw [hfg, hg, mul_zero]
        have hnot_pg : ¬ p ∣ g := by
          rintro ⟨q, rfl⟩
          apply hnot_succ
          refine ⟨q, ?_⟩
          rw [hfg, pow_succ]; ring
        have hpe_deg : e * p.natDegree ≤ n := by
          have hle := Polynomial.natDegree_le_of_dvd ⟨g, hfg⟩ hf0
          rw [Polynomial.natDegree_pow] at hle
          omega
        have hdeg_g : g.natDegree < n := by
          have hmul : f.natDegree = (p ^ e).natDegree + g.natDegree := by
            rw [hfg, Polynomial.natDegree_mul (pow_ne_zero e hp_irred.ne_zero) hg0]
          rw [Polynomial.natDegree_pow] at hmul
          have : 1 ≤ e * p.natDegree := Nat.mul_pos he_pos hp_pos
          omega
        have hpe_dvd_P : p ^ e ∣ universalHankelAnnihilator r := by
          let S : Finset ℕ := (Finset.Icc 1 e).image (fun j => j * p.natDegree)
          have hS_sub : S ⊆ Finset.Icc 1 r := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hje⟩
            refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 hp_pos, ?_⟩
            calc j * p.natDegree ≤ e * p.natDegree := Nat.mul_le_mul_right _ hje
              _ ≤ n := hpe_deg
              _ ≤ r := by omega
          have hprod_dvd : ∏ m ∈ S, ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ m) + Polynomial.X) ∣
              universalHankelAnnihilator r :=
            Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
          have hinj : Set.InjOn (fun j => j * p.natDegree) (Finset.Icc 1 e : Set ℕ) := by
            intro a _ b _ hab
            exact Nat.eq_of_mul_eq_mul_right hp_pos hab
          have hprod_eq : ∏ m ∈ S, ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ m) + Polynomial.X) =
              ∏ j ∈ Finset.Icc 1 e,
                ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (j * p.natDegree)) + Polynomial.X) :=
            Finset.prod_image (fun a ha b hb hab => hinj ha hb hab)
          have hpe_dvd_S : p ^ e ∣
              ∏ j ∈ Finset.Icc 1 e,
                ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (j * p.natDegree)) + Polynomial.X) := by
            have hconst : p ^ e = ∏ _j ∈ Finset.Icc 1 e, p := by
              rw [Finset.prod_const, Nat.card_Icc]; simp
            rw [hconst]
            exact Finset.prod_dvd_prod_of_dvd _ _ fun j hj =>
              irreducible_dvd_X_pow_two_pow_mul_add_X hp_irred (Finset.mem_Icc.mp hj).1
          exact hpe_dvd_S.trans (hprod_eq ▸ hprod_dvd)
        have hg_dvd_P : g ∣ universalHankelAnnihilator r :=
          ih g.natDegree hdeg_g hg0 (by omega) rfl
        have hcop_pg : IsCoprime p g := by
          apply EuclideanDomain.isCoprime_of_dvd
          · intro ⟨hp0, _⟩; exact hp_irred.ne_zero hp0
          · intro z hzu _hz0 hzp hzg
            rcases hzp with ⟨u, rfl⟩
            rcases hp_irred.isUnit_or_isUnit rfl with hzu' | huu
            · exact hzu hzu'
            · rcases huu.exists_right_inv with ⟨v, hv⟩
              apply hnot_pg
              rcases hzg with ⟨w, rfl⟩
              refine ⟨v * w, ?_⟩
              calc z * w = (z * 1) * w := by ring
                _ = z * (u * v) * w := by rw [hv]
                _ = (z * u) * (v * w) := by ring
        have hcop_pe : IsCoprime (p ^ e) g := hcop_pg.pow_left
        rw [hfg]
        exact hcop_pe.mul_dvd hpe_dvd_P hg_dvd_P

/-! ### 5.2 Frobenius–Kronecker Hankel Recurrence Decomposition & Exact Dimension Bound `D(r)` -/

/-- Helper: row space finrank of a matrix equals `Matrix.rank M`. -/
private theorem finrank_rowSpace_eq_matrixRank {na nb : ℕ} (M : Matrix (Fin na) (Fin nb) (ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin na => fun j : Fin nb => M i j)) =
      Matrix.rank M := by
  rw [← Matrix.rank_transpose M, Matrix.rank]
  have hsub : Submodule.span (ZMod 2) (Set.range fun i : Fin na => fun j : Fin nb => M i j) =
      LinearMap.range Mᵀ.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      funext j
      change (∑ a : Fin na, M a j * (Pi.single i (1 : ZMod 2) : Fin na → ZMod 2) a) = M i j
      simp [Pi.single_apply]
    · rintro _ ⟨v, rfl⟩
      have hv : Mᵀ.mulVecLin v = ∑ i : Fin na, v i • (fun j : Fin nb => M i j) := by
        funext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hv]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hsub]

/-- Helper: order-`k` linear recurrence sequence over `ZMod 2`. -/
private def hankelRec (k : ℕ) (init c : Fin k → ZMod 2) (t : ℕ) : ZMod 2 :=
  if h : t < k then init ⟨t, h⟩
  else ∑ a : Fin k, c a * hankelRec k init c (t - k + a.val)
termination_by t
decreasing_by
  have := a.isLt; omega

private theorem hankelRec_lt {k : ℕ} (init c : Fin k → ZMod 2) {t : ℕ} (ht : t < k) :
    hankelRec k init c t = init ⟨t, ht⟩ := by
  rw [hankelRec]; simp only [ht, ↓reduceDIte]

private theorem hankelRec_add {k : ℕ} (init c : Fin k → ZMod 2) (t : ℕ) :
    hankelRec k init c (t + k) = ∑ a : Fin k, c a * hankelRec k init c (t + a.val) := by
  rw [hankelRec]
  have hnot : ¬ t + k < k := by omega
  simp only [hnot, ↓reduceDIte]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hidx : t + k - k + a.val = t + a.val := by omega
  rw [hidx]

/-- Helper: triangular right inverse of convolution by a monic polynomial `P` of degree `dP`. -/
private noncomputable def hankelRightInv (dP M : ℕ) (P : Polynomial (ZMod 2))
    (y : Fin M → ZMod 2) (j : ℕ) : ZMod 2 :=
  if _ : j < dP then 0
  else if hj2 : j - dP < M then
    y ⟨j - dP, hj2⟩ + ∑ i : Fin dP, P.coeff i.val * hankelRightInv dP M P y (j - dP + i.val)
  else 0
termination_by j
decreasing_by
  have := i.isLt; omega

/-- Helper: convolution of an infinite sequence `m' : ℕ → ZMod 2` by `f * h` vanishes if `f` annihilates `m'`. -/
private theorem seq_annihilated_by_mul {m' : ℕ → ZMod 2} {f h : Polynomial (ZMod 2)}
    (hf : ∀ t : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * m' (t + i) = 0) :
    ∀ t : ℕ, ∑ i ∈ Finset.range ((f * h).natDegree + 1), (f * h).coeff i * m' (t + i) = 0 := by
  intro t
  have hexpand : ∀ (N : ℕ), (f * h).natDegree < N →
      ∑ i ∈ Finset.range N, (f * h).coeff i * m' (t + i) =
      ∑ j ∈ Finset.range (h.natDegree + 1), h.coeff j *
        (∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * m' (t + j + i)) := by
    intro N hN
    have hcoeff : ∀ k : ℕ, (f * h).coeff k =
        ∑ j ∈ Finset.range (h.natDegree + 1),
          ∑ i ∈ Finset.range (f.natDegree + 1),
            if i + j = k then f.coeff i * h.coeff j else 0 := fun k => by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * h.coeff b)]
      -- Rewrite double sum over `(j, i)` with `i + j = k`!
      have hinner : ∀ j ∈ Finset.range (h.natDegree + 1),
          (∑ i ∈ Finset.range (f.natDegree + 1), if i + j = k then f.coeff i * h.coeff j else 0) =
          if j ≤ k then f.coeff (k - j) * h.coeff j else 0 := fun j _ => by
        by_cases hjk : j ≤ k
        · simp only [hjk, ↓reduceIte]
          by_cases hlt : k - j < f.natDegree + 1
          · have hrep : (∑ i ∈ Finset.range (f.natDegree + 1), if i + j = k then f.coeff i * h.coeff j else 0) =
                ∑ i ∈ Finset.range (f.natDegree + 1), if i = k - j then f.coeff (k - j) * h.coeff j else 0 :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hi : i = k - j
                · subst hi; have heq : k - j + j = k := by omega
                  simp only [heq, ↓reduceIte]
                · have hne : i + j ≠ k := by omega
                  simp only [hi, hne, ↓reduceIte]
            rw [hrep]; simp [hlt]
          · have hfc0 : f.coeff (k - j) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hfc0, zero_mul]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : i + j ≠ k := by rw [Finset.mem_range] at hi; omega
            simp [hne]
        · simp only [hjk, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i + j ≠ k := by omega
          simp [hne]
      rw [Finset.sum_congr rfl hinner]
      -- Now match `∑ j ∈ range (h.natDegree + 1), if j ≤ k then f.coeff (k - j) * h.coeff j else 0`
      -- with `∑ a ∈ range (k + 1), f.coeff a * h.coeff (k - a)`!
      let M := max (h.natDegree + 1) (k + 1)
      have hL : (∑ a ∈ Finset.range (k + 1), f.coeff a * h.coeff (k - a)) =
          ∑ j ∈ Finset.range (k + 1), f.coeff (k - j) * h.coeff j := by
        rw [← Finset.sum_range_reflect (fun j => f.coeff (k - j) * h.coeff j) (k + 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        have h1 : k - (k + 1 - 1 - a) = a := by omega
        have h2 : k + 1 - 1 - a = k - a := by omega
        rw [h1, h2]
      rw [hL]
      have hpad1 : (∑ j ∈ Finset.range (k + 1), f.coeff (k - j) * h.coeff j) =
          ∑ j ∈ Finset.range M, if j ≤ k then f.coeff (k - j) * h.coeff j else 0 := by
        symm
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range M).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      have hpad2 : (∑ j ∈ Finset.range (h.natDegree + 1), if j ≤ k then f.coeff (k - j) * h.coeff j else 0) =
          ∑ j ∈ Finset.range M, if j ≤ k then f.coeff (k - j) * h.coeff j else 0 := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hnj => ?_
        rw [Finset.mem_range] at hnj
        have hhc0 : h.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hhc0]
      rw [hpad1, hpad2]
    have hstep1 : ∑ k ∈ Finset.range N, (f * h).coeff k * m' (t + k) =
        ∑ k ∈ Finset.range N,
          ∑ j ∈ Finset.range (h.natDegree + 1),
            ∑ i ∈ Finset.range (f.natDegree + 1),
              if i + j = k then f.coeff i * h.coeff j * m' (t + k) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoeff k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi hj
    by_cases hlt : i + j < N
    · have hterm : ∀ k ∈ Finset.range N,
          (if i + j = k then f.coeff i * h.coeff j * m' (t + k) else 0) =
          if k = i + j then f.coeff i * h.coeff j * m' (t + (i + j)) else 0 := fun k _ => by
        by_cases hk : k = i + j
        · subst hk; simp
        · have hne : i + j ≠ k := Ne.symm hk; simp [hk, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hlt, ↓reduceIte]
      have hidx : t + (i + j) = t + j + i := by omega
      rw [hidx]; ring
    · -- Since `i + j ≥ N > (f * h).natDegree`, either `f = 0` or `h = 0`!
      have hzero_term : f.coeff i * h.coeff j = 0 := by
        by_cases hf0 : f = 0
        · simp [hf0]
        · by_cases hh0 : h = 0
          · simp [hh0]
          · exfalso
            have hdeg := Polynomial.natDegree_mul hf0 hh0
            omega
      have hsum0 : (∑ k ∈ Finset.range N, if i + j = k then f.coeff i * h.coeff j * m' (t + k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hzero_term]; simp
      rw [hsum0]
      symm
      calc h.coeff j * (f.coeff i * m' (t + j + i))
          = (f.coeff i * h.coeff j) * m' (t + j + i) := by ring
        _ = 0 := by rw [hzero_term, zero_mul]
  rw [hexpand ((f * h).natDegree + 1) (Nat.lt_succ_self _)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hf (t + j), mul_zero]

/-- **Frobenius–Kronecker Decomposition (Square/Wide Case `na ≤ nb`):**
If `r < na ≤ nb` and `Matrix.rank (hankelMat na nb m) ≤ r`, then `m` is annihilated by
`universalHankelAnnihilator r` on every window `t` with `t + deg(P_r) < (na + nb - 1) - r`! -/
private theorem hankel_annihilated_by_P_le {na nb r : ℕ} (hle : na ≤ nb) (hra : r < na)
    {m : Fin (na + nb - 1) → ZMod 2} (hrk : Matrix.rank (hankelMat na nb m) ≤ r) :
    ∀ (t : ℕ) (ht : t + (universalHankelAnnihilator r).natDegree + r < na + nb - 1),
      ∑ i : Fin ((universalHankelAnnihilator r).natDegree + 1),
        (universalHankelAnnihilator r).coeff i.val *
          m ⟨t + i.val, by have := i.isLt; omega⟩ = 0 := by
  -- First construct the order-`k` (`k ≤ r`) recurrence sequence `m'` and tail error `δ`!
  let R : Fin na → (Fin nb → ZMod 2) := fun i j => hankelMat na nb m i j
  let rowSpace : Submodule (ZMod 2) (Fin nb → ZMod 2) := Submodule.span (ZMod 2) (Set.range R)
  have hrow_rk : Module.finrank (ZMod 2) rowSpace ≤ r := by
    rwa [finrank_rowSpace_eq_matrixRank]
  let S : ℕ → Submodule (ZMod 2) (Fin nb → ZMod 2) := fun k =>
    Submodule.span (ZMod 2) (Set.image R { i : Fin na | i.val < k })
  have hex_dep : ∃ (k : ℕ) (hk : k ≤ r), R ⟨k, by omega⟩ ∈ S k := by
    by_contra hall
    push Not at hall
    have hS_rk : ∀ j : ℕ, j ≤ r + 1 → Module.finrank (ZMod 2) (S j) = j := by
      intro j hj
      induction j with
      | zero =>
          have hbot : S 0 = ⊥ := by
            apply le_antisymm _ bot_le
            rw [Submodule.span_le]
            rintro _ ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
          rw [hbot, finrank_bot]
      | succ k ih =>
          have hSk_eq : S (k + 1) = S k ⊔ Submodule.span (ZMod 2) {R ⟨k, by omega⟩} := by
            unfold S
            rw [← Submodule.span_union]
            congr 1
            ext v
            simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩
              by_cases hik : i.val < k
              · exact Or.inl ⟨i, hik, rfl⟩
              · right; congr 1; exact Fin.ext (by dsimp; omega)
            · rintro (⟨i, hi, rfl⟩ | rfl)
              · exact ⟨i, by omega, rfl⟩
              · exact ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩
          have hnot : R ⟨k, by omega⟩ ∉ S k := hall k (by omega)
          have hne : R ⟨k, by omega⟩ ≠ 0 := fun h => hnot (h ▸ (S k).zero_mem)
          have hinf : S k ⊓ Submodule.span (ZMod 2) {R ⟨k, by omega⟩} = ⊥ := by
            apply le_antisymm _ bot_le
            intro x ⟨hxS, hxr⟩
            rcases Submodule.mem_span_singleton.mp hxr with ⟨c, rfl⟩
            rcases z2_eq_zero_or_one c with rfl | rfl
            · simp
            · rw [one_smul] at hxS; exact absurd hxS hnot
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq (S k)
            (Submodule.span (ZMod 2) {R ⟨k, by omega⟩})
          rw [← hSk_eq, hinf, finrank_bot, add_zero, finrank_span_singleton hne, ih (by omega)] at hsum
          exact hsum
    have hSr1_le : S (r + 1) ≤ rowSpace := Submodule.span_mono (Set.image_subset_range _ _)
    have hmono := Submodule.finrank_mono hSr1_le
    rw [hS_rk (r + 1) le_rfl] at hmono
    omega
  classical
  set k : ℕ := Nat.find hex_dep
  obtain ⟨hk_le, hRk_mem⟩ := Nat.find_spec hex_dep
  change k ≤ r at hk_le
  have hmin_k : ∀ (j : ℕ) (hj : j < k), R ⟨j, by omega⟩ ∉ S j := by
    intro j hj hmem
    exact Nat.find_min hex_dep hj ⟨by omega, hmem⟩
  -- Express `R k = ∑_{a < k} c a • R a`!
  have hSk_eq_range : S k = Submodule.span (ZMod 2) (Set.range fun a : Fin k => R ⟨a.val, by omega⟩) := by
    unfold S; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.val, by omega⟩, a.isLt, rfl⟩
  rw [hSk_eq_range, Submodule.mem_span_range_iff_exists_fun] at hRk_mem
  rcases hRk_mem with ⟨c, hc⟩
  -- Linear independence of `R 0, ..., R (k - 1)`!
  have hR_indep : ∀ α : Fin k → ZMod 2, (∑ a : Fin k, α a • R ⟨a.val, by omega⟩) = 0 → ∀ a : Fin k, α a = 0 := by
    intro α hsum
    -- Backward strong induction on `a.val` from `k - 1` down to `0`!
    have hback : ∀ d : ℕ, ∀ a : Fin k, k - 1 - a.val = d → α a = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
          intro a ha
          by_contra hne
          have hα1 : α a = 1 := by
            rcases z2_eq_zero_or_one (α a) with h0 | h1
            · exact absurd h0 hne
            · exact h1
          have hRa_eq : R ⟨a.val, by omega⟩ =
              ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.val < a.val), α b • R ⟨b.val, by omega⟩ := by
            have hrest : ∀ b : Fin k, a.val < b.val → α b = 0 := fun b hb =>
              ih (k - 1 - b.val) (by omega) b rfl
            have hsplit : (∑ b : Fin k, α b • R ⟨b.val, by omega⟩) =
                R ⟨a.val, by omega⟩ +
                ∑ b ∈ Finset.univ.filter (fun b : Fin k => b.val < a.val), α b • R ⟨b.val, by omega⟩ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hα1, one_smul]
              congr 1
              symm
              refine Finset.sum_subset (fun b hb => Finset.mem_erase.mpr
                ⟨fun he => by rw [he] at hb; simp at hb, Finset.mem_univ b⟩) fun b hb hnf => ?_
              have hne_a : b ≠ a := (Finset.mem_erase.mp hb).1
              have hgt : a.val < b.val := by
                have hnotlt : ¬ b.val < a.val := fun hlt => hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩)
                have hne_v : b.val ≠ a.val := fun h => hne_a (Fin.ext h)
                omega
              rw [hrest b hgt, zero_smul]
            rw [hsplit] at hsum
            funext j
            have hj := congrFun hsum j
            simp only [Pi.add_apply, Pi.zero_apply] at hj
            exact z2_eq_of_add_eq_zero hj
          apply hmin_k a.val a.isLt
          rw [hRa_eq]
          exact Submodule.sum_mem _ fun b hb =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b.val, by omega⟩, (Finset.mem_filter.mp hb).2, rfl⟩)
    intro a; exact hback (k - 1 - a.val) a rfl
  -- Define the infinite order-`k` recurrence sequence `m' : ℕ → ZMod 2` via `hankelRec`!
  let m' : ℕ → ZMod 2 := hankelRec k (fun a => m ⟨a.val, by have := a.isLt; omega⟩) c
  have hm'_lt : ∀ t : ℕ, ∀ ht : t < k, m' t = m ⟨t, by omega⟩ :=
    fun t ht => hankelRec_lt _ c ht
  have hm'_rec : ∀ t : ℕ, m' (t + k) = ∑ a : Fin k, c a * m' (t + a.val) :=
    fun t => hankelRec_add _ c t
  -- Check `m' t = m t` for all `t < k + nb`!
  have hm'_agree : ∀ t : ℕ, ∀ ht : t < k + nb, m' t = m ⟨t, by omega⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro ht
        by_cases hlt : t < k
        · exact hm'_lt t hlt
        · have ht_eq : t = (t - k) + k := by omega
          have hj_lt : t - k < nb := by omega
          conv_lhs => rw [ht_eq, hm'_rec]
          have hrow_j := congrFun hc ⟨t - k, hj_lt⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R, hankelMat] at hrow_j
          change ∑ i : Fin k, c i * m ⟨i.val + (t - k), _⟩ = m ⟨k + (t - k), _⟩ at hrow_j
          have hLHS : (∑ a : Fin k, c a * m' (t - k + a.val)) =
              ∑ a : Fin k, c a * m ⟨a.val + (t - k), by have := a.isLt; omega⟩ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [ih (t - k + a.val) (by have := a.isLt; omega) (by have := a.isLt; omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
          rw [hLHS, hrow_j]
          congr 1; exact Fin.ext (by dsimp; omega)
  -- Define tail discrepancy `δ : Fin (na + nb - 1) → ZMod 2` and prove `δ t = 0` for `t < na + nb - 1 - (r - k)`!
  let N := na + nb - 1
  let δ : Fin N → ZMod 2 := fun t => m t + m' t.val
  have hδ_zero : ∀ t : Fin N, t.val < N - (r - k) → δ t = 0 := by
    by_contra hall
    push Not at hall
    have hex_t : ∃ t : ℕ, ∃ ht : t < N - (r - k), δ ⟨t, by omega⟩ ≠ 0 := by
      rcases hall with ⟨t, hlt, hne⟩; exact ⟨t.val, hlt, hne⟩
    let t₀ : ℕ := Nat.find hex_t
    obtain ⟨ht₀_lt, hδ_t₀_ne⟩ := Nat.find_spec hex_t
    have hδ_t₀_one : δ ⟨t₀, by omega⟩ = 1 := by
      rcases z2_eq_zero_or_one (δ ⟨t₀, by omega⟩) with h0 | h1
      · exact absurd h0 hδ_t₀_ne
      · exact h1
    have hδ_lt : ∀ t : ℕ, ∀ ht : t < t₀, δ ⟨t, by omega⟩ = 0 := by
      intro t ht
      by_contra hne
      exact Nat.find_min hex_t ht ⟨by omega, hne⟩
    have ht₀_ge : k + nb ≤ t₀ := by
      by_contra hlt
      apply hδ_t₀_ne
      change m ⟨t₀, by omega⟩ + m' t₀ = 0
      rw [hm'_agree t₀ (by omega), z2_add_self]
    -- Build `s := N - t₀` residual row vectors `v_p ∈ rowSpace` (`k + s > r`)!
    let s : ℕ := N - t₀
    have hks_gt : r < k + s := by omega
    let v : Fin s → (Fin nb → ZMod 2) := fun p =>
      R ⟨t₀ - nb + 1 + p.val, by have := p.isLt; omega⟩ +
      ∑ a : Fin k, c a • R ⟨t₀ - nb + 1 + p.val - k + a.val, by have := p.isLt; have := a.isLt; omega⟩
    have hv_mem : ∀ p : Fin s, v p ∈ rowSpace := fun p =>
      rowSpace.add_mem (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    have hv_eval : ∀ (p : Fin s) (j : Fin nb),
        v p j = δ ⟨(t₀ - nb + 1 + p.val) + j.val, by have := p.isLt; have := j.isLt; omega⟩ +
          ∑ a : Fin k, c a * δ ⟨(t₀ - nb + 1 + p.val - k + a.val) + j.val,
            by have := p.isLt; have := a.isLt; have := j.isLt; omega⟩ := by
      intro p j
      simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R, hankelMat, δ]
      have hrec_ij : m' ((t₀ - nb + 1 + p.val) + j.val) =
          ∑ a : Fin k, c a * m' ((t₀ - nb + 1 + p.val - k + a.val) + j.val) := by
        have heq : (t₀ - nb + 1 + p.val) + j.val = (t₀ - nb + 1 + p.val - k + j.val) + k := by omega
        rw [heq, hm'_rec]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 2; omega
      have hsum_split : (∑ a : Fin k, c a * (m ⟨t₀ - nb + 1 + p.val - k + a.val + j.val,
            by have := p.isLt; have := a.isLt; have := j.isLt; omega⟩ +
            m' (t₀ - nb + 1 + p.val - k + a.val + j.val))) =
          (∑ a : Fin k, c a * m ⟨t₀ - nb + 1 + p.val - k + a.val + j.val,
            by have := p.isLt; have := a.isLt; have := j.isLt; omega⟩) +
          ∑ a : Fin k, c a * m' (t₀ - nb + 1 + p.val - k + a.val + j.val) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsum_split, ← hrec_ij]
      have h2 := z2_add_self (m' ((t₀ - nb + 1 + p.val) + j.val))
      calc m ⟨t₀ - nb + 1 + p.val + j.val, _⟩ + ∑ a : Fin k, c a * m ⟨t₀ - nb + 1 + p.val - k + a.val + j.val, _⟩
          = (m ⟨t₀ - nb + 1 + p.val + j.val, _⟩ + ∑ a : Fin k, c a * m ⟨t₀ - nb + 1 + p.val - k + a.val + j.val, _⟩) +
            (m' (t₀ - nb + 1 + p.val + j.val) + m' (t₀ - nb + 1 + p.val + j.val)) := by rw [h2, add_zero]
        _ = _ := by ring
    have hv_zero_lt : ∀ (p : Fin s) (j : Fin nb), (t₀ - nb + 1 + p.val) + j.val < t₀ → v p j = 0 := by
      intro p j hlt
      rw [hv_eval p j, hδ_lt _ hlt, zero_add]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hδ_lt _ (by have := a.isLt; omega), mul_zero]
    have hv_diag : ∀ p : Fin s, v p ⟨nb - 1 - p.val, by have := p.isLt; omega⟩ = 1 := by
      intro p
      rw [hv_eval p ⟨nb - 1 - p.val, by have := p.isLt; omega⟩]
      have hidx : (⟨(t₀ - nb + 1 + p.val) + (nb - 1 - p.val), by have := p.isLt; omega⟩ : Fin N) =
          ⟨t₀, by omega⟩ := Fin.ext (by have := p.isLt; dsimp; omega)
      have htail : (∑ a : Fin k, c a * δ ⟨(t₀ - nb + 1 + p.val - k + a.val) + (nb - 1 - p.val),
          by have := p.isLt; have := a.isLt; omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hδ_lt _ (by have := p.isLt; have := a.isLt; omega), mul_zero]
      rw [hidx, hδ_t₀_one, htail, add_zero]
    -- Define the injective linear map `T : (Fin k ⊕ Fin s → ZMod 2) →ₗ rowSpace`!
    let T : (Fin k ⊕ Fin s → ZMod 2) →ₗ[ZMod 2] rowSpace :=
      { toFun := fun w =>
          ⟨(∑ a : Fin k, w (Sum.inl a) • R ⟨a.val, by omega⟩) +
            (∑ p : Fin s, w (Sum.inr p) • v p),
            rowSpace.add_mem
              (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
              (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hv_mem p))⟩
        map_add' := fun w₁ w₂ => by
          apply Subtype.ext; funext j
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Submodule.coe_add, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun r' w => by
          apply Subtype.ext; funext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul_of_tower,
            Pi.add_apply, Finset.sum_apply, Finset.mul_sum, mul_add]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hw0 : (∑ a : Fin k, w (Sum.inl a) • R ⟨a.val, by omega⟩) +
          (∑ p : Fin s, w (Sum.inr p) • v p) = 0 := congrArg Subtype.val hw
      -- Step 1: `w (Sum.inl a) = 0` for all `a : Fin k`!
      have hl_zero : ∀ a : Fin k, w (Sum.inl a) = 0 := by
        let g : ℕ → ZMod 2 := fun j => ∑ a : Fin k, w (Sum.inl a) * m' (a.val + j)
        have hg_lt : ∀ j : ℕ, j < k → g j = 0 := by
          intro j hj
          have hcol := congrFun hw0 ⟨j, by omega⟩
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
          have hv0 : (∑ p : Fin s, w (Sum.inr p) * v p ⟨j, by omega⟩) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [hv_zero_lt p ⟨j, by omega⟩ (by have := p.isLt; dsimp; omega), mul_zero]
          rw [hv0, add_zero] at hcol
          have hgeq : g j = ∑ a : Fin k, w (Sum.inl a) * R ⟨a.val, by omega⟩ ⟨j, by omega⟩ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [R, hankelMat]
            rw [hm'_agree (a.val + j) (by have := a.isLt; omega)]
          rw [hgeq, hcol]
        have hg_all : ∀ j : ℕ, g j = 0 := by
          intro j
          induction j using Nat.strong_induction_on with
          | ind j ih =>
              by_cases hjk : j < k
              · exact hg_lt j hjk
              · have hrec_g : g j = ∑ q : Fin k, c q * g (j - k + q.val) := by
                  simp only [g, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  have hidx : a.val + j = (a.val + (j - k)) + k := by omega
                  rw [hidx, hm'_rec, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  have hidx2 : a.val + (j - k) + q.val = a.val + (j - k + q.val) := by omega
                  rw [hidx2]; ring
                rw [hrec_g]
                refine Finset.sum_eq_zero fun q _ => ?_
                rw [ih (j - k + q.val) (by have := q.isLt; omega), mul_zero]
        apply hR_indep (fun a => w (Sum.inl a))
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, R, hankelMat]
        have hgeq : (∑ a : Fin k, w (Sum.inl a) * m ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩) = g j.val := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hm'_agree (a.val + j.val) (by have := a.isLt; have := j.isLt; omega)]
        rw [hgeq, hg_all j.val]
      -- Step 2: `w (Sum.inr p) = 0` for all `p : Fin s` by backward induction on `p`!
      have hv_sum0 : (∑ p : Fin s, w (Sum.inr p) • v p) = 0 := by
        have h1 : (∑ a : Fin k, w (Sum.inl a) • R ⟨a.val, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hl_zero a, zero_smul]
        rwa [h1, zero_add] at hw0
      have hr_zero : ∀ p : Fin s, w (Sum.inr p) = 0 := by
        have hback : ∀ d : ℕ, ∀ p : Fin s, s - 1 - p.val = d → w (Sum.inr p) = 0 := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih =>
              intro p hp
              let jp : Fin nb := ⟨nb - 1 - p.val, by have := p.isLt; omega⟩
              have hcol := congrFun hv_sum0 jp
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
              have hterm : ∀ q : Fin s, w (Sum.inr q) * v q jp =
                  if q = p then w (Sum.inr p) else 0 := fun q => by
                by_cases hqp : q = p
                · subst hqp; simp [jp, hv_diag q]
                · simp only [hqp, ↓reduceIte]
                  by_cases hlt : q.val < p.val
                  · rw [hv_zero_lt q jp (by have := p.isLt; have := q.isLt; dsimp [jp]; omega), mul_zero]
                  · have hgt : p.val < q.val := by have : q.val ≠ p.val := fun h => hqp (Fin.ext h); omega
                    rw [ih (s - 1 - q.val) (by omega) q rfl, zero_mul]
              simp_rw [hterm] at hcol
              simpa using hcol
        intro p; exact hback (s - 1 - p.val) p rfl
      funext x
      cases x with
      | inl a => exact hl_zero a
      | inr p => exact hr_zero p
    have hcard_le := LinearMap.finrank_le_finrank_of_injective hT_inj
    have hdom : Module.finrank (ZMod 2) (Fin k ⊕ Fin s → ZMod 2) = k + s := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  -- Now construct the monic annihilator `f(X) = X^k + ∑_{a < k} c a • X^a` of degree `k ≤ r`!
  let f : Polynomial (ZMod 2) :=
    Polynomial.X ^ k + ∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val
  have hf_deg_lt : (∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val).degree < (k : WithBot ℕ) := by
    apply (Polynomial.degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (k : WithBot ℕ) from WithBot.bot_lt_coe k)]
    intro a _
    calc (Polynomial.C (c a) * Polynomial.X ^ a.val).degree
        ≤ (Polynomial.C (c a)).degree + (Polynomial.X ^ a.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (a.val : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ = (a.val : WithBot ℕ) := zero_add _
      _ < (k : WithBot ℕ) := WithBot.coe_lt_coe.mpr a.isLt
  have hf_monic : f.Monic := Polynomial.monic_X_pow_add hf_deg_lt
  have hf_deg : f.natDegree = k := by
    have h1 : (Polynomial.X ^ k : Polynomial (ZMod 2)).natDegree = k := Polynomial.natDegree_X_pow k
    by_cases hsum0 : (∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val) = 0
    · simp [f, hsum0]
    · have hlt : (∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val).natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt hsum0).mpr hf_deg_lt
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact hlt), h1]
  have hf_coeff : ∀ i : ℕ, f.coeff i =
      if hi : i < k then c ⟨i, hi⟩ else if i = k then 1 else 0 := by
    intro i
    have hsc : (∑ a : Fin k, Polynomial.C (c a) * Polynomial.X ^ a.val).coeff i =
        ∑ a : Fin k, (Polynomial.C (c a) * Polynomial.X ^ a.val).coeff i := by
      simp [← Polynomial.lcoeff_apply]
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsc, Polynomial.coeff_C_mul]
    by_cases hik : i < k
    · have hne : i ≠ k := by omega
      simp only [hik, hne, ↓reduceDIte, ↓reduceIte, zero_add]
      have hterm : ∀ a : Fin k, c a * (if i = a.val then (1 : ZMod 2) else 0) =
          if a = ⟨i, hik⟩ then c ⟨i, hik⟩ else 0 := fun a => by
        by_cases ha : a = ⟨i, hik⟩
        · subst ha; simp
        · have hne' : i ≠ a.val := fun h => ha (Fin.ext h.symm)
          simp [ha, hne']
      simp_rw [hterm]; simp
    · simp only [hik, ↓reduceDIte]
      have hsum0 : (∑ a : Fin k, c a * if i = a.val then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne' : i ≠ a.val := by have := a.isLt; omega
        simp [hne']
      rw [hsum0, add_zero]
  have hf_ann : ∀ t : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * m' (t + i) = 0 := by
    intro t
    rw [hf_deg, Finset.sum_range_succ, hf_coeff k]
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul]
    have hsum : (∑ i ∈ Finset.range k, f.coeff i * m' (t + i)) =
        ∑ a : Fin k, c a * m' (t + a.val) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => f.coeff i * m' (t + i)) k]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hf_coeff a.val]; simp [a.isLt]
    rw [hsum, ← hm'_rec t, z2_add_self]
  -- Since `f ∣ P_r`, `P_r` annihilates `m'`!
  obtain ⟨h, hP_eq⟩ := dvd_universalHankelAnnihilator hf_monic.ne_zero (by omega : f.natDegree ≤ r)
  have hP_ann : ∀ t : ℕ, ∑ i ∈ Finset.range ((universalHankelAnnihilator r).natDegree + 1),
      (universalHankelAnnihilator r).coeff i * m' (t + i) = 0 := by
    intro t; rw [hP_eq]; exact seq_annihilated_by_mul hf_ann t
  -- Finally, for any `t` with `t + deg(P_r) + r < na + nb - 1`, `m (t + i) = m' (t + i)` on the window!
  intro t ht
  have hcongr : ∑ i : Fin ((universalHankelAnnihilator r).natDegree + 1),
      (universalHankelAnnihilator r).coeff i.val * m ⟨t + i.val, by have := i.isLt; omega⟩ =
      ∑ i : Fin ((universalHankelAnnihilator r).natDegree + 1),
        (universalHankelAnnihilator r).coeff i.val * m' (t + i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    have hδ0 : δ ⟨t + i.val, by omega⟩ = 0 := hδ_zero ⟨t + i.val, by omega⟩ (by dsimp [N]; omega)
    have hmeq : m ⟨t + i.val, by omega⟩ = m' (t + i.val) := z2_eq_of_add_eq_zero hδ0
    rw [hmeq]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i => (universalHankelAnnihilator r).coeff i * m' (t + i)), hP_ann t]

/-- Symmetric version removing `na ≤ nb` via matrix transpose! -/
private theorem hankel_annihilated_by_P {na nb r : ℕ} (hra : r < na) (hrb : r < nb)
    {m : Fin (na + nb - 1) → ZMod 2} (hrk : Matrix.rank (hankelMat na nb m) ≤ r) :
    ∀ (t : ℕ) (ht : t + (universalHankelAnnihilator r).natDegree + r < na + nb - 1),
      ∑ i : Fin ((universalHankelAnnihilator r).natDegree + 1),
        (universalHankelAnnihilator r).coeff i.val *
          m ⟨t + i.val, by have := i.isLt; omega⟩ = 0 := by
  by_cases hle : na ≤ nb
  · exact hankel_annihilated_by_P_le hle hra hrk
  · have hle' : nb ≤ na := by omega
    let m' : Fin (nb + na - 1) → ZMod 2 := fun idx => m ⟨idx.val, by have := idx.isLt; omega⟩
    have hrk' : Matrix.rank (hankelMat nb na m') ≤ r := by
      have htr : hankelMat nb na m' = (hankelMat na nb m)ᵀ := by
        ext i j; simp only [hankelMat, m', Matrix.transpose_apply]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [htr, Matrix.rank_transpose]; exact hrk
    intro t ht
    have h := hankel_annihilated_by_P_le hle' hrb hrk' t (by omega)
    simpa [m'] using h

/-- **Theorem 55.3A (`hankel_span_dim_le_D`):**
For ALL `na, nb, r : ℕ` with `r < na` and `r < nb`,
$$\dim_{\mathbb{F}_2} \mathrm{span}\{m : \mathrm{rk}(H_{n_a, n_b}(m)) \le r\} \;\le\; D(r) \;=\; 2^{r+1} + r - 2.$$ -/
theorem hankel_span_dim_le_D {na nb r : ℕ} (hra : r < na) (hrb : r < nb) :
    Module.finrank (ZMod 2) (hankelLowRankSpan na nb r) ≤ D_hankel r := by
  set N := na + nb - 1
  by_cases hND : N ≤ D_hankel r
  · calc Module.finrank (ZMod 2) (hankelLowRankSpan na nb r)
        ≤ Module.finrank (ZMod 2) (Fin N → ZMod 2) := Submodule.finrank_le _
      _ = N := Module.finrank_fin_fun (ZMod 2)
      _ ≤ D_hankel r := hND
  · -- Construct the surjective convolution linear map `Φ : (Fin N → ZMod 2) →ₗ (Fin (N - D(r)) → ZMod 2)`!
    let P := universalHankelAnnihilator r
    set dP := P.natDegree
    have hdP : dP = 2 ^ (r + 1) - 2 := universalHankelAnnihilator_natDegree r
    have hD_eq : dP + r = D_hankel r := by
      unfold D_hankel; rw [hdP]
      have hge : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hP_lead : P.coeff dP = 1 := universalHankelAnnihilator_monic r
    set M := N - D_hankel r
    let Φ : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
      { toFun := fun m t =>
          ∑ i : Fin (dP + 1),
            P.coeff i.val * m ⟨t.val + i.val, by have := t.isLt; have := i.isLt; omega⟩
        map_add' := fun m₁ m₂ => by
          funext t; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c m => by
          funext t
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    -- Every rank-`≤ r` Hankel mask lies in `ker Φ`!
    have hspan_le_ker : hankelLowRankSpan na nb r ≤ LinearMap.ker Φ := by
      rw [hankelLowRankSpan, Submodule.span_le]
      intro m hm
      funext t
      have ht_bound : t.val + (universalHankelAnnihilator r).natDegree + r < na + nb - 1 := by
        have htlt : t.val < M := t.isLt
        have hM_def : M = N - D_hankel r := rfl
        have hN_def : N = na + nb - 1 := rfl
        have hdP_def : dP = (universalHankelAnnihilator r).natDegree := rfl
        omega
      exact hankel_annihilated_by_P hra hrb hm t.val ht_bound
    -- `Φ` is SURJECTIVE (explicit triangular right-inverse since `P` is monic)!
    have hΦ_surj : Function.Surjective Φ := by
      intro y
      let f_rec : ℕ → ZMod 2 := hankelRightInv dP M P y
      let m : Fin N → ZMod 2 := fun j => f_rec j.val
      refine ⟨m, ?_⟩
      funext t
      have ht_val : f_rec (t.val + dP) =
          y t + ∑ i : Fin dP, P.coeff i.val * f_rec (t.val + i.val) := by
        dsimp only [f_rec]
        rw [hankelRightInv]
        have h1 : ¬ t.val + dP < dP := by omega
        have h2 : t.val + dP - dP < M := by have := t.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have hidx : (⟨t.val + dP - dP, h2⟩ : Fin M) = t := Fin.ext (by dsimp; omega)
        rw [hidx]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : t.val + dP - dP + i.val = t.val + i.val := by omega
        rw [hsub]
      change ∑ i : Fin (dP + 1), P.coeff i.val * f_rec (t.val + i.val) = y t
      rw [Fin.sum_univ_castSucc, Fin.val_last, hP_lead, one_mul, ht_val]
      simp only [Fin.val_castSucc]
      have h2 := z2_add_self (∑ i : Fin dP, P.coeff i.val * f_rec (t.val + i.val))
      calc (∑ i : Fin dP, P.coeff i.val * f_rec (t.val + i.val)) +
            (y t + ∑ i : Fin dP, P.coeff i.val * f_rec (t.val + i.val))
          = y t + ((∑ i : Fin dP, P.coeff i.val * f_rec (t.val + i.val)) +
            ∑ i : Fin dP, P.coeff i.val * f_rec (t.val + i.val)) := by ring
        _ = y t := by rw [h2, add_zero]
    have hrange_top : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
    have hrk_null := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hrange_top, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk_null
    have hmono : Module.finrank (ZMod 2) (hankelLowRankSpan na nb r) ≤
        Module.finrank (ZMod 2) (LinearMap.ker Φ) := Submodule.finrank_mono hspan_le_ker
    have hMN : M + D_hankel r = N := Nat.sub_add_cancel (by omega)
    omega

/-! ## Section 6: Infinite-Family Super-`2n` Multiplicative Complexity Theorems for `Mul_n` -/

/-! ### 6.1 Core Algebra of `polyMulZ2Asym`, `mulQuadMask`, Exact Polar Rank `2 * rk(H)`, & Ambient Finrank -/

/-- `ZMod 2`-valued asymmetric polynomial multiplication `𝔽₂[t]_{<na} × 𝔽₂[t]_{<nb} → 𝔽₂[t]_{<na+nb-1}`. -/
def polyMulZ2Asym (na nb : ℕ) (x : Fin (na + nb) → ZMod 2) (k : Fin (na + nb - 1)) : ZMod 2 :=
  ∑ i : Fin na, ∑ j : Fin nb,
    if i.val + j.val = k.val then x (Fin.castAdd nb i) * x (Fin.natAdd na j) else 0

/-- `ZMod 2`-valued symmetric polynomial multiplication `𝔽₂[t]_{<n} × 𝔽₂[t]_{<n} → 𝔽₂[t]_{<2n-1}`. -/
def polyMulZ2 (n : ℕ) (x : Fin (n + n) → ZMod 2) (k : Fin (2 * n - 1)) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val + j.val = k.val then x (Fin.castAdd n i) * x (Fin.natAdd n j) else 0

theorem polyMulZ2Asym_eq_boolToZ2 (na nb : ℕ) (x : Fin (na + nb) → ZMod 2) (k : Fin (na + nb - 1)) :
    polyMulZ2Asym na nb x k = boolToZ2 (polyMulF2Asym na nb (vecZ2ToBool x) k) := by
  unfold polyMulZ2Asym polyMulF2Asym vecZ2ToBool
  rw [boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [boolToZ2_z2ToBool]

theorem polyMulZ2_eq_boolToZ2 (n : ℕ) (x : Fin (n + n) → ZMod 2) (k : Fin (2 * n - 1)) :
    polyMulZ2 n x k = boolToZ2 (polyMulF2 n (vecZ2ToBool x) k) := by
  unfold polyMulZ2 polyMulF2 vecZ2ToBool
  rw [boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [boolToZ2_z2ToBool]

/-- Linear combination of output coordinates of `polyMulZ2Asym na nb` weighted by mask `m`. -/
def mulQuadMask (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) : Z2Fun (na + nb) :=
  fun x => ∑ k : Fin (na + nb - 1), m k * polyMulZ2Asym na nb x k

/-- Linear map `m ↦ mulQuadMask na nb m`. -/
def mulQuadMaskLM (na nb : ℕ) : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] Z2Fun (na + nb) where
  toFun := mulQuadMask na nb
  map_add' m₁ m₂ := by
    funext x; simp [mulQuadMask, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by
    funext x; simp only [mulQuadMask, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

theorem mulQuadMask_eq_bilinear (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) (x : Fin (na + nb) → ZMod 2) :
    mulQuadMask na nb m x =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelMat na nb m i j * (x (Fin.castAdd nb i) * x (Fin.natAdd na j)) := by
  unfold mulQuadMask polyMulZ2Asym hankelMat
  have h1 : (∑ k : Fin (na + nb - 1), m k *
      ∑ i : Fin na, ∑ j : Fin nb, if i.val + j.val = k.val then x (Fin.castAdd nb i) * x (Fin.natAdd na j) else 0) =
      ∑ k : Fin (na + nb - 1), ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = k.val then m k * (x (Fin.castAdd nb i) * x (Fin.natAdd na j)) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let k₀ : Fin (na + nb - 1) := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have hterm : ∀ k : Fin (na + nb - 1),
      (if i.val + j.val = k.val then m k * (x (Fin.castAdd nb i) * x (Fin.natAdd na j)) else 0) =
      if k = k₀ then m k₀ * (x (Fin.castAdd nb i) * x (Fin.natAdd na j)) else 0 := fun k => by
    by_cases hk : k = k₀
    · subst hk; simp [k₀]
    · have hne : i.val + j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hk, hne]
  simp_rw [hterm]; simp [k₀]

theorem mulQuadMask_mem_polySubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ polySubspace (na + nb) 2 := by
  have heq : mulQuadMask na nb m =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelMat na nb m i j •
          ((fun x : Fin (na + nb) → ZMod 2 => x (Fin.castAdd nb i)) *
           (fun x : Fin (na + nb) → ZMod 2 => x (Fin.natAdd na j))) := by
    funext x
    rw [mulQuadMask_eq_bilinear]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (mul_mem_polySubspace (coord_mem_affineSubspace _) (coord_mem_affineSubspace _))

theorem ambientSubspace_polyMulZ2Asym_eq (na nb : ℕ) :
    ambientSubspace (polyMulZ2Asym na nb) =
      affineSubspace (na + nb) ⊔ LinearMap.range (mulQuadMaskLM na nb) := by
  unfold ambientSubspace
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, ?_⟩
    funext x
    simp [mulQuadMaskLM, mulQuadMask, Pi.single_apply]
  · rintro _ ⟨m, rfl⟩
    have heq : mulQuadMaskLM na nb m = ∑ k : Fin (na + nb - 1), m k • (fun x => polyMulZ2Asym na nb x k) := by
      funext x; simp [mulQuadMaskLM, mulQuadMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem ambientSubspace_polyMulZ2Asym_le_poly2 (na nb : ℕ) :
    ambientSubspace (polyMulZ2Asym na nb) ≤ polySubspace (na + nb) 2 := by
  rw [ambientSubspace_polyMulZ2Asym_eq]
  apply sup_le (polySubspace_mono (by omega))
  rintro _ ⟨m, rfl⟩
  exact mulQuadMask_mem_polySubspace na nb m

theorem polarForm_mulQuadMask (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2)
    (x y : Fin (na + nb) → ZMod 2) :
    polarForm (mulQuadMask na nb m) x y =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelMat na nb m i j *
          (x (Fin.castAdd nb i) * y (Fin.natAdd na j) + x (Fin.natAdd na j) * y (Fin.castAdd nb i)) := by
  rw [polarForm_eq_polarVal (mulQuadMask_mem_polySubspace na nb m)]
  unfold polarVal
  simp only [mulQuadMask_eq_bilinear, Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := z2_add_self
  calc hankelMat na nb m i j * ((x (Fin.castAdd nb i) + y (Fin.castAdd nb i)) *
          (x (Fin.natAdd na j) + y (Fin.natAdd na j))) +
        hankelMat na nb m i j * (x (Fin.castAdd nb i) * x (Fin.natAdd na j)) +
        hankelMat na nb m i j * (y (Fin.castAdd nb i) * y (Fin.natAdd na j))
      = hankelMat na nb m i j * (x (Fin.castAdd nb i) * y (Fin.natAdd na j) +
          x (Fin.natAdd na j) * y (Fin.castAdd nb i)) +
        (hankelMat na nb m i j * (x (Fin.castAdd nb i) * x (Fin.natAdd na j)) +
         hankelMat na nb m i j * (x (Fin.castAdd nb i) * x (Fin.natAdd na j))) +
        (hankelMat na nb m i j * (y (Fin.castAdd nb i) * y (Fin.natAdd na j)) +
         hankelMat na nb m i j * (y (Fin.castAdd nb i) * y (Fin.natAdd na j))) := by ring
    _ = hankelMat na nb m i j * (x (Fin.castAdd nb i) * y (Fin.natAdd na j) +
          x (Fin.natAdd na j) * y (Fin.castAdd nb i)) := by rw [h2, h2, add_zero, add_zero]

/-- **Exact Alternating Rank = `2 * rk(H)` (`polarRank_mulQuadMask`):**
For EVERY `na, nb : ℕ` and mask `m : Fin (na + nb - 1) → ZMod 2`,
`polarRank (mulQuadMask na nb m) = 2 * Matrix.rank (hankelMat na nb m)`. -/
theorem polarRank_mulQuadMask (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    polarRank (mulQuadMask na nb m) = 2 * Matrix.rank (hankelMat na nb m) := by
  set H := hankelMat na nb m
  set q := mulQuadMask na nb m
  -- Build the linear isomorphism `ker (polarForm q) ≃ₗ ker Hᵀ.mulVecLin × ker H.mulVecLin`!
  have hmem_ker : ∀ x : Fin (na + nb) → ZMod 2,
      x ∈ LinearMap.ker (polarForm q) ↔
        (fun i : Fin na => x (Fin.castAdd nb i)) ∈ LinearMap.ker Hᵀ.mulVecLin ∧
        (fun j : Fin nb => x (Fin.natAdd na j)) ∈ LinearMap.ker H.mulVecLin := by
    intro x
    constructor
    · intro hx
      constructor
      · funext j
        have h := congrFun (congrArg DFunLike.coe hx) (Pi.single (Fin.natAdd na j) 1)
        change polarForm q x (Pi.single (Fin.natAdd na j) 1) = 0 at h
        rw [polarForm_mulQuadMask] at h
        have heval : (∑ i : Fin na, ∑ j' : Fin nb,
            H i j' * (x (Fin.castAdd nb i) * (Pi.single (Fin.natAdd na j) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.natAdd na j') +
              x (Fin.natAdd na j') * (Pi.single (Fin.natAdd na j) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.castAdd nb i))) =
            ∑ i : Fin na, H i j * x (Fin.castAdd nb i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne_ab : Fin.castAdd nb i ≠ Fin.natAdd na j := by
            intro he; have := congrArg Fin.val he; simp at this; omega
          have hinner : ∀ j' : Fin nb,
              H i j' * (x (Fin.castAdd nb i) * (Pi.single (Fin.natAdd na j) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.natAdd na j') +
                x (Fin.natAdd na j') * (Pi.single (Fin.natAdd na j) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.castAdd nb i)) =
              if j' = j then H i j * x (Fin.castAdd nb i) else 0 := fun j' => by
            rw [Pi.single_eq_of_ne hne_ab, mul_zero, add_zero]
            by_cases hjj : j' = j
            · subst hjj; simp
            · have hne : Fin.natAdd na j' ≠ Fin.natAdd na j := fun he =>
                hjj (Fin.ext (by have := congrArg Fin.val he; simp at this; omega))
              rw [Pi.single_eq_of_ne hne]; simp [hjj]
          simp_rw [hinner]; simp
        rw [heval] at h
        change (∑ i : Fin na, H i j * x (Fin.castAdd nb i)) = 0
        exact h
      · funext i
        have h := congrFun (congrArg DFunLike.coe hx) (Pi.single (Fin.castAdd nb i) 1)
        change polarForm q x (Pi.single (Fin.castAdd nb i) 1) = 0 at h
        rw [polarForm_mulQuadMask] at h
        have heval : (∑ i' : Fin na, ∑ j : Fin nb,
            H i' j * (x (Fin.castAdd nb i') * (Pi.single (Fin.castAdd nb i) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.natAdd na j) +
              x (Fin.natAdd na j) * (Pi.single (Fin.castAdd nb i) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.castAdd nb i'))) =
            ∑ j : Fin nb, H i j * x (Fin.natAdd na j) := by
          have houter : ∀ i' : Fin na,
              (∑ j : Fin nb, H i' j *
                (x (Fin.castAdd nb i') * (Pi.single (Fin.castAdd nb i) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.natAdd na j) +
                 x (Fin.natAdd na j) * (Pi.single (Fin.castAdd nb i) (1 : ZMod 2) : Fin (na + nb) → ZMod 2) (Fin.castAdd nb i'))) =
              if i' = i then ∑ j : Fin nb, H i j * x (Fin.natAdd na j) else 0 := fun i' => by
            by_cases hii : i' = i
            · subst hii
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne_ba : Fin.natAdd na j ≠ Fin.castAdd nb i' := by
                intro he; have := congrArg Fin.val he; simp at this; omega
              rw [Pi.single_eq_of_ne hne_ba, Pi.single_eq_same]; ring
            · simp only [hii, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne_ba : Fin.natAdd na j ≠ Fin.castAdd nb i := by
                intro he; have := congrArg Fin.val he; simp at this; omega
              have hne : Fin.castAdd nb i' ≠ Fin.castAdd nb i := fun he =>
                hii (Fin.ext (by have := congrArg Fin.val he; simp at this; omega))
              rw [Pi.single_eq_of_ne hne_ba, Pi.single_eq_of_ne hne]; simp
          simp_rw [houter]; simp
        rw [heval] at h
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
    · rintro ⟨ha, hb⟩
      refine LinearMap.ext fun y => ?_
      change polarForm q x y = 0
      rw [polarForm_mulQuadMask]
      have hsplit : (∑ i : Fin na, ∑ j : Fin nb,
          H i j * (x (Fin.castAdd nb i) * y (Fin.natAdd na j) + x (Fin.natAdd na j) * y (Fin.castAdd nb i))) =
          (∑ j : Fin nb, y (Fin.natAdd na j) * (∑ i : Fin na, H i j * x (Fin.castAdd nb i))) +
          (∑ i : Fin na, y (Fin.castAdd nb i) * (∑ j : Fin nb, H i j * x (Fin.natAdd na j))) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have h1 : (∑ j : Fin nb, y (Fin.natAdd na j) * (∑ i : Fin na, H i j * x (Fin.castAdd nb i))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrFun ha j
        change (∑ i : Fin na, H i j * x (Fin.castAdd nb i)) = 0 at hj
        rw [hj, mul_zero]
      have h2 : (∑ i : Fin na, y (Fin.castAdd nb i) * (∑ j : Fin nb, H i j * x (Fin.natAdd na j))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun hb i
        change (∑ j : Fin nb, H i j * x (Fin.natAdd na j)) = 0 at hi
        rw [hi, mul_zero]
      rw [h1, h2, add_zero]
  let e : LinearMap.ker (polarForm q) ≃ₗ[ZMod 2]
      LinearMap.ker Hᵀ.mulVecLin × LinearMap.ker H.mulVecLin :=
    { toFun := fun v =>
        (⟨fun i => v.1 (Fin.castAdd nb i), ((hmem_ker v.1).mp v.2).1⟩,
         ⟨fun j => v.1 (Fin.natAdd na j), ((hmem_ker v.1).mp v.2).2⟩)
      invFun := fun p =>
        ⟨fun idx => if h : idx.val < na then p.1.1 ⟨idx.val, h⟩ else p.2.1 ⟨idx.val - na, by have := idx.isLt; omega⟩,
         (hmem_ker _).mpr ⟨by
            have : (fun i : Fin na => if h : (Fin.castAdd nb i).val < na then p.1.1 ⟨(Fin.castAdd nb i).val, h⟩ else
                p.2.1 ⟨(Fin.castAdd nb i).val - na, by have := (Fin.castAdd nb i).isLt; omega⟩) = p.1.1 := by
              funext i; simp [i.isLt]
            rw [this]; exact p.1.2,
          by
            have : (fun j : Fin nb => if h : (Fin.natAdd na j).val < na then p.1.1 ⟨(Fin.natAdd na j).val, h⟩ else
                p.2.1 ⟨(Fin.natAdd na j).val - na, by have := j.isLt; omega⟩) = p.2.1 := by
              funext j
              have hnot : ¬ (Fin.natAdd na j).val < na := by simp
              simp only [hnot, ↓reduceDIte]
              exact congrArg p.2.1 (Fin.ext (by simp))
            rw [this]; exact p.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        apply Subtype.ext; funext idx
        by_cases h : idx.val < na
        · simp only [h, ↓reduceDIte]; congr 1
        · simp only [h, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext (by simp; omega))
      right_inv := fun p => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (Fin.natAdd na i).val < na := by simp
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2.1 (Fin.ext (by simp)) }
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (polarForm q)) =
      Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := by
    rw [e.finrank_eq, Module.finrank_prod]
  have hq_rn := LinearMap.finrank_range_add_finrank_ker (polarForm q)
  rw [Module.finrank_fin_fun] at hq_rn
  have hH_rn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [Module.finrank_fin_fun] at hH_rn
  have hHt_rn := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at hHt_rn
  have htr : Matrix.rank Hᵀ = Matrix.rank H := Matrix.rank_transpose H
  unfold polarRank Matrix.rank at htr ⊢
  omega

theorem mulQuadMask_eq_zero_of_mem_affine {na nb : ℕ} (ha : 1 ≤ na) (hb : 1 ≤ nb)
    {m : Fin (na + nb - 1) → ZMod 2}
    (hm : mulQuadMask na nb m ∈ affineSubspace (na + nb)) : m = 0 := by
  have hrk0 : polarRank (mulQuadMask na nb m) = 0 := polarRank_eq_zero_of_affine hm
  rw [polarRank_mulQuadMask] at hrk0
  have hH0 : Matrix.rank (hankelMat na nb m) = 0 := by omega
  have hrange_bot : LinearMap.range (hankelMat na nb m).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hH0
  funext k
  let i0 : Fin na := ⟨min k.val (na - 1), by omega⟩
  let j0 : Fin nb := ⟨k.val - min k.val (na - 1), by have := k.isLt; omega⟩
  have hij : i0.val + j0.val = k.val := by dsimp [i0, j0]; omega
  have hmem : (hankelMat na nb m).mulVecLin (Pi.single j0 1) ∈ (⊥ : Submodule (ZMod 2) _) :=
    hrange_bot ▸ LinearMap.mem_range_self _ (Pi.single j0 1)
  rw [Submodule.mem_bot] at hmem
  have hi := congrFun hmem i0
  have heval : ((hankelMat na nb m).mulVecLin (Pi.single j0 1)) i0 = hankelMat na nb m i0 j0 := by
    change (∑ j : Fin nb, hankelMat na nb m i0 j * (Pi.single j0 (1 : ZMod 2) : Fin nb → ZMod 2) j) = _
    simp [Pi.single_apply]
  rw [heval] at hi
  simpa [hankelMat, show (⟨i0.val + j0.val, _⟩ : Fin (na + nb - 1)) = k from Fin.ext hij] using hi

theorem finrank_ambientSubspace_polyMulZ2Asym {na nb : ℕ} (ha : 1 ≤ na) (hb : 1 ≤ nb) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulZ2Asym na nb)) = 2 * (na + nb) := by
  rw [ambientSubspace_polyMulZ2Asym_eq]
  have hinf : affineSubspace (na + nb) ⊓ LinearMap.range (mulQuadMaskLM na nb) = ⊥ := by
    apply le_antisymm _ bot_le
    rintro f ⟨haff, m, rfl⟩
    have hm0 := mulQuadMask_eq_zero_of_mem_affine ha hb haff
    simp [hm0]
  have hinj : Function.Injective (mulQuadMaskLM na nb) := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    change mulQuadMask na nb m = 0 at hm
    exact mulQuadMask_eq_zero_of_mem_affine ha hb (hm ▸ (affineSubspace (na + nb)).zero_mem)
  have hrng : Module.finrank (ZMod 2) (LinearMap.range (mulQuadMaskLM na nb)) = na + nb - 1 := by
    have h := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_fin_fun] at h; exact h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace (na + nb))
    (LinearMap.range (mulQuadMaskLM na nb))
  rw [hinf, finrank_bot, add_zero, finrank_affineSubspace, hrng] at hsum
  omega

theorem ambientSubspace_polyMulZ2_eq (n : ℕ) :
    ambientSubspace (polyMulZ2 n) = ambientSubspace (polyMulZ2Asym n n) := by
  unfold ambientSubspace
  congr 1; congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.val, by have := k.isLt; omega⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.val, by have := k.isLt; omega⟩, rfl⟩

theorem finrank_ambientSubspace_polyMulZ2 {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulZ2 n)) = (n + n) + 1 + (2 * n - 1) := by
  rw [ambientSubspace_polyMulZ2_eq, finrank_ambientSubspace_polyMulZ2Asym hn hn]
  omega

/-! ### 6.2 Master Pullback Dimension & Rank Bounds on Arbitrary Codimension-`c` Affine Subspaces -/

/-- Pullback of `polyMulZ2Asym na nb` along an affine map `x ↦ L x + t`. -/
def polyMulPullback {na nb d' : ℕ}
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2) : (Fin d' → ZMod 2) → Fin (na + nb - 1) → ZMod 2 :=
  fun x k => polyMulZ2Asym na nb (L x + t) k

theorem polyMulPullback_ambient_le_poly2 {na nb d' : ℕ}
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2) :
    ambientSubspace (polyMulPullback L t) ≤ polySubspace d' 2 := by
  apply sup_le (polySubspace_mono (by omega))
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have horig : (fun y => polyMulZ2Asym na nb y k) ∈ polySubspace (na + nb) 2 :=
    ambientSubspace_polyMulZ2Asym_le_poly2 na nb (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩))
  exact comp_affine_mem_polySubspace horig L t

/-- Linear map `f ↦ (fun i j => polarForm f (Pi.single i 1) (Pi.single j 1))` into `Fin d → Fin d → ZMod 2`. -/
def polarMatLM (d : ℕ) : Z2Fun d →ₗ[ZMod 2] (Fin d → Fin d → ZMod 2) where
  toFun f i j := polarForm f (Pi.single i 1) (Pi.single j 1)
  map_add' f g := by funext i j; simp [polarForm_add]
  map_smul' c f := by funext i j; simp [polarForm_smul]

theorem polarMatLM_eq_zero_iff {d : ℕ} (f : Z2Fun d) :
    polarMatLM d f = 0 ↔ polarForm f = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have hx : x = ∑ i : Fin d, x i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
    have hy : y = ∑ j : Fin d, y j • Pi.single j 1 := by funext k; simp [Pi.single_apply]
    change polarForm f x y = 0
    rw [hx, hy, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hij := congrFun (congrFun h i) j
    change polarForm f (Pi.single i 1) (Pi.single j 1) = 0 at hij
    rw [hij, mul_zero, mul_zero]
  · intro h; funext i j; simp [polarMatLM, h]

/-- Exact characterization of `ambientSubspace (polyMulPullback L t)`: every element is
`aff + (fun x => mulQuadMask na nb m (L x + t))`. -/
theorem ambientSubspace_polyMulPullback_eq {na nb d' : ℕ}
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2) :
    let ρ : Z2Fun (na + nb) →ₗ[ZMod 2] Z2Fun d' :=
      { toFun := fun f x => f (L x + t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ambientSubspace (polyMulPullback L t) =
      affineSubspace d' ⊔ LinearMap.range (ρ.comp (mulQuadMaskLM na nb)) := by
  intro ρ
  unfold ambientSubspace
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, ?_⟩
    funext x
    simp [ρ, mulQuadMaskLM, mulQuadMask, polyMulPullback, Pi.single_apply]
  · rintro _ ⟨m, rfl⟩
    have heq : (ρ.comp (mulQuadMaskLM na nb)) m = ∑ k : Fin (na + nb - 1), m k • (fun x => polyMulPullback L t x k) := by
      funext x; simp [ρ, mulQuadMaskLM, mulQuadMask, polyMulPullback, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Helper: if `S` is a set of `d × d` matrices over `ZMod 2` all of rank `≤ 2`, then EVERY
`M ∈ span S` has `Matrix.rank M ≤ 2 * finrank (span S)`! -/
theorem matrixRank_le_two_mul_finrank_span {d : ℕ}
    {S : Set (Fin d → Fin d → ZMod 2)}
    (hS : ∀ M ∈ S, Matrix.rank (Matrix.of M) ≤ 2)
    {M : Fin d → Fin d → ZMod 2}
    (hM : M ∈ Submodule.span (ZMod 2) S) :
    Matrix.rank (Matrix.of M) ≤ 2 * Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) := by
  classical
  have hex : ∃ k : ℕ, ∃ T : Finset (Fin d → Fin d → ZMod 2),
      T.card = k ∧ (↑T : Set _) ⊆ S ∧ M = ∑ s ∈ T, s := by
    induction hM using Submodule.span_induction with
    | mem s hs =>
        exact ⟨1, {s}, by simp, by simpa using hs, by simp⟩
    | zero =>
        exact ⟨0, ∅, by simp, by simp, by simp⟩
    | add x y _ _ ihx ihy =>
        rcases ihx with ⟨_, Tx, _, hTxS, rfl⟩
        rcases ihy with ⟨_, Ty, _, hTyS, rfl⟩
        refine ⟨(symmDiff Tx Ty).card, symmDiff Tx Ty, rfl, ?_, ?_⟩
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_symmDiff] at hs
          rcases hs with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hTxS h1
          · exact hTyS h2
        · funext i j
          simp only [Pi.add_apply, Finset.sum_apply]
          have hdisj1 : Disjoint (Tx \ Ty) (Tx ∩ Ty) :=
            Finset.disjoint_left.mpr fun s h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hdisj2 : Disjoint (Ty \ Tx) (Tx ∩ Ty) :=
            Finset.disjoint_left.mpr fun s h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
          have hdisj3 : Disjoint (Tx \ Ty) (Ty \ Tx) :=
            Finset.disjoint_left.mpr fun s h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          have hTx : (∑ s ∈ Tx, s i j) = (∑ s ∈ Tx \ Ty, s i j) + ∑ s ∈ Tx ∩ Ty, s i j := by
            rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
          have hTy : (∑ s ∈ Ty, s i j) = (∑ s ∈ Ty \ Tx, s i j) + ∑ s ∈ Tx ∩ Ty, s i j := by
            rw [← Finset.sum_union hdisj2, Finset.inter_comm, Finset.sdiff_union_inter]
          have hSD : (∑ s ∈ symmDiff Tx Ty, s i j) = (∑ s ∈ Tx \ Ty, s i j) + ∑ s ∈ Ty \ Tx, s i j := by
            rw [symmDiff_def, Finset.sum_union hdisj3]
          rw [hTx, hTy, hSD]
          have h2 := z2_add_self (∑ s ∈ Tx ∩ Ty, s i j)
          calc (∑ s ∈ Tx \ Ty, s i j) + (∑ s ∈ Tx ∩ Ty, s i j) +
                ((∑ s ∈ Ty \ Tx, s i j) + ∑ s ∈ Tx ∩ Ty, s i j)
              = (∑ s ∈ Tx \ Ty, s i j) + (∑ s ∈ Ty \ Tx, s i j) +
                ((∑ s ∈ Tx ∩ Ty, s i j) + ∑ s ∈ Tx ∩ Ty, s i j) := by ring
            _ = (∑ s ∈ Tx \ Ty, s i j) + ∑ s ∈ Ty \ Tx, s i j := by rw [h2, add_zero]
    | smul c x _ ihx =>
        rcases z2_eq_zero_or_one c with rfl | rfl
        · exact ⟨0, ∅, by simp, by simp, by simp⟩
        · simpa using ihx
  let k₀ : ℕ := Nat.find hex
  obtain ⟨T, hTcard, hTS, hMeq⟩ := Nat.find_spec hex
  let incl : (T → ZMod 2) →ₗ[ZMod 2] Submodule.span (ZMod 2) S :=
    { toFun := fun α => ⟨∑ s : T, α s • s.1,
        Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span (hTS s.2))⟩
      map_add' := fun α β => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        apply Subtype.ext; simp [Finset.smul_sum, mul_smul] }
  have hincl_inj : Function.Injective incl := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    by_contra hne
    have hex_s : ∃ s : T, α s = 1 := by
      by_contra hall; push Not at hall
      apply hne; funext s
      rcases z2_eq_zero_or_one (α s) with h0 | h1
      · exact h0
      · exact absurd h1 (hall s)
    let U : Finset (Fin d → Fin d → ZMod 2) := T.filter (fun s => ∃ h : s ∈ T, α ⟨s, h⟩ = 1)
    have hU_sub : U ⊆ T := Finset.filter_subset _ _
    have hU_ne : U.Nonempty := by
      rcases hex_s with ⟨⟨s, hs⟩, h1⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hs, h1⟩⟩
    have hU_sum : ∑ s ∈ U, s = 0 := by
      have h0 : ∑ s : T, α s • s.1 = 0 := congrArg Subtype.val hα
      have hUeq : ∑ s ∈ U, s = ∑ s : T, α s • s.1 := by
        rw [Finset.sum_filter, ← Finset.sum_attach (s := T), Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases z2_eq_zero_or_one (α s) with h0' | h1'
        · simp [h0']
        · simp [h1']
      rw [hUeq, h0]
    have hTU_card : (T \ U).card < k₀ := by
      have hdisj : Disjoint (T \ U) U :=
        Finset.disjoint_left.mpr fun s h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
      have hcard_add : (T \ U).card + U.card = T.card := by
        rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_of_subset hU_sub]
      have hpos : 0 < U.card := Finset.card_pos.mpr hU_ne
      omega
    have hTU_sum : M = ∑ s ∈ T \ U, s := by
      rw [hMeq]
      have hdisj : Disjoint (T \ U) U :=
        Finset.disjoint_left.mpr fun s h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
      have hsplit : ∑ s ∈ T, s = (∑ s ∈ T \ U, s) + ∑ s ∈ U, s := by
        rw [← Finset.sum_union hdisj, Finset.sdiff_union_of_subset hU_sub]
      rw [hsplit, hU_sum, add_zero]
    exact Nat.find_min hex hTU_card ⟨T \ U, rfl, (Finset.coe_subset.mpr Finset.sdiff_subset).trans hTS, hTU_sum⟩
  have hcard_le : T.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) := by
    have h := LinearMap.finrank_le_finrank_of_injective hincl_inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe T] at h
    exact h
  have hsubadd : ∀ U : Finset (Fin d → Fin d → ZMod 2), (↑U : Set _) ⊆ S →
      Matrix.rank (Matrix.of (∑ s ∈ U, s)) ≤ 2 * U.card := by
    intro U hUS
    induction U using Finset.induction_on with
    | empty =>
        change Module.finrank (ZMod 2) (LinearMap.range (0 : Matrix (Fin d) (Fin d) (ZMod 2)).mulVecLin) ≤ 0
        simp
    | @insert s U hs ih =>
        rw [Finset.sum_insert hs, Finset.card_insert_of_notMem hs]
        have hle_sup : LinearMap.range (Matrix.of (s + ∑ u ∈ U, u)).mulVecLin ≤
            LinearMap.range (Matrix.of s).mulVecLin ⊔ LinearMap.range (Matrix.of (∑ u ∈ U, u)).mulVecLin := by
          rintro _ ⟨v, rfl⟩
          have heq : (Matrix.of (s + ∑ u ∈ U, u)).mulVecLin v =
              (Matrix.of s).mulVecLin v + (Matrix.of (∑ u ∈ U, u)).mulVecLin v := by
            funext i
            change (∑ j : Fin d, (s i j + (∑ u ∈ U, u) i j) * v j) =
              (∑ j : Fin d, s i j * v j) + ∑ j : Fin d, (∑ u ∈ U, u) i j * v j
            simp [add_mul, Finset.sum_add_distrib]
          rw [heq]
          exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
        have h1 := Submodule.finrank_mono hle_sup
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range (Matrix.of s).mulVecLin) (LinearMap.range (Matrix.of (∑ u ∈ U, u)).mulVecLin)
        have hs2 : Matrix.rank (Matrix.of s) ≤ 2 := hS s (hUS (Finset.mem_insert_self s U))
        have hU2 : Matrix.rank (Matrix.of (∑ u ∈ U, u)) ≤ 2 * U.card :=
          ih (fun u hu => hUS (Finset.mem_insert_of_mem hu))
        unfold Matrix.rank at hs2 hU2 ⊢
        omega
  rw [hMeq]
  exact (hsubadd T hTS).trans (Nat.mul_le_mul_left 2 hcard_le)

/-- `polarRank f = Matrix.rank (Matrix.of (polarMatLM d f))`! -/
theorem polarRank_eq_matrixRank_polarMat {d : ℕ} (f : Z2Fun d) :
    polarRank f = Matrix.rank (Matrix.of (polarMatLM d f)) := by
  set M : Matrix (Fin d) (Fin d) (ZMod 2) := Matrix.of (polarMatLM d f)
  -- `ker (polarForm f) = ker M.mulVecLin`!
  have hker_eq : LinearMap.ker (polarForm f) = LinearMap.ker M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      funext i
      have hi := congrFun (congrArg DFunLike.coe hv) (Pi.single i 1)
      change polarForm f v (Pi.single i 1) = 0 at hi
      have hv_sum : v = ∑ j : Fin d, v j • Pi.single j 1 := by funext k; simp [Pi.single_apply]
      have heval : M.mulVecLin v i = polarForm f v (Pi.single i 1) := by
        conv_rhs => rw [hv_sum, map_sum]
        simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, polarMatLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun j _ => by rw [polarForm_symm, mul_comm]
      simp [heval, hi]
    · intro hv
      refine LinearMap.ext fun y => ?_
      have hy : y = ∑ i : Fin d, y i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
      have hv_sum : v = ∑ j : Fin d, v j • Pi.single j 1 := by funext k; simp [Pi.single_apply]
      change polarForm f v y = 0
      rw [hy, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have hi := congrFun hv i
      have heval : polarForm f v (Pi.single i 1) = M.mulVecLin v i := by
        conv_lhs => rw [hv_sum, map_sum]
        simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, polarMatLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun j _ => by rw [polarForm_symm, mul_comm]
      simp [heval, hi]
  have h1 := LinearMap.finrank_range_add_finrank_ker (polarForm f)
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker_eq] at h1
  unfold polarRank Matrix.rank
  omega

/-- **Master Pullback Package (`polyMulPullback_bounds`):**
For ANY injective affine map `x ↦ L x + t` into `Fin (na + nb) → ZMod 2` of codimension `c`
(`d' + c = na + nb`):
  1. `finrank (ambientSubspace (polyMulPullback L t)) ≥ (d' + 1) + (na + nb - 1) - finrank (hankelLowRankSpan na nb c)`
  2. For EVERY `R : ℕ`, `finrank (Vtrap (ambientSubspace (polyMulPullback L t)) R) ≤ (d' + 1) + finrank (hankelLowRankSpan na nb (R / 2 + c))`
  3. For EVERY `u ∈ Vstar (ambientSubspace (polyMulPullback L t))`, `polarRank u ≤ 2 * finrank (hankelLowRankSpan na nb (1 + c))`. -/
theorem polyMulPullback_bounds {na nb d' c : ℕ}
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2)
    (hLinj : Function.Injective L) (hcod : d' + c = na + nb) :
    let A := ambientSubspace (polyMulPullback L t)
    (d' + 1) + (na + nb - 1) ≤ Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) (hankelLowRankSpan na nb c) ∧
    (∀ R : ℕ, Module.finrank (ZMod 2) (Vtrap A R) ≤
      (d' + 1) + Module.finrank (ZMod 2) (hankelLowRankSpan na nb (R / 2 + c))) ∧
    (∀ u ∈ Vstar A, polarRank u ≤ 2 * Module.finrank (ZMod 2) (hankelLowRankSpan na nb (1 + c))) := by
  intro A
  let ρ : Z2Fun (na + nb) →ₗ[ZMod 2] Z2Fun d' :=
    { toFun := fun f x => f (L x + t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hA_eq : A = affineSubspace d' ⊔ LinearMap.range (ρ.comp (mulQuadMaskLM na nb)) :=
    ambientSubspace_polyMulPullback_eq L t
  have hA_quad : A ≤ polySubspace d' 2 := polyMulPullback_ambient_le_poly2 L t
  let Ψ : (Fin (na + nb - 1) → ZMod 2) →ₗ[ZMod 2] (Fin d' → Fin d' → ZMod 2) :=
    (polarMatLM d').comp (ρ.comp (mulQuadMaskLM na nb))
  have hrank_interlace : ∀ (m : Fin (na + nb - 1) → ZMod 2) (R : ℕ),
      polarRank (ρ (mulQuadMask na nb m)) ≤ R → m ∈ hankelLowRankSpan na nb (R / 2 + c) := by
    intro m R hrk
    change polarRank (fun x => mulQuadMask na nb m (L x + t)) ≤ R at hrk
    have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := c)
      (mulQuadMask_mem_polySubspace na nb m) L t hLinj (by omega)
    rw [polarRank_mulQuadMask] at hint
    have hmrk : Matrix.rank (hankelMat na nb m) ≤ R / 2 + c := by omega
    exact Submodule.subset_span hmrk
  have hfinrank_split : ∀ (V : Submodule (ZMod 2) (Z2Fun d')),
      affineSubspace d' ≤ V → V ≤ A →
      Module.finrank (ZMod 2) V = (d' + 1) + Module.finrank (ZMod 2) (LinearMap.range ((polarMatLM d').comp V.subtype)) := by
    intro V hAffV hVA
    have hrn := LinearMap.finrank_range_add_finrank_ker ((polarMatLM d').comp V.subtype)
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker ((polarMatLM d').comp V.subtype)) = d' + 1 := by
      let e : LinearMap.ker ((polarMatLM d').comp V.subtype) ≃ₗ[ZMod 2] affineSubspace d' :=
        { toFun := fun v => ⟨v.1.1,
            (polarForm_eq_zero_iff_mem_affine (hA_quad (hVA v.1.2))).mp ((polarMatLM_eq_zero_iff v.1.1).mp v.2)⟩
          invFun := fun a => ⟨⟨a.1, hAffV a.2⟩,
            (polarMatLM_eq_zero_iff a.1).mpr ((polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) a.2)).mpr a.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, finrank_affineSubspace]
    omega
  have hpart1 : (d' + 1) + (na + nb - 1) ≤
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) (hankelLowRankSpan na nb c) := by
    have hA_split := hfinrank_split A le_sup_left le_rfl
    have hrng_eq : LinearMap.range ((polarMatLM d').comp A.subtype) = LinearMap.range Ψ := by
      apply le_antisymm
      · rintro _ ⟨⟨f, hf⟩, rfl⟩
        rw [hA_eq] at hf
        rcases Submodule.mem_sup.mp hf with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
        refine ⟨m, ?_⟩
        change polarMatLM d' (ρ (mulQuadMask na nb m)) = polarMatLM d' (aff + ρ (mulQuadMask na nb m))
        rw [map_add, (polarMatLM_eq_zero_iff aff).mpr
          ((polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff), zero_add]
      · rintro _ ⟨m, rfl⟩
        exact ⟨⟨ρ (mulQuadMask na nb m), hA_eq ▸ Submodule.mem_sup_right ⟨m, rfl⟩⟩, rfl⟩
    have hker_le : LinearMap.ker Ψ ≤ hankelLowRankSpan na nb c := by
      intro m hm
      change polarMatLM d' (ρ (mulQuadMask na nb m)) = 0 at hm
      have hrk0 : polarRank (ρ (mulQuadMask na nb m)) = 0 := by
        unfold polarRank
        rw [(polarMatLM_eq_zero_iff _).mp hm, LinearMap.range_zero, finrank_bot]
      have h0 := hrank_interlace m 0 hrk0.le
      simpa using h0
    have hΨ_rn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_fin_fun] at hΨ_rn
    have hker_rk := Submodule.finrank_mono hker_le
    rw [hrng_eq] at hA_split
    omega
  have hVtrap_rng : ∀ R : ℕ,
      LinearMap.range ((polarMatLM d').comp (Vtrap A R).subtype) ≤
        (hankelLowRankSpan na nb (R / 2 + c)).map Ψ := by
    intro R
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    change polarMatLM d' f ∈ (hankelLowRankSpan na nb (R / 2 + c)).map Ψ
    induction hf using Submodule.span_induction with
    | mem g hg =>
        rcases hg with ⟨hgA, hgrk⟩
        rw [hA_eq] at hgA
        rcases Submodule.mem_sup.mp hgA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
        have hpol_eq : polarForm (aff + ρ (mulQuadMask na nb m)) = polarForm (ρ (mulQuadMask na nb m)) := by
          rw [polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff, zero_add]
        have hrk_m : polarRank (ρ (mulQuadMask na nb m)) ≤ R := by
          unfold polarRank at hgrk ⊢; rwa [← hpol_eq]
        refine ⟨m, hrank_interlace m R hrk_m, ?_⟩
        funext i j
        change polarForm (ρ (mulQuadMask na nb m)) (Pi.single i 1) (Pi.single j 1) =
          polarForm (aff + ρ (mulQuadMask na nb m)) (Pi.single i 1) (Pi.single j 1)
        rw [hpol_eq]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul a x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ a ihx
  have hpart2 : ∀ R : ℕ, Module.finrank (ZMod 2) (Vtrap A R) ≤
      (d' + 1) + Module.finrank (ZMod 2) (hankelLowRankSpan na nb (R / 2 + c)) := by
    intro R
    have hsplit := hfinrank_split (Vtrap A R) (affineSubspace_le_Vtrap le_sup_left R) (Vtrap_le A R)
    have h1 := Submodule.finrank_mono (hVtrap_rng R)
    have h2 : Module.finrank (ZMod 2) ((hankelLowRankSpan na nb (R / 2 + c)).map Ψ) ≤
        Module.finrank (ZMod 2) (hankelLowRankSpan na nb (R / 2 + c)) := by
      let Ψ' := Ψ.comp (hankelLowRankSpan na nb (R / 2 + c)).subtype
      have hr : LinearMap.range Ψ' = (hankelLowRankSpan na nb (R / 2 + c)).map Ψ := by
        ext y; simp [Ψ']
      rw [← hr]
      have hrn := LinearMap.finrank_range_add_finrank_ker Ψ'
      omega
    omega
  have hpart3 : ∀ u ∈ Vstar A, polarRank u ≤ 2 * Module.finrank (ZMod 2) (hankelLowRankSpan na nb (1 + c)) := by
    intro u hu
    let S : Set (Fin d' → Fin d' → ZMod 2) :=
      { M | ∃ f ∈ A, polarRank f ≤ 2 ∧ polarMatLM d' f = M }
    have hS_rk : ∀ M ∈ S, Matrix.rank (Matrix.of M) ≤ 2 := by
      rintro M ⟨f, _, hfrk, rfl⟩
      rwa [← polarRank_eq_matrixRank_polarMat f]
    have hu_span : polarMatLM d' u ∈ Submodule.span (ZMod 2) S := by
      induction hu using Submodule.span_induction with
      | mem f hf => exact Submodule.subset_span ⟨f, hf.1, hf.2, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
      | smul a x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ a ihx
    have hspan_le : Submodule.span (ZMod 2) S ≤ (hankelLowRankSpan na nb (1 + c)).map Ψ := by
      rw [Submodule.span_le]
      rintro M ⟨f, hfA, hfrk, rfl⟩
      have hmem : polarMatLM d' f ∈ LinearMap.range ((polarMatLM d').comp (Vtrap A 2).subtype) :=
        ⟨⟨f, Submodule.subset_span ⟨hfA, hfrk⟩⟩, rfl⟩
      exact hVtrap_rng 2 hmem
    have hspan_rk : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) ≤
        Module.finrank (ZMod 2) (hankelLowRankSpan na nb (1 + c)) := by
      have h1 := Submodule.finrank_mono hspan_le
      have h2 : Module.finrank (ZMod 2) ((hankelLowRankSpan na nb (1 + c)).map Ψ) ≤
          Module.finrank (ZMod 2) (hankelLowRankSpan na nb (1 + c)) := by
        let Ψ' := Ψ.comp (hankelLowRankSpan na nb (1 + c)).subtype
        have hr : LinearMap.range Ψ' = (hankelLowRankSpan na nb (1 + c)).map Ψ := by
          ext y; simp [Ψ', LinearMap.mem_range, Submodule.mem_map]
        rw [← hr]
        have hrn := LinearMap.finrank_range_add_finrank_ker Ψ'
        omega
      omega
    rw [polarRank_eq_matrixRank_polarMat u]
    exact (matrixRank_le_two_mul_finrank_span hS_rk hu_span).trans (Nat.mul_le_mul_left 2 hspan_rk)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 6.3 Unbounded Slack for Binary Polynomial Multiplication (`MC(Mul_n) - 2n → +∞`) -/

/-- Explicit iterative codimension tower `t_0 = 0`, `t_{j+1} = t_j + D(1 + t_j) + 1`. -/
def codimTower : ℕ → ℕ
  | 0 => 0
  | j + 1 => codimTower j + D_hankel (1 + codimTower j) + 1

/-- Explicit constructive threshold `N₀(k)` certifying `MC(Mul_n) ≥ 2n + k` for ALL `n ≥ N₀(k)`. -/
def unboundedSlackN0 (k : ℕ) : ℕ :=
  let tk := codimTower k
  let rTrap := D_hankel (1 + tk) + 2 + tk
  max (rTrap + 1) ((D_hankel tk + D_hankel rTrap + 3) / 2)

private theorem codimTower_mono {a b : ℕ} (h : a ≤ b) : codimTower a ≤ codimTower b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by simp [codimTower]; omega)

/-- Backward induction certifying `SlackClosed (s + 1)` at every affine subspace of codimension
`≤ codimTower (k - s)` for `n ≥ unboundedSlackN0 k`! -/
private theorem polyMulPullback_slackClosed_tower (k n : ℕ) (hn : unboundedSlackN0 k ≤ n) :
    ∀ (s : ℕ), s ≤ k →
      ∀ (d' c : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2))
        (t : Fin (n + n) → ZMod 2),
        Function.Injective L → d' + c = n + n → c ≤ codimTower (k - s) →
        SlackClosed (s + 1) (polyMulPullback (na := n) (nb := n) L t) := by
  intro s
  induction s with
  | zero =>
      intro _ d' c L t hLinj hcod hc
      have htk : c ≤ codimTower k := by simpa using hc
      set tk := codimTower k
      set R_min := 2 * D_hankel (1 + tk)
      set R_trap := R_min + 4
      set rTrap := D_hankel (1 + tk) + 2 + tk
      have hN0_1 : rTrap + 1 ≤ n := (le_max_left _ _).trans hn
      have hN0_2 : (D_hankel tk + D_hankel rTrap + 3) / 2 ≤ n := (le_max_right _ _).trans hn
      have hD_lt : D_hankel tk + D_hankel rTrap < n + n - 1 := by omega
      have hbounds := polyMulPullback_bounds (na := n) (nb := n) L t hLinj hcod
      have hc_lt : c < n := by omega
      have h1c_lt : 1 + c < n := by
        have hD1 : 1 ≤ D_hankel (1 + tk) := by
          have := D_hankel_mono (show 1 ≤ 1 + tk by omega)
          rw [D_hankel_one] at this; omega
        omega
      have hrT_lt : R_trap / 2 + c < n := by omega
      have hDc : Module.finrank (ZMod 2) (hankelLowRankSpan n n c) ≤ D_hankel tk :=
        (hankel_span_dim_le_D hc_lt hc_lt).trans (D_hankel_mono htk)
      have hD1c : Module.finrank (ZMod 2) (hankelLowRankSpan n n (1 + c)) ≤ D_hankel (1 + tk) :=
        (hankel_span_dim_le_D h1c_lt h1c_lt).trans (D_hankel_mono (by omega))
      have hDrT : Module.finrank (ZMod 2) (hankelLowRankSpan n n (R_trap / 2 + c)) ≤ D_hankel rTrap :=
        (hankel_span_dim_le_D hrT_lt hrT_lt).trans (D_hankel_mono (by omega))
      apply slackClosed1_of_rankBounded_qtrap (polyMulPullback L t)
        (polyMulPullback_ambient_le_poly2 L t) R_min R_trap (by omega) le_rfl
      · intro u hu _ _
        refine ⟨u, Or.inl rfl, (hbounds.2.2 u hu).trans ?_⟩
        exact Nat.mul_le_mul_left 2 hD1c
      · have h1 := hbounds.1
        have h2 := hbounds.2.1 R_trap
        omega
  | succ s ih =>
      intro hsk d' c L t hLinj hcod hc
      set tj := codimTower (k - (s + 1))
      have ht_le : tj ≤ codimTower k := codimTower_mono (by omega)
      have hN0_1 : D_hankel (1 + codimTower k) + 2 + codimTower k + 1 ≤ n := (le_max_left _ _).trans hn
      have hN0_2 : (D_hankel (codimTower k) + D_hankel (D_hankel (1 + codimTower k) + 2 + codimTower k) + 3) / 2 ≤ n :=
        (le_max_right _ _).trans hn
      have hbounds := polyMulPullback_bounds (na := n) (nb := n) L t hLinj hcod
      have hc_lt : c < n := by omega
      have h1c_lt : 1 + c < n := by
        have hD1 : 1 ≤ D_hankel (1 + codimTower k) := by
          have := D_hankel_mono (show 1 ≤ 1 + codimTower k by omega)
          rw [D_hankel_one] at this; omega
        omega
      have hDc : Module.finrank (ZMod 2) (hankelLowRankSpan n n c) ≤ D_hankel (codimTower k) :=
        (hankel_span_dim_le_D hc_lt hc_lt).trans (D_hankel_mono (hc.trans ht_le))
      have hD1c : Module.finrank (ZMod 2) (hankelLowRankSpan n n (1 + c)) ≤ D_hankel (1 + tj) :=
        (hankel_span_dim_le_D h1c_lt h1c_lt).trans (D_hankel_mono (by omega))
      have hproper : ¬ ambientSubspace (polyMulPullback L t) ≤ Vstar (ambientSubspace (polyMulPullback L t)) := by
        intro hle
        have hmono := Submodule.finrank_mono hle
        have h1 := hbounds.1
        have h2 := hbounds.2.1 2
        have hD_lt : D_hankel (codimTower k) + D_hankel (D_hankel (1 + codimTower k) + 2 + codimTower k) < n + n - 1 := by
          omega
        have hD1_le : D_hankel (1 + tj) ≤ D_hankel (D_hankel (1 + codimTower k) + 2 + codimTower k) :=
          D_hankel_mono (by
            have hD1 : 1 ≤ D_hankel (1 + codimTower k) := by
              have := D_hankel_mono (show 1 ≤ 1 + codimTower k by omega)
              rw [D_hankel_one] at this; omega
            omega)
        have h2' : Module.finrank (ZMod 2) (Vstar (ambientSubspace (polyMulPullback L t))) ≤
            (d' + 1) + D_hankel (1 + tj) := by
          change Module.finrank (ZMod 2) (Vstar (ambientSubspace (polyMulPullback L t))) ≤
            (d' + 1) + Module.finrank (ZMod 2) (hankelLowRankSpan n n (1 + c)) at h2
          omega
        omega
      apply slackClosed_succ_of_homomorphism_drop (polyMulPullback L t)
        (polyMulPullback_ambient_le_poly2 L t) hproper
      intro u₁ hu₁ v₁ hv₁ huv_notA
      have hu₁_quad : u₁ ∈ polySubspace d' 2 :=
        polyMulPullback_ambient_le_poly2 L t (Vtrap_le _ 2 hu₁)
      have hu₁_not1 : ∃ x₀, u₁ x₀ = 0 := by
        by_contra hall
        push Not at hall
        have hu1 : u₁ = fun _ => 1 := by
          funext pt; rcases z2_eq_zero_or_one (u₁ pt) with h0 | h1
          · exact absurd h0 (hall pt)
          · exact h1
        apply huv_notA
        have : u₁ * v₁ = v₁ := by funext pt; simp [hu1]
        rw [this]; exact Vtrap_le _ 2 hv₁
      obtain ⟨d'', c', L', t', hdim', hcod', hL'inj, hzero'⟩ :=
        exists_lagrangian_affine_zero hu₁_quad hu₁_not1
      have hu₁_rk : polarRank u₁ ≤ 2 * D_hankel (1 + tj) :=
        (hbounds.2.2 u₁ hu₁).trans (Nat.mul_le_mul_left 2 hD1c)
      have hc'_le : c' ≤ D_hankel (1 + tj) + 1 := by omega
      refine ⟨d'', L', t', hL'inj, ?_, ?_⟩
      · have hprod0 : (fun x => (u₁ * v₁) (L' x + t')) = 0 := by
          funext x; simp [hzero' x]
        rw [hprod0]; exact Submodule.zero_mem _
      · have hcomp_eq : (fun x k => polyMulPullback L t (L' x + t') k) =
            polyMulPullback (L.comp L') (L t' + t) := by
          funext x k; simp [polyMulPullback, map_add, add_assoc]
        rw [hcomp_eq]
        have hks : k - s = (k - (s + 1)) + 1 := by omega
        have hc_total : c + c' ≤ codimTower (k - s) := by
          rw [hks, codimTower]; dsimp [tj] at hc hc'_le; omega
        exact fun {g'} z' => ih (by omega) d'' (c + c') (L.comp L') (L t' + t)
          (hLinj.comp hL'inj) (by omega) hc_total z'

/-- **Theorem 55.3D (`polyMulF2_mc_unbounded_slack` — Unbounded-Slack Lower Bound for `Mul_n`):**
For EVERY `k : ℕ`, there exists an explicit `N₀ : ℕ` (`unboundedSlackN0 k`) such that for EVERY
`n ≥ N₀` and EVERY unrestricted non-bilinear `AND/XOR/1` Boolean circuit `C : MCCircuit (n + n) (2 * n - 1)`
computing `polyMulF2 n`, **`2 * n + k ≤ C.mcSize`** (in fact `2 * n + k + 1 ≤ C.mcSize`)! -/
theorem polyMulF2_mc_unbounded_slack (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (C : MCCircuit (n + n) (2 * n - 1)), C.computes (polyMulF2 n) →
        2 * n + k ≤ C.mcSize := by
  refine ⟨unboundedSlackN0 k, fun n hn C hC => ?_⟩
  have hn1 : 1 ≤ n := by
    have h1 : D_hankel (1 + codimTower k) + 2 + codimTower k + 1 ≤ n := (le_max_left _ _).trans hn
    omega
  have hslack_pb : SlackClosed (k + 1) (polyMulPullback (na := n) (nb := n) LinearMap.id 0) :=
    polyMulPullback_slackClosed_tower k n hn k le_rfl (n + n) 0
      LinearMap.id 0 Function.injective_id (by omega) (by simp [codimTower])
  have hslack : SlackClosed (k + 1) (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) := by
    intro g z hz hA_le hW_rk
    have hA_eq : ambientSubspace (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) =
        ambientSubspace (polyMulPullback (na := n) (nb := n) LinearMap.id 0) := by
      have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
        funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
      rw [h1, ambientSubspace_polyMulZ2_eq]
      congr 1; funext x j; simp [polyMulPullback]
    rw [hA_eq] at hA_le hW_rk
    exact hslack_pb z hz hA_le hW_rk
  have hIndep : Module.finrank (ZMod 2)
      (ambientSubspace (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j))) =
      (n + n) + 1 + (2 * n - 1) := by
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1]; exact finrank_ambientSubspace_polyMulZ2 hn1
  have hmc := mc_ge_of_slackClosed (polyMulF2 n) hslack hIndep C hC
  omega

/-- Full-`B₂` transfer of Theorem 55.3D: `MC_{B₂}(Mul_n) - 2n → +∞`! -/
theorem polyMulF2_b2Circuit_unbounded_slack (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (C : B2Circuit (n + n) (2 * n - 1)), C.computes (polyMulF2 n) →
        2 * n + k ≤ C.nonlinearGateCount := by
  obtain ⟨N₀, hN₀⟩ := polyMulF2_mc_unbounded_slack k
  refine ⟨N₀, fun n hn C hC => ?_⟩
  let M := b2Circuit_to_mcCircuit C
  have hM : M.computes (polyMulF2 n) := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := hN₀ n hn M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ### 6.4 Exact Classification of `Q*(Mul_{na, nb})` (`D(1) = 3`) & Theorem 55.3B (`n ≥ 18`) -/

/-- The 3 rational place masks `C(0), C(∞), C(1)`, which span `hankelLowRankSpan na nb 1` whenever
`2 ≤ na` and `2 ≤ nb` (`hankelLowRankSpan_one_eq`). -/
def maskC0 (na nb : ℕ) : Fin (na + nb - 1) → ZMod 2 := fun k => if k.val = 0 then 1 else 0
def maskCInf (na nb : ℕ) : Fin (na + nb - 1) → ZMod 2 := fun k => if k.val = na + nb - 2 then 1 else 0
def maskC1 (na nb : ℕ) : Fin (na + nb - 1) → ZMod 2 := fun _ => 1

/-- Helper: any outer-product rank-`≤ 1` matrix `u_i * v_j` has `Matrix.rank ≤ 1`. -/
theorem matrixRank_outerProd_le_one {na nb : ℕ} (u : Fin na → ZMod 2) (v : Fin nb → ZMod 2) :
    Matrix.rank (Matrix.of fun i j => u i * v j : Matrix (Fin na) (Fin nb) (ZMod 2)) ≤ 1 := by
  let M : Matrix (Fin na) (Fin nb) (ZMod 2) := Matrix.of fun i j => u i * v j
  change Matrix.rank M ≤ 1
  unfold Matrix.rank
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span (ZMod 2) {u} := by
    rintro _ ⟨w, rfl⟩
    have heq : M.mulVecLin w = (∑ j : Fin nb, v j * w j) • u := by
      funext i
      simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  calc Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u}) := Submodule.finrank_mono hle
    _ ≤ 1 := by
        by_cases hu : u = 0
        · rw [hu, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton hu]

theorem hankelRank_maskC0_le_one (na nb : ℕ) : Matrix.rank (hankelMat na nb (maskC0 na nb)) ≤ 1 := by
  have heq : hankelMat na nb (maskC0 na nb) =
      Matrix.of (fun i j => (if i.val = 0 then (1 : ZMod 2) else 0) * (if j.val = 0 then (1 : ZMod 2) else 0)) := by
    ext i j; simp only [hankelMat, maskC0, Matrix.of_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [heq]; exact matrixRank_outerProd_le_one _ _

theorem hankelRank_maskCInf_le_one (na nb : ℕ) : Matrix.rank (hankelMat na nb (maskCInf na nb)) ≤ 1 := by
  have heq : hankelMat na nb (maskCInf na nb) =
      Matrix.of (fun i j => (if i.val = na - 1 then (1 : ZMod 2) else 0) *
        (if j.val = nb - 1 then (1 : ZMod 2) else 0)) := by
    ext i j; simp only [hankelMat, maskCInf, Matrix.of_apply]
    have hiLt := i.isLt; have hjLt := j.isLt
    by_cases hi : i.val = na - 1 <;> by_cases hj : j.val = nb - 1
    · have hsum : i.val + j.val = na + nb - 2 := by omega
      rw [show (if i.val + j.val = na + nb - 2 then (1 : ZMod 2) else 0) = 1 by simp [hsum]]
      simp [hi, hj]
    · have hsum : i.val + j.val ≠ na + nb - 2 := by omega
      rw [show (if i.val + j.val = na + nb - 2 then (1 : ZMod 2) else 0) = 0 by simp [hsum]]
      simp [hi, hj]
    · have hsum : i.val + j.val ≠ na + nb - 2 := by omega
      rw [show (if i.val + j.val = na + nb - 2 then (1 : ZMod 2) else 0) = 0 by simp [hsum]]
      simp [hi, hj]
    · have hsum : i.val + j.val ≠ na + nb - 2 := by omega
      rw [show (if i.val + j.val = na + nb - 2 then (1 : ZMod 2) else 0) = 0 by simp [hsum]]
      simp [hi, hj]
  rw [heq]; exact matrixRank_outerProd_le_one _ _

theorem hankelRank_maskC1_le_one (na nb : ℕ) : Matrix.rank (hankelMat na nb (maskC1 na nb)) ≤ 1 := by
  have heq : hankelMat na nb (maskC1 na nb) = Matrix.of (fun _ _ => (1 : ZMod 2) * (1 : ZMod 2)) := by
    ext i j; simp [hankelMat, maskC1]
  rw [heq]; exact matrixRank_outerProd_le_one _ _

/-- Exact classification of `hankelLowRankSpan na nb 1` (`2 ≤ na, 2 ≤ nb`):
`hankelLowRankSpan na nb 1 = span {maskC0, maskCInf, maskC1}`! -/
theorem hankelLowRankSpan_one_eq {na nb : ℕ} (ha : 2 ≤ na) (hb : 2 ≤ nb) :
    hankelLowRankSpan na nb 1 =
      Submodule.span (ZMod 2) {maskC0 na nb, maskCInf na nb, maskC1 na nb} := by
  set Q3 := Submodule.span (ZMod 2) {maskC0 na nb, maskCInf na nb, maskC1 na nb}
  have hle : Q3 ≤ hankelLowRankSpan na nb 1 := by
    rw [Submodule.span_le]
    rintro m (rfl | rfl | rfl)
    · exact Submodule.subset_span (hankelRank_maskC0_le_one na nb)
    · exact Submodule.subset_span (hankelRank_maskCInf_le_one na nb)
    · exact Submodule.subset_span (hankelRank_maskC1_le_one na nb)
  have hD : Module.finrank (ZMod 2) (hankelLowRankSpan na nb 1) ≤ 3 :=
    (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_one])
  -- Prove `finrank Q3 = 3` via injective map from `Fin 3 → ZMod 2`!
  let T : (Fin 3 → ZMod 2) →ₗ[ZMod 2] Q3 :=
    { toFun := fun v =>
        ⟨v 0 • maskC0 na nb + v 1 • maskCInf na nb + v 2 • maskC1 na nb,
          Q3.add_mem (Q3.add_mem (Q3.smul_mem _ (Submodule.subset_span (by simp)))
            (Q3.smul_mem _ (Submodule.subset_span (by simp))))
            (Q3.smul_mem _ (Submodule.subset_span (by simp)))⟩
      map_add' := fun u v => by apply Subtype.ext; funext k; simp [add_mul]; ring
      map_smul' := fun c v => by apply Subtype.ext; funext k; simp [mul_assoc] }
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : v 0 • maskC0 na nb + v 1 • maskCInf na nb + v 2 • maskC1 na nb = 0 :=
      congrArg Subtype.val hv
    have h1 := congrFun hv0 ⟨1, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, maskC0, maskCInf, maskC1,
      show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ na + nb - 2 by omega, ↓reduceIte, mul_zero,
      zero_add, mul_one] at h1
    have h0 := congrFun hv0 ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, maskC0, maskCInf, maskC1,
      h1, show (0 : ℕ) ≠ na + nb - 2 by omega, ↓reduceIte, mul_zero, add_zero, mul_one] at h0
    have hlast := congrFun hv0 ⟨na + nb - 2, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, maskC0, maskCInf, maskC1,
      h1, h0, show na + nb - 2 ≠ 0 by omega, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one] at hlast
    funext i; fin_cases i <;> assumption
  have hQ3_ge : 3 ≤ Module.finrank (ZMod 2) Q3 := by
    have h := LinearMap.finrank_le_finrank_of_injective hTinj
    rwa [Module.finrank_fin_fun] at h
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- Exact classification of `Vstar (ambientSubspace (polyMulZ2Asym na nb))` (`2 ≤ na, 2 ≤ nb`):
every `u ∈ Vstar` equals `aff + c₀ • mulQuadMask C0 + c_∞ • mulQuadMask CInf + c₁ • mulQuadMask C1`! -/
theorem mem_Vstar_polyMulZ2Asym_iff {na nb : ℕ} (ha : 2 ≤ na) (hb : 2 ≤ nb) (u : Z2Fun (na + nb)) :
    u ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)) ↔
      ∃ (aff : Z2Fun (na + nb)) (c₀ cInf c₁ : ZMod 2),
        aff ∈ affineSubspace (na + nb) ∧
        u = aff + mulQuadMask na nb (c₀ • maskC0 na nb + cInf • maskCInf na nb + c₁ • maskC1 na nb) := by
  have hspan3 : ∀ m ∈ Submodule.span (ZMod 2) ({maskC0 na nb, maskCInf na nb, maskC1 na nb} : Set _),
      ∃ c₀ cInf c₁ : ZMod 2, m = c₀ • maskC0 na nb + cInf • maskCInf na nb + c₁ • maskC1 na nb := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by simp⟩
        · exact ⟨0, 1, 0, by simp⟩
        · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add x y _ _ ihx ihy =>
        rcases ihx with ⟨a0, a1, a2, rfl⟩
        rcases ihy with ⟨b0, b1, b2, rfl⟩
        exact ⟨a0 + b0, a1 + b1, a2 + b2, by funext k; simp [add_mul]; ring⟩
    | smul s x _ ihx =>
        rcases ihx with ⟨a0, a1, a2, rfl⟩
        exact ⟨s * a0, s * a1, s * a2, by funext k; simp [mul_add, mul_assoc]⟩
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem f hf =>
        rcases hf with ⟨hfA, hfrk⟩
        rw [ambientSubspace_polyMulZ2Asym_eq] at hfA
        rcases Submodule.mem_sup.mp hfA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
        have hmrk : Matrix.rank (hankelMat na nb m) ≤ 1 := by
          have hrk_m : polarRank (mulQuadMask na nb m) ≤ 2 := by
            change polarRank (aff + mulQuadMask na nb m) ≤ 2 at hfrk
            have := polarRank_add_affine (mulQuadMask na nb m) haff
            rw [add_comm aff] at hfrk; omega
          rw [polarRank_mulQuadMask] at hrk_m; omega
        have hm_mem : m ∈ Submodule.span (ZMod 2) {maskC0 na nb, maskCInf na nb, maskC1 na nb} := by
          rw [← hankelLowRankSpan_one_eq ha hb]; exact Submodule.subset_span hmrk
        rcases hspan3 m hm_mem with ⟨c₀, cInf, c₁, rfl⟩
        exact ⟨aff, c₀, cInf, c₁, haff, rfl⟩
    | zero =>
        refine ⟨0, 0, 0, 0, (affineSubspace _).zero_mem, ?_⟩
        funext x; simp [mulQuadMask]
    | add x y _ _ ihx ihy =>
        rcases ihx with ⟨affx, a0, a1, a2, hax, rfl⟩
        rcases ihy with ⟨affy, b0, b1, b2, hay, rfl⟩
        refine ⟨affx + affy, a0 + b0, a1 + b1, a2 + b2, (affineSubspace _).add_mem hax hay, ?_⟩
        have hlin : mulQuadMask na nb ((a0 + b0) • maskC0 na nb + (a1 + b1) • maskCInf na nb + (a2 + b2) • maskC1 na nb) =
            mulQuadMask na nb (a0 • maskC0 na nb + a1 • maskCInf na nb + a2 • maskC1 na nb) +
            mulQuadMask na nb (b0 • maskC0 na nb + b1 • maskCInf na nb + b2 • maskC1 na nb) := by
          change mulQuadMaskLM na nb _ = mulQuadMaskLM na nb _ + mulQuadMaskLM na nb _
          rw [← map_add]; congr 1; funext k; simp [add_mul]; ring
        rw [hlin]; funext pt; simp only [Pi.add_apply]; ring
    | smul s x _ ihx =>
        rcases ihx with ⟨affx, a0, a1, a2, hax, rfl⟩
        refine ⟨s • affx, s * a0, s * a1, s * a2, (affineSubspace _).smul_mem s hax, ?_⟩
        have hlin : mulQuadMask na nb ((s * a0) • maskC0 na nb + (s * a1) • maskCInf na nb + (s * a2) • maskC1 na nb) =
            s • mulQuadMask na nb (a0 • maskC0 na nb + a1 • maskCInf na nb + a2 • maskC1 na nb) := by
          change mulQuadMaskLM na nb _ = s • mulQuadMaskLM na nb _
          rw [← map_smul]; congr 1; funext k; simp [mul_add, mul_assoc]
        rw [hlin]; funext pt; simp [mul_add]
  · rintro ⟨aff, c₀, cInf, c₁, haff, rfl⟩
    have h0 : mulQuadMask na nb (maskC0 na nb) ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)) := by
      refine Submodule.subset_span ⟨ambientSubspace_polyMulZ2Asym_eq na nb ▸ Submodule.mem_sup_right ⟨_, rfl⟩, ?_⟩
      rw [polarRank_mulQuadMask]; have := hankelRank_maskC0_le_one na nb; omega
    have hInf : mulQuadMask na nb (maskCInf na nb) ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)) := by
      refine Submodule.subset_span ⟨ambientSubspace_polyMulZ2Asym_eq na nb ▸ Submodule.mem_sup_right ⟨_, rfl⟩, ?_⟩
      rw [polarRank_mulQuadMask]; have := hankelRank_maskCInf_le_one na nb; omega
    have h1 : mulQuadMask na nb (maskC1 na nb) ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)) := by
      refine Submodule.subset_span ⟨ambientSubspace_polyMulZ2Asym_eq na nb ▸ Submodule.mem_sup_right ⟨_, rfl⟩, ?_⟩
      rw [polarRank_mulQuadMask]; have := hankelRank_maskC1_le_one na nb; omega
    have hlin : mulQuadMask na nb (c₀ • maskC0 na nb + cInf • maskCInf na nb + c₁ • maskC1 na nb) =
        c₀ • mulQuadMask na nb (maskC0 na nb) + cInf • mulQuadMask na nb (maskCInf na nb) +
        c₁ • mulQuadMask na nb (maskC1 na nb) := by
      change mulQuadMaskLM na nb _ = _; simp [map_add, map_smul]; rfl
    rw [hlin]
    exact Submodule.add_mem _ (affineSubspace_le_Vtrap le_sup_left 2 haff)
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ hInf))
        (Submodule.smul_mem _ _ h1))

/-- **`R_min(Q*(Mul_{na, nb})) ≤ 4`** for all `na, nb ≥ 2` (pigeonhole on the `C(0)` bit). -/
theorem polyMulZ2Asym_Vstar_Rmin_le_four {na nb : ℕ} (ha : 2 ≤ na) (hb : 2 ≤ nb) :
    ∀ u ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)),
    ∀ v ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)),
      ∃ w : Z2Fun (na + nb), (w = u ∨ w = v ∨ w = u + v + (fun _ => 1)) ∧ polarRank w ≤ 4 := by
  intro u hu v hv
  rcases (mem_Vstar_polyMulZ2Asym_iff ha hb u).mp hu with ⟨affu, u0, uInf, u1, haffu, hu_eq⟩
  rcases (mem_Vstar_polyMulZ2Asym_iff ha hb v).mp hv with ⟨affv, v0, vInf, v1, haffv, hv_eq⟩
  have hrank_two : ∀ (aff : Z2Fun (na + nb)) (cInf c₁ : ZMod 2),
      aff ∈ affineSubspace (na + nb) →
      polarRank (aff + mulQuadMask na nb ((0 : ZMod 2) • maskC0 na nb + cInf • maskCInf na nb + c₁ • maskC1 na nb)) ≤ 4 := by
    intro aff cInf c₁ haff
    have hlin : mulQuadMask na nb ((0 : ZMod 2) • maskC0 na nb + cInf • maskCInf na nb + c₁ • maskC1 na nb) =
        cInf • mulQuadMask na nb (maskCInf na nb) + c₁ • mulQuadMask na nb (maskC1 na nb) := by
      change mulQuadMaskLM na nb _ = _; simp [map_add, map_smul]; rfl
    rw [add_comm aff, polarRank_add_affine _ haff, hlin]
    have hI : polarRank (mulQuadMask na nb (maskCInf na nb)) ≤ 2 := by
      rw [polarRank_mulQuadMask]; have := hankelRank_maskCInf_le_one na nb; omega
    have h1' : polarRank (mulQuadMask na nb (maskC1 na nb)) ≤ 2 := by
      rw [polarRank_mulQuadMask]; have := hankelRank_maskC1_le_one na nb; omega
    calc polarRank (cInf • mulQuadMask na nb (maskCInf na nb) + c₁ • mulQuadMask na nb (maskC1 na nb))
        ≤ polarRank (cInf • mulQuadMask na nb (maskCInf na nb)) + polarRank (c₁ • mulQuadMask na nb (maskC1 na nb)) :=
          polarRank_add_le _ _
      _ ≤ polarRank (mulQuadMask na nb (maskCInf na nb)) + polarRank (mulQuadMask na nb (maskC1 na nb)) :=
          Nat.add_le_add (polarRank_smul_le _ _) (polarRank_smul_le _ _)
      _ ≤ 4 := by omega
  rcases z2_eq_zero_or_one u0 with rfl | rfl
  · refine ⟨u, Or.inl rfl, ?_⟩
    rw [hu_eq]; exact hrank_two affu uInf u1 haffu
  · rcases z2_eq_zero_or_one v0 with rfl | rfl
    · refine ⟨v, Or.inr (Or.inl rfl), ?_⟩
      rw [hv_eq]; exact hrank_two affv vInf v1 haffv
    · refine ⟨u + v + (fun _ => 1), Or.inr (Or.inr rfl), ?_⟩
      have haff_sum : affu + affv + (fun _ => 1) ∈ affineSubspace (na + nb) :=
        (affineSubspace _).add_mem ((affineSubspace _).add_mem haffu haffv) (const_mem_affineSubspace 1)
      have heq : u + v + (fun _ => 1) =
          (affu + affv + (fun _ => 1)) +
          mulQuadMask na nb ((0 : ZMod 2) • maskC0 na nb + (uInf + vInf) • maskCInf na nb + (u1 + v1) • maskC1 na nb) := by
        rw [hu_eq, hv_eq]
        have hlin : mulQuadMask na nb ((1 : ZMod 2) • maskC0 na nb + uInf • maskCInf na nb + u1 • maskC1 na nb) +
            mulQuadMask na nb ((1 : ZMod 2) • maskC0 na nb + vInf • maskCInf na nb + v1 • maskC1 na nb) =
            mulQuadMask na nb ((0 : ZMod 2) • maskC0 na nb + (uInf + vInf) • maskCInf na nb + (u1 + v1) • maskC1 na nb) := by
          change mulQuadMaskLM na nb _ + mulQuadMaskLM na nb _ = mulQuadMaskLM na nb _
          rw [← map_add]
          congr 1; funext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, zero_add]
          have h2 := z2_add_self (maskC0 na nb k)
          calc maskC0 na nb k + uInf * maskCInf na nb k + u1 * maskC1 na nb k +
                (maskC0 na nb k + vInf * maskCInf na nb k + v1 * maskC1 na nb k)
              = (maskC0 na nb k + maskC0 na nb k) +
                (uInf + vInf) * maskCInf na nb k + (u1 + v1) * maskC1 na nb k := by ring
            _ = (uInf + vInf) * maskCInf na nb k + (u1 + v1) * maskC1 na nb k := by rw [h2, zero_add]
        funext pt
        have h := congrFun hlin pt
        simp only [Pi.add_apply] at h ⊢
        calc affu pt + mulQuadMask na nb ((1 : ZMod 2) • maskC0 na nb + uInf • maskCInf na nb + u1 • maskC1 na nb) pt +
              (affv pt + mulQuadMask na nb ((1 : ZMod 2) • maskC0 na nb + vInf • maskCInf na nb + v1 • maskC1 na nb) pt) + 1
            = affu pt + affv pt + 1 +
              (mulQuadMask na nb ((1 : ZMod 2) • maskC0 na nb + uInf • maskCInf na nb + u1 • maskC1 na nb) pt +
               mulQuadMask na nb ((1 : ZMod 2) • maskC0 na nb + vInf • maskCInf na nb + v1 • maskC1 na nb) pt) := by ring
          _ = _ := by rw [h]
      rw [heq]; exact hrank_two _ _ _ haff_sum

/-- **Theorem 55.3B (Asymptotic Half, `polyMulF2_mc_ge_two_n_plus_one_of_ge_18`):**
Directly from Theorem 55.2 (`R_min = 4, R_trap = 8`) + Theorem 55.3A (`D(4) = 34 < 2n - 1`):
for EVERY `n ≥ 18`, `MC(Mul_n) ≥ 2n + 1`! -/
theorem polyMulZ2Asym_slackClosed1_of_sum_ge_36 {na nb : ℕ}
    (ha : 5 ≤ na) (hb : 5 ≤ nb) (hsum : 36 ≤ na + nb) :
    SlackClosed 1 (polyMulZ2Asym na nb) := by
  have hbounds := polyMulPullback_bounds (na := na) (nb := nb) (c := 0) LinearMap.id 0 Function.injective_id (by omega)
  have hpb_eq : polyMulPullback (na := na) (nb := nb) LinearMap.id 0 = polyMulZ2Asym na nb := by
    funext x k; simp [polyMulPullback]
  rw [hpb_eq] at hbounds
  apply slackClosed1_of_rankBounded_qtrap (polyMulZ2Asym na nb)
    (ambientSubspace_polyMulZ2Asym_le_poly2 na nb) 4 8 (by omega) (by omega)
    (polyMulZ2Asym_Vstar_Rmin_le_four (by omega) (by omega))
  have hA := finrank_ambientSubspace_polyMulZ2Asym (by omega : 1 ≤ na) (by omega : 1 ≤ nb)
  have hVt := hbounds.2.1 8
  rw [show (8 : ℕ) / 2 + 0 = 4 by decide] at hVt
  have hD4 : Module.finrank (ZMod 2) (hankelLowRankSpan na nb 4) ≤ 34 :=
    (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_four])
  omega

theorem polyMulF2_mc_ge_two_n_plus_one_of_ge_18 {n : ℕ} (hn : 18 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.mcSize := by
  have hslack_asym : SlackClosed 1 (polyMulZ2Asym n n) :=
    polyMulZ2Asym_slackClosed1_of_sum_ge_36 (na := n) (nb := n) (by omega) (by omega) (by omega)
  have hslack : SlackClosed 1 (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) := by
    intro g z hz hA_le hW_rk
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1, ambientSubspace_polyMulZ2_eq] at hA_le hW_rk
    exact hslack_asym z hz hA_le hW_rk
  have hIndep : Module.finrank (ZMod 2)
      (ambientSubspace (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j))) =
      (n + n) + 1 + (2 * n - 1) := by
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1]; exact finrank_ambientSubspace_polyMulZ2 (by omega)
  have hmc := mc_ge_of_slackClosed (polyMulF2 n) hslack hIndep C hC
  omega

/-! ### 6.5 Four-Place Direct-Sum Independence (`π₁₆`), Codim-1 1-Slack (`D(6) = 132`), & Orbit-Free Theorem 55.3C (`∀ n ≥ 69, MC(Mul_n) ≥ 2n + 2`) -/

/-- The 8 canonical `E_8` Hankel masks (`0..7`: `C(0), C'(0), C(∞), C'(∞), C(1), C'(1), F_0, F_1`),
which span `hankelLowRankSpan na nb 2` whenever `3 ≤ na`, `3 ≤ nb`, and `10 ≤ na + nb`
(`hankelLowRankSpan_two_eq_E8`). -/
def maskE8 (na nb : ℕ) (p : Fin 8) : Fin (na + nb - 1) → ZMod 2 :=
  match p.val with
  | 0 => fun k => if k.val = 0 then 1 else 0
  | 1 => fun k => if k.val = 1 then 1 else 0
  | 2 => fun k => if k.val = na + nb - 2 then 1 else 0
  | 3 => fun k => if k.val = na + nb - 3 then 1 else 0
  | 4 => fun _ => 1
  | 5 => fun k => if k.val % 2 = 1 then 1 else 0
  | 6 => fun k => if k.val % 3 ≠ 2 then 1 else 0
  | _ => fun k => if k.val % 3 ≠ 0 then 1 else 0

/-- The 8 place linear forms on `Fin n → ZMod 2` (`a_0, a_1, a_{n-1}, a_{n-2}, A(1), A'(1), A_{02}, A_{12}`). -/
def placeForm (n : ℕ) (p : Fin 8) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun a :=
    match p.val with
    | 0 => if h : 0 < n then a ⟨0, h⟩ else 0
    | 1 => if h : 1 < n then a ⟨1, h⟩ else 0
    | 2 => if h : 0 < n then a ⟨n - 1, by omega⟩ else 0
    | 3 => if h : 1 < n then a ⟨n - 2, by omega⟩ else 0
    | 4 => ∑ i : Fin n, a i
    | 5 => ∑ i : Fin n, if i.val % 2 = 1 then a i else 0
    | 6 => ∑ i : Fin n, if i.val % 3 ≠ 1 then a i else 0
    | _ => ∑ i : Fin n, if i.val % 3 ≠ 0 then a i else 0
  map_add' a b := by
    fin_cases p <;> dsimp only
    · by_cases h : 0 < n <;> simp [h]
    · by_cases h : 1 < n <;> simp [h]
    · by_cases h : 0 < n <;> simp [h]
    · by_cases h : 1 < n <;> simp [h]
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
    · simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c a := by
    fin_cases p <;> dsimp only
    · by_cases h : 0 < n <;> simp [h]
    · by_cases h : 1 < n <;> simp [h]
    · by_cases h : 0 < n <;> simp [h]
    · by_cases h : 1 < n <;> simp [h]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- Linear projection `π16 na nb : (Fin (na + nb) → ZMod 2) →ₗ (Fin 16 → ZMod 2)` onto the
16 coordinates of the four 4D place spaces `W_0 ⊕ W_∞ ⊕ W_1 ⊕ W_{𝔽₄}`. -/
def π16 (na nb : ℕ) : (Fin (na + nb) → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun x idx :=
    if h : idx.val < 8 then placeForm na ⟨idx.val, h⟩ (fun i => x (Fin.castAdd nb i))
    else placeForm nb ⟨idx.val - 8, by have := idx.isLt; omega⟩ (fun j => x (Fin.natAdd na j))
  map_add' x y := by
    funext idx
    by_cases h : idx.val < 8
    · simp only [h, ↓reduceDIte, Pi.add_apply]
      exact map_add (placeForm na ⟨idx.val, h⟩) (fun i => x (Fin.castAdd nb i)) (fun i => y (Fin.castAdd nb i))
    · simp only [h, ↓reduceDIte, Pi.add_apply]
      exact map_add (placeForm nb ⟨idx.val - 8, by have := idx.isLt; omega⟩)
        (fun j => x (Fin.natAdd na j)) (fun j => y (Fin.natAdd na j))
  map_smul' c x := by
    funext idx
    by_cases h : idx.val < 8
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact map_smul (placeForm na ⟨idx.val, h⟩) c (fun i => x (Fin.castAdd nb i))
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact map_smul (placeForm nb ⟨idx.val - 8, by have := idx.isLt; omega⟩) c (fun j => x (Fin.natAdd na j))

/-- The 8 fixed block-diagonal basis quadratic forms on `Fin 16 → ZMod 2`. -/
def Q16Basis (p : Fin 8) : Z2Fun 16 :=
  match p.val with
  | 0 => fun z => z 0 * z 8
  | 1 => fun z => z 0 * z 9 + z 1 * z 8
  | 2 => fun z => z 2 * z 10
  | 3 => fun z => z 2 * z 11 + z 3 * z 10
  | 4 => fun z => z 4 * z 12
  | 5 => fun z => z 4 * z 13 + z 5 * z 12
  | 6 => fun z => z 6 * (z 14 + z 15) + z 7 * z 14
  | _ => fun z => z 6 * z 15 + z 7 * (z 14 + z 15)

/-- Linear combination of `Q16Basis` weighted by `c : Fin 8 → ZMod 2`. -/
def Q16Mask (c : Fin 8 → ZMod 2) : Z2Fun 16 :=
  ∑ p : Fin 8, c p • Q16Basis p

theorem Q16Basis_mem_polySubspace (p : Fin 8) : Q16Basis p ∈ polySubspace 16 2 := by
  fin_cases p <;> unfold Q16Basis <;> dsimp only
  · exact mul_mem_polySubspace (coord_mem_affineSubspace 0) (coord_mem_affineSubspace 8)
  · exact (polySubspace 16 2).add_mem
      (mul_mem_polySubspace (coord_mem_affineSubspace 0) (coord_mem_affineSubspace 9))
      (mul_mem_polySubspace (coord_mem_affineSubspace 1) (coord_mem_affineSubspace 8))
  · exact mul_mem_polySubspace (coord_mem_affineSubspace 2) (coord_mem_affineSubspace 10)
  · exact (polySubspace 16 2).add_mem
      (mul_mem_polySubspace (coord_mem_affineSubspace 2) (coord_mem_affineSubspace 11))
      (mul_mem_polySubspace (coord_mem_affineSubspace 3) (coord_mem_affineSubspace 10))
  · exact mul_mem_polySubspace (coord_mem_affineSubspace 4) (coord_mem_affineSubspace 12)
  · exact (polySubspace 16 2).add_mem
      (mul_mem_polySubspace (coord_mem_affineSubspace 4) (coord_mem_affineSubspace 13))
      (mul_mem_polySubspace (coord_mem_affineSubspace 5) (coord_mem_affineSubspace 12))
  · exact (polySubspace 16 2).add_mem
      (mul_mem_polySubspace (coord_mem_affineSubspace 6)
        ((affineSubspace 16).add_mem (coord_mem_affineSubspace 14) (coord_mem_affineSubspace 15)))
      (mul_mem_polySubspace (coord_mem_affineSubspace 7) (coord_mem_affineSubspace 14))
  · exact (polySubspace 16 2).add_mem
      (mul_mem_polySubspace (coord_mem_affineSubspace 6) (coord_mem_affineSubspace 15))
      (mul_mem_polySubspace (coord_mem_affineSubspace 7)
        ((affineSubspace 16).add_mem (coord_mem_affineSubspace 14) (coord_mem_affineSubspace 15)))

theorem Q16Mask_mem_polySubspace (c : Fin 8 → ZMod 2) : Q16Mask c ∈ polySubspace 16 2 :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Q16Basis_mem_polySubspace p)

theorem polarForm_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Z2Fun d) :
    polarForm (∑ i ∈ s, f i) = ∑ i ∈ s, polarForm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      have h0 : (0 : Z2Fun d) ∈ affineSubspace d := (affineSubspace d).zero_mem
      have h := (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) h0)).mpr h0
      simp [h]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, polarForm_add, ih, Finset.sum_insert hi]

theorem polarRank_Q16Basis_le_four (p : Fin 8) : polarRank (Q16Basis p) ≤ 4 := by
  have hprod2 : ∀ u v : Z2Fun 16, u ∈ affineSubspace 16 → v ∈ affineSubspace 16 →
      polarRank (u * v) ≤ 2 := fun u v hu hv => by
    have hmul : u * v ∈ polySubspace 16 2 := mul_mem_polySubspace hu hv
    rcases (mem_affineSubspace_iff u).mp hu with ⟨cu, wu, rfl⟩
    rcases (mem_affineSubspace_iff v).mp hv with ⟨cv, wv, rfl⟩
    let lu : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun a => ∑ i : Fin 16, wu i * a i
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    let lv : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun a => ∑ i : Fin 16, wv i * a i
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hle : LinearMap.range (polarForm ((fun x => cu + ∑ i, wu i * x i) * fun x => cv + ∑ i, wv i * x i)) ≤
        Submodule.span (ZMod 2) {lu, lv} := by
      rintro _ ⟨a, rfl⟩
      have heq : polarForm ((fun x => cu + ∑ i, wu i * x i) * fun x => cv + ∑ i, wv i * x i) a =
          lv a • lu + lu a • lv := by
        refine LinearMap.ext fun b => ?_
        rw [polarForm_eq_polarVal hmul]
        unfold polarVal
        simp only [Pi.mul_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have huab : (∑ i : Fin 16, wu i * (a + b) i) = lu a + lu b := map_add lu a b
        have hvab : (∑ i : Fin 16, wv i * (a + b) i) = lv a + lv b := map_add lv a b
        change (cu + (∑ i, wu i * (a + b) i)) * (cv + (∑ i, wv i * (a + b) i)) +
          (cu + lu a) * (cv + lv a) + (cu + lu b) * (cv + lv b) + cu * cv = lv a * lu b + lu a * lv b
        rw [huab, hvab]
        have h2 := z2_add_self
        calc (cu + (lu a + lu b)) * (cv + (lv a + lv b)) + (cu + lu a) * (cv + lv a) + (cu + lu b) * (cv + lv b) + cu * cv
            = (cu * cv + cu * cv) + (cu * cv + cu * cv) + (cu * lv a + cu * lv a) + (cu * lv b + cu * lv b) +
              (lu a * cv + lu a * cv) + (lu b * cv + lu b * cv) + (lu a * lv a + lu a * lv a) +
              (lu b * lv b + lu b * lv b) + (lv a * lu b + lu a * lv b) := by ring
          _ = lv a * lu b + lu a * lv b := by simp only [h2, zero_add]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hspan2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({lu, lv} : Set _)) ≤ 2 := by
      have h1 : Submodule.span (ZMod 2) ({lu, lv} : Set _) =
          Submodule.span (ZMod 2) {lu} ⊔ Submodule.span (ZMod 2) {lv} := by
        rw [← Submodule.span_union, Set.singleton_union]
      rw [h1]
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {lu}) (Submodule.span (ZMod 2) {lv})
      have hlu : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {lu}) ≤ 1 := by
        by_cases h0 : lu = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton h0]
      have hlv : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {lv}) ≤ 1 := by
        by_cases h0 : lv = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton h0]
      omega
    exact (Submodule.finrank_mono hle).trans hspan2
  fin_cases p <;> unfold Q16Basis <;> dsimp only
  · exact (hprod2 _ _ (coord_mem_affineSubspace 0) (coord_mem_affineSubspace 8)).trans (by omega)
  · exact (polarRank_add_le _ _).trans (Nat.add_le_add
      (hprod2 _ _ (coord_mem_affineSubspace 0) (coord_mem_affineSubspace 9))
      (hprod2 _ _ (coord_mem_affineSubspace 1) (coord_mem_affineSubspace 8)))
  · exact (hprod2 _ _ (coord_mem_affineSubspace 2) (coord_mem_affineSubspace 10)).trans (by omega)
  · exact (polarRank_add_le _ _).trans (Nat.add_le_add
      (hprod2 _ _ (coord_mem_affineSubspace 2) (coord_mem_affineSubspace 11))
      (hprod2 _ _ (coord_mem_affineSubspace 3) (coord_mem_affineSubspace 10)))
  · exact (hprod2 _ _ (coord_mem_affineSubspace 4) (coord_mem_affineSubspace 12)).trans (by omega)
  · exact (polarRank_add_le _ _).trans (Nat.add_le_add
      (hprod2 _ _ (coord_mem_affineSubspace 4) (coord_mem_affineSubspace 13))
      (hprod2 _ _ (coord_mem_affineSubspace 5) (coord_mem_affineSubspace 12)))
  · exact (polarRank_add_le _ _).trans (Nat.add_le_add
      (hprod2 _ _ (coord_mem_affineSubspace 6)
        ((affineSubspace 16).add_mem (coord_mem_affineSubspace 14) (coord_mem_affineSubspace 15)))
      (hprod2 _ _ (coord_mem_affineSubspace 7) (coord_mem_affineSubspace 14)))
  · exact (polarRank_add_le _ _).trans (Nat.add_le_add
      (hprod2 _ _ (coord_mem_affineSubspace 6) (coord_mem_affineSubspace 15))
      (hprod2 _ _ (coord_mem_affineSubspace 7)
        ((affineSubspace 16).add_mem (coord_mem_affineSubspace 14) (coord_mem_affineSubspace 15))))

/-- Exact bilinear factorization of all 8 `E_8` masks through `π16 na nb` (`2 ≤ na, 2 ≤ nb`)! -/
theorem mulQuadMask_maskE8_eq_Q16 {na nb : ℕ} (ha : 2 ≤ na) (hb : 2 ≤ nb)
    (p : Fin 8) (x : Fin (na + nb) → ZMod 2) :
    mulQuadMask na nb (maskE8 na nb p) x = Q16Basis p (π16 na nb x) := by
  rw [mulQuadMask_eq_bilinear]
  let a : Fin na → ZMod 2 := fun i => x (Fin.castAdd nb i)
  let b : Fin nb → ZMod 2 := fun j => x (Fin.natAdd na j)
  change ∑ i : Fin na, ∑ j : Fin nb, hankelMat na nb (maskE8 na nb p) i j * (a i * b j) =
    Q16Basis p (π16 na nb x)
  fin_cases p
  · -- `p = 0`: `C(0) = a_0 * b_0`
    have hsum : (∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = 0 then (1 : ZMod 2) else 0) * (a i * b j)) =
        a ⟨0, by omega⟩ * b ⟨0, by omega⟩ := by
      have hout : ∀ i : Fin na, (∑ j : Fin nb, (if i.val + j.val = 0 then (1 : ZMod 2) else 0) * (a i * b j)) =
          if i = ⟨0, by omega⟩ then a ⟨0, by omega⟩ * b ⟨0, by omega⟩ else 0 := fun i => by
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp only [↓reduceIte]
          have hin : ∀ j : Fin nb, (if (0 : ℕ) + j.val = 0 then (1 : ZMod 2) else 0) * (a ⟨0, by omega⟩ * b j) =
              if j = ⟨0, by omega⟩ then a ⟨0, by omega⟩ * b ⟨0, by omega⟩ else 0 := fun j => by
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj; simp
            · have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
              simp [hj, hne]
          simp_rw [hin]; simp
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have hne2 : i.val + j.val ≠ 0 := by omega
          simp only [hne2, ↓reduceIte, zero_mul]
      simp_rw [hout]; simp
    simpa [hankelMat, maskE8, Q16Basis, π16, placeForm, show 0 < na by omega, show 0 < nb by omega, a, b] using hsum
  · -- `p = 1`: `C'(0) = a_0 * b_1 + a_1 * b_0`
    have hsum : (∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = 1 then (1 : ZMod 2) else 0) * (a i * b j)) =
        a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ := by
      have hout : ∀ i : Fin na, (∑ j : Fin nb, (if i.val + j.val = 1 then (1 : ZMod 2) else 0) * (a i * b j)) =
          if i = ⟨0, by omega⟩ then a ⟨0, by omega⟩ * b ⟨1, by omega⟩
          else if i = ⟨1, by omega⟩ then a ⟨1, by omega⟩ * b ⟨0, by omega⟩ else 0 := fun i => by
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; simp only [↓reduceIte]
          have hin : ∀ j : Fin nb, (if (0 : ℕ) + j.val = 1 then (1 : ZMod 2) else 0) * (a ⟨0, by omega⟩ * b j) =
              if j = ⟨1, by omega⟩ then a ⟨0, by omega⟩ * b ⟨1, by omega⟩ else 0 := fun j => by
            by_cases hj : j = ⟨1, by omega⟩
            · subst hj; simp
            · have hne : j.val ≠ 1 := fun h => hj (Fin.ext h)
              simp [hj, hne]
          simp_rw [hin]; simp
        · by_cases hi1 : i = ⟨1, by omega⟩
          · subst hi1; simp only [hi0, ↓reduceIte]
            have hin : ∀ j : Fin nb, (if (1 : ℕ) + j.val = 1 then (1 : ZMod 2) else 0) * (a ⟨1, by omega⟩ * b j) =
                if j = ⟨0, by omega⟩ then a ⟨1, by omega⟩ * b ⟨0, by omega⟩ else 0 := fun j => by
              by_cases hj : j = ⟨0, by omega⟩
              · subst hj; simp
              · have hne : (1 : ℕ) + j.val ≠ 1 := by
                  have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega
                simp only [hj, hne, ↓reduceIte, zero_mul]
            simp_rw [hin]; simp
          · simp only [hi0, hi1, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            have hne : i.val + j.val ≠ 1 := by omega
            simp [hne]
      simp_rw [hout]
      have hne01 : (⟨0, by omega⟩ : Fin na) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin na))]
      simp only [↓reduceIte]
      congr 1
      have hterm2 : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin na),
          (if i = ⟨0, by omega⟩ then a ⟨0, by omega⟩ * b ⟨1, by omega⟩
           else if i = ⟨1, by omega⟩ then a ⟨1, by omega⟩ * b ⟨0, by omega⟩ else 0) =
          if i = ⟨1, by omega⟩ then a ⟨1, by omega⟩ * b ⟨0, by omega⟩ else 0 := fun i hi => by
        simp [(Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
      simp [hne01.symm]
    simpa [hankelMat, maskE8, Q16Basis, π16, placeForm, show 0 < na by omega, show 1 < na by omega,
      show 0 < nb by omega, show 1 < nb by omega, a, b] using hsum
  · -- `p = 2`: `C(∞) = a_{na-1} * b_{nb-1}`
    have hsum : (∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = na + nb - 2 then (1 : ZMod 2) else 0) * (a i * b j)) =
        a ⟨na - 1, by omega⟩ * b ⟨nb - 1, by omega⟩ := by
      have hout : ∀ i : Fin na, (∑ j : Fin nb, (if i.val + j.val = na + nb - 2 then (1 : ZMod 2) else 0) * (a i * b j)) =
          if i = ⟨na - 1, by omega⟩ then a ⟨na - 1, by omega⟩ * b ⟨nb - 1, by omega⟩ else 0 := fun i => by
        by_cases hi : i = ⟨na - 1, by omega⟩
        · subst hi; simp only [↓reduceIte]
          have hin : ∀ j : Fin nb, (if (na - 1) + j.val = na + nb - 2 then (1 : ZMod 2) else 0) * (a ⟨na - 1, by omega⟩ * b j) =
              if j = ⟨nb - 1, by omega⟩ then a ⟨na - 1, by omega⟩ * b ⟨nb - 1, by omega⟩ else 0 := fun j => by
            by_cases hj : j = ⟨nb - 1, by omega⟩
            · subst hj
              have he : (na - 1) + (nb - 1) = na + nb - 2 := by omega
              simp only [he, ↓reduceIte, one_mul]
            · have hne : (na - 1) + j.val ≠ na + nb - 2 := by
                have := j.isLt; intro h; apply hj; exact Fin.ext (by dsimp; omega)
              simp only [hj, hne, ↓reduceIte, zero_mul]
          simp_rw [hin]; simp
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have := i.isLt; have := j.isLt
          have hne : i.val ≠ na - 1 := fun h => hi (Fin.ext h)
          have hne2 : i.val + j.val ≠ na + nb - 2 := by omega
          simp [hne2]
      simp_rw [hout]; simp
    simpa [hankelMat, maskE8, Q16Basis, π16, placeForm, show 0 < na by omega, show 0 < nb by omega, a, b] using hsum
  · -- `p = 3`: `C'(∞) = a_{na-1} * b_{nb-2} + a_{na-2} * b_{nb-1}`
    have hsum : (∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = na + nb - 3 then (1 : ZMod 2) else 0) * (a i * b j)) =
        a ⟨na - 1, by omega⟩ * b ⟨nb - 2, by omega⟩ + a ⟨na - 2, by omega⟩ * b ⟨nb - 1, by omega⟩ := by
      have hout : ∀ i : Fin na, (∑ j : Fin nb, (if i.val + j.val = na + nb - 3 then (1 : ZMod 2) else 0) * (a i * b j)) =
          if i = ⟨na - 1, by omega⟩ then a ⟨na - 1, by omega⟩ * b ⟨nb - 2, by omega⟩
          else if i = ⟨na - 2, by omega⟩ then a ⟨na - 2, by omega⟩ * b ⟨nb - 1, by omega⟩ else 0 := fun i => by
        by_cases hi1 : i = ⟨na - 1, by omega⟩
        · subst hi1; simp only [↓reduceIte]
          have hin : ∀ j : Fin nb, (if (na - 1) + j.val = na + nb - 3 then (1 : ZMod 2) else 0) * (a ⟨na - 1, by omega⟩ * b j) =
              if j = ⟨nb - 2, by omega⟩ then a ⟨na - 1, by omega⟩ * b ⟨nb - 2, by omega⟩ else 0 := fun j => by
            by_cases hj : j = ⟨nb - 2, by omega⟩
            · subst hj
              have he : (na - 1) + (nb - 2) = na + nb - 3 := by omega
              simp only [he, ↓reduceIte, one_mul]
            · have hne : (na - 1) + j.val ≠ na + nb - 3 := by
                have := j.isLt; intro h; apply hj; exact Fin.ext (by dsimp; omega)
              simp only [hj, hne, ↓reduceIte, zero_mul]
          simp_rw [hin]; simp
        · by_cases hi2 : i = ⟨na - 2, by omega⟩
          · subst hi2; simp only [hi1, ↓reduceIte]
            have hin : ∀ j : Fin nb, (if (na - 2) + j.val = na + nb - 3 then (1 : ZMod 2) else 0) * (a ⟨na - 2, by omega⟩ * b j) =
                if j = ⟨nb - 1, by omega⟩ then a ⟨na - 2, by omega⟩ * b ⟨nb - 1, by omega⟩ else 0 := fun j => by
              by_cases hj : j = ⟨nb - 1, by omega⟩
              · subst hj
                have he : (na - 2) + (nb - 1) = na + nb - 3 := by omega
                simp only [he, ↓reduceIte, one_mul]
              · have hne : (na - 2) + j.val ≠ na + nb - 3 := by
                  have := j.isLt; intro h; apply hj; exact Fin.ext (by dsimp; omega)
                simp only [hj, hne, ↓reduceIte, zero_mul]
            simp_rw [hin]; simp
          · simp only [hi1, hi2, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            have := i.isLt; have := j.isLt
            have hv1 : i.val ≠ na - 1 := fun h => hi1 (Fin.ext h)
            have hv2 : i.val ≠ na - 2 := fun h => hi2 (Fin.ext h)
            have hne : i.val + j.val ≠ na + nb - 3 := by omega
            simp [hne]
      simp_rw [hout]
      have hne : (⟨na - 1, by omega⟩ : Fin na) ≠ ⟨na - 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨na - 1, by omega⟩ : Fin na))]
      simp only [↓reduceIte]
      congr 1
      have hterm2 : ∀ i ∈ Finset.univ.erase (⟨na - 1, by omega⟩ : Fin na),
          (if i = ⟨na - 1, by omega⟩ then a ⟨na - 1, by omega⟩ * b ⟨nb - 2, by omega⟩
           else if i = ⟨na - 2, by omega⟩ then a ⟨na - 2, by omega⟩ * b ⟨nb - 1, by omega⟩ else 0) =
          if i = ⟨na - 2, by omega⟩ then a ⟨na - 2, by omega⟩ * b ⟨nb - 1, by omega⟩ else 0 := fun i hi => by
        simp [(Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
      simp [hne.symm]
    simpa [hankelMat, maskE8, Q16Basis, π16, placeForm, show 0 < na by omega, show 1 < na by omega,
      show 0 < nb by omega, show 1 < nb by omega, a, b] using hsum
  · -- `p = 4`: `C(1) = A(1) * B(1)`
    change (∑ i : Fin na, ∑ j : Fin nb, (1 : ZMod 2) * (a i * b j)) = (∑ i : Fin na, a i) * (∑ j : Fin nb, b j)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => one_mul _
  · -- `p = 5`: `C'(1) = A(1) * B'(1) + A'(1) * B(1)`
    change (∑ i : Fin na, ∑ j : Fin nb, (if (i.val + j.val) % 2 = 1 then (1 : ZMod 2) else 0) * (a i * b j)) =
      (∑ i : Fin na, a i) * (∑ j : Fin nb, if j.val % 2 = 1 then b j else 0) +
      (∑ i : Fin na, if i.val % 2 = 1 then a i else 0) * (∑ j : Fin nb, b j)
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
    have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j.val
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have h0 : (i.val + j.val) % 2 = 0 := by omega
      simp [hi, hj, h0]
    · have h1 : (i.val + j.val) % 2 = 1 := by omega
      simp [hi, hj, h1]
    · have h1 : (i.val + j.val) % 2 = 1 := by omega
      simp [hi, hj, h1]
    · have h0 : (i.val + j.val) % 2 = 0 := by omega
      simp [hi, hj, h0, z2_add_self]
  · -- `p = 6`: `F_0 = A_{02} * (B_{02} + B_{12}) + A_{12} * B_{02}`
    change (∑ i : Fin na, ∑ j : Fin nb, (if (i.val + j.val) % 3 ≠ 2 then (1 : ZMod 2) else 0) * (a i * b j)) =
      (∑ i : Fin na, if i.val % 3 ≠ 1 then a i else 0) *
        ((∑ j : Fin nb, if j.val % 3 ≠ 1 then b j else 0) + (∑ j : Fin nb, if j.val % 3 ≠ 0 then b j else 0)) +
      (∑ i : Fin na, if i.val % 3 ≠ 0 then a i else 0) * (∑ j : Fin nb, if j.val % 3 ≠ 1 then b j else 0)
    simp_rw [mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    have hj : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    · have hmod : (i.val + j.val) % 3 = (i.val % 3 + j.val % 3) % 3 := Nat.add_mod _ _ 3
      rw [hi, hj] at hmod
      simp [hi, hj, hmod, z2_add_self]
  · -- `p = 7`: `F_1 = A_{02} * B_{12} + A_{12} * (B_{02} + B_{12})`
    change (∑ i : Fin na, ∑ j : Fin nb, (if (i.val + j.val) % 3 ≠ 0 then (1 : ZMod 2) else 0) * (a i * b j)) =
      (∑ i : Fin na, if i.val % 3 ≠ 1 then a i else 0) * (∑ j : Fin nb, if j.val % 3 ≠ 0 then b j else 0) +
      (∑ i : Fin na, if i.val % 3 ≠ 0 then a i else 0) *
        ((∑ j : Fin nb, if j.val % 3 ≠ 1 then b j else 0) + (∑ j : Fin nb, if j.val % 3 ≠ 0 then b j else 0))
    simp_rw [mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    have hj : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    · have hmod : (i.val + j.val) % 3 = (i.val % 3 + j.val % 3) % 3 := Nat.add_mod _ _ 3
      rw [hi, hj] at hmod
      simp [hi, hj, hmod, z2_add_self]

/-- Every `maskE8 na nb p` has Hankel rank `≤ 2` (`2 ≤ na, 2 ≤ nb`), proved via `Q16Basis`. -/
theorem hankelRank_maskE8_le_two {na nb : ℕ} (ha : 2 ≤ na) (hb : 2 ≤ nb) (p : Fin 8) :
    Matrix.rank (hankelMat na nb (maskE8 na nb p)) ≤ 2 := by
  have heq : mulQuadMask na nb (maskE8 na nb p) = fun x => Q16Basis p (π16 na nb x + 0) := by
    funext x; rw [add_zero]; exact mulQuadMask_maskE8_eq_Q16 ha hb p x
  have hrk : polarRank (mulQuadMask na nb (maskE8 na nb p)) ≤ 4 := by
    rw [heq]
    exact (polarRank_comp_affine_le (Q16Basis_mem_polySubspace p) (π16 na nb) 0).trans
      (polarRank_Q16Basis_le_four p)
  rw [polarRank_mulQuadMask] at hrk
  omega

/-- Exact classification `hankelLowRankSpan na nb 2 = span (range (maskE8 na nb))` for ALL
`3 ≤ na, 3 ≤ nb` with `10 ≤ na + nb` (covering ALL `n ≥ 5` AND all `na, nb ≥ 8`)! -/
theorem hankelLowRankSpan_two_eq_E8 {na nb : ℕ} (ha : 3 ≤ na) (hb : 3 ≤ nb) (hsum : 10 ≤ na + nb) :
    hankelLowRankSpan na nb 2 = Submodule.span (ZMod 2) (Set.range (maskE8 na nb)) := by
  set E8 := Submodule.span (ZMod 2) (Set.range (maskE8 na nb))
  have hle : E8 ≤ hankelLowRankSpan na nb 2 := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span (hankelRank_maskE8_le_two (by omega) (by omega) p)
  have hD : Module.finrank (ZMod 2) (hankelLowRankSpan na nb 2) ≤ 8 :=
    (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_two])
  let T : (Fin 8 → ZMod 2) →ₗ[ZMod 2] E8 :=
    { toFun := fun c => ⟨∑ p : Fin 8, c p • maskE8 na nb p,
        Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)⟩
      map_add' := fun u v => by apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s v => by apply Subtype.ext; simp [Finset.smul_sum, mul_smul] }
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : ∑ p : Fin 8, c p • maskE8 na nb p = 0 := congrArg Subtype.val hc
    have hev : ∀ (k : ℕ) (hk : k < na + nb - 1),
        c 0 * (if k = 0 then 1 else 0) + c 1 * (if k = 1 then 1 else 0) +
        c 2 * (if k = na + nb - 2 then 1 else 0) + c 3 * (if k = na + nb - 3 then 1 else 0) +
        c 4 + c 5 * (if k % 2 = 1 then 1 else 0) +
        c 6 * (if k % 3 ≠ 2 then 1 else 0) + c 7 * (if k % 3 ≠ 0 then 1 else 0) = 0 := by
      intro k hk
      have h := congrFun hc0 ⟨k, hk⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Fin.sum_univ_eight] at h
      simpa [maskE8] using h
    have e2 := hev 2 (by omega)
    have e3 := hev 3 (by omega)
    have e4 := hev 4 (by omega)
    have e5 := hev 5 (by omega)
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ na + nb - 2 by omega,
      show (2 : ℕ) ≠ na + nb - 3 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ na + nb - 2 by omega, show (3 : ℕ) ≠ na + nb - 3 by omega,
      show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ na + nb - 2 by omega,
      show (4 : ℕ) ≠ na + nb - 3 by omega, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
      show (5 : ℕ) ≠ na + nb - 2 by omega, show (5 : ℕ) ≠ na + nb - 3 by omega,
      ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at e2 e3 e4 e5
    norm_num at e2 e3 e4 e5
    have h4567 : c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 := by
      have hz3 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
      rcases z2_eq_zero_or_one (c 4) with h4 | h4 <;>
      rcases z2_eq_zero_or_one (c 5) with h5 | h5 <;>
      rcases z2_eq_zero_or_one (c 6) with h6 | h6 <;>
      rcases z2_eq_zero_or_one (c 7) with h7 | h7 <;>
      simp [h4, h5, h6, h7, hz3] at e2 e3 e4 e5 ⊢
    rcases h4567 with ⟨h4, h5, h6, h7⟩
    have e0 := hev 0 (by omega)
    have e1 := hev 1 (by omega)
    have eN1 := hev (na + nb - 2) (by omega)
    have eN2 := hev (na + nb - 3) (by omega)
    simp only [h4, h5, h6, h7, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ na + nb - 2 by omega,
      show (0 : ℕ) ≠ na + nb - 3 by omega, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ na + nb - 2 by omega,
      show (1 : ℕ) ≠ na + nb - 3 by omega, show na + nb - 2 ≠ 0 by omega, show na + nb - 2 ≠ 1 by omega,
      show na + nb - 2 ≠ na + nb - 3 by omega, show na + nb - 3 ≠ 0 by omega, show na + nb - 3 ≠ 1 by omega,
      show na + nb - 3 ≠ na + nb - 2 by omega, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_add, add_zero] at e0 e1 eN1 eN2
    funext p; fin_cases p <;> assumption
  have hE8_ge : 8 ≤ Module.finrank (ZMod 2) E8 := by
    have h := LinearMap.finrank_le_finrank_of_injective hTinj
    rwa [Module.finrank_fin_fun] at h
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- **8-Form Place Independence (`placeForm_surjective`, `8 ≤ n`):**
For EVERY `n ≥ 8`, the linear map `a ↦ (p ↦ placeForm n p a)` is SURJECTIVE onto `Fin 8 → ZMod 2`! -/
theorem placeForm_surjective {n : ℕ} (hn : 8 ≤ n) :
    Function.Surjective (fun a (p : Fin 8) => placeForm n p a) := by
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
    { toFun := fun a p => placeForm n p a
      map_add' := fun a b => by funext p; simp [map_add]
      map_smul' := fun c a => by funext p; simp [map_smul] }
  change Function.Surjective Φ
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro φ hφ
  let c : Fin 8 → ZMod 2 := fun p => φ (Pi.single p 1)
  have hφ_eq : ∀ v : Fin 8 → ZMod 2, φ v = ∑ p : Fin 8, c p * v p := fun v => by
    have hv : v = ∑ p : Fin 8, v p • Pi.single p 1 := by funext q; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun p _ => by simp [c, mul_comm]
  have hev : ∀ (i : ℕ) (hi : i < n),
      c 0 * (if i = 0 then 1 else 0) + c 1 * (if i = 1 then 1 else 0) +
      c 2 * (if i = n - 1 then 1 else 0) + c 3 * (if i = n - 2 then 1 else 0) +
      c 4 + c 5 * (if i % 2 = 1 then 1 else 0) +
      c 6 * (if i % 3 ≠ 1 then 1 else 0) + c 7 * (if i % 3 ≠ 0 then 1 else 0) = 0 := by
    intro i hi
    let e_i : Fin n → ZMod 2 := Pi.single ⟨i, hi⟩ 1
    have h0 := congrFun (congrArg DFunLike.coe hφ) e_i
    change φ (Φ e_i) = 0 at h0
    rw [hφ_eq, Fin.sum_univ_eight] at h0
    have h0' : Φ e_i 0 = if i = 0 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, show 0 < n by omega, ↓reduceDIte, e_i, Pi.single_apply]
      by_cases h : i = 0
      · subst h; simp
      · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i, hi⟩ := fun he => h (congrArg Fin.val he).symm
        simp [h, hne]
    have h1' : Φ e_i 1 = if i = 1 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_one, show 1 < n by omega, ↓reduceDIte, e_i, Pi.single_apply]
      by_cases h : i = 1
      · subst h; simp
      · have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨i, hi⟩ := fun he => h (congrArg Fin.val he).symm
        simp [h, hne]
    have h2' : Φ e_i 2 = if i = n - 1 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_two, show 0 < n by omega, ↓reduceDIte, e_i, Pi.single_apply]
      by_cases h : i = n - 1
      · subst h; simp
      · have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨i, hi⟩ := fun he => h (congrArg Fin.val he).symm
        simp [h, hne]
    have h3' : Φ e_i 3 = if i = n - 2 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, show (3 : Fin 8).val = 3 from rfl, show 1 < n by omega, ↓reduceDIte, e_i, Pi.single_apply]
      by_cases h : i = n - 2
      · subst h; simp
      · have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨i, hi⟩ := fun he => h (congrArg Fin.val he).symm
        simp [h, hne]
    have h4' : Φ e_i 4 = 1 := by
      simp [Φ, placeForm, e_i, Pi.single_apply]
    have h5' : Φ e_i 5 = if i % 2 = 1 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, show (5 : Fin 8).val = 5 from rfl]
      have ht : ∀ k : Fin n, (if k.val % 2 = 1 then e_i k else 0) =
          if k = ⟨i, hi⟩ then (if i % 2 = 1 then 1 else 0) else 0 := fun k => by
        by_cases hk : k = ⟨i, hi⟩
        · subst hk; simp [e_i]
        · have he0 : e_i k = 0 := Pi.single_eq_of_ne hk 1
          simp [hk, he0]
      simp_rw [ht]; simp
    have h6' : Φ e_i 6 = if i % 3 ≠ 1 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, show (6 : Fin 8).val = 6 from rfl]
      have ht : ∀ k : Fin n, (if k.val % 3 ≠ 1 then e_i k else 0) =
          if k = ⟨i, hi⟩ then (if i % 3 ≠ 1 then 1 else 0) else 0 := fun k => by
        by_cases hk : k = ⟨i, hi⟩
        · subst hk; simp [e_i]
        · have he0 : e_i k = 0 := Pi.single_eq_of_ne hk 1
          simp [hk, he0]
      simp_rw [ht]; simp
    have h7' : Φ e_i 7 = if i % 3 ≠ 0 then 1 else 0 := by
      simp only [Φ, placeForm, LinearMap.coe_mk, AddHom.coe_mk, show (7 : Fin 8).val = 7 from rfl]
      have ht : ∀ k : Fin n, (if k.val % 3 ≠ 0 then e_i k else 0) =
          if k = ⟨i, hi⟩ then (if i % 3 ≠ 0 then 1 else 0) else 0 := fun k => by
        by_cases hk : k = ⟨i, hi⟩
        · subst hk; simp [e_i]
        · have he0 : e_i k = 0 := Pi.single_eq_of_ne hk 1
          simp [hk, he0]
      simp_rw [ht]; simp
    simpa [h0', h1', h2', h3', h4', h5', h6', h7'] using h0
  have e2 := hev 2 (by omega)
  have e3 := hev 3 (by omega)
  have e4 := hev 4 (by omega)
  have e5 := hev 5 (by omega)
  simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ n - 1 by omega,
    show (2 : ℕ) ≠ n - 2 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ n - 1 by omega, show (3 : ℕ) ≠ n - 2 by omega,
    show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ n - 1 by omega,
    show (4 : ℕ) ≠ n - 2 by omega, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
    show (5 : ℕ) ≠ n - 1 by omega, show (5 : ℕ) ≠ n - 2 by omega,
    ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at e2 e3 e4 e5
  norm_num at e2 e3 e4 e5
  have h4567 : c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 := by
    have hz3 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    rcases z2_eq_zero_or_one (c 4) with h4 | h4 <;>
    rcases z2_eq_zero_or_one (c 5) with h5 | h5 <;>
    rcases z2_eq_zero_or_one (c 6) with h6 | h6 <;>
    rcases z2_eq_zero_or_one (c 7) with h7 | h7 <;>
    simp [h4, h5, h6, h7, hz3] at e2 e3 e4 e5 ⊢
  rcases h4567 with ⟨h4, h5, h6, h7⟩
  have e0 := hev 0 (by omega)
  have e1 := hev 1 (by omega)
  have eN1 := hev (n - 1) (by omega)
  have eN2 := hev (n - 2) (by omega)
  simp only [h4, h5, h6, h7, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ n - 1 by omega,
    show (0 : ℕ) ≠ n - 2 by omega, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n - 1 by omega,
    show (1 : ℕ) ≠ n - 2 by omega, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
    show n - 1 ≠ n - 2 by omega, show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
    show n - 2 ≠ n - 1 by omega, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_add, add_zero] at e0 e1 eN1 eN2
  refine LinearMap.ext fun v => ?_
  rw [hφ_eq, Fin.sum_univ_eight]
  simp [e0, e1, eN1, eN2, h4, h5, h6, h7]

/-- **16-Coordinate Direct-Sum Surjectivity (`π16_surjective`, `8 ≤ na, 8 ≤ nb`)!** -/
theorem π16_surjective {na nb : ℕ} (ha : 8 ≤ na) (hb : 8 ≤ nb) :
    Function.Surjective (π16 na nb) := by
  intro z
  obtain ⟨a, ha_eq⟩ := placeForm_surjective ha (fun p => z ⟨p.val, by omega⟩)
  obtain ⟨b, hb_eq⟩ := placeForm_surjective hb (fun p => z ⟨p.val + 8, by omega⟩)
  refine ⟨fun idx => if h : idx.val < na then a ⟨idx.val, h⟩ else b ⟨idx.val - na, by have := idx.isLt; omega⟩, ?_⟩
  funext idx
  by_cases h : idx.val < 8
  · simp only [π16, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
    have ha' : (fun i : Fin na => if h' : (Fin.castAdd nb i).val < na then a ⟨(Fin.castAdd nb i).val, h'⟩ else
        b ⟨(Fin.castAdd nb i).val - na, by have := (Fin.castAdd nb i).isLt; omega⟩) = a := by
      funext i; simp [i.isLt]
    rw [ha']
    exact congrFun ha_eq ⟨idx.val, h⟩
  · simp only [π16, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
    have hb' : (fun j : Fin nb => if h' : (Fin.natAdd na j).val < na then a ⟨(Fin.natAdd na j).val, h'⟩ else
        b ⟨(Fin.natAdd na j).val - na, by have := j.isLt; omega⟩) = b := by
      funext j
      have hnot : ¬ (Fin.natAdd na j).val < na := by simp
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    rw [hb']
    have hidx : (⟨(idx.val - 8) + 8, by have := idx.isLt; omega⟩ : Fin 16) = idx := Fin.ext (by dsimp; omega)
    simpa [hidx] using congrFun hb_eq ⟨idx.val - 8, by have := idx.isLt; omega⟩

/-- Helper: surjective linear pullback preserves `polarRank` identically! -/
theorem polarRank_comp_surjective {d₁ d₂ : ℕ} {f : Z2Fun d₂} (hf : f ∈ polySubspace d₂ 2)
    (P : (Fin d₁ → ZMod 2) →ₗ[ZMod 2] (Fin d₂ → ZMod 2)) (t : Fin d₂ → ZMod 2)
    (hsurj : Function.Surjective P) :
    polarRank (fun x => f (P x + t)) = polarRank f := by
  apply le_antisymm (polarRank_comp_affine_le hf P t)
  -- Pick a right-inverse linear map `R : (Fin d₂ → ZMod 2) →ₗ (Fin d₁ → ZMod 2)` with `P (R y) = y`!
  classical
  let s : Fin d₂ → (Fin d₁ → ZMod 2) := fun i => Classical.choose (hsurj (Pi.single i 1))
  have hs : ∀ i : Fin d₂, P (s i) = Pi.single i 1 := fun i => Classical.choose_spec (hsurj (Pi.single i 1))
  let R : (Fin d₂ → ZMod 2) →ₗ[ZMod 2] (Fin d₁ → ZMod 2) :=
    { toFun := fun y => ∑ i : Fin d₂, y i • s i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, mul_smul] }
  have hPR : ∀ y : Fin d₂ → ZMod 2, P (R y) = y := fun y => by
    simp only [R, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hs]
    funext k; simp [Pi.single_apply]
  have hcomp : (fun y => (fun x => f (P x + t)) (R y + 0)) = fun y => f (y + t) := by
    funext y; simp [hPR]
  have h1 := polarRank_comp_affine_le (comp_affine_mem_polySubspace hf P t) R 0
  rw [hcomp] at h1
  have h2 := polarRank_comp_affineEquiv hf (LinearEquiv.refl (ZMod 2) (Fin d₂ → ZMod 2)) t
  simpa using h2 ▸ h1

/-- Helper: if `f ∈ polySubspace d 2` has a kernel vector `v₀ ∈ ker (polarForm f)` NOT in `range L`
where `range L = ker h` (`h : (Fin d → ZMod 2) →ₗ ZMod 2`), then `polarRank (f ∘ L) = polarRank f`! -/
theorem polarRank_comp_eq_of_ker_not_le_range {d d' : ℕ} {f : Z2Fun d} (hf : f ∈ polySubspace d 2)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (h : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hrng : LinearMap.range L = LinearMap.ker h)
    {v₀ : Fin d → ZMod 2} (hv₀_ker : v₀ ∈ LinearMap.ker (polarForm f)) (hv₀_h : h v₀ = 1) :
    polarRank (fun x => f (L x + t)) = polarRank f := by
  apply le_antisymm (polarRank_comp_affine_le hf L t)
  -- `L x ↦ polarForm f (L x)` has the same rank as `polarForm f` because every `y = L x + h y • v₀`!
  -- Define linear surjection `P : (Fin d' × ZMod 2 → ...)`? Even simpler: define `R : (Fin d → ZMod 2) →ₗ (Fin d' → ZMod 2)`
  -- such that `L (R y) = y + h y • v₀`!
  have hproj : ∀ y : Fin d → ZMod 2, y + h y • v₀ ∈ LinearMap.range L := fun y => by
    rw [hrng]; change h (y + h y • v₀) = 0
    rw [map_add, map_smul, smul_eq_mul, hv₀_h, mul_one, z2_add_self]
  classical
  let s : Fin d → (Fin d' → ZMod 2) := fun i => Classical.choose (hproj (Pi.single i 1))
  have hs : ∀ i : Fin d, L (s i) = Pi.single i 1 + h (Pi.single i 1) • v₀ :=
    fun i => Classical.choose_spec (hproj (Pi.single i 1))
  let R : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d' → ZMod 2) :=
    { toFun := fun y => ∑ i : Fin d, y i • s i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, mul_smul] }
  have hLR : ∀ y : Fin d → ZMod 2, L (R y) = y + h y • v₀ := fun y => by
    have hy : y = ∑ i : Fin d, y i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
    simp only [R, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hs, smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← hy]
    · conv_rhs => rw [hy, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.sum_smul, mul_smul]
  -- Now `polarForm (fun y => (fun x => f (L x + t)) (R y + 0)) = polarForm f`!
  have hpol_eq : polarForm (fun y => (fun x => f (L x + t)) (R y + 0)) = polarForm f := by
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    rw [polarForm_comp_affine (comp_affine_mem_polySubspace hf L t) R 0 a b,
      polarForm_comp_affine hf L t (R a) (R b), hLR a, hLR b]
    have hka : polarForm f (h a • v₀) (b + h b • v₀) = 0 := by
      rw [map_smul, LinearMap.smul_apply, hv₀_ker]; simp
    have hkb : polarForm f a (h b • v₀) = 0 := by
      rw [polarForm_symm, map_smul, LinearMap.smul_apply, hv₀_ker]; simp
    rw [LinearMap.map_add (polarForm f), LinearMap.add_apply, hka, add_zero, map_add, hkb, add_zero]
  have h1 := polarRank_comp_affine_le (comp_affine_mem_polySubspace hf L t) R 0
  unfold polarRank at h1 ⊢
  rwa [hpol_eq] at h1

/-- Exact block-diagonal polar rank of `Q16Mask c` on `Fin 16 → ZMod 2`!
Each of the 4 disjoint 4D blocks `{0,1,8,9}, {2,3,10,11}, {4,5,12,13}, {6,7,14,15}` contributes
its exact rank independently! -/
def rkRatBlock (a b : ZMod 2) : ℕ := if b ≠ 0 then 4 else if a ≠ 0 then 2 else 0
def rkF4Block (a b : ZMod 2) : ℕ := if a ≠ 0 ∨ b ≠ 0 then 4 else 0

/-- Exact `polarMat` of `Q16Mask c` on `Fin 16 → ZMod 2` (block-diagonal on the 4 blocks!). -/
private def q16BlockMat0 (a b : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![![0, 0, a, b], ![0, 0, b, 0], ![a, b, 0, 0], ![b, 0, 0, 0]]

private def q16BlockMatF4 (a b : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![![0, 0, a, a + b], ![0, 0, a + b, b], ![a, a + b, 0, 0], ![a + b, b, 0, 0]]

private theorem rank_q16BlockMat0 (a b : ZMod 2) :
    Matrix.rank (q16BlockMat0 a b) = rkRatBlock a b := by
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (q16BlockMat0 a b).mulVecLin) =
      4 - rkRatBlock a b := by
    let e : LinearMap.ker (q16BlockMat0 a b).mulVecLin ≃ { v : Fin 4 → ZMod 2 // (q16BlockMat0 a b).mulVec v = 0 } :=
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : Nat.card (LinearMap.ker (q16BlockMat0 a b).mulVecLin) = 2 ^ (4 - rkRatBlock a b) := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      revert a b; decide
    have hpow : Nat.card (LinearMap.ker (q16BlockMat0 a b).mulVecLin) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker (q16BlockMat0 a b).mulVecLin) := by
      classical
      have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (q16BlockMat0 a b).mulVecLin)
      simpa [ZMod.card 2] using h
    rw [hcard] at hpow
    exact (Nat.pow_right_injective (by decide : 1 < 2) hpow).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (q16BlockMat0 a b).mulVecLin
  rw [Module.finrank_fin_fun, hker] at hrn
  unfold Matrix.rank
  have hle : rkRatBlock a b ≤ 4 := by unfold rkRatBlock; split_ifs <;> omega
  omega

private theorem rank_q16BlockMatF4 (a b : ZMod 2) :
    Matrix.rank (q16BlockMatF4 a b) = rkF4Block a b := by
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (q16BlockMatF4 a b).mulVecLin) =
      4 - rkF4Block a b := by
    let e : LinearMap.ker (q16BlockMatF4 a b).mulVecLin ≃ { v : Fin 4 → ZMod 2 // (q16BlockMatF4 a b).mulVec v = 0 } :=
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : Nat.card (LinearMap.ker (q16BlockMatF4 a b).mulVecLin) = 2 ^ (4 - rkF4Block a b) := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      revert a b; decide
    have hpow : Nat.card (LinearMap.ker (q16BlockMatF4 a b).mulVecLin) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker (q16BlockMatF4 a b).mulVecLin) := by
      classical
      have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (q16BlockMatF4 a b).mulVecLin)
      simpa [ZMod.card 2] using h
    rw [hcard] at hpow
    exact (Nat.pow_right_injective (by decide : 1 < 2) hpow).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (q16BlockMatF4 a b).mulVecLin
  rw [Module.finrank_fin_fun, hker] at hrn
  unfold Matrix.rank
  have hle : rkF4Block a b ≤ 4 := by unfold rkF4Block; split_ifs <;> omega
  omega

/-- Block-coordinate map `q16Idx s k ∈ Fin 16`: block `s` uses coords `{2s, 2s+1, 8+2s, 8+2s+1}`. -/
private def q16Idx (s k : Fin 4) : Fin 16 :=
  match k.val with
  | 0 => ⟨2 * s.val, by omega⟩
  | 1 => ⟨2 * s.val + 1, by omega⟩
  | 2 => ⟨8 + 2 * s.val, by omega⟩
  | _ => ⟨8 + 2 * s.val + 1, by omega⟩

private def q16BlockOf (i : Fin 16) : Fin 4 :=
  ⟨(i.val % 8) / 2, by omega⟩

def q16BasisPolMat (p : Fin 8) (i j : Fin 16) : ZMod 2 :=
  Q16Basis p (Pi.single i 1 + Pi.single j 1) + Q16Basis p (Pi.single i 1) + Q16Basis p (Pi.single j 1) + Q16Basis p 0

private def q16BasisBlockEntry (p : Fin 8) (k k' : Fin 4) : ZMod 2 :=
  match p.val with
  | 0 => q16BlockMat0 1 0 k k'
  | 1 => q16BlockMat0 0 1 k k'
  | 2 => q16BlockMat0 1 0 k k'
  | 3 => q16BlockMat0 0 1 k k'
  | 4 => q16BlockMat0 1 0 k k'
  | 5 => q16BlockMat0 0 1 k k'
  | 6 => q16BlockMatF4 1 0 k k'
  | _ => q16BlockMatF4 0 1 k k'

private theorem q16BasisPolMat_eq_block :
    ∀ (p : Fin 8) (s s' k k' : Fin 4),
      q16BasisPolMat p (q16Idx s k) (q16Idx s' k') =
        if s = s' ∧ p.val / 2 = s.val then q16BasisBlockEntry p k k' else 0 := by
  decide

private theorem q16Idx_inj : ∀ (s a b : Fin 4), q16Idx s a = q16Idx s b → a = b := by
  decide

private theorem q16Idx_mem_filter :
    ∀ (s : Fin 4) (i : Fin 16), q16BlockOf i = s ↔ ∃ k : Fin 4, q16Idx s k = i := by
  decide

private def q16Equiv : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun p := q16Idx p.1 p.2
  invFun i :=
    if h : i.val < 8 then (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
    else (⟨(i.val - 8) / 2, by have := i.isLt; omega⟩, ⟨2 + (i.val - 8) % 2, by omega⟩)
  left_inv p := by revert p; decide
  right_inv i := by revert i; decide

private theorem Q16Basis_eq_of_block_eq (p : Fin 8) (z₁ z₂ : Fin 16 → ZMod 2)
    (h : ∀ k : Fin 4, z₁ (q16Idx ⟨p.val / 2, by omega⟩ k) = z₂ (q16Idx ⟨p.val / 2, by omega⟩ k)) :
    Q16Basis p z₁ = Q16Basis p z₂ := by
  have he : ∀ (q : Fin 8),
      (∀ k : Fin 4, z₁ (q16Idx ⟨q.val / 2, by omega⟩ k) = z₂ (q16Idx ⟨q.val / 2, by omega⟩ k)) →
      ∀ (s : Fin 4), q.val / 2 = s.val → ∀ (k : Fin 4) (i : Fin 16),
      q16Idx s k = i → z₁ i = z₂ i := fun q hq s hs k i hi => by
    have h1 := hq k
    have hs' : (⟨q.val / 2, by omega⟩ : Fin 4) = s := Fin.ext hs
    rw [hs', hi] at h1; exact h1
  match p with
  | ⟨0, _⟩ =>
      have h0 := he ⟨0, by decide⟩ h 0 rfl 0 0 rfl; have h2 := he ⟨0, by decide⟩ h 0 rfl 2 8 rfl
      change z₁ 0 * z₁ 8 = z₂ 0 * z₂ 8; rw [h0, h2]
  | ⟨1, _⟩ =>
      have h0 := he ⟨1, by decide⟩ h 0 rfl 0 0 rfl; have h1 := he ⟨1, by decide⟩ h 0 rfl 1 1 rfl
      have h2 := he ⟨1, by decide⟩ h 0 rfl 2 8 rfl; have h3 := he ⟨1, by decide⟩ h 0 rfl 3 9 rfl
      change z₁ 0 * z₁ 9 + z₁ 1 * z₁ 8 = z₂ 0 * z₂ 9 + z₂ 1 * z₂ 8; rw [h0, h1, h2, h3]
  | ⟨2, _⟩ =>
      have h0 := he ⟨2, by decide⟩ h 1 rfl 0 2 rfl; have h2 := he ⟨2, by decide⟩ h 1 rfl 2 10 rfl
      change z₁ 2 * z₁ 10 = z₂ 2 * z₂ 10; rw [h0, h2]
  | ⟨3, _⟩ =>
      have h0 := he ⟨3, by decide⟩ h 1 rfl 0 2 rfl; have h1 := he ⟨3, by decide⟩ h 1 rfl 1 3 rfl
      have h2 := he ⟨3, by decide⟩ h 1 rfl 2 10 rfl; have h3 := he ⟨3, by decide⟩ h 1 rfl 3 11 rfl
      change z₁ 2 * z₁ 11 + z₁ 3 * z₁ 10 = z₂ 2 * z₂ 11 + z₂ 3 * z₂ 10; rw [h0, h1, h2, h3]
  | ⟨4, _⟩ =>
      have h0 := he ⟨4, by decide⟩ h 2 rfl 0 4 rfl; have h2 := he ⟨4, by decide⟩ h 2 rfl 2 12 rfl
      change z₁ 4 * z₁ 12 = z₂ 4 * z₂ 12; rw [h0, h2]
  | ⟨5, _⟩ =>
      have h0 := he ⟨5, by decide⟩ h 2 rfl 0 4 rfl; have h1 := he ⟨5, by decide⟩ h 2 rfl 1 5 rfl
      have h2 := he ⟨5, by decide⟩ h 2 rfl 2 12 rfl; have h3 := he ⟨5, by decide⟩ h 2 rfl 3 13 rfl
      change z₁ 4 * z₁ 13 + z₁ 5 * z₁ 12 = z₂ 4 * z₂ 13 + z₂ 5 * z₂ 12; rw [h0, h1, h2, h3]
  | ⟨6, _⟩ =>
      have h0 := he ⟨6, by decide⟩ h 3 rfl 0 6 rfl; have h1 := he ⟨6, by decide⟩ h 3 rfl 1 7 rfl
      have h2 := he ⟨6, by decide⟩ h 3 rfl 2 14 rfl; have h3 := he ⟨6, by decide⟩ h 3 rfl 3 15 rfl
      change z₁ 6 * (z₁ 14 + z₁ 15) + z₁ 7 * z₁ 14 = z₂ 6 * (z₂ 14 + z₂ 15) + z₂ 7 * z₂ 14; rw [h0, h1, h2, h3]
  | ⟨7, _⟩ =>
      have h0 := he ⟨7, by decide⟩ h 3 rfl 0 6 rfl; have h1 := he ⟨7, by decide⟩ h 3 rfl 1 7 rfl
      have h2 := he ⟨7, by decide⟩ h 3 rfl 2 14 rfl; have h3 := he ⟨7, by decide⟩ h 3 rfl 3 15 rfl
      change z₁ 6 * z₁ 15 + z₁ 7 * (z₁ 14 + z₁ 15) = z₂ 6 * z₂ 15 + z₂ 7 * (z₂ 14 + z₂ 15); rw [h0, h1, h2, h3]

/-- Exact block-diagonal polar rank of `Q16Mask c`! -/
theorem polarRank_Q16Mask (c : Fin 8 → ZMod 2) :
    polarRank (Q16Mask c) =
      rkRatBlock (c 0) (c 1) + rkRatBlock (c 2) (c 3) +
      rkRatBlock (c 4) (c 5) + rkF4Block (c 6) (c 7) := by
  rw [polarRank_eq_matrixRank_polarMat]
  let M : Matrix (Fin 16) (Fin 16) (ZMod 2) := Matrix.of (polarMatLM 16 (Q16Mask c))
  let B0 := q16BlockMat0 (c 0) (c 1)
  let B1 := q16BlockMat0 (c 2) (c 3)
  let B2 := q16BlockMat0 (c 4) (c 5)
  let B3 := q16BlockMatF4 (c 6) (c 7)
  have hM_entry : ∀ (s s' k k' : Fin 4),
      M (q16Idx s k) (q16Idx s' k') =
        if s = s' then
          match s.val with
          | 0 => B0 k k'
          | 1 => B1 k k'
          | 2 => B2 k k'
          | _ => B3 k k'
        else 0 := by
    have hbasis_mat : ∀ (p : Fin 8) (i j : Fin 16),
        polarForm (Q16Basis p) (Pi.single i 1) (Pi.single j 1) = q16BasisPolMat p i j := fun p i j => by
      rw [polarForm_eq_polarVal (Q16Basis_mem_polySubspace p)]; rfl
    have hM_sum : ∀ (i j : Fin 16), M i j = ∑ p : Fin 8, c p * q16BasisPolMat p i j := fun i j => by
      simp only [M, Matrix.of_apply, polarMatLM, LinearMap.coe_mk, AddHom.coe_mk, Q16Mask]
      rw [polarForm_finset_sum]
      simp only [LinearMap.sum_apply, polarForm_smul, LinearMap.smul_apply, smul_eq_mul, hbasis_mat]
    have hlin0 : ∀ (a b : ZMod 2) (k k' : Fin 4),
        a * q16BlockMat0 1 0 k k' + b * q16BlockMat0 0 1 k k' = q16BlockMat0 a b k k' := by
      intro a b k k'; fin_cases k <;> fin_cases k' <;> simp [q16BlockMat0]
    have hlinF4 : ∀ (a b : ZMod 2) (k k' : Fin 4),
        a * q16BlockMatF4 1 0 k k' + b * q16BlockMatF4 0 1 k k' = q16BlockMatF4 a b k k' := by
      intro a b k k'; fin_cases k <;> fin_cases k' <;> simp [q16BlockMatF4]
    intro s s' k k'
    rw [hM_sum, Fin.sum_univ_eight]
    simp_rw [q16BasisPolMat_eq_block]
    by_cases hss : s = s'
    · subst hss; simp only [↓reduceIte, true_and]
      have hv0 : (0 : Fin 8).val = 0 := rfl
      have hv1 : (1 : Fin 8).val = 1 := rfl
      have hv2 : (2 : Fin 8).val = 2 := rfl
      have hv3 : (3 : Fin 8).val = 3 := rfl
      have hv4 : (4 : Fin 8).val = 4 := rfl
      have hv5 : (5 : Fin 8).val = 5 := rfl
      have hv6 : (6 : Fin 8).val = 6 := rfl
      have hv7 : (7 : Fin 8).val = 7 := rfl
      match s with
      | ⟨0, _⟩ =>
          simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, q16BasisBlockEntry]
          norm_num
          exact hlin0 (c 0) (c 1) k k'
      | ⟨1, _⟩ =>
          simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, q16BasisBlockEntry]
          norm_num
          exact hlin0 (c 2) (c 3) k k'
      | ⟨2, _⟩ =>
          simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, q16BasisBlockEntry]
          norm_num
          exact hlin0 (c 4) (c 5) k k'
      | ⟨3, _⟩ =>
          simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, q16BasisBlockEntry]
          norm_num
          exact hlinF4 (c 6) (c 7) k k'
    · simp [hss]
  -- Hence `ker M.mulVecLin ≃ₗ ker B0.mulVecLin × ker B1.mulVecLin × ker B2.mulVecLin × ker B3.mulVecLin`!
  have hmem_ker : ∀ v : Fin 16 → ZMod 2,
      v ∈ LinearMap.ker M.mulVecLin ↔
        (fun k => v (q16Idx 0 k)) ∈ LinearMap.ker B0.mulVecLin ∧
        (fun k => v (q16Idx 1 k)) ∈ LinearMap.ker B1.mulVecLin ∧
        (fun k => v (q16Idx 2 k)) ∈ LinearMap.ker B2.mulVecLin ∧
        (fun k => v (q16Idx 3 k)) ∈ LinearMap.ker B3.mulVecLin := by
    intro v
    have hrow : ∀ (s k : Fin 4), M.mulVecLin v (q16Idx s k) =
        match s.val with
        | 0 => B0.mulVecLin (fun k' => v (q16Idx 0 k')) k
        | 1 => B1.mulVecLin (fun k' => v (q16Idx 1 k')) k
        | 2 => B2.mulVecLin (fun k' => v (q16Idx 2 k')) k
        | _ => B3.mulVecLin (fun k' => v (q16Idx 3 k')) k := by
      intro s k
      change (∑ j : Fin 16, M (q16Idx s k) j * v j) = _
      rw [← Equiv.sum_comp q16Equiv, Fintype.sum_prod_type]
      change (∑ s' : Fin 4, ∑ k' : Fin 4, M (q16Idx s k) (q16Idx s' k') * v (q16Idx s' k')) = _
      have hterm : ∀ s' : Fin 4, (∑ k' : Fin 4, M (q16Idx s k) (q16Idx s' k') * v (q16Idx s' k')) =
          if s' = s then ∑ k' : Fin 4,
            (match s.val with | 0 => B0 k k' | 1 => B1 k k' | 2 => B2 k k' | _ => B3 k k') * v (q16Idx s k')
          else 0 := fun s' => by
        by_cases hss : s' = s
        · subst hss; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun k' _ => by rw [hM_entry s' s' k k']; simp only [↓reduceIte]
        · simp only [hss, ↓reduceIte]
          refine Finset.sum_eq_zero fun k' _ => by rw [hM_entry s s' k k']; simp only [Ne.symm hss, ↓reduceIte, zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    constructor
    · intro hv
      refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_, funext fun k => ?_⟩
      · have h := congrFun hv (q16Idx 0 k); rw [hrow 0 k] at h; exact h
      · have h := congrFun hv (q16Idx 1 k); rw [hrow 1 k] at h; exact h
      · have h := congrFun hv (q16Idx 2 k); rw [hrow 2 k] at h; exact h
      · have h := congrFun hv (q16Idx 3 k); rw [hrow 3 k] at h; exact h
    · rintro ⟨h0, h1, h2, h3⟩
      funext i
      rw [← q16Equiv.apply_symm_apply i]
      rcases q16Equiv.symm i with ⟨s, k⟩
      change M.mulVecLin v (q16Idx s k) = 0
      rw [hrow s k]
      fin_cases s
      · exact congrFun h0 k
      · exact congrFun h1 k
      · exact congrFun h2 k
      · exact congrFun h3 k
  let eKer : LinearMap.ker M.mulVecLin ≃ₗ[ZMod 2]
      (LinearMap.ker B0.mulVecLin × LinearMap.ker B1.mulVecLin) ×
      (LinearMap.ker B2.mulVecLin × LinearMap.ker B3.mulVecLin) :=
    { toFun := fun v =>
        ((⟨fun k => v.1 (q16Idx 0 k), ((hmem_ker v.1).mp v.2).1⟩,
          ⟨fun k => v.1 (q16Idx 1 k), ((hmem_ker v.1).mp v.2).2.1⟩),
         (⟨fun k => v.1 (q16Idx 2 k), ((hmem_ker v.1).mp v.2).2.2.1⟩,
          ⟨fun k => v.1 (q16Idx 3 k), ((hmem_ker v.1).mp v.2).2.2.2⟩))
      invFun := fun p =>
        ⟨fun i => match (q16Equiv.symm i).1.val with
          | 0 => p.1.1.1 (q16Equiv.symm i).2
          | 1 => p.1.2.1 (q16Equiv.symm i).2
          | 2 => p.2.1.1 (q16Equiv.symm i).2
          | _ => p.2.2.1 (q16Equiv.symm i).2,
         (hmem_ker _).mpr ⟨by
            have : (fun k => match (q16Equiv.symm (q16Idx 0 k)).1.val with
                | 0 => p.1.1.1 (q16Equiv.symm (q16Idx 0 k)).2 | 1 => p.1.2.1 (q16Equiv.symm (q16Idx 0 k)).2
                | 2 => p.2.1.1 (q16Equiv.symm (q16Idx 0 k)).2 | _ => p.2.2.1 (q16Equiv.symm (q16Idx 0 k)).2) = p.1.1.1 := by
              funext k; have h := q16Equiv.symm_apply_apply (0, k); change q16Equiv.symm (q16Idx 0 k) = (0, k) at h; simp [h]
            rw [this]; exact p.1.1.2,
          by
            have : (fun k => match (q16Equiv.symm (q16Idx 1 k)).1.val with
                | 0 => p.1.1.1 (q16Equiv.symm (q16Idx 1 k)).2 | 1 => p.1.2.1 (q16Equiv.symm (q16Idx 1 k)).2
                | 2 => p.2.1.1 (q16Equiv.symm (q16Idx 1 k)).2 | _ => p.2.2.1 (q16Equiv.symm (q16Idx 1 k)).2) = p.1.2.1 := by
              funext k; have h := q16Equiv.symm_apply_apply (1, k); change q16Equiv.symm (q16Idx 1 k) = (1, k) at h; simp [h]
            rw [this]; exact p.1.2.2,
          by
            have : (fun k => match (q16Equiv.symm (q16Idx 2 k)).1.val with
                | 0 => p.1.1.1 (q16Equiv.symm (q16Idx 2 k)).2 | 1 => p.1.2.1 (q16Equiv.symm (q16Idx 2 k)).2
                | 2 => p.2.1.1 (q16Equiv.symm (q16Idx 2 k)).2 | _ => p.2.2.1 (q16Equiv.symm (q16Idx 2 k)).2) = p.2.1.1 := by
              funext k; have h := q16Equiv.symm_apply_apply (2, k); change q16Equiv.symm (q16Idx 2 k) = (2, k) at h; simp [h]
            rw [this]; exact p.2.1.2,
          by
            have : (fun k => match (q16Equiv.symm (q16Idx 3 k)).1.val with
                | 0 => p.1.1.1 (q16Equiv.symm (q16Idx 3 k)).2 | 1 => p.1.2.1 (q16Equiv.symm (q16Idx 3 k)).2
                | 2 => p.2.1.1 (q16Equiv.symm (q16Idx 3 k)).2 | _ => p.2.2.1 (q16Equiv.symm (q16Idx 3 k)).2) = p.2.2.1 := by
              funext k; have h := q16Equiv.symm_apply_apply (3, k); change q16Equiv.symm (q16Idx 3 k) = (3, k) at h; simp [h]
            rw [this]; exact p.2.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        apply Subtype.ext; funext i
        have h := q16Equiv.apply_symm_apply i
        rcases hs : q16Equiv.symm i with ⟨s, k⟩
        rw [hs] at h; change q16Idx s k = i at h
        dsimp only; rw [hs]
        match s with
        | ⟨0, _⟩ => exact congrArg v.1 h
        | ⟨1, _⟩ => exact congrArg v.1 h
        | ⟨2, _⟩ => exact congrArg v.1 h
        | ⟨3, _⟩ => exact congrArg v.1 h
      right_inv := fun p => by
        rcases p with ⟨⟨p0, p1⟩, ⟨p2, p3⟩⟩
        refine Prod.ext (Prod.ext (Subtype.ext (funext fun k => ?_)) (Subtype.ext (funext fun k => ?_)))
          (Prod.ext (Subtype.ext (funext fun k => ?_)) (Subtype.ext (funext fun k => ?_)))
        · have h := q16Equiv.symm_apply_apply (0, k); change q16Equiv.symm (q16Idx 0 k) = (0, k) at h; simp [h]
        · have h := q16Equiv.symm_apply_apply (1, k); change q16Equiv.symm (q16Idx 1 k) = (1, k) at h; simp [h]
        · have h := q16Equiv.symm_apply_apply (2, k); change q16Equiv.symm (q16Idx 2 k) = (2, k) at h; simp [h]
        · have h := q16Equiv.symm_apply_apply (3, k); change q16Equiv.symm (q16Idx 3 k) = (3, k) at h; simp [h] }
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker B0.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker B1.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker B2.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.ker B3.mulVecLin) := by
    rw [eKer.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]; ring
  have hM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h0 := LinearMap.finrank_range_add_finrank_ker B0.mulVecLin
  have h1 := LinearMap.finrank_range_add_finrank_ker B1.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker B2.mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker B3.mulVecLin
  rw [Module.finrank_fin_fun] at hM h0 h1 h2 h3
  have r0 := rank_q16BlockMat0 (c 0) (c 1)
  have r1 := rank_q16BlockMat0 (c 2) (c 3)
  have r2 := rank_q16BlockMat0 (c 4) (c 5)
  have r3 := rank_q16BlockMatF4 (c 6) (c 7)
  dsimp only [B0, B1, B2, B3] at h0 h1 h2 h3 hker_eq
  change Matrix.rank M = _
  unfold Matrix.rank at r0 r1 r2 r3 ⊢
  omega

/-- If `c` is supported only on block `s` (`c p = 0` for `p / 2 ≠ s`), then `Pi.single i 1 ∈ ker (polarForm (Q16Mask c))`
for EVERY `i : Fin 16` with `q16BlockOf i ≠ s`! -/
private theorem single_mem_ker_Q16Mask_of_block_ne (c : Fin 8 → ZMod 2) (s : Fin 4)
    (hsupp : ∀ p : Fin 8, p.val / 2 ≠ s.val → c p = 0)
    {i : Fin 16} (hi : q16BlockOf i ≠ s) :
    Pi.single i 1 ∈ LinearMap.ker (polarForm (Q16Mask c)) := by
  refine LinearMap.ext fun y => ?_
  have hy : y = ∑ j : Fin 16, y j • Pi.single j 1 := by funext k; simp [Pi.single_apply]
  change polarForm (Q16Mask c) (Pi.single i 1) y = 0
  rw [hy, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  suffices h0 : polarForm (Q16Mask c) (Pi.single i 1) (Pi.single j 1) = 0 by rw [h0, mul_zero]
  unfold Q16Mask
  rw [polarForm_finset_sum]
  simp only [LinearMap.sum_apply, polarForm_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.val / 2 = s.val
  · have hbp : polarForm (Q16Basis p) (Pi.single i 1) (Pi.single j 1) = 0 := by
      rw [polarForm_eq_polarVal (Q16Basis_mem_polySubspace p)]
      change q16BasisPolMat p i j = 0
      rw [← q16Equiv.apply_symm_apply i, ← q16Equiv.apply_symm_apply j]
      rcases hi_eq : q16Equiv.symm i with ⟨si, ki⟩
      rcases hj_eq : q16Equiv.symm j with ⟨sj, kj⟩
      change q16BasisPolMat p (q16Idx si ki) (q16Idx sj kj) = 0
      rw [q16BasisPolMat_eq_block]
      have hsi : q16BlockOf i = si := by
        have := q16Equiv.apply_symm_apply i; rw [hi_eq] at this
        change q16Idx si ki = i at this
        have hmem := (q16Idx_mem_filter si i).mpr ⟨ki, this⟩
        exact hmem
      have hne_s : ¬ (si = sj ∧ p.val / 2 = si.val) := by
        rintro ⟨_, h2⟩; apply hi; rw [hsi]; exact Fin.ext (hp.symm.trans h2).symm
      simp [hne_s]
    rw [hbp, mul_zero]
  · rw [hsupp p hp, zero_mul]

/-- Helper: on ANY 3-variable space (or codim-1 hyperplane inside a 4-variable block), every quadratic
function has `polarRank ≤ 2`! -/
private theorem polarRank_Q16Mask_block_hyperplane_le_two (c : Fin 8 → ZMod 2) (s : Fin 4)
    (hsupp : ∀ p : Fin 8, p.val / 2 ≠ s.val → c p = 0)
    (h16 : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hh_supp : ∀ i : Fin 16, q16BlockOf i ≠ s → h16 (Pi.single i 1) = 0)
    (hh_ne : h16 ≠ 0)
    {d' : ℕ} (P : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (t16 : Fin 16 → ZMod 2)
    (hP_ker : LinearMap.range P ≤ LinearMap.ker h16) :
    polarRank (fun x => Q16Mask c (P x + t16)) ≤ 2 := by
  let projS : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun z k => z (q16Idx s k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let h4 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => ∑ k : Fin 4, h16 (Pi.single (q16Idx s k) 1) * w k
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hh16_eq : ∀ z : Fin 16 → ZMod 2, h16 z = h4 (projS z) := fun z => by
    have hz : z = ∑ i : Fin 16, z i • Pi.single i 1 := by funext j; simp [Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    simp only [map_smul, smul_eq_mul, h4, projS, LinearMap.coe_mk, AddHom.coe_mk]
    have hsub : (∑ i : Fin 16, z i * h16 (Pi.single i 1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 16 => q16BlockOf i = s), z i * h16 (Pi.single i 1) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni => ?_
      have hne : q16BlockOf i ≠ s := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      rw [hh_supp i hne, mul_zero]
    rw [hsub]
    have hfilt : Finset.univ.filter (fun i : Fin 16 => q16BlockOf i = s) = Finset.univ.image (q16Idx s) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact q16Idx_mem_filter s i
    rw [hfilt, Finset.sum_image (fun a _ b _ hab => q16Idx_inj s a b hab)]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hh4_ne : h4 ≠ 0 := by
    intro h0; apply hh_ne; refine LinearMap.ext fun z => ?_
    rw [hh16_eq z, h0]; rfl
  have hrng_le : LinearMap.range (projS.comp P) ≤ LinearMap.ker h4 := by
    rintro _ ⟨x, rfl⟩
    change h4 (projS (P x)) = 0
    rw [← hh16_eq (P x)]
    exact hP_ker ⟨x, rfl⟩
  have hker4_rk : Module.finrank (ZMod 2) (LinearMap.ker h4) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker h4
    rw [Module.finrank_fin_fun] at hrn
    have hrng1 : Module.finrank (ZMod 2) (LinearMap.range h4) = 1 := by
      have hex : ∃ w, h4 w ≠ 0 := by
        by_contra hall; push Not at hall; apply hh4_ne; exact LinearMap.ext hall
      rcases hex with ⟨w, hw⟩
      have htop : LinearMap.range h4 = ⊤ := by
        apply le_antisymm le_top
        intro y _
        rcases z2_eq_zero_or_one y with rfl | rfl
        · exact ⟨0, map_zero _⟩
        · rcases z2_eq_zero_or_one (h4 w) with h0 | h1
          · exact absurd h0 hw
          · exact ⟨w, h1⟩
      rw [htop, finrank_top, Module.finrank_self]
    omega
  let b3 := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker h4) hker4_rk
  let ι3 : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) := (LinearMap.ker h4).subtype.comp b3.equivFun.symm.toLinearMap
  let R3 : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun x => b3.equivFun ⟨projS (P x), hrng_le ⟨x, rfl⟩⟩
      map_add' := fun x y => by
        have h : (⟨projS (P (x + y)), hrng_le ⟨x + y, rfl⟩⟩ : LinearMap.ker h4) =
            ⟨projS (P x), hrng_le ⟨x, rfl⟩⟩ + ⟨projS (P y), hrng_le ⟨y, rfl⟩⟩ := by
          apply Subtype.ext; simp [map_add]
        rw [h, map_add]
      map_smul' := fun r x => by
        have h : (⟨projS (P (r • x)), hrng_le ⟨r • x, rfl⟩⟩ : LinearMap.ker h4) =
            r • ⟨projS (P x), hrng_le ⟨x, rfl⟩⟩ := by
          apply Subtype.ext; simp [map_smul]
        rw [h, map_smul]; rfl }
  let lift4 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
    { toFun := fun w => ∑ k : Fin 4, w k • Pi.single (q16Idx s k) 1
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.smul_sum, mul_smul] }
  let Q4 : Z2Fun 4 := fun w => Q16Mask c (lift4 w + 0)
  have hQ4_mem : Q4 ∈ polySubspace 4 2 :=
    comp_affine_mem_polySubspace (Q16Mask_mem_polySubspace c) lift4 0
  have hQ4_eq : ∀ z : Fin 16 → ZMod 2, Q16Mask c z = Q4 (projS z) := fun z => by
    change ∑ p : Fin 8, c p * Q16Basis p z = ∑ p : Fin 8, c p * Q16Basis p (lift4 (projS z) + 0)
    rw [add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.val / 2 = s.val
    · congr 1
      have hcoord : ∀ k : Fin 4, z (q16Idx s k) = lift4 (projS z) (q16Idx s k) := fun k => by
        symm
        simp only [lift4, projS, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        have hterm : ∀ k' : Fin 4, z (q16Idx s k') * (if q16Idx s k = q16Idx s k' then (1 : ZMod 2) else 0) =
            if k' = k then z (q16Idx s k) else 0 := fun k' => by
          by_cases hkk : k' = k
          · subst hkk; simp
          · have hne : q16Idx s k ≠ q16Idx s k' := fun h => hkk (q16Idx_inj s k k' h).symm
            simp [hkk, hne]
        simp_rw [hterm]; simp
      have hs_eq : (⟨p.val / 2, by omega⟩ : Fin 4) = s := Fin.ext hp
      exact Q16Basis_eq_of_block_eq p z (lift4 (projS z)) (fun k => by rw [hs_eq]; exact hcoord k)
    · rw [hsupp p hp, zero_mul, zero_mul]
  let Q3 : Z2Fun 3 := fun u => Q4 (ι3 u + projS t16)
  have hQ3_mem : Q3 ∈ polySubspace 3 2 :=
    comp_affine_mem_polySubspace hQ4_mem ι3 (projS t16)
  have hfactor : (fun x => Q16Mask c (P x + t16)) = fun x => Q3 (R3 x + 0) := by
    funext x
    change Q16Mask c (P x + t16) = Q4 (ι3 (R3 x + 0) + projS t16)
    rw [add_zero, hQ4_eq (P x + t16), map_add]
    have hιR : ι3 (R3 x) = projS (P x) := by simp [ι3, R3]
    rw [hιR]
  rw [hfactor]
  have hle3 : polarRank Q3 ≤ 2 := by
    obtain ⟨r, hr⟩ := even_polarRank Q3
    have h3 := LinearMap.finrank_range_add_finrank_ker (polarForm Q3)
    rw [Module.finrank_fin_fun] at h3
    unfold polarRank at hr ⊢
    omega
  exact (polarRank_comp_affine_le hQ3_mem R3 0).trans hle3

private theorem rkRatBlock_eq_zero_iff (a b : ZMod 2) : rkRatBlock a b = 0 ↔ a = 0 ∧ b = 0 := by
  revert a b; decide

private theorem rkF4Block_eq_zero_iff (a b : ZMod 2) : rkF4Block a b = 0 ↔ a = 0 ∧ b = 0 := by
  revert a b; decide

private theorem q16Mask_rank_le_two_bits (c : Fin 8 → ZMod 2) (hcne : c ≠ 0)
    (hrk : rkRatBlock (c 0) (c 1) + rkRatBlock (c 2) (c 3) + rkRatBlock (c 4) (c 5) + rkF4Block (c 6) (c 7) ≤ 2) :
    (c 1 = 0 ∧ c 3 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0) ∧
    ((c 0 = 1 ∧ c 2 = 0 ∧ c 4 = 0) ∨ (c 0 = 0 ∧ c 2 = 1 ∧ c 4 = 0) ∨ (c 0 = 0 ∧ c 2 = 0 ∧ c 4 = 1)) := by
  have h1 : c 1 = 0 := by
    by_contra h; have h4 : rkRatBlock (c 0) (c 1) = 4 := by simp [rkRatBlock, h]
    omega
  have h3 : c 3 = 0 := by
    by_contra h; have h4 : rkRatBlock (c 2) (c 3) = 4 := by simp [rkRatBlock, h]
    omega
  have h5 : c 5 = 0 := by
    by_contra h; have h4 : rkRatBlock (c 4) (c 5) = 4 := by simp [rkRatBlock, h]
    omega
  have h6 : c 6 = 0 := by
    by_contra h; have h4 : rkF4Block (c 6) (c 7) = 4 := by simp [rkF4Block, h]
    omega
  have h7 : c 7 = 0 := by
    by_contra h; have h4 : rkF4Block (c 6) (c 7) = 4 := by simp [rkF4Block, h]
    omega
  refine ⟨⟨h1, h3, h5, h6, h7⟩, ?_⟩
  simp only [h1, h3, h5, h6, h7, rkRatBlock, rkF4Block, ne_eq, not_true_eq_false, or_self, ↓reduceIte, add_zero] at hrk
  rcases z2_eq_zero_or_one (c 0) with h0 | h0 <;>
  rcases z2_eq_zero_or_one (c 2) with h2 | h2 <;>
  rcases z2_eq_zero_or_one (c 4) with h4 | h4
  · exfalso; apply hcne; funext p; fin_cases p <;> assumption
  · exact Or.inr (Or.inr ⟨h0, h2, h4⟩)
  · exact Or.inr (Or.inl ⟨h0, h2, h4⟩)
  · simp [h0, h2, h4] at hrk
  · exact Or.inl ⟨h0, h2, h4⟩
  · simp [h0, h2, h4] at hrk
  · simp [h0, h2, h4] at hrk
  · simp [h0, h2, h4] at hrk

private theorem polarRank_Q16Basis_le_two {p : Fin 8} (hp : p = 0 ∨ p = 2 ∨ p = 4) :
    polarRank (Q16Basis p) ≤ 2 := by
  have heq : Q16Basis p = Q16Mask (Pi.single p 1) := by
    funext z
    simp only [Q16Mask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq, polarRank_Q16Mask]
  rcases hp with rfl | rfl | rfl <;> decide

private theorem q16Mask_rank_le_four_of_nonrat (c : Fin 8 → ZMod 2)
    (hrk : rkRatBlock (c 0) (c 1) + rkRatBlock (c 2) (c 3) + rkRatBlock (c 4) (c 5) + rkF4Block (c 6) (c 7) ≤ 4)
    {p : Fin 8} (hp : p.val = 1 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7) (hcp : c p ≠ 0) :
    (∀ q : Fin 8, q.val / 2 ≠ p.val / 2 → c q = 0) ∧
    rkRatBlock (c 0) (c 1) + rkRatBlock (c 2) (c 3) + rkRatBlock (c 4) (c 5) + rkF4Block (c 6) (c 7) = 4 := by
  have hb : ∀ (a b : ZMod 2), rkRatBlock a b = 0 → a = 0 ∧ b = 0 := fun a b h => (rkRatBlock_eq_zero_iff a b).mp h
  have hf : ∀ (a b : ZMod 2), rkF4Block a b = 0 → a = 0 ∧ b = 0 := fun a b h => (rkF4Block_eq_zero_iff a b).mp h
  match p with
  | ⟨0, _⟩ => dsimp at hp; omega
  | ⟨1, _⟩ =>
      have hcp' : c 1 ≠ 0 := hcp
      have hblk : rkRatBlock (c 0) (c 1) = 4 := by simp [rkRatBlock, hcp']
      have z1 := hb (c 2) (c 3) (by omega); have z2 := hb (c 4) (c 5) (by omega); have z3 := hf (c 6) (c 7) (by omega)
      refine ⟨fun q hq => match q with
        | ⟨0, _⟩ | ⟨1, _⟩ => by dsimp at hq; omega
        | ⟨2, _⟩ => z1.1 | ⟨3, _⟩ => z1.2 | ⟨4, _⟩ => z2.1 | ⟨5, _⟩ => z2.2 | ⟨6, _⟩ => z3.1 | ⟨7, _⟩ => z3.2, by omega⟩
  | ⟨2, _⟩ => dsimp at hp; omega
  | ⟨3, _⟩ =>
      have hcp' : c 3 ≠ 0 := hcp
      have hblk : rkRatBlock (c 2) (c 3) = 4 := by simp [rkRatBlock, hcp']
      have z0 := hb (c 0) (c 1) (by omega); have z2 := hb (c 4) (c 5) (by omega); have z3 := hf (c 6) (c 7) (by omega)
      refine ⟨fun q hq => match q with
        | ⟨0, _⟩ => z0.1 | ⟨1, _⟩ => z0.2
        | ⟨2, _⟩ | ⟨3, _⟩ => by dsimp at hq; omega
        | ⟨4, _⟩ => z2.1 | ⟨5, _⟩ => z2.2 | ⟨6, _⟩ => z3.1 | ⟨7, _⟩ => z3.2, by omega⟩
  | ⟨4, _⟩ => dsimp at hp; omega
  | ⟨5, _⟩ =>
      have hcp' : c 5 ≠ 0 := hcp
      have hblk : rkRatBlock (c 4) (c 5) = 4 := by simp [rkRatBlock, hcp']
      have z0 := hb (c 0) (c 1) (by omega); have z1 := hb (c 2) (c 3) (by omega); have z3 := hf (c 6) (c 7) (by omega)
      refine ⟨fun q hq => match q with
        | ⟨0, _⟩ => z0.1 | ⟨1, _⟩ => z0.2 | ⟨2, _⟩ => z1.1 | ⟨3, _⟩ => z1.2
        | ⟨4, _⟩ | ⟨5, _⟩ => by dsimp at hq; omega
        | ⟨6, _⟩ => z3.1 | ⟨7, _⟩ => z3.2, by omega⟩
  | ⟨6, _⟩ =>
      have hcp' : c 6 ≠ 0 := hcp
      have hblk : rkF4Block (c 6) (c 7) = 4 := by simp [rkF4Block, hcp']
      have z0 := hb (c 0) (c 1) (by omega); have z1 := hb (c 2) (c 3) (by omega); have z2 := hb (c 4) (c 5) (by omega)
      refine ⟨fun q hq => match q with
        | ⟨0, _⟩ => z0.1 | ⟨1, _⟩ => z0.2 | ⟨2, _⟩ => z1.1 | ⟨3, _⟩ => z1.2 | ⟨4, _⟩ => z2.1 | ⟨5, _⟩ => z2.2
        | ⟨6, _⟩ | ⟨7, _⟩ => by dsimp at hq; omega, by omega⟩
  | ⟨7, _⟩ =>
      have hcp' : c 7 ≠ 0 := hcp
      have hblk : rkF4Block (c 6) (c 7) = 4 := by simp [rkF4Block, hcp']
      have z0 := hb (c 0) (c 1) (by omega); have z1 := hb (c 2) (c 3) (by omega); have z2 := hb (c 4) (c 5) (by omega)
      refine ⟨fun q hq => match q with
        | ⟨0, _⟩ => z0.1 | ⟨1, _⟩ => z0.2 | ⟨2, _⟩ => z1.1 | ⟨3, _⟩ => z1.2 | ⟨4, _⟩ => z2.1 | ⟨5, _⟩ => z2.2
        | ⟨6, _⟩ | ⟨7, _⟩ => by dsimp at hq; omega, by omega⟩

private theorem polyMulAsym_codim0_slackClosed1 {na nb d' : ℕ}
    (ha : 8 ≤ na) (hb : 8 ≤ nb) (hsum : 135 ≤ na + nb)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2)
    (hLinj : Function.Injective L) (hcod : d' = na + nb) :
    SlackClosed 1 (polyMulPullback (na := na) (nb := nb) L t) := by
  have hsurj : Function.Surjective L := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hker0 : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hLinj
    rw [hker0, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    have htop : LinearMap.range L = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    exact LinearMap.range_eq_top.mp htop
  let E : (Fin d' → ZMod 2) ≃ₗ[ZMod 2] (Fin (na + nb) → ZMod 2) := LinearEquiv.ofBijective L ⟨hLinj, hsurj⟩
  have hbounds := polyMulPullback_bounds (na := na) (nb := nb) (c := 0) L t hLinj (by omega)
  apply slackClosed1_of_rankBounded_qtrap (polyMulPullback L t)
    (polyMulPullback_ambient_le_poly2 L t) 4 8 (by omega) (by omega)
  · intro u hu v hv
    let u0 : Z2Fun (na + nb) := fun y => u (E.symm (y + t))
    let v0 : Z2Fun (na + nb) := fun y => v (E.symm (y + t))
    have hpull : ∀ f : Z2Fun d', f ∈ Vstar (ambientSubspace (polyMulPullback L t)) →
        (fun y => f (E.symm (y + t))) ∈ Vstar (ambientSubspace (polyMulZ2Asym na nb)) := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
          rcases hg with ⟨hgA, hgrk⟩
          let ρ0 : Z2Fun (na + nb) →ₗ[ZMod 2] Z2Fun d' :=
            { toFun := fun f x => f (L x + t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hgA' : g ∈ affineSubspace d' ⊔ LinearMap.range (ρ0.comp (mulQuadMaskLM na nb)) :=
            (ambientSubspace_polyMulPullback_eq L t) ▸ hgA
          rcases Submodule.mem_sup.mp hgA' with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
          have hg_quad : (aff + (ρ0.comp (mulQuadMaskLM na nb)) m) ∈ polySubspace d' 2 :=
            (polySubspace d' 2).add_mem (polySubspace_mono (by omega) haff)
              (comp_affine_mem_polySubspace (mulQuadMask_mem_polySubspace na nb m) L t)
          have hinv_eq : (fun y => (aff + (ρ0.comp (mulQuadMaskLM na nb)) m) (E.symm (y + t))) =
              (fun y => aff (E.symm y + E.symm t)) + mulQuadMask na nb m := by
            funext y
            change aff (E.symm (y + t)) + mulQuadMask na nb m (L (E.symm (y + t)) + t) =
              aff (E.symm y + E.symm t) + mulQuadMask na nb m y
            have hEL : L (E.symm (y + t)) + t = y := by
              have h1 : L (E.symm (y + t)) = y + t := E.apply_symm_apply (y + t)
              have htt : t + t = 0 := funext fun i => z2_add_self (t i)
              rw [h1, add_assoc, htt, add_zero]
            rw [hEL, map_add]
          refine Submodule.subset_span ⟨?_, ?_⟩
          · rw [hinv_eq, ambientSubspace_polyMulZ2Asym_eq]
            exact Submodule.add_mem_sup (comp_affine_mem_polySubspace haff E.symm.toLinearMap (E.symm t)) ⟨m, rfl⟩
          · have hfun_eq : (fun y => (aff + (ρ0.comp (mulQuadMaskLM na nb)) m) (E.symm (y + t))) =
                fun y => (aff + (ρ0.comp (mulQuadMaskLM na nb)) m) (E.symm.toLinearMap y + E.symm t) := by
              funext y; simp [map_add]
            rw [hfun_eq, polarRank_comp_surjective hg_quad E.symm.toLinearMap (E.symm t) E.symm.surjective]
            exact hgrk
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
      | smul a x _ ihx => exact Submodule.smul_mem _ a ihx
    obtain ⟨w0, hw0_mem, hw0_rk⟩ := polyMulZ2Asym_Vstar_Rmin_le_four (by omega) (by omega)
      u0 (hpull u hu) v0 (hpull v hv)
    have hback_rk : polarRank (fun x => w0 (E x + t)) ≤ 4 := by
      have hw0_quad : w0 ∈ polySubspace (na + nb) 2 := by
        rcases hw0_mem with rfl | rfl | rfl
        · exact ambientSubspace_polyMulZ2Asym_le_poly2 na nb (Vtrap_le _ 2 (hpull u hu))
        · exact ambientSubspace_polyMulZ2Asym_le_poly2 na nb (Vtrap_le _ 2 (hpull v hv))
        · exact (polySubspace _ 2).add_mem
            ((polySubspace _ 2).add_mem
              (ambientSubspace_polyMulZ2Asym_le_poly2 na nb (Vtrap_le _ 2 (hpull u hu)))
              (ambientSubspace_polyMulZ2Asym_le_poly2 na nb (Vtrap_le _ 2 (hpull v hv))))
            (polySubspace_mono (by omega) (const_mem_affineSubspace 1))
      change polarRank (fun x => w0 (E.toLinearMap x + t)) ≤ 4
      rw [polarRank_comp_surjective hw0_quad E.toLinearMap t E.surjective]; exact hw0_rk
    refine ⟨fun x => w0 (E x + t), ?_, hback_rk⟩
    have hEt : ∀ x, E.symm (E x + t + t) = x := fun x => by
      have htt : t + t = 0 := funext fun i => z2_add_self (t i)
      rw [add_assoc, htt, add_zero, E.symm_apply_apply]
    rcases hw0_mem with rfl | rfl | rfl
    · left; funext x; change u (E.symm (E x + t + t)) = u x; rw [hEt]
    · right; left; funext x; change v (E.symm (E x + t + t)) = v x; rw [hEt]
    · right; right; funext x; change u (E.symm (E x + t + t)) + v (E.symm (E x + t + t)) + 1 = u x + v x + 1; rw [hEt]
  · have h1 := hbounds.1
    have h2 := hbounds.2.1 8
    rw [show (8 : ℕ) / 2 + 0 = 4 by decide] at h2
    have hD0 : Module.finrank (ZMod 2) (hankelLowRankSpan na nb 0) = 0 := by
      have := (hankel_span_dim_le_D (by omega : 0 < na) (by omega : 0 < nb)).trans (by rw [D_hankel_zero])
      omega
    have hD4 : Module.finrank (ZMod 2) (hankelLowRankSpan na nb 4) ≤ 34 :=
      (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_four])
    omega

private theorem polyMulAsym_codim1_factor_Rmin_le_six {na nb d' : ℕ}
    (ha : 8 ≤ na) (hb : 8 ≤ nb)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2)
    (hLinj : Function.Injective L) (hcod : d' + 1 = na + nb)
    (h16 : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hh16_ne : h16 ≠ 0)
    (hrng16 : LinearMap.range ((π16 na nb).comp L) = LinearMap.ker h16) :
    ∀ u ∈ Vstar (ambientSubspace (polyMulPullback (na := na) (nb := nb) L t)),
      ∀ v ∈ Vstar (ambientSubspace (polyMulPullback (na := na) (nb := nb) L t)),
        ∃ w : Z2Fun d', (w = u ∨ w = v ∨ w = u + v + (fun _ => 1)) ∧ polarRank w ≤ 6 := by
  set A := ambientSubspace (polyMulPullback (na := na) (nb := nb) L t)
  let ρ : Z2Fun (na + nb) →ₗ[ZMod 2] Z2Fun d' :=
    { toFun := fun f x => f (L x + t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hA_eq : A = affineSubspace d' ⊔ LinearMap.range (ρ.comp (mulQuadMaskLM na nb)) :=
    ambientSubspace_polyMulPullback_eq L t
  have hsurj16 := π16_surjective ha hb
  have hE8_coords : ∀ m ∈ hankelLowRankSpan na nb 2,
      ∃ c : Fin 8 → ZMod 2, m = ∑ p : Fin 8, c p • maskE8 na nb p := by
    intro m hm
    rw [hankelLowRankSpan_two_eq_E8 (by omega) (by omega) (by omega),
      Submodule.mem_span_range_iff_exists_fun] at hm
    rcases hm with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  have hQ16_pull : ∀ c : Fin 8 → ZMod 2,
      (fun x => mulQuadMask na nb (∑ p : Fin 8, c p • maskE8 na nb p) (L x + t)) =
      fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t) := by
    intro c; funext x
    change (mulQuadMaskLM na nb (∑ p : Fin 8, c p • maskE8 na nb p)) (L x + t) = _
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Q16Mask,
      LinearMap.comp_apply, ← map_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    change c p * mulQuadMask na nb (maskE8 na nb p) (L x + t) = c p * Q16Basis p (π16 na nb (L x + t))
    rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) p (L x + t)]
  have hdrop_supp : ∀ (c : Fin 8 → ZMod 2) (i : Fin 16),
      polarRank (fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) < polarRank (Q16Mask c) →
      Pi.single i 1 ∈ LinearMap.ker (polarForm (Q16Mask c)) →
      h16 (Pi.single i 1) = 0 := by
    intro c i hlt hker_i
    rcases z2_eq_zero_or_one (h16 (Pi.single i 1)) with h0 | h1
    · exact h0
    · exfalso
      have heq := polarRank_comp_eq_of_ker_not_le_range (Q16Mask_mem_polySubspace c)
        ((π16 na nb).comp L) (π16 na nb t) h16 hrng16 hker_i h1
      omega
  have hgen_char : ∀ f ∈ A, polarRank f ≤ 2 →
      ∃ (aff : Z2Fun d') (c : Fin 8 → ZMod 2), aff ∈ affineSubspace d' ∧
        f = aff + (fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) ∧
        ∀ p : Fin 8, (p.val = 1 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7) →
          c p ≠ 0 → ∀ i : Fin 16, q16BlockOf i ≠ ⟨p.val / 2, by omega⟩ → h16 (Pi.single i 1) = 0 := by
    intro f hfA hfrk
    rw [hA_eq] at hfA
    rcases Submodule.mem_sup.mp hfA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
    have hfm_rk : polarRank (fun x => mulQuadMask na nb m (L x + t)) ≤ 2 := by
      change polarRank (aff + fun x => mulQuadMask na nb m (L x + t)) ≤ 2 at hfrk
      rw [add_comm aff, polarRank_add_affine _ haff] at hfrk
      exact hfrk
    have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1)
      (mulQuadMask_mem_polySubspace na nb m) L t hLinj (by omega)
    rw [polarRank_mulQuadMask] at hint
    have hm_E8 : m ∈ hankelLowRankSpan na nb 2 :=
      Submodule.subset_span (by omega : Matrix.rank (hankelMat na nb m) ≤ 2)
    rcases hE8_coords m hm_E8 with ⟨c, rfl⟩
    have hQrk : polarRank (Q16Mask c) ≤ 4 := by
      have heq_f : mulQuadMask na nb (∑ q : Fin 8, c q • maskE8 na nb q) =
          fun y => Q16Mask c (π16 na nb y + 0) := by
        funext y; rw [add_zero]
        change (mulQuadMaskLM na nb (∑ q : Fin 8, c q • maskE8 na nb q)) y = _
        rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Q16Mask]
        refine Finset.sum_congr rfl fun q _ => ?_
        change c q * mulQuadMask na nb (maskE8 na nb q) y = c q * Q16Basis q (π16 na nb y)
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) q y]
      have hrk_eq := polarRank_comp_surjective (Q16Mask_mem_polySubspace c) (π16 na nb) 0 hsurj16
      rw [← heq_f] at hrk_eq
      rw [← hrk_eq, polarRank_mulQuadMask]; omega
    refine ⟨aff, c, haff, ?_, ?_⟩
    · change aff + (fun x => mulQuadMask na nb _ (L x + t)) = _; rw [hQ16_pull c]
    · intro p hp hcp i hi
      rw [hQ16_pull c] at hfm_rk
      rw [polarRank_Q16Mask] at hQrk
      rcases q16Mask_rank_le_four_of_nonrat c hQrk hp hcp with ⟨hsupp_c, hQrk_eq4⟩
      have hQrk4 : polarRank (Q16Mask c) = 4 := by rw [polarRank_Q16Mask]; exact hQrk_eq4
      exact hdrop_supp c i (by omega)
        (single_mem_ker_Q16Mask_of_block_ne c ⟨p.val / 2, by omega⟩ hsupp_c hi)
  have hVstar_char : ∀ u ∈ Vstar A,
      ∃ (aff : Z2Fun d') (c : Fin 8 → ZMod 2), aff ∈ affineSubspace d' ∧
        u = aff + (fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) ∧
        ∀ p : Fin 8, (p.val = 1 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7) →
          c p ≠ 0 → ∀ i : Fin 16, q16BlockOf i ≠ ⟨p.val / 2, by omega⟩ → h16 (Pi.single i 1) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem f hf => exact hgen_char f hf.1 hf.2
    | zero =>
        refine ⟨0, 0, (affineSubspace d').zero_mem, ?_, fun _ _ h => absurd rfl h⟩
        funext x; simp [Q16Mask]
    | add x y _ _ ihx ihy =>
        rcases ihx with ⟨ax, cx, hax, rfl, hsx⟩
        rcases ihy with ⟨ay, cy, hay, rfl, hsy⟩
        refine ⟨ax + ay, cx + cy, (affineSubspace d').add_mem hax hay, ?_, ?_⟩
        · funext z
          simp only [Pi.add_apply, Q16Mask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib]
          abel
        · intro p hp hne i hi
          have hnz : cx p ≠ 0 ∨ cy p ≠ 0 := by
            by_contra hall; push Not at hall; apply hne; simp [hall.1, hall.2]
          rcases hnz with h1 | h2
          · exact hsx p hp h1 i hi
          · exact hsy p hp h2 i hi
    | smul r x _ ihx =>
        rcases ihx with ⟨ax, cx, hax, rfl, hsx⟩
        rcases z2_eq_zero_or_one r with rfl | rfl
        · refine ⟨0, 0, (affineSubspace d').zero_mem, ?_, fun _ _ h => absurd rfl h⟩
          funext z; simp [Q16Mask]
        · refine ⟨ax, cx, hax, by rw [one_smul], hsx⟩
  have hrk_le6_of_c0_zero : ∀ (aff : Z2Fun d') (c : Fin 8 → ZMod 2),
      aff ∈ affineSubspace d' → c 0 = 0 →
      (∀ p : Fin 8, (p.val = 1 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7) →
        c p ≠ 0 → ∀ i : Fin 16, q16BlockOf i ≠ ⟨p.val / 2, by omega⟩ → h16 (Pi.single i 1) = 0) →
      polarRank (aff + fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) ≤ 6 := by
    intro aff c haff hc0 hsupp_h
    rw [add_comm aff, polarRank_add_affine _ haff]
    have hrat2 : ∀ (p : Fin 8), (p = 0 ∨ p = 2 ∨ p = 4) →
        polarRank (fun x => Q16Basis p ((π16 na nb).comp L x + π16 na nb t)) ≤ 2 := fun p hp =>
      (polarRank_comp_affine_le (Q16Basis_mem_polySubspace p) ((π16 na nb).comp L) (π16 na nb t)).trans
        (polarRank_Q16Basis_le_two hp)
    by_cases hnonrat : ∃ p : Fin 8, (p.val = 1 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7) ∧ c p ≠ 0
    · rcases hnonrat with ⟨p₀, hp₀, hcp₀⟩
      set s₀ : Fin 4 := ⟨p₀.val / 2, by omega⟩
      have hh_s₀ : ∀ i : Fin 16, q16BlockOf i ≠ s₀ → h16 (Pi.single i 1) = 0 :=
        hsupp_h p₀ hp₀ hcp₀
      have hother_zero : ∀ p : Fin 8, (p.val = 1 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7) →
          p.val / 2 ≠ s₀.val → c p = 0 := by
        intro p hp hne
        by_contra hcp
        have hh_p := hsupp_h p hp hcp
        apply hh16_ne
        refine LinearMap.ext fun z => ?_
        have hz : z = ∑ i : Fin 16, z i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
        rw [hz, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases hbs : q16BlockOf i = s₀
        · have hbp : q16BlockOf i ≠ ⟨p.val / 2, by omega⟩ := by
            rw [hbs]; intro he; exact hne (congrArg Fin.val he).symm
          rw [hh_p i hbp, mul_zero]
        · rw [hh_s₀ i hbs, mul_zero]
      let cBlk : Fin 8 → ZMod 2 := fun q => if q.val / 2 = s₀.val then c q else 0
      let c2' : ZMod 2 := if s₀.val = 1 then 0 else c 2
      let c4' : ZMod 2 := if s₀.val = 2 then 0 else c 4
      have hsplit : (fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) =
          (fun x => Q16Mask cBlk ((π16 na nb).comp L x + π16 na nb t)) +
          (c2' • (fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
           c4' • (fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t))) := by
        funext x
        simp only [Q16Mask, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
        rcases p₀ with ⟨pv, hpv⟩
        dsimp only at hp₀ s₀ hother_zero
        have hs0_val : s₀.val = pv / 2 := rfl
        have hblk_zero : ∀ (q : Fin 8), (q.val = 1 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 6 ∨ q.val = 7) →
            q.val / 2 ≠ pv / 2 → c q = 0 := fun q hq hne => hother_zero q hq (by rw [hs0_val]; exact hne)
        rcases hp₀ with rfl | rfl | rfl | rfl | rfl
        · have h3 : c 3 = 0 := hblk_zero 3 (by decide) (by omega)
          have h5 : c 5 = 0 := hblk_zero 5 (by decide) (by omega)
          have h6 : c 6 = 0 := hblk_zero 6 (by decide) (by omega)
          have h7 : c 7 = 0 := hblk_zero 7 (by decide) (by omega)
          simp only [hc0, h3, h5, h6, h7, cBlk, c2', c4', hs0_val, zero_mul, add_zero, zero_add]
          norm_num; abel
        · have h1 : c 1 = 0 := hblk_zero 1 (by decide) (by omega)
          have h5 : c 5 = 0 := hblk_zero 5 (by decide) (by omega)
          have h6 : c 6 = 0 := hblk_zero 6 (by decide) (by omega)
          have h7 : c 7 = 0 := hblk_zero 7 (by decide) (by omega)
          simp only [hc0, h1, h5, h6, h7, cBlk, c2', c4', hs0_val, zero_mul, add_zero, zero_add]
          norm_num
        · have h1 : c 1 = 0 := hblk_zero 1 (by decide) (by omega)
          have h3 : c 3 = 0 := hblk_zero 3 (by decide) (by omega)
          have h6 : c 6 = 0 := hblk_zero 6 (by decide) (by omega)
          have h7 : c 7 = 0 := hblk_zero 7 (by decide) (by omega)
          simp only [hc0, h1, h3, h6, h7, cBlk, c2', c4', hs0_val, zero_mul, add_zero, zero_add]
          norm_num; abel
        · have h1 : c 1 = 0 := hblk_zero 1 (by decide) (by omega)
          have h3 : c 3 = 0 := hblk_zero 3 (by decide) (by omega)
          have h5 : c 5 = 0 := hblk_zero 5 (by decide) (by omega)
          simp only [hc0, h1, h3, h5, cBlk, c2', c4', hs0_val, zero_mul, add_zero, zero_add]
          norm_num; abel
        · have h1 : c 1 = 0 := hblk_zero 1 (by decide) (by omega)
          have h3 : c 3 = 0 := hblk_zero 3 (by decide) (by omega)
          have h5 : c 5 = 0 := hblk_zero 5 (by decide) (by omega)
          simp only [hc0, h1, h3, h5, cBlk, c2', c4', hs0_val, zero_mul, add_zero, zero_add]
          norm_num; abel
      rw [hsplit]
      have hblk2 : polarRank (fun x => Q16Mask cBlk ((π16 na nb).comp L x + π16 na nb t)) ≤ 2 :=
        polarRank_Q16Mask_block_hyperplane_le_two cBlk s₀
          (fun q hq => by simp [cBlk, hq]) h16 hh_s₀ hh16_ne
          ((π16 na nb).comp L) (π16 na nb t) (by rw [hrng16])
      calc polarRank _
          ≤ polarRank (fun x => Q16Mask cBlk ((π16 na nb).comp L x + π16 na nb t)) +
            polarRank (c2' • (fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
                       c4' • (fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t))) :=
            polarRank_add_le _ _
        _ ≤ 2 + (polarRank (c2' • fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
                 polarRank (c4' • fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t))) :=
            Nat.add_le_add hblk2 (polarRank_add_le _ _)
        _ ≤ 2 + (polarRank (fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
                 polarRank (fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t))) :=
            Nat.add_le_add_left (Nat.add_le_add (polarRank_smul_le _ _) (polarRank_smul_le _ _)) 2
        _ ≤ 2 + (2 + 2) := Nat.add_le_add_left (Nat.add_le_add (hrat2 2 (by simp)) (hrat2 4 (by simp))) 2
        _ = 6 := rfl
    · push Not at hnonrat
      have hsplit : (fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) =
          c 2 • (fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
          c 4 • (fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t)) := by
        funext x
        simp only [Q16Mask, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_eight]
        simp [hc0, hnonrat 1 (by decide), hnonrat 3 (by decide), hnonrat 5 (by decide),
          hnonrat 6 (by decide), hnonrat 7 (by decide)]
      rw [hsplit]
      calc polarRank _
          ≤ polarRank (c 2 • fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
            polarRank (c 4 • fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t)) :=
            polarRank_add_le _ _
        _ ≤ polarRank (fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
            polarRank (fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t)) :=
            Nat.add_le_add (polarRank_smul_le _ _) (polarRank_smul_le _ _)
        _ ≤ 2 + 2 := Nat.add_le_add (hrat2 2 (by simp)) (hrat2 4 (by simp))
        _ ≤ 6 := by omega
  intro u hu v hv
  rcases hVstar_char u hu with ⟨au, cu, hau, hu_eq, hsu⟩
  rcases hVstar_char v hv with ⟨av, cv, hav, hv_eq, hsv⟩
  rcases z2_eq_zero_or_one (cu 0) with hcu0 | hcu0
  · refine ⟨u, Or.inl rfl, ?_⟩; rw [hu_eq]; exact hrk_le6_of_c0_zero au cu hau hcu0 hsu
  · rcases z2_eq_zero_or_one (cv 0) with hcv0 | hcv0
    · refine ⟨v, Or.inr (Or.inl rfl), ?_⟩; rw [hv_eq]; exact hrk_le6_of_c0_zero av cv hav hcv0 hsv
    · refine ⟨u + v + (fun _ => 1), Or.inr (Or.inr rfl), ?_⟩
      have heq_sum : u + v + (fun _ => 1) = (au + av + fun _ => 1) +
          fun x => Q16Mask (cu + cv) ((π16 na nb).comp L x + π16 na nb t) := by
        rw [hu_eq, hv_eq]; funext x
        simp only [Pi.add_apply, Q16Mask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib]
        abel
      rw [heq_sum]
      exact hrk_le6_of_c0_zero _ (cu + cv)
        ((affineSubspace d').add_mem ((affineSubspace d').add_mem hau hav) (const_mem_affineSubspace 1))
        (by simp [hcu0, hcv0, z2_add_self])
        (fun p hp hne i hi => by
          have hnz : cu p ≠ 0 ∨ cv p ≠ 0 := by
            by_contra hall; push Not at hall; apply hne; simp [hall.1, hall.2]
          rcases hnz with h1 | h2
          · exact hsu p hp h1 i hi
          · exact hsv p hp h2 i hi)

/-- **Orbit-Free Codimension-`≤ 1` 1-Slack Theorem (`polyMulAsym_codim1_slackClosed1`):**
For EVERY `na, nb ≥ 8` with `na + nb ≥ 135` and EVERY injective affine map `x ↦ L x + t` of
codimension `c ≤ 1` (`d' + c = na + nb`), **`SlackClosed 1 (polyMulPullback L t)`** holds!
(Uses `D(6) = 132 < na + nb - 2`, kernel bound `≤ 1`, and 4-block direct-sum `R_min ≤ 6`!) -/
theorem polyMulAsym_codim1_slackClosed1 {na nb d' c : ℕ}
    (ha : 8 ≤ na) (hb : 8 ≤ nb) (hsum : 135 ≤ na + nb) (hc : c ≤ 1)
    (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (na + nb) → ZMod 2))
    (t : Fin (na + nb) → ZMod 2)
    (hLinj : Function.Injective L) (hcod : d' + c = na + nb) :
    SlackClosed 1 (polyMulPullback (na := na) (nb := nb) L t) := by
  by_cases hc0 : c = 0
  · exact polyMulAsym_codim0_slackClosed1 ha hb hsum L t hLinj (by omega)
  · -- **Codimension `c = 1` (True Hyperplane `H = ker h`)!**
    have hc1 : c = 1 := by omega
    subst hc1
    set A := ambientSubspace (polyMulPullback (na := na) (nb := nb) L t)
    let ρ : Z2Fun (na + nb) →ₗ[ZMod 2] Z2Fun d' :=
      { toFun := fun f x => f (L x + t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hA_eq : A = affineSubspace d' ⊔ LinearMap.range (ρ.comp (mulQuadMaskLM na nb)) :=
      ambientSubspace_polyMulPullback_eq L t
    -- Pick the nonzero defining functional `h : (Fin (na + nb) → ZMod 2) →ₗ ZMod 2` with `range L = ker h`!
    have hex_h : ∃ h : (Fin (na + nb) → ZMod 2) →ₗ[ZMod 2] ZMod 2, h ≠ 0 ∧ LinearMap.range L = LinearMap.ker h := by
      -- Since `finrank (range L) = d' = na + nb - 1`, `dualAnnihilator (range L)` has finrank `1`!
      have hrng_rk : Module.finrank (ZMod 2) (LinearMap.range L) = d' := by
        have h := LinearMap.finrank_range_of_inj hLinj; rwa [Module.finrank_fin_fun] at h
      have hker_dual : Module.finrank (ZMod 2) (LinearMap.ker L.dualMap) = 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L.dualMap
        rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
        have hsurj : LinearMap.range L.dualMap = ⊤ :=
          LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_iff.mpr hLinj)
        rw [hsurj, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
        omega
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker L.dualMap) := by omega
      have hne_bot : LinearMap.ker L.dualMap ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hpos; omega
      obtain ⟨h, hh_ker, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      refine ⟨h, hh_ne, ?_⟩
      have hle : LinearMap.range L ≤ LinearMap.ker h := by
        rintro _ ⟨x, rfl⟩
        exact congrFun (congrArg DFunLike.coe hh_ker) x
      have hkerh_rk : Module.finrank (ZMod 2) (LinearMap.ker h) = d' := by
        have hrn := LinearMap.finrank_range_add_finrank_ker h
        rw [Module.finrank_fin_fun] at hrn
        have hr1 : Module.finrank (ZMod 2) (LinearMap.range h) = 1 := by
          have hex : ∃ v, h v ≠ 0 := by by_contra hall; push Not at hall; exact hh_ne (LinearMap.ext hall)
          rcases hex with ⟨v, hv⟩
          have htop : LinearMap.range h = ⊤ := by
            apply le_antisymm le_top
            intro y _
            rcases z2_eq_zero_or_one y with rfl | rfl
            · exact ⟨0, map_zero _⟩
            · rcases z2_eq_zero_or_one (h v) with h0 | h1
              · exact absurd h0 hv
              · exact ⟨v, h1⟩
          rw [htop, finrank_top, Module.finrank_self]
        omega
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
    rcases hex_h with ⟨h, hh_ne, hrng_ker⟩
    -- Helper: every `m ∈ hankelLowRankSpan na nb 2` has a unique `c : Fin 8 → ZMod 2` with `m = ∑ p, c p • maskE8 na nb p`!
    have hE8_coords : ∀ m ∈ hankelLowRankSpan na nb 2,
        ∃ c : Fin 8 → ZMod 2, m = ∑ p : Fin 8, c p • maskE8 na nb p := by
      intro m hm
      rw [hankelLowRankSpan_two_eq_E8 (by omega) (by omega) (by omega),
        Submodule.mem_span_range_iff_exists_fun] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    have hQ16_pull : ∀ c : Fin 8 → ZMod 2,
        (fun x => mulQuadMask na nb (∑ p : Fin 8, c p • maskE8 na nb p) (L x + t)) =
        fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t) := by
      intro c; funext x
      change (mulQuadMaskLM na nb (∑ p : Fin 8, c p • maskE8 na nb p)) (L x + t) = _
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Q16Mask,
        LinearMap.comp_apply, ← map_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      change c p * mulQuadMask na nb (maskE8 na nb p) (L x + t) = c p * Q16Basis p (π16 na nb (L x + t))
      rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) p (L x + t)]
    -- Split on whether `ker (π16 na nb) ≤ ker h`!
    have hker_and_Rmin :
        (Module.finrank (ZMod 2) (LinearMap.ker ((polarMatLM d').comp (ρ.comp (mulQuadMaskLM na nb)))) ≤ 1) ∧
        (∀ u ∈ Vstar A, ∀ v ∈ Vstar A,
          ∃ w : Z2Fun d', (w = u ∨ w = v ∨ w = u + v + (fun _ => 1)) ∧ polarRank w ≤ 6) := by
      by_cases hfactor_h : LinearMap.ker (π16 na nb) ≤ LinearMap.ker h
      · -- `h` factors uniquely through `π16 na nb` as `h = h16 ∘ π16 na nb` (`h16 ≠ 0`)!
        have hsurj16 := π16_surjective ha hb
        classical
        let s16 : Fin 16 → (Fin (na + nb) → ZMod 2) := fun i => Classical.choose (hsurj16 (Pi.single i 1))
        have hs16 : ∀ i : Fin 16, π16 na nb (s16 i) = Pi.single i 1 :=
          fun i => Classical.choose_spec (hsurj16 (Pi.single i 1))
        let h16 : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun z => ∑ i : Fin 16, h (s16 i) * z i
            map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r u => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring }
        have hh_eq : ∀ y : Fin (na + nb) → ZMod 2, h y = h16 (π16 na nb y) := fun y => by
          let y' : Fin (na + nb) → ZMod 2 := ∑ i : Fin 16, (π16 na nb y i) • s16 i
          have hdiff_ker : y + y' ∈ LinearMap.ker (π16 na nb) := by
            change π16 na nb (y + y') = 0
            rw [map_add]
            have hy' : π16 na nb y' = π16 na nb y := by
              simp only [y', map_sum, map_smul, hs16]
              funext k; simp [Pi.single_apply]
            rw [hy']; funext k; exact z2_add_self _
          have hhdiff : h (y + y') = 0 := hfactor_h hdiff_ker
          rw [map_add] at hhdiff
          have hy_eq : h y = h y' := z2_eq_of_add_eq_zero hhdiff
          rw [hy_eq]
          simp only [y', map_sum, map_smul, smul_eq_mul, h16, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hh16_ne : h16 ≠ 0 := by
          intro h0; apply hh_ne; refine LinearMap.ext fun y => ?_; rw [hh_eq y, h0]; rfl
        have hrng16 : LinearMap.range ((π16 na nb).comp L) = LinearMap.ker h16 := by
          apply le_antisymm
          · rintro _ ⟨x, rfl⟩
            change h16 (π16 na nb (L x)) = 0
            rw [← hh_eq (L x)]
            have hmem : L x ∈ LinearMap.ker h := by rw [← hrng_ker]; exact LinearMap.mem_range_self L x
            exact hmem
          · intro z hz
            obtain ⟨y, hy⟩ := hsurj16 z
            have hy_ker : y ∈ LinearMap.ker h := by
              change h y = 0; rw [hh_eq y, hy]; exact hz
            rw [← hrng_ker] at hy_ker
            rcases hy_ker with ⟨x, hx⟩
            exact ⟨x, by simp [hx, hy]⟩
        -- Crucial drop lemma: if `polarRank (Q16Mask c ∘ (π16 ∘ L)) < polarRank (Q16Mask c)`,
        -- then for EVERY `i` with `Pi.single i 1 ∈ ker (polarForm (Q16Mask c))`, `h16 (Pi.single i 1) = 0`!
        have hdrop_supp : ∀ (c : Fin 8 → ZMod 2) (i : Fin 16),
            polarRank (fun x => Q16Mask c ((π16 na nb).comp L x + π16 na nb t)) < polarRank (Q16Mask c) →
            Pi.single i 1 ∈ LinearMap.ker (polarForm (Q16Mask c)) →
            h16 (Pi.single i 1) = 0 := by
          intro c i hlt hker_i
          rcases z2_eq_zero_or_one (h16 (Pi.single i 1)) with h0 | h1
          · exact h0
          · exfalso
            have heq := polarRank_comp_eq_of_ker_not_le_range (Q16Mask_mem_polySubspace c)
              ((π16 na nb).comp L) (π16 na nb t) h16 hrng16 hker_i h1
            omega
        -- Part A: Kernel finrank `≤ 1`!
        have hker_le_one : Module.finrank (ZMod 2)
            (LinearMap.ker ((polarMatLM d').comp (ρ.comp (mulQuadMaskLM na nb)))) ≤ 1 := by
          set K := LinearMap.ker ((polarMatLM d').comp (ρ.comp (mulQuadMaskLM na nb)))
          -- Show ANY two nonzero elements `m₁, m₂ ∈ K` must be equal (`m₁ = m₂`)!
          have huniq : ∀ m₁ ∈ K, ∀ m₂ ∈ K, m₁ ≠ 0 → m₂ ≠ 0 → m₁ = m₂ := by
            -- First show every nonzero `m ∈ K` is one of `maskE8 0, maskE8 2, maskE8 4`, with `h16` supported ONLY on that block!
            have hchar : ∀ m ∈ K, m ≠ 0 →
                ∃ s : Fin 3, m = maskE8 na nb ⟨2 * s.val, by omega⟩ ∧
                  ∀ i : Fin 16, q16BlockOf i ≠ ⟨s.val, by omega⟩ → h16 (Pi.single i 1) = 0 := by
              intro m hm hmne
              have hrk0 : polarRank (fun x => mulQuadMask na nb m (L x + t)) = 0 := by
                change polarMatLM d' (fun x => mulQuadMask na nb m (L x + t)) = 0 at hm
                have hpf0 : polarForm (fun x => mulQuadMask na nb m (L x + t)) = 0 :=
                  (polarMatLM_eq_zero_iff _).mp hm
                unfold polarRank; rw [hpf0, LinearMap.range_zero, finrank_bot]
              have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1)
                (mulQuadMask_mem_polySubspace na nb m) L t hLinj (by omega)
              rw [hrk0, zero_add, polarRank_mulQuadMask] at hint
              have hm_E8 : m ∈ hankelLowRankSpan na nb 2 :=
                Submodule.subset_span (by omega : Matrix.rank (hankelMat na nb m) ≤ 2)
              rcases hE8_coords m hm_E8 with ⟨c, rfl⟩
              have hQrk : polarRank (Q16Mask c) ≤ 2 := by
                have heq_f : mulQuadMask na nb (∑ p : Fin 8, c p • maskE8 na nb p) =
                    fun y => Q16Mask c (π16 na nb y + 0) := by
                  funext y; rw [add_zero]
                  change (mulQuadMaskLM na nb (∑ p : Fin 8, c p • maskE8 na nb p)) y = _
                  rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Q16Mask]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  change c p * mulQuadMask na nb (maskE8 na nb p) y = c p * Q16Basis p (π16 na nb y)
                  rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) p y]
                have hrk_eq := polarRank_comp_surjective (Q16Mask_mem_polySubspace c) (π16 na nb) 0 hsurj16
                rw [← heq_f] at hrk_eq
                rw [← hrk_eq, polarRank_mulQuadMask]; omega
              rw [polarRank_Q16Mask] at hQrk
              have hc_ne0 : c ≠ 0 := fun h0 => hmne (by simp [h0])
              have hc_bits := q16Mask_rank_le_two_bits c hc_ne0 hQrk
              rcases hc_bits with ⟨⟨h1, h3, h5, h6, h7⟩, hdisj⟩
              rw [hQ16_pull c] at hrk0
              rcases hdisj with ⟨h0, h2, h4⟩ | ⟨h0, h2, h4⟩ | ⟨h0, h2, h4⟩
              · refine ⟨0, ?_, fun i hi => hdrop_supp c i (by rw [hrk0, polarRank_Q16Mask]; simp [rkRatBlock, rkF4Block, h0, h1, h2, h3, h4, h5, h6, h7])
                  (single_mem_ker_Q16Mask_of_block_ne c 0 (fun p hp => by fin_cases p <;> simp_all) hi)⟩
                rw [Fin.sum_univ_eight]; simp [h0, h1, h2, h3, h4, h5, h6, h7]
              · refine ⟨1, ?_, fun i hi => hdrop_supp c i (by rw [hrk0, polarRank_Q16Mask]; simp [rkRatBlock, rkF4Block, h0, h1, h2, h3, h4, h5, h6, h7])
                  (single_mem_ker_Q16Mask_of_block_ne c 1 (fun p hp => by fin_cases p <;> simp_all) hi)⟩
                rw [Fin.sum_univ_eight]; simp [h0, h1, h2, h3, h4, h5, h6, h7]
              · refine ⟨2, ?_, fun i hi => hdrop_supp c i (by rw [hrk0, polarRank_Q16Mask]; simp [rkRatBlock, rkF4Block, h0, h1, h2, h3, h4, h5, h6, h7])
                  (single_mem_ker_Q16Mask_of_block_ne c 2 (fun p hp => by fin_cases p <;> simp_all) hi)⟩
                rw [Fin.sum_univ_eight]; simp [h0, h1, h2, h3, h4, h5, h6, h7]
            intro m₁ hm₁ m₂ hm₂ hne₁ hne₂
            rcases hchar m₁ hm₁ hne₁ with ⟨s₁, rfl, hs₁⟩
            rcases hchar m₂ hm₂ hne₂ with ⟨s₂, rfl, hs₂⟩
            have hs_eq : s₁ = s₂ := by
              by_contra hne
              apply hh16_ne
              refine LinearMap.ext fun z => ?_
              have hz : z = ∑ i : Fin 16, z i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
              rw [hz, map_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [map_smul, smul_eq_mul]
              by_cases hb1 : q16BlockOf i = ⟨s₁.val, by omega⟩
              · have hb2 : q16BlockOf i ≠ ⟨s₂.val, by omega⟩ := by
                  rw [hb1]; intro he; apply hne; exact Fin.ext (by simpa using congrArg Fin.val he)
                rw [hs₂ i hb2, mul_zero]
              · rw [hs₁ i hb1, mul_zero]
            rw [hs_eq]
          -- If every two nonzero elements of `K` are equal, `finrank K ≤ 1`!
          by_cases hbot : K = ⊥
          · rw [hbot, finrank_bot]; omega
          · obtain ⟨m₀, hm₀K, hm₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
            have hK_eq : K = Submodule.span (ZMod 2) {m₀} := by
              apply le_antisymm
              · intro m hm
                by_cases hm0 : m = 0
                · rw [hm0]; exact Submodule.zero_mem _
                · rw [huniq m hm m₀ hm₀K hm0 hm₀ne]; exact Submodule.subset_span rfl
              · exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr hm₀K
            rw [hK_eq, finrank_span_singleton hm₀ne]
        -- Part B: `R_min(Vstar A) ≤ 6`!
        exact ⟨hker_le_one, polyMulAsym_codim1_factor_Rmin_le_six ha hb L t hLinj hcod h16 hh16_ne hrng16⟩
      · -- `¬ ker (π16 na nb) ≤ ker h`: `π16 na nb ∘ L` is STILL SURJECTIVE onto `Fin 16 → ZMod 2`!
        have hex_v0 : ∃ v₀ ∈ LinearMap.ker (π16 na nb), h v₀ = 1 := by
          by_contra hall; push Not at hall
          apply hfactor_h
          intro v hv
          rcases z2_eq_zero_or_one (h v) with h0 | h1
          · exact h0
          · exact absurd h1 (hall v hv)
        rcases hex_v0 with ⟨v₀, hv₀_ker, hv₀_h⟩
        have hsurj_comp : Function.Surjective ((π16 na nb).comp L) := by
          intro z
          obtain ⟨y, hy⟩ := π16_surjective ha hb z
          have hmem : y + h y • v₀ ∈ LinearMap.range L := by
            rw [hrng_ker]; change h (y + h y • v₀) = 0
            rw [map_add, map_smul, smul_eq_mul, hv₀_h, mul_one, z2_add_self]
          rcases hmem with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          have hv0 : π16 na nb v₀ = 0 := hv₀_ker
          simp only [LinearMap.comp_apply, hx, map_add, map_smul, hv0, smul_zero, add_zero, hy]
        -- ZERO rank drop on ALL of `E_8`: `ker = ⊥` (`finrank = 0 ≤ 1`) and `Vstar A` has masks in `Q*` (`R_min ≤ 4 ≤ 6`)!
        have hker_bot : LinearMap.ker ((polarMatLM d').comp (ρ.comp (mulQuadMaskLM na nb))) = ⊥ := by
          apply le_antisymm _ bot_le
          intro m hm
          change polarMatLM d' (fun x => mulQuadMask na nb m (L x + t)) = 0 at hm
          have hrk0 : polarRank (fun x => mulQuadMask na nb m (L x + t)) = 0 := by
            have hpf0 : polarForm (fun x => mulQuadMask na nb m (L x + t)) = 0 :=
              (polarMatLM_eq_zero_iff _).mp hm
            unfold polarRank; rw [hpf0, LinearMap.range_zero, finrank_bot]
          have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1)
            (mulQuadMask_mem_polySubspace na nb m) L t hLinj (by omega)
          rw [hrk0, zero_add, polarRank_mulQuadMask] at hint
          have hm_E8 : m ∈ hankelLowRankSpan na nb 2 :=
            Submodule.subset_span (by omega : Matrix.rank (hankelMat na nb m) ≤ 2)
          rcases hE8_coords m hm_E8 with ⟨c, rfl⟩
          rw [hQ16_pull c, polarRank_comp_surjective (Q16Mask_mem_polySubspace c) _ _ hsurj_comp,
            polarRank_Q16Mask] at hrk0
          have hc0 : c = 0 := by
            have z0 := (rkRatBlock_eq_zero_iff (c 0) (c 1)).mp (by omega)
            have z1 := (rkRatBlock_eq_zero_iff (c 2) (c 3)).mp (by omega)
            have z2 := (rkRatBlock_eq_zero_iff (c 4) (c 5)).mp (by omega)
            have z3 := (rkF4Block_eq_zero_iff (c 6) (c 7)).mp (by omega)
            funext p; fin_cases p
            · exact z0.1
            · exact z0.2
            · exact z1.1
            · exact z1.2
            · exact z2.1
            · exact z2.2
            · exact z3.1
            · exact z3.2
          simp [hc0]
        refine ⟨by rw [hker_bot, finrank_bot]; omega, ?_⟩
        -- Every `u ∈ Vstar A` has `c 1 = c 3 = c 5 = c 6 = c 7 = 0`, so `polarRank u ≤ 6` unconditionally!
        have hVstar_le6 : ∀ u ∈ Vstar A, polarRank u ≤ 6 := by
          have hchar : ∀ u ∈ Vstar A, ∃ (aff : Z2Fun d') (c0 c2 c4 : ZMod 2),
              aff ∈ affineSubspace d' ∧
              u = aff + (c0 • (fun x => Q16Basis 0 ((π16 na nb).comp L x + π16 na nb t)) +
                         c2 • (fun x => Q16Basis 2 ((π16 na nb).comp L x + π16 na nb t)) +
                         c4 • (fun x => Q16Basis 4 ((π16 na nb).comp L x + π16 na nb t))) := by
            intro u hu
            induction hu using Submodule.span_induction with
            | mem f hf =>
                rcases hf with ⟨hfA, hfrk⟩
                rw [hA_eq] at hfA
                rcases Submodule.mem_sup.mp hfA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
                have hfm_rk : polarRank (fun x => mulQuadMask na nb m (L x + t)) ≤ 2 := by
                  change polarRank (aff + fun x => mulQuadMask na nb m (L x + t)) ≤ 2 at hfrk
                  rw [add_comm aff, polarRank_add_affine _ haff] at hfrk; exact hfrk
                have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1)
                  (mulQuadMask_mem_polySubspace na nb m) L t hLinj (by omega)
                rw [polarRank_mulQuadMask] at hint
                have hm_E8 : m ∈ hankelLowRankSpan na nb 2 :=
                  Submodule.subset_span (by omega : Matrix.rank (hankelMat na nb m) ≤ 2)
                rcases hE8_coords m hm_E8 with ⟨c, rfl⟩
                rw [hQ16_pull c, polarRank_comp_surjective (Q16Mask_mem_polySubspace c) _ _ hsurj_comp,
                  polarRank_Q16Mask] at hfm_rk
                have hrest : c 1 = 0 ∧ c 3 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 := by
                  by_cases hc0 : c = 0
                  · simp [hc0]
                  · exact (q16Mask_rank_le_two_bits c hc0 hfm_rk).1
                refine ⟨aff, c 0, c 2, c 4, haff, ?_⟩
                change aff + (fun x => mulQuadMask na nb _ (L x + t)) = _
                rw [hQ16_pull c]; funext x
                simp only [Pi.add_apply, Q16Mask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [Fin.sum_univ_eight]
                simp [hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2]
            | zero => exact ⟨0, 0, 0, 0, (affineSubspace d').zero_mem, by simp⟩
            | add x y _ _ ihx ihy =>
                rcases ihx with ⟨ax, x0, x2, x4, hax, rfl⟩
                rcases ihy with ⟨ay, y0, y2, y4, hay, rfl⟩
                refine ⟨ax + ay, x0 + y0, x2 + y2, x4 + y4, (affineSubspace d').add_mem hax hay, ?_⟩
                funext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            | smul r x _ ihx =>
                rcases ihx with ⟨ax, x0, x2, x4, hax, rfl⟩
                refine ⟨r • ax, r * x0, r * x2, r * x4, (affineSubspace d').smul_mem r hax, ?_⟩
                funext z; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]; ring
          intro u hu
          rcases hchar u hu with ⟨aff, c0, c2, c4, haff, rfl⟩
          rw [add_comm aff, polarRank_add_affine _ haff]
          have hrat2 : ∀ p : Fin 8, (p = 0 ∨ p = 2 ∨ p = 4) →
              polarRank (fun x => Q16Basis p ((π16 na nb).comp L x + π16 na nb t)) ≤ 2 := fun p hp =>
            (polarRank_comp_affine_le (Q16Basis_mem_polySubspace p) ((π16 na nb).comp L) (π16 na nb t)).trans
              (polarRank_Q16Basis_le_two hp)
          calc polarRank _
              ≤ polarRank (c0 • _ + c2 • _) + polarRank (c4 • _) := polarRank_add_le _ _
            _ ≤ (polarRank (c0 • _) + polarRank (c2 • _)) + polarRank (c4 • _) :=
                Nat.add_le_add_right (polarRank_add_le _ _) _
            _ ≤ (polarRank _ + polarRank _) + polarRank _ :=
                Nat.add_le_add (Nat.add_le_add (polarRank_smul_le _ _) (polarRank_smul_le _ _)) (polarRank_smul_le _ _)
            _ ≤ (2 + 2) + 2 := Nat.add_le_add (Nat.add_le_add (hrat2 0 (by simp)) (hrat2 2 (by simp))) (hrat2 4 (by simp))
            _ = 6 := rfl
        exact fun u hu _ _ => ⟨u, Or.inl rfl, hVstar_le6 u hu⟩
    -- Now apply Theorem 55.2 with `R_min = 6, R_trap = 10` (`R_trap / 2 + 1 = 6`, `D(6) = 132 < na + nb - 2`)!
    apply slackClosed1_of_rankBounded_qtrap (polyMulPullback L t)
      (polyMulPullback_ambient_le_poly2 L t) 6 10 (by omega) (by omega) hker_and_Rmin.2
    -- Lower bound `finrank A ≥ (d' + 1) + (na + nb - 1) - 1 = (d' + 1) + (na + nb - 2)`!
    have hA_finrank : (d' + 1) + (na + nb - 2) ≤ Module.finrank (ZMod 2) A := by
      let Ψ := (polarMatLM d').comp (ρ.comp (mulQuadMaskLM na nb))
      have hrn_A := LinearMap.finrank_range_add_finrank_ker ((polarMatLM d').comp A.subtype)
      have hkerA : Module.finrank (ZMod 2) (LinearMap.ker ((polarMatLM d').comp A.subtype)) = d' + 1 := by
        let e : LinearMap.ker ((polarMatLM d').comp A.subtype) ≃ₗ[ZMod 2] affineSubspace d' :=
          { toFun := fun v => ⟨v.1.1,
              (polarForm_eq_zero_iff_mem_affine (polyMulPullback_ambient_le_poly2 L t v.1.2)).mp
                ((polarMatLM_eq_zero_iff v.1.1).mp v.2)⟩
            invFun := fun a => ⟨⟨a.1, Submodule.mem_sup_left a.2⟩,
              (polarMatLM_eq_zero_iff a.1).mpr
                ((polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) a.2)).mpr a.2)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [e.finrank_eq, finrank_affineSubspace]
      have hrng_eq : LinearMap.range ((polarMatLM d').comp A.subtype) = LinearMap.range Ψ := by
        apply le_antisymm
        · rintro _ ⟨⟨f, hf⟩, rfl⟩
          rw [hA_eq] at hf
          rcases Submodule.mem_sup.mp hf with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
          refine ⟨m, ?_⟩
          change polarMatLM d' (ρ (mulQuadMask na nb m)) = polarMatLM d' (aff + ρ (mulQuadMask na nb m))
          rw [map_add, (polarMatLM_eq_zero_iff aff).mpr
            ((polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff), zero_add]
        · rintro _ ⟨m, rfl⟩
          exact ⟨⟨ρ (mulQuadMask na nb m), hA_eq ▸ Submodule.mem_sup_right ⟨m, rfl⟩⟩, rfl⟩
      have hΨ_rn := LinearMap.finrank_range_add_finrank_ker Ψ
      rw [Module.finrank_fin_fun] at hΨ_rn
      have hker_le : Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≤ 1 := hker_and_Rmin.1
      rw [hrng_eq, hkerA] at hrn_A
      omega
    have hbounds := polyMulPullback_bounds (na := na) (nb := nb) L t hLinj hcod
    have hVt := hbounds.2.1 10
    rw [show (10 : ℕ) / 2 + 1 = 6 by decide] at hVt
    change Module.finrank (ZMod 2) (Vtrap A 10) ≤ (d' + 1) + Module.finrank (ZMod 2) (hankelLowRankSpan na nb 6) at hVt
    have hD6 : Module.finrank (ZMod 2) (hankelLowRankSpan na nb 6) ≤ 132 :=
      (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_six])
    change Module.finrank (ZMod 2) (Vtrap A 10) < Module.finrank (ZMod 2) A
    omega


end MulMCAllN.PolynomialBounds
