module

public import Mathlib.Data.ZMod.Basic

/-!
# Challenge Interface for `mul-mc-finite-ladder`

Pure-Mathlib4 statement interface for mechanical Comparator verification of the complete
unconditional finite binary polynomial multiplication multiplicative-complexity ladder over `𝔽₂`:
- `11 ≤ MC(Mul_{4,5}) ≤ 12` (and full-`B₂` nonlinear gates `≥ 11`),
- `12 ≤ MC(Mul₅) ≤ 13` (and full-`B₂` nonlinear gates `≥ 12`),
- `13 ≤ MC(Mul_{5,6}) ≤ 16` (and full-`B₂` nonlinear gates `≥ 13`),
- `14 ≤ MC(Mul₆) ≤ 17` (and full-`B₂` nonlinear gates `≥ 14`),
- `16 ≤ MC(Mul₇) ≤ 22` (and full-`B₂` nonlinear gates `≥ 16`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MulMCFiniteLadder

open scoped BigOperators

/-- Map `Bool` to `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map `ZMod 2` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- All 16 binary Boolean operations `Bool → Bool → Bool`, each at unit gate cost `1`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- True iff `op` genuinely depends on both Boolean arguments. -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- True iff `op` is one of the 2 essential affine binary operations (`XOR` or `XNOR`).
Constants and (negated) projections are also affine and are excluded separately by `isEssentialB2Op`,
so `isAndTypeB2Op` matches the exact 8 quadratic (`AND`-type) operations among all 16 truth tables. -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- True iff `op` is one of the 8 quadratic (`AND`-type) binary operations in `B₂`. -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- A wire in a `B₂` circuit with `n` primary inputs and `g` earlier gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Embed a wire from `g` gates into `g + 1` gates. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- A single unit-cost `B₂` gate reading two strictly earlier wires. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Map the input wires of a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Straight-line acyclic `B₂` program of `g` unit-cost gates on `n` Boolean inputs. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Multi-output Boolean circuit over the full 16-gate binary basis `B₂`. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

/-- Evaluate every gate in a `B2Program` on `x : Fin n → Bool`. -/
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

/-- Number of nonlinear (`AND`-type) gates in a `B2Program`. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ := P.nonlinearGates.card

/-- Number of nonlinear (`AND`-type) gates in a `B2Circuit`. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ := C.program.nonlinearGateCount

/-- An `𝔽₂`-affine linear form `c ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

/-- Evaluate an `MCAffine k` over `ZMod 2`. -/
def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

/-- Evaluate an `MCAffine k` as a `Bool`. -/
def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool := z2ToBool (a.evalZ2 v)

/-- A single `AND` gate multiplying two arbitrary `𝔽₂`-affine forms over earlier wires. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Straight-line acyclic multiplicative-complexity program with `g` `AND` gates on `n` inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Multi-output multiplicative-complexity circuit (`mcSize` `AND` gates, free `𝔽₂`-affine wiring). -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate all `n + g` wires (primary inputs followed by `AND` gates) of an `MCProgram n g`. -/
def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

/-- Evaluate an `MCCircuit n m` on `x : Fin n → Bool`. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

/-- Binary polynomial multiplication `𝔽₂[t]_{<k} × 𝔽₂[t]_{<k} → 𝔽₂[t]_{<2k-1}`. -/
def polyMulF2 (k : ℕ) (z : Fin (k + k) → Bool) (r : Fin (2 * k - 1)) : Bool :=
  z2ToBool (∑ i : Fin k, ∑ j : Fin k,
    if i.val + j.val = r.val then
      boolToZ2 (z (Fin.castAdd k i)) * boolToZ2 (z (Fin.natAdd k j))
    else 0)

/-- Symmetric binary polynomial multiplication `𝔽₂[t]_{<k} × 𝔽₂[t]_{<k} → 𝔽₂[t]_{<2k-1}`. -/
abbrev polyMulF2Sym (k : ℕ) : (Fin (k + k) → Bool) → Fin (2 * k - 1) → Bool := polyMulF2 k

/-- Asymmetric binary polynomial multiplication `𝔽₂[t]_{<na} × 𝔽₂[t]_{<nb} → 𝔽₂[t]_{<na+nb-1}`. -/
def polyMulF2Asym (na nb : ℕ) (z : Fin (na + nb) → Bool) (r : Fin (na + nb - 1)) : Bool :=
  z2ToBool (∑ i : Fin na, ∑ j : Fin nb,
    if i.val + j.val = r.val then
      boolToZ2 (z (Fin.castAdd nb i)) * boolToZ2 (z (Fin.natAdd na j))
    else 0)

/-! ## Headline Theorems -/

/-- Unconditional multiplicative complexity lower bound `MC(Mul_{4,5}) ≥ 11`. -/
theorem mul_4_5_mc_ge_11 (C : MCCircuit 9 8) (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) :
    11 ≤ C.mcSize := by sorry

/-- Unconditional full-`B₂` nonlinear-gate lower bound `11 ≤ C.nonlinearGateCount` for `Mul_{4,5}`. -/
theorem mul_4_5_b2_nl_ge_11 (C : B2Circuit 9 8) (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) :
    11 ≤ C.nonlinearGateCount := by sorry

/-- Explicit 12-`AND` bilinear upper bound (`11 ≤ MC(Mul_{4,5}) ≤ 12`). -/
theorem mul_4_5_mc_le_12 :
    ∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x := by sorry

/-- Unconditional multiplicative complexity lower bound `MC(Mul₅) ≥ 12`. -/
theorem mul_5_mc_ge_12 (C : MCCircuit 10 9) (hC : ∀ x, C.eval x = polyMulF2Sym 5 x) :
    12 ≤ C.mcSize := by sorry

/-- Unconditional full-`B₂` nonlinear-gate lower bound `12 ≤ C.nonlinearGateCount` for `Mul₅`. -/
theorem mul_5_b2_nl_ge_12 (C : B2Circuit 10 9) (hC : ∀ x, C.eval x = polyMulF2Sym 5 x) :
    12 ≤ C.nonlinearGateCount := by sorry

/-- Explicit 13-`AND` symmetric Montgomery upper bound (`12 ≤ MC(Mul₅) ≤ 13`). -/
theorem mul_5_mc_le_13 :
    ∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2Sym 5 x := by sorry

/-- Unconditional multiplicative complexity lower bound `MC(Mul_{5,6}) ≥ 13`. -/
theorem mul_5_6_mc_ge_13 (C : MCCircuit 11 10) (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) :
    13 ≤ C.mcSize := by sorry

/-- Unconditional full-`B₂` nonlinear-gate lower bound `13 ≤ C.nonlinearGateCount` for `Mul_{5,6}`. -/
theorem mul_5_6_b2_nl_ge_13 (C : B2Circuit 11 10) (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) :
    13 ≤ C.nonlinearGateCount := by sorry

/-- Explicit 16-`AND` bilinear upper bound (`13 ≤ MC(Mul_{5,6}) ≤ 16`). -/
theorem mul_5_6_mc_le_16 :
    ∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x := by sorry

/-- Unconditional multiplicative complexity lower bound `MC(Mul₆) ≥ 14`. -/
theorem mul_6_mc_ge_14 (C : MCCircuit 12 11) (hC : ∀ x, C.eval x = polyMulF2Sym 6 x) :
    14 ≤ C.mcSize := by sorry

/-- Unconditional full-`B₂` nonlinear-gate lower bound `14 ≤ C.nonlinearGateCount` for `Mul₆`. -/
theorem mul_6_b2_nl_ge_14 (C : B2Circuit 12 11) (hC : ∀ x, C.eval x = polyMulF2Sym 6 x) :
    14 ≤ C.nonlinearGateCount := by sorry

/-- Explicit 17-`AND` bilinear upper bound (`14 ≤ MC(Mul₆) ≤ 17`). -/
theorem mul_6_mc_le_17 :
    ∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2Sym 6 x := by sorry

/-- Unconditional multiplicative complexity lower bound `MC(Mul₇) ≥ 16`. -/
theorem mul_7_mc_ge_16 (C : MCCircuit 14 13) (hC : ∀ x, C.eval x = polyMulF2Sym 7 x) :
    16 ≤ C.mcSize := by sorry

/-- Unconditional full-`B₂` nonlinear-gate lower bound `16 ≤ C.nonlinearGateCount` for `Mul₇`. -/
theorem mul_7_b2_nl_ge_16 (C : B2Circuit 14 13) (hC : ∀ x, C.eval x = polyMulF2Sym 7 x) :
    16 ≤ C.nonlinearGateCount := by sorry

/-- Explicit 22-`AND` CRT bilinear upper bound (`16 ≤ MC(Mul₇) ≤ 22`). -/
theorem mul_7_mc_le_22 :
    ∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2Sym 7 x := by sorry

end MulMCFiniteLadder
