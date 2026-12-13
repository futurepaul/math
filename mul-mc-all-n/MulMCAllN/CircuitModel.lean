module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option autoImplicit false

namespace MulMCAllN

open scoped BigOperators Matrix
/-- Map a Boolean bit to the corresponding element of 𝔽₂. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- All binary Boolean operations, each with unit gate cost. -/
abbrev B2Op : Type := Bool → Bool → Bool
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)
def isAndTypeB2Op (op : B2Op) : Bool := isEssentialB2Op op && !isLinearB2Op op
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size
def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)
def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc)
        (fun u => (prev.lines u).mapWires B2Wire.castSucc)
def B2Program.nonlinearGates {n g : ℕ} (P : B2Program n g) : Finset (Fin g) :=
  Finset.univ.filter fun u => isAndTypeB2Op (P.lines u).op = true
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ := P.nonlinearGates.card
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ := C.program.nonlinearGateCount

/-- Affine Boolean forms have free wiring in the multiplicative model. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool
def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)
def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool := z2ToBool (a.evalZ2 v)
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)
def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

/-- Coefficient convolution for two length-`n` binary polynomials. -/
def polyMulF2 (k : ℕ) (z : Fin (k + k) → Bool) (r : Fin (2 * k - 1)) : Bool :=
  z2ToBool (∑ i : Fin k, ∑ j : Fin k,
    if i.val + j.val = r.val then boolToZ2 (z (Fin.castAdd k i)) * boolToZ2 (z (Fin.natAdd k j)) else 0)
def polyMulF2Asym (na nb : ℕ) (z : Fin (na + nb) → Bool) (r : Fin (na + nb - 1)) : Bool :=
  z2ToBool (∑ i : Fin na, ∑ j : Fin nb,
    if i.val + j.val = r.val then boolToZ2 (z (Fin.castAdd nb i)) * boolToZ2 (z (Fin.natAdd na j)) else 0)
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x
def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Binary matrix multiplication with row-major inputs and outputs. -/
def f2MMRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool := fun idx =>
    if hq : 0 < q then
      let i := idx.1 / q
      let j := idx.1 % q
      have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
      have hj : j < q := Nat.mod_lt _ hq
      (List.finRange k).foldl
        (fun acc r =>
          xor acc (x (Fin.castAdd (k * q) ⟨i * k + r.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i * k))
              (Nat.succ_mul i k ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))⟩) &&
          x (Fin.natAdd (p * k) ⟨r.1 * q + j,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r.1 * q))
              (Nat.succ_mul r.1 q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt r.isLt))⟩)))
        false
    else false
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

/-- Discrete directional derivative over 𝔽₂. -/
def f2Deriv {E : Type} [AddCommGroup E] (a : E) (f : (E → ZMod 2)) : (E → ZMod 2) :=
  fun x => f (x + a) + f x
def IsQuad {E : Type} [AddCommGroup E] (f : (E → ZMod 2)) : Prop :=
  ∀ a b c : E, f2Deriv a (f2Deriv b (f2Deriv c f)) = 0
/-- Every wire has degree at most two, as tested by third differences. -/
def IsDeg2Program {d m : ℕ} (P : MCProgram d m) : Prop :=
  ∀ i : Fin (d + m),
    IsQuad (fun x : Fin d → ZMod 2 => boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i))

/-- The longest chain of multiplications used by an affine form. -/
def affDepth {k : ℕ} (dep : Fin k → ℕ) (L : MCAffine k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => L.mask i = true).sup dep
def progWireDepth {n : ℕ} : {k : ℕ} → MCProgram n k → Fin (n + k) → ℕ
  | 0, .empty => fun _ => 0
  | _ + 1, .gate prev gate =>
      let dep := (progWireDepth prev)
      let gdep := 1 + max (affDepth dep gate.lhs) (affDepth dep gate.rhs)
      Fin.snoc (α := fun _ => ℕ) dep gdep
def progMultDepth {n k : ℕ} (P : MCProgram n k) : ℕ := Finset.univ.sup (progWireDepth P)
def mcCircuit_multDepth {n m : ℕ} (C : MCCircuit n m) : ℕ := progMultDepth C.program

/-- Rectangular Hankel and Toeplitz matrices given by their diagonal data. -/
def hankelMat (p q : ℕ) {F : Type*} (m : Fin (p + q - 1) → F) : Matrix (Fin p) (Fin q) F :=
  fun i j => m ⟨i.1 + j.1, Nat.lt_sub_of_add_lt ((Nat.add_assoc i.1 j.1 1).symm ▸ Nat.add_lt_add_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt))⟩
def toeplitzMat (p q : ℕ) {F : Type*} (m : Fin (p + q - 1) → F) : Matrix (Fin p) (Fin q) F :=
  fun i j => m ⟨p - 1 - i.1 + j.1,
    Nat.lt_sub_of_add_lt ((Nat.add_assoc (p - 1 - i.1) j.1 1).symm ▸
      Nat.add_lt_add_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.sub_le (p - 1) i.1) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt) Nat.zero_lt_one))
        (Nat.succ_le_of_lt j.isLt))⟩
def hankelLowRankSpan (na nb r : ℕ) : Submodule (ZMod 2) (Fin (na + nb - 1) → ZMod 2) :=
  Submodule.span (ZMod 2) { m : Fin (na + nb - 1) → ZMod 2 | Matrix.rank (hankelMat na nb m) ≤ r }
def D_hankel (r : ℕ) : ℕ := 2 ^ (r + 1) + r - 2
def hankelSq (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  fun i j => m ⟨i.1 + j.1, (Nat.two_mul n).symm ▸ Nat.add_right_comm n 1 n ▸ Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp j.isLt)⟩
/-- Type-II predicate used here: the last standard basis vector lies in the column space. -/
def IsTypeII (n : ℕ) (m : Fin (2 * n + 1) → ZMod 2) : Prop :=
  Pi.single (Fin.last n) (1 : ZMod 2) ∈ LinearMap.range (hankelSq n m).mulVecLin
noncomputable def daykinCntI (n k : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun m : Fin (2 * n + 1) → ZMod 2 =>
    Matrix.rank (hankelSq n m) = k ∧ ¬ IsTypeII n m).card
noncomputable def daykinCntII (n k : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun m : Fin (2 * n + 1) → ZMod 2 =>
    Matrix.rank (hankelSq n m) = k ∧ IsTypeII n m).card

end MulMCAllN
