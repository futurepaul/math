module

public import MulMCAllN.CircuitModel
public import MulMCAllN.PolynomialStructure

@[expose] public section

namespace MulMCAllN

/-! The polynomial proofs use the same evaluations on separately declared circuit types. -/

def toPolynomialAff {k : ℕ} (a : MCAffine k) : PolynomialBounds.MCAffine k :=
  ⟨a.const, a.mask⟩

def toPolynomialProgram {n : ℕ} : {g : ℕ} → MCProgram n g → PolynomialBounds.MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (toPolynomialProgram prev) ⟨toPolynomialAff line.lhs, toPolynomialAff line.rhs⟩

def toPolynomial {n m : ℕ} (C : MCCircuit n m) : PolynomialBounds.MCCircuit n m :=
  ⟨C.mcSize, toPolynomialProgram C.program, fun i => toPolynomialAff (C.outputs i)⟩

private theorem toPolynomialAff_eval {k : ℕ} (a : MCAffine k) (x : Fin k → Bool) :
    (toPolynomialAff a).eval x = a.eval x := rfl

private theorem toPolynomialProgram_eval {n g : ℕ} (P : MCProgram n g) (x : Fin n → Bool) :
    (toPolynomialProgram P).allWires x = P.allWires x := by
  induction P with
  | empty => rfl
  | gate prev line ih =>
      simp only [toPolynomialProgram, PolynomialBounds.MCProgram.allWires, MCProgram.allWires,
        ih, toPolynomialAff_eval]

private theorem toPolynomial_eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) :
    (toPolynomial C).eval x = C.eval x := by
  funext i
  simp only [toPolynomial, PolynomialBounds.MCCircuit.eval, MCCircuit.eval,
    toPolynomialProgram_eval, toPolynomialAff_eval]

theorem toPolynomial_computes {n : ℕ} (C : MCCircuit (n + n) (2 * n - 1))
    (hC : C.computes (polyMulF2 n)) :
    (toPolynomial C).computes (PolynomialBounds.polyMulF2 n) :=
  fun x => (toPolynomial_eval C x).trans (hC x)

def fromPolynomialAff {k : ℕ} (a : PolynomialBounds.MCAffine k) : MCAffine k :=
  ⟨a.const, a.mask⟩

def fromPolynomialProgram {n : ℕ} :
    {g : ℕ} → PolynomialBounds.MCProgram n g → MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (fromPolynomialProgram prev) ⟨fromPolynomialAff line.lhs, fromPolynomialAff line.rhs⟩

def fromPolynomial {n m : ℕ} (C : PolynomialBounds.MCCircuit n m) : MCCircuit n m :=
  ⟨C.mcSize, fromPolynomialProgram C.program, fun i => fromPolynomialAff (C.outputs i)⟩

private theorem polynomialProgram_roundtrip {n g : ℕ} (P : PolynomialBounds.MCProgram n g) :
    toPolynomialProgram (fromPolynomialProgram P) = P := by
  induction P with
  | empty => rfl
  | gate prev line ih =>
      cases line
      simp only [fromPolynomialProgram, toPolynomialProgram, ih, fromPolynomialAff, toPolynomialAff]

private theorem polynomial_roundtrip {n m : ℕ} (C : PolynomialBounds.MCCircuit n m) :
    toPolynomial (fromPolynomial C) = C := by
  cases C
  simp only [toPolynomial, fromPolynomial, polynomialProgram_roundtrip, toPolynomialAff,
    fromPolynomialAff]

theorem fromPolynomial_eval {n m : ℕ} (C : PolynomialBounds.MCCircuit n m) (x : Fin n → Bool) :
    (fromPolynomial C).eval x = C.eval x := by
  rw [← toPolynomial_eval, polynomial_roundtrip]

def toPolynomialWire {n g : ℕ} : B2Wire n g → PolynomialBounds.B2Wire n g
  | .input i => .input i
  | .gate i => .gate i

def toPolynomialGate {n g : ℕ} (line : B2Gate n g) : PolynomialBounds.B2Gate n g :=
  ⟨line.op, toPolynomialWire line.left, toPolynomialWire line.right⟩

def toPolynomialB2Program {n : ℕ} :
    {g : ℕ} → B2Program n g → PolynomialBounds.B2Program n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line => .gate (toPolynomialB2Program prev) (toPolynomialGate line)

def toPolynomialB2 {n m : ℕ} (C : B2Circuit n m) : PolynomialBounds.B2Circuit n m :=
  ⟨C.size, toPolynomialB2Program C.program, fun i => toPolynomialWire (C.outputs i)⟩

private theorem toPolynomialB2Program_eval {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) :
    (toPolynomialB2Program P).eval x = P.eval x := by
  induction P with
  | empty => rfl
  | gate prev line ih =>
      simp only [toPolynomialB2Program, PolynomialBounds.B2Program.eval, B2Program.eval, ih,
        toPolynomialGate]
      cases line.left <;> cases line.right <;> rfl

private theorem toPolynomialB2_eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) :
    (toPolynomialB2 C).eval x = C.eval x := by
  funext i
  simp only [toPolynomialB2, PolynomialBounds.B2Circuit.eval, B2Circuit.eval]
  cases C.outputs i <;>
    simp [toPolynomialWire, B2Program.trace, PolynomialBounds.B2Program.trace,
      toPolynomialB2Program_eval]

theorem toPolynomialB2_computes {n : ℕ} (C : B2Circuit (n + n) (2 * n - 1))
    (hC : C.computes (polyMulF2 n)) :
    (toPolynomialB2 C).computes (PolynomialBounds.polyMulF2 n) :=
  fun x => (toPolynomialB2_eval C x).trans (hC x)

private theorem toPolynomialB2Program_op {n g : ℕ} (P : B2Program n g) (i : Fin g) :
    ((toPolynomialB2Program P).lines i).op = (P.lines i).op := by
  induction P with
  | empty => exact Fin.elim0 i
  | gate prev line ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [toPolynomialB2Program, B2Program.lines, PolynomialBounds.B2Program.lines,
          toPolynomialGate, B2Gate.mapWires, PolynomialBounds.B2Gate.mapWires]
      · simpa [toPolynomialB2Program, B2Program.lines, PolynomialBounds.B2Program.lines,
          B2Gate.mapWires, PolynomialBounds.B2Gate.mapWires] using ih j

theorem toPolynomialB2_nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) :
    (toPolynomialB2 C).nonlinearGateCount = C.nonlinearGateCount := by
  unfold PolynomialBounds.B2Circuit.nonlinearGateCount B2Circuit.nonlinearGateCount
    PolynomialBounds.B2Program.nonlinearGateCount B2Program.nonlinearGateCount
    PolynomialBounds.B2Program.nonlinearGates B2Program.nonlinearGates
  change ((Finset.univ.filter fun i =>
    isAndTypeB2Op (((toPolynomialB2Program C.program).lines i).op) = true)).card = _
  simp only [toPolynomialB2Program_op]

end MulMCAllN
