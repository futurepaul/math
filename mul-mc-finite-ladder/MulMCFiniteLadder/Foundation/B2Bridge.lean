module

public import MulMCFiniteLadder.Spec
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# `B₂ → MC` Exact Nonlinear-Gate Compiler & `𝔽₂` Möbius Degree

Supporting definitions and lemmas on top of `MulMCFiniteLadder.Spec`:
1. `Bool ↔ ZMod 2` conversions.
2. Exact `B₂ → MC` nonlinear-gate compilation (`b2Circuit_to_mcCircuit`,
   `b2Circuit_to_mcCircuit_eval`, `b2Circuit_to_mcCircuit_mcSize`).
3. `𝔽₂` Möbius inversion (`f2Cube`, `f2MonomialCoeff`, `f2Degree`, `f2Degree_le_iff`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder

open scoped BigOperators Matrix

/-! ## Section 1: `Bool ↔ ZMod 2` Conversions -/

@[simp] theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z
  · rfl
  · rfl

theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl

theorem boolToZ2_injective {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem z2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-! ## Section 2: `B₂` Circuit Lemmas & Exact `B₂ → MC` Compiler -/

@[simp] theorem B2Program.eval_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) :
    (P.gate line).eval x (Fin.last g) =
      line.op (P.trace x line.left) (P.trace x line.right) := by
  rcases line with ⟨op, l, r⟩
  cases l <;> cases r <;> simp [B2Program.eval, B2Program.trace]

@[simp] theorem B2Program.eval_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (x : Fin n → Bool) (u : Fin g) :
    (P.gate line).eval x u.castSucc = P.eval x u := by
  simp [B2Program.eval]

@[simp] theorem B2Program.trace_input {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (i : Fin n) :
    P.trace x (.input i) = x i := rfl

@[simp] theorem B2Program.trace_gate {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (u : Fin g) :
    P.trace x (.gate u) = P.eval x u := rfl

@[simp] theorem B2Program.lines_gate_last {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).lines (Fin.last g) = line.mapWires B2Wire.castSucc := by
  simp [B2Program.lines]

@[simp] theorem B2Program.lines_gate_castSucc {n g : ℕ} (P : B2Program n g) (line : B2Gate n g)
    (u : Fin g) :
    (P.gate line).lines u.castSucc = (P.lines u).mapWires B2Wire.castSucc := by
  simp [B2Program.lines]

theorem B2Program.nonlinearGates_gate {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).nonlinearGates =
      if isAndTypeB2Op line.op = true then
        insert (Fin.last g) (P.nonlinearGates.map Fin.castSuccEmb)
      else P.nonlinearGates.map Fin.castSuccEmb := by
  ext u
  cases u using Fin.lastCases with
  | last =>
      cases h : isAndTypeB2Op line.op
      · simp only [B2Program.nonlinearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_last, B2Gate.mapWires, h, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map, false_iff, not_exists, not_and]
        intro v _ hv; exact Fin.castSucc_ne_last v hv
      · simp [B2Program.nonlinearGates, B2Gate.mapWires, h]
  | cast u' =>
      cases h : isAndTypeB2Op line.op
      · simp only [B2Program.nonlinearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_castSucc, B2Gate.mapWires, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map]
        constructor
        · intro hu; exact ⟨u', hu, rfl⟩
        · rintro ⟨v, hv, hveq⟩; rw [← Fin.castSucc_injective g hveq]; exact hv
      · simp only [B2Program.nonlinearGates, Finset.mem_filter, Finset.mem_univ, true_and,
          B2Program.lines_gate_castSucc, B2Gate.mapWires, ↓reduceIte, Finset.mem_insert,
          Finset.mem_map]
        constructor
        · intro hu; right; exact ⟨u', hu, rfl⟩
        · rintro (hlast | ⟨v, hv, hveq⟩)
          · exact absurd hlast (Fin.castSucc_ne_last u')
          · rw [← Fin.castSucc_injective g hveq]; exact hv

theorem B2Program.nonlinearGateCount_gate {n g : ℕ} (P : B2Program n g) (line : B2Gate n g) :
    (P.gate line).nonlinearGateCount =
      P.nonlinearGateCount + if isAndTypeB2Op line.op = true then 1 else 0 := by
  unfold B2Program.nonlinearGateCount
  rw [P.nonlinearGates_gate line]
  cases isAndTypeB2Op line.op
  · simp
  · have hnot : Fin.last g ∉ P.nonlinearGates.map Fin.castSuccEmb := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
    simp [Finset.card_insert_of_notMem hnot]

namespace MCAffine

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
    simp [boolToZ2]
  rw [hsum, add_zero]
  exact z2ToBool_boolToZ2 c

@[simp] theorem eval_var {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (var i).eval v = v i := by
  unfold eval evalZ2 var
  have hterm : ∀ j : Fin k, boolToZ2 (decide (j = i)) * boolToZ2 (v j) =
      if j = i then boolToZ2 (v i) else 0 := fun j => by
    by_cases hji : j = i
    · subst hji; simp [boolToZ2]
    · simp [hji, boolToZ2]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, boolToZ2, Bool.false_eq_true, zero_add]
  exact z2ToBool_boolToZ2 (v i)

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
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc, boolToZ2,
    Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]

/-- Compose an affine form `a : MCAffine k` with an environment `env : Fin k → MCAffine m`. -/
def bind {k m : ℕ} (a : MCAffine k) (env : Fin k → MCAffine m) : MCAffine m :=
  ⟨z2ToBool (boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (env i).const),
   fun j => z2ToBool (∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 ((env i).mask j))⟩

@[simp] theorem eval_bind {k m : ℕ} (a : MCAffine k) (env : Fin k → MCAffine m)
    (v : Fin m → Bool) :
    (a.bind env).eval v = a.eval (fun i => (env i).eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_eval, boolToZ2_eval]
  unfold evalZ2 bind
  simp_rw [boolToZ2_z2ToBool, boolToZ2_eval, evalZ2, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hterm :
      (∑ i : Fin k, ∑ j : Fin m, boolToZ2 (a.mask i) * boolToZ2 ((env i).mask j) * boolToZ2 (v j)) =
      ∑ i : Fin k, boolToZ2 (a.mask i) * ∑ j : Fin m, boolToZ2 ((env i).mask j) * boolToZ2 (v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hterm]
  ring

end MCAffine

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

/-- Accumulator translating a `B2Program n g` into an `MCProgram` with zero `AND` gates for
linear or degenerate `B₂` gates. -/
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
    ∀ {g : ℕ} (P : B2Program n g),
      (b2ProgramToMCAcc P).mcSize = P.nonlinearGateCount
  | 0, .empty => by
      simp [b2ProgramToMCAcc, B2Program.nonlinearGateCount, B2Program.nonlinearGates]
  | _ + 1, .gate prev line => by
      rw [B2Program.nonlinearGateCount_gate]
      unfold b2ProgramToMCAcc
      dsimp only
      split_ifs with h
      · simp [h, b2ProgramToMCAcc_mcSize prev]
      · simp [h, b2ProgramToMCAcc_mcSize prev]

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
          rw [b2ProgramToMCAcc]
          simp only [h, ↓reduceIte]
        rw [hacc]
        dsimp only
        cases w with
        | input i =>
            change ((b2ProgramToMCAcc prev).env (.input i)).castSucc.eval (Fin.snoc _ _) = x i
            rw [MCAffine.eval_castSucc]
            exact b2ProgramToMCAcc_sound prev x (.input i)
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                simp only [b2WireLastCases, Fin.lastCases_last]
                rw [B2Program.trace_gate, B2Program.eval_gate_last,
                  andType_b2Op_explicit line.op h]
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
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
                  exact hvar
                · simp only [↓reduceIte, Bool.true_xor, MCAffine.eval_not]
                  exact congrArg (!·) hvar
            | cast u' =>
                simp only [b2WireLastCases, Fin.lastCases_castSucc, MCProgram.allWires]
                rw [MCAffine.eval_castSucc, B2Program.trace_gate, B2Program.eval_gate_castSucc]
                exact b2ProgramToMCAcc_sound prev x (.gate u')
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
          rw [b2ProgramToMCAcc]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [hacc]
        dsimp only
        cases w with
        | input i =>
            exact b2ProgramToMCAcc_sound prev x (.input i)
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                simp only [b2WireLastCases, Fin.lastCases_last]
                rw [B2Program.trace_gate, B2Program.eval_gate_last,
                  nonAndType_b2Op_affine line.op hf (prev.trace x line.left) (prev.trace x line.right)]
                rw [MCAffine.eval_add, MCAffine.eval_add, MCAffine.eval_constForm]
                congr 1
                congr 1
                · cases (line.op true false != line.op false false) <;> simp [ihL]
                · cases (line.op false true != line.op false false) <;> simp [ihR]
            | cast u' =>
                simp only [b2WireLastCases, Fin.lastCases_castSucc]
                rw [B2Program.trace_gate, B2Program.eval_gate_castSucc]
                exact b2ProgramToMCAcc_sound prev x (.gate u')

/-- Compile any full-`B₂` circuit into an equivalent `MCCircuit` with `mcSize = C.nonlinearGateCount`. -/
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

/-! ## Section 3: `𝔽₂` ANF (Möbius Inversion) & Degree -/

/-- The Boolean subcube supported on `S : Finset (Fin n)`. -/
def f2Cube {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ j, j ∉ S → x j = false

/-- Möbius / ANF coefficient of `∏_{i ∈ S} x_i` in `f : (Fin n → Bool) → Bool`. -/
def f2MonomialCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ x ∈ f2Cube S, boolToZ2 (f x)

theorem f2MonomialCoeff_split {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    f2MonomialCoeff f S =
      f2MonomialCoeff (fun x => f (Function.update x i false)) (S.erase i) +
      f2MonomialCoeff (fun x => f (Function.update x i true)) (S.erase i) := by
  classical
  unfold f2MonomialCoeff
  rw [← Finset.sum_filter_add_sum_filter_not (f2Cube S) (fun x => x i = false)]
  congr 1
  · have hfilter : (f2Cube S).filter (fun x => x i = false) = f2Cube (S.erase i) := by
      ext x
      simp only [Finset.mem_filter, f2Cube, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxi⟩ j hj
        by_cases hji : j = i
        · subst hji; exact hxi
        · exact hx j (fun h => hj ⟨hji, h⟩)
      · intro hx
        exact ⟨fun j hj => hx j (fun h => hj h.2), hx i (fun h => h.1 rfl)⟩
    rw [hfilter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxi : x i = false := (Finset.mem_filter.mp hx).2 i (by simp)
    have hupd : Function.update x i false = x := by
      funext j; by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [Function.update_of_ne hji]
    dsimp only; rw [hupd]
  · refine Finset.sum_bij (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, f2Cube, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hx.1 j (fun h => hj ⟨hji, h⟩)
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      have h1t : x₁ i = true := by cases h : x₁ i <;> simp_all
      have h2t : x₂ i = true := by cases h : x₂ i <;> simp_all
      funext j
      by_cases hji : j = i
      · subst hji; rw [h1t, h2t]
      · have := congrFun heq j
        simpa [Function.update_of_ne hji] using this
    · intro y hy
      refine ⟨Function.update y i true, ?_, ?_⟩
      · simp only [Finset.mem_filter, f2Cube, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
        refine ⟨fun j hj => ?_, by simp⟩
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hji]
        exact hy j (fun h => hj h.2)
      · funext j
        by_cases hji : j = i
        · subst hji
          have hyi : y j = false := (Finset.mem_filter.mp hy).2 j (by simp)
          simp [hyi]
        · simp [Function.update_of_ne hji]
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hxt : x i = true := by cases h : x i <;> simp_all
      have hupd : Function.update (Function.update x i false) i true = x := by
        funext j; by_cases hji : j = i
        · subst hji; simp [hxt]
        · simp [Function.update_of_ne hji]
      dsimp only; rw [hupd]

theorem f2MonomialCoeff_of_indep {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S)
    (hind : ∀ x : Fin n → Bool, f (Function.update x i false) = f (Function.update x i true)) :
    f2MonomialCoeff f S = 0 := by
  rw [f2MonomialCoeff_split f S hi]
  have h : (fun x => f (Function.update x i true)) = (fun x => f (Function.update x i false)) := by
    funext x; exact (hind x).symm
  rw [h, z2_add_self]

/-- Exact `𝔽₂` ANF degree of a Boolean function `f : (Fin n → Bool) → Bool`. -/
def f2Degree {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => f2MonomialCoeff f S ≠ 0).sup Finset.card

theorem f2Degree_le_iff {n d : ℕ} {f : (Fin n → Bool) → Bool} :
    f2Degree f ≤ d ↔ ∀ S : Finset (Fin n), f2MonomialCoeff f S ≠ 0 → S.card ≤ d := by
  unfold f2Degree
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]


end MulMCFiniteLadder
