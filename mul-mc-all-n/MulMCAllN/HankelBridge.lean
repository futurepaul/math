module

public import MulMCAllN.CircuitModel
public import MulMCAllN.DepthBounds

@[expose] public section

namespace MulMCAllN

open scoped BigOperators

/-! The Hankel, depth, and matrix proofs evaluate affine forms using a Boolean fold. -/

private theorem boolToZ2_eq (b : Bool) : HankelBounds.boolToZ2 b = boolToZ2 b := by
  cases b <;> rfl

private theorem boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  simpa only [boolToZ2_eq] using HankelBounds.boolToZ2_and a b

private theorem z2ToBool_eq (b : ZMod 2) : HankelBounds.z2ToBool b = z2ToBool b := by
  fin_cases b <;> rfl

def toHankelAff {k : ℕ} (a : MCAffine k) : HankelBounds.MCAffine k :=
  ⟨a.const, a.mask⟩

private theorem toHankelAff_eval {k : ℕ} (a : MCAffine k) (x : Fin k → Bool) :
    (toHankelAff a).eval x = a.eval x := by
  apply HankelBounds.boolToZ2_injective
  rw [HankelBounds.MCAffine.eval, HankelBounds.foldl_xor_boolToZ2, ← Fin.sum_univ_def]
  rw [MCAffine.eval, ← z2ToBool_eq, HankelBounds.boolToZ2_z2ToBool]
  simp only [MCAffine.evalZ2, toHankelAff, boolToZ2_eq, boolToZ2_and]

def toHankelProgram {n : ℕ} : {g : ℕ} → MCProgram n g → HankelBounds.MCProgram n g
  | 0, .empty => .nil
  | _ + 1, .gate prev line =>
      .snoc (toHankelProgram prev) ⟨toHankelAff line.lhs, toHankelAff line.rhs⟩

def toHankel {n m : ℕ} (C : MCCircuit n m) : HankelBounds.MCCircuit n m :=
  ⟨C.mcSize, toHankelProgram C.program, fun i => toHankelAff (C.outputs i)⟩

private theorem toHankelProgram_eval {n g : ℕ} (P : MCProgram n g) (x : Fin n → Bool) :
    (toHankelProgram P).evalWires x = P.allWires x := by
  induction P with
  | empty => rfl
  | gate prev line ih =>
      simp only [toHankelProgram, HankelBounds.MCProgram.evalWires, MCProgram.allWires,
        ih, toHankelAff_eval]

private theorem toHankel_eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) :
    (toHankel C).eval x = C.eval x := by
  funext i
  simp only [toHankel, HankelBounds.MCCircuit.eval, MCCircuit.eval,
    toHankelProgram_eval, toHankelAff_eval]

theorem toHankel_computes {n m : ℕ} {F : (Fin n → Bool) → Fin m → Bool}
    (C : MCCircuit n m) (hC : C.computes F) : (toHankel C).computes F :=
  fun x => (toHankel_eval C x).trans (hC x)

private theorem toHankelProgram_deg2_iff {n g : ℕ} (P : MCProgram n g) :
    HankelBounds.IsDeg2Program (toHankelProgram P) ↔ IsDeg2Program P := by
  unfold HankelBounds.IsDeg2Program IsDeg2Program
  simp only [toHankelProgram_eval, boolToZ2_eq, z2ToBool_eq]
  rfl

theorem toHankel_deg2 {n m : ℕ} {C : MCCircuit n m} (h : IsDeg2Program C.program) :
    HankelBounds.IsDeg2Program (toHankel C).prog :=
  (toHankelProgram_deg2_iff C.program).mpr h

private theorem toHankelProgram_depth {n g : ℕ} (P : MCProgram n g) :
    DepthBounds.progWireDepth (toHankelProgram P) = progWireDepth P := by
  induction P with
  | empty => rfl
  | gate prev line ih =>
      simp only [toHankelProgram, DepthBounds.progWireDepth, progWireDepth, ih]
      rfl

private theorem toHankel_depth {n m : ℕ} (C : MCCircuit n m) :
    DepthBounds.mcCircuit_multDepth (toHankel C) = mcCircuit_multDepth C := by
  unfold DepthBounds.mcCircuit_multDepth mcCircuit_multDepth DepthBounds.progMultDepth progMultDepth
  exact congrArg Finset.univ.sup (toHankelProgram_depth C.program)

def fromHankelAff {k : ℕ} (a : HankelBounds.MCAffine k) : MCAffine k :=
  ⟨a.const, a.mask⟩

def fromHankelProgram {n : ℕ} : {g : ℕ} → HankelBounds.MCProgram n g → MCProgram n g
  | 0, .nil => .empty
  | _ + 1, .snoc prev line =>
      .gate (fromHankelProgram prev) ⟨fromHankelAff line.left, fromHankelAff line.right⟩

def fromHankel {n m : ℕ} (C : HankelBounds.MCCircuit n m) : MCCircuit n m :=
  ⟨C.mcSize, fromHankelProgram C.prog, fun i => fromHankelAff (C.outputs i)⟩

private theorem hankelProgram_roundtrip {n g : ℕ} (P : HankelBounds.MCProgram n g) :
    toHankelProgram (fromHankelProgram P) = P := by
  induction P with
  | nil => rfl
  | snoc prev line ih =>
      cases line
      simp only [fromHankelProgram, toHankelProgram, ih, fromHankelAff, toHankelAff]

private theorem hankel_roundtrip {n m : ℕ} (C : HankelBounds.MCCircuit n m) :
    toHankel (fromHankel C) = C := by
  cases C
  simp only [toHankel, fromHankel, hankelProgram_roundtrip, fromHankelAff, toHankelAff]

theorem fromHankel_eval {n m : ℕ} (C : HankelBounds.MCCircuit n m) (x : Fin n → Bool) :
    (fromHankel C).eval x = C.eval x := by
  rw [← toHankel_eval, hankel_roundtrip]

theorem fromHankel_deg2 {n m : ℕ} {C : HankelBounds.MCCircuit n m}
    (h : HankelBounds.IsDeg2Program C.prog) : IsDeg2Program (fromHankel C).program := by
  apply (toHankelProgram_deg2_iff _).mp
  rw [show toHankelProgram (fromHankel C).program = C.prog from hankelProgram_roundtrip _]
  exact h

theorem fromHankel_depth {n m : ℕ} (C : HankelBounds.MCCircuit n m) :
    mcCircuit_multDepth (fromHankel C) = DepthBounds.mcCircuit_multDepth C := by
  rw [← toHankel_depth, hankel_roundtrip]

/-! Symmetric convolution uses the same coefficient indices in both output types. -/

def toHankelSquare {n : ℕ} (C : MCCircuit (n + n) (2 * n - 1)) :
    HankelBounds.MCCircuit (n + n) (n + n - 1) :=
  ⟨C.mcSize, toHankelProgram C.program, fun j => toHankelAff (C.outputs (j.cast (by omega)))⟩

private theorem hankelPolyMul_eq (na nb : ℕ) (x : Fin (na + nb) → Bool)
    (k : Fin (na + nb - 1)) : HankelBounds.polyMulF2 na nb x k = polyMulF2Asym na nb x k := by
  apply HankelBounds.boolToZ2_injective
  unfold HankelBounds.polyMulF2 polyMulF2Asym
  let term (i : Fin na) : Bool :=
    if h : i.val ≤ k.val ∧ k.val - i.val < nb then
      x (Fin.castAdd nb i) && x (Fin.natAdd na ⟨k.val - i.val, h.2⟩)
    else false
  have hfold : (fun acc i => if h : i.val ≤ k.val ∧ k.val - i.val < nb then
      xor acc (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right na nb)⟩ &&
        x ⟨na + (k.val - i.val), Nat.add_lt_add_left h.2 na⟩) else acc) =
      fun (acc : Bool) (i : Fin na) => xor acc (term i) := by
    funext acc i
    simp only [term]
    split_ifs
    · rfl
    · simp
  rw [hfold, HankelBounds.foldl_xor_boolToZ2, ← Fin.sum_univ_def]
  rw [show HankelBounds.boolToZ2 false = 0 from rfl, zero_add, ← z2ToBool_eq,
    HankelBounds.boolToZ2_z2ToBool]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val ≤ k.val ∧ k.val - i.val < nb
  · let j : Fin nb := ⟨k.val - i.val, h.2⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun j' _ hne => by
      have hval : j'.val ≠ j.val := fun he => hne (Fin.ext he)
      have hj : j.val = k.val - i.val := rfl
      exact ite_eq_right (by omega))]
    have hj : i.val + j.val = k.val := by
      change i.val + (k.val - i.val) = k.val
      omega
    simp only [term, dite_eq_left h, ite_eq_left hj, boolToZ2_eq, boolToZ2_and]
    rfl
  · rw [Finset.sum_eq_zero]
    · rw [show term i = false from dite_eq_right h]
      rfl
    · intro j _
      exact ite_eq_right (by have := j.isLt; omega)

theorem toHankelSquare_computes {n : ℕ} (C : MCCircuit (n + n) (2 * n - 1))
    (hC : C.computes (polyMulF2 n)) :
    (toHankelSquare C).computes (HankelBounds.polyMulF2Sym n) := by
  intro x
  funext j
  change (toHankelAff (C.outputs (j.cast (by omega)))).eval (toHankelProgram C.program |>.evalWires x) = _
  rw [toHankelAff_eval, toHankelProgram_eval]
  change C.eval x (j.cast (by omega)) = _
  rw [hC x, HankelBounds.polyMulF2Sym, hankelPolyMul_eq]
  rfl

theorem toHankelSquare_deg2 {n : ℕ} (C : MCCircuit (n + n) (2 * n - 1))
    (h : IsDeg2Program C.program) : HankelBounds.IsDeg2Program (toHankelSquare C).prog :=
  (toHankelProgram_deg2_iff C.program).mpr h

@[simp] theorem toHankelSquare_size {n : ℕ} (C : MCCircuit (n + n) (2 * n - 1)) :
    (toHankelSquare C).mcSize = C.mcSize := rfl

theorem toHankelSquare_depth {n : ℕ} (C : MCCircuit (n + n) (2 * n - 1)) :
    DepthBounds.mcCircuit_multDepth (toHankelSquare C) = mcCircuit_multDepth C :=
  toHankel_depth C

end MulMCAllN
