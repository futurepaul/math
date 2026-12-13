module

public import Solution
meta import Lean

/-!
# Verification & Dependency Audit (`Audit`)

Mechanically verifies:
1. `#print axioms` on all 15 headline theorems in `Solution` (plus `mul_mc_finite_ladder_master`)
   prints only names from `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero
   `Lean.ofReduceBool`, and zero custom axioms.
2. Compile-time environment comparison (`Lean.importModules`) confirming that `Challenge` and
   `Solution` declare every shared definition/structure/inductive type with identical names,
   universe parameters, kernel `Expr` types and bodies, and inductive metadata/constructor
   lists and signatures (`InductiveVal.ctors`), and every headline theorem with identical
   names, universe parameters, and kernel `Expr` types, and that every transitive foundation
   used by each headline theorem in `Solution` belongs to `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms MulMCFiniteLadder.mul_4_5_mc_ge_11
#print axioms MulMCFiniteLadder.mul_4_5_b2_nl_ge_11
#print axioms MulMCFiniteLadder.mul_4_5_mc_le_12
#print axioms MulMCFiniteLadder.mul_5_mc_ge_12
#print axioms MulMCFiniteLadder.mul_5_b2_nl_ge_12
#print axioms MulMCFiniteLadder.mul_5_mc_le_13
#print axioms MulMCFiniteLadder.mul_5_6_mc_ge_13
#print axioms MulMCFiniteLadder.mul_5_6_b2_nl_ge_13
#print axioms MulMCFiniteLadder.mul_5_6_mc_le_16
#print axioms MulMCFiniteLadder.mul_6_mc_ge_14
#print axioms MulMCFiniteLadder.mul_6_b2_nl_ge_14
#print axioms MulMCFiniteLadder.mul_6_mc_le_17
#print axioms MulMCFiniteLadder.mul_7_mc_ge_16
#print axioms MulMCFiniteLadder.mul_7_b2_nl_ge_16
#print axioms MulMCFiniteLadder.mul_7_mc_le_22
#print axioms MulMCFiniteLadder.mul_mc_finite_ladder_master

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let theorems : List Name := [
    `MulMCFiniteLadder.mul_4_5_mc_ge_11,
    `MulMCFiniteLadder.mul_4_5_b2_nl_ge_11,
    `MulMCFiniteLadder.mul_4_5_mc_le_12,
    `MulMCFiniteLadder.mul_5_mc_ge_12,
    `MulMCFiniteLadder.mul_5_b2_nl_ge_12,
    `MulMCFiniteLadder.mul_5_mc_le_13,
    `MulMCFiniteLadder.mul_5_6_mc_ge_13,
    `MulMCFiniteLadder.mul_5_6_b2_nl_ge_13,
    `MulMCFiniteLadder.mul_5_6_mc_le_16,
    `MulMCFiniteLadder.mul_6_mc_ge_14,
    `MulMCFiniteLadder.mul_6_b2_nl_ge_14,
    `MulMCFiniteLadder.mul_6_mc_le_17,
    `MulMCFiniteLadder.mul_7_mc_ge_16,
    `MulMCFiniteLadder.mul_7_b2_nl_ge_16,
    `MulMCFiniteLadder.mul_7_mc_le_22
  ]
  let defs : List Name := [
    `MulMCFiniteLadder.boolToZ2,
    `MulMCFiniteLadder.z2ToBool,
    `MulMCFiniteLadder.B2Op,
    `MulMCFiniteLadder.isEssentialB2Op,
    `MulMCFiniteLadder.isLinearB2Op,
    `MulMCFiniteLadder.isAndTypeB2Op,
    `MulMCFiniteLadder.B2Wire,
    `MulMCFiniteLadder.B2Wire.castSucc,
    `MulMCFiniteLadder.B2Gate,
    `MulMCFiniteLadder.B2Gate.mapWires,
    `MulMCFiniteLadder.B2Program,
    `MulMCFiniteLadder.B2Circuit,
    `MulMCFiniteLadder.B2Program.eval,
    `MulMCFiniteLadder.B2Program.trace,
    `MulMCFiniteLadder.B2Circuit.eval,
    `MulMCFiniteLadder.B2Program.lines,
    `MulMCFiniteLadder.B2Program.nonlinearGates,
    `MulMCFiniteLadder.B2Program.nonlinearGateCount,
    `MulMCFiniteLadder.B2Circuit.nonlinearGateCount,
    `MulMCFiniteLadder.MCAffine,
    `MulMCFiniteLadder.MCAffine.evalZ2,
    `MulMCFiniteLadder.MCAffine.eval,
    `MulMCFiniteLadder.MCGate,
    `MulMCFiniteLadder.MCProgram,
    `MulMCFiniteLadder.MCCircuit,
    `MulMCFiniteLadder.MCProgram.allWires,
    `MulMCFiniteLadder.MCCircuit.eval,
    `MulMCFiniteLadder.polyMulF2,
    `MulMCFiniteLadder.polyMulF2Sym,
    `MulMCFiniteLadder.polyMulF2Asym
  ]
  for nm in defs do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    if ciC.levelParams != ciS.levelParams then
      throwError "Universe parameter mismatch for {nm}"
    if ciC.type != ciS.type then
      throwError "Type mismatch for definition {nm}"
    if ciC.value? != ciS.value? then
      throwError "Value mismatch for definition {nm}"
    match ciC, ciS with
    | .inductInfo ivC, .inductInfo ivS =>
        if ivC.numParams != ivS.numParams || ivC.numIndices != ivS.numIndices ||
            ivC.ctors != ivS.ctors then
          throwError "Inductive metadata/constructor list mismatch for {nm}"
        for ctorNm in ivC.ctors do
          let some ctorC := envC.find? ctorNm
            | throwError "Missing constructor in Challenge: {ctorNm}"
          let some ctorS := envS.find? ctorNm
            | throwError "Missing constructor in Solution: {ctorNm}"
          if ctorC.levelParams != ctorS.levelParams || ctorC.type != ctorS.type then
            throwError "Constructor mismatch for {ctorNm}"
    | .inductInfo _, _ | _, .inductInfo _ =>
        throwError "Declaration kind mismatch for {nm}"
    | _, _ => pure ()
  for nm in theorems do
    let some ciC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    if ciC.levelParams != ciS.levelParams then
      throwError "Universe parameter mismatch for theorem {nm}"
    if ciC.type != ciS.type then
      throwError "Statement type mismatch between Challenge and Solution for {nm}"
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError "Disallowed foundation {ax} used by {nm} in Solution!"
  let masterAxs ← Lean.collectAxioms `MulMCFiniteLadder.mul_mc_finite_ladder_master
  for ax in masterAxs do
    if !allowedAxioms.contains ax then
      throwError "Disallowed foundation {ax} used by MulMCFiniteLadder.mul_mc_finite_ladder_master!"
  logInfo "Audit OK: all 30 Challenge definitions (including inductive constructors) and 15 headline theorems match Solution identically, and all Solution foundations lie in {propext, Classical.choice, Quot.sound}."
