module

public import Solution
meta import Lean

/-! Compare the independently compiled interfaces and check the kernel axioms of every headline. -/

#print axioms ApspSethTropical.minPlusMM_tropical_add_ge_cube
#print axioms ApspSethTropical.minPlusMM_tropical_total_ge
#print axioms ApspSethTropical.mm_monotone_arith_mul_ge_cube
#print axioms ApspSethTropical.bmm_monotone_and_ge_sq
#print axioms ApspSethTropical.bmm_formal_monomial_and_ge_cube
#print axioms ApspSethTropical.strassen_recursive_beats_monotone_cube
#print axioms ApspSethTropical.apsp_minPlusMM_negTriangle_subcubic_web
#print axioms ApspSethTropical.seth_to_ov_exact_equivalence
#print axioms ApspSethTropical.ov_iff_diameter_eq_three
#print axioms ApspSethTropical.not_ov_iff_diameter_eq_two
#print axioms ApspSethTropical.sat_iff_ovGraph_diameter_eq_three
#print axioms ApspSethTropical.diameter_2_vs_3_subquadratic_refutes_seth

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let theorems : List Name := [
    `ApspSethTropical.minPlusMM_tropical_add_ge_cube,
    `ApspSethTropical.minPlusMM_tropical_total_ge,
    `ApspSethTropical.mm_monotone_arith_mul_ge_cube,
    `ApspSethTropical.bmm_monotone_and_ge_sq,
    `ApspSethTropical.bmm_formal_monomial_and_ge_cube,
    `ApspSethTropical.strassen_recursive_beats_monotone_cube,
    `ApspSethTropical.apsp_minPlusMM_negTriangle_subcubic_web,
    `ApspSethTropical.seth_to_ov_exact_equivalence,
    `ApspSethTropical.ov_iff_diameter_eq_three,
    `ApspSethTropical.not_ov_iff_diameter_eq_two,
    `ApspSethTropical.sat_iff_ovGraph_diameter_eq_three,
    `ApspSethTropical.diameter_2_vs_3_subquadratic_refutes_seth
  ]
  let defs : List Name := [
    `ApspSethTropical.MatVar,
    `ApspSethTropical.minPlusMulInt,
    `ApspSethTropical.TropicalGate,
    `ApspSethTropical.TropicalCircuit,
    `ApspSethTropical.TropicalCircuit.evalAux,
    `ApspSethTropical.TropicalCircuit.eval,
    `ApspSethTropical.TropicalCircuit.isAddGate,
    `ApspSethTropical.TropicalCircuit.isMinGate,
    `ApspSethTropical.TropicalCircuit.addCount,
    `ApspSethTropical.TropicalCircuit.minCount,
    `ApspSethTropical.TropicalCircuit.ComputesMinPlusMM,
    `ApspSethTropical.matMulNat,
    `ApspSethTropical.MonoArithGate,
    `ApspSethTropical.MonoArithCircuit,
    `ApspSethTropical.MonoArithCircuit.evalAux,
    `ApspSethTropical.MonoArithCircuit.eval,
    `ApspSethTropical.MonoArithCircuit.isMulGate,
    `ApspSethTropical.MonoArithCircuit.mulCount,
    `ApspSethTropical.MonoArithCircuit.ComputesMM,
    `ApspSethTropical.bmm,
    `ApspSethTropical.MonoBoolGate,
    `ApspSethTropical.MonoBoolCircuit,
    `ApspSethTropical.MonoBoolCircuit.evalAux,
    `ApspSethTropical.MonoBoolCircuit.eval,
    `ApspSethTropical.MonoBoolCircuit.isAndGate,
    `ApspSethTropical.MonoBoolCircuit.andCount,
    `ApspSethTropical.MonoBoolCircuit.toMonoArith,
    `ApspSethTropical.strassenRecMulCount,
    `ApspSethTropical.TropMat,
    `ApspSethTropical.minPlusMul,
    `ApspSethTropical.tropId,
    `ApspSethTropical.tropMin,
    `ApspSethTropical.DWalk,
    `ApspSethTropical.DWalk.length,
    `ApspSethTropical.DWalk.weight,
    `ApspSethTropical.NoNegCycle,
    `ApspSethTropical.distAtMost,
    `ApspSethTropical.apspDist,
    `ApspSethTropical.tripartiteWeight,
    `ApspSethTropical.tropLoop,
    `ApspSethTropical.tropicalSqPow,
    `ApspSethTropical.blockAPSP,
    `ApspSethTropical.HasNegTriangle,
    `ApspSethTropical.vwwBlockA,
    `ApspSethTropical.vwwBlockB,
    `ApspSethTropical.vwwBlockNegT,
    `ApspSethTropical.Literal,
    `ApspSethTropical.Clause,
    `ApspSethTropical.CNF,
    `ApspSethTropical.evalLit,
    `ApspSethTropical.evalClause,
    `ApspSethTropical.evalCNF,
    `ApspSethTropical.IsSatisfiable,
    `ApspSethTropical.HasOrthogonalPair,
    `ApspSethTropical.leftSat,
    `ApspSethTropical.rightSat,
    `ApspSethTropical.leftOVVec,
    `ApspSethTropical.rightOVVec,
    `ApspSethTropical.assignEquivFin,
    `ApspSethTropical.padIndex,
    `ApspSethTropical.sethToOV_U,
    `ApspSethTropical.sethToOV_V,
    `ApspSethTropical.OVVert,
    `ApspSethTropical.ovAdj,
    `ApspSethTropical.ovGraph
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
  logInfo "Audit OK: all 65 Challenge definitions (including inductive constructors) and 12 headline theorems match Solution identically, and all headline foundations lie in {propext, Classical.choice, Quot.sound}."
