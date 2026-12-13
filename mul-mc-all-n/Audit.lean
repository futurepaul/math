module

public import Solution
meta import Lean

/-! Compare the standalone statement environment with the verified solution environment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms MulMCAllN.polyMulF2_mc_ge_two_n_plus_one
#print axioms MulMCAllN.polyMulF2_b2Circuit_ge_two_n_plus_one
#print axioms MulMCAllN.polyMulF2_mc_ge_two_n_plus_two
#print axioms MulMCAllN.polyMulF2_b2Circuit_ge_two_n_plus_two
#print axioms MulMCAllN.polyMulF2_mc_unbounded_slack
#print axioms MulMCAllN.polyMulF2_b2Circuit_unbounded_slack
#print axioms MulMCAllN.polyMulF2_7_mc_le_22
#print axioms MulMCAllN.hankel_span_dim_le_D
#print axioms MulMCAllN.mc_polyMulF2Sym_alternating_sqrt
#print axioms MulMCAllN.hankel_rank_le_subspace_finrank_le
#print axioms MulMCAllN.hankel_rank_le_subspace_sharp
#print axioms MulMCAllN.toeplitz_rank_le_subspace_finrank_le
#print axioms MulMCAllN.toeplitz_rank_le_subspace_sharp
#print axioms MulMCAllN.flanders_f2_b22_counterexample
#print axioms MulMCAllN.daykin_exact_spectrum
#print axioms MulMCAllN.deg2_mc_macwilliams_moment_floor
#print axioms MulMCAllN.deg2_mc_macwilliams_linear
#print axioms MulMCAllN.polyMulF2_master_size_multDepth_ineq
#print axioms MulMCAllN.polyMulF2_const_multDepth_mc_linear_floor
#print axioms MulMCAllN.polyMulF2_const_multDepth_mc_linear_floor_asymptotic
#print axioms MulMCAllN.polyMulF2_unrestricted_size_multDepth_tradeoff
#print axioms MulMCAllN.mc_f2mmRect_ge
#print axioms MulMCAllN.mc_f2mm_ge_two_n2_sub_n
#print axioms MulMCAllN.deg2_mc_f2mm_plotkin_sqrt_log
#print axioms MulMCAllN.mc_f2mm2_deg2_ge_7
#print axioms MulMCAllN.mc_f2mm2_le_7
#print axioms MulMCAllN.gabidulin_mrd_matrix_code
#print axioms MulMCAllN.matrix_rank_le_subspace_finrank_le
#print axioms MulMCAllN.matrix_rank_le_subspace_sharp

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `MulMCAllN.polyMulF2_mc_ge_two_n_plus_one,
    `MulMCAllN.polyMulF2_b2Circuit_ge_two_n_plus_one,
    `MulMCAllN.polyMulF2_mc_ge_two_n_plus_two,
    `MulMCAllN.polyMulF2_b2Circuit_ge_two_n_plus_two,
    `MulMCAllN.polyMulF2_mc_unbounded_slack,
    `MulMCAllN.polyMulF2_b2Circuit_unbounded_slack,
    `MulMCAllN.polyMulF2_7_mc_le_22,
    `MulMCAllN.hankel_span_dim_le_D,
    `MulMCAllN.mc_polyMulF2Sym_alternating_sqrt,
    `MulMCAllN.hankel_rank_le_subspace_finrank_le,
    `MulMCAllN.hankel_rank_le_subspace_sharp,
    `MulMCAllN.toeplitz_rank_le_subspace_finrank_le,
    `MulMCAllN.toeplitz_rank_le_subspace_sharp,
    `MulMCAllN.flanders_f2_b22_counterexample,
    `MulMCAllN.daykin_exact_spectrum,
    `MulMCAllN.deg2_mc_macwilliams_moment_floor,
    `MulMCAllN.deg2_mc_macwilliams_linear,
    `MulMCAllN.polyMulF2_master_size_multDepth_ineq,
    `MulMCAllN.polyMulF2_const_multDepth_mc_linear_floor,
    `MulMCAllN.polyMulF2_const_multDepth_mc_linear_floor_asymptotic,
    `MulMCAllN.polyMulF2_unrestricted_size_multDepth_tradeoff,
    `MulMCAllN.mc_f2mmRect_ge,
    `MulMCAllN.mc_f2mm_ge_two_n2_sub_n,
    `MulMCAllN.deg2_mc_f2mm_plotkin_sqrt_log,
    `MulMCAllN.mc_f2mm2_deg2_ge_7,
    `MulMCAllN.mc_f2mm2_le_7,
    `MulMCAllN.gabidulin_mrd_matrix_code,
    `MulMCAllN.matrix_rank_le_subspace_finrank_le,
    `MulMCAllN.matrix_rank_le_subspace_sharp
  ]
  let defs : List Name := [
    `MulMCAllN.boolToZ2,
    `MulMCAllN.z2ToBool,
    `MulMCAllN.B2Op,
    `MulMCAllN.isEssentialB2Op,
    `MulMCAllN.isLinearB2Op,
    `MulMCAllN.isAndTypeB2Op,
    `MulMCAllN.B2Wire,
    `MulMCAllN.B2Wire.castSucc,
    `MulMCAllN.B2Gate,
    `MulMCAllN.B2Gate.mapWires,
    `MulMCAllN.B2Program,
    `MulMCAllN.B2Circuit,
    `MulMCAllN.B2Program.eval,
    `MulMCAllN.B2Program.trace,
    `MulMCAllN.B2Circuit.eval,
    `MulMCAllN.B2Program.lines,
    `MulMCAllN.B2Program.nonlinearGates,
    `MulMCAllN.B2Program.nonlinearGateCount,
    `MulMCAllN.B2Circuit.nonlinearGateCount,
    `MulMCAllN.MCAffine,
    `MulMCAllN.MCAffine.evalZ2,
    `MulMCAllN.MCAffine.eval,
    `MulMCAllN.MCGate,
    `MulMCAllN.MCProgram,
    `MulMCAllN.MCCircuit,
    `MulMCAllN.MCProgram.allWires,
    `MulMCAllN.MCCircuit.eval,
    `MulMCAllN.polyMulF2,
    `MulMCAllN.polyMulF2Asym,
    `MulMCAllN.MCCircuit.computes,
    `MulMCAllN.B2Circuit.computes,
    `MulMCAllN.f2MMRect,
    `MulMCAllN.f2MM,
    `MulMCAllN.f2Deriv,
    `MulMCAllN.IsQuad,
    `MulMCAllN.IsDeg2Program,
    `MulMCAllN.affDepth,
    `MulMCAllN.progWireDepth,
    `MulMCAllN.progMultDepth,
    `MulMCAllN.mcCircuit_multDepth,
    `MulMCAllN.hankelMat,
    `MulMCAllN.toeplitzMat,
    `MulMCAllN.hankelLowRankSpan,
    `MulMCAllN.D_hankel,
    `MulMCAllN.hankelSq,
    `MulMCAllN.IsTypeII,
    `MulMCAllN.daykinCntI,
    `MulMCAllN.daykinCntII,
    `MulMCAllN.B2Gate.op,
    `MulMCAllN.B2Gate.left,
    `MulMCAllN.B2Gate.right,
    `MulMCAllN.B2Circuit.size,
    `MulMCAllN.B2Circuit.program,
    `MulMCAllN.B2Circuit.outputs,
    `MulMCAllN.MCAffine.const,
    `MulMCAllN.MCAffine.mask,
    `MulMCAllN.MCGate.lhs,
    `MulMCAllN.MCGate.rhs,
    `MulMCAllN.MCCircuit.mcSize,
    `MulMCAllN.MCCircuit.program,
    `MulMCAllN.MCCircuit.outputs,
    `MulMCAllN.instDecidableEqB2Wire
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
  for nm in defs do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for definition {nm}"
    unless ciC.value? == ciS.value? do
      throwError "Kernel expression differs for definition {nm}"
    match ciC, ciS with
    | .inductInfo ivC, .inductInfo ivS =>
        unless ivC.numParams == ivS.numParams && ivC.numIndices == ivS.numIndices &&
            ivC.ctors == ivS.ctors do
          throwError "Inductive metadata or constructor list differs for {nm}"
        for ctor in ivC.ctors do
          let some (.ctorInfo ctorC) := envC.find? ctor
            | throwError "Missing constructor in Challenge: {ctor}"
          let some (.ctorInfo ctorS) := envS.find? ctor
            | throwError "Missing constructor in Solution: {ctor}"
          unless ctorC.levelParams == ctorS.levelParams && ctorC.type == ctorS.type &&
              ctorC.numParams == ctorS.numParams && ctorC.numFields == ctorS.numFields do
            throwError "Constructor signature differs for {ctor}"
          checkAxioms ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxioms nm
  for nm in theorems do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 62 Challenge definitions (including inductive constructors) and 29 headline theorems match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
