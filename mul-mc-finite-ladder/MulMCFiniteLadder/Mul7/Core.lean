module

public import MulMCFiniteLadder.Mul6.Core

/-!
# Wave 42-Mac — `Mul_7` Core: `d ≤ 16` Universal-`λ` Tier-1 Engine (`checkTier1Cert16`), `Mul_7` `S_3 × Z_2` & Q-Orb Embeddings, & Explicit `22`-AND CRT Circuit (`polyMulF2_7_mc_le_22`)

This core module builds strictly read-only on `MulMCFiniteLadder.Mul6.Core` (zero edits to any
pre-existing file) and supplies the pure-kernel Lean 4 machinery for the unconditional bounds
**`16 ≤ MC(Mul_7 : 𝔽₂¹⁴ → 𝔽₂¹³) ≤ 22`** and its full-`B₂` nonlinear-gate transfer
**`16 ≤ C_{B_2}^{nl}(Mul_7)`**:

1. **Section 1 — `d ≤ 16, r₁ ≤ 16` Universal-`λ` Tier-1 Checker (`checkTier1Cert16`) & Soundness:**
   Extends `Mul6ExactMC14Core`'s `d ≤ 12` guard to `d ≤ 16, r₁ ≤ 16` (universal-`λ` Case 1, which
   covers 100.0% of `Mul_7` and `Mul_{6,7}` certificates), reusing all Section 1–3.2 algebraic and
   bit-parallel bridge theorems from `Mul6ExactMC14Core`.
2. **Section 2 — `Mul_7` & `Mul_{6,7}` Pascal Identities, `Mul_7` Rank-2 Basis `{q₀, q_∞, q₁}`, Full `S_3` Action, & Q-Orb Embeddings (`embedMul7A0`, `embedMul7B0`, `embedMul7K1`, `embedMul7K2`).**
3. **Section 3 — Explicit `22`-AND CRT Bilinear Circuit (`polyMulF2_7_circuit`, `polyMulF2_7_mc_le_22`)**
   giving a bilinear upper bound of `22` for `Mul_7`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul7.Core

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation
open MulMCFiniteLadder.Mul6.Core

/-! ## Section 1: `d ≤ 16, r₁ ≤ 16` Universal-`λ` Tier-1 Checker (`checkTier1Cert16`) & Soundness -/


def checkTier1Cert16 (c : Tier1Cert) : Bool :=
  let d := c.d; let r1 := c.r1
  if !(0 < d && d <= 16 && 0 < r1 && r1 <= 16 && c.basisS.length == r1) then false else
  let bP := c.basisS
  if !(bP.all (isPackedAltMat d)) then false else
  let limR1 := 1 <<< r1
  let limD := 1 <<< d
  let maskD := limD - 1
  let allOnes := (1 <<< limR1) - 1
  let bitTTs := (List.range r1).map (bitTT r1)
  let eTT := mkEdgeTT d bP bitTTs
  -- 1. Injectivity
  let injTT := eTT.foldl (fun acc row => row.foldl (· ||| ·) acc) 0
  if injTT != allOnes - 1 then false else
  -- 2. rk2Basis & m4
  let rk2Masks := c.rk2Basis.map (·.1)
  let mDim := rk2Masks.length
  let limM := 1 <<< mDim
  let qstarP := rk2Masks.map (fun m => xorList bP m 0)
  let qstarDiags := c.rk2Basis.map fun (_, aj, bj) => aj &&& bj
  let okRk2 := (c.rk2Basis.zip qstarP).all fun ((cj, aj, bj), Sj) =>
    cj < limR1 && aj < limD && bj < limD && Sj == wedgePacked d aj bj
  let okCommon := !c.hasCommon || match c.rk2Basis with
    | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
    | _ => false
  let qstarTT := spanTT rk2Masks
  let covM4 := c.m4.foldl (fun acc q => acc ||| pf4TT eTT q) 0
  let okM4 := c.m4.all (quadValid d) && ((covM4 ||| qstarTT) == allOnes)
  if !(okRk2 && okCommon && okM4) then false else
  -- 3. qtrap
  let qtMasks := rk2Masks ++ c.qprimeBasis
  let kDim := qtMasks.length
  let limK := 1 <<< kDim
  let qprimeP := c.qprimeBasis.map (fun m => xorList bP m 0)
  let qtP := qstarP ++ qprimeP
  let qtrapTT := spanTT qtMasks
  let dualKerTT := c.qtrapDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes
  let okQtrap :=
    c.qprimeBasis.all (· < limR1) &&
    !c.qtrapDual.isEmpty &&
    c.qtrapDual.all (· < limR1) &&
    qtrapTT == dualKerTT &&
    qtrapTT < allOnes &&
    (spanList qtMasks [0]).tail!.all (· != 0)
  if !okQtrap then false else
  -- 4. m6 & Case 1
  let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
  if !(c.m6.all (hexValid d)) then false else
  let okCase1 := match c.case1 with
    | .univ lam =>
        0 < lam && lam < limR1 &&
        rk2Masks.all (fun b => !parityNat r1 (lam &&& b) false) &&
        ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
    | .ch1 _ _ _ => false
  if !okCase1 then false else
  -- 5. Type F
  let okTFQuads := c.quadsF.all (quadOrdered d)
  let tFBasis : List (List Nat) := qtP.map fun Ss =>
    c.quadsF.map fun q =>
      let a := q &&& 15; let b := (q >>> 4) &&& 15
      let cc := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
      deg4RowBitmask Ss a b cc e bP 1 0
  let zeroRowF := c.quadsF.map (fun _ => 0)
  let allRowsF := (spanVecs tFBasis [zeroRowF]).tail!
  if !(okTFQuads && checkTFLoop c.qtrapDual allRowsF c.typeFWits) then false else
  -- 6. Type L ker0
  if !(c.triples3.all (tripleOrdered d)) then false else
  let ker0Rows : List Nat := c.triples3.map fun tri => packKer0Row d tri qstarP 0 0
  let k0BasisBase := mkK0Basis d c.rk2Basis 0
  let k0Basis := if c.hasCommon then
      match c.rk2Basis with
      | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< d)]
      | _ => k0BasisBase
    else k0BasisBase
  let okKer0 :=
    checkRrefDual (mDim * d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
    c.ker0Dual.length == c.ker0Wits.length &&
    (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E
  if !okKer0 then false else
  -- 7. allLps & qpEntries
  let allLpsBST := NatBST.ofList c.allLps
  let okAllLps :=
    c.allLps.all (fun lp => 0 < lp && lp < limD) &&
    c.rk2Basis.all (fun (_, aj, bj) =>
      (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
      ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
    (!c.hasCommon || match c.rk2Basis with
      | (_, a0, b0) :: (_, _, b1) :: _ =>
          (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
      | _ => false)
  if !okAllLps then false else
  let allQp := (spanList qprimeP [0]).tail!
  let shQp := mDim * d
  let qstarP_diags := qstarP.zip qstarDiags
  if !checkQpLoop d mDim limD limK maskD shQp ker0Rows c.triples3 qtP qstarP_diags allLpsBST allQp c.qpEntries then false else
  -- 8. Type L sig4 SigTrie
  if !(c.quadsL.all (quadOrdered d)) then false else
  let bitTTsK := (List.range kDim).map (bitTT kDim)
  let allOnesK := (1 <<< limK) - 1
  let basisQTT : List (List Nat) := qtP.map fun Ss =>
    c.quadsL.map fun q =>
      let a := q &&& 15; let b := (q >>> 4) &&& 15
      let cc := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
      xorList bitTTsK (deg4RowBitmask Ss a b cc e qtP 1 0) 0
  let zeroQTT := c.quadsL.map (fun _ => 0)
  let allQTT := spanVecs basisQTT [zeroQTT]
  let zeroBits := c.quadsL.map (fun _ => false)
  let okP7 := match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
    | none => false
    | some trieA =>
        if !trieA.validQstar c.hasCommon then false else
        let pairHit (a1 a2 x y : Nat) : Bool :=
          c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
            pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
        let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT
  if !okP7 then false else
  -- 9. pairWits bit-parallel deg4, deg3, deg2
  let maskM := limM - 1
  let okPairWits := c.pairWits.all fun (a1, a2, b1, b2, r1p, r2p, qtc, Ms) =>
    let inB (z : Nat) : Bool := z == b1 || z == b2 || z == (b1 ^^^ b2)
    a1 < limM && a2 < limM &&
    0 < r1p && r1p < limM && limM <= r2p && r2p < limK &&
    r1p != r2p && inB r1p && inB r2p &&
    qtc < limK && Ms.length == mDim && Ms.all (· < limD) &&
    let SA1 := xorList qtP a1 0; let dA1 := xorList qstarDiags (a1 &&& maskM) 0
    let SA2 := xorList qtP a2 0; let dA2 := xorList qstarDiags (a2 &&& maskM) 0
    let SR1 := xorList qtP r1p 0; let dR1 := xorList qstarDiags (r1p &&& maskM) 0
    let SR2 := xorList qtP r2p 0; let dR2 := xorList qstarDiags (r2p &&& maskM) 0
    let Sqt := xorList qtP qtc 0
    let mPairs := (qstarP_diags.zip Ms).filter (fun (_, mj) => mj != 0)
    let hasA := a1 != 0
    let okDeg4 := allTriplesBound d fun a b cc =>
      let wR := row4QQ maskD SR1 SR2 a b cc
      let wA := if hasA then row4QQ maskD SA1 SA2 a b cc else 0
      ((wR ^^^ wA) >>> (cc + 1)) == 0
    let okDeg3 := allPairsBound d fun a b =>
      let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
      let wA := if hasA then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
      (w3 >>> (b + 1)) == 0
    let d2R := (SR1 &&& SR2) ^^^ deg2QLMat d maskD SR1 dR2 ^^^ deg2QLMat d maskD SR2 dR1 ^^^ wedgePacked d dR1 dR2
    let d2A := if hasA then (SA1 &&& SA2) ^^^ deg2QLMat d maskD SA1 dA2 ^^^ deg2QLMat d maskD SA2 dA1 ^^^ wedgePacked d dA1 dA2 else 0
    let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
      acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) (d2R ^^^ d2A ^^^ Sqt)
    okDeg4 && okDeg3 && d2Tot == 0
  if !okPairWits then false else
  -- 10. L4 rk4OutTrap
  let rk4OutTrapTT := c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
  if (covM6 ||| qtrapTT ||| rk4OutTrapTT) != allOnes then false else
  c.rk4OutTrap.all fun (m, ws) =>
    let Sm := xorList bP m 0
    m < limR1 && ws.length == c.allLps.length &&
    (c.allLps.zip ws).all fun (lp, w) =>
      w < limD &&
      parityNat d (lp &&& w) false &&
      (List.range d).all fun i =>
        !parityNat d (((Sm >>> (i <<< 4)) &&& maskD) &&& w) false


private theorem getD_eq_getElem_nat {xs : List Nat} {i : ℕ} (h : i < xs.length) :
    xs.getD i 0 = xs[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

private theorem nat_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem nat_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem nat_xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by rw [← nat_xor_cancel_right a b, h, Nat.zero_xor], fun h => by subst h; exact Nat.xor_self a⟩

private theorem mem_quadSpan_iff {d : ℕ} (xs : List Nat) (f : F2Fun d) :
    f ∈ affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.range fun j : Fin xs.length =>
      quadFunOfAlt (natToAltMat d (xs[j.val]'j.isLt))) ↔
    ∃ idx < 2 ^ xs.length, ∃ a ∈ affineSubspace d,
      f = quadFunOfAlt (natToAltMat d (xorList xs idx 0)) + a := by
  constructor
  · intro hf
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨a, ha, q, hq, rfl⟩
    have hq_ex : ∃ idx < 2 ^ xs.length, q = quadFunOfAlt (natToAltMat d (xorList xs idx 0)) := by
      refine Submodule.span_induction
        (p := fun u _ => ∃ idx < 2 ^ xs.length, u = quadFunOfAlt (natToAltMat d (xorList xs idx 0)))
        ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨j, rfl⟩
        refine ⟨1 <<< j.val, ?_, ?_⟩
        · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) j.isLt
        · rw [xorList_two_pow xs j.val j.isLt]
      · refine ⟨0, Nat.two_pow_pos _, ?_⟩
        have hx0 : xorList xs 0 0 = 0 := by cases xs <;> rfl
        rw [hx0, natToAltMat_zero, quadFunOfAlt_zero]
      · rintro u₁ u₂ _ _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, rfl⟩
        exact ⟨i₁ ^^^ i₂, Nat.xor_lt_two_pow hi₁ hi₂, by rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]⟩
      · rintro r u _ ⟨i, hi, rfl⟩
        rcases z2_eq_zero_or_one r with rfl | rfl
        · refine ⟨0, Nat.two_pow_pos _, ?_⟩
          have hx0 : xorList xs 0 0 = 0 := by cases xs <;> rfl
          rw [zero_smul, hx0, natToAltMat_zero, quadFunOfAlt_zero]
        · exact ⟨i, hi, by simp⟩
    rcases hq_ex with ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, a, ha, add_comm _ _⟩
  · rintro ⟨idx, _, a, ha, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span xs idx))
      (Submodule.mem_sup_left ha)

private theorem cert_mem_ambient_iff (c : Tier1Cert) (hbLen : c.basisS.length = c.r1) (f : F2Fun c.d) :
    f ∈ certAmbientSubspace c ↔
    ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
      f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a := by
  unfold certAmbientSubspace
  rw [mem_quadSpan_iff, hbLen]

private theorem cert_inj (c : Tier1Cert) (_hr1_pos : 0 < c.r1) (hbLen : c.basisS.length = c.r1)
    (hinj : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (· ||| ·) acc) 0 = ((1 <<< (1 <<< c.r1)) - 1) - 1) :
    ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0 := by
  intro m hm hzero
  by_contra hmne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hmne
  have hN_pos : 0 < 1 <<< c.r1 := by simp [Nat.shiftLeft_eq]
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  have hbit_true : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc (row : List Nat) => row.foldl (· ||| ·) acc) 0).testBit m = true := by
    rw [hinj, allOnes_sub_one_testBit hN_pos]; exact ⟨hm_pos, hm_ltN⟩
  have hfold_rows : ∀ (rows : List (List Nat)) (acc : Nat),
      (rows.foldl (fun a (row : List Nat) => row.foldl (· ||| ·) a) acc).testBit m = true ↔
      acc.testBit m = true ∨ ∃ row ∈ rows, ∃ e ∈ row, e.testBit m = true := by
    intro rows
    induction rows with
    | nil => intro acc; simp
    | cons r rs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.mem_cons]
        have hr_or : (r.foldl (· ||| ·) acc).testBit m = true ↔
            acc.testBit m = true ∨ ∃ e ∈ r, e.testBit m = true :=
          foldl_or_testBit (fun x : Nat => x) r acc m
        rw [hr_or]
        constructor
        · rintro ((ha | ⟨e, he, hte⟩) | ⟨row, hrow, e, he, hte⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨r, Or.inl rfl, e, he, hte⟩
          · exact Or.inr ⟨row, Or.inr hrow, e, he, hte⟩
        · rintro (ha | ⟨row, rfl | hrow, e, he, hte⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨e, he, hte⟩)
          · exact Or.inr ⟨row, hrow, e, he, hte⟩
  rw [hfold_rows] at hbit_true
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit_true
  rcases hbit_true with ⟨row, hrow_mem, e, he_mem, hte⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow_mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_mem
  have hlen_eTT : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).length = c.d := by
    simp [mkEdgeTT]
  have hi_d : i < c.d := hlen_eTT ▸ hi
  have hj_d : j < c.d := by
    have : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi).length = c.d := by
      simp [mkEdgeTT]
    exact this ▸ hj
  have hget_eq : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi)[j]'hj =
      (((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).getD i []).getD j 0) := by
    have hi' : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).getD i [] =
        (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hi', getD_eq_getElem_nat hj]
  rw [hget_eq, mkEdgeTT_testBit hbLen hi_d hj_d hm] at hte
  have hmat := congrFun (congrFun hzero ⟨i, hi_d⟩) ⟨j, hj_d⟩
  simp only [natToAltMat, Matrix.of_apply, Matrix.zero_apply, hte, ↓reduceIte] at hmat
  exact absurd hmat (by decide)

private theorem cert_coord_unique (c : Tier1Cert)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ c.r1) (hm₂ : m₂ < 2 ^ c.r1)
    (heq : natToAltMat c.d (xorList c.basisS m₁ 0) = natToAltMat c.d (xorList c.basisS m₂ 0)) :
    m₁ = m₂ := by
  have h0 : natToAltMat c.d (xorList c.basisS (m₁ ^^^ m₂) 0) = 0 := by
    rw [xorList_xor, natToAltMat_xor, heq]
    ext i j; simp [MulMCFiniteLadder.z2_add_self]
  exact nat_xor_eq_zero_iff.mp (hinj (m₁ ^^^ m₂) (Nat.xor_lt_two_pow hm₁ hm₂) h0)

private theorem cert_altMat_of_rep (c : Tier1Cert)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    {f a : F2Fun c.d} {m : ℕ} (ha : a ∈ affineSubspace c.d)
    (hf : f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a) :
    altMat f = natToAltMat c.d (xorList c.basisS m 0) := by
  rw [hf, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m)]

private theorem cert_rk2Closure_eq_qstar (c : Tier1Cert) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1) :
    rk2Closure (certAmbientSubspace c) = certQstarSpace c := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  apply le_antisymm
  · apply sup_le
    · exact le_sup_left
    · apply Submodule.span_le.mpr
      rintro f ⟨hfA, a, b, ha, hb, rfl⟩
      obtain ⟨m, hm, aff, haff, hrep⟩ := (cert_mem_ambient_iff c hbLen (a * b)).mp hfA
      have halt := cert_altMat_of_rep c hbAlt haff hrep
      have hrk2 : HasAltRankLe 2 (altMat (a * b)) := hasAltRankLe_aff_mul_aff ha hb
      have hbit := congrArg (fun n => n.testBit m) hm4Cov
      have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
          decide_eq_true hm_ltN, Bool.or_eq_true] at hbit
      rcases hbit with hpf | hqs
      · exfalso
        rw [foldl_or_testBit] at hpf
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hpf
        rcases hpf with ⟨q, hq_mem, hq_bit⟩
        have hq_val := List.all_eq_true.mp hm4Valid q hq_mem
        have hpf_z2 := pf4TT_testBit hbLen hq_val hm
        rw [hq_bit, ← halt] at hpf_z2
        simp only [↓reduceIte] at hpf_z2
        have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat (a * b))
          (by rw [← hpf_z2]; decide)
        unfold HasAltRankLe at hrk2; omega
      · rw [spanTT_testBit] at hqs
        rcases hqs with ⟨idx, hidx, rfl⟩
        rw [SetLike.mem_coe, certQstarSpace, mem_quadSpan_iff]
        refine ⟨idx, by simpa [certQstarP] using hidx, aff, haff, ?_⟩
        rw [hrep, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]; rfl
  · apply sup_le
    · exact le_sup_left
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hj' : j.val < c.rk2Basis.length := by rw [← hqlen]; exact j.isLt
      have hpair : (c.rk2Basis[j.val]'hj', (certQstarP c)[j.val]'j.isLt) ∈
          c.rk2Basis.zip (certQstarP c) :=
        List.mem_iff_getElem.mpr ⟨j.val, by simp [hqlen, hj'], by simp⟩
      have hok := List.all_eq_true.mp hokRk2 _ hpair
      rcases hrel : c.rk2Basis[j.val]'hj' with ⟨cj, aj, bj⟩
      rw [hrel] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
      rcases hok with ⟨⟨⟨hcj, haj⟩, hbj⟩, hSj⟩
      have hprod_eq : quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)) =
          linForm (natToVec c.d aj) * linForm (natToVec c.d bj) +
          linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
        rw [hSj, natToAltMat_wedgePacked hd haj hbj, linForm_mul_linForm_eq, add_assoc, f2fun_add_self, add_zero]
      have hq_memA : quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)) ∈ certAmbientSubspace c := by
        rw [cert_mem_ambient_iff c hbLen]
        refine ⟨cj, hcj, 0, Submodule.zero_mem _, ?_⟩
        simp only [add_zero, certQstarP, List.getElem_map, hrel]
      have hprod_memA : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) ∈ certAmbientSubspace c := by
        have : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) =
            quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)) +
            linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
          rw [hprod_eq, add_assoc, f2fun_add_self, add_zero]
        rw [this]
        exact Submodule.add_mem _ hq_memA (Submodule.mem_sup_left (linForm_mem_affineSubspace _))
      dsimp only; rw [SetLike.mem_coe, hprod_eq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨hprod_memA, _, _, linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, rfl⟩))
        (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

private theorem cert_qtrap_iff (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ c.qprimeBasis, m < 2 ^ c.r1)
    (hDualEq : spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) =
      c.qtrapDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1)) :
    ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true) ∧
      (f ∈ certQtrapSpace c ↔ ∀ H ∈ c.qtrapDual, parityNat c.r1 (H &&& m) false = false) ∧
      (f ∈ certQstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true) := by
  intro f m hm hfA halt
  have hqt_map : certQtP c = (c.rk2Basis.map (·.1) ++ c.qprimeBasis).map (fun x => xorList c.basisS x 0) := by
    simp [certQtP, certQstarP, certQprimeP, List.map_append]
  have hqt_lt : ∀ x ∈ c.rk2Basis.map (·.1) ++ c.qprimeBasis, x < 2 ^ c.r1 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hRk2Lt x h1
    · exact hQpLt x h2
  have hqtrap_span : f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true := by
    rw [certQtrapSpace, mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1) ++ c.qprimeBasis).length := by
        simpa [hqt_map] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ c.qprimeBasis) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              rw [hqt_map, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            hqt_map, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := cert_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hqt_lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (cert_mem_ambient_iff c hbLen f).mp hfA
      have halt' := cert_altMat_of_rep c hbAlt ha hrep
      have hm_eq := cert_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [hqt_map] using hidx, a, ha, ?_⟩
      rw [hrep, hqt_map, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  have hqstar_span : f ∈ certQstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true := by
    rw [certQstarSpace, mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1)).length := by simpa [certQstarP] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              simp only [certQstarP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            certQstarP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := cert_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (cert_mem_ambient_iff c hbLen f).mp hfA
      have halt' := cert_altMat_of_rep c hbAlt ha hrep
      have hm_eq := cert_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [certQstarP] using hidx, a, ha, ?_⟩
      rw [hrep, certQstarP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  refine ⟨hqtrap_span, ?_, hqstar_span⟩
  rw [hqtrap_span, hDualEq, foldl_and_testBit]
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  have hall_m : ((1 <<< (1 <<< c.r1)) - 1).testBit m = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hm_ltN
  simp only [hall_m, true_and]
  refine forall_congr' fun H => imp_congr_right fun _ => ?_
  rw [Nat.testBit_xor, hall_m, xorList_bitTTs_testBit hm]
  cases parityNat c.r1 (H &&& m) false <;> decide

private def certKerLam (c : Tier1Cert) (lam : Nat) : Submodule (ZMod 2) (F2Fun c.d) where
  carrier := {f : F2Fun c.d | ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
    f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a ∧
    parityNat c.r1 (lam &&& m) false = false}
  zero_mem' := ⟨0, Nat.two_pow_pos _, 0, Submodule.zero_mem _, by
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero],
    by cases c.r1 <;> simp [parityNat]⟩
  add_mem' := by
    rintro _ _ ⟨m₁, hm₁, a₁, ha₁, rfl, hp₁⟩ ⟨m₂, hm₂, a₂, ha₂, rfl, hp₂⟩
    refine ⟨m₁ ^^^ m₂, Nat.xor_lt_two_pow hm₁ hm₂, a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, ?_, ?_⟩
    · rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]; ring
    · have hz : (if parityNat c.r1 (lam &&& (m₁ ^^^ m₂)) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, natToVec_xor, dotProduct_add,
            ← parityNat_and_eq_dotProduct, ← parityNat_and_eq_dotProduct, hp₁, hp₂]
        simp
      cases hp : parityNat c.r1 (lam &&& (m₁ ^^^ m₂)) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)
  smul_mem' := by
    rintro r _ ⟨m, hm, a, ha, rfl, hp⟩
    rcases z2_eq_zero_or_one r with rfl | rfl
    · refine ⟨0, Nat.two_pow_pos _, 0, Submodule.zero_mem _, ?_, by cases c.r1 <;> simp [parityNat]⟩
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [zero_smul, hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero]
    · exact ⟨m, hm, a, ha, by simp, hp⟩

private theorem certKerLam_props (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    {lam : Nat} (hlam_pos : 0 < lam) (hlam_lt : lam < 2 ^ c.r1)
    (hlam_perp : (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true) :
    certKerLam c lam ≤ certAmbientSubspace c ∧
    certQstarSpace c ≤ certKerLam c lam ∧
    (∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 → f ∈ certAmbientSubspace c →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certKerLam c lam ↔ parityNat c.r1 (lam &&& m) false = false)) ∧
    (∀ g : F2Fun c.d, g ∉ certAmbientSubspace c →
      ¬ certAmbientSubspace c ≤ certKerLam c lam ⊔ Submodule.span (ZMod 2) {g}) := by
  have hleA : certKerLam c lam ≤ certAmbientSubspace c := by
    rintro f ⟨m, hm, a, ha, hrep, _⟩
    exact (cert_mem_ambient_iff c hbLen f).mpr ⟨m, hm, a, ha, hrep⟩
  have hqstar_le : certQstarSpace c ≤ certKerLam c lam := by
    intro f hf
    rw [certQstarSpace, mem_quadSpan_iff] at hf
    rcases hf with ⟨idx, hidx, a, ha, rfl⟩
    let m := xorList (c.rk2Basis.map (·.1)) idx 0
    have hm_lt : m < 2 ^ c.r1 := xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)
    have hpar : parityNat c.r1 (lam &&& m) false = false := by
      have hz : (if parityNat c.r1 (lam &&& m) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
        have hok := List.all_eq_true.mp hlam_perp _ (List.getElem_mem j.isLt)
        simp only [Bool.not_eq_true'] at hok
        rw [hok]; simp
      cases hp : parityNat c.r1 (lam &&& m) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)
    refine ⟨m, hm_lt, a, ha, ?_, hpar⟩
    rw [certQstarP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  refine ⟨hleA, hqstar_le, fun {f m} hm hfA halt => ?_, fun g hgA hle => ?_⟩
  · constructor
    · rintro ⟨m', hm', a', ha', hrep', hp'⟩
      have halt' := cert_altMat_of_rep c hbAlt ha' hrep'
      have heq := cert_coord_unique c hinj hm hm' (halt.symm.trans halt')
      rwa [heq]
    · intro hp
      obtain ⟨m', hm', a', ha', hrep'⟩ := (cert_mem_ambient_iff c hbLen _).mp hfA
      have halt' := cert_altMat_of_rep c hbAlt ha' hrep'
      have heq := cert_coord_unique c hinj hm hm' (halt.symm.trans halt')
      exact ⟨m, hm, a', ha', heq ▸ hrep', hp⟩
  · have hbit_ex : ∃ j < c.r1, lam.testBit j = true := by
      by_contra hnone; push Not at hnone
      have h0 : lam = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]
        by_cases hk : k < c.r1
        · exact Bool.eq_false_iff.mpr (hnone k hk)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlam_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    rcases hbit_ex with ⟨j, hj, hlam_j⟩
    let ej : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS (1 <<< j) 0))
    have hej_lt : 1 <<< j < 2 ^ c.r1 := by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hj
    have hej_A : ej ∈ certAmbientSubspace c :=
      (cert_mem_ambient_iff c hbLen ej).mpr ⟨1 <<< j, hej_lt, 0, Submodule.zero_mem _, by rw [add_zero]⟩
    have hmem := hle hej_A
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨k, hk, s, hs, heq⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨γ, rfl⟩
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · simp only [zero_smul, add_zero] at heq
      rw [heq] at hk
      rcases hk with ⟨m', hm', a', ha', hrep', hp'⟩
      have halt_ej : altMat ej = natToAltMat c.d (xorList c.basisS (1 <<< j) 0) :=
        altMat_quadFunOfAlt (isAltMat_xorList hbAlt _)
      have halt' := cert_altMat_of_rep c hbAlt ha' hrep'
      have hm_eq := cert_coord_unique c hinj hej_lt hm' (halt_ej.symm.trans halt')
      rw [← hm_eq] at hp'
      have hz : (if parityNat c.r1 (lam &&& (1 <<< j)) false then (1 : ZMod 2) else 0) = 1 := by
        rw [parityNat_and_eq_dotProduct, dotProduct, Finset.sum_eq_single ⟨j, hj⟩]
        · simp [natToVec, hlam_j, Nat.shiftLeft_eq]
        · intro i _ hij
          have hne : j ≠ i.val := fun h => hij (Fin.ext h.symm)
          simp [natToVec, Nat.shiftLeft_eq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hp'] at hz; exact absurd hz (by decide)
    · simp only [one_smul] at heq
      have hg_eq : g = ej + k := by
        rw [← heq, add_comm k g, add_assoc, f2fun_add_self, add_zero]
      exact hgA (hg_eq ▸ Submodule.add_mem _ hej_A (hleA hk))

private theorem cert_case1_sealed (c : Tier1Cert) (_hd_pos : 0 < c.d) (_hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (_hm4Valid : c.m4.all (quadValid c.d) = true)
    (_hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hokCase1 : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1
      let allOnes := (1 <<< limR1) - 1; let bitTTs := (List.range c.r1).map (bitTT c.r1)
      let rk2Masks := c.rk2Basis.map (·.1)
      let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
      match c.case1 with
      | .univ lam =>
          0 < lam && lam < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam &&& b) false) &&
          ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)

      | .ch1 _ _ _ => false) = true)
    {u v : F2Fun c.d} (hu : u ∈ rk2Closure (certAmbientSubspace c))
    (hv : v ∈ rk2Closure (certAmbientSubspace c))
    (hgA : u * v ∉ certAmbientSubspace c) (hgP2 : u * v ∈ polySubspace c.d 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun c.d),
      rk2Closure (certAmbientSubspace c) ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (certAmbientSubspace c ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ certAmbientSubspace c ≤ W := by

  let g := u * v
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hqstar_le_A : certQstarSpace c ≤ certAmbientSubspace c := by
    rw [← hRk2Eq]
    apply sup_le
    · exact le_sup_left
    · apply Submodule.span_le.mpr; rintro f ⟨hfA, _⟩; exact hfA
  have huP2 : u ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hu))
  have hvP2 : v ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hv))
  have hg_ab : ∃ a_g b_g : F2Fun c.d, a_g ∈ affineSubspace c.d ∧ b_g ∈ affineSubspace c.d ∧ g = a_g * b_g := by
    rcases quad_prod_rigidity u v huP2 hvP2 hgP2 with h1 | ⟨α, β, cc, hlin⟩
    · exact h1
    · exfalso; apply hgA
      have hmem : α • u + β • v + cc • (1 : F2Fun c.d) ∈ certAmbientSubspace c :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ α (hqstar_le_A (hRk2Eq ▸ hu)))
          (Submodule.smul_mem _ β (hqstar_le_A (hRk2Eq ▸ hv))))
          (Submodule.smul_mem _ cc (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
      exact hlin ▸ hmem
  rcases hg_ab with ⟨a_g, b_g, ha_g, hb_g, hg_eq⟩
  obtain ⟨ca, u_g, rfl⟩ := affineSubspace_eq_const_add_linForm ha_g
  obtain ⟨cb, v_g, rfl⟩ := affineSubspace_eq_const_add_linForm hb_g
  have halt_g : altMat g = wedgeMat u_g v_g := by
    rw [hg_eq]
    have hexp : (constFun ca + linForm u_g) * (constFun cb + linForm v_g) =
        linForm u_g * linForm v_g + (constFun (ca * cb) + ca • linForm v_g + cb • linForm u_g) := by
      funext x; simp [constFun]; ring
    rw [hexp, altMat_add, altMat_linForm_mul_linForm,
        altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))),
        add_zero]
  have hrk_g : HasAltRankLe 2 (altMat g) := halt_g ▸ hasAltRankLe_wedgeMat u_g v_g
  have hcovM6_false : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) → HasAltRankLe 4 (altMat f) →
      (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0).testBit m = false := by
    intro f m hm halt hrk4
    by_contra htrue
    have ht := Bool.eq_true_of_not_eq_false htrue
    rw [foldl_or_testBit] at ht
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at ht
    rcases ht with ⟨q, hq_mem, hq_bit⟩
    have hq_val := List.all_eq_true.mp hm6Valid q hq_mem
    have hpf := pf6TT_testBit hbLen hq_val hm
    rw [hq_bit, ← halt] at hpf; simp only [↓reduceIte] at hpf
    have h6 := six_le_finrank_colSpace_of_pfaff6_ne_zero (altMat_isAltMat f) (by rw [← hpf]; decide)
    unfold HasAltRankLe at hrk4; omega
  have hbuild_W : ∀ (lam : Nat), 0 < lam → lam < 2 ^ c.r1 →
      (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true →
      (∀ (f : F2Fun c.d) (a' b' : F2Fun c.d) (m : ℕ),
        m < 2 ^ c.r1 → f ∈ certAmbientSubspace c →
        a' ∈ affineSubspace c.d → b' ∈ affineSubspace c.d →
        f = a' * b' + g → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
        parityNat c.r1 (lam &&& m) false = false) →
      ∃ W : Submodule (ZMod 2) (F2Fun c.d),
        rk2Closure (certAmbientSubspace c) ⊔ Submodule.span (ZMod 2) {g} ≤ W ∧
        IsMulClosedIn (certAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g}) W ∧
        ¬ certAmbientSubspace c ≤ W := by
    intro lam hlp hlt hperp hkill
    obtain ⟨hleA, hqs_le, hmem_iff, hnot_le_fn⟩ := certKerLam_props c hbLen hbAlt hinj hRk2Lt hlp hlt hperp
    have hnot_le : ¬ certAmbientSubspace c ≤ certKerLam c lam ⊔ Submodule.span (ZMod 2) {g} :=
      hnot_le_fn g hgA
    refine ⟨certKerLam c lam ⊔ Submodule.span (ZMod 2) {g},
      sup_le (le_trans (hRk2Eq ▸ hqs_le) le_sup_left) le_sup_right, ?_, hnot_le⟩
    intro x hx y hy hxyA
    have hW_P2 : certKerLam c lam ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le (le_trans hleA hA_le_P2) (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    have hAg_P2 : certAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le hA_le_P2 (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    rcases quad_prod_rigidity x y (hW_P2 hx) (hW_P2 hy) (hAg_P2 hxyA) with ⟨a', b', ha', hb', hprod⟩ | ⟨α, β, cc, hlin⟩
    · rw [Submodule.mem_sup] at hxyA
      rcases hxyA with ⟨f, hfA, s, hs, hsum⟩
      rw [Submodule.mem_span_singleton] at hs
      rcases hs with ⟨γ, rfl⟩
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at hsum
        have hf_rk2 : f ∈ rk2Closure (certAmbientSubspace c) :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a', b', ha', hb', hsum.trans hprod⟩)
        rw [← hsum]
        exact Submodule.mem_sup_left (hqs_le (hRk2Eq ▸ hf_rk2))
      · simp only [one_smul] at hsum
        have hf_eq : f = a' * b' + g := by
          rw [← hprod, ← hsum, add_assoc, f2fun_add_self, add_zero]
        obtain ⟨m, hm, aff, haff, hrep⟩ := (cert_mem_ambient_iff c hbLen f).mp hfA
        have halt := cert_altMat_of_rep c hbAlt haff hrep
        have hpar := hkill f a' b' m hm hfA ha' hb' hf_eq halt
        have hf_ker : f ∈ certKerLam c lam := (hmem_iff hm hfA halt).mpr hpar
        rw [← hsum]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hf_ker)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton g)))
    · rw [hlin]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hx) (Submodule.smul_mem _ β hy))
        (Submodule.smul_mem _ cc (Submodule.mem_sup_left (hqs_le (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))))
  cases hc1 : c.case1 with
  | univ lam =>
      rw [hc1] at hokCase1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokCase1
      rcases hokCase1 with ⟨⟨⟨hlp, hlt⟩, hperp⟩, hcov⟩
      refine hbuild_W lam hlp hlt hperp fun f a' b' m hm _ ha' hb' hf_eq halt => ?_
      have hrk4 : HasAltRankLe 4 (altMat f) := by
        rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
      have h6f := hcovM6_false hm halt hrk4
      have hbit := congrArg (fun n => n.testBit m) hcov
      have hm_ltN : m < 2 ^ c.r1 := hm
      rw [Nat.testBit_or, h6f, Bool.false_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          decide_eq_true hm_ltN, xorList_bitTTs_testBit hm] at hbit
      cases hp : parityNat c.r1 (lam &&& m) false
      · rfl
      · rw [hp] at hbit; simp at hbit

  | ch1 _ _ _ =>
      rw [hc1] at hokCase1; simp at hokCase1

private theorem certQtrapSpace_le_ambient (c : Tier1Cert) :
    certQtrapSpace c ≤ certAmbientSubspace c := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  dsimp only; rw [SetLike.mem_coe]
  have hqt_map : certQtP c = (c.rk2Basis.map (·.1) ++ c.qprimeBasis).map (fun x => xorList c.basisS x 0) := by
    simp [certQtP, certQstarP, certQprimeP, List.map_append]
  have hmem : (certQtP c)[j.val]'j.isLt ∈
      (c.rk2Basis.map (·.1) ++ c.qprimeBasis).map (fun x => xorList c.basisS x 0) :=
    hqt_map ▸ List.getElem_mem j.isLt
  rw [List.mem_map] at hmem
  rcases hmem with ⟨m, _, hm_eq⟩
  rw [← hm_eq]
  exact Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS m)

private theorem cert_typeF_sealed (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hqtrapDualIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ ∀ H ∈ c.qtrapDual, parityNat c.r1 (H &&& m) false = false))
    (hQuadsF : c.quadsF.all (quadOrdered c.d) = true)
    (hTF : checkTFLoop c.qtrapDual
      ((spanVecs ((certQtP c).map fun Ss => c.quadsF.map fun q =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0)
        [c.quadsF.map (fun _ => 0)]).tail!) c.typeFWits = true)
    {x₀ y₀ f g : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ certQtrapSpace c) (hy₀ : y₀ ∈ certQtrapSpace c)
    (hfA : f ∈ certAmbientSubspace c) (hgNotP2 : g ∉ polySubspace c.d 2)
    (heq : (x₀ + g) * y₀ = f + γ • g) :
    f ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  let h : F2Fun c.d := f + γ • x₀
  let z : F2Fun c.d := y₀ + (1 + γ) • (1 : F2Fun c.d)
  have hhA : h ∈ certAmbientSubspace c :=
    Submodule.add_mem _ hfA (Submodule.smul_mem _ γ (certQtrapSpace_le_ambient c hx₀))
  have hzT : z ∈ certQtrapSpace c :=
    Submodule.add_mem _ hy₀ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
  have hprod0 : h * z = 0 := by
    funext p
    have hp := congrFun heq p
    simp only [h, z, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at hp ⊢
    rcases z2_eq_zero_or_one γ with rfl | rfl <;> rcases z2_eq_zero_or_one (y₀ p) with hy | hy
    · rw [hy, mul_zero, zero_mul, add_zero] at hp; rw [← hp, hy, zero_mul, add_zero, zero_mul]
    · rw [hy, add_zero, mul_one, MulMCFiniteLadder.z2_add_self, mul_zero]
    · rw [hy, MulMCFiniteLadder.z2_add_self, zero_mul, add_zero, mul_zero]
    · rw [hy, mul_one, one_mul] at hp
      have hfx : f p + x₀ p = 0 := by
        calc f p + x₀ p = f p + x₀ p + (g p + g p) := by rw [MulMCFiniteLadder.z2_add_self, add_zero]
          _ = (f p + g p) + (x₀ p + g p) := by ring
          _ = (x₀ p + g p) + (x₀ p + g p) := by rw [← hp]
          _ = 0 := MulMCFiniteLadder.z2_add_self _
      rw [one_mul, hfx, zero_mul]
  have hz_ne0 : z ≠ 0 := by
    intro hz0
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · have hy1 : y₀ = 1 := by
        have := congrArg (· + (1 : F2Fun c.d)) hz0
        simpa [z, add_assoc, f2fun_add_self] using this
      rw [hy1, mul_one, zero_smul, add_zero] at heq
      have hg_eq : g = f + x₀ := by
        rw [← heq, add_comm x₀ g, add_assoc, f2fun_add_self, add_zero]
      exact hgNotP2 (hg_eq ▸ hA_le_P2 (Submodule.add_mem _ hfA (certQtrapSpace_le_ambient c hx₀)))
    · have hy0 : y₀ = 0 := by simpa [z, MulMCFiniteLadder.z2_add_self] using hz0
      rw [hy0, mul_zero, one_smul] at heq
      have hg_eq : g = f := by
        have := congrArg (· + f) heq
        simpa [add_comm f g, add_assoc, f2fun_add_self] using this.symm
      exact hgNotP2 (hg_eq ▸ hA_le_P2 hfA)
  suffices hhT : h ∈ certQtrapSpace c by
    have hf_eq : f = h + γ • x₀ := by simp only [h, add_assoc, f2fun_add_self, add_zero]
    exact hf_eq ▸ Submodule.add_mem _ hhT (Submodule.smul_mem _ γ hx₀)
  by_cases hz1 : z = 1
  · rw [hz1, mul_one] at hprod0; rw [hprod0]; exact Submodule.zero_mem _
  · by_cases hzAff : z ∈ affineSubspace c.d
    · obtain ⟨a, ha, hmul⟩ := eq_mul_of_mul_eq_zero_quad (hA_le_P2 hhA) hzAff hz_ne0 hz1 hprod0
      have hh_rk2 : h ∈ rk2Closure (certAmbientSubspace c) :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨hhA, z + 1, a,
          Submodule.add_mem _ hzAff (one_mem_affineSubspace c.d), ha, hmul⟩)
      exact hQstarLe (hRk2Eq ▸ hh_rk2)
    · rw [certQtrapSpace, mem_quadSpan_iff] at hzT
      rcases hzT with ⟨iz, hiz, az, haz, hz_rep⟩
      have hiz_pos : 0 < iz := by
        by_contra h0; have hiz0 : iz = 0 := by omega
        subst hiz0
        have hx0 : xorList (certQtP c) 0 0 = 0 := by cases certQtP c <;> rfl
        rw [hx0, natToAltMat_zero, quadFunOfAlt_zero, zero_add] at hz_rep
        exact hzAff (hz_rep ▸ haz)
      obtain ⟨m, hm, ah, hah, hh_rep⟩ := (cert_mem_ambient_iff c hbLen h).mp hhA
      have halt_h := cert_altMat_of_rep c hbAlt hah hh_rep
      rw [hqtrapDualIff hm hhA halt_h]
      let tFBasis : List (List Nat) := (certQtP c).map fun Ss => c.quadsF.map fun q =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0
      let zeroRowF := c.quadsF.map (fun _ => 0)
      have hsp := spanVecs_spec c.quadsF.length tFBasis (fun r hr => by
        simp only [tFBasis, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp)
        0 [zeroRowF] rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [zeroRowF])
      have hne_nil : spanVecs tFBasis [zeroRowF] ≠ [] := by
        intro hnil; have hlen := hsp.1; rw [hnil, List.length_nil] at hlen
        have := Nat.two_pow_pos (0 + tFBasis.length); omega
      obtain ⟨r0, tailF, hsp_cons⟩ := List.exists_cons_of_ne_nil hne_nil
      have htail_eq : (spanVecs tFBasis [zeroRowF]).tail! = tailF := by rw [hsp_cons]; rfl
      have hiz_t : iz - 1 < tailF.length := by
        have hlen := hsp.1
        rw [hsp_cons, List.length_cons, zero_add] at hlen
        have htlen : tFBasis.length = (certQtP c).length := by simp [tFBasis]
        rw [htlen] at hlen; omega
      have hrow_eq : tailF[iz - 1]'hiz_t = (spanVecs tFBasis [zeroRowF]).getD iz [] := by
        rw [hsp_cons, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : iz ≠ 0)
        simp [hk]
      have haz1 : az ∈ polySubspace c.d 1 := polySubspace_one_eq_affineSubspace c.d ▸ haz
      have hah1 : ah ∈ polySubspace c.d 1 := polySubspace_one_eq_affineSubspace c.d ▸ hah
      have hrow_ann : ∀ (qIdx : ℕ) (hqIdx : qIdx < (tailF[iz - 1]'hiz_t).length),
          dotProduct (natToVec c.r1 ((tailF[iz - 1]'hiz_t)[qIdx]'hqIdx)) (natToVec c.r1 m) = 0 := by
        intro qIdx hqIdx
        have hrow_len : (tailF[iz - 1]'hiz_t).length = c.quadsF.length := by
          have hmem : tailF[iz - 1]'hiz_t ∈ spanVecs tFBasis [zeroRowF] := by
            rw [hsp_cons]; exact List.mem_cons_of_mem _ (List.getElem_mem hiz_t)
          exact hsp.2.1 _ hmem
        have hq_lt : qIdx < c.quadsF.length := hrow_len ▸ hqIdx
        let q := c.quadsF[qIdx]'hq_lt
        have hq_ord := List.all_eq_true.mp hQuadsF q (List.getElem_mem hq_lt)
        simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hq_ord
        rcases hq_ord with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
        set a : Fin c.d := ⟨q &&& 15, by omega⟩
        set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
        set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
        set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
        have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
          have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
          have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
          have h3 : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
          have h4 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
          have h5 : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
          have h6 : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
          simp [h1, h2, h3, h4, h5, h6]
        have hval_eq : (tailF[iz - 1]'hiz_t)[qIdx]'hqIdx =
            deg4RowBitmask (xorList (certQtP c) iz 0) a.val b.val cc.val e.val c.basisS 1 0 := by
          rw [← getD_eq_getElem_nat hqIdx, hrow_eq,
              hsp.2.2 iz (by simp [tFBasis]; exact hiz) qIdx hq_lt]
          simp only [Nat.pow_zero, Nat.mod_one, List.getD_cons_zero, Nat.shiftRight_zero]
          have hz0 : zeroRowF.getD qIdx 0 = 0 := by
            rw [getD_eq_getElem_nat (by simp [zeroRowF]; exact hq_lt)]; simp [zeroRowF]
          rw [hz0, Nat.zero_xor]
          have hmap_eq : tFBasis.map (·.getD qIdx 0) =
              (certQtP c).map (fun Ss => deg4RowBitmask Ss a.val b.val cc.val e.val c.basisS 1 0) := by
            simp only [tFBasis, List.map_map]
            refine List.map_congr_left fun Ss _ => ?_
            simp only [Function.comp_apply]
            rw [getD_eq_getElem_nat (by simp; exact hq_lt), List.getElem_map]
          rw [hmap_eq, deg4RowBitmask_xorList]
        rw [hval_eq, ← hbLen, deg4RowBitmask_dotProduct, deg4Packed_z2 (a := a) (b := b) (c := cc) (e := e) hab hbc hce]
        have hzero4 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (h * z) = 0 := by
          rw [hprod0, map_zero]
        rw [hh_rep, hz_rep, add_mul, mul_add, mul_add, map_add, map_add, map_add] at hzero4
        have h1 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) * az) = 0 :=
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
            (polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) haz1 (by omega : 2 + 1 ≤ 3))
        have h2 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
            (ah * quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) iz 0))) = 0 :=
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
            (polySubspace_mul_mem_of_le hah1 (quadFunOfAlt_mem_polySubspace _) (by omega : 1 + 2 ≤ 3))
        have h3 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (ah * az) = 0 :=
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
            (polySubspace_mul_mem_of_le hah1 haz1 (by omega : 1 + 1 ≤ 3))
        rw [h1, h2, h3, add_zero, add_zero, add_zero] at hzero4
        exact hzero4
      intro H hH
      have hTF' : checkTFLoop c.qtrapDual tailF c.typeFWits = true := htail_eq ▸ hTF
      obtain ⟨w, hw⟩ := checkTFLoop_sound c.qtrapDual tailF c.typeFWits hTF' (iz - 1) hiz_t H hH
      have hz : (if parityNat c.r1 (H &&& m) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, ← hw, natToVec_xorList, sum_dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_dotProduct, hrow_ann j.val j.isLt, smul_zero]
      cases hp : parityNat c.r1 (H &&& m) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)

private theorem mem_mkK0Basis_iff (d : ℕ) :
    ∀ (rks : List (Nat × Nat × Nat)) (sh x : Nat),
      x ∈ mkK0Basis d rks sh ↔
      ∃ j : Fin rks.length,
        x = (rks[j.val]'j.isLt).2.1 <<< (sh + j.val * d) ∨
        x = (rks[j.val]'j.isLt).2.2 <<< (sh + j.val * d)
  | [], sh, x => by simp [mkK0Basis]
  | (c0, a0, b0) :: rest, sh, x => by
      simp only [mkK0Basis, List.mem_cons, mem_mkK0Basis_iff d rest (sh + d) x]
      constructor
      · rintro (rfl | rfl | ⟨j, hj⟩)
        · exact ⟨⟨0, by simp⟩, Or.inl (by simp)⟩
        · exact ⟨⟨0, by simp⟩, Or.inr (by simp)⟩
        · refine ⟨⟨j.val + 1, by simp [j.isLt]⟩, ?_⟩
          have hexp : sh + d + j.val * d = sh + (j.val + 1) * d := by rw [Nat.add_mul, one_mul]; omega
          simpa [hexp] using hj
      · rintro ⟨j, hj⟩
        cases h : j.val with
        | zero =>
            simp only [h, zero_mul, add_zero, List.getElem_cons_zero] at hj
            rcases hj with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        | succ j' =>
            have hj' : j' < rest.length := by have := j.isLt; simp [h] at this; omega
            have hexp : sh + (j' + 1) * d = sh + d + j' * d := by rw [Nat.add_mul, one_mul]; omega
            simp only [h, List.getElem_cons_succ, hexp] at hj
            exact Or.inr (Or.inr ⟨⟨j', hj'⟩, hj⟩)

private theorem unflattenVec_natToVec_shift {m d a : ℕ} (ha : a < 2 ^ d) (j₀ j : Fin m) :
    unflattenVec (m := m) (d := d) (natToVec (m * d) (a <<< (j₀.val * d))) j =
    if j = j₀ then natToVec d a else 0 := by
  funext i
  simp only [unflattenVec, natToVec, Nat.testBit_shiftLeft]
  by_cases hj : j = j₀
  · subst hj
    have hle : j.val * d ≤ j.val * d + i.val := by omega
    simp [hle, natToVec]
  · simp only [hj, ↓reduceIte, Pi.zero_apply]
    have hfalse : (decide (j₀.val * d ≤ j.val * d + i.val) && a.testBit (j.val * d + i.val - j₀.val * d)) = false := by
      by_cases hlt : j.val < j₀.val
      · have h1 : j.val * d + i.val < j₀.val * d := by
          have : (j.val + 1) * d ≤ j₀.val * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [decide_eq_false (by omega)]; rfl
      · have hgt : j₀.val < j.val := by
          by_contra hle; exact hj (Fin.ext (by omega))
        have h1 : d ≤ j.val * d + i.val - j₀.val * d := by
          have : (j₀.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) h1)), Bool.and_false]
    simp [hfalse]

private theorem cert_ker0_sound (c : Tier1Cert) (hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true)
    (hTri : c.triples3.all (tripleOrdered c.d) = true)
    (hokKer0 : (let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
      let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
      let k0Basis := if c.hasCommon then
          match c.rk2Basis with
          | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
          | _ => k0BasisBase
        else k0BasisBase
      checkRrefDual (c.rk2Basis.length * c.d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
      c.ker0Dual.length == c.ker0Wits.length &&
      (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E) = true)
    (hokAllLps : (let allLpsBST := NatBST.ofList c.allLps
      c.allLps.all (fun lp => 0 < lp && lp < (1 <<< c.d)) &&
      c.rk2Basis.all (fun (_, aj, bj) =>
        (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
        ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
      (!c.hasCommon || match c.rk2Basis with
        | (_, a0, b0) :: (_, _, b1) :: _ =>
            (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
        | _ => false)) = true)
    (M : Fin c.rk2Basis.length → (Fin c.d → ZMod 2))
    (hP2 : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ polySubspace c.d 2) :
    (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ certQtrapSpace c ∧
    ∀ j : Fin c.rk2Basis.length, M j = 0 ∨ vecToNat (M j) ∈ c.allLps := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hrk2_lt : ∀ j : Fin c.rk2Basis.length,
      (c.rk2Basis[j.val]'j.isLt).2.1 < 2 ^ c.d ∧ (c.rk2Basis[j.val]'j.isLt).2.2 < 2 ^ c.d := by
    intro j
    have hpair : (c.rk2Basis[j.val]'j.isLt, (certQstarP c)[j.val]'(by rw [hqlen]; exact j.isLt)) ∈
        c.rk2Basis.zip (certQstarP c) :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hqlen, j.isLt], by simp⟩
    have hok := List.all_eq_true.mp hokRk2 _ hpair
    rcases hrel : c.rk2Basis[j.val]'j.isLt with ⟨cj, aj, bj⟩
    rw [hrel] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    exact ⟨hok.1.1.2, hok.1.2⟩
  dsimp only at hokKer0 hokAllLps
  simp only [Bool.and_eq_true, beq_iff_eq] at hokKer0 hokAllLps
  rcases hokKer0 with ⟨⟨hRref, hDualLen⟩, hDualWits⟩
  rcases hokAllLps with ⟨⟨_, hRk2Lps⟩, hComLps⟩
  let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
  let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
  let k0Basis := if c.hasCommon then
      match c.rk2Basis with
      | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
      | _ => k0BasisBase
    else k0BasisBase
  have hrow_ann : ∀ r ∈ ker0Rows, dotProduct (natToVec (c.rk2Basis.length * c.d) r) (flattenVec hd_pos M) = 0 := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨tri, htri_mem, rfl⟩
    have htri := List.all_eq_true.mp hTri tri htri_mem
    have htri' := htri
    simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri'
    rcases htri' with ⟨⟨hab, hbc⟩, hcd⟩
    set a : Fin c.d := ⟨tri &&& 15, by omega⟩
    set b : Fin c.d := ⟨(tri >>> 4) &&& 15, by omega⟩
    set cc : Fin c.d := ⟨(tri >>> 8) &&& 15, by omega⟩
    have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
      have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
      have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
      have h3 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
      simp [h1, h2, h3]
    have hdot := packKer0Row_dotProduct (d := c.d) (tri := tri) hd_pos htri (certQstarP c)
      (fun j => M (finCongr hqlen j))
    have hcast : dotProduct (natToVec (c.rk2Basis.length * c.d) (packKer0Row c.d tri (certQstarP c) 0 0))
        (flattenVec hd_pos M) =
        dotProduct (natToVec ((certQstarP c).length * c.d) (packKer0Row c.d tri (certQstarP c) 0 0))
          (flattenVec hd_pos (fun j => M (finCongr hqlen j))) := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp (finCongr (by rw [hqlen] : (certQstarP c).length * c.d = c.rk2Basis.length * c.d))]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp [natToVec, flattenVec]
    rw [hcast, hdot, ← Equiv.sum_comp (finCongr hqlen).symm]
    have hzero3 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
        (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hP2
    rw [map_sum] at hzero3
    rw [← hzero3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [finCongr_symm_apply]
    rw [d3RowPacked_dotProduct htri, certQTilde_j_eq c j, add_mul, map_add]
    have hll : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
        (linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by simp [certQstarDiags]))) * linForm (M j)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2))
    rw [hll, add_zero]; rfl
  have hAnnDual : ∀ E ∈ c.ker0Dual, dotProduct (natToVec (c.rk2Basis.length * c.d) E) (flattenVec hd_pos M) = 0 := by
    intro E hE
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hE
    have hpair : (c.ker0Dual[idx], c.ker0Wits[idx]'(by omega)) ∈ c.ker0Dual.zip c.ker0Wits :=
      List.mem_iff_getElem.mpr ⟨idx, by simp [← hDualLen, hidx], by simp⟩
    have heq := beq_iff_eq.mp (List.all_eq_true.mp hDualWits _ hpair)
    dsimp only at heq
    rw [← heq, natToVec_xorList, sum_dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_dotProduct, hrow_ann _ (List.getElem_mem k.isLt), smul_zero]
  have hmem_k0 : flattenVec hd_pos M ∈
      Submodule.span (ZMod 2) (Set.range fun idx : Fin k0Basis.length =>
        natToVec (c.rk2Basis.length * c.d) (k0Basis[idx.val]'idx.isLt)) :=
    checkRrefDual_sound hRref hAnnDual
  let sliceSpace : Fin c.rk2Basis.length → Submodule (ZMod 2) (Fin c.d → ZMod 2) := fun j =>
    if c.hasCommon = true ∧ j.val < 2 then
      match c.rk2Basis with
      | (_, a0, b0) :: (_, _, b1) :: _ =>
          Submodule.span (ZMod 2) (Set.range fun k : Fin 3 => natToVec c.d ([a0, b0, b1][k.val]'k.isLt))
      | _ => ⊥
    else
      Submodule.span (ZMod 2) (Set.range fun k : Fin 2 =>
        natToVec c.d ([(c.rk2Basis[j.val]'j.isLt).2.1, (c.rk2Basis[j.val]'j.isLt).2.2][k.val]'k.isLt))
  have hslice_base : ∀ (j₀ : Fin c.rk2Basis.length) (x : Nat),
      (x = (c.rk2Basis[j₀.val]'j₀.isLt).2.1 ∨ x = (c.rk2Basis[j₀.val]'j₀.isLt).2.2) →
      natToVec c.d x ∈ sliceSpace j₀ := by
    intro j₀ x hx
    dsimp only [sliceSpace]
    split_ifs with hcj
    · rcases hcj with ⟨hcom, hj2⟩
      rw [hcom] at hokCommon; simp only [Bool.not_true, Bool.false_or] at hokCommon
      match hrk : c.rk2Basis with
      | (_, a0, b0) :: (_, a1, b1) :: rest =>
          rw [hrk] at hokCommon
          have ha_eq : a0 = a1 := beq_iff_eq.mp hokCommon
          have h01 : j₀.val = 0 ∨ j₀.val = 1 := by omega
          rcases h01 with h0 | h1
          · simp only [hrk, h0, List.getElem_cons_zero] at hx
            rcases hx with rfl | rfl
            · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
            · exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
          · simp only [hrk, h1, List.getElem_cons_succ, List.getElem_cons_zero] at hx
            rcases hx with rfl | rfl
            · rw [← ha_eq]; exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
            · exact Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩
      | [] => rw [hrk] at hokCommon; simp at hokCommon
      | [_] => rw [hrk] at hokCommon; simp at hokCommon
    · rcases hx with rfl | rfl
      · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
  have hind : ∀ v ∈ Submodule.span (ZMod 2) (Set.range fun idx : Fin k0Basis.length =>
        natToVec (c.rk2Basis.length * c.d) (k0Basis[idx.val]'idx.isLt)),
      (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec v j)) ∈ certQtrapSpace c ∧
      ∀ j : Fin c.rk2Basis.length, unflattenVec v j ∈ sliceSpace j := by
    intro v hv
    refine Submodule.span_induction
      (p := fun w _ =>
        (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w j)) ∈ certQtrapSpace c ∧
        ∀ j : Fin c.rk2Basis.length, unflattenVec w j ∈ sliceSpace j) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx, rfl⟩
      have hmem_k : k0Basis[idx.val]'idx.isLt ∈ k0Basis := List.getElem_mem idx.isLt
      have hbase_ok : ∀ b ∈ k0BasisBase,
          (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
            linForm (unflattenVec (natToVec (c.rk2Basis.length * c.d) b) j)) ∈ certQtrapSpace c ∧
          ∀ j : Fin c.rk2Basis.length, unflattenVec (natToVec (c.rk2Basis.length * c.d) b) j ∈ sliceSpace j := by
        intro b hb
        rw [mem_mkK0Basis_iff] at hb
        rcases hb with ⟨j₀, rfl | rfl⟩
        · have hxlt : (c.rk2Basis[j₀.val]'j₀.isLt).2.1 < 2 ^ c.d := (hrk2_lt j₀).1
          have hunf : ∀ j, unflattenVec (natToVec (c.rk2Basis.length * c.d)
              ((c.rk2Basis[j₀.val]'j₀.isLt).2.1 <<< (0 + j₀.val * c.d))) j =
              if j = j₀ then natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.1 else 0 := fun j => by
            simpa only [zero_add] using unflattenVec_natToVec_shift (m := c.rk2Basis.length) hxlt j₀ j
          constructor
          · simp_rw [hunf]
            rw [Finset.sum_eq_single j₀]
            · simp only [↓reduceIte]
              rw [certQTilde_two_pow_rk2 c hd hokRk2 j₀]
              have hsq : (linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.1) *
                  linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.2)) *
                  linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.1) =
                  certQTilde c (1 <<< j₀.val) := by
                rw [certQTilde_two_pow_rk2 c hd hokRk2 j₀, mul_right_comm, f2fun_mul_self]
              rw [hsq]; exact certQTilde_mem_qtrap c _
            · intro j _ hjj; simp [hjj, linForm_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro j; rw [hunf j]; split_ifs with hj
            · subst hj; exact hslice_base j _ (Or.inl rfl)
            · exact Submodule.zero_mem _
        · have hxlt : (c.rk2Basis[j₀.val]'j₀.isLt).2.2 < 2 ^ c.d := (hrk2_lt j₀).2
          have hunf : ∀ j, unflattenVec (natToVec (c.rk2Basis.length * c.d)
              ((c.rk2Basis[j₀.val]'j₀.isLt).2.2 <<< (0 + j₀.val * c.d))) j =
              if j = j₀ then natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.2 else 0 := fun j => by
            simpa only [zero_add] using unflattenVec_natToVec_shift (m := c.rk2Basis.length) hxlt j₀ j
          constructor
          · simp_rw [hunf]
            rw [Finset.sum_eq_single j₀]
            · simp only [↓reduceIte]
              have hsq : certQTilde c (1 <<< j₀.val) *
                  linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.2) =
                  certQTilde c (1 <<< j₀.val) := by
                rw [certQTilde_two_pow_rk2 c hd hokRk2 j₀, mul_assoc, f2fun_mul_self]
              rw [hsq]; exact certQTilde_mem_qtrap c _
            · intro j _ hjj; simp [hjj, linForm_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro j; rw [hunf j]; split_ifs with hj
            · subst hj; exact hslice_base j _ (Or.inr rfl)
            · exact Submodule.zero_mem _
      by_cases hcom : c.hasCommon = true
      · rw [hcom] at hokCommon; simp only [Bool.not_true, Bool.false_or] at hokCommon
        have hrk_ex : ∃ c0 a0 b0 c1 a1 b1 rest, c.rk2Basis = (c0, a0, b0) :: (c1, a1, b1) :: rest := by
          cases hrk : c.rk2Basis with
          | nil => rw [hrk] at hokCommon; simp at hokCommon
          | cons x xs =>
              cases xs with
              | nil => rw [hrk] at hokCommon; simp at hokCommon
              | cons y rest => exact ⟨x.1, x.2.1, x.2.2, y.1, y.2.1, y.2.2, rest, rfl⟩
        rcases hrk_ex with ⟨c0, a0, b0, c1, a1, b1, rest, hrk⟩
        have hk0_eq : k0Basis = k0BasisBase ++ [b1 ||| (b0 <<< c.d)] := by
          simp only [k0Basis, hcom, ↓reduceIte, hrk]
        have hmem_k' : k0Basis[idx.val]'idx.isLt ∈ k0BasisBase ++ [b1 ||| (b0 <<< c.d)] := hk0_eq ▸ hmem_k
        rw [List.mem_append, List.mem_singleton] at hmem_k'
        rcases hmem_k' with hmem_b | hmem_e
        · exact hbase_ok _ hmem_b
        · dsimp only
          rw [hmem_e]
          rw [hrk] at hokCommon
          have ha_eq : a0 = a1 := beq_iff_eq.mp hokCommon
          have hlen2 : 2 ≤ c.rk2Basis.length := by simp [hrk]
          have hb0_lt : b0 < 2 ^ c.d := by
            have := (hrk2_lt ⟨0, by omega⟩).2; simpa [hrk] using this
          have hb1_lt : b1 < 2 ^ c.d := by
            have := (hrk2_lt ⟨1, by omega⟩).2; simpa [hrk] using this
          have hor_eq : b1 ||| (b0 <<< c.d) = (b1 <<< (0 * c.d)) ^^^ (b0 <<< (1 * c.d)) := by
            apply Nat.eq_of_testBit_eq; intro k
            simp only [Nat.testBit_or, Nat.testBit_xor, zero_mul, Nat.shiftLeft_zero, one_mul, Nat.testBit_shiftLeft]
            by_cases hkd : k < c.d
            · rw [decide_eq_false (by omega)]; simp
            · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              simp
          have hunf : ∀ j : Fin c.rk2Basis.length,
              unflattenVec (natToVec (c.rk2Basis.length * c.d) (b1 ||| (b0 <<< c.d))) j =
              (if j = ⟨0, by omega⟩ then natToVec c.d b1 else 0) +
              (if j = ⟨1, by omega⟩ then natToVec c.d b0 else 0) := fun j => by
            rw [hor_eq, natToVec_xor]
            change unflattenVec (natToVec (c.rk2Basis.length * c.d) (b1 <<< (0 * c.d))) j +
                   unflattenVec (natToVec (c.rk2Basis.length * c.d) (b0 <<< (1 * c.d))) j = _
            rw [unflattenVec_natToVec_shift (m := c.rk2Basis.length) hb1_lt ⟨0, by omega⟩ j,
                unflattenVec_natToVec_shift (m := c.rk2Basis.length) hb0_lt ⟨1, by omega⟩ j]
          constructor
          · simp_rw [hunf, linForm_add, mul_add, Finset.sum_add_distrib]
            have h0 : (∑ j : Fin c.rk2Basis.length,
                certQTilde c (1 <<< j.val) * linForm (if j = ⟨0, by omega⟩ then natToVec c.d b1 else 0)) =
                certQTilde c (1 <<< 0) * linForm (natToVec c.d b1) := by
              rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp
              · intro j _ hne; simp [hne, linForm_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h1 : (∑ j : Fin c.rk2Basis.length,
                certQTilde c (1 <<< j.val) * linForm (if j = ⟨1, by omega⟩ then natToVec c.d b0 else 0)) =
                certQTilde c (1 <<< 1) * linForm (natToVec c.d b0) := by
              rw [Finset.sum_eq_single ⟨1, by omega⟩]
              · simp
              · intro j _ hne; simp [hne, linForm_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h0, h1, certQTilde_two_pow_rk2 c hd hokRk2 ⟨0, by omega⟩,
                certQTilde_two_pow_rk2 c hd hokRk2 ⟨1, by omega⟩]
            have heq0 : (c.rk2Basis[0]'(by omega)).2.1 = a0 ∧ (c.rk2Basis[0]'(by omega)).2.2 = b0 := by simp [hrk]
            have heq1 : (c.rk2Basis[1]'(by omega)).2.1 = a0 ∧ (c.rk2Basis[1]'(by omega)).2.2 = b1 := by simp [hrk, ha_eq]
            rw [heq0.1, heq0.2, heq1.1, heq1.2]
            have hzero : linForm (natToVec c.d a0) * linForm (natToVec c.d b0) * linForm (natToVec c.d b1) +
                linForm (natToVec c.d a0) * linForm (natToVec c.d b1) * linForm (natToVec c.d b0) = 0 := by
              have : linForm (natToVec c.d a0) * linForm (natToVec c.d b1) * linForm (natToVec c.d b0) =
                  linForm (natToVec c.d a0) * linForm (natToVec c.d b0) * linForm (natToVec c.d b1) := by ring
              rw [this, f2fun_add_self]
            rw [hzero]; exact Submodule.zero_mem _
          · intro j; rw [hunf j]
            by_cases hj0 : j = ⟨0, by omega⟩
            · subst hj0
              have hne : (⟨0, by omega⟩ : Fin c.rk2Basis.length) ≠ ⟨1, by omega⟩ := by intro h; simp at h
              simp only [↓reduceIte, hne, add_zero, sliceSpace, hcom, true_and, hrk]
              exact Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩
            · by_cases hj1 : j = ⟨1, by omega⟩
              · subst hj1
                simp only [hj0, ↓reduceIte, zero_add, sliceSpace, hcom, true_and, hrk]
                exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
              · simp only [hj0, hj1, ↓reduceIte, add_zero]; exact Submodule.zero_mem _
      · have hcom_f : c.hasCommon = false := Bool.eq_false_iff.mpr hcom
        have hk0_eq : k0Basis = k0BasisBase := by simp [k0Basis, hcom_f]
        exact hbase_ok _ (hk0_eq ▸ hmem_k)
    · refine ⟨?_, fun j => Submodule.zero_mem _⟩
      have h0 : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
          linForm (unflattenVec (0 : Fin (c.rk2Basis.length * c.d) → ZMod 2) j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : unflattenVec (0 : Fin (c.rk2Basis.length * c.d) → ZMod 2) j = 0 := rfl
          rw [this, linForm_zero, mul_zero]
      rw [h0]; exact Submodule.zero_mem _
    · rintro w₁ w₂ _ _ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      have hunf_add : ∀ j, unflattenVec (w₁ + w₂) j = unflattenVec w₁ j + unflattenVec w₂ j := fun j => rfl
      refine ⟨?_, fun j => by rw [hunf_add]; exact Submodule.add_mem _ (h1b j) (h2b j)⟩
      have hsum_add : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec (w₁ + w₂) j)) =
          (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w₁ j)) +
          (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w₂ j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hunf_add, linForm_add, mul_add]
      rw [hsum_add]; exact Submodule.add_mem _ h1a h2a
    · rintro r w _ ⟨ha, hb⟩
      have hunf_smul : ∀ j, unflattenVec (r • w) j = r • unflattenVec w j := fun j => rfl
      refine ⟨?_, fun j => by rw [hunf_smul]; exact Submodule.smul_mem _ r (hb j)⟩
      have hsum_smul : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec (r • w) j)) =
          r • (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w j)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hunf_smul, linForm_smul, mul_smul_comm]
      rw [hsum_smul]; exact Submodule.smul_mem _ r ha
  obtain ⟨hsum_qt, hslice⟩ := hind _ hmem_k0
  rw [unflattenVec_flattenVec] at hsum_qt
  refine ⟨hsum_qt, fun j => ?_⟩
  have hmj : M j ∈ sliceSpace j := by simpa [unflattenVec_flattenVec] using hslice j
  by_cases h0 : M j = 0
  · exact Or.inl h0
  · right
    have hvne : vecToNat (M j) ≠ 0 := fun hv0 => h0 (by rw [← natToVec_vecToNat (M j), hv0, natToVec_zero])
    dsimp only [sliceSpace] at hmj
    split_ifs at hmj with hcj
    · rcases hcj with ⟨hcom, hj2⟩
      rw [hcom] at hComLps; simp only [Bool.not_true, Bool.false_or] at hComLps
      match hrk : c.rk2Basis with
      | (_, a0, b0) :: (_, a1, b1) :: rest =>
          rw [hrk] at hmj hComLps
          have hlen2 : 2 ≤ c.rk2Basis.length := by simp [hrk]
          have ha0_lt : a0 < 2 ^ c.d := by have := (hrk2_lt ⟨0, by omega⟩).1; simpa [hrk] using this
          have hb0_lt : b0 < 2 ^ c.d := by have := (hrk2_lt ⟨0, by omega⟩).2; simpa [hrk] using this
          have hb1_lt : b1 < 2 ^ c.d := by have := (hrk2_lt ⟨1, by omega⟩).2; simpa [hrk] using this
          have hlt3 : ∀ b ∈ [a0, b0, b1], b < 2 ^ c.d := by
            intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> assumption
          have hmem_sp := mem_tail_of_mem_spanList_ne_zero (mem_spanList_of_mem_span hlt3 hmj) hvne
          have hok := List.all_eq_true.mp hComLps _ hmem_sp
          simp only [Bool.or_eq_true, beq_iff_eq, hvne, false_or] at hok
          exact NatBST.mem_ofList hok
      | [] => rw [hrk] at hComLps; simp at hComLps
      | [_] => rw [hrk] at hComLps; simp at hComLps
    · have hlt2 : ∀ b ∈ [(c.rk2Basis[j.val]'j.isLt).2.1, (c.rk2Basis[j.val]'j.isLt).2.2], b < 2 ^ c.d := by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact (hrk2_lt j).1
        · exact (hrk2_lt j).2
      have hmem_sp := mem_tail_of_mem_spanList_ne_zero (mem_spanList_of_mem_span hlt2 hmj) hvne
      have hok := List.all_eq_true.mp hRk2Lps _ (List.getElem_mem j.isLt)
      rcases hrel : c.rk2Basis[j.val]'j.isLt with ⟨cj, aj, bj⟩
      rw [hrel] at hok hmem_sp
      dsimp only at hmem_sp
      have hsp_eq : (spanList [aj, bj] [0]).tail! = [aj, bj, aj ^^^ bj] := by
        simp [spanList, Nat.xor_comm]
      rw [hsp_eq, List.mem_cons, List.mem_cons, List.mem_singleton] at hmem_sp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hmem_sp with h | h | h
      · rw [h] at hvne ⊢
        rcases hok.1.1 with h0 | h1
        · exact absurd h0 hvne
        · exact NatBST.mem_ofList h1
      · rw [h] at hvne ⊢
        rcases hok.1.2 with h0 | h1
        · exact absurd h0 hvne
        · exact NatBST.mem_ofList h1
      · rw [h] at hvne ⊢
        rcases hok.2 with h0 | h1
        · exact absurd h0 hvne
        · exact NatBST.mem_ofList h1

private theorem cert_kill_rk2 (c : Tier1Cert)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    {u v : Fin c.d → ZMod 2} (halt : altMat h = wedgeMat u v) :
    h ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  obtain ⟨a, ha, hrep⟩ := eq_quadFunOfAlt_add_affine (hA_le_P2 hhA)
  have huv_eq : linForm u * linForm v = quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v) :=
    linForm_mul_linForm_eq u v
  have hlin_mem : linForm u * linForm v ∈ certAmbientSubspace c := by
    have heq : linForm u * linForm v = h + (a + linForm (hadamardVec u v)) := by
      rw [hrep, halt, huv_eq]
      calc quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v)
          = quadFunOfAlt (wedgeMat u v) + (a + a) + linForm (hadamardVec u v) := by rw [f2fun_add_self, add_zero]
        _ = (quadFunOfAlt (wedgeMat u v) + a) + (a + linForm (hadamardVec u v)) := by ring
    rw [heq]
    exact Submodule.add_mem _ hhA (Submodule.mem_sup_left (Submodule.add_mem _ ha (linForm_mem_affineSubspace _)))
  have hrk2 : linForm u * linForm v ∈ rk2Closure (certAmbientSubspace c) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨hlin_mem, linForm u, linForm v,
      linForm_mem_affineSubspace u, linForm_mem_affineSubspace v, rfl⟩)
  have hqt : linForm u * linForm v ∈ certQtrapSpace c := hQstarLe (hRk2Eq ▸ hrk2)
  have hh_eq : h = linForm u * linForm v + (a + linForm (hadamardVec u v)) := by
    rw [hrep, halt, huv_eq]
    calc quadFunOfAlt (wedgeMat u v) + a
        = quadFunOfAlt (wedgeMat u v) + (linForm (hadamardVec u v) + linForm (hadamardVec u v)) + a := by
            rw [f2fun_add_self, add_zero]
      _ = (quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v)) + (a + linForm (hadamardVec u v)) := by ring
  rw [hh_eq]
  exact Submodule.add_mem _ hqt (Submodule.mem_sup_left (Submodule.add_mem _ ha (linForm_mem_affineSubspace _)))

private theorem cert_kill_rk4_allLps (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (_hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    {lp : ℕ} (hlp : lp ∈ c.allLps) {v1 v2 v3 : Fin c.d → ZMod 2}
    (halt : altMat h = wedgeMat (natToVec c.d lp) v1 + wedgeMat v2 v3) :
    h ∈ certQtrapSpace c := by
  by_contra hnot
  obtain ⟨m, hm, a, ha, hrep⟩ := (cert_mem_ambient_iff c hbLen h).mp hhA
  have halt_m := cert_altMat_of_rep c hbAlt ha hrep
  have hqt_f : (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = false := by
    by_contra ht
    exact hnot ((hQtrapIff hm hhA halt_m).mpr (Bool.eq_true_of_not_eq_false ht))
  have hqs_f : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
    by_contra ht
    have hqt := hQstarTTLe m hm (Bool.eq_true_of_not_eq_false ht)
    rw [hqt_f] at hqt; contradiction
  have hrk4 : HasAltRankLe 4 (altMat h) := by
    rw [halt]; exact hasAltRankLe_add (hasAltRankLe_wedgeMat _ _) (hasAltRankLe_wedgeMat _ _)
  have h6f : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0).testBit m = false := by
    by_contra h6t
    have h6 := Bool.eq_true_of_not_eq_false h6t
    rw [foldl_or_testBit] at h6
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h6
    rcases h6 with ⟨q, hq_mem, hq_bit⟩
    have hpf := pf6TT_testBit hbLen (List.all_eq_true.mp hm6Valid q hq_mem) hm
    rw [hq_bit, ← halt_m] at hpf; simp only [↓reduceIte] at hpf
    have h6r := six_le_finrank_colSpace_of_pfaff6_ne_zero (altMat_isAltMat h) (by rw [← hpf]; decide)
    unfold HasAltRankLe at hrk4; omega
  have h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat h)) := by
    have hb4 := congrArg (fun n => n.testBit m) hm4Cov
    have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
    rw [Nat.testBit_or, hqs_f, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hb4
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hb4
    rcases hb4 with ⟨q, hq_mem, hq_bit⟩
    have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm
    rw [hq_bit, ← halt_m] at hpf; simp only [↓reduceIte] at hpf
    exact four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat h) (by rw [← hpf]; decide)
  have hbit := congrArg (fun n => n.testBit m) hRk4Cov
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  rw [Nat.testBit_or, Nat.testBit_or, h6f, hqt_f, Bool.false_or, Bool.false_or,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN,
      foldl_or_testBit] at hbit
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
  rcases hbit with ⟨⟨m1, ws⟩, hm1_mem, htb⟩
  have hm1_eq : m1 = m := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
  subst m1
  have hok := List.all_eq_true.mp hRk4Wits (m, ws) hm1_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨_, hws_len⟩, hlp_all⟩
  obtain ⟨idx, hidx, hlp_eq⟩ := List.mem_iff_getElem.mp hlp
  have hpair : (lp, ws[idx]'(by omega)) ∈ c.allLps.zip ws :=
    List.mem_iff_getElem.mpr ⟨idx, by simp [hws_len, hidx], by simp [hlp_eq]⟩
  have hok_w := List.all_eq_true.mp hlp_all _ hpair
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_w
  rcases hok_w with ⟨⟨_, hpar1⟩, hrows0⟩
  set w := ws[idx]'(by omega)
  have hcol_mem : natToVec c.d lp ∈ colSpace (altMat h) :=
    (mem_colSpace_of_eq_sum_two_wedges halt h4).2.1
  have hSm_w : altMat h *ᵥ natToVec c.d w = 0 := by
    funext i
    simp only [Matrix.mulVec, Pi.zero_apply]
    have hrow := List.all_eq_true.mp hrows0 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.not_eq_true'] at hrow
    have hrow_vec : (fun j : Fin c.d => altMat h i j) =
        natToVec c.d (((xorList c.basisS m 0 >>> (i.val <<< 4)) &&& ((1 <<< c.d) - 1))) := by
      funext j
      rw [halt_m]
      simp only [natToAltMat, Matrix.of_apply, natToVec, matBit, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        j.isLt, decide_true, Bool.and_true]
    change dotProduct (fun j => altMat h i j) (natToVec c.d w) = 0
    rw [hrow_vec, ← parityNat_and_eq_dotProduct, hrow]; rfl
  have hdot0 := dotProduct_eq_zero_of_mem_colSpace (altMat_isAltMat h) hcol_mem hSm_w
  rw [← parityNat_and_eq_dotProduct, hpar1] at hdot0
  exact absurd hdot0 (by decide)

private theorem cert_kill_two_wedges_of_allLps_or_zero (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    {u1 v1 u2 v2 : Fin c.d → ZMod 2}
    (halt : altMat h = wedgeMat u1 v1 + wedgeMat u2 v2)
    (hlp : u1 = 0 ∨ vecToNat u1 ∈ c.allLps) :
    h ∈ certQtrapSpace c := by
  rcases hlp with rfl | hmem
  · have h0 : wedgeMat (0 : Fin c.d → ZMod 2) v1 = 0 := by ext i j; simp [wedgeMat]
    rw [h0, zero_add] at halt
    exact cert_kill_rk2 c hRk2Eq hQstarLe hhA halt
  · rw [← natToVec_vecToNat u1] at halt
    exact cert_kill_rk4_allLps c hbLen hbAlt hQstarLe hQtrapIff hm4Valid hm4Cov hm6Valid hRk4Cov
      hRk4Wits hQstarTTLe hhA hmem halt

private theorem wedgeMat_sum_rewrite {d : ℕ} (u1 v1 u2 v2 : Fin d → ZMod 2) :
    wedgeMat u1 v1 + wedgeMat u2 v2 = wedgeMat (u1 + u2) v1 + wedgeMat u2 (v1 + v2) := by
  rw [wedgeMat_add_left, wedgeMat_add_right]
  ext i j
  simp only [Matrix.add_apply]
  calc wedgeMat u1 v1 i j + wedgeMat u2 v2 i j
      = wedgeMat u1 v1 i j + (wedgeMat u2 v1 i j + wedgeMat u2 v1 i j) + wedgeMat u2 v2 i j := by
          rw [MulMCFiniteLadder.z2_add_self, add_zero]
    _ = (wedgeMat u1 v1 i j + wedgeMat u2 v1 i j) + (wedgeMat u2 v1 i j + wedgeMat u2 v2 i j) := by ring

private theorem cert_qp_reduce_and_kill (c : Tier1Cert) (hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hTri : c.triples3.all (tripleOrdered c.d) = true)
    (hokKer0 : (let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
      let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
      let k0Basis := if c.hasCommon then
          match c.rk2Basis with
          | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
          | _ => k0BasisBase
        else k0BasisBase
      checkRrefDual (c.rk2Basis.length * c.d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
      c.ker0Dual.length == c.ker0Wits.length &&
      (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E) = true)
    (hokAllLps : (let allLpsBST := NatBST.ofList c.allLps
      c.allLps.all (fun lp => 0 < lp && lp < (1 <<< c.d)) &&
      c.rk2Basis.all (fun (_, aj, bj) =>
        (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
        ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
      (!c.hasCommon || match c.rk2Basis with
        | (_, a0, b0) :: (_, _, b1) :: _ =>
            (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
        | _ => false)) = true)
    (hQpLoop : checkQpLoop c.d c.rk2Basis.length (1 <<< c.d) (1 <<< (certQtP c).length) ((1 <<< c.d) - 1)
      (c.rk2Basis.length * c.d)
      (c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0)
      c.triples3 (certQtP c) ((certQstarP c).zip (certQstarDiags c)) (NatBST.ofList c.allLps)
      (spanList (certQprimeP c) [0]).tail! c.qpEntries = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {qpIdx : ℕ} (hqp_pos : 0 < qpIdx) (hqp_lt : qpIdx < 2 ^ c.qprimeBasis.length)
    (l1 l2 w1 w2 : Fin c.d → ZMod 2) (M : Fin c.rk2Basis.length → (Fin c.d → ZMod 2))
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    (heq : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1 +
      ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j) =
      h + linForm l1 * linForm l2 + linForm w1 * linForm w2) :
    h ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  by_cases hl1_0 : l1 = 0
  · subst hl1_0
    simp only [linForm_zero, mul_zero, zero_mul, zero_add, add_zero] at heq
    have hP2 : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ polySubspace c.d 2 := by
      rw [heq]
      exact Submodule.add_mem _ (hA_le_P2 hhA)
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
    obtain ⟨hv, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps M hP2
    set v := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)
    have hhvA : h + v ∈ certAmbientSubspace c := Submodule.add_mem _ hhA (certQtrapSpace_le_ambient c hv)
    have hhv_eq : h + v = linForm w1 * linForm w2 := by
      rw [heq, ← add_assoc, f2fun_add_self, zero_add]
    have hhvT : h + v ∈ certQtrapSpace c :=
      cert_kill_rk2 c hRk2Eq hQstarLe hhvA (by rw [hhv_eq, altMat_linForm_mul_linForm])
    have hh_eq : h = (h + v) + v := by rw [add_assoc, f2fun_add_self, add_zero]
    exact hh_eq ▸ Submodule.add_mem _ hhvT hv
  · have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
    have hqplen : (certQprimeP c).length = c.qprimeBasis.length := by simp [certQprimeP]
    have hsp_len : (spanList (certQprimeP c) [0]).length = 2 ^ c.qprimeBasis.length := by
      rw [spanList_length, hqplen]
    have hsp_ne : spanList (certQprimeP c) [0] ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hsp_len; have := Nat.two_pow_pos c.qprimeBasis.length; omega
    obtain ⟨s0, tailQp, hsp_cons⟩ := List.exists_cons_of_ne_nil hsp_ne
    have htail_eq : (spanList (certQprimeP c) [0]).tail! = tailQp := by rw [hsp_cons]; rfl
    have hqp_t : qpIdx - 1 < tailQp.length := by
      rw [hsp_cons, List.length_cons] at hsp_len; omega
    set Sqp := xorList (certQprimeP c) qpIdx 0
    have hSqp_get : tailQp[qpIdx - 1]'hqp_t = Sqp := by
      have hget := spanList_getElem (certQprimeP c) qpIdx (by rw [hqplen]; exact hqp_lt)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : qpIdx ≠ 0)
      simpa [hsp_cons, Sqp] using hget
    rw [htail_eq] at hQpLoop
    obtain ⟨⟨uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits⟩,
        huBasisLt, huRref, huLen, huWits, hredAll⟩ :=
      checkQpLoop_sound _ _ _ _ _ _ _ _ _ _ _ tailQp c.qpEntries hQpLoop (qpIdx - 1) hqp_t
    dsimp only at huBasisLt huRref huLen huWits hredAll
    rw [hSqp_get] at huWits hredAll
    have hP2_lhs : quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 +
        ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j) ∈ polySubspace c.d 2 := by
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hhA)
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega)))
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
    let shQp := c.rk2Basis.length * c.d
    let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
    let combRows := (ker0Rows.zip c.triples3).map fun (kr, tri) => kr ||| (d3RowPacked Sqp tri <<< shQp)
    let vBig : Fin (shQp + c.d) → ZMod 2 := fun idx =>
      if hlt : idx.val < shQp then flattenVec hd_pos M ⟨idx.val, hlt⟩ else l1 ⟨idx.val - shQp, by omega⟩
    have hcomb_ann : ∀ r ∈ combRows, dotProduct (natToVec (shQp + c.d) r) vBig = 0 := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨⟨kr, tri⟩, hpair, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpair
      have hidx_t : idx < c.triples3.length := by simp [ker0Rows] at hidx; exact hidx
      simp only [ker0Rows, List.getElem_zip, List.getElem_map, Prod.mk.injEq] at hget
      rcases hget with ⟨hkr_eq, htri_eq⟩
      subst hkr_eq; subst htri_eq
      set tri := c.triples3[idx]'hidx_t
      have htri := List.all_eq_true.mp hTri tri (List.getElem_mem hidx_t)
      have htri' := htri
      simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri'
      rcases htri' with ⟨⟨hab, hbc⟩, hcd⟩
      set a : Fin c.d := ⟨tri &&& 15, by omega⟩
      set b : Fin c.d := ⟨(tri >>> 4) &&& 15, by omega⟩
      set cc : Fin c.d := ⟨(tri >>> 8) &&& 15, by omega⟩
      have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
        have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
        have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
        have h3 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
        simp [h1, h2, h3]
      have hkr_lt : packKer0Row c.d tri (certQstarP c) 0 0 < 2 ^ shQp := by
        have := packKer0Row_lt htri (certQstarP c) 0 0 (by positivity)
        simpa [shQp, hqlen] using this
      have hsplit : dotProduct (natToVec (shQp + c.d)
            (packKer0Row c.d tri (certQstarP c) 0 0 ||| (d3RowPacked Sqp tri <<< shQp))) vBig =
          dotProduct (natToVec shQp (packKer0Row c.d tri (certQstarP c) 0 0)) (flattenVec hd_pos M) +
          dotProduct (natToVec c.d (d3RowPacked Sqp tri)) l1 := by
        simp only [dotProduct]
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [vBig, Fin.val_castAdd, i.isLt, ↓reduceDIte, natToVec, Nat.testBit_or,
            Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ shQp ≤ i.val), Bool.false_and, Bool.or_false]
          rfl
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hnot' : ¬ shQp + i.val < shQp := by omega
          have hkr_f : (packKer0Row c.d tri (certQstarP c) 0 0).testBit (shQp + i.val) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hkr_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp only [vBig, Fin.val_natAdd, hnot', ↓reduceDIte, natToVec, Nat.testBit_or, hkr_f,
            Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega : shQp ≤ shQp + i.val),
            Nat.add_sub_cancel_left, Bool.true_and]
      rw [hsplit]
      have hdot := packKer0Row_dotProduct (d := c.d) (tri := tri) hd_pos htri (certQstarP c)
        (fun j => M (finCongr hqlen j))
      have hcast : dotProduct (natToVec shQp (packKer0Row c.d tri (certQstarP c) 0 0)) (flattenVec hd_pos M) =
          dotProduct (natToVec ((certQstarP c).length * c.d) (packKer0Row c.d tri (certQstarP c) 0 0))
            (flattenVec hd_pos (fun j => M (finCongr hqlen j))) := by
        simp only [dotProduct]
        rw [← Equiv.sum_comp (finCongr (by rw [hqlen] : (certQstarP c).length * c.d = shQp))]
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp [natToVec, flattenVec]
      rw [hcast, hdot, ← Equiv.sum_comp (finCongr hqlen).symm, d3RowPacked_dotProduct htri]
      have hzero3 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
          (quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 +
            ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) = 0 :=
        anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hP2_lhs
      rw [map_add, map_sum, add_comm] at hzero3
      rw [← hzero3]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [finCongr_symm_apply]
      rw [d3RowPacked_dotProduct htri, certQTilde_j_eq c j, add_mul, map_add]
      have hll : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
          (linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by simp [certQstarDiags]))) * linForm (M j)) = 0 :=
        anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
          (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2))
      rw [hll, add_zero]; rfl
    have hAnnU : ∀ u ∈ uDual, dotProduct (natToVec c.d u) l1 = 0 := by
      intro u hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
      have hpair : (uDual[idx], uWits[idx]'(by omega)) ∈ uDual.zip uWits :=
        List.mem_iff_getElem.mpr ⟨idx, by simp [← huLen, hidx], by simp⟩
      have heq_u := beq_iff_eq.mp (List.all_eq_true.mp huWits _ hpair)
      have h0 : dotProduct (natToVec (shQp + c.d) (uDual[idx] <<< shQp)) vBig = 0 := by
        rw [← heq_u, natToVec_xorList, sum_dotProduct]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [smul_dotProduct, hcomb_ann _ (List.getElem_mem k.isLt), smul_zero]
      rw [← h0]; simp only [dotProduct]; rw [Fin.sum_univ_add]
      have hleft0 : (∑ i : Fin shQp, natToVec (shQp + c.d) (uDual[idx] <<< shQp) (Fin.castAdd c.d i) *
          vBig (Fin.castAdd c.d i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [natToVec, Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ shQp ≤ i.val)]
      rw [hleft0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [vBig, natToVec, Nat.testBit_shiftLeft]
    have hl1_mem : l1 ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin uBasis.length => natToVec c.d (uBasis[j.val]'j.isLt)) :=
      checkRrefDual_sound huRref hAnnU
    have huBasisLt' : ∀ b ∈ uBasis, b < 2 ^ c.d := fun b hb => by
      have := List.all_eq_true.mp huBasisLt b hb; simpa [Nat.shiftLeft_eq] using this
    set lp := vecToNat l1
    have hlp_ne0 : lp ≠ 0 := fun h0 => hl1_0 (by rw [← natToVec_vecToNat l1, show vecToNat l1 = 0 from h0, natToVec_zero])
    have hlp_sp : lp ∈ (spanList uBasis [0]).tail! :=
      mem_tail_of_mem_spanList_ne_zero (mem_spanList_of_mem_span huBasisLt' hl1_mem) hlp_ne0
    have hred_ok := List.all_eq_true.mp hredAll lp hlp_sp
    simp only [beq_iff_eq, hlp_ne0, ↓reduceIte, Bool.and_eq_true] at hred_ok
    rcases hred_ok with ⟨hlp_bst, hfind⟩
    have hlp_allLps : lp ∈ c.allLps := NatBST.mem_ofList hlp_bst
    match hfn : redWits.find? (fun rw => rw.1 == lp) with
    | none => rw [hfn] at hfind; simp at hfind
    | some (lp', qtRed, wRed, mRed) =>
        rw [hfn] at hfind
        have hlp'_b := List.find?_some hfn
        have hlp'_eq : lp' = lp := beq_iff_eq.mp hlp'_b
        subst hlp'_eq
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfind
        rcases hfind with ⟨⟨⟨⟨_, hwRed_lt⟩, hmRed_len⟩, hmRed_lt⟩, ⟨hDeg3, hDeg2⟩⟩
        have hmRed_lt' : ∀ m ∈ mRed, m < 2 ^ c.d := fun m hm => by
          have := List.all_eq_true.mp hmRed_lt m hm; simpa [Nat.shiftLeft_eq] using this
        have hSqp_alt : IsAltMat (natToAltMat c.d Sqp) := by
          have hqp_alt : ∀ S ∈ certQprimeP c, IsAltMat (natToAltMat c.d S) := by
            intro S hS; simp only [certQprimeP, List.mem_map] at hS
            rcases hS with ⟨m, _, rfl⟩; exact isAltMat_xorList hbAlt m
          exact isAltMat_xorList hqp_alt qpIdx
        obtain ⟨a_red, ha_red, hred_eq⟩ : ∃ a_red ∈ affineSubspace c.d,
            quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 =
            (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
              linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))) +
            certQTilde c qtRed + linForm l1 * linForm (natToVec c.d wRed) + a_red := by
          refine ⟨_, poly4_red_sound c hd hbAlt hokRk2 Sqp lp qtRed wRed mRed hSqp_alt
            (vecToNat_lt l1) (by simpa [Nat.shiftLeft_eq] using hwRed_lt) hmRed_len hmRed_lt' hDeg3 (beq_iff_eq.mpr hDeg2), ?_⟩
          have hlp_vec : natToVec c.d lp = l1 := natToVec_vecToNat l1
          rw [hlp_vec]
          set R := (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
            linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))) +
            certQTilde c qtRed + linForm l1 * linForm (natToVec c.d wRed)
          have hRR : R + R = 0 := f2fun_add_self R
          calc quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1
              = quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 + (R + R) := by rw [hRR, add_zero]
            _ = _ := by simp only [R]; ring
        let M' : Fin c.rk2Basis.length → (Fin c.d → ZMod 2) := fun j =>
          M j + natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt))
        have hsum_eq : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)) =
            (h + certQTilde c qtRed + a_red) + linForm l1 * linForm (l2 + natToVec c.d wRed) +
            linForm w1 * linForm w2 := by
          have hexp : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)) =
              (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) +
              (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
                linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [M', linForm_add, mul_add]
          set S1 := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)
          set S2 := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
              linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))
          set X := certQTilde c qtRed + linForm l1 * linForm (natToVec c.d wRed) + a_red
          have h1 : S2 + X + S1 = h + linForm l1 * linForm l2 + linForm w1 * linForm w2 := by
            have h1' : quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 + S1 =
                h + linForm l1 * linForm l2 + linForm w1 * linForm w2 := heq
            rw [hred_eq] at h1'
            simpa only [S2, X, add_assoc] using h1'
          rw [hexp, linForm_add, mul_add]
          have hXX : X + X = 0 := f2fun_add_self X
          calc S1 + S2 = (S1 + S2) + (X + X) := by rw [hXX, add_zero]
            _ = (S2 + X + S1) + X := by ring
            _ = (h + linForm l1 * linForm l2 + linForm w1 * linForm w2) + X := by rw [h1]
            _ = (h + certQTilde c qtRed + a_red) + (linForm l1 * linForm l2 + linForm l1 * linForm (natToVec c.d wRed)) +
                linForm w1 * linForm w2 := by simp only [X]; ring
        have hP2' : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)) ∈ polySubspace c.d 2 := by
          rw [hsum_eq]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hhA) (certQTilde_mem_polySubspace c qtRed))
              (polySubspace_mono (by omega : 1 ≤ 2) (polySubspace_one_eq_affineSubspace c.d ▸ ha_red))
          · exact polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2)
          · exact polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2)
        obtain ⟨hv0, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps M' hP2'
        set v0 := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)
        set h' := h + certQTilde c qtRed + a_red + v0
        have hh'A : h' ∈ certAmbientSubspace c :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hhA
            (certQtrapSpace_le_ambient c (certQTilde_mem_qtrap c qtRed)))
            (Submodule.mem_sup_left ha_red)) (certQtrapSpace_le_ambient c hv0)
        have hh'_eq : h' = linForm l1 * linForm (l2 + natToVec c.d wRed) + linForm w1 * linForm w2 := by
          have h1 : v0 = (h + certQTilde c qtRed + a_red) + linForm l1 * linForm (l2 + natToVec c.d wRed) +
              linForm w1 * linForm w2 := hsum_eq
          simp only [h', h1]
          set Y := h + certQTilde c qtRed + a_red
          have hYY : Y + Y = 0 := f2fun_add_self Y
          calc Y + (Y + linForm l1 * linForm (l2 + natToVec c.d wRed) + linForm w1 * linForm w2)
              = (Y + Y) + (linForm l1 * linForm (l2 + natToVec c.d wRed) + linForm w1 * linForm w2) := by ring
            _ = _ := by rw [hYY, zero_add]
        have hh'T : h' ∈ certQtrapSpace c := by
          apply cert_kill_rk4_allLps c hbLen hbAlt hQstarLe hQtrapIff hm4Valid hm4Cov hm6Valid
            hRk4Cov hRk4Wits hQstarTTLe hh'A hlp_allLps
          rw [hh'_eq, altMat_add, altMat_linForm_mul_linForm, altMat_linForm_mul_linForm, natToVec_vecToNat l1]
        have hback : h = h' + certQTilde c qtRed + a_red + v0 := by
          simp only [h']
          have h1 := f2fun_add_self (certQTilde c qtRed)
          have h2 := f2fun_add_self a_red
          have h3 := f2fun_add_self v0
          calc h = h + (certQTilde c qtRed + certQTilde c qtRed) + (a_red + a_red) + (v0 + v0) := by
                rw [h1, h2, h3, add_zero, add_zero, add_zero]
            _ = _ := by ring
        rw [hback]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hh'T
          (certQTilde_mem_qtrap c qtRed)) (Submodule.mem_sup_left ha_red)) hv0

private theorem cert_allQTT_sig4Bits (c : Tier1Cert)
    (_hQuadsL : c.quadsL.all (quadOrdered c.d) = true) :
    let kDim := (certQtP c).length
    let bitTTsK := (List.range kDim).map (bitTT kDim)
    let basisQTT : List (List Nat) := (certQtP c).map fun Ss =>
      c.quadsL.map fun q =>
        xorList bitTTsK (deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) 0
    let zeroQTT := c.quadsL.map (fun _ => 0)
    let allQTT := spanVecs basisQTT [zeroQTT]
    allQTT.length = 2 ^ kDim ∧
    (∀ r ∈ allQTT, r.length = c.quadsL.length) ∧
    (∀ x1 x2 (hx1 : x1 < 2 ^ kDim), x2 < 2 ^ kDim →
      ((allQTT[x1]'(by rw [show allQTT.length = 2 ^ kDim from (spanVecs_spec c.quadsL.length basisQTT (by intro r hr; simp only [basisQTT, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp) 0 [zeroQTT] rfl (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [zeroQTT])).1.trans (by simp [basisQTT, kDim])]; exact hx1)).map (·.testBit x2)) =
      c.quadsL.map fun q =>
        deg4Packed (xorList (certQtP c) x1 0) (xorList (certQtP c) x2 0)
          (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) := by
  intro kDim bitTTsK basisQTT zeroQTT allQTT
  have hsp := spanVecs_spec c.quadsL.length basisQTT
    (fun r hr => by simp only [basisQTT, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp)
    0 [zeroQTT] rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [zeroQTT])
  have hblen : basisQTT.length = kDim := by simp [basisQTT, kDim]
  have halen : allQTT.length = 2 ^ kDim := by simpa [hblen] using hsp.1
  refine ⟨halen, hsp.2.1, fun x1 x2 hx1 hx2 => ?_⟩
  have hrlen : (allQTT[x1]'(by rw [halen]; exact hx1)).length = c.quadsL.length :=
    hsp.2.1 _ (List.getElem_mem _)
  apply List.ext_getElem (by simp [hrlen])
  intro qIdx h1 h2
  have hq : qIdx < c.quadsL.length := by simpa using h2
  simp only [List.getElem_map]
  have hget : (allQTT[x1]'(by rw [halen]; exact hx1))[qIdx]'(by rw [hrlen]; exact hq) =
      (allQTT.getD x1 []).getD qIdx 0 := by
    have hx1' : allQTT.getD x1 [] = allQTT[x1]'(by rw [halen]; exact hx1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [halen]; exact hx1)]; rfl
    rw [hx1', getD_eq_getElem_nat (by rw [hrlen]; exact hq)]
  rw [hget, hsp.2.2 x1 (by rw [zero_add, hblen]; exact hx1) qIdx hq]
  simp only [Nat.pow_zero, Nat.mod_one, List.getD_cons_zero, Nat.shiftRight_zero]
  have hz0 : zeroQTT.getD qIdx 0 = 0 := by
    rw [getD_eq_getElem_nat (by simp [zeroQTT]; exact hq)]; simp [zeroQTT]
  rw [hz0, Nat.zero_xor]
  set q := c.quadsL[qIdx]'hq
  have hmap_eq : basisQTT.map (·.getD qIdx 0) =
      ((certQtP c).map fun Ss =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0).map
      (fun m => xorList bitTTsK m 0) := by
    simp only [basisQTT, List.map_map]
    refine List.map_congr_left fun Ss _ => ?_
    simp only [Function.comp_apply]
    rw [getD_eq_getElem_nat (by simp; exact hq), List.getElem_map]
  have hxor_map : xorList (basisQTT.map (·.getD qIdx 0)) x1 0 =
      xorList bitTTsK (xorList ((certQtP c).map fun Ss =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) x1 0) 0 := by
    rw [hmap_eq, xorList_xorList_map]
    have h0 : xorList bitTTsK 0 0 = 0 := by cases bitTTsK <;> rfl
    rw [h0, Nat.zero_xor]
  rw [hxor_map, deg4RowBitmask_xorList, xorList_bitTTs_testBit hx2]
  have hz : (if parityNat kDim (deg4RowBitmask (xorList (certQtP c) x1 0)
        (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0 &&& x2) false
        then (1 : ZMod 2) else 0) =
      (if deg4Packed (xorList (certQtP c) x1 0) (xorList (certQtP c) x2 0)
        (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)
        then (1 : ZMod 2) else 0) := by
    rw [parityNat_and_eq_dotProduct, deg4RowBitmask_dotProduct, deg4Packed_comm]
  cases a : parityNat kDim (deg4RowBitmask (xorList (certQtP c) x1 0)
      (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0 &&& x2) false <;>
    cases b : deg4Packed (xorList (certQtP c) x1 0) (xorList (certQtP c) x2 0)
      (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

private theorem isValidQstarColl_sound {hasCommon : Bool} {p1 p2 : Nat × Nat}
    (hp1_ne : p1.1 ≠ p1.2) (hp2_ne : p2.1 ≠ p2.2) (hp1_pos : 0 < p1.1 ∧ 0 < p1.2) (_hp2_pos : 0 < p2.1 ∧ 0 < p2.2)
    (h : isValidQstarColl hasCommon p1 p2 = true) :
    hasCommon = true ∧
    ∃ r1 r2 r3 r4,
      1 ≤ r1 ∧ r1 ≤ 3 ∧ 1 ≤ r4 ∧ r4 ≤ 3 ∧ r1 ≠ r4 ∧
      (r1 = p1.1 ∨ r1 = p1.2 ∨ r1 = p1.1 ^^^ p1.2) ∧
      (r2 = p1.1 ∨ r2 = p1.2 ∨ r2 = p1.1 ^^^ p1.2) ∧ r1 ≠ r2 ∧
      (r1 = p2.1 ∨ r1 = p2.2 ∨ r1 = p2.1 ^^^ p2.2) ∧
      (r3 = p2.1 ∨ r3 = p2.2 ∨ r3 = p2.1 ^^^ p2.2) ∧ r1 ≠ r3 ∧
      r3 = r2 ^^^ r4 := by
  unfold isValidQstarColl at h
  cases hc : hasCommon
  · simp [hc] at h
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    refine ⟨rfl, ?_⟩
    have haux : ∀ (r1 r2 : Nat),
        (r1 = p1.1 ∨ r1 = p1.2 ∨ r1 = p1.1 ^^^ p1.2) →
        (r2 = p1.1 ∨ r2 = p1.2 ∨ r2 = p1.1 ^^^ p1.2) →
        r1 ≠ r2 →
        ((1 ≤ r1 ∧ r1 ≤ 3) ∧ ((r1 = p2.1 ∨ r1 = p2.2) ∨ r1 = p2.1 ^^^ p2.2)) ∧
        ((1 ≤ r2 ^^^ (if p2.1 = r1 then p2.2 else p2.1) ∧ r2 ^^^ (if p2.1 = r1 then p2.2 else p2.1) ≤ 3) ∧
        r2 ^^^ (if p2.1 = r1 then p2.2 else p2.1) ≠ r1) →
        ∃ r1' r2' r3 r4,
          1 ≤ r1' ∧ r1' ≤ 3 ∧ 1 ≤ r4 ∧ r4 ≤ 3 ∧ r1' ≠ r4 ∧
          (r1' = p1.1 ∨ r1' = p1.2 ∨ r1' = p1.1 ^^^ p1.2) ∧
          (r2' = p1.1 ∨ r2' = p1.2 ∨ r2' = p1.1 ^^^ p1.2) ∧ r1' ≠ r2' ∧
          (r1' = p2.1 ∨ r1' = p2.2 ∨ r1' = p2.1 ^^^ p2.2) ∧
          (r3 = p2.1 ∨ r3 = p2.2 ∨ r3 = p2.1 ^^^ p2.2) ∧ r1' ≠ r3 ∧
          r3 = r2' ^^^ r4 := by
      intro r1 r2 hr1 hr2 hr12 ⟨⟨⟨h1a, h1b⟩, hinB⟩, ⟨⟨h4a, h4b⟩, h4ne⟩⟩
      set r3 := if p2.1 = r1 then p2.2 else p2.1
      set r4 := r2 ^^^ r3
      have hr3_in : r3 = p2.1 ∨ r3 = p2.2 ∨ r3 = p2.1 ^^^ p2.2 := by
        dsimp only [r3]; split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      have hr13 : r1 ≠ r3 := by
        dsimp only [r3]; split_ifs with hpeq
        · rw [← hpeq]; exact hp2_ne
        · exact Ne.symm hpeq
      have hinB' : r1 = p2.1 ∨ r1 = p2.2 ∨ r1 = p2.1 ^^^ p2.2 := by
        rcases hinB with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact ⟨r1, r2, r3, r4, h1a, h1b, h4a, h4b, Ne.symm h4ne, hr1, hr2, hr12, hinB', hr3_in, hr13,
        (nat_xor_cancel_left r2 r3).symm⟩
    have h13 : p1.1 ^^^ p1.2 ≠ p1.1 := fun h => by
      have : p1.2 = 0 := by rw [← nat_xor_cancel_left p1.1 p1.2, h, Nat.xor_self]
      omega
    rcases h with (h1 | h2) | h3
    · exact haux p1.1 p1.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hp1_ne h1
    · exact haux p1.2 p1.1 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Ne.symm hp1_ne) h2
    · exact haux (p1.1 ^^^ p1.2) p1.1 (Or.inr (Or.inr rfl)) (Or.inl rfl) h13 h3

private theorem cert_mem_qstar_qtilde (c : Tier1Cert) {u : F2Fun c.d} (hu : u ∈ certQstarSpace c) :
    ∃ idx < 2 ^ c.rk2Basis.length, ∃ (cu : ZMod 2) (lu : Fin c.d → ZMod 2),
      u = certQTilde c idx + linForm lu + constFun cu := by
  rw [certQstarSpace, mem_quadSpan_iff] at hu
  rcases hu with ⟨idx, hidx, a, ha, rfl⟩
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  rw [hqlen] at hidx
  obtain ⟨cu, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  let dvec := natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0)
  have hsh0 : idx >>> (certQstarP c).length = 0 := by
    rw [hqlen, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hidx
  have hqt : xorList (certQtP c) idx 0 = xorList (certQstarP c) idx 0 := by
    rw [certQtP, xorList_append, hsh0]
    have h0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
    rw [h0, Nat.xor_zero]
  refine ⟨idx, hidx, cu, w + dvec, ?_⟩
  unfold certQTilde
  rw [hqt, linForm_add]
  have hdself : linForm dvec + linForm dvec = 0 := f2fun_add_self _
  calc quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) + (constFun cu + linForm w)
      = quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) +
          (linForm dvec + linForm dvec) + (constFun cu + linForm w) := by rw [hdself, add_zero]
    _ = (quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) + linForm dvec) +
          (linForm w + linForm dvec) + constFun cu := by ring

private theorem cert_mem_qtrap_qtilde (c : Tier1Cert) {x : F2Fun c.d} (hx : x ∈ certQtrapSpace c) :
    ∃ idx < 2 ^ (certQtP c).length, ∃ (cx : ZMod 2) (lx : Fin c.d → ZMod 2),
      x = certQTilde c idx + linForm lx + constFun cx := by
  rw [certQtrapSpace, mem_quadSpan_iff] at hx
  rcases hx with ⟨idx, hidx, a, ha, rfl⟩
  obtain ⟨cx, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  let dvec := natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0)
  refine ⟨idx, hidx, cx, w + dvec, ?_⟩
  unfold certQTilde
  rw [linForm_add]
  have hdself : linForm dvec + linForm dvec = 0 := f2fun_add_self _
  calc quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) + (constFun cx + linForm w)
      = quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) +
          (linForm dvec + linForm dvec) + (constFun cx + linForm w) := by rw [hdself, add_zero]
    _ = (quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) + linForm dvec) +
          (linForm w + linForm dvec) + constFun cx := by ring

private theorem mul_strip_const_mod_qtrap (c : Tier1Cert) (p1 p2 : Nat)
    (c1 c2 : ZMod 2) (l1 l2 : Fin c.d → ZMod 2) :
    ∃ v ∈ certQtrapSpace c,
      (certQTilde c p1 + linForm l1 + constFun c1) * (certQTilde c p2 + linForm l2 + constFun c2) =
      (certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2) + v := by
  have hm1 : certQTilde c p1 + linForm l1 ∈ certQtrapSpace c :=
    Submodule.add_mem _ (certQTilde_mem_qtrap c p1) (Submodule.mem_sup_left (linForm_mem_affineSubspace l1))
  have hm2 : certQTilde c p2 + linForm l2 ∈ certQtrapSpace c :=
    Submodule.add_mem _ (certQTilde_mem_qtrap c p2) (Submodule.mem_sup_left (linForm_mem_affineSubspace l2))
  refine ⟨c1 • (certQTilde c p2 + linForm l2) + c2 • (certQTilde c p1 + linForm l1) + constFun (c1 * c2),
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm2) (Submodule.smul_mem _ _ hm1))
      (Submodule.mem_sup_left (constFun_mem_affineSubspace _)), ?_⟩
  funext x; simp [constFun]; ring

private theorem certQTilde_lt_qstar_sum (c : Tier1Cert) {idx : Nat} (hidx : idx < 2 ^ c.rk2Basis.length) :
    certQTilde c idx = ∑ j : Fin c.rk2Basis.length, if idx.testBit j.val then certQTilde c (1 <<< j.val) else 0 := by
  rw [certQTilde_split]
  have hsh0 : idx >>> c.rk2Basis.length = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hidx
  have hx0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
  rw [hsh0, hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero]

set_option maxHeartbeats 600000 in
private theorem cert_typeL_sealed (c : Tier1Cert) (hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hTri : c.triples3.all (tripleOrdered c.d) = true)
    (hokKer0 : (let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
      let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
      let k0Basis := if c.hasCommon then
          match c.rk2Basis with
          | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
          | _ => k0BasisBase
        else k0BasisBase
      checkRrefDual (c.rk2Basis.length * c.d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
      c.ker0Dual.length == c.ker0Wits.length &&
      (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E) = true)
    (hokAllLps : (let allLpsBST := NatBST.ofList c.allLps
      c.allLps.all (fun lp => 0 < lp && lp < (1 <<< c.d)) &&
      c.rk2Basis.all (fun (_, aj, bj) =>
        (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
        ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
      (!c.hasCommon || match c.rk2Basis with
        | (_, a0, b0) :: (_, _, b1) :: _ =>
            (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
        | _ => false)) = true)
    (hQpLoop : checkQpLoop c.d c.rk2Basis.length (1 <<< c.d) (1 <<< (certQtP c).length) ((1 <<< c.d) - 1)
      (c.rk2Basis.length * c.d)
      (c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0)
      c.triples3 (certQtP c) ((certQstarP c).zip (certQstarDiags c)) (NatBST.ofList c.allLps)
      (spanList (certQprimeP c) [0]).tail! c.qpEntries = true)
    (hQuadsL : c.quadsL.all (quadOrdered c.d) = true)
    (hokP7 : (let kDim := (certQtP c).length
      let mDim := c.rk2Basis.length
      let limM := 1 <<< mDim; let limK := 1 <<< kDim
      let bitTTsK := (List.range kDim).map (bitTT kDim)
      let allOnesK := (1 <<< limK) - 1
      let basisQTT : List (List Nat) := (certQtP c).map fun Ss =>
        c.quadsL.map fun q =>
          xorList bitTTsK (deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) 0
      let zeroQTT := c.quadsL.map (fun _ => 0)
      let allQTT := spanVecs basisQTT [zeroQTT]
      let zeroBits := c.quadsL.map (fun _ => false)
      match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
      | none => false
      | some trieA =>
          if !trieA.validQstar c.hasCommon then false else
          let pairHit (a1 a2 x y : Nat) : Bool :=
            c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
              pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
          let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
          scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT) = true)
    (hokPairWits : (let limM := 1 <<< c.rk2Basis.length
      let limK := 1 <<< (certQtP c).length
      let limD := 1 <<< c.d; let maskD := limD - 1; let maskM := limM - 1
      c.pairWits.all fun (a1, a2, b1, b2, r1p, r2p, qtc, Ms) =>
        let inB (z : Nat) : Bool := z == b1 || z == b2 || z == (b1 ^^^ b2)
        a1 < limM && a2 < limM &&
        0 < r1p && r1p < limM && limM <= r2p && r2p < limK &&
        r1p != r2p && inB r1p && inB r2p &&
        qtc < limK && Ms.length == c.rk2Basis.length && Ms.all (· < limD) &&
        let SA1 := xorList (certQtP c) a1 0; let dA1 := xorList (certQstarDiags c) (a1 &&& maskM) 0
        let SA2 := xorList (certQtP c) a2 0; let dA2 := xorList (certQstarDiags c) (a2 &&& maskM) 0
        let SR1 := xorList (certQtP c) r1p 0; let dR1 := xorList (certQstarDiags c) (r1p &&& maskM) 0
        let SR2 := xorList (certQtP c) r2p 0; let dR2 := xorList (certQstarDiags c) (r2p &&& maskM) 0
        let Sqt := xorList (certQtP c) qtc 0
        let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip Ms).filter (fun (_, mj) => mj != 0)
        let hasA := a1 != 0
        let okDeg4 := allTriplesBound c.d fun a b cc =>
          let wR := row4QQ maskD SR1 SR2 a b cc
          let wA := if hasA then row4QQ maskD SA1 SA2 a b cc else 0
          ((wR ^^^ wA) >>> (cc + 1)) == 0
        let okDeg3 := allPairsBound c.d fun a b =>
          let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
          let wA := if hasA then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
          let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
          (w3 >>> (b + 1)) == 0
        let d2R := (SR1 &&& SR2) ^^^ deg2QLMat c.d maskD SR1 dR2 ^^^ deg2QLMat c.d maskD SR2 dR1 ^^^ wedgePacked c.d dR1 dR2
        let d2A := if hasA then (SA1 &&& SA2) ^^^ deg2QLMat c.d maskD SA1 dA2 ^^^ deg2QLMat c.d maskD SA2 dA1 ^^^ wedgePacked c.d dA1 dA2 else 0
        let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
          acc ^^^ deg2QLMat c.d maskD Sj mj ^^^ wedgePacked c.d mj dj) (d2R ^^^ d2A ^^^ Sqt)
        okDeg4 && okDeg3 && d2Tot == 0) = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {u v x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hu : u ∈ certQstarSpace c) (hv : v ∈ certQstarSpace c)
    (hgNotP2 : u * v ∉ polySubspace c.d 2)
    (hx₀ : x₀ ∈ certQtrapSpace c) (hy₀ : y₀ ∈ certQtrapSpace c)
    (hfA : f ∈ certAmbientSubspace c)
    (heq : x₀ * y₀ = f + γ • (u * v)) :
    f ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  set mDim := c.rk2Basis.length
  set kDim := (certQtP c).length
  have hm_le_k : mDim ≤ kDim := by simp [kDim, certQtP, certQstarP, mDim]
  have hlimM_le : 2 ^ mDim ≤ 2 ^ kDim := Nat.pow_le_pow_right (by omega) hm_le_k
  -- Extract canonical `certQTilde` + linear representations & normalize both planes mod `certQtrapSpace`.
  obtain ⟨uIdx, huIdx, cu, lu, rfl⟩ := cert_mem_qstar_qtilde c hu
  obtain ⟨vIdx, hvIdx, cv, lv, rfl⟩ := cert_mem_qstar_qtilde c hv
  obtain ⟨vg0, hvg0, hmul_uv⟩ := mul_strip_const_mod_qtrap c uIdx vIdx cu cv lu lv
  obtain ⟨a1, a2, la1, la2, vg1, ha1_lt, ha2_lt, ha_norm, hvg1, hnorm_uv⟩ :=
    plane_normalize_mod_qtrap c (lim := 2 ^ mDim) (k := mDim) rfl uIdx vIdx huIdx hvIdx lu lv
  obtain ⟨xIdx, hxIdx, cx, lx, rfl⟩ := cert_mem_qtrap_qtilde c hx₀
  obtain ⟨yIdx, hyIdx, cy, ly, rfl⟩ := cert_mem_qtrap_qtilde c hy₀
  obtain ⟨vx0, hvx0, hmul_xy⟩ := mul_strip_const_mod_qtrap c xIdx yIdx cx cy lx ly
  obtain ⟨x1, x2, lx1, lx2, vx1, hx1_lt, hx2_lt, hx_norm, hvx1, hnorm_xy⟩ :=
    plane_normalize_mod_qtrap c (lim := 2 ^ kDim) (k := kDim) rfl xIdx yIdx hxIdx hyIdx lx ly
  set Aprod := (certQTilde c a1 + linForm la1) * (certQTilde c a2 + linForm la2)
  set Xprod := (certQTilde c x1 + linForm lx1) * (certQTilde c x2 + linForm lx2)
  set vShift := vx0 + vx1 + γ • (vg0 + vg1)
  have hvShift : vShift ∈ certQtrapSpace c :=
    Submodule.add_mem _ (Submodule.add_mem _ hvx0 hvx1) (Submodule.smul_mem _ γ (Submodule.add_mem _ hvg0 hvg1))
  set f' := f + vShift
  have hf'A : f' ∈ certAmbientSubspace c := Submodule.add_mem _ hfA (certQtrapSpace_le_ambient c hvShift)
  suffices hf'T : f' ∈ certQtrapSpace c by
    have hf_eq : f = f' + vShift := by simp only [f', add_assoc, f2fun_add_self, add_zero]
    exact hf_eq ▸ Submodule.add_mem _ hf'T hvShift
  have hmain : Xprod = f' + γ • Aprod := by
    have h1 : Xprod + (vx0 + vx1) = f + γ • (Aprod + (vg0 + vg1)) := by
      have hL : Xprod + (vx0 + vx1) = (certQTilde c xIdx + linForm lx + constFun cx) *
          (certQTilde c yIdx + linForm ly + constFun cy) := by
        rw [hmul_xy, hnorm_xy]; ring
      have hR : Aprod + (vg0 + vg1) = (certQTilde c uIdx + linForm lu + constFun cu) *
          (certQTilde c vIdx + linForm lv + constFun cv) := by
        rw [hmul_uv, hnorm_uv]; ring
      rw [hL, hR]; exact heq
    have h2 := congrArg (· + (vx0 + vx1)) h1
    simp only [smul_add, f', vShift] at h2 ⊢
    have hself := f2fun_add_self (vx0 + vx1)
    calc Xprod = Xprod + ((vx0 + vx1) + (vx0 + vx1)) := by rw [hself, add_zero]
      _ = (Xprod + (vx0 + vx1)) + (vx0 + vx1) := by ring
      _ = (f + (γ • Aprod + (γ • vg0 + γ • vg1))) + (vx0 + vx1) := h2
      _ = (f + (vx0 + vx1 + (γ • vg0 + γ • vg1))) + γ • Aprod := by ring
  -- Unpack `allQTT`, `trieA`, `validQstar`, and `scanTrieX`.
  let bitTTsK := (List.range kDim).map (bitTT kDim)
  let limM := 1 <<< mDim; let limK := 1 <<< kDim
  let allOnesK := (1 <<< limK) - 1
  let basisQTT : List (List Nat) := (certQtP c).map fun Ss =>
    c.quadsL.map fun q =>
      xorList bitTTsK (deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) 0
  let zeroQTT := c.quadsL.map (fun _ => 0)
  let allQTT := spanVecs basisQTT [zeroQTT]
  let zeroBits := c.quadsL.map (fun _ => false)
  obtain ⟨haLen, haRowLen, haSig⟩ := cert_allQTT_sig4Bits c hQuadsL
  have hlimM_eq : limM = 2 ^ mDim := by simp [limM, Nat.shiftLeft_eq]
  have hlimK_eq : limK = 2 ^ kDim := by simp [limK, Nat.shiftLeft_eq]
  dsimp only at hokP7
  change (match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
    | none => false
    | some trieA =>
        if !trieA.validQstar c.hasCommon then false else
        let pairHit (a1 a2 x y : Nat) : Bool :=
          c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
            pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
        let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT) = true at hokP7
  match htrie : buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
  | none => rw [htrie] at hokP7; simp at hokP7
  | some trieA =>
      rw [htrie] at hokP7
      by_cases hvq : trieA.validQstar c.hasCommon = true
      · simp only [hvq, Bool.not_true] at hokP7
        have hinit_depth : (SigTrie.empty.insert zeroBits (0, 0)).HasDepth c.quadsL.length := by
          have hzlen : zeroBits.length = c.quadsL.length := by simp [zeroBits]
          rw [← hzlen]
          exact SigTrie.insert_hasDepth zeroBits (0, 0) .empty (SigTrie.hasDepth_empty _)
        obtain ⟨htrieDepth, htrieMono, htrieA⟩ :=
          buildTrieA_sound c.hasCommon limM c.quadsL.length 0 allQTT _ trieA haRowLen hinit_depth htrie
        have h00_mem : (0, 0) ∈ trieA.lookup zeroBits :=
          htrieMono zeroBits (0, 0) (SigTrie.mem_lookup_insert_self zeroBits (0, 0) .empty (SigTrie.hasDepth_empty _))
        -- Helper: `sig4 p1 p2` computes the deg4 signature of `certQTilde c p1 * certQTilde c p2` on `c.quadsL`.
        let sig4 (p1 p2 : Nat) : List Bool :=
          c.quadsL.map fun q =>
            deg4Packed (xorList (certQtP c) p1 0) (xorList (certQtP c) p2 0)
              (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)
        have hsig_eq_allQTT : ∀ p1 p2 (hp1 : p1 < 2 ^ kDim), p2 < 2 ^ kDim →
            (allQTT[p1]'(by rw [haLen]; exact hp1)).map (·.testBit p2) = sig4 p1 p2 :=
          fun p1 p2 hp1 hp2 => haSig p1 p2 hp1 hp2
        have hsig_all_false_iff : ∀ bs : List Bool, bs.length = c.quadsL.length →
            (bs.all (· == false) = true ↔ bs = zeroBits) := by
          intro bs hlen
          constructor
          · intro hall
            apply List.ext_getElem (by simp [zeroBits, hlen])
            intro i h1 h2
            have hi := List.all_eq_true.mp hall _ (List.getElem_mem h1)
            simpa [zeroBits] using hi
          · rintro rfl; simp [zeroBits]
        -- Helper: `deg4` of `(certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2)` matches `sig4 p1 p2`.
        have hdeg4_prod : ∀ p1 p2 (l1 l2 : Fin c.d → ZMod 2) qIdx (hq : qIdx < c.quadsL.length),
            let q := c.quadsL[qIdx]'hq
            have hord := List.all_eq_true.mp hQuadsL q (List.getElem_mem hq)
            let a : Fin c.d := ⟨q &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            let b : Fin c.d := ⟨(q >>> 4) &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            let cc : Fin c.d := ⟨(q >>> 8) &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            let e : Fin c.d := ⟨(q >>> 12) &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) ((certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2)) =
            if (sig4 p1 p2)[qIdx]'(by simp [sig4, hq]) then 1 else 0 := by
          intro p1 p2 l1 l2 qIdx hq q hord a b cc e
          have hord' := hord
          simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord'
          rcases hord' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
          have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
            have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
            have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
            have h3 : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
            have h4 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
            have h5 : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
            have h6 : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
            simp [h1, h2, h3, h4, h5, h6]
          rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
          have h1 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (certQTilde c p1 * linForm l2) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
              (polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c p1) (linForm_mem_polySubspace_one l2) (by omega : 2 + 1 ≤ 3))
          have h2 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (linForm l1 * certQTilde c p2) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one l1) (certQTilde_mem_polySubspace c p2) (by omega : 1 + 2 ≤ 3))
          have h3 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (linForm l1 * linForm l2) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one l1) (linForm_mem_polySubspace_one l2) (by omega : 1 + 1 ≤ 3))
          rw [h1, h2, h3, add_zero, add_zero, add_zero,
              anfCoeffAt_certQTilde_mul_deg4 c p1 p2 (show a.val < b.val from hab) (show b.val < cc.val from hbc) (show cc.val < e.val from hce),
              row4QQ_testBit (show b.val < c.d by omega) (show cc.val < c.d by omega) (show e.val < c.d by omega)]
          simp [sig4, a, b, cc, e, q]
        have hsig_match : sig4 x1 x2 = if γ = 1 then sig4 a1 a2 else zeroBits := by
          apply List.ext_getElem (by split_ifs <;> simp [sig4, zeroBits])
          intro qIdx h1 h2
          have hq : qIdx < c.quadsL.length := by simpa [sig4] using h1
          set q := c.quadsL[qIdx]'hq
          have hord := List.all_eq_true.mp hQuadsL q (List.getElem_mem hq)
          have hord' := hord
          simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord'
          rcases hord' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
          set a : Fin c.d := ⟨q &&& 15, by omega⟩
          set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
          set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
          set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
          have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
            have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
            have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
            have h3 : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
            have h4 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
            have h5 : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
            have h6 : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
            simp [h1, h2, h3, h4, h5, h6]
          have hcoef := congrArg (anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))) hmain
          rw [map_add, map_smul, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (hA_le_P2 hf'A), zero_add,
              hdeg4_prod x1 x2 lx1 lx2 qIdx hq, hdeg4_prod a1 a2 la1 la2 qIdx hq] at hcoef
          rcases z2_eq_zero_or_one γ with rfl | rfl
          · simp only [zero_smul] at hcoef
            have hne01 : (0 : ZMod 2) ≠ 1 := by decide
            simp only [hne01, ↓reduceIte, zeroBits, List.getElem_map]
            cases hb : (sig4 x1 x2)[qIdx]'h1
            · rfl
            · rw [hb] at hcoef; exact absurd hcoef (by decide)
          · simp only [one_smul, ↓reduceIte] at hcoef ⊢
            cases hx_b : (sig4 x1 x2)[qIdx]'h1 <;> cases ha_b : (sig4 a1 a2)[qIdx]'(by simp [sig4, hq])
            · rfl
            · rw [hx_b, ha_b] at hcoef; exact absurd hcoef (by decide)
            · rw [hx_b, ha_b] at hcoef; exact absurd hcoef (by decide)
            · rfl
        have hsig_zero_left : ∀ p2, sig4 0 p2 = zeroBits := fun p2 => by
          apply List.ext_getElem (by simp [sig4, zeroBits])
          intro i h1 h2
          have hx0 : xorList (certQtP c) 0 0 = 0 := by cases certQtP c <;> rfl
          simp [sig4, zeroBits, hx0, deg4Packed_zero_left]
        -- Helper to kill a `deg_3` equation `∑ j, certQTilde c (1 <<< j) * linForm (M j) = h + linForm u1 * linForm v1 + linForm u2 * linForm v2`
        -- whenever `M j0` is one of `u1`, `u2`, `u1 + u2`, or `v1 + v2`.
        have hkill_ker0_two : ∀ (M : Fin mDim → (Fin c.d → ZMod 2)) (h : F2Fun c.d)
            (u1 v1 u2 v2 : Fin c.d → ZMod 2),
            h ∈ certAmbientSubspace c →
            (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (M j)) =
              h + linForm u1 * linForm v1 + linForm u2 * linForm v2 →
            (∃ j : Fin mDim, M j = u1 ∨ M j = u2 ∨ M j = u1 + u2 ∨ M j = v1 + v2) →
            h ∈ certQtrapSpace c := by
          intro M h u1 v1 u2 v2 hhA hsum ⟨j0, hj0⟩
          have hP2 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ polySubspace c.d 2 := by
            rw [hsum]
            exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hhA)
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega)))
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
          obtain ⟨hv, hMlps⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps M hP2
          set v0 := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (M j)
          have hhvA : h + v0 ∈ certAmbientSubspace c := Submodule.add_mem _ hhA (certQtrapSpace_le_ambient c hv)
          have hhv_eq : h + v0 = linForm u1 * linForm v1 + linForm u2 * linForm v2 := by
            simp only [v0, hsum]
            have hhh : h + h = 0 := f2fun_add_self h
            calc h + (h + linForm u1 * linForm v1 + linForm u2 * linForm v2)
                = (h + h) + (linForm u1 * linForm v1 + linForm u2 * linForm v2) := by ring
              _ = _ := by rw [hhh, zero_add]
          have halt : altMat (h + v0) = wedgeMat u1 v1 + wedgeMat u2 v2 := by
            rw [hhv_eq, altMat_add, altMat_linForm_mul_linForm, altMat_linForm_mul_linForm]
          have hhvT : h + v0 ∈ certQtrapSpace c := by
            have hmj := hMlps j0
            rcases hj0 with he | he | he | he
            · rw [he] at hmj
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt hmj
            · rw [he] at hmj
              rw [add_comm (wedgeMat u1 v1)] at halt
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt hmj
            · rw [he] at hmj
              rw [wedgeMat_sum_rewrite] at halt
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt hmj
            · rw [he] at hmj
              have halt2 : altMat (h + v0) = wedgeMat (v1 + v2) u1 + wedgeMat v2 (u1 + u2) := by
                rw [halt, wedgeMat_symm u1 v1, wedgeMat_symm u2 v2, wedgeMat_sum_rewrite]
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt2 hmj
          have hh_eq : h = (h + v0) + v0 := by rw [add_assoc, f2fun_add_self, add_zero]
          exact hh_eq ▸ Submodule.add_mem _ hhvT hv
        -- Helper: when `sig4 a1 a2 = zeroBits`, `Aprod` expands into `∑ j, Q_j * M_A j + la1 * la2` with an index `jA`
        -- where `M_A jA = la1`!
        have hA_deg3_of_sig0 : sig4 a1 a2 = zeroBits →
            ∃ (MA : Fin mDim → (Fin c.d → ZMod 2)) (jA : Fin mDim),
              MA jA = la1 ∧
              Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) + linForm la1 * linForm la2 := by
          intro hsigA0
          rcases ha_norm with ⟨ha1_0, ha2_pos_imp⟩ | ⟨ha1_pos, ha12, ha2xor⟩
          · subst ha1_0
            have ha2_ne0 : a2 ≠ 0 := by
              intro ha2_0; subst ha2_0
              apply hgNotP2
              have hA0 : Aprod = linForm la1 * linForm la2 := by simp [Aprod, certQTilde_zero]
              have hg_eq : (certQTilde c uIdx + linForm lu + constFun cu) *
                  (certQTilde c vIdx + linForm lv + constFun cv) = Aprod + (vg0 + vg1) := by
                rw [hmul_uv, hnorm_uv]; ring
              rw [hg_eq, hA0]
              exact Submodule.add_mem _
                (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
                (hA_le_P2 (certQtrapSpace_le_ambient c (Submodule.add_mem _ hvg0 hvg1)))
            have hbit_ex : ∃ j : Fin mDim, a2.testBit j.val = true := by
              by_contra hnone; push Not at hnone; apply ha2_ne0
              apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
              by_cases hk : k < mDim
              · exact Bool.eq_false_iff.mpr (hnone ⟨k, hk⟩)
              · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha2_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            rcases hbit_ex with ⟨jA, hjA⟩
            refine ⟨fun j => if a2.testBit j.val then la1 else 0, jA, by simp [hjA], ?_⟩
            simp only [Aprod, certQTilde_zero, zero_add, mul_add, certQTilde_lt_qstar_sum c ha2_lt,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [linForm_zero, mul_comm]
          · have hres := htrieA a1 a2 (by omega) ha1_pos (by rw [hlimM_eq]; exact ha1_lt)
              (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha12 (by rw [hlimM_eq]; exact ha2_lt) ha2xor
            simp only [Nat.sub_zero] at hres
            rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                hsigA0] at hres
            have hzf : zeroBits.all (· == false) = true := by simp [zeroBits]
            rcases hres with ⟨_, hcom, rfl, rfl⟩ | ⟨hbad, _⟩
            · obtain ⟨hlen2, h12, _⟩ := certQTilde_common_mul c hd hokRk2 hcom hokCommon
              set b1 := (c.rk2Basis[1]'(by omega)).2.2
              let MA : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                if j.val = 0 then natToVec c.d b1 + la2 else if j.val = 1 then la1 else 0
              refine ⟨MA, ⟨1, by omega⟩, by simp [MA], ?_⟩
              have hsum : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) =
                  certQTilde c 1 * linForm (natToVec c.d b1 + la2) + certQTilde c 2 * linForm la1 := by
                have hsplit : ∀ j : Fin mDim,
                    certQTilde c (1 <<< j.val) * linForm (MA j) =
                    (if j = ⟨0, by omega⟩ then certQTilde c 1 * linForm (natToVec c.d b1 + la2) else 0) +
                    (if j = ⟨1, by omega⟩ then certQTilde c 2 * linForm la1 else 0) := fun j => by
                  by_cases h0 : j = ⟨0, by omega⟩
                  · subst h0; have hne : (⟨0, by omega⟩ : Fin mDim) ≠ ⟨1, by omega⟩ := by intro h; simp at h
                    simp [MA, hne]
                  · by_cases h1 : j = ⟨1, by omega⟩
                    · subst h1; simp [MA, h0]
                    · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
                      have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                      simp [MA, hv0, hv1, h0, h1, linForm_zero]
                simp_rw [hsplit, Finset.sum_add_distrib]
                rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h),
                    Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
                simp
              rw [hsum, linForm_add, mul_add, ← h12]
              simp only [Aprod]; ring
            · rw [hzf] at hbad; exact absurd hbad (by decide)
        -- Helper: split `certQTilde c idx * linForm l` into `qp` + `qstar` parts.
        -- Now case-split on the 3 main branches of `(x1, x2)`!
        rcases hx_norm with ⟨hx1_0, _⟩ | ⟨hx1_pos, hx12, hx2xor⟩
        · -- BRANCH 1: `x1 = 0`, so `Xprod = linForm lx1 * (certQTilde c x2 + linForm lx2)`.
          subst hx1_0
          have hsigX0 : sig4 0 x2 = zeroBits := hsig_zero_left x2
          rw [hsigX0] at hsig_match
          set qpIdx := x2 >>> mDim
          have hqp_lt : qpIdx < 2 ^ c.qprimeBasis.length := by
            have hk_eq : kDim = mDim + c.qprimeBasis.length := by simp [kDim, certQtP, certQstarP, certQprimeP, mDim]
            rw [show qpIdx = x2 >>> mDim from rfl, Nat.shiftRight_eq_div_pow,
                Nat.div_lt_iff_lt_mul (Nat.two_pow_pos mDim), ← Nat.pow_add, add_comm, ← hk_eq]
            exact hx2_lt
          have hX_exp : Xprod = quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
              (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) +
              linForm lx1 * linForm lx2 := by
            simp only [Xprod, certQTilde_zero, zero_add, mul_add, certQTilde_split c x2]
            have hsum_eq : linForm lx1 * (∑ j : Fin mDim, if x2.testBit j.val then certQTilde c (1 <<< j.val) else 0) =
                ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [linForm_zero, mul_comm]
            rw [hsum_eq, mul_comm (linForm lx1) (quadFunOfAlt _)]
            simp only [qpIdx]; ring
          rcases z2_eq_zero_or_one γ with rfl | rfl
          · -- Subcase 1a: `γ = 0`.
            simp only [zero_smul, add_zero] at hmain
            by_cases hqp0 : qpIdx = 0
            · have hx0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
              rw [hqp0, hx0, natToAltMat_zero, quadFunOfAlt_zero, zero_mul, zero_add] at hX_exp
              let Mx : Fin mDim → (Fin c.d → ZMod 2) := fun j => if x2.testBit j.val then lx1 else 0
              have hsum_eq : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) =
                  f' + linForm lx1 * linForm lx2 := by
                have h1 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                    linForm lx1 * linForm lx2 = f' := hX_exp.symm.trans hmain
                have h2 := congrArg (· + linForm lx1 * linForm lx2) h1
                simpa only [add_assoc, f2fun_add_self, add_zero] using h2
              have hP2 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) ∈ polySubspace c.d 2 := by
                rw [hsum_eq]; exact Submodule.add_mem _ (hA_le_P2 hf'A)
                  (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
              obtain ⟨hv0, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps Mx hP2
              set v0 := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)
              have hfvA : f' + v0 ∈ certAmbientSubspace c := Submodule.add_mem _ hf'A (certQtrapSpace_le_ambient c hv0)
              have hfv_eq : f' + v0 = linForm lx1 * linForm lx2 := by
                rw [show v0 = f' + linForm lx1 * linForm lx2 from hsum_eq, ← add_assoc, f2fun_add_self, zero_add]
              have hfvT := cert_kill_rk2 c hRk2Eq hQstarLe hfvA (by rw [hfv_eq, altMat_linForm_mul_linForm])
              exact (show f' = (f' + v0) + v0 by rw [add_assoc, f2fun_add_self, add_zero]) ▸ Submodule.add_mem _ hfvT hv0
            · have heq_qp : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                  (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) =
                  f' + linForm lx1 * linForm lx2 + linForm 0 * linForm 0 := by
                have h1 : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                    (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) +
                    linForm lx1 * linForm lx2 = f' := hX_exp.symm.trans hmain
                have h2 := congrArg (· + linForm lx1 * linForm lx2) h1
                simpa only [linForm_zero, mul_zero, add_zero, add_assoc, f2fun_add_self] using h2
              exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                (Nat.pos_of_ne_zero hqp0) hqp_lt lx1 lx2 0 0 _ hf'A heq_qp
          · -- Subcase 1b: `γ = 1`.
            simp only [one_smul, ↓reduceIte] at hmain hsig_match
            obtain ⟨MA, jA, hMAjA, hA_exp⟩ := hA_deg3_of_sig0 hsig_match.symm
            let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j => (if x2.testBit j.val then lx1 else 0) + MA j
            have hsum_tot : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
              have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA_exp))
              have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                  (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) +
                  (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by simp only [Mtot, linForm_add, mul_add]
              rw [hsplit]
              have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                  linForm lx1 * linForm lx2)) h1
              set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)
              set Lx := linForm lx1 * linForm lx2
              have hSA : SA + SA = 0 := f2fun_add_self SA
              have hLx : Lx + Lx = 0 := f2fun_add_self Lx
              calc quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                    ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) + SA)
                  = (quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) + Lx) +
                    (SA + Lx) := by
                      calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                        _ = _ := by ring
                _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
            by_cases hqp0 : qpIdx = 0
            · have hx0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
              rw [hqp0, hx0, natToAltMat_zero, quadFunOfAlt_zero, zero_mul, zero_add] at hsum_tot
              refine hkill_ker0_two Mtot f' lx1 lx2 la1 la2 hf'A hsum_tot ⟨jA, ?_⟩
              simp only [Mtot, hMAjA]
              cases x2.testBit jA.val
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (Or.inl rfl))
            · exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                (Nat.pos_of_ne_zero hqp0) hqp_lt lx1 lx2 la1 la2 Mtot hf'A hsum_tot
        · -- `0 < x1 < x2 < x1 ^^^ x2 < 2 ^ kDim`: split on `x2 < 2 ^ mDim` (Branch 2) vs `2 ^ mDim ≤ x2` (Branch 3)!
          by_cases hx2_M : x2 < 2 ^ mDim
          · -- BRANCH 2: `x1, x2 < 2 ^ mDim` (both in `Q*`).
            have hx1_M : x1 < 2 ^ mDim := by omega
            have hresX := htrieA x1 x2 (by omega) hx1_pos (by rw [hlimM_eq]; exact hx1_M)
              (by rw [haLen]; omega) hx12 (by rw [hlimM_eq]; exact hx2_M) hx2xor
            simp only [Nat.sub_zero] at hresX
            rw [hsig_eq_allQTT x1 x2 hx1_lt hx2_lt] at hresX
            rcases hresX with ⟨hsigX_allf, hcom, rfl, rfl⟩ | ⟨hsigX_ne0, hx_in_trie⟩
            · -- Subcase 2a: `sig4 1 2 = zeroBits` and `hasCommon = true`.
              have hsigX0 : sig4 1 2 = zeroBits := (hsig_all_false_iff _ (by simp [sig4])).mp hsigX_allf
              rw [hsigX0] at hsig_match
              obtain ⟨hlen2, h12, _⟩ := certQTilde_common_mul c hd hokRk2 hcom hokCommon
              set b1 := (c.rk2Basis[1]'(by omega)).2.2
              let Mx : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                if j.val = 0 then natToVec c.d b1 + lx2 else if j.val = 1 then lx1 else 0
              have hX_exp : Xprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                  linForm lx1 * linForm lx2 := by
                have hsum : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) =
                    certQTilde c 1 * linForm (natToVec c.d b1 + lx2) + certQTilde c 2 * linForm lx1 := by
                  have hsplit : ∀ j : Fin mDim,
                      certQTilde c (1 <<< j.val) * linForm (Mx j) =
                      (if j = ⟨0, by omega⟩ then certQTilde c 1 * linForm (natToVec c.d b1 + lx2) else 0) +
                      (if j = ⟨1, by omega⟩ then certQTilde c 2 * linForm lx1 else 0) := fun j => by
                    by_cases h0 : j = ⟨0, by omega⟩
                    · subst h0; have hne : (⟨0, by omega⟩ : Fin mDim) ≠ ⟨1, by omega⟩ := by intro h; simp at h
                      simp [Mx, hne]
                    · by_cases h1 : j = ⟨1, by omega⟩
                      · subst h1; simp [Mx, h0]
                      · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
                        have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                        simp [Mx, hv0, hv1, h0, h1, linForm_zero]
                  simp_rw [hsplit, Finset.sum_add_distrib]
                  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h),
                      Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
                  simp
                rw [hsum, linForm_add, mul_add, ← h12]
                simp only [Xprod]; ring
              rcases z2_eq_zero_or_one γ with rfl | rfl
              · simp only [zero_smul, add_zero] at hmain
                have hsum_eq : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) =
                    f' + linForm lx1 * linForm lx2 := by
                  have h1 := hX_exp.symm.trans hmain
                  have h2 := congrArg (· + linForm lx1 * linForm lx2) h1
                  simpa only [add_assoc, f2fun_add_self, add_zero] using h2
                have hP2 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) ∈ polySubspace c.d 2 := by
                  rw [hsum_eq]; exact Submodule.add_mem _ (hA_le_P2 hf'A)
                    (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
                obtain ⟨hv0, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps Mx hP2
                set v0 := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)
                have hfvA : f' + v0 ∈ certAmbientSubspace c := Submodule.add_mem _ hf'A (certQtrapSpace_le_ambient c hv0)
                have hfv_eq : f' + v0 = linForm lx1 * linForm lx2 := by
                  rw [show v0 = f' + linForm lx1 * linForm lx2 from hsum_eq, ← add_assoc, f2fun_add_self, zero_add]
                have hfvT := cert_kill_rk2 c hRk2Eq hQstarLe hfvA (by rw [hfv_eq, altMat_linForm_mul_linForm])
                exact (show f' = (f' + v0) + v0 by rw [add_assoc, f2fun_add_self, add_zero]) ▸ Submodule.add_mem _ hfvT hv0
              · simp only [one_smul, ↓reduceIte] at hmain hsig_match
                obtain ⟨MA, jA, hMAjA, hA_exp⟩ := hA_deg3_of_sig0 hsig_match.symm
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j => Mx j + MA j
                have hsum_tot : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                  have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA_exp))
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => by simp only [Mtot, linForm_add, mul_add]
                  rw [hsplit]
                  have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                      linForm lx1 * linForm lx2)) h1
                  set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)
                  set Lx := linForm lx1 * linForm lx2
                  have hSA : SA + SA = 0 := f2fun_add_self SA
                  have hLx : Lx + Lx = 0 := f2fun_add_self Lx
                  calc (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + SA
                      = ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + Lx) + (SA + Lx) := by
                          calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                            _ = _ := by ring
                    _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                    _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                    _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
                -- Check `j = 1`! Notice `MA ⟨1, _⟩` is EITHER `la1` or `0` (Wait: inspect `a1 = 0` vs `a1 = 1, a2 = 2` directly!).
                -- Actually let's check both possibilities for `a1, a2` cleanly!
                rcases ha_norm with ⟨ha1_0, _⟩ | ⟨ha1_pos, ha12, ha2xor⟩
                · subst ha1_0
                  let MA0 : Fin mDim → (Fin c.d → ZMod 2) := fun j => if a2.testBit j.val then la1 else 0
                  have hA0 : Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)) + linForm la1 * linForm la2 := by
                    simp only [Aprod, certQTilde_zero, zero_add, mul_add, certQTilde_lt_qstar_sum c ha2_lt, Finset.mul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => by dsimp only [MA0]; split_ifs <;> simp [linForm_zero, mul_comm]
                  let Mtot0 : Fin mDim → (Fin c.d → ZMod 2) := fun j => Mx j + MA0 j
                  have hsum0 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot0 j)) =
                      f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                    have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA0))
                    have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot0 j)) =
                        (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                        (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun j _ => by simp only [Mtot0, linForm_add, mul_add]
                    rw [hsplit]
                    have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)) +
                        linForm lx1 * linForm lx2)) h1
                    set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)
                    set Lx := linForm lx1 * linForm lx2
                    have hSA : SA + SA = 0 := f2fun_add_self SA
                    have hLx : Lx + Lx = 0 := f2fun_add_self Lx
                    calc (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + SA
                        = ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + Lx) + (SA + Lx) := by
                            calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                              _ = _ := by ring
                      _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                      _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                      _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
                  refine hkill_ker0_two Mtot0 f' lx1 lx2 la1 la2 hf'A hsum0 ⟨⟨1, by omega⟩, ?_⟩
                  simp only [Mtot0, Mx, MA0]
                  cases a2.testBit 1
                  · exact Or.inl (by simp)
                  · exact Or.inr (Or.inr (Or.inl (by simp)))
                · have hresA := htrieA a1 a2 (by omega) ha1_pos (by rw [hlimM_eq]; exact ha1_lt)
                    (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha12 (by rw [hlimM_eq]; exact ha2_lt) ha2xor
                  simp only [Nat.sub_zero] at hresA
                  rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                      ← hsig_match] at hresA
                  have hzf : zeroBits.all (· == false) = true := by simp [zeroBits]
                  rcases hresA with ⟨_, _, rfl, rfl⟩ | ⟨hbad, _⟩
                  · let MA1 : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                      if j.val = 0 then natToVec c.d b1 + la2 else if j.val = 1 then la1 else 0
                    have hA1 : Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) + linForm la1 * linForm la2 := by
                      have hsum : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) =
                          certQTilde c 1 * linForm (natToVec c.d b1 + la2) + certQTilde c 2 * linForm la1 := by
                        have hsplit : ∀ j : Fin mDim,
                            certQTilde c (1 <<< j.val) * linForm (MA1 j) =
                            (if j = ⟨0, by omega⟩ then certQTilde c 1 * linForm (natToVec c.d b1 + la2) else 0) +
                            (if j = ⟨1, by omega⟩ then certQTilde c 2 * linForm la1 else 0) := fun j => by
                          by_cases h0 : j = ⟨0, by omega⟩
                          · subst h0; have hne : (⟨0, by omega⟩ : Fin mDim) ≠ ⟨1, by omega⟩ := by intro h; simp at h
                            simp [MA1, hne]
                          · by_cases h1 : j = ⟨1, by omega⟩
                            · subst h1; simp [MA1, h0]
                            · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
                              have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                              simp [MA1, hv0, hv1, h0, h1, linForm_zero]
                        simp_rw [hsplit, Finset.sum_add_distrib]
                        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h),
                            Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
                        simp
                      rw [hsum, linForm_add, mul_add, ← h12]; simp only [Aprod]; ring
                    let Mtot1 : Fin mDim → (Fin c.d → ZMod 2) := fun j => Mx j + MA1 j
                    have hsum1 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot1 j)) =
                        f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                      have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA1))
                      have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot1 j)) =
                          (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                          (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun j _ => by simp only [Mtot1, linForm_add, mul_add]
                      rw [hsplit]
                      have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) +
                          linForm lx1 * linForm lx2)) h1
                      set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)
                      set Lx := linForm lx1 * linForm lx2
                      have hSA : SA + SA = 0 := f2fun_add_self SA
                      have hLx : Lx + Lx = 0 := f2fun_add_self Lx
                      calc (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + SA
                          = ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + Lx) + (SA + Lx) := by
                              calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                                _ = _ := by ring
                        _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                        _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                        _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
                    refine hkill_ker0_two Mtot1 f' lx1 lx2 la1 la2 hf'A hsum1 ⟨⟨1, by omega⟩, ?_⟩
                    exact Or.inr (Or.inr (Or.inl (by simp [Mtot1, Mx, MA1])))
                  · rw [hzf] at hbad; exact absurd hbad (by decide)
            · -- Subcase 2b: `sig4 x1 x2 ≠ zeroBits`.
              have hsigX_ne_z : sig4 x1 x2 ≠ zeroBits := fun h => by
                rw [h] at hsigX_ne0; simp [zeroBits] at hsigX_ne0
              have hγ1 : γ = 1 := by
                rcases z2_eq_zero_or_one γ with rfl | rfl
                · have hne01 : (0 : ZMod 2) ≠ 1 := by decide
                  simp only [hne01, ↓reduceIte] at hsig_match
                  exact absurd hsig_match hsigX_ne_z
                · rfl
              subst hγ1
              simp only [one_smul, ↓reduceIte] at hmain hsig_match
              have ha_nz : 0 < a1 ∧ a1 < a2 ∧ a2 < a1 ^^^ a2 := by
                rcases ha_norm with ⟨rfl, _⟩ | h
                · rw [hsig_zero_left] at hsig_match; exact absurd hsig_match hsigX_ne_z
                · exact h
              have hresA := htrieA a1 a2 (by omega) ha_nz.1 (by rw [hlimM_eq]; exact ha1_lt)
                (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha_nz.2.1 (by rw [hlimM_eq]; exact ha2_lt) ha_nz.2.2
              simp only [Nat.sub_zero] at hresA
              rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                  ← hsig_match] at hresA
              have ha_in_trie : (a1, a2) ∈ trieA.lookup (sig4 x1 x2) := by
                rcases hresA with ⟨hbad, _⟩ | ⟨_, hmem⟩
                · rw [hsigX_ne0] at hbad; exact absurd hbad (by decide)
                · exact hmem
              by_cases hsame : (x1, x2) = (a1, a2)
              · -- Sub-subcase 2b-i: `(x1, x2) = (a1, a2)`.
                simp only [Prod.mk.injEq] at hsame
                rcases hsame with ⟨rfl, rfl⟩
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  (if x1.testBit j.val then lx2 + la2 else 0) + (if x2.testBit j.val then lx1 + la1 else 0)
                have hsum_tot : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                  have hexp : Xprod + Aprod =
                      certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1) +
                      linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                    simp only [Xprod, Aprod, linForm_add]
                    have hq12 := f2fun_add_self (certQTilde c x1 * certQTilde c x2)
                    calc (certQTilde c x1 + linForm lx1) * (certQTilde c x2 + linForm lx2) +
                          (certQTilde c x1 + linForm la1) * (certQTilde c x2 + linForm la2)
                        = (certQTilde c x1 * certQTilde c x2 + certQTilde c x1 * certQTilde c x2) +
                          certQTilde c x1 * (linForm lx2 + linForm la2) +
                          certQTilde c x2 * (linForm lx1 + linForm la1) +
                          linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by ring
                      _ = _ := by rw [hq12, zero_add]
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1) := by
                    rw [certQTilde_lt_qstar_sum c hx1_M, certQTilde_lt_qstar_sum c hx2_M,
                        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    · by_cases h : x1.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                    · by_cases h : x2.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                  rw [hsplit]
                  have h1 : Xprod + Aprod = f' := by
                    rw [hmain, add_assoc, f2fun_add_self, add_zero]
                  rw [hexp] at h1
                  have h2 := congrArg (· + (linForm lx1 * linForm lx2 + linForm la1 * linForm la2)) h1
                  set L := linForm lx1 * linForm lx2 + linForm la1 * linForm la2
                  have hLL : L + L = 0 := f2fun_add_self L
                  calc certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1)
                      = (certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1) +
                          linForm lx1 * linForm lx2 + linForm la1 * linForm la2) + L := by
                          calc _ = _ + (L + L) := by rw [hLL, add_zero]
                            _ = _ := by simp only [L]; ring
                    _ = f' + L := h2
                    _ = f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by simp only [L]; ring
                have hdiff_bit : ∃ j : Fin mDim, x1.testBit j.val ≠ x2.testBit j.val := by
                  by_contra hall; push Not at hall
                  have heq_x : x1 = x2 := by
                    apply Nat.eq_of_testBit_eq; intro k
                    by_cases hk : k < mDim
                    · exact hall ⟨k, hk⟩
                    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx1_M (Nat.pow_le_pow_right (by omega) (by omega))),
                          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx2_M (Nat.pow_le_pow_right (by omega) (by omega)))]
                  omega
                rcases hdiff_bit with ⟨j0, hj0⟩
                refine hkill_ker0_two Mtot f' lx1 lx2 la1 la2 hf'A hsum_tot ⟨j0, ?_⟩
                simp only [Mtot]
                cases h1 : x1.testBit j0.val <;> cases h2 : x2.testBit j0.val
                · exact absurd (h1.trans h2.symm) hj0
                · exact Or.inr (Or.inr (Or.inl (by simp)))
                · exact Or.inr (Or.inr (Or.inr (by simp)))
                · exact absurd (h1.trans h2.symm) hj0
              · -- Sub-subcase 2b-ii: `(x1, x2) ≠ (a1, a2)`, valid `hasCommon` collision!
                have hcoll := SigTrie.validQstar_sound hvq (sig4 x1 x2) hx_in_trie ha_in_trie hsame
                have hex_r : c.hasCommon = true ∧
                    ∃ r1 r2 r3 r4,
                      1 ≤ r1 ∧ r1 ≤ 3 ∧ 1 ≤ r4 ∧ r4 ≤ 3 ∧ r1 ≠ r4 ∧
                      (r1 = a1 ∨ r1 = a2 ∨ r1 = a1 ^^^ a2) ∧
                      (r2 = a1 ∨ r2 = a2 ∨ r2 = a1 ^^^ a2) ∧ r1 ≠ r2 ∧
                      (r1 = x1 ∨ r1 = x2 ∨ r1 = x1 ^^^ x2) ∧
                      (r3 = x1 ∨ r3 = x2 ∨ r3 = x1 ^^^ x2) ∧ r1 ≠ r3 ∧
                      r3 = r2 ^^^ r4 := by
                  rcases hcoll with h1 | h2
                  · obtain ⟨hcom, r1, r3, r2, r4, h1a, h1b, h4a, h4b, h14, h1x, h3x, h13, h1a', h2a', h12, h2eq⟩ :=
                      isValidQstarColl_sound (by omega) (by omega) ⟨hx1_pos, by omega⟩ ⟨ha_nz.1, by omega⟩ h1
                    exact ⟨hcom, r1, r2, r3, r4, h1a, h1b, h4a, h4b, h14, h1a', h2a', h12, h1x, h3x, h13,
                      by rw [h2eq, nat_xor_cancel_right]⟩
                  · exact isValidQstarColl_sound (by omega) (by omega) ⟨ha_nz.1, by omega⟩ ⟨hx1_pos, by omega⟩ h2
                rcases hex_r with ⟨hcom, r1, r2, r3, r4, hr1a, hr1b, hr4a, hr4b, hr14,
                  hr1_A, hr2_A, hr12, hr1_X, hr3_X, hr13, hr3_eq⟩
                obtain ⟨hlen2, h12_mul, hr14_mul⟩ := certQTilde_common_mul c hd hokRk2 hcom hokCommon
                set b1 := (c.rk2Basis[1]'(by omega)).2.2
                obtain ⟨vc, hvc, hmul_r14⟩ := hr14_mul r1 r4 hr1a hr1b hr4a hr4b hr14
                obtain ⟨lA1, lA2, vA, hvA, hA_ch⟩ := plane_change_mod_qtrap c a1 a2 r1 r2 hr12 hr1_A hr2_A la1 la2
                obtain ⟨lX1, lX2, vX, hvX, hX_ch⟩ := plane_change_mod_qtrap c x1 x2 r1 r3 hr13 hr1_X hr3_X lx1 lx2
                have hr1_lt : r1 < 2 ^ mDim := by
                  rcases hr1_A with rfl | rfl | rfl
                  · exact ha1_lt
                  · exact ha2_lt
                  · exact Nat.xor_lt_two_pow ha1_lt ha2_lt
                have hr2_lt : r2 < 2 ^ mDim := by
                  rcases hr2_A with rfl | rfl | rfl
                  · exact ha1_lt
                  · exact ha2_lt
                  · exact Nat.xor_lt_two_pow ha1_lt ha2_lt
                have hr4_lt : r4 < 2 ^ mDim := by
                  have h4le : 4 ≤ 2 ^ mDim := by
                    calc 4 = 2 ^ 2 := by norm_num
                      _ ≤ 2 ^ mDim := Nat.pow_le_pow_right (by omega) hlen2
                  omega
                have hr2_ge4 : 4 ≤ r2 := by
                  by_contra hlt4
                  -- `r1, r2 ∈ {1, 2, 3}` and `r1 ≠ r2`, so `{r1, r2, r1 ^^^ r2} = {1, 2, 3}`, forcing `(a1, a2) = (1, 2)`!
                  have hr2_pos : 0 < r2 := by
                    rcases hr2_A with rfl | rfl | rfl
                    · exact ha_nz.1
                    · omega
                    · have : a1 ≠ a2 := by omega
                      by_contra h0; exact this (nat_xor_eq_zero_iff.mp (by omega))
                  have ha_in3 : a1 < 4 ∧ a2 < 4 := by
                    have hsub : ∀ z, (z = a1 ∨ z = a2 ∨ z = a1 ^^^ a2) → z = r1 ∨ z = r2 ∨ z = r1 ^^^ r2 := by
                      intro z hz
                      rcases hr1_A with rfl | rfl | rfl <;> rcases hr2_A with rfl | rfl | rfl <;>
                        rcases hz with rfl | rfl | rfl <;>
                        first | exact absurd rfl hr12 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                          exact Or.inr (Or.inr rfl) |
                          (right; right; simp [Nat.xor_comm, nat_xor_cancel_left])
                    have hr12_lt : r1 ^^^ r2 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
                    constructor
                    · rcases hsub a1 (Or.inl rfl) with rfl | rfl | rfl <;> omega
                    · rcases hsub a2 (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> omega
                  have ha12_eq : a1 = 1 ∧ a2 = 2 := by
                    have h1 : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
                    have h2 : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
                    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
                      subst h1 <;> subst h2 <;> simp at ha_nz ⊢
                  rw [ha12_eq.1, ha12_eq.2] at hsig_match
                  -- Now `sig4 1 2 = zeroBits`, contradicting `hsigX_ne_z`!
                  apply hsigX_ne_z
                  rw [hsig_match]
                  apply List.ext_getElem (by simp [sig4, zeroBits])
                  intro qIdx h1 h2
                  have hq : qIdx < c.quadsL.length := by simpa [sig4] using h1
                  have hdeg4 := hdeg4_prod 1 2 0 0 qIdx hq
                  simp only [linForm_zero, add_zero, h12_mul] at hdeg4
                  set q := c.quadsL[qIdx]'hq
                  have hord := List.all_eq_true.mp hQuadsL q (List.getElem_mem hq)
                  have hord' := hord
                  simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord'
                  rcases hord' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
                  set a : Fin c.d := ⟨q &&& 15, by omega⟩
                  set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
                  set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
                  set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
                  have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
                    have h1' : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
                    have h2' : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
                    have h3' : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
                    have h4' : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
                    have h5' : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
                    have h6' : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
                    simp [h1', h2', h3', h4', h5', h6']
                  have h0 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
                      (certQTilde c 1 * linForm (natToVec c.d b1)) = 0 :=
                    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
                      (polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c 1) (linForm_mem_polySubspace_one _) (by omega : 2 + 1 ≤ 3))
                  rw [h0] at hdeg4
                  simp only [zeroBits, List.getElem_map]
                  cases hb : (sig4 1 2)[qIdx]'h1
                  · rfl
                  · rw [hb] at hdeg4; exact absurd hdeg4 (by decide)
                -- Now `4 ≤ r2 < 2 ^ mDim`, so `r2` has a set bit `j2 ≥ 2`!
                have hj2_ex : ∃ j2 : Fin mDim, 2 ≤ j2.val ∧ r2.testBit j2.val = true := by
                  by_contra hnone; push Not at hnone
                  have hlt4 : r2 < 4 := by
                    have hmod : r2 % 4 = r2 := by
                      apply Nat.eq_of_testBit_eq; intro k
                      change (r2 % 2 ^ 2).testBit k = r2.testBit k
                      rw [Nat.testBit_mod_two_pow]
                      by_cases hk2 : k < 2
                      · simp [hk2]
                      · simp only [hk2, decide_false, Bool.false_and]
                        by_cases hkm : k < mDim
                        · exact (Bool.eq_false_iff.mpr (hnone ⟨k, hkm⟩ (show 2 ≤ k by omega))).symm
                        · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hr2_lt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
                    have := Nat.mod_lt r2 (by omega : 0 < 4); omega
                  omega
                rcases hj2_ex with ⟨j2, hj2_ge, hj2_bit⟩
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  (if j.val = 0 then natToVec c.d b1 else 0) +
                  (if r1.testBit j.val then lX2 + lA2 else 0) +
                  (if r2.testBit j.val then lX1 + lA1 else 0) +
                  (if r4.testBit j.val then lX1 else 0)
                set h' := f' + vX + vA + vc
                have hh'A : h' ∈ certAmbientSubspace c :=
                  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hf'A
                    (certQtrapSpace_le_ambient c hvX)) (certQtrapSpace_le_ambient c hvA))
                    (certQtrapSpace_le_ambient c hvc)
                have hsum_tot : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    h' + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2 := by
                  have h1 : (certQTilde c r1 + linForm lX1) * (certQTilde c r3 + linForm lX2) +
                      (certQTilde c r1 + linForm lA1) * (certQTilde c r2 + linForm lA2) = f' + vX + vA := by
                    have hxa : Xprod + Aprod = f' := by rw [hmain, add_assoc, f2fun_add_self, add_zero]
                    dsimp only [Xprod, Aprod] at hxa
                    rw [hX_ch, hA_ch] at hxa
                    have h2 := congrArg (· + (vX + vA)) hxa
                    have hvx_s := f2fun_add_self vX; have hva_s := f2fun_add_self vA
                    calc _ = (_ + vX + (_ + vA)) + (vX + vA) := by
                          calc _ = _ + (vX + vX) + (vA + vA) := by rw [hvx_s, hva_s, add_zero, add_zero]
                            _ = _ := by ring
                      _ = f' + (vX + vA) := h2
                      _ = f' + vX + vA := by ring
                  rw [hr3_eq, certQTilde_xor] at h1
                  have h2 : certQTilde c r1 * certQTilde c r4 +
                      certQTilde c r1 * linForm (lX2 + lA2) +
                      certQTilde c r2 * linForm (lX1 + lA1) +
                      certQTilde c r4 * linForm lX1 +
                      linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2 = f' + vX + vA := by
                    rw [← h1, linForm_add, linForm_add]
                    have hq12 := f2fun_add_self (certQTilde c r1 * certQTilde c r2)
                    calc _ = (certQTilde c r1 * certQTilde c r2 + certQTilde c r1 * certQTilde c r2) + _ := by
                          rw [hq12, zero_add]
                      _ = _ := by ring
                  rw [hmul_r14] at h2
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      certQTilde c 1 * linForm (natToVec c.d b1) +
                      certQTilde c r1 * linForm (lX2 + lA2) +
                      certQTilde c r2 * linForm (lX1 + lA1) +
                      certQTilde c r4 * linForm lX1 := by
                    have hterm0 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) *
                        linForm (if j.val = 0 then natToVec c.d b1 else 0)) =
                        certQTilde c 1 * linForm (natToVec c.d b1) := by
                      rw [Finset.sum_eq_single ⟨0, by omega⟩]
                      · simp
                      · intro j _ hj; have hv : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [hv, linForm_zero]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [← hterm0, certQTilde_lt_qstar_sum c hr1_lt, certQTilde_lt_qstar_sum c hr2_lt,
                        certQTilde_lt_qstar_sum c hr4_lt,
                        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
                        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    · congr 1
                      · congr 1
                        · by_cases h : r1.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                      · by_cases h : r2.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                    · by_cases h : r4.testBit j.val = true <;> simp [h, linForm_zero]
                  rw [hsplit]
                  have h3 := congrArg (· + (vc + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2)) h2
                  set Z := vc + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2
                  have hZZ : Z + Z = 0 := f2fun_add_self Z
                  calc certQTilde c 1 * linForm (natToVec c.d b1) + certQTilde c r1 * linForm (lX2 + lA2) +
                        certQTilde c r2 * linForm (lX1 + lA1) + certQTilde c r4 * linForm lX1
                      = (certQTilde c 1 * linForm (natToVec c.d b1) + vc +
                          certQTilde c r1 * linForm (lX2 + lA2) + certQTilde c r2 * linForm (lX1 + lA1) +
                          certQTilde c r4 * linForm lX1 + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2) + Z := by
                          calc _ = _ + (Z + Z) := by rw [hZZ, add_zero]
                            _ = _ := by simp only [Z]; ring
                    _ = (f' + vX + vA) + Z := h3
                    _ = h' + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2 := by simp only [h', Z]; ring
                have hh'T : h' ∈ certQtrapSpace c := by
                  refine hkill_ker0_two Mtot h' lX1 lX2 lA1 lA2 hh'A hsum_tot ⟨j2, ?_⟩
                  have hj2_ne0 : j2.val ≠ 0 := by omega
                  have hr1_f : r1.testBit j2.val = false :=
                    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show r1 < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) hj2_ge))
                  have hr4_f : r4.testBit j2.val = false :=
                    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show r4 < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) hj2_ge))
                  exact Or.inr (Or.inr (Or.inl (by simp [Mtot, hj2_ne0, hr1_f, hj2_bit, hr4_f])))
                have hf'_eq : f' = h' + vX + vA + vc := by
                  simp only [h']
                  have h1 := f2fun_add_self vX; have h2 := f2fun_add_self vA; have h3 := f2fun_add_self vc
                  calc f' = f' + (vX + vX) + (vA + vA) + (vc + vc) := by rw [h1, h2, h3, add_zero, add_zero, add_zero]
                    _ = _ := by ring
                rw [hf'_eq]
                exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hh'T hvX) hvA) hvc
          · -- BRANCH 3: `0 < x1 < x2 < x1 ^^^ x2 < 2 ^ kDim` AND `2 ^ mDim ≤ x2` (`pairWits`!).
            have hx2_geM : limM ≤ x2 := by rw [hlimM_eq]; omega
            let pairHit (pa1 pa2 px py : Nat) : Bool :=
              c.pairWits.any fun (qa1, qa2, qb1, qb2, _, _, _, _) =>
                qa1 == pa1 && qa2 == pa2 && qb1 == px && qb2 == py
            have hscan := scanTrieX_sound kDim limM limK allOnesK (allOnesK ^^^ ((1 <<< limM) - 1))
              trieA pairHit rfl rfl rfl 0 allQTT
              (fun r hr => by rw [haRowLen r hr]; exact htrieDepth)
              hokP7 x1 x2 (by omega) hx1_pos hx12 (by rw [hlimK_eq]; exact hx2_lt) hx2_geM hx2xor
              (by rw [haLen]; omega)
            simp only [Nat.sub_zero] at hscan
            rw [hsig_eq_allQTT x1 x2 hx1_lt hx2_lt] at hscan
            -- Determine `(pa1, pa2) ∈ trieA.lookup (sig4 x1 x2)` and `γ • Aprod` decomposition!
            have hex_hit : ∃ (pa1 pa2 : Nat),
                pairHit pa1 pa2 x1 x2 = true ∧
                ((pa1 = 0 ∧ ∃ (MA : Fin mDim → (Fin c.d → ZMod 2)) (w1 w2 : Fin c.d → ZMod 2),
                    γ • Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                      linForm w1 * linForm w2) ∨
                 (pa1 ≠ 0 ∧ γ = 1 ∧ pa1 = a1 ∧ pa2 = a2)) := by
              by_cases hsig0 : sig4 x1 x2 = zeroBits
              · refine ⟨0, 0, hscan (0, 0) (hsig0 ▸ h00_mem), Or.inl ⟨rfl, ?_⟩⟩
                rcases z2_eq_zero_or_one γ with rfl | rfl
                · exact ⟨fun _ => 0, 0, 0, by simp [linForm_zero]⟩
                · simp only [one_smul, ↓reduceIte] at hsig_match ⊢
                  obtain ⟨MA, _, _, hA_exp⟩ := hA_deg3_of_sig0 (hsig_match.symm.trans hsig0)
                  exact ⟨MA, la1, la2, hA_exp⟩
              · have hγ1 : γ = 1 := by
                  rcases z2_eq_zero_or_one γ with rfl | rfl
                  · have hne01 : (0 : ZMod 2) ≠ 1 := by decide
                    simp only [hne01, ↓reduceIte] at hsig_match
                    exact absurd hsig_match hsig0
                  · rfl
                subst hγ1
                simp only [↓reduceIte] at hsig_match
                have ha_nz : 0 < a1 ∧ a1 < a2 ∧ a2 < a1 ^^^ a2 := by
                  rcases ha_norm with ⟨rfl, _⟩ | h
                  · rw [hsig_zero_left] at hsig_match; exact absurd hsig_match hsig0
                  · exact h
                have hresA := htrieA a1 a2 (by omega) ha_nz.1 (by rw [hlimM_eq]; exact ha1_lt)
                  (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha_nz.2.1 (by rw [hlimM_eq]; exact ha2_lt) ha_nz.2.2
                simp only [Nat.sub_zero] at hresA
                rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                    ← hsig_match] at hresA
                have ha_mem : (a1, a2) ∈ trieA.lookup (sig4 x1 x2) := by
                  rcases hresA with ⟨hbad, _⟩ | ⟨_, hmem⟩
                  · exact absurd ((hsig_all_false_iff _ (by simp [sig4])).mp hbad) hsig0
                  · exact hmem
                exact ⟨a1, a2, hscan (a1, a2) ha_mem, Or.inr ⟨by omega, rfl, rfl, rfl⟩⟩
            rcases hex_hit with ⟨pa1, pa2, hhit, hpa_case⟩
            simp only [pairHit, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit
            rcases hhit with ⟨⟨qa1, qa2, qb1, qb2, r1p, r2p, qtc, Ms⟩, hpw_mem, ⟨⟨⟨hqa1, hqa2⟩, hqb1⟩, hqb2⟩⟩
            dsimp only at hqa1 hqa2 hqb1 hqb2
            subst qa1; subst qa2; subst qb1; subst qb2
            have hpw_ok := List.all_eq_true.mp hokPairWits _ hpw_mem
            dsimp only at hpw_ok
            simp only [Bool.and_eq_true] at hpw_ok
            rcases hpw_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpa1_lt, hpa2_lt⟩, hr1p_pos⟩, hr1p_lt⟩, hr2p_ge⟩, hr2p_lt⟩, hr12_ne⟩,
              hr1p_in⟩, hr2p_in⟩, hqtc_lt⟩, hMs_len⟩, hMs_lt⟩, ⟨⟨hDeg4, hDeg3⟩, hDeg2⟩⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hpa1_lt hpa2_lt hr1p_pos hr1p_lt hr2p_ge hr2p_lt hr12_ne hr1p_in hr2p_in hqtc_lt hMs_len
            have hMs_lt' : ∀ m ∈ Ms, m < 2 ^ c.d := fun m hm => by
              have := List.all_eq_true.mp hMs_lt m hm; simpa [Nat.shiftLeft_eq] using this
            obtain ⟨a_pair, ha_pair, hpair_eq⟩ : ∃ a_pair ∈ affineSubspace c.d,
                certQTilde c r1p * certQTilde c r2p +
                (if pa1 != 0 then certQTilde c pa1 * certQTilde c pa2 else 0) =
                (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
                  linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)))) +
                certQTilde c qtc + a_pair := by
              refine ⟨_, poly4_pair_sound c hd hbAlt hokRk2 pa1 pa2 r1p r2p qtc Ms hMs_len hMs_lt'
                hDeg4 hDeg3 hDeg2, ?_⟩
              set R := certQTilde c qtc +
                (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
                  linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt))))
              have hRR : R + R = 0 := f2fun_add_self R
              calc certQTilde c r1p * certQTilde c r2p + (if pa1 != 0 then certQTilde c pa1 * certQTilde c pa2 else 0)
                  = (certQTilde c r1p * certQTilde c r2p + (if pa1 != 0 then certQTilde c pa1 * certQTilde c pa2 else 0)) + (R + R) := by
                      rw [hRR, add_zero]
                _ = _ := by simp only [R]; ring
            have hr1p_in' : r1p = x1 ∨ r1p = x2 ∨ r1p = x1 ^^^ x2 := by
              rcases hr1p_in with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hr2p_in' : r2p = x1 ∨ r2p = x2 ∨ r2p = x1 ^^^ x2 := by
              rcases hr2p_in with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            obtain ⟨l1, l2, vX, hvX, hX_ch⟩ := plane_change_mod_qtrap c x1 x2 r1p r2p hr12_ne hr1p_in' hr2p_in' lx1 lx2
            set qpIdx := r2p >>> mDim
            have hqp_pos : 0 < qpIdx := by
              rw [show qpIdx = r2p >>> mDim from rfl, Nat.shiftRight_eq_div_pow]
              have hr2_ge : 1 * 2 ^ mDim ≤ r2p := by simpa [Nat.shiftLeft_eq] using hr2p_ge
              have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos mDim)).mpr hr2_ge
              omega
            have hqp_lt : qpIdx < 2 ^ c.qprimeBasis.length := by
              have hk_eq : kDim = mDim + c.qprimeBasis.length := by simp [kDim, certQtP, certQstarP, certQprimeP, mDim]
              have hr2_lt' : r2p < 2 ^ kDim := by simpa [Nat.shiftLeft_eq] using hr2p_lt
              rw [show qpIdx = r2p >>> mDim from rfl, Nat.shiftRight_eq_div_pow,
                  Nat.div_lt_iff_lt_mul (Nat.two_pow_pos mDim), ← Nat.pow_add, add_comm, ← hk_eq]
              exact hr2_lt'
            have hr1p_lt2 : r1p < 2 ^ mDim := by simpa [Nat.shiftLeft_eq] using hr1p_lt
            set h' := f' + vX + certQTilde c qtc + a_pair
            have hh'A : h' ∈ certAmbientSubspace c :=
              Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hf'A
                (certQtrapSpace_le_ambient c hvX))
                (certQtrapSpace_le_ambient c (certQTilde_mem_qtrap c qtc)))
                (Submodule.mem_sup_left ha_pair)
            have hh'T : h' ∈ certQtrapSpace c := by
              rcases hpa_case with ⟨rfl, MA, w1, w2, hA_eq⟩ | ⟨hpa1_ne, rfl, rfl, rfl⟩
              · -- Subcase 3b: `pa1 = 0`.
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hpair_eq
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)) +
                  (if r1p.testBit j.val then l2 else 0) +
                  (if r2p.testBit j.val then l1 else 0) + MA j
                have hqp_eq : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1 +
                    (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    h' + linForm l1 * linForm l2 + linForm w1 * linForm w2 := by
                  have h1 : (certQTilde c r1p + linForm l1) * (certQTilde c r2p + linForm l2) + γ • Aprod = f' + vX := by
                    have hxa : Xprod + γ • Aprod = f' := by rw [hmain, add_assoc, f2fun_add_self, add_zero]
                    dsimp only [Xprod] at hxa
                    rw [hX_ch] at hxa
                    have h2 := congrArg (· + vX) hxa
                    have hvx_s := f2fun_add_self vX
                    calc _ = (_ + vX + γ • Aprod) + vX := by
                          calc _ = _ + (vX + vX) := by rw [hvx_s, add_zero]
                            _ = _ := by ring
                      _ = f' + vX := h2
                  rw [hA_eq] at h1
                  have h2 : certQTilde c r1p * certQTilde c r2p +
                      certQTilde c r1p * linForm l2 + certQTilde c r2p * linForm l1 +
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                      linForm l1 * linForm l2 + linForm w1 * linForm w2 = f' + vX := by
                    rw [← h1]; ring
                  rw [hpair_eq, certQTilde_split c r2p, certQTilde_lt_qstar_sum c hr1p_lt2] at h2
                  let SM := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) *
                    linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)))
                  let SR1 := (∑ j : Fin mDim, if r1p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l2
                  let SR2 := (∑ j : Fin mDim, if r2p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l1
                  let SMA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)
                  let SQp := quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      SM + SR1 + SR2 + SMA := by
                    dsimp only [SM, SR1, SR2, SMA]
                    rw [Finset.sum_mul, Finset.sum_mul,
                        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    congr 1
                    · congr 1
                      by_cases h : r1p.testBit j.val = true <;> simp [h, linForm_zero]
                    · by_cases h : r2p.testBit j.val = true <;> simp [h, linForm_zero]
                  rw [hsplit]
                  have h2' : SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SMA +
                      linForm l1 * linForm l2 + linForm w1 * linForm w2 = f' + vX := by
                    dsimp only [SM, SR1, SR2, SMA, SQp]
                    simpa only [qpIdx, add_mul] using h2
                  let Z := certQTilde c qtc + a_pair + linForm l1 * linForm l2 + linForm w1 * linForm w2
                  have hZZ : Z + Z = 0 := f2fun_add_self Z
                  change SQp + (SM + SR1 + SR2 + SMA) = h' + linForm l1 * linForm l2 + linForm w1 * linForm w2
                  calc SQp + (SM + SR1 + SR2 + SMA)
                      = (SQp + (SM + SR1 + SR2 + SMA)) + (Z + Z) := by rw [hZZ, add_zero]
                    _ = (SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SMA +
                          linForm l1 * linForm l2 + linForm w1 * linForm w2) + Z := by dsimp only [Z]; ring
                    _ = (f' + vX) + Z := by rw [h2']
                    _ = h' + linForm l1 * linForm l2 + linForm w1 * linForm w2 := by dsimp only [h', Z]; ring
                exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                  hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                  hqp_pos hqp_lt l1 l2 w1 w2 Mtot hh'A hqp_eq
              · -- Subcase 3a: `pa1 ≠ 0`, `γ = 1`, `pa1 = a1`, `pa2 = a2`.
                have hne_b : (pa1 != 0) = true := bne_iff_ne.mpr hpa1_ne
                simp only [hne_b, ↓reduceIte] at hpair_eq
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)) +
                  (if r1p.testBit j.val then l2 else 0) +
                  (if r2p.testBit j.val then l1 else 0) +
                  (if pa1.testBit j.val then la2 else 0) +
                  (if pa2.testBit j.val then la1 else 0)
                have hqp_eq : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1 +
                    (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    h' + linForm l1 * linForm l2 + linForm la1 * linForm la2 := by
                  have h1 : (certQTilde c r1p + linForm l1) * (certQTilde c r2p + linForm l2) + Aprod = f' + vX := by
                    have hxa : Xprod + Aprod = f' := by
                      rw [hmain, one_smul, add_assoc, f2fun_add_self, add_zero]
                    dsimp only [Xprod] at hxa
                    rw [hX_ch] at hxa
                    have h2 := congrArg (· + vX) hxa
                    have hvx_s := f2fun_add_self vX
                    calc _ = (_ + vX + Aprod) + vX := by
                          calc _ = _ + (vX + vX) := by rw [hvx_s, add_zero]
                            _ = _ := by ring
                      _ = f' + vX := h2
                  have h2 : (certQTilde c r1p * certQTilde c r2p + certQTilde c pa1 * certQTilde c pa2) +
                      certQTilde c r1p * linForm l2 + certQTilde c r2p * linForm l1 +
                      certQTilde c pa1 * linForm la2 + certQTilde c pa2 * linForm la1 +
                      linForm l1 * linForm l2 + linForm la1 * linForm la2 = f' + vX := by
                    rw [← h1]; simp only [Aprod]; ring
                  rw [hpair_eq, certQTilde_split c r2p, certQTilde_lt_qstar_sum c hr1p_lt2,
                      certQTilde_lt_qstar_sum c ha1_lt, certQTilde_lt_qstar_sum c ha2_lt] at h2
                  let SM := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) *
                    linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)))
                  let SR1 := (∑ j : Fin mDim, if r1p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l2
                  let SR2 := (∑ j : Fin mDim, if r2p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l1
                  let SA1 := (∑ j : Fin mDim, if pa1.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm la2
                  let SA2 := (∑ j : Fin mDim, if pa2.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm la1
                  let SQp := quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      SM + SR1 + SR2 + SA1 + SA2 := by
                    dsimp only [SM, SR1, SR2, SA1, SA2]
                    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
                        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    · congr 1
                      · congr 1
                        · congr 1
                          by_cases h : r1p.testBit j.val = true <;> simp [h, linForm_zero]
                        · by_cases h : r2p.testBit j.val = true <;> simp [h, linForm_zero]
                      · by_cases h : pa1.testBit j.val = true <;> simp [h, linForm_zero]
                    · by_cases h : pa2.testBit j.val = true <;> simp [h, linForm_zero]
                  rw [hsplit]
                  have h2' : SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SA1 + SA2 +
                      linForm l1 * linForm l2 + linForm la1 * linForm la2 = f' + vX := by
                    dsimp only [SM, SR1, SR2, SA1, SA2, SQp]
                    simpa only [qpIdx, add_mul] using h2
                  let Z := certQTilde c qtc + a_pair + linForm l1 * linForm l2 + linForm la1 * linForm la2
                  have hZZ : Z + Z = 0 := f2fun_add_self Z
                  change SQp + (SM + SR1 + SR2 + SA1 + SA2) = h' + linForm l1 * linForm l2 + linForm la1 * linForm la2
                  calc SQp + (SM + SR1 + SR2 + SA1 + SA2)
                      = (SQp + (SM + SR1 + SR2 + SA1 + SA2)) + (Z + Z) := by rw [hZZ, add_zero]
                    _ = (SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SA1 + SA2 +
                          linForm l1 * linForm l2 + linForm la1 * linForm la2) + Z := by dsimp only [Z]; ring
                    _ = (f' + vX) + Z := by rw [h2']
                    _ = h' + linForm l1 * linForm l2 + linForm la1 * linForm la2 := by dsimp only [h', Z]; ring
                exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                  hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                  hqp_pos hqp_lt l1 l2 la1 la2 Mtot hh'A hqp_eq
            have hf'_eq : f' = h' + vX + certQTilde c qtc + a_pair := by
              simp only [h']
              have h1 := f2fun_add_self vX; have h2 := f2fun_add_self (certQTilde c qtc); have h3 := f2fun_add_self a_pair
              calc f' = f' + (vX + vX) + (certQTilde c qtc + certQTilde c qtc) + (a_pair + a_pair) := by
                    rw [h1, h2, h3, add_zero, add_zero, add_zero]
                _ = _ := by ring
            rw [hf'_eq]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hh'T hvX)
              (certQTilde_mem_qtrap c qtc)) (Submodule.mem_sup_left ha_pair)
      · have hvqf : trieA.validQstar c.hasCommon = false := Bool.eq_false_iff.mpr hvq
        simp [hvqf] at hokP7

private theorem bool_guard_not_false {b c : Bool} (h : (if (!b) = true then false else c) = true) :
    b = true ∧ c = true := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

private theorem bool_guard_bne_false {a b : Nat} {c : Bool} (h : (if (a != b) = true then false else c) = true) :
    a = b ∧ c = true := by
  by_cases hab : a = b
  · subst hab; exact ⟨rfl, by simpa using h⟩
  · have hne : (a != b) = true := bne_iff_ne.mpr hab
    simp [hne] at h

theorem oneSlackSealed_of_tier1Cert16 (c : Tier1Cert) (hchk : checkTier1Cert16 c = true) :
    OneSlackSealed (certAmbientSubspace c) := by
  unfold checkTier1Cert16 at hchk
  dsimp only at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hinj_eq, hchk⟩ := bool_guard_bne_false hchk
  obtain ⟨hS2, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hS3, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hm6Valid, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokCase1, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hS5, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hTri, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokKer0, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokAllLps, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hQpLoop, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hQuadsL, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokP7, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokPairWits, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hRk4Cov, hchk⟩ := bool_guard_bne_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨hd_pos, hd16⟩, hr1_pos⟩, _⟩, hbLen⟩
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  have hinj := cert_inj c hr1_pos hbLen hinj_eq
  simp only [Bool.and_eq_true, beq_iff_eq] at hS2
  rcases hS2 with ⟨⟨hokRk2, hokCommon⟩, ⟨hm4Valid, hm4Cov⟩⟩
  have hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1 := by
    intro m hm
    rw [List.mem_map] at hm
    rcases hm with ⟨⟨cj, aj, bj⟩, hmem, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
    have hpair : ((cj, aj, bj), (certQstarP c)[idx]'(by omega)) ∈ c.rk2Basis.zip (certQstarP c) :=
      List.mem_iff_getElem.mpr ⟨idx, by simp [hqlen, hidx], by simp [hget]⟩
    have hok := List.all_eq_true.mp hokRk2 _ hpair
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    exact hok.1.1.1
  have hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c :=
    cert_rk2Closure_eq_qstar c hd16 hbLen hbAlt hokRk2 hm4Valid hm4Cov
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hS3
  rcases hS3 with ⟨⟨⟨⟨⟨hQpLtB, _⟩, _⟩, hQtDualEq⟩, hQtLtAll⟩, _⟩
  have hQpLt : ∀ m ∈ c.qprimeBasis, m < 2 ^ c.r1 := fun m hm => by
    have := List.all_eq_true.mp hQpLtB m hm; simpa [Nat.shiftLeft_eq] using this
  have hQstarLe : certQstarSpace c ≤ certQtrapSpace c := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj_qt : j.val < (certQtP c).length := by simp [certQtP]; omega
    have hget : (certQtP c)[j.val]'hj_qt = (certQstarP c)[j.val]'j.isLt := by
      simp [certQtP, List.getElem_append_left j.isLt]
    dsimp only; rw [SetLike.mem_coe, ← hget]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j.val, hj_qt⟩, rfl⟩)
  have hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true) :=
    fun hm hfA halt => (cert_qtrap_iff c hbLen hbAlt hinj hRk2Lt hQpLt hQtDualEq hm hfA halt).1
  have hQtrapDualIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ ∀ H ∈ c.qtrapDual, parityNat c.r1 (H &&& m) false = false) :=
    fun hm hfA halt => (cert_qtrap_iff c hbLen hbAlt hinj hRk2Lt hQpLt hQtDualEq hm hfA halt).2.1
  have hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true := by
    intro m hm hqs
    rw [spanTT_testBit] at hqs ⊢
    rcases hqs with ⟨idx, hidx, rfl⟩
    have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1) ++ c.qprimeBasis).length :=
      lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) (by simp))
    have hsh0 : idx >>> (c.rk2Basis.map (·.1)).length = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hidx
    refine ⟨idx, hidx', ?_⟩
    rw [xorList_append, hsh0]
    have h0 : xorList c.qprimeBasis 0 0 = 0 := by cases c.qprimeBasis <;> rfl
    rw [h0, Nat.xor_zero]
  simp only [Bool.and_eq_true] at hS5
  rcases hS5 with ⟨hQuadsF, hTF⟩
  have hlenM : (c.rk2Basis.map (·.1)).length = c.rk2Basis.length := by simp
  have hlenK : (c.rk2Basis.map (·.1) ++ c.qprimeBasis).length = (certQtP c).length := by
    simp [certQtP, certQstarP, certQprimeP]
  simp only [hlenM, hlenK] at hokKer0 hQpLoop hokP7 hokPairWits
  -- Ambient properties for `OneSlackSealed`.
  have hAff : affineSubspace c.d ≤ certAmbientSubspace c := le_sup_left
  have hP2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  -- Properness: `∃ m_out < 2^r1` outside `qtrapTT`, which gives an ambient element not in `certQtrapSpace c`!
  obtain ⟨m_out, hm_outN, hqt_out_f⟩ := exists_testBit_false_of_lt_allOnes hQtLtAll
  have hm_out : m_out < 2 ^ c.r1 := by simpa [Nat.shiftLeft_eq] using hm_outN
  let f_out : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_out 0))
  have hf_out_A : f_out ∈ certAmbientSubspace c :=
    (cert_mem_ambient_iff c hbLen f_out).mpr ⟨m_out, hm_out, 0, Submodule.zero_mem _, by rw [add_zero]⟩
  have hf_out_notT : f_out ∉ certQtrapSpace c := fun hT => by
    have halt : altMat f_out = natToAltMat c.d (xorList c.basisS m_out 0) :=
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m_out)
    have htb := (hQtrapIff hm_out hf_out_A halt).mp hT
    rw [hqt_out_f] at htb; contradiction
  have hPropRk2 : ¬ certAmbientSubspace c ≤ rk2Closure (certAmbientSubspace c) := fun hle =>
    hf_out_notT (hQstarLe (hRk2Eq ▸ hle hf_out_A))
  refine ⟨hAff, hP2, hPropRk2, ?_⟩
  intro u hu v hv huv_notA
  by_cases huv_P2 : u * v ∈ polySubspace c.d 2
  · exact cert_case1_sealed c hd_pos hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hm4Valid hm4Cov hm6Valid
      hokCase1 hu hv huv_notA huv_P2
  · -- Case 2 (`u * v ∉ polySubspace c.d 2`): universal trap `W := certQtrapSpace c ⊔ span {u * v}`!
    refine ⟨certQtrapSpace c ⊔ Submodule.span (ZMod 2) {u * v}, ?_, ?_, ?_⟩
    · apply sup_le
      · rw [hRk2Eq]; exact hQstarLe.trans le_sup_left
      · exact le_sup_right
    · intro X hX Y hY hXY
      rcases Submodule.mem_sup.mp hX with ⟨x₀, hx₀, sx, hsx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsx with ⟨α, rfl⟩
      rcases Submodule.mem_sup.mp hY with ⟨y₀, hy₀, sy, hsy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsy with ⟨β, rfl⟩
      rcases Submodule.mem_sup.mp hXY with ⟨f, hfA, sf, hsf, heq_xy⟩
      rcases Submodule.mem_span_singleton.mp hsf with ⟨γ, rfl⟩
      have hfT : f ∈ certQtrapSpace c := by
        rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
        · simp only [zero_smul, add_zero] at heq_xy
          exact cert_typeL_sealed c hd_pos hd16 hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
            hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hQuadsL hokP7
            hokPairWits hRk4Cov hchk hQstarTTLe (hRk2Eq ▸ hu) (hRk2Eq ▸ hv) huv_P2 hx₀ hy₀ hfA heq_xy.symm
        · simp only [zero_smul, add_zero, one_smul] at heq_xy
          exact cert_typeF_sealed c hbLen hbAlt hRk2Eq hQstarLe hQtrapDualIff hQuadsF hTF
            hy₀ hx₀ hfA huv_P2 (mul_comm x₀ (y₀ + u * v) ▸ heq_xy.symm)
        · simp only [zero_smul, add_zero, one_smul] at heq_xy
          exact cert_typeF_sealed c hbLen hbAlt hRk2Eq hQstarLe hQtrapDualIff hQuadsF hTF
            hx₀ hy₀ hfA huv_P2 heq_xy.symm
        · simp only [one_smul] at heq_xy
          have hshear : (x₀ + u * v) * (x₀ + y₀) = (f + x₀) + (γ + 1) • (u * v) := by
            have h1 : (x₀ + u * v) * (x₀ + y₀) = (x₀ + u * v) * (y₀ + u * v) + (x₀ + u * v) := by
              have hsq := f2fun_mul_self (x₀ + u * v)
              calc (x₀ + u * v) * (x₀ + y₀)
                  = (x₀ + u * v) * (x₀ + u * v) + (x₀ + u * v) * (y₀ + u * v) := by
                      rw [← mul_add]; congr 1
                      have := f2fun_add_self (u * v)
                      calc x₀ + y₀ = x₀ + y₀ + (u * v + u * v) := by rw [this, add_zero]
                        _ = _ := by ring
                _ = (x₀ + u * v) * (y₀ + u * v) + (x₀ + u * v) := by rw [hsq, add_comm]
            rw [h1, ← heq_xy, add_smul, one_smul]; ring
          have hfxT := cert_typeF_sealed c hbLen hbAlt hRk2Eq hQstarLe hQtrapDualIff hQuadsF hTF
            hx₀ (Submodule.add_mem _ hx₀ hy₀)
            (Submodule.add_mem _ hfA (certQtrapSpace_le_ambient c hx₀)) huv_P2 hshear
          have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self, add_zero]
          exact hf_eq ▸ Submodule.add_mem _ hfxT hx₀
      rw [← heq_xy]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hfT)
        (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.mem_span_singleton_self _)))
    · intro hle
      have hmem := hle hf_out_A
      rcases Submodule.mem_sup.mp hmem with ⟨t, ht, s, hs, heq_out⟩
      rcases Submodule.mem_span_singleton.mp hs with ⟨γ, rfl⟩
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at heq_out
        exact hf_out_notT (heq_out ▸ ht)
      · simp only [one_smul] at heq_out
        have huv_eq : u * v = f_out + t := by
          rw [← heq_out, add_comm t (u * v), add_assoc, f2fun_add_self, add_zero]
        exact huv_notA (huv_eq ▸ Submodule.add_mem _ hf_out_A (certQtrapSpace_le_ambient c ht))

theorem rk2Closure_eq_qstar_of_tier1Cert16 (c : Tier1Cert) (hchk : checkTier1Cert16 c = true) :
    rk2Closure (certAmbientSubspace c) = certQstarSpace c := by
  unfold checkTier1Cert16 at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨_, hchk⟩ := bool_guard_bne_false hchk
  obtain ⟨hS2, _⟩ := bool_guard_not_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims hS2
  have hd16 : c.d ≤ 16 := by omega
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  exact cert_rk2Closure_eq_qstar c hd16 hdims.2 hbAlt hS2.1.1 hS2.2.1 hS2.2.2

theorem finrank_certAmbientSubspace_of_tier1Cert16 (c : Tier1Cert) (hchk : checkTier1Cert16 c = true) :
    Module.finrank (ZMod 2) (certAmbientSubspace c) = c.d + 1 + c.r1 := by
  unfold checkTier1Cert16 at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hinj_eq, _⟩ := bool_guard_bne_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨_, _⟩, hr1_pos⟩, _⟩, hbLen⟩
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  have hinj := cert_inj c hr1_pos hbLen hinj_eq
  let Q : Submodule (ZMod 2) (F2Fun c.d) :=
    Submodule.span (ZMod 2) (Set.range fun j : Fin c.basisS.length =>
      quadFunOfAlt (natToAltMat c.d c.basisS[j.val]))
  let ψ : (Fin c.r1 → ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := fun v => ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega)))
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hψ_eq : ∀ v : Fin c.r1 → ZMod 2,
      ψ v = quadFunOfAlt (natToAltMat c.d (xorList c.basisS (vecToNat v) 0)) := by
    intro v
    have hnat := natToAltMat_xorList c.d c.basisS (vecToNat v)
    rw [hnat]
    have hsum : (∑ j : Fin c.basisS.length,
        (if (vecToNat v).testBit j.val then (1 : ZMod 2) else 0) • natToAltMat c.d c.basisS[j.val]) =
        ∑ j : Fin c.r1, v j • natToAltMat c.d (c.basisS[j.val]'(by omega)) := by
      refine Finset.sum_equiv (finCongr hbLen) (fun _ => by simp) fun j _ => ?_
      have htb := natToVec_vecToNat v
      have hvj : (if (vecToNat v).testBit j.val then (1 : ZMod 2) else 0) = v ⟨j.val, by omega⟩ := by
        simpa [natToVec] using congrFun htb ⟨j.val, by omega⟩
      rw [hvj]; rfl
    rw [hsum]
    have hlin : ∀ (s : Finset (Fin c.r1)) (M : Fin c.r1 → Matrix (Fin c.d) (Fin c.d) (ZMod 2)),
        quadFunOfAlt (∑ j ∈ s, M j) = ∑ j ∈ s, quadFunOfAlt (M j) := by
      intro s M
      induction s using Finset.induction_on with
      | empty => simp [quadFunOfAlt_zero]
      | @insert a s ha ih => rw [Finset.sum_insert ha, quadFunOfAlt_add, ih, Finset.sum_insert ha]
    rw [hlin]
    change ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega))) = _
    refine Finset.sum_congr rfl fun j _ => (quadFunOfAlt_smul _ _).symm
  have hrange : LinearMap.range ψ = Q := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega))) ∈ Q
      exact Submodule.sum_mem Q fun (j : Fin c.r1) _ => Submodule.smul_mem Q _
        (Submodule.subset_span (Set.mem_range_self (⟨j.val, by omega⟩ : Fin c.basisS.length)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let e : Fin c.r1 → ZMod 2 := Pi.single (⟨j.val, by omega⟩ : Fin c.r1) (1 : ZMod 2)
      refine ⟨e, ?_⟩
      change ∑ i : Fin c.r1, e i • quadFunOfAlt (natToAltMat c.d (c.basisS[i.val]'(by omega))) = _
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp [e]
      · intro i _ hi; simp [e, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hψ_eq] at hv
    have halt : natToAltMat c.d (xorList c.basisS (vecToNat v) 0) = 0 := by
      rw [← altMat_quadFunOfAlt (isAltMat_xorList hbAlt (vecToNat v)), hv]
      exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    have hm0 : vecToNat v = 0 := hinj (vecToNat v) (vecToNat_lt v) halt
    have := natToVec_vecToNat v
    rw [hm0, natToVec_zero] at this
    exact this.symm
  have hQ_rk : Module.finrank (ZMod 2) Q = c.r1 := by
    rw [← hrange, LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_pi]; simp
  have hinf : affineSubspace c.d ⊓ Q = ⊥ := by
    apply le_antisymm _ bot_le
    intro f ⟨hfAff, hfQ⟩
    rw [← hrange] at hfQ
    rcases hfQ with ⟨v, rfl⟩
    have hv0 : v = 0 := by
      have halt : altMat (ψ v) = 0 := altMat_eq_zero_of_affine hfAff
      rw [hψ_eq, altMat_quadFunOfAlt (isAltMat_xorList hbAlt (vecToNat v))] at halt
      have hm0 : vecToNat v = 0 := hinj (vecToNat v) (vecToNat_lt v) halt
      have := natToVec_vecToNat v
      rw [hm0, natToVec_zero] at this
      exact this.symm
    simp [hv0]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace c.d) Q
  rw [hinf, finrank_bot, add_zero, affineSubspace_finrank_eq, hQ_rk] at hsum
  exact hsum

private theorem certAmbientSubspace_eq_of_altMat_match {d r₁ : ℕ}
    (c : Tier1Cert) (hcD : c.d = d) (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hF_p2 : ∀ r : Fin r₁, boolFunToZ2 (fun y => F y r) ∈ polySubspace d 2)
    (rawAlts : List Nat) (hraw_len : rawAlts.length = r₁)
    (hF_alt : ∀ r : Fin r₁, altMat (boolFunToZ2 (fun y => F y r)) =
      natToAltMat d (rawAlts[r.val]'(by omega)))
    (_hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (basisCoords outCoords : List Nat)
    (hbc_len : basisCoords.length = c.basisS.length)
    (hbc_ok : (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) = true)
    (hoc_len : outCoords.length = rawAlts.length)
    (hoc_ok : (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R) = true) :
    (hcD ▸ certAmbientSubspace c : Submodule (ZMod 2) (F2Fun d)) = ambientSubspace F := by
  subst hcD
  dsimp only
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let S := c.basisS[j.val]
    let m := basisCoords[j.val]'(by omega)
    have hpair : (S, m) ∈ c.basisS.zip basisCoords :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hbc_len], by simp [S, m]⟩
    have hSeq : xorList rawAlts m 0 = S :=
      beq_iff_eq.mp (List.all_eq_true.mp hbc_ok (S, m) hpair)
    let g : F2Fun c.d := ∑ r : Fin r₁, if m.testBit r.val then boolFunToZ2 (fun y => F y r) else 0
    have hgA : g ∈ ambientSubspace F := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
      · exact Submodule.zero_mem _
    have hgP2 : g ∈ polySubspace c.d 2 := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact hF_p2 r
      · exact Submodule.zero_mem _
    have hgAlt : altMat g = natToAltMat c.d S := by
      rw [← hSeq, natToAltMat_xorList]
      dsimp only [g]
      rw [altMat_sum]
      refine Finset.sum_equiv (finCongr hraw_len.symm) (fun _ => by simp) fun r _ => ?_
      change altMat (if m.testBit r.val = true then boolFunToZ2 (fun y => F y r) else 0) =
        (if m.testBit r.val = true then (1 : ZMod 2) else 0) • natToAltMat c.d (rawAlts[r.val]'(by omega))
      by_cases hbit : m.testBit r.val = true
      · simp only [hbit, ↓reduceIte, one_smul]; exact hF_alt r
      · have hbf : m.testBit r.val = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_smul]
        exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    obtain ⟨aff, haff, hgeq⟩ := eq_quadFunOfAlt_add_affine hgP2
    rw [hgAlt] at hgeq
    have hqeq : quadFunOfAlt (natToAltMat c.d S) = g + aff := by
      rw [hgeq, add_assoc, f2fun_add_self, add_zero]
    change quadFunOfAlt (natToAltMat c.d S) ∈ ambientSubspace F
    rw [hqeq]
    exact Submodule.add_mem _ hgA (Submodule.mem_sup_left haff)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    let R := rawAlts[r.val]'(by omega)
    let m := outCoords[r.val]'(by omega)
    have hpair : (R, m) ∈ rawAlts.zip outCoords :=
      List.mem_iff_getElem.mpr ⟨r.val, by simp [hoc_len, hraw_len], by simp [R, m]⟩
    have hReq : xorList c.basisS m 0 = R :=
      beq_iff_eq.mp (List.all_eq_true.mp hoc_ok (R, m) hpair)
    obtain ⟨aff, haff, hfeq⟩ := eq_quadFunOfAlt_add_affine (hF_p2 r)
    rw [hF_alt r] at hfeq
    change boolFunToZ2 (fun y => F y r) = quadFunOfAlt (natToAltMat c.d R) + aff at hfeq
    rw [← hReq] at hfeq
    change boolFunToZ2 (fun y => F y r) ∈ certAmbientSubspace c
    rw [hfeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS m))
      (Submodule.mem_sup_left haff)

private theorem oneSlackSealed_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) {A : Submodule (ZMod 2) (F2Fun d₁)}
    (hS : OneSlackSealed A) : OneSlackSealed (h ▸ A) := by
  subst h; exact hS

private theorem polyMulF2Asym_mem_polySubspace_two {na nb dSub : ℕ}
    {φ : (Fin dSub → Bool) → (Fin (na + nb) → Bool)} (hφ : IsAffineMap φ)
    (r : Fin (na + nb - 1)) :
    boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) ∈ polySubspace dSub 2 := by
  have heq : boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          (fun y => boolToZ2 (φ y (Fin.castAdd nb i))) * (fun y => boolToZ2 (φ y (Fin.natAdd na j)))
        else 0 := by
    funext y
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · have h1 : (fun y => boolToZ2 (φ y (Fin.castAdd nb i))) ∈ polySubspace dSub 1 := by
      rw [polySubspace_one_eq_affineSubspace]; exact hφ _
    have h2 : (fun y => boolToZ2 (φ y (Fin.natAdd na j))) ∈ polySubspace dSub 1 := by
      rw [polySubspace_one_eq_affineSubspace]; exact hφ _
    exact polySubspace_mul_mem h1 h2
  · exact Submodule.zero_mem _

theorem certAmbientSubspace_eq_mul_none_16 {na nb : ℕ} (hd : na + nb ≤ 16)
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert16 c = true)
    (hmatch : checkRestrictedMulMatch na nb none c basisCoords outCoords = true) :
    ∃ hD : c.d = na + nb,
      (hD ▸ certAmbientSubspace c : Submodule (ZMod 2) (F2Fun (na + nb))) =
        ambientSubspace (polyMulF2Asym na nb) := by
  unfold checkTier1Cert16 at hchk
  obtain ⟨_, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, _⟩ := bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  unfold checkRestrictedMulMatch at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  refine ⟨hD, certAmbientSubspace_eq_of_altMat_match c hD (polyMulF2Asym na nb)
    (fun r => polyMulF2Asym_mem_polySubspace_two (fun i => coord_mem_affineSubspace _ i) r)
    (rawRestrictedMulAlts na nb none) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_none hd r) hbAlt basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok⟩

theorem oneSlackSealed_mul_of_tier1Cert16 {na nb : ℕ} (hd : na + nb ≤ 16)
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert16 c = true)
    (hmatch : checkRestrictedMulMatch na nb none c basisCoords outCoords = true) :
    OneSlackSealed (ambientSubspace (polyMulF2Asym na nb)) := by
  obtain ⟨hD, heq⟩ := certAmbientSubspace_eq_mul_none_16 hd c basisCoords outCoords hchk hmatch
  exact heq ▸ oneSlackSealed_cast hD (oneSlackSealed_of_tier1Cert16 c hchk)

theorem oneSlackSealed_mul_hypEmbed_of_tier1Cert16 {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert16 c = true)
    (hmatch : checkRestrictedMulMatch na nb (some h0) c basisCoords outCoords = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
  intro γ
  have hseal := oneSlackSealed_of_tier1Cert16 c hchk
  unfold checkTier1Cert16 at hchk
  obtain ⟨_, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, _⟩ := bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  unfold checkRestrictedMulMatch at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  have heq := certAmbientSubspace_eq_of_altMat_match c hD
    (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))
    (fun r => polyMulF2Asym_mem_polySubspace_two (hypEmbed_isAffineMap hpos hlt γ) r)
    (rawRestrictedMulAlts na nb (some h0)) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_hypEmbed hd hpos hlt γ r) hbAlt basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ oneSlackSealed_cast hD hseal


/-! ## Section 2: `Mul_7` & `Mul_{6,7}` Symmetry Identities, Rank-2 Basis `{q₀, q_∞, q₁}`, & Q-Orb Embeddings -/

theorem checkPascalValid_7_7 : checkPascalValid 7 7 = true := by decide +kernel
theorem checkPascalValid_6_7 : checkPascalValid 6 7 = true := by decide +kernel

/-- The three rank-2 quadratic forms of `Mul_7`: `q₀ = a₀ b₀`, `q_∞ = a₆ b₆`, `q₁ = (∑ a_i)(∑ b_j)`. -/
def mul7Q0 : F2Fun 14 := linForm (natToVec 14 1) * linForm (natToVec 14 128)
def mul7QInf : F2Fun 14 := linForm (natToVec 14 64) * linForm (natToVec 14 8192)
def mul7Q1 : F2Fun 14 := linForm (natToVec 14 127) * linForm (natToVec 14 16256)

private theorem linForm_natToVec_two_pow_7 {d k : ℕ} (hk : k < d) (x : Fin d → Bool) :
    linForm (natToVec d (1 <<< k)) x = boolToZ2 (x ⟨k, hk⟩) := by
  unfold linForm
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
  · have htb : (1 <<< k : ℕ).testBit k = true := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]
    simp [natToVec, htb]
  · intro i _ hi
    have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm)
    have htb : (1 <<< k : ℕ).testBit i.val = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_false hne
    simp [natToVec, htb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul7Q0_apply (x : Fin 14 → Bool) :
    mul7Q0 x = boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨7, by omega⟩) := by
  show linForm (natToVec 14 (1 <<< 0)) x * linForm (natToVec 14 (1 <<< 7)) x = _
  rw [linForm_natToVec_two_pow_7 (by omega), linForm_natToVec_two_pow_7 (by omega)]

theorem mul7QInf_apply (x : Fin 14 → Bool) :
    mul7QInf x = boolToZ2 (x ⟨6, by omega⟩) * boolToZ2 (x ⟨13, by omega⟩) := by
  show linForm (natToVec 14 (1 <<< 6)) x * linForm (natToVec 14 (1 <<< 13)) x = _
  rw [linForm_natToVec_two_pow_7 (by omega), linForm_natToVec_two_pow_7 (by omega)]

theorem pullbackLin_mulSymP_mul7Q0 : pullbackLin (mulSymP 7 7) mul7Q0 = mul7Q1 := by
  unfold mul7Q0 mul7Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 7 7) (linForm (natToVec 14 1)) = linForm (natToVec 14 127) := by
    funext x; exact (mulSymGen_linForm 7 7 .P 1 x).trans (by
      have : symActGen 7 7 .P 1 = 127 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 7 7) (linForm (natToVec 14 128)) = linForm (natToVec 14 16256) := by
    funext x; exact (mulSymGen_linForm 7 7 .P 128 x).trans (by
      have : symActGen 7 7 .P 128 = 16256 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymP_mul7Q1 : pullbackLin (mulSymP 7 7) mul7Q1 = mul7Q0 := by
  rw [← pullbackLin_mulSymP_mul7Q0]
  funext x
  change mul7Q0 (mulSymGen 7 7 .P (mulSymGen 7 7 .P x)) = mul7Q0 x
  rw [mulSymGen_invol checkPascalValid_7_7 .P x]

theorem pullbackLin_mulSymP_mul7QInf : pullbackLin (mulSymP 7 7) mul7QInf = mul7QInf := by
  unfold mul7QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 7 7) (linForm (natToVec 14 64)) = linForm (natToVec 14 64) := by
    funext x; exact (mulSymGen_linForm 7 7 .P 64 x).trans (by
      have : symActGen 7 7 .P 64 = 64 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 7 7) (linForm (natToVec 14 8192)) = linForm (natToVec 14 8192) := by
    funext x; exact (mulSymGen_linForm 7 7 .P 8192 x).trans (by
      have : symActGen 7 7 .P 8192 = 8192 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul7Q0 : pullbackLin (mulSymR 7 7) mul7Q0 = mul7QInf := by
  unfold mul7Q0 mul7QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 7 7) (linForm (natToVec 14 1)) = linForm (natToVec 14 64) := by
    funext x; exact (mulSymGen_linForm 7 7 .R 1 x).trans (by
      have : symActGen 7 7 .R 1 = 64 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 7 7) (linForm (natToVec 14 128)) = linForm (natToVec 14 8192) := by
    funext x; exact (mulSymGen_linForm 7 7 .R 128 x).trans (by
      have : symActGen 7 7 .R 128 = 8192 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul7QInf : pullbackLin (mulSymR 7 7) mul7QInf = mul7Q0 := by
  rw [← pullbackLin_mulSymR_mul7Q0]
  funext x
  change mul7Q0 (mulSymGen 7 7 .R (mulSymGen 7 7 .R x)) = mul7Q0 x
  rw [mulSymGen_invol checkPascalValid_7_7 .R x]

theorem pullbackLin_mulSymR_mul7Q1 : pullbackLin (mulSymR 7 7) mul7Q1 = mul7Q1 := by
  unfold mul7Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 7 7) (linForm (natToVec 14 127)) = linForm (natToVec 14 127) := by
    funext x; exact (mulSymGen_linForm 7 7 .R 127 x).trans (by
      have : symActGen 7 7 .R 127 = 127 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 7 7) (linForm (natToVec 14 16256)) = linForm (natToVec 14 16256) := by
    funext x; exact (mulSymGen_linForm 7 7 .R 16256 x).trans (by
      have : symActGen 7 7 .R 16256 = 16256 := by decide
      rw [this])
  rw [h1, h2]

/-- `a₀ = c₀` affine embedding `(Fin 13 → Bool) → (Fin 14 → Bool)` reducing `Mul_7` to `Mul_{6,7}`. -/
def embedMul7A0 (c0 : Bool) (y : Fin 13 → Bool) (v : Fin 14) : Bool :=
  if hv : v.val = 0 then c0 else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀` affine embedding `(Fin 13 → Bool) → (Fin 14 → Bool)` reducing `Mul_7` to `Mul_{6,7}`. -/
def embedMul7B0 (c0 : Bool) (y : Fin 13 → Bool) : Fin 14 → Bool :=
  mulSymS 7 7 (embedMul7A0 c0 y)

/-- `a₀ = c₀, b₆ = c₆` affine embedding `(Fin 12 → Bool) → (Fin 14 → Bool)` reducing `Mul_7` to `Mul_6`. -/
def embedMul7K1 (c0 c6 : Bool) (y : Fin 12 → Bool) (v : Fin 14) : Bool :=
  if hv0 : v.val = 0 then c0
  else if hv13 : v.val = 13 then c6
  else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀, a₆ = c₆` affine embedding `(Fin 12 → Bool) → (Fin 14 → Bool)` reducing `Mul_7` to `Mul_6`. -/
def embedMul7K2 (c0 c6 : Bool) (y : Fin 12 → Bool) : Fin 14 → Bool :=
  mulSymS 7 7 (embedMul7K1 c0 c6 (mulSymS 6 6 y))

def projMul7A0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 1) &&& 8191) ^^^ (if c0 then 1 <<< 6 else 0)

def projMul7B0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 8) &&& 63) ||| ((((l &&& 127) ^^^ (if c0 then 1 else 0)) <<< 6))

def projMul7K1 (l : ℕ) (c0 c6 : Bool) : ℕ :=
  ((l >>> 1) &&& 4095) ^^^ (if c0 then 1 <<< 6 else 0) ^^^ (if c6 then 1 <<< 5 else 0)

def projMul7K2 (l : ℕ) (c0 c6 : Bool) : ℕ :=
  ((l &&& 63) ^^^ (if c0 then 1 else 0)) ||| ((((l >>> 8) &&& 63) ^^^ (if c6 then 32 else 0)) <<< 6)

theorem embedMul7A0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul7A0 c0) := by
  intro v; unfold embedMul7A0
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul7B0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul7B0 c0) :=
  show IsAffineMap (fun y => mulSymGen 7 7 .S (embedMul7A0 c0 y)) from
    isAffineMap_comp (embedMul7A0_isAffineMap c0) (mulSymGen_isAffineMap 7 7 .S)

theorem embedMul7K1_isAffineMap (c0 c6 : Bool) : IsAffineMap (embedMul7K1 c0 c6) := by
  intro v; unfold embedMul7K1
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul7K2_isAffineMap (c0 c6 : Bool) : IsAffineMap (embedMul7K2 c0 c6) :=
  show IsAffineMap (fun y => mulSymGen 7 7 .S (embedMul7K1 c0 c6 (mulSymGen 6 6 .S y))) from
    isAffineMap_comp (isAffineMap_comp (mulSymGen_isAffineMap 6 6 .S) (embedMul7K1_isAffineMap c0 c6))
      (mulSymGen_isAffineMap 7 7 .S)

theorem ambientSubspace_embedMul7A0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 7 (embedMul7A0 c0 y)) =
      ambientSubspace (polyMulF2Asym 6 7) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨0, by omega⟩) ∈ affineSubspace 13 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 13 → Bool => boolToZ2 (y ⟨6, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
        · simp [embedMul7A0]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 13 _)
  have houtS : ∀ r : Fin 12,
      boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 6 7 y r) ∈ affineSubspace 13 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 6 7 y r) +
        ∑ j : Fin 7, if j.val = r.val + 1 then
          boolToZ2 c0 • (fun y => boolToZ2 (embedMul7A0 c0 y (Fin.natAdd 7 j)))
        else 0 := by
      funext y
      simp only [boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply,
        Finset.sum_apply]
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : ((i.succ.val + j.val) = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
        simp only [hiff]
        split_ifs
        · have hi1 : (Fin.castAdd 7 i.succ).val ≠ 0 := by simp
          have hj1 : (Fin.natAdd 7 j).val ≠ 0 := by simp
          simp only [embedMul7A0, hi1, hj1, ↓reduceDIte]
          congr 2; apply congrArg y; ext; simp; omega
        · rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul7A0]
        · rfl
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (embedMul7A0_isAffineMap c0 _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · let r' : Fin 12 := ⟨r.val - 1, by omega⟩
      have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
      have heq : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨r'.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨r'.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 6 7 y r')) +
          boolFunToZ2 (fun y => polyMulF2Asym 6 7 y r') := by
        rw [add_assoc, f2fun_add_self, add_zero]
      dsimp only; rw [hr, heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 6 7 y r') =
        (boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 6 7 y r')) +
        boolFunToZ2 (fun y => polyMulF2 7 (embedMul7A0 c0 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 7 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul7B0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 7 (embedMul7B0 c0 y)) =
      ambientSubspace (polyMulF2Asym 6 7) := by
  have h1 := sup_map_pullbackLin_ambientSubspace (embedMul7A0_isAffineMap c0)
    (fun z => polyMulF2Asym 7 7 (mulSymGen 7 7 .S z))
  have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 7 7 .S)
    (mulSymGen_isAffineMap 7 7 .S) (mulSymGen_invol checkPascalValid_7_7 .S) (polyMulF2Asym 7 7)
  have h3 := sup_map_pullbackLin_ambientSubspace (embedMul7A0_isAffineMap c0) (polyMulF2Asym 7 7)
  change ambientSubspace (fun y => polyMulF2Asym 7 7 (mulSymGen 7 7 .S (embedMul7A0 c0 y))) = _
  rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_7_7 .S, h3]
  exact ambientSubspace_embedMul7A0 c0

theorem ambientSubspace_embedMul7K1 (c0 c6 : Bool) :
    ambientSubspace (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y)) =
      ambientSubspace (polyMulF2Asym 6 6) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨0, by omega⟩) ∈ affineSubspace 12 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 12 → Bool => boolToZ2 (y ⟨6, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
        · simp [embedMul7K1]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 12 _)
  have hout12 : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨12, by omega⟩) ∈ affineSubspace 12 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨12, by omega⟩) =
        boolToZ2 c6 • (fun y : Fin 12 → Bool => boolToZ2 (y ⟨5, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨6, by omega⟩ : Fin 7)]
      · rw [Finset.sum_eq_single (⟨6, by omega⟩ : Fin 7)]
        · simp [embedMul7K1, mul_comm]
        · intro j _ hj; have : 6 + j.val ≠ 12 := fun h => hj (Fin.ext (by dsimp; omega)); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi6 : i.val ≠ 6 := fun h => hi (Fin.ext h)
        have hne : i.val + j.val ≠ (⟨12, by omega⟩ : Fin 13).val := by dsimp; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 12 _)
  have houtMid : ∀ r : Fin 11,
      boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 6 6 y r) ∈ affineSubspace 12 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 6 6 y r) +
        ((∑ j : Fin 7, if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul7K1 c0 c6 y (Fin.natAdd 7 j)))
          else 0) +
         (∑ i : Fin 6, if i.val + 6 = r.val then
            boolToZ2 c6 • (fun y => boolToZ2 (y (Fin.castAdd 6 i)))
          else 0)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply,
        Finset.sum_apply]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ j : Fin 7, if (0 : Fin 7).val + j.val = r.val + 1 then
            boolToZ2 (embedMul7K1 c0 c6 y (Fin.castAdd 7 0)) *
              boolToZ2 (embedMul7K1 c0 c6 y (Fin.natAdd 7 j))
          else 0) =
          ∑ j : Fin 7, (if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul7K1 c0 c6 y (Fin.natAdd 7 j)))
          else 0) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul7K1]
        · rfl
      have hsucc : (∑ i : Fin 6, ∑ j : Fin 7,
          if i.succ.val + j.val = r.val + 1 then
            boolToZ2 (embedMul7K1 c0 c6 y (Fin.castAdd 7 i.succ)) *
              boolToZ2 (embedMul7K1 c0 c6 y (Fin.natAdd 7 j))
          else 0) =
          (∑ i : Fin 6, ∑ j : Fin 6,
            if i.val + j.val = r.val then
              boolToZ2 (y (Fin.castAdd 6 i)) * boolToZ2 (y (Fin.natAdd 6 j))
            else 0) +
          ∑ i : Fin 6, (if i.val + 6 = r.val then
            boolToZ2 c6 • (fun y => boolToZ2 (y (Fin.castAdd 6 i)))
          else 0) y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : (i.succ.val + (Fin.castSucc j).val = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 7 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 7 i.succ).val ≠ 13 := by simp; omega
            have hj1 : (Fin.natAdd 7 (Fin.castSucc j)).val ≠ 0 := by simp
            have hj2 : (Fin.natAdd 7 (Fin.castSucc j)).val ≠ 13 := by simp; omega
            simp only [embedMul7K1, hi1, hi2, hj1, hj2, ↓reduceDIte]
            congr 2; apply congrArg y; ext; simp
          · rfl
        · have hiff : (i.succ.val + (Fin.last 6).val = r.val + 1) ↔ (i.val + 6 = r.val) := by
            simp only [Fin.val_succ, Fin.val_last]; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 7 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 7 i.succ).val ≠ 13 := by simp; omega
            have hj2 : (Fin.natAdd 7 (Fin.last 6)).val = 13 := by simp
            simp only [embedMul7K1, hi1, hi2, hj2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
            rw [mul_comm]
            apply congrArg (boolToZ2 c6 * ·)
            apply congrArg boolToZ2
            apply congrArg y
            ext; simp
          · rfl
      rw [h0, hsucc]; ring
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · split_ifs
      · exact Submodule.smul_mem _ _ (embedMul7K1_isAffineMap c0 c6 _)
      · exact Submodule.zero_mem _
    · split_ifs
      · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 12 _)
      · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · by_cases hr12 : r.val = 12
      · have : r = ⟨12, by omega⟩ := Fin.ext hr12
        rw [this]; exact Submodule.mem_sup_left hout12
      · let r' : Fin 11 := ⟨r.val - 1, by omega⟩
        have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
        have heq : boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨r'.val + 1, by omega⟩) =
            (boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨r'.val + 1, by omega⟩) +
             boolFunToZ2 (fun y => polyMulF2Asym 6 6 y r')) +
            boolFunToZ2 (fun y => polyMulF2Asym 6 6 y r') := by
          rw [add_assoc, f2fun_add_self, add_zero]
        dsimp only; rw [hr, heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 6 6 y r') =
        (boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 6 6 y r')) +
        boolFunToZ2 (fun y => polyMulF2 7 (embedMul7K1 c0 c6 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 7 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul7K2 (c0 c6 : Bool) :
    ambientSubspace (fun y => polyMulF2 7 (embedMul7K2 c0 c6 y)) =
      ambientSubspace (polyMulF2Asym 6 6) := by
  have h1 := sup_map_pullbackLin_ambientSubspace
    (isAffineMap_comp (mulSymGen_isAffineMap 6 6 .S) (embedMul7K1_isAffineMap c0 c6))
    (fun z => polyMulF2Asym 7 7 (mulSymGen 7 7 .S z))
  have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 7 7 .S)
    (mulSymGen_isAffineMap 7 7 .S) (mulSymGen_invol checkPascalValid_7_7 .S) (polyMulF2Asym 7 7)
  have h3 := sup_map_pullbackLin_ambientSubspace
    (isAffineMap_comp (mulSymGen_isAffineMap 6 6 .S) (embedMul7K1_isAffineMap c0 c6))
    (polyMulF2Asym 7 7)
  have h4 := sup_map_pullbackLin_ambientSubspace (mulSymGen_isAffineMap 6 6 .S)
    (fun z => polyMulF2Asym 7 7 (embedMul7K1 c0 c6 z))
  change ambientSubspace (fun y => polyMulF2Asym 7 7 (mulSymGen 7 7 .S (embedMul7K1 c0 c6 (mulSymGen 6 6 .S y)))) = _
  rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_7_7 .S, h3, ← h4]
  have hK1 : ambientSubspace (fun z => polyMulF2Asym 7 7 (embedMul7K1 c0 c6 z)) =
      ambientSubspace (polyMulF2Asym 6 6) := ambientSubspace_embedMul7K1 c0 c6
  rw [hK1, mulSymGen_ambientSubspace checkPascalValid_6_6 .S]
  exact sup_eq_right.mpr le_sup_left

theorem projMul7A0_lt (l : ℕ) (c0 : Bool) : projMul7A0 l c0 < 2 ^ 13 := by
  unfold projMul7A0
  have h1 : (l >>> 1) &&& 8191 < 2 ^ 13 := by
    have : 8191 = 2 ^ 13 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (if c0 then 1 <<< 6 else 0) < 2 ^ 13 := by cases c0 <;> decide
  exact Nat.xor_lt_two_pow h1 h2

theorem projMul7B0_lt (l : ℕ) (c0 : Bool) : projMul7B0 l c0 < 2 ^ 13 := by
  unfold projMul7B0
  have h1 : (l >>> 8) &&& 63 < 2 ^ 13 := by
    have : 63 = 2 ^ 6 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have h2 : ((l &&& 127) ^^^ (if c0 then 1 else 0)) <<< 6 < 2 ^ 13 := by
    have ha : l &&& 127 < 2 ^ 7 := by
      have : 127 = 2 ^ 7 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c0 then 1 else 0) < 2 ^ 7 := by cases c0 <;> decide
    have hx := Nat.xor_lt_two_pow ha hb
    rw [Nat.shiftLeft_eq]
    omega
  exact Nat.or_lt_two_pow h1 h2

theorem projMul7K1_lt (l : ℕ) (c0 c6 : Bool) : projMul7K1 l c0 c6 < 2 ^ 12 := by
  unfold projMul7K1
  have h1 : (l >>> 1) &&& 4095 < 2 ^ 12 := by
    have : 4095 = 2 ^ 12 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (if c0 then 1 <<< 6 else 0) < 2 ^ 12 := by cases c0 <;> decide
  have h3 : (if c6 then 1 <<< 5 else 0) < 2 ^ 12 := by cases c6 <;> decide
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3

theorem projMul7K2_lt (l : ℕ) (c0 c6 : Bool) : projMul7K2 l c0 c6 < 2 ^ 12 := by
  unfold projMul7K2
  have h1 : (l &&& 63) ^^^ (if c0 then 1 else 0) < 2 ^ 12 := by
    have ha : l &&& 63 < 2 ^ 6 := by
      have : 63 = 2 ^ 6 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c0 then 1 else 0) < 2 ^ 6 := by cases c0 <;> decide
    exact lt_trans (Nat.xor_lt_two_pow ha hb) (by decide)
  have h2 : (((l >>> 8) &&& 63) ^^^ (if c6 then 32 else 0)) <<< 6 < 2 ^ 12 := by
    have ha : (l >>> 8) &&& 63 < 2 ^ 6 := by
      have : 63 = 2 ^ 6 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c6 then 32 else 0) < 2 ^ 6 := by cases c6 <;> decide
    have hx := Nat.xor_lt_two_pow ha hb
    rw [Nat.shiftLeft_eq]
    omega
  exact Nat.or_lt_two_pow h1 h2

theorem pullbackLin_embedMul7A0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul7A0 c0) (mul7Q0 + linForm (natToVec 14 l) + constFun c) =
        constFun c' + linForm (natToVec 13 (projMul7A0 l c0)) := by
  refine ⟨c + natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul7Q0_apply, constFun, linForm]
  rw [Fin.sum_univ_succ]
  have hq : boolToZ2 (embedMul7A0 c0 y ⟨0, by omega⟩) * boolToZ2 (embedMul7A0 c0 y ⟨7, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) := by simp [embedMul7A0]
  have h0 : natToVec 14 l 0 * boolToZ2 (embedMul7A0 c0 y 0) =
      natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul7A0]
  have hrest : (∑ k : Fin 13, natToVec 14 l k.succ * boolToZ2 (embedMul7A0 c0 y k.succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) =
      ∑ k : Fin 13, natToVec 13 (projMul7A0 l c0) k * boolToZ2 (y k) := by
    have hsplit : boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) =
        ∑ k : Fin 13, (if k.val = 6 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨6, by omega⟩ : Fin 13)]
      · simp
      · intro k _ hk; have : k.val ≠ 6 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul7A0 c0 y k.succ = y k := by
      unfold embedMul7A0
      have hk0 : k.succ.val ≠ 0 := by simp
      simp only [hk0, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul]
    congr 1
    simp only [natToVec, projMul7A0, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, add_comm 1 k.val]
    have h8191 : (8191 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h8191, Bool.and_true]
    have hbit6 : (if c0 = true then 1 <<< 6 else 0).testBit k.val = (c0 && decide (k.val = 6)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 6 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    rw [hbit6]
    have haux : ∀ (b a0 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) =
        if xor b a0 = true then 1 else 0 := by decide
    have h6e : (if k.val = 6 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 6)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h6 : k.val = 6 <;> simp [h6, boolToZ2]
    rw [h6e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 6))
  rw [hq, h0]
  calc boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) +
        (natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ∑ x : Fin 13, natToVec 14 l x.succ * boolToZ2 (embedMul7A0 c0 y x.succ)) + c
      = c + natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 13, natToVec 14 l x.succ * boolToZ2 (embedMul7A0 c0 y x.succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩)) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul7B0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul7B0 c0) (mul7Q0 + linForm (natToVec 14 l) + constFun c) =
        constFun c' + linForm (natToVec 13 (projMul7B0 l c0)) := by
  have hS_q0 : pullbackLin (mulSymS 7 7) mul7Q0 = mul7Q0 := by
    funext x; simp [pullbackLin_apply, mul7Q0_apply, mulSymS, mul_comm]
  have hS_lin : pullbackLin (mulSymS 7 7) (linForm (natToVec 14 l)) =
      linForm (natToVec 14 (symActGen 7 7 .S l)) := by
    funext x; exact mulSymGen_linForm 7 7 .S l x
  have hcomp : pullbackLin (embedMul7B0 c0) (mul7Q0 + linForm (natToVec 14 l) + constFun c) =
      pullbackLin (embedMul7A0 c0) (mul7Q0 + linForm (natToVec 14 (symActGen 7 7 .S l)) + constFun c) := by
    rw [show embedMul7B0 c0 = fun y => mulSymS 7 7 (embedMul7A0 c0 y) from rfl, pullbackLin_comp]
    apply congrArg (pullbackLin (embedMul7A0 c0))
    rw [map_add, map_add, hS_q0, hS_lin]
    rfl
  rw [hcomp]
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul7A0_q0 (symActGen 7 7 .S l) c c0
  refine ⟨c', hc'.trans ?_⟩
  apply congrArg (constFun c' + ·)
  apply congrArg linForm
  funext k
  simp only [natToVec]
  have hbit : (projMul7A0 (symActGen 7 7 .S l) c0).testBit k.val = (projMul7B0 l c0).testBit k.val := by
    have h8191 : (8191 : ℕ) = 2 ^ 13 - 1 := by decide
    have h127 : (127 : ℕ) = 2 ^ 7 - 1 := by decide
    have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
    have hsh7 : (1 <<< 7 : ℕ) - 1 = 2 ^ 7 - 1 := by decide
    have h64 : ∀ j, (64 : ℕ).testBit j = decide (j = 6) := fun j => by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h1 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    simp only [projMul7A0, projMul7B0, symActGen, beq_self_eq_true, ↓reduceIte,
      h8191, h127, h63, hsh7,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    have hk := k.isLt
    by_cases h6 : k.val < 6
    · have hnot7 : ¬ (7 ≤ 1 + k.val) := by omega
      have hnot6 : ¬ (6 ≤ k.val) := by omega
      have hlt7 : 1 + k.val < 7 := by omega
      have hne6 : k.val ≠ 6 := by omega
      have hadd : 7 + (1 + k.val) = 8 + k.val := by omega
      cases c0 <;> simp [hk, h6, hnot7, hnot6, hlt7, hne6, h64, hadd]
    · have hge7 : 7 ≤ 1 + k.val := by omega
      have hge6 : 6 ≤ k.val := by omega
      have hnot7 : ¬ (1 + k.val < 7) := by omega
      have hsub7 : 1 + k.val - 7 = k.val - 6 := by omega
      have hlt7 : k.val - 6 < 7 := by omega
      have hiff0 : (k.val - 6 = 0) ↔ (k.val = 6) := by omega
      cases c0 <;> simp [hk, h6, hge7, hge6, hnot7, hsub7, hlt7, h64, h1, hiff0]
  rw [hbit]

theorem pullbackLin_embedMul7K1_q0inf (l : ℕ) (c : ZMod 2) (c0 c6 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul7K1 c0 c6) (mul7Q0 + mul7QInf + linForm (natToVec 14 l) + constFun c) =
        constFun c' + linForm (natToVec 12 (projMul7K1 l c0 c6)) := by
  refine ⟨c + natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 14 l ⟨13, by omega⟩ * boolToZ2 c6, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul7Q0_apply, mul7QInf_apply, constFun, linForm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hq0 : boolToZ2 (embedMul7K1 c0 c6 y ⟨0, by omega⟩) * boolToZ2 (embedMul7K1 c0 c6 y ⟨7, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) := by simp [embedMul7K1]
  have hqi : boolToZ2 (embedMul7K1 c0 c6 y ⟨6, by omega⟩) * boolToZ2 (embedMul7K1 c0 c6 y ⟨13, by omega⟩) =
      boolToZ2 (y ⟨5, by omega⟩) * boolToZ2 c6 := by simp [embedMul7K1]
  have h0 : natToVec 14 l 0 * boolToZ2 (embedMul7K1 c0 c6 y 0) =
      natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul7K1]
  have h13 : natToVec 14 l (Fin.last 12).succ * boolToZ2 (embedMul7K1 c0 c6 y (Fin.last 12).succ) =
      natToVec 14 l ⟨13, by omega⟩ * boolToZ2 c6 := by simp [embedMul7K1]
  have hrest : (∑ k : Fin 12, natToVec 14 l (Fin.castSucc k).succ *
      boolToZ2 (embedMul7K1 c0 c6 y (Fin.castSucc k).succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) + boolToZ2 (y ⟨5, by omega⟩) * boolToZ2 c6 =
      ∑ k : Fin 12, natToVec 12 (projMul7K1 l c0 c6) k * boolToZ2 (y k) := by
    have hsp6 : boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) =
        ∑ k : Fin 12, (if k.val = 6 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨6, by omega⟩ : Fin 12)]
      · simp
      · intro k _ hk; have : k.val ≠ 6 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsp5 : boolToZ2 (y ⟨5, by omega⟩) * boolToZ2 c6 =
        ∑ k : Fin 12, (if k.val = 5 then boolToZ2 c6 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 12)]
      · simp [mul_comm]
      · intro k _ hk; have : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp6, hsp5, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul7K1 c0 c6 y (Fin.castSucc k).succ = y k := by
      unfold embedMul7K1
      have hk0 : (Fin.castSucc k).succ.val ≠ 0 := by simp
      have hk13 : (Fin.castSucc k).succ.val ≠ 13 := by simp; omega
      simp only [hk0, hk13, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul, ← add_mul]
    congr 1
    simp only [natToVec, projMul7K1, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, Fin.val_castSucc, add_comm 1 k.val]
    have h4095 : (4095 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h4095, Bool.and_true]
    have hbit6 : (if c0 = true then 1 <<< 6 else 0).testBit k.val = (c0 && decide (k.val = 6)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 6 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    have hbit5 : (if c6 = true then 1 <<< 5 else 0).testBit k.val = (c6 && decide (k.val = 5)) := by
      cases c6
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 5 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    rw [hbit6, hbit5]
    have haux : ∀ (b a0 a6 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) + (if a6 = true then 1 else 0) =
        if xor (xor b a0) a6 = true then 1 else 0 := by decide
    have h6e : (if k.val = 6 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 6)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h6 : k.val = 6 <;> simp [h6, boolToZ2]
    have h5e : (if k.val = 5 then boolToZ2 c6 else 0) = if (c6 && decide (k.val = 5)) = true then (1 : ZMod 2) else 0 := by
      cases c6 <;> by_cases h5 : k.val = 5 <;> simp [h5, boolToZ2]
    rw [h6e, h5e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 6)) (c6 && decide (k.val = 5))
  rw [hq0, hqi, h0, h13]
  calc boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) + boolToZ2 (y ⟨5, by omega⟩) * boolToZ2 c6 +
        (natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 12, natToVec 14 l (Fin.castSucc x).succ * boolToZ2 (embedMul7K1 c0 c6 y (Fin.castSucc x).succ)) +
            natToVec 14 l ⟨13, by omega⟩ * boolToZ2 c6)) + c
      = c + natToVec 14 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 14 l ⟨13, by omega⟩ * boolToZ2 c6 +
          ((∑ x : Fin 12, natToVec 14 l (Fin.castSucc x).succ * boolToZ2 (embedMul7K1 c0 c6 y (Fin.castSucc x).succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨6, by omega⟩) + boolToZ2 (y ⟨5, by omega⟩) * boolToZ2 c6) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul7K2_q0inf (l : ℕ) (c : ZMod 2) (c0 c6 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul7K2 c0 c6) (mul7Q0 + mul7QInf + linForm (natToVec 14 l) + constFun c) =
        constFun c' + linForm (natToVec 12 (projMul7K2 l c0 c6)) := by
  have hS_q0 : pullbackLin (mulSymS 7 7) mul7Q0 = mul7Q0 := by
    funext x; simp [pullbackLin_apply, mul7Q0_apply, mulSymS, mul_comm]
  have hS_qinf : pullbackLin (mulSymS 7 7) mul7QInf = mul7QInf := by
    funext x; simp [pullbackLin_apply, mul7QInf_apply, mulSymS, mul_comm]
  have hS_lin : pullbackLin (mulSymS 7 7) (linForm (natToVec 14 l)) =
      linForm (natToVec 14 (symActGen 7 7 .S l)) := by
    funext x; exact mulSymGen_linForm 7 7 .S l x
  have hcomp : pullbackLin (embedMul7K2 c0 c6) (mul7Q0 + mul7QInf + linForm (natToVec 14 l) + constFun c) =
      pullbackLin (mulSymS 6 6) (pullbackLin (embedMul7K1 c0 c6)
        (mul7Q0 + mul7QInf + linForm (natToVec 14 (symActGen 7 7 .S l)) + constFun c)) := by
    rw [show embedMul7K2 c0 c6 = fun y => mulSymS 7 7 (embedMul7K1 c0 c6 (mulSymS 6 6 y)) from rfl,
        pullbackLin_comp, pullbackLin_comp]
    apply congrArg (pullbackLin (mulSymS 6 6))
    apply congrArg (pullbackLin (embedMul7K1 c0 c6))
    rw [map_add, map_add, map_add, hS_q0, hS_qinf, hS_lin]
    rfl
  rw [hcomp]
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul7K1_q0inf (symActGen 7 7 .S l) c c0 c6
  rw [hc', map_add]
  refine ⟨c', ?_⟩
  funext y
  simp only [Pi.add_apply, pullbackLin_apply, constFun]
  congr 1
  change linForm (natToVec (6 + 6) (projMul7K1 (symActGen 7 7 .S l) c0 c6)) (mulSymGen 6 6 .S y) = _
  rw [mulSymGen_linForm 6 6 .S (projMul7K1 (symActGen 7 7 .S l) c0 c6) y]
  congr 1
  funext k
  simp only [natToVec]
  have hbit : (symActGen 6 6 .S (projMul7K1 (symActGen 7 7 .S l) c0 c6)).testBit k.val =
      (projMul7K2 l c0 c6).testBit k.val := by
    have h4095 : (4095 : ℕ) = 2 ^ 12 - 1 := by decide
    have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
    have hsh7 : (1 <<< 7 : ℕ) - 1 = 2 ^ 7 - 1 := by decide
    have hsh6 : (1 <<< 6 : ℕ) - 1 = 2 ^ 6 - 1 := by decide
    have h64 : ∀ j, (64 : ℕ).testBit j = decide (j = 6) := fun j => by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h32 : ∀ j, (32 : ℕ).testBit j = decide (j = 5) := fun j => by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h1 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    simp only [projMul7K1, projMul7K2, symActGen, beq_self_eq_true, ↓reduceIte,
      h4095, h63, hsh7, hsh6,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    have hk := k.isLt
    by_cases h6 : k.val < 6
    · have hnot6 : ¬ (6 ≤ k.val) := by omega
      have hge7 : 7 ≤ 1 + (6 + k.val) := by omega
      have hnot7 : ¬ (1 + (6 + k.val) < 7) := by omega
      have hsub : 1 + (6 + k.val) - 7 = k.val := by omega
      have hlt7 : k.val < 7 := by omega
      have hlt12 : 6 + k.val < 12 := by omega
      have hne5 : 6 + k.val ≠ 5 := by omega
      cases c0 <;> cases c6 <;> simp [h6, hnot6, hge7, hnot7, hsub, hlt7, hlt12, hne5, h64, h32, h1]
    · have hge6 : 6 ≤ k.val := by omega
      have hlt6 : k.val - 6 < 6 := by omega
      have hlt12 : k.val - 6 < 12 := by omega
      have hnot7 : ¬ (7 ≤ 1 + (k.val - 6)) := by omega
      have hlt7 : 1 + (k.val - 6) < 7 := by omega
      have hne6 : k.val - 6 ≠ 6 := by omega
      have hadd : 7 + (1 + (k.val - 6)) = 8 + (k.val - 6) := by omega
      have hne0 : k.val ≠ 0 := by omega
      cases c0 <;> cases c6 <;> simp [h6, hge6, hlt6, hlt12, hnot7, hlt7, hne6, hadd, hne0, h64, h32, h1]
  rw [hbit]

/-! ## Section 3: Explicit `22`-AND CRT Bilinear Circuit for `Mul_7` (`polyMulF2_7_mc_le_22`) -/

def mul7GateU : Fin 22 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 127 | ⟨2, _⟩ => 109 | ⟨3, _⟩ => 54 | ⟨4, _⟩ => 91
  | ⟨5, _⟩ => 105 | ⟨6, _⟩ => 58 | ⟨7, _⟩ => 116 | ⟨8, _⟩ => 83 | ⟨9, _⟩ => 29
  | ⟨10, _⟩ => 78 | ⟨11, _⟩ => 57 | ⟨12, _⟩ => 114 | ⟨13, _⟩ => 92 | ⟨14, _⟩ => 75
  | ⟨15, _⟩ => 101 | ⟨16, _⟩ => 46 | ⟨17, _⟩ => 64 | ⟨18, _⟩ => 32 | ⟨19, _⟩ => 96
  | ⟨20, _⟩ => 16 | ⟨21, _⟩ => 64 | ⟨_ + 22, h⟩ => absurd h (by omega)

def mul7GateV : Fin 22 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 127 | ⟨2, _⟩ => 109 | ⟨3, _⟩ => 54 | ⟨4, _⟩ => 91
  | ⟨5, _⟩ => 105 | ⟨6, _⟩ => 58 | ⟨7, _⟩ => 116 | ⟨8, _⟩ => 83 | ⟨9, _⟩ => 29
  | ⟨10, _⟩ => 78 | ⟨11, _⟩ => 57 | ⟨12, _⟩ => 114 | ⟨13, _⟩ => 92 | ⟨14, _⟩ => 75
  | ⟨15, _⟩ => 101 | ⟨16, _⟩ => 46 | ⟨17, _⟩ => 64 | ⟨18, _⟩ => 32 | ⟨19, _⟩ => 96
  | ⟨20, _⟩ => 64 | ⟨21, _⟩ => 16 | ⟨_ + 22, h⟩ => absurd h (by omega)

def mul7OutGates : Fin 13 → List (Fin 22)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [0, 1, 2, 3, 5, 6, 9, 12, 13, 15, 17, 19, 20, 21]
  | ⟨2, _⟩ => [0, 2, 4, 7, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21]
  | ⟨3, _⟩ => [1, 6, 8, 9, 10, 11, 12, 16, 18, 20, 21]
  | ⟨4, _⟩ => [1, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19]
  | ⟨5, _⟩ => [1, 5, 8, 10, 12, 13, 15, 17]
  | ⟨6, _⟩ => [1, 5, 6, 9, 13, 14, 16]
  | ⟨7, _⟩ => [0, 1, 5, 6, 7, 10, 11, 14, 15]
  | ⟨8, _⟩ => [0, 2, 3, 5, 7, 8, 9, 13, 14, 16, 17, 19, 20, 21]
  | ⟨9, _⟩ => [0, 1, 2, 4, 5, 8, 10, 11, 12, 13, 14, 17, 18, 20, 21]
  | ⟨10, _⟩ => [18, 20, 21]
  | ⟨11, _⟩ => [17, 18, 19]
  | ⟨12, _⟩ => [17]

/-- Explicit `22`-AND CRT bilinear circuit computing `polyMulF2 7 : 𝔽₂¹⁴ → 𝔽₂¹³`. -/
def polyMulF2_7_circuit : MCCircuit 14 13 where
  mcSize := 22
  program := mkBilinearProg 7 7 (fun k => if h : k < 22 then mul7GateU ⟨k, h⟩ else 0)
    (fun k => if h : k < 22 then mul7GateV ⟨k, h⟩ else 0) 22
  outputs := fun r => affineOfGates 14 (mul7OutGates r)

private theorem mul7_nodup : ∀ r : Fin 13, (mul7OutGates r).Nodup := by decide +kernel

private theorem mul7_bilinear_check :
    ∀ (r : Fin 13) (i j : Fin 7),
      ((mul7OutGates r).map (fun g =>
        if (mul7GateU g).testBit i.val && (mul7GateV g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0 := by
  decide +kernel

/-- **Explicit 22-`AND` Upper Bound (`polyMulF2_7_mc_le_22`):**
Computes `polyMulF2 7 : 𝔽₂¹⁴ → 𝔽₂¹³` identically in `22` `AND` gates (matching `R_{𝔽₂}(Mul_7) = 22`). -/
theorem polyMulF2_7_mc_le_22 :
    ∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2 7 x :=
  polyMulF2Asym_mc_upper_of_bilinear 7 7 22 mul7GateU mul7GateV mul7OutGates mul7_nodup mul7_bilinear_check

end MulMCFiniteLadder.Mul7.Core
