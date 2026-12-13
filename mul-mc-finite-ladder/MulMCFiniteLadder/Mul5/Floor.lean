module

public import MulMCFiniteLadder.Mul5.Core
public import MulMCFiniteLadder.Mul5.ZeroSATBase
public import MulMCFiniteLadder.Mul5.CleanTier1Engine
public import MulMCFiniteLadder.Mul5.Shard0
public import MulMCFiniteLadder.Mul5.Shard1
public import MulMCFiniteLadder.Mul5.Shard2
public import MulMCFiniteLadder.Mul5.Shard3
public import MulMCFiniteLadder.Mul5.Shard4
public import MulMCFiniteLadder.Mul5.Shard5
public import MulMCFiniteLadder.Mul5.Shard6
public import MulMCFiniteLadder.Mul5.Shard7
public import MulMCFiniteLadder.Mul5.Shard8
public import MulMCFiniteLadder.Mul5.Shard9
public import MulMCFiniteLadder.Mul5.Shard10
public import MulMCFiniteLadder.Mul5.Shard11
public import MulMCFiniteLadder.Mul5.Shard12
public import MulMCFiniteLadder.Mul5.Shard13
public import MulMCFiniteLadder.Mul5.Shard14
public import MulMCFiniteLadder.Mul5.Shard15
public import MulMCFiniteLadder.Mul5.Shard16
public import MulMCFiniteLadder.Mul5.Shard17
public import MulMCFiniteLadder.Mul5.Shard18
public import MulMCFiniteLadder.Mul5.Shard19

/-!
# Wave 36D — Mission 2: Unconditional Multiplicative Complexity Bounds for `Mul₅` (`12 ≤ MC(Mul₅) ≤ 13`)

Proves unconditionally with 100% Zero-SAT, kernel-checked algebraic certificates:
* **`polyMulF2_5_mc_ge_12`:** `12 ≤ C.mcSize` for every unrestricted-depth `MCCircuit 10 9` computing `polyMulF2 5`.
* **`polyMulF2_5_b2_nonlinear_ge_12`:** `12 ≤ C.nonlinearGateCount` for every `B2Circuit 10 9` computing `polyMulF2 5`.
* **`polyMulF2_5_mc_le_13`:** `∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2 5 x`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace MulMCFiniteLadder.Mul5.Floor

open scoped BigOperators Matrix
open MulMCFiniteLadder.Mul5.Core
open MulMCFiniteLadder.Mul5.ZeroSATBase
open MulMCFiniteLadder.Mul5.CleanTier1Engine

/-! ## Section 1: Exact `finrank` of `ambientSubspace (polyMulF2Asym na nb)` -/

private theorem castAdd_ne_natAdd {na nb : ℕ} (i : Fin na) (j : Fin nb) :
    Fin.castAdd nb i ≠ Fin.natAdd na j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega


private theorem mulOutFun_eq_sum (na nb : ℕ) (r : Fin (na + nb - 1)) :
    mulOutFun na nb r =
      ∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = r.val then (1 : ZMod 2) else 0) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  split_ifs <;> simp

private theorem mulQuadMask_eq_sum (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelEntry na nb m i j •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulQuadMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mulOutFun_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : (∑ r : Fin (na + nb - 1),
      m r * ((if i.val + j.val = r.val then (1 : ZMod 2) else 0) *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x)) =
      hankelEntry na nb m i j *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x := by
    rw [Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1))]
    · simp [hankelEntry]
    · intro r _ hr
      have hne : i.val + j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hsingle


private theorem mulQuadMask_mem_polySubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ polySubspace (na + nb) 2 := by
  rw [mulQuadMask_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace ?_)
  exact (Finset.card_le_two)

private theorem ambientSubspace_mulAsym_le_polySubspace (na nb : ℕ) :
    ambientSubspace (polyMulF2Asym na nb) ≤ polySubspace (na + nb) 2 := by
  apply sup_le (affineSubspace_le_polySubspace (by omega))
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  have heq : boolFunToZ2 (fun x => polyMulF2Asym na nb x r) = mulQuadMask na nb (Pi.single r 1) := by
    unfold mulQuadMask mulOutFun
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only
  rw [heq]
  exact mulQuadMask_mem_polySubspace na nb _

private theorem mulQuadMask_mem_ambientSubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ ambientSubspace (polyMulF2Asym na nb) := by
  unfold mulQuadMask
  refine Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self r)))

private theorem ambientSubspace_mulAsym_decomp {na nb : ℕ} {f : F2Fun (na + nb)}
    (hf : f ∈ ambientSubspace (polyMulF2Asym na nb)) :
    ∃ (m : Fin (na + nb - 1) → ZMod 2) (a : F2Fun (na + nb)),
      a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hqm : ∃ m : Fin (na + nb - 1) → ZMod 2, q = mulQuadMask na nb m := by
    refine Submodule.span_induction (p := fun u _ => ∃ m, u = mulQuadMask na nb m) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      unfold mulQuadMask mulOutFun
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    · exact ⟨0, by simp [mulQuadMask]⟩
    · rintro u v _ _ ⟨mu, rfl⟩ ⟨mv, rfl⟩
      exact ⟨mu + mv, by simp [mulQuadMask, add_smul, Finset.sum_add_distrib]⟩
    · rintro c u _ ⟨mu, rfl⟩
      exact ⟨c • mu, by simp [mulQuadMask, Finset.smul_sum, smul_smul]⟩
  obtain ⟨m, rfl⟩ := hqm
  exact ⟨m, a, ha, add_comm a _⟩

private theorem mulQuadMask_add (na nb : ℕ) (m₁ m₂ : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m₁ + mulQuadMask na nb m₂ = mulQuadMask na nb (m₁ + m₂) := by
  simp [mulQuadMask, add_smul, Finset.sum_add_distrib]

private theorem mulQuadMask_zero (na nb : ℕ) :
    mulQuadMask na nb 0 = 0 := by
  simp [mulQuadMask]

/-- Exact 4-term bipartite degree-4 ANF formula for `mulQuadMask m₁ * mulQuadMask m₂`. -/

private theorem altMat_mulQuadMask_AA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₁) (Fin.castAdd nb i₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [castAdd_ne_natAdd]

private theorem altMat_mulQuadMask_BB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₁ j₂ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₁) (Fin.natAdd na j₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [(castAdd_ne_natAdd _ _).symm]

private theorem altMat_mulQuadMask_AB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₀ : Fin na) (j₀ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₀) (Fin.natAdd na j₀) =
      hankelEntry na nb m i₀ j₀ := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j₀)]
      simp
    · intro j _ hj
      rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j)]
      simp [hj.symm, castAdd_ne_natAdd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
    simp [hi.symm, castAdd_ne_natAdd]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem altMat_mulQuadMask_BA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₀ : Fin nb) (i₀ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₀) (Fin.castAdd nb i₀) =
      hankelEntry na nb m i₀ j₀ := by
  rw [altMat_symm, altMat_mulQuadMask_AB]

private theorem ambientSubspace_mulAsym_finrank {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2Asym na nb)) =
      (na + nb) + 1 + (na + nb - 1) := by
  let V := (Fin (na + nb - 1) → ZMod 2) × ZMod 2 × (Fin (na + nb) → ZMod 2)
  let φ : V →ₗ[ZMod 2] ambientSubspace (polyMulF2Asym na nb) :=
    { toFun := fun p =>
        ⟨mulQuadMask na nb p.1 + constFun p.2.1 + linForm p.2.2,
          Submodule.add_mem _ (Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb p.1)
            (Submodule.mem_sup_left (constFun_mem_affineSubspace p.2.1)))
            (Submodule.mem_sup_left (linForm_mem_affineSubspace p.2.2))⟩
      map_add' := fun p q => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) + linForm (p.2.2 + q.2.2)) x =
          (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x +
          (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (r • p.1) + constFun (d := na + nb) (r * p.2.1) + linForm (r • p.2.2)) x =
          r * (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hfun : mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) +
          linForm (p.2.2 + q.2.2) = 0 := by
        have hval := congrArg Subtype.val hpq
        funext x
        have hx : (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x =
            (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x := congrFun hval x
        have hadd := congrArg (· + (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x) hx
        rw [z2_add_self] at hadd
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd ⊢
        rw [← hadd]; ring
      have hm : p.1 + q.1 = 0 := by
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hfun
        rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
          altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt
        simpa [altMat] using halt
      rw [hm, mulQuadMask_zero, zero_add] at hfun
      have hc : p.2.1 + q.2.1 = 0 := by
        have h0 := congrFun hfun (fun _ => false)
        simpa [constFun, linForm, boolToZ2] using h0
      rw [hc] at hfun
      have hw : p.2.2 + q.2.2 = 0 := by
        funext k
        have hk := congrFun hfun (basisVec k)
        simp only [Pi.add_apply, constFun, linForm, zero_add, Pi.zero_apply, basisVec] at hk
        rw [Finset.sum_eq_single k] at hk
        · simpa [boolToZ2] using hk
        · intro j _ hjk; simp [hjk, boolToZ2]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 : p.1 = q.1 := by
        funext r
        have := congrFun hm r
        have hadd := congrArg (· + q.1 r) this
        simpa [add_assoc, z2_add_self] using hadd
      have h2 : p.2.1 = q.2.1 := by
        have hadd := congrArg (· + q.2.1) hc
        simpa [add_assoc, z2_add_self] using hadd
      have h3 : p.2.2 = q.2.2 := by
        funext k
        have := congrFun hw k
        have hadd := congrArg (· + q.2.2 k) this
        simpa [add_assoc, z2_add_self] using hadd
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨f, hf⟩
      obtain ⟨m, a, ha, rfl⟩ := ambientSubspace_mulAsym_decomp hf
      obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
      exact ⟨(m, c, w), by apply Subtype.ext; simp [φ, add_assoc]⟩
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [← heq]
  simp only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]
  omega



/-! ## Section 2: `Mul₅` Self `Case1Cert` & 3-Bit `rk2Closure` Decomposition -/

private def qms_m5_self : Fin 9 → ℕ :=
  fun i => match i.val with
  | 0 => 16
  | 1 => 4128
  | 2 => 532544
  | 3 => 34619520
  | 4 => 1142980864
  | 5 => 2285961216
  | 6 => 4571791360
  | 7 => 9126805504
  | 8 => 17179869184
  | _ => 16

private def c1_m5_self : Case1Cert 10 9 qms_m5_self where
  qstarBasis := [(1, 32, 1), (256, 512, 16), (511, 992, 31)]
  qstarChecks := [6, 10, 18, 34, 66, 130]
  minors4 := [(0, 1, 6, 7), (0, 1, 8, 9), (0, 2, 6, 8), (2, 3, 8, 9), (1, 2, 8, 9), (0, 1, 5, 6), (3, 4, 8, 9)]
  minors6 := [(0, 1, 2, 5, 6, 7), (1, 2, 3, 7, 8, 9), (0, 2, 4, 5, 7, 9), (0, 3, 4, 5, 8, 9), (2, 3, 4, 7, 8, 9), (0, 1, 2, 6, 7, 8), (0, 1, 4, 5, 6, 9), (0, 1, 2, 5, 7, 8), (0, 1, 3, 5, 6, 9)]
  candLams := [108]
  rk4Entries := []
  hIndep := by decide +kernel
  hQstarFac := by decide +kernel
  hQstarSpan := by decide +kernel
  hMinors4 := by decide +kernel
  hLamsValid := by decide +kernel
  hCase1Check := by decide +kernel


private theorem mulPureQuadMask_5_5_eq : mulPureQuadMask 5 5 = qms_m5_self := by
  funext r; fin_cases r <;> decide

private theorem ambientSubspace_m5_eq :
    ambientSubspace (polyMulF2 5) = ambientSubspace (quadMapOfMasks (d := 10) qms_m5_self) := by
  rw [← polyMulF2Asym_5_5, ambientSubspace_polyMulF2Asym_eq_quadMapOfMasks, mulPureQuadMask_5_5_eq]

private theorem qms5_bit_iff (r : Fin 9) (p q : Fin 10) :
    (p.val < q.val ∧ (qms_m5_self r).testBit (pairIdx 10 p.val q.val) = true) ↔
    (p.val < 5 ∧ 5 ≤ q.val ∧ p.val + (q.val - 5) = r.val) := by
  revert r p q; decide +kernel

private theorem quadFunOfMask_qms5_eq (r : Fin 9) :
    quadFunOfMask 10 (qms_m5_self r) = mulOutFun 5 5 r := by
  funext x
  simp only [quadFunOfMask, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool,
    Finset.sum_apply, ite_apply, Pi.zero_apply]
  rw [Fin.sum_univ_add (a := 5) (b := 5)]
  have hbot : (∑ i : Fin 5, ∑ q : Fin 10,
      if (Fin.natAdd 5 i).val < q.val ∧ (qms_m5_self r).testBit (pairIdx 10 (Fin.natAdd 5 i).val q.val) = true then
        monomialEvalZ2 ({Fin.natAdd 5 i, q} : Finset (Fin 10)) x
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q _ => ?_
    have hfalse : ¬ ((Fin.natAdd 5 i).val < q.val ∧ (qms_m5_self r).testBit (pairIdx 10 (Fin.natAdd 5 i).val q.val) = true) := by
      rw [qms5_bit_iff]; simp only [Fin.val_natAdd]; omega
    exact ite_eq_right hfalse
  rw [hbot, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_add (a := 5) (b := 5)]
  have hleft : (∑ j : Fin 5,
      if (Fin.castAdd 5 i).val < (Fin.castAdd 5 j).val ∧
         (qms_m5_self r).testBit (pairIdx 10 (Fin.castAdd 5 i).val (Fin.castAdd 5 j).val) = true then
        monomialEvalZ2 ({Fin.castAdd 5 i, Fin.castAdd 5 j} : Finset (Fin 10)) x
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfalse : ¬ ((Fin.castAdd 5 i).val < (Fin.castAdd 5 j).val ∧
        (qms_m5_self r).testBit (pairIdx 10 (Fin.castAdd 5 i).val (Fin.castAdd 5 j).val) = true) := by
      rw [qms5_bit_iff]; simp only [Fin.val_castAdd]; omega
    exact ite_eq_right hfalse
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : ((Fin.castAdd 5 i).val < (Fin.natAdd 5 j).val ∧
      (qms_m5_self r).testBit (pairIdx 10 (Fin.castAdd 5 i).val (Fin.natAdd 5 j).val) = true) ↔
      i.val + j.val = r.val := by
    rw [qms5_bit_iff]; simp only [Fin.val_castAdd, Fin.val_natAdd, i.isLt, Nat.le_add_right, Nat.add_sub_cancel_left, true_and]
  by_cases h : i.val + j.val = r.val
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]

private theorem quadFunOfMask_qCombMask_m5_eq (m : ℕ) :
    quadFunOfMask 10 (qCombMask qms_m5_self m) = mulQuadMask 5 5 (maskOfNat 9 m) := by
  have h1 : qCombMask qms_m5_self m = qCombMask qms_m5_self (natOfMask (maskOfNat 9 m)) := by
    unfold qCombMask
    congr 1; funext acc r
    rw [testBit_natOfMask]
    have hdec : decide (maskOfNat 9 m r = 1) = m.testBit r.val := by
      unfold maskOfNat; cases m.testBit r.val <;> decide
    rw [hdec]
  rw [h1, quadFunOfMask_qCombMask]
  unfold mulQuadMask
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [quadFunOfMask_qms5_eq r]

private def q0_m5 : F2Fun 10 := mulOutFun 5 5 0
private def q8_m5 : F2Fun 10 := mulOutFun 5 5 8
private def qS_m5 : F2Fun 10 := mulQuadMask 5 5 (fun _ => 1)

private theorem q0_m5_eq : q0_m5 = quadFunOfMask 10 (qCombMask qms_m5_self 1) := by
  rw [quadFunOfMask_qCombMask_m5_eq]; unfold q0_m5 mulQuadMask
  rw [Finset.sum_eq_single (0 : Fin 9)]
  · simp [maskOfNat, boolToZ2]
  · intro r _ hr
    have h0 : (1 : ℕ).testBit r.val = false := by
      have : r.val ≠ 0 := fun h => hr (Fin.ext h)
      cases rv : r.val with
      | zero => omega
      | succ k => simp [Nat.testBit_succ]
    simp [maskOfNat, h0, boolToZ2]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem q8_m5_eq : q8_m5 = quadFunOfMask 10 (qCombMask qms_m5_self 256) := by
  rw [quadFunOfMask_qCombMask_m5_eq]; unfold q8_m5 mulQuadMask
  rw [Finset.sum_eq_single (8 : Fin 9)]
  · have h8 : (256 : ℕ).testBit 8 = true := by decide
    simp [maskOfNat, show (8 : Fin 9).val = 8 from rfl, h8, boolToZ2]
  · intro r _ hr
    have h0 : (256 : ℕ).testBit r.val = false := by
      have : r.val ≠ 8 := fun h => hr (Fin.ext h)
      fin_cases r <;> first | exact absurd rfl this | decide
    simp [maskOfNat, h0, boolToZ2]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem qS_m5_eq : qS_m5 = quadFunOfMask 10 (qCombMask qms_m5_self 511) := by
  rw [quadFunOfMask_qCombMask_m5_eq]; unfold qS_m5 mulQuadMask
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : (511 : ℕ).testBit r.val = true := by fin_cases r <;> decide
  simp [maskOfNat, h1, boolToZ2]

private theorem qstar_m5_bits (m : Fin 512)
    (hm : inDualKernel 9 c1_m5_self.qstarChecks m.val = true) :
    m.val = (if (m.val.testBit 0 ^^ m.val.testBit 1) then 1 else 0) ^^^
            (if (m.val.testBit 8 ^^ m.val.testBit 1) then 256 else 0) ^^^
            (if m.val.testBit 1 then 511 else 0) := by
  revert m hm; decide +kernel

private theorem mul5_vstar_decomp {u : F2Fun 10}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2 5))) :
    ∃ (b0 b1 b2 : Bool) (l : ℕ) (c : ZMod 2), l < 1024 ∧
      u = (if b0 then q0_m5 else 0) + (if b1 then q8_m5 else 0) + (if b2 then qS_m5 else 0) +
          linForm (maskOfNat 10 l) + constFun c := by
  rw [ambientSubspace_m5_eq, rk2Closure_eq_certVstar c1_m5_self] at hu
  rcases Submodule.mem_sup.mp hu with ⟨aff, haff, q, hq, rfl⟩
  have hspan : ∃ b0 b1 b2 : Bool,
      q = (if b0 then q0_m5 else 0) + (if b1 then q8_m5 else 0) + (if b2 then qS_m5 else 0) := by
    refine Submodule.span_induction (p := fun x _ => ∃ b0 b1 b2 : Bool,
      x = (if b0 then q0_m5 else 0) + (if b1 then q8_m5 else 0) + (if b2 then qS_m5 else 0))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨m, hm, rfl⟩
      set b0 := m.val.testBit 0 ^^ m.val.testBit 1
      set b1 := m.val.testBit 8 ^^ m.val.testBit 1
      set b2 := m.val.testBit 1
      refine ⟨b0, b1, b2, ?_⟩
      have hbits : m.val = (if b0 then 1 else 0) ^^^ (if b1 then 256 else 0) ^^^ (if b2 then 511 else 0) :=
        qstar_m5_bits m hm
      rw [hbits, qCombMask_xor, qCombMask_xor, quadFunOfMask_xor, quadFunOfMask_xor]
      have hterm : ∀ (b : Bool) (k : ℕ) (f : F2Fun 10), f = quadFunOfMask 10 (qCombMask qms_m5_self k) →
          quadFunOfMask 10 (qCombMask qms_m5_self (if b then k else 0)) = if b then f else 0 := by
        intro b k f hf; cases b
        · simp [qCombMask_zero, quadFunOfMask_zero]
        · simpa using hf.symm
      rw [hterm b0 1 q0_m5 q0_m5_eq, hterm b1 256 q8_m5 q8_m5_eq, hterm b2 511 qS_m5 qS_m5_eq]
    · exact ⟨false, false, false, by simp⟩
    · rintro x y _ _ ⟨a0, a1, a2, rfl⟩ ⟨b0, b1, b2, rfl⟩
      refine ⟨a0 ^^ b0, a1 ^^ b1, a2 ^^ b2, ?_⟩
      have hbit : ∀ (x y : Bool) (f : F2Fun 10),
          (if x then f else 0) + (if y then f else 0) = if (x ^^ y) then f else 0 := by
        intro x y f; cases x <;> cases y <;> simp [f2fun_add_self]
      calc ((if a0 then q0_m5 else 0) + (if a1 then q8_m5 else 0) + (if a2 then qS_m5 else 0)) +
           ((if b0 then q0_m5 else 0) + (if b1 then q8_m5 else 0) + (if b2 then qS_m5 else 0))
          = ((if a0 then q0_m5 else 0) + (if b0 then q0_m5 else 0)) +
            ((if a1 then q8_m5 else 0) + (if b1 then q8_m5 else 0)) +
            ((if a2 then qS_m5 else 0) + (if b2 then qS_m5 else 0)) := by ring
        _ = _ := by rw [hbit, hbit, hbit]
    · rintro r x _ ⟨a0, a1, a2, rfl⟩
      rcases z2_eq_0_or_1 r with rfl | rfl
      · exact ⟨false, false, false, by simp⟩
      · exact ⟨a0, a1, a2, by simp⟩
  rcases hspan with ⟨b0, b1, b2, rfl⟩
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm haff
  refine ⟨b0, b1, b2, natOfMask w, c, natOfMask_lt w, ?_⟩
  rw [maskOfNat_natOfMask]; ring

private theorem mul5_not_le_rk2Closure :
    ¬ ambientSubspace (polyMulF2 5) ≤ rk2Closure (ambientSubspace (polyMulF2 5)) := by
  intro hle
  have hmem : mulOutFun 5 5 2 ∈ rk2Closure (ambientSubspace (polyMulF2 5)) :=
    hle (Submodule.mem_sup_right (Submodule.subset_span ⟨2, rfl⟩))
  obtain ⟨b0, b1, b2, l, c, _, heq⟩ := mul5_vstar_decomp hmem
  let m : Fin 9 → ZMod 2 := fun r =>
    (if r.val = 2 then 1 else 0) +
    (if b0 ∧ r.val = 0 then 1 else 0) +
    (if b1 ∧ r.val = 8 then 1 else 0) +
    (if b2 then 1 else 0)
  have hmq_aff : mulQuadMask 5 5 m ∈ affineSubspace 10 := by
    have hmq_eq : mulQuadMask 5 5 m = linForm (maskOfNat 10 l) + constFun c := by
      have hsum : mulQuadMask 5 5 m =
          mulOutFun 5 5 2 + (if b0 then q0_m5 else 0) + (if b1 then q8_m5 else 0) + (if b2 then qS_m5 else 0) := by
        unfold mulQuadMask q0_m5 q8_m5 qS_m5
        have h1 : (∑ r : Fin 9, (if r.val = 2 then (1 : ZMod 2) else 0) • mulOutFun 5 5 r) = mulOutFun 5 5 2 := by
          rw [Finset.sum_eq_single (2 : Fin 9)]
          · simp
          · intro r _ hr; have : r.val ≠ 2 := fun h => hr (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ r : Fin 9, (if b0 ∧ r.val = 0 then (1 : ZMod 2) else 0) • mulOutFun 5 5 r) =
            if b0 then mulOutFun 5 5 0 else 0 := by
          cases b0
          · simp
          · rw [Finset.sum_eq_single (0 : Fin 9)]
            · simp
            · intro r _ hr; have : r.val ≠ 0 := fun h => hr (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        have h3 : (∑ r : Fin 9, (if b1 ∧ r.val = 8 then (1 : ZMod 2) else 0) • mulOutFun 5 5 r) =
            if b1 then mulOutFun 5 5 8 else 0 := by
          cases b1
          · simp
          · rw [Finset.sum_eq_single (8 : Fin 9)]
            · simp
            · intro r _ hr; have : r.val ≠ 8 := fun h => hr (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        have h4 : (∑ r : Fin 9, (if b2 then (1 : ZMod 2) else 0) • mulOutFun 5 5 r) =
            if b2 then ∑ r : Fin 9, (1 : ZMod 2) • mulOutFun 5 5 r else 0 := by
          cases b2 <;> simp
        simp only [m, add_smul, Finset.sum_add_distrib, h1, h2, h3, h4]
        rfl
      rw [hsum, heq]
      funext x; simp only [Pi.add_apply]
      have h2z : (2 : ZMod 2) = 0 := rfl
      ring_nf; simp [h2z]
    rw [hmq_eq]; exact Submodule.add_mem _ (linForm_mem_affineSubspace _) (constFun_mem_affineSubspace _)
  have hzero := altMat_eq_zero_of_affine hmq_aff
  cases b2
  · have h12 := congrFun (congrFun hzero (Fin.castAdd 5 (0 : Fin 5))) (Fin.natAdd 5 (2 : Fin 5))
    rw [altMat_mulQuadMask_AB] at h12
    simp [hankelEntry, m] at h12
  · have h11 := congrFun (congrFun hzero (Fin.castAdd 5 (0 : Fin 5))) (Fin.natAdd 5 (1 : Fin 5))
    rw [altMat_mulQuadMask_AB] at h11
    simp [hankelEntry, m] at h11


/-! ## Section 3: Rational Hyperplane `m5_21` (`a₀ + b₀ = 0`) & Affine Sub-Embeddings -/

-- Orbit m5_21: Mul(5,5), h=0x21, d=9, r1=8, dimQt=6, c1=ch1
private def qms_m5_21 : Fin 8 → ℕ :=
  fun i => match i.val with
  | 0 => 67108872
  | 1 => 134218768
  | 2 => 268503072
  | 3 => 539103296
  | 4 => 4464768
  | 5 => 8929280
  | 6 => 17825792
  | 7 => 33554432
  | _ => 67108872
private def c1_m5_21 : Case1Cert 9 8 qms_m5_21 where
  qstarBasis := [(1, 33, 16), (255, 495, 31), (128, 256, 8)]
  qstarChecks := [6, 10, 18, 34, 66]
  minors4 := [(0, 1, 5, 6), (0, 1, 7, 8), (0, 2, 5, 7), (2, 3, 7, 8), (1, 2, 7, 8), (0, 1, 4, 5)]
  minors6 := [(0, 1, 2, 4, 5, 6), (1, 2, 3, 6, 7, 8), (0, 1, 3, 4, 6, 7), (0, 1, 3, 5, 7, 8), (0, 1, 2, 4, 5, 8), (0, 1, 3, 4, 5, 8), (0, 2, 3, 4, 7, 8), (0, 1, 2, 4, 7, 8)]
  candLams := [36, 10]
  rk4Entries := [⟨2, 66, 32, 16, 1, [4, 8, 66, 128, 256], (0, 1, 4, 5)⟩, ⟨3, 66, 32, 16, 1, [4, 8, 66, 128, 256], (0, 1, 4, 5)⟩, ⟨64, 256, 128, 8, 4, [1, 2, 16, 32, 64], (2, 3, 7, 8)⟩, ⟨85, 330, 160, 26, 5, [5, 10, 82, 160, 274], (0, 1, 4, 5)⟩, ⟨109, 352, 198, 22, 11, [7, 9, 115, 147, 288], (0, 1, 4, 5)⟩, ⟨170, 330, 160, 26, 5, [5, 10, 82, 160, 274], (0, 1, 4, 5)⟩, ⟨182, 352, 198, 22, 11, [7, 9, 115, 147, 288], (0, 1, 4, 5)⟩, ⟨192, 256, 128, 8, 4, [1, 2, 16, 32, 64], (2, 3, 7, 8)⟩, ⟨219, 352, 198, 22, 11, [7, 9, 115, 147, 288], (0, 1, 4, 5)⟩]
  hIndep := by decide +kernel
  hQstarFac := by decide +kernel
  hQstarSpan := by decide +kernel
  hMinors4 := by decide +kernel
  hLamsValid := by decide +kernel
  hCase1Check := by decide +kernel
private def tfArr_m5_21 : Array (List (List (Fin 9 × Fin 9 × Fin 9 × Fin 9))) := #[[], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 3, 6, 8), (1, 3, 7, 8)], [(0, 3, 7, 8), (2, 3, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8), (0, 1, 6, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8), (0, 1, 6, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 5, 8)], [(0, 1, 6, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 5, 8)], [(0, 1, 6, 8)]], [[(0, 1, 6, 8)], [(0, 1, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 1, 6, 8)], [(0, 1, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 2, 6, 8), (0, 3, 7, 8)], [(0, 2, 7, 8), (1, 3, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 2, 6, 8), (0, 2, 7, 8), (0, 3, 7, 8)], [(0, 3, 7, 8), (1, 3, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8), (0, 1, 6, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 7)], [(0, 1, 4, 7), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 5, 8), (0, 1, 6, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 5, 8)], [(0, 1, 6, 8)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 7), (0, 1, 5, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 5), (0, 1, 4, 7)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 5, 8)], [(0, 1, 6, 8)]], [[(0, 1, 6, 8)], [(0, 1, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]], [[(0, 1, 6, 8)], [(0, 1, 7, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 6), (0, 1, 4, 8)]], [[(0, 1, 4, 5), (0, 1, 4, 7), (0, 1, 5, 6)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 6)]], [[(0, 1, 4, 6), (0, 1, 4, 8)], [(0, 1, 4, 5), (0, 1, 4, 6), (0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 5, 8)]]]
private def d3oArr_m5_21 : Array (List (List (Fin 9 × Fin 9 × Fin 9))) := #[[], [], [], [[(0, 1, 5), (0, 1, 6)], [(0, 1, 5), (0, 1, 7)], [(0, 2, 5), (0, 2, 7)], [(0, 3, 5), (0, 3, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 7), (1, 4, 5), (1, 4, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (0, 6, 7), (1, 4, 5), (1, 4, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 7), (1, 6, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 8), (0, 7, 8), (1, 4, 5), (1, 4, 7)]], [], [[(0, 2, 6), (0, 2, 8)], [(0, 1, 5), (0, 1, 6)], [(0, 2, 5), (0, 2, 6)], [(0, 3, 5), (0, 3, 6)], [(0, 1, 5), (0, 2, 6), (0, 5, 6), (0, 6, 8), (1, 4, 6), (1, 5, 6), (2, 4, 8)], [(0, 1, 4), (0, 1, 5), (0, 2, 6), (0, 2, 8), (0, 5, 6), (1, 4, 5), (1, 4, 6)], [(0, 5, 6), (1, 5, 6)], [(0, 5, 7), (0, 6, 7), (1, 5, 6)], [(0, 5, 8), (0, 6, 8), (1, 5, 6)]], [[(0, 2, 6), (0, 2, 8)], [(0, 1, 5), (0, 1, 6), (0, 2, 6), (0, 2, 8)], [(0, 2, 5), (0, 2, 8)], [(0, 2, 6), (0, 2, 8), (0, 3, 5), (0, 3, 6)], [(0, 1, 4), (0, 2, 5), (0, 6, 8), (1, 4, 5), (1, 5, 6), (2, 4, 8)], [(0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 2, 8), (0, 5, 6), (0, 6, 8), (1, 4, 6), (1, 5, 6), (2, 4, 8)], [(0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 2, 8), (0, 6, 8), (1, 4, 6), (2, 4, 8)], [(0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 2, 8), (0, 5, 7), (0, 6, 7), (0, 6, 8), (1, 4, 6), (1, 5, 6), (2, 4, 8)], [(0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 2, 8), (0, 5, 6), (0, 5, 8), (1, 4, 6), (2, 4, 8)]], [[(0, 1, 5), (0, 1, 6)], [(0, 1, 5), (0, 1, 7)], [(0, 2, 5), (0, 2, 7)], [(0, 1, 5), (0, 1, 6), (0, 3, 5), (0, 3, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 7), (1, 4, 5), (1, 4, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (0, 6, 7), (1, 4, 5), (1, 4, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 7), (1, 6, 7)], [(0, 1, 4), (0, 1, 5), (0, 5, 8), (0, 7, 8), (1, 4, 5), (1, 4, 7)]]]
private def rkv_m5_21 : Fin 256 → List ℕ := fun m => match m.val with
  | 109 => [7, 9, 115, 288]
  | 182 => [7, 9, 115, 288]
  | 219 => [7, 9, 115, 288]
  | _ => []
private def cert_m5_21 : CleanTier1Cert 9 8 qms_m5_21 where
  case1 := c1_m5_21
  hBounds := by decide +kernel
  e_masks := fun i => match i.val with
    | 0 => 1
    | 1 => 255
    | 2 => 128
    | _ => 1
  a_vecs := fun i => match i.val with
    | 0 => 33
    | 1 => 495
    | 2 => 256
    | _ => 33
  b_vecs := fun i => match i.val with
    | 0 => 16
    | 1 => 31
    | 2 => 8
    | _ => 16
  ap_vecs := fun i => match i.val with
    | 0 => 66
    | 1 => 165
    | 2 => 128
    | _ => 66
  bp_vecs := fun i => match i.val with
    | 0 => 1
    | 1 => 26
    | 2 => 4
    | _ => 1
  s := 3
  hs := by omega
  d_masks := fun i => match i.val with
    | 0 => 2
    | 1 => 170
    | 2 => 64
    | _ => 2
  qtChecks := [20, 40]
  qtDual := fun i => match i.val with
    | 0 => 5
    | 1 => 4
    | 2 => 136
    | 3 => 10
    | 4 => 12
    | 5 => 68
    | _ => 5
  qstarDual := fun i => match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 130
    | _ => 3
  m_out := ⟨4, by omega⟩
  hm_out := by decide +kernel
  hE_fac := by decide +kernel
  hD_fac := by decide +kernel
  hQstar_span := by decide +kernel
  hQt_in := by decide +kernel
  hQt_span := by decide +kernel
  typeFWits := fun u => tfArr_m5_21.getD u.val []
  hTypeF := by decide +kernel
  quadsL := [(0, 2, 5, 8), (0, 1, 4, 5), (0, 1, 4, 6), (0, 2, 4, 8), (0, 3, 4, 8), (0, 3, 5, 8), (0, 3, 6, 8), (0, 3, 7, 8), (0, 1, 4, 7), (0, 1, 5, 7), (0, 2, 7, 8)]
  hQuadsL_dist := by decide +kernel
  hSig4 := by decide +kernel
  perpAB := fun i => match i.val with
    | 0 => [2, 4, 8, 33, 64, 128, 256]
    | 1 => [3, 5, 9, 49, 81, 145, 273]
    | 2 => [1, 2, 4, 16, 32, 64, 128]
    | _ => [2, 4, 8, 33, 64, 128, 256]
  hPerpAB := by decide +kernel
  deg3Wits0 := fun i => match i.val with
    | 0 => [[(0, 1, 4), (0, 1, 5)], [(0, 2, 4), (0, 2, 5)], [(0, 3, 4), (0, 3, 5)], [(0, 1, 4), (0, 4, 5), (1, 4, 5)], [(0, 1, 4), (0, 4, 6), (0, 5, 6), (1, 4, 5)], [(0, 1, 4), (0, 4, 7), (0, 5, 7), (1, 4, 5)], [(0, 1, 4), (0, 4, 8), (0, 5, 8), (1, 4, 5)]]
    | 1 => [[(0, 1, 5)], [(0, 2, 5)], [(0, 3, 5)], [(0, 1, 4), (1, 4, 5)], [(0, 1, 4), (0, 5, 6), (1, 4, 5)], [(0, 1, 4), (0, 5, 7), (1, 4, 5)], [(0, 1, 4), (0, 5, 8), (1, 4, 5)]]
    | 2 => [[(0, 3, 5), (0, 3, 8)], [(0, 1, 5), (0, 3, 5), (1, 3, 8)], [(0, 2, 5), (0, 3, 5), (2, 3, 8)], [(0, 1, 4), (0, 3, 5), (0, 5, 8), (1, 4, 5), (3, 4, 8)], [(0, 5, 8), (3, 5, 8)], [(0, 5, 6), (0, 5, 8), (3, 6, 8)], [(0, 5, 7), (0, 5, 8), (3, 7, 8)]]
    | _ => [[(0, 1, 4), (0, 1, 5)], [(0, 2, 4), (0, 2, 5)], [(0, 3, 4), (0, 3, 5)], [(0, 1, 4), (0, 4, 5), (1, 4, 5)], [(0, 1, 4), (0, 4, 6), (0, 5, 6), (1, 4, 5)], [(0, 1, 4), (0, 4, 7), (0, 5, 7), (1, 4, 5)], [(0, 1, 4), (0, 4, 8), (0, 5, 8), (1, 4, 5)]]
  deg3WitsSingle := fun i => match i.val with
    | 0 => [[(0, 1, 5), (0, 1, 6)], [(0, 2, 5), (0, 2, 6)], [(0, 3, 5), (0, 3, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 6)], [(0, 5, 6), (1, 5, 6)], [(0, 5, 7), (0, 6, 7), (1, 5, 6)], [(0, 5, 8), (0, 6, 8), (1, 5, 6)]]
    | 1 => [[(0, 1, 5), (0, 1, 6)], [(0, 2, 5), (0, 2, 6)], [(0, 3, 5), (0, 3, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 6)], [(0, 1, 4), (0, 1, 5), (1, 4, 5), (1, 4, 6), (1, 5, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 7), (0, 6, 7), (1, 4, 5), (1, 4, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (0, 5, 8), (0, 6, 8), (1, 4, 5), (1, 4, 6), (1, 5, 6)]]
    | 2 => [[(0, 2, 5), (0, 2, 8)], [(0, 1, 5), (0, 2, 5), (1, 2, 8)], [(0, 2, 5), (0, 3, 5), (2, 3, 7)], [(0, 1, 4), (0, 2, 5), (0, 5, 8), (1, 4, 5), (2, 4, 8)], [(0, 5, 8), (2, 5, 8)], [(0, 5, 6), (0, 5, 8), (2, 6, 8)], [(0, 5, 7), (0, 5, 8), (2, 7, 8)]]
    | _ => [[(0, 1, 5), (0, 1, 6)], [(0, 2, 5), (0, 2, 6)], [(0, 3, 5), (0, 3, 6)], [(0, 1, 4), (0, 1, 5), (0, 5, 6), (1, 4, 5), (1, 4, 6)], [(0, 5, 6), (1, 5, 6)], [(0, 5, 7), (0, 6, 7), (1, 5, 6)], [(0, 5, 8), (0, 6, 8), (1, 5, 6)]]
  deg3WitsOther := fun b => d3oArr_m5_21.getD b.val []
  hDeg3 := by decide +kernel
  ratKerVecs := rkv_m5_21
  hRatNoRk4 := by decide +kernel
theorem sealed_m5_21 :
    IsOneSlackSealed (ambientSubspace (fun y : Fin 9 → Bool =>
      polyMulF2Asym 5 5 (hyperplaneParam (fun i => (33 : ℕ).testBit i.val) ⟨0, by omega⟩ false y))) := by
  have hbr := ambientSubspace_hyperplane_eq_quadMapOfMasks (d := 9) 5 5 rfl
    (fun i => (33 : ℕ).testBit i.val) ⟨0, by omega⟩ qms_m5_21
    (fun i => match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 4
      | 4 => 8
      | 5 => 16
      | 6 => 32
      | 7 => 64
      | 8 => 128
      | _ => 0)
    (fun i => match i.val with
      | 0 => 2
      | 1 => 4
      | 2 => 8
      | 3 => 16
      | 4 => 32
      | 5 => 64
      | 6 => 128
      | 7 => 256
      | _ => 2)
    (by decide +kernel) (by decide +kernel)
  rw [show (fun y : Fin 9 → Bool => polyMulF2Asym 5 5 (hyperplaneParam (fun i => (33 : ℕ).testBit i.val) ⟨0, by omega⟩ false y)) =
      (fun y : Fin 9 → Bool => polyMulF2Asym 5 5 (fun k => hyperplaneParam (fun i => (33 : ℕ).testBit i.val) ⟨0, by omega⟩ false y (Fin.cast rfl k))) from rfl]
  rw [hbr]; exact isOneSlackSealed_of_cleanTier1Cert cert_m5_21


/-- Coordinate projection `projCoords coords mask` matching `c5_a0`, `c5_b0`, `c_K1`, `c_K2`. -/
def projCoords {d : ℕ} (coords : Fin d → Fin 10) (mask : ℕ) : ℕ :=
  (List.finRange d).foldl (fun acc j => if mask.testBit (coords j).val then acc ^^^ (1 <<< j.val) else acc) 0

private theorem testBit_projCoords {d : ℕ} (coords : Fin d → Fin 10) (mask : ℕ) (j : Fin d) :
    (projCoords coords mask).testBit j.val = mask.testBit (coords j).val := by
  unfold projCoords
  have hgo : ∀ (l : List (Fin d)) (init : ℕ), l.Nodup →
      (l.foldl (fun acc k => if mask.testBit (coords k).val then acc ^^^ (1 <<< k.val) else acc) init).testBit j.val =
      xor (init.testBit j.val) (decide (j ∈ l) && mask.testBit (coords j).val) := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons k ks ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases hkj : k = j
        · subst hkj
          have hnm : k ∉ ks := hnd.1
          cases mask.testBit (coords k).val <;>
            simp [hnm, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
        · have hne : j ≠ k := Ne.symm hkj
          have hne_val : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          cases mask.testBit (coords k).val <;>
            simp [hne, hne_val, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have h := hgo (List.finRange d) 0 (List.nodup_finRange d)
  simpa using h

private theorem projCoords_lt {d : ℕ} (coords : Fin d → Fin 10) (mask : ℕ) :
    projCoords coords mask < 2 ^ d := by
  unfold projCoords
  have hgo : ∀ (l : List (Fin d)) (init : ℕ), init < 2 ^ d →
      l.foldl (fun acc k => if mask.testBit (coords k).val then acc ^^^ (1 <<< k.val) else acc) init < 2 ^ d := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons k ks ih =>
        intro init hi; rw [List.foldl_cons]; apply ih
        split_ifs
        · exact Nat.xor_lt_two_pow hi (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) k.isLt)
        · exact hi
  exact hgo _ 0 (Nat.two_pow_pos d)

/-- `embedA0 c0`: sets `a₀ = c0` and maps `y : Fin 9 → Bool` to `(a₁..a₄, b₀..b₄)`. -/
def embedA0 (c0 : Bool) (y : Fin 9 → Bool) : Fin 10 → Bool := fun k =>
  if hk : k.val = 0 then c0 else y ⟨k.val - 1, by omega⟩

private def coordsA0 : Fin 9 → Fin 10 := fun j => ⟨j.val + 1, by omega⟩

private theorem isAffineMap_embedA0 (c0 : Bool) : IsAffineMap (embedA0 c0) := by
  intro k; unfold embedA0
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]
    exact constFun_mem_affineSubspace (boolToZ2 c0)
  · simp only [hk, ↓reduceDIte]
    have : (fun y : Fin 9 → Bool => boolToZ2 (y ⟨k.val - 1, by omega⟩)) = linForm (Pi.single ⟨k.val - 1, by omega⟩ 1) := by
      funext y; simp [linForm, Pi.single_apply]
    rw [this]; exact linForm_mem_affineSubspace _

private theorem ambientSubspace_embedA0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 5 (embedA0 c0 y)) = ambientSubspace (polyMulF2Asym 4 5) := by
  have h0 : boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) 0) ∈ affineSubspace 9 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) 0) =
        boolToZ2 c0 • linForm (Pi.single (4 : Fin 9) 1) := by
      funext y; simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul, linForm, Fin.val_zero]
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · rw [Finset.sum_eq_single (0 : Fin 5)]
        · simp [embedA0, Pi.single_apply]
        · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ 0 := by have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp; omega
          rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.val + j.val ≠ 0 := by have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)
  have hsucc : ∀ s : Fin 8,
      boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) ⟨s.val + 1, by omega⟩) +
      boolFunToZ2 (fun y => polyMulF2Asym 4 5 y s) ∈ affineSubspace 9 := by
    intro s
    have heq : boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) ⟨s.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 4 5 y s) =
        if hs : s.val + 1 < 5 then boolToZ2 c0 • linForm (Pi.single ⟨4 + (s.val + 1), by omega⟩ 1) else 0 := by
      funext y
      simp only [Pi.add_apply, boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool]
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin 4, ∑ j : Fin 5,
            if (i.succ).val + j.val = s.val + 1 then
              boolToZ2 (embedA0 c0 y (Fin.castAdd 5 i.succ)) * boolToZ2 (embedA0 c0 y (Fin.natAdd 5 j))
            else 0) =
          (∑ i : Fin 4, ∑ j : Fin 5,
            if i.val + j.val = s.val then
              boolToZ2 (y (Fin.castAdd 5 i)) * boolToZ2 (y (Fin.natAdd 4 j))
            else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i.val + j.val = s.val
        · have hij' : (i.succ).val + j.val = s.val + 1 := by simp [Fin.val_succ]; omega
          rw [ite_eq_left hij', ite_eq_left hij]
          have h1 : embedA0 c0 y (Fin.castAdd 5 i.succ) = y (Fin.castAdd 5 i) := by
            unfold embedA0; simp only [Fin.val_castAdd, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
            exact congrArg y (Fin.ext (by simp))
          have h2 : embedA0 c0 y (Fin.natAdd 5 j) = y (Fin.natAdd 4 j) := by
            unfold embedA0; simp only [Fin.val_natAdd, show ¬ (5 + j.val = 0) by omega, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp only [Fin.val_natAdd]; omega))
          rw [h1, h2]
        · have hij' : ¬ ((i.succ).val + j.val = s.val + 1) := by simp [Fin.val_succ]; omega
          rw [ite_eq_right hij', ite_eq_right hij]
      rw [htail, add_assoc, z2_add_self, add_zero]
      by_cases hs : s.val + 1 < 5
      · rw [dite_eq_left hs]
        rw [Finset.sum_eq_single (⟨s.val + 1, hs⟩ : Fin 5)]
        · have hidx : (⟨s.val + 5, by omega⟩ : Fin 9) = ⟨4 + (s.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          simp [embedA0, linForm, Pi.single_apply, smul_eq_mul, hidx]
        · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ s.val + 1 := by have : j.val ≠ s.val + 1 := fun h => hj (Fin.ext h); simp; omega
          rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hs]; simp only [Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (0 : Fin 5).val + j.val ≠ s.val + 1 := by simp; omega
        rw [ite_eq_right hne]
    rw [heq]; split_ifs
    · exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩; dsimp only
    by_cases hr0 : r.val = 0
    · have : r = 0 := Fin.ext hr0; subst this; exact Submodule.mem_sup_left h0
    · let s : Fin 8 := ⟨r.val - 1, by omega⟩
      have hrs : r = ⟨s.val + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
      rw [hrs]
      have hrew : boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) ⟨s.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) ⟨s.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 4 5 y s)) +
          boolFunToZ2 (fun y => polyMulF2Asym 4 5 y s) := by
        rw [add_assoc, f2fun_add_self, add_zero]
      rw [hrew]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hsucc s))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨s, rfl⟩))
  · apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩; dsimp only
    have hrew : boolFunToZ2 (fun y => polyMulF2Asym 4 5 y s) =
        (boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) ⟨s.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 4 5 y s)) +
        boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) ⟨s.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 5 (embedA0 c0 y) _)), add_assoc, f2fun_add_self, add_zero]
    rw [hrew]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hsucc s))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨s.val + 1, by omega⟩, rfl⟩))

private theorem sealed_m5_1 :
    IsOneSlackSealed (ambientSubspace (fun y : Fin 9 → Bool =>
      polyMulF2Asym 5 5 (hyperplaneParam (fun i => (1 : ℕ).testBit i.val) ⟨0, by omega⟩ false y))) := by
  have heq : (fun y : Fin 9 → Bool =>
      polyMulF2Asym 5 5 (hyperplaneParam (fun i => (1 : ℕ).testBit i.val) ⟨0, by omega⟩ false y)) =
      (fun y => polyMulF2 5 (embedA0 false y)) := by
    funext y r; rw [polyMulF2Asym_5_5]; congr 1; funext k
    refine Fin.succAboveCases 0 ?_ ?_ k
    · have h0 : (⟨0, by omega⟩ : Fin 10) = 0 := rfl
      rw [h0]
      simp only [hyperplaneParam, embedA0, Fin.val_zero, ↓reduceDIte,
        Fin.insertNth_apply_same, Fin.succAbove_zero, Fin.val_succ]
      have hsum0 : (∑ j : Fin 9, boolToZ2 ((1 : ℕ).testBit (j.val + 1)) * boolToZ2 (y j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hb : (1 : ℕ).testBit (j.val + 1) = false := by simp [Nat.testBit_succ]
          rw [hb]; simp [boolToZ2]
      change z2ToBool (boolToZ2 false + ∑ j : Fin 9, boolToZ2 ((1 : ℕ).testBit (j.val + 1)) * boolToZ2 (y j)) = false
      rw [hsum0]; decide
    · intro j; simp [hyperplaneParam, embedA0, Fin.succAbove]
  rw [heq, ambientSubspace_embedA0 false]
  exact MulMCFiniteLadder.Mul5.Shard2.sealed_self_m45

private theorem pullback_q0_embedA0 (c0 : Bool) (l : ℕ) (c : ZMod 2) :
    ∃ c' : ZMod 2,
      pullbackFun (embedA0 c0) (q0_m5 + linForm (maskOfNat 10 l) + constFun c) =
      linForm (maskOfNat 9 (projCoords coordsA0 (l ^^^ (if c0 then 32 else 0)))) + constFun c' := by
  refine ⟨c + (if l.testBit 0 then boolToZ2 c0 else 0), ?_⟩
  funext y
  simp only [pullbackFun, Pi.add_apply, q0_m5, mulOutFun, boolFunToZ2, polyMulF2Asym,
    boolToZ2_z2ToBool, linForm, constFun, maskOfNat, Fin.val_zero]
  have hq0 : (∑ i : Fin 5, ∑ j : Fin 5,
      if i.val + j.val = 0 then boolToZ2 (embedA0 c0 y (Fin.castAdd 5 i)) * boolToZ2 (embedA0 c0 y (Fin.natAdd 5 j)) else 0) =
      boolToZ2 c0 * boolToZ2 (y 4) := by
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · rw [Finset.sum_eq_single (0 : Fin 5)]
      · simp [embedA0]
      · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ 0 := by have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp; omega
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val + j.val ≠ 0 := by have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hq0, Fin.sum_univ_succ]
  have htail : (∑ j : Fin 9, boolToZ2 ((projCoords coordsA0 (l ^^^ if c0 then 32 else 0)).testBit j.val) * boolToZ2 (y j)) =
      boolToZ2 c0 * boolToZ2 (y 4) +
      ∑ j : Fin 9, boolToZ2 (l.testBit j.succ.val) * boolToZ2 (embedA0 c0 y j.succ) := by
    have h4 : boolToZ2 c0 * boolToZ2 (y 4) =
        ∑ j : Fin 9, (if j.val = 4 then boolToZ2 c0 else 0) * boolToZ2 (y j) := by
      rw [Finset.sum_eq_single (4 : Fin 9)]
      · simp
      · intro j _ hj; have : j.val ≠ 4 := fun h => hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [testBit_projCoords]; simp only [coordsA0, embedA0, Fin.val_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Nat.testBit_xor]
    cases c0
    · simp [boolToZ2]
    · simp only [↓reduceIte]
      by_cases hj4 : j = 4
      · subst hj4
        have h32 : (32 : ℕ).testBit ((4 : Fin 9).val + 1) = true := by decide
        rw [h32]; cases l.testBit ((4 : Fin 9).val + 1) <;> simp [boolToZ2]
        have h2z : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2z]
      · have hne4 : j.val ≠ 4 := fun h => hj4 (Fin.ext h)
        have h32 : (32 : ℕ).testBit (j.val + 1) = false := by fin_cases j <;> first | exact absurd rfl hj4 | decide
        rw [h32]; simp [hne4, boolToZ2]
  rw [htail]
  have h0 : boolToZ2 (l.testBit (0 : Fin 10).val) * boolToZ2 (embedA0 c0 y 0) = if l.testBit 0 then boolToZ2 c0 else 0 := by
    simp only [Fin.val_zero]; cases l.testBit 0 <;> simp [embedA0, boolToZ2]
  rw [h0]; ring

/-- `embedK1 c0 c4`: sets `a₀ = c0, b₄ = c4` and maps `y : Fin 8 → Bool` to `(a₁..a₄, b₀..b₃)`. -/
def embedK1 (c0 c4 : Bool) (y : Fin 8 → Bool) : Fin 10 → Bool := fun k =>
  if h0 : k.val = 0 then c0
  else if h9 : k.val = 9 then c4
  else y ⟨k.val - 1, by omega⟩

private def coordsK1 : Fin 8 → Fin 10 := fun j => ⟨j.val + 1, by omega⟩

private theorem isAffineMap_embedK1 (c0 c4 : Bool) : IsAffineMap (embedK1 c0 c4) := by
  intro k; unfold embedK1
  by_cases h0 : k.val = 0
  · simp only [h0, ↓reduceDIte]; exact constFun_mem_affineSubspace _
  · by_cases h9 : k.val = 9
    · simp only [h0, h9, ↓reduceDIte]; exact constFun_mem_affineSubspace _
    · simp only [h0, h9, ↓reduceDIte]
      have : (fun y : Fin 8 → Bool => boolToZ2 (y ⟨k.val - 1, by omega⟩)) = linForm (Pi.single ⟨k.val - 1, by omega⟩ 1) := by
        funext y; simp [linForm, Pi.single_apply]
      rw [this]; exact linForm_mem_affineSubspace _

private theorem ambientSubspace_embedK1 (c0 c4 : Bool) :
    ambientSubspace (fun y => polyMulF2 5 (embedK1 c0 c4 y)) = ambientSubspace (polyMulF2Asym 4 4) := by
  have h0 : boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) 0) ∈ affineSubspace 8 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) 0) =
        boolToZ2 c0 • linForm (Pi.single (4 : Fin 8) 1) := by
      funext y; simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul, linForm, Fin.val_zero]
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · rw [Finset.sum_eq_single (0 : Fin 5)]
        · simp [embedK1, Pi.single_apply]
        · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ 0 := by have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp; omega
          rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.val + j.val ≠ 0 := by have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)
  have h8 : boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) 8) ∈ affineSubspace 8 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) 8) =
        boolToZ2 c4 • linForm (Pi.single (3 : Fin 8) 1) := by
      funext y; simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul, linForm, show (8 : Fin 9).val = 8 from rfl]
      rw [Finset.sum_eq_single (4 : Fin 5)]
      · rw [Finset.sum_eq_single (4 : Fin 5)]
        · simp [embedK1, Pi.single_apply, mul_comm]
        · intro j _ hj; have hne : (4 : Fin 5).val + j.val ≠ 8 := by have : j.val ≠ 4 := fun h => hj (Fin.ext h); simp; omega
          rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.val + j.val ≠ 8 := by have : i.val ≠ 4 := fun h => hi (Fin.ext h); omega
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)
  have hmid : ∀ s : Fin 7,
      boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) ⟨s.val + 1, by omega⟩) +
      boolFunToZ2 (fun y => polyMulF2Asym 4 4 y s) ∈ affineSubspace 8 := by
    intro s
    have heq' : boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) ⟨s.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 4 4 y s) =
        (if hs : s.val + 1 < 4 then boolToZ2 c0 • linForm (Pi.single ⟨4 + (s.val + 1), by omega⟩ 1)
         else if s.val + 1 = 4 then constFun (boolToZ2 c0 * boolToZ2 c4) else 0) +
        (if hs : 4 ≤ s.val then boolToZ2 c4 • linForm (Pi.single ⟨s.val - 4, by omega⟩ 1) else 0) := by
      funext y; simp only [Pi.add_apply, boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool]
      rw [Fin.sum_univ_succ]
      have hsplit : (∑ i : Fin 4, ∑ j : Fin 5,
            if (i.succ).val + j.val = s.val + 1 then
              boolToZ2 (embedK1 c0 c4 y (Fin.castAdd 5 i.succ)) * boolToZ2 (embedK1 c0 c4 y (Fin.natAdd 5 j))
            else 0) =
          (∑ i : Fin 4, ∑ j : Fin 4,
            if i.val + j.val = s.val then
              boolToZ2 (y (Fin.castAdd 4 i)) * boolToZ2 (y (Fin.natAdd 4 j))
            else 0) +
          (∑ i : Fin 4,
            if i.val + 4 = s.val then
              boolToZ2 (y (Fin.castAdd 4 i)) * boolToZ2 c4
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_castSucc]
        have hiK : embedK1 c0 c4 y (Fin.castAdd 5 i.succ) = y (Fin.castAdd 4 i) := by
          unfold embedK1
          simp only [Fin.val_castAdd, Fin.val_succ, show ¬ (i.val + 1 = 0) by omega,
            show ¬ (i.val + 1 = 9) by omega, ↓reduceDIte]
          exact congrArg y (Fin.ext (by simp))
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i.val + j.val = s.val
          · have hij' : (i.succ).val + j.castSucc.val = s.val + 1 := by simp; omega
            rw [ite_eq_left hij', ite_eq_left hij, hiK]
            have hjK : embedK1 c0 c4 y (Fin.natAdd 5 j.castSucc) = y (Fin.natAdd 4 j) := by
              unfold embedK1
              simp only [Fin.val_natAdd, Fin.val_castSucc, show ¬ (5 + j.val = 0) by omega,
                show ¬ (5 + j.val = 9) by omega, ↓reduceDIte]
              exact congrArg y (Fin.ext (by simp; omega))
            rw [hjK]
          · have hij' : ¬ ((i.succ).val + j.castSucc.val = s.val + 1) := by simp; omega
            rw [ite_eq_right hij', ite_eq_right hij]
        · by_cases hi4 : i.val + 4 = s.val
          · have hi4' : (i.succ).val + (Fin.last 4).val = s.val + 1 := by simp; omega
            rw [ite_eq_left hi4', ite_eq_left hi4, hiK]
            have h9 : embedK1 c0 c4 y (Fin.natAdd 5 (Fin.last 4)) = c4 := rfl
            rw [h9]
          · have hi4' : ¬ ((i.succ).val + (Fin.last 4).val = s.val + 1) := by simp; omega
            rw [ite_eq_right hi4', ite_eq_right hi4]
      rw [hsplit]
      have hcancel : ∀ a b c : ZMod 2, (a + (b + c)) + b = a + c := fun a b c => by
        calc (a + (b + c)) + b = a + c + (b + b) := by ring
          _ = a + c := by rw [z2_add_self, add_zero]
      rw [hcancel]
      congr 1
      · by_cases hs4 : s.val + 1 < 4
        · rw [dite_eq_left hs4, Finset.sum_eq_single (⟨s.val + 1, by omega⟩ : Fin 5)]
          · have hidx : (⟨s.val + 5, by omega⟩ : Fin 8) = ⟨4 + (s.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [embedK1, linForm, Pi.single_apply, smul_eq_mul, show s.val ≠ 3 by omega, hidx]
          · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ s.val + 1 := by have : j.val ≠ s.val + 1 := fun h => hj (Fin.ext h); simp; omega
            rw [ite_eq_right hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hs4]
          by_cases hse : s.val + 1 = 4
          · rw [ite_eq_left hse, Finset.sum_eq_single (4 : Fin 5)]
            · simp [embedK1, constFun, hse]
            · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ s.val + 1 := by have : j.val ≠ 4 := fun h => hj (Fin.ext h); simp; omega
              rw [ite_eq_right hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hse]; simp only [Pi.zero_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : (0 : Fin 5).val + j.val ≠ s.val + 1 := by simp; omega
            rw [ite_eq_right hne]
      · by_cases hs : 4 ≤ s.val
        · rw [dite_eq_left hs, Finset.sum_eq_single (⟨s.val - 4, by omega⟩ : Fin 4)]
          · have hidx : Fin.castAdd 4 (⟨s.val - 4, by omega⟩ : Fin 4) = ⟨s.val - 4, by omega⟩ := Fin.ext rfl
            simp [linForm, Pi.single_apply, smul_eq_mul, mul_comm, show s.val - 4 + 4 = s.val by omega, hidx]
          · intro i _ hi; have hne : i.val + 4 ≠ s.val := by have : i.val ≠ s.val - 4 := fun h => hi (Fin.ext h); omega
            rw [ite_eq_right hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hs]; simp only [Pi.zero_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i.val + 4 ≠ s.val := by omega
          rw [ite_eq_right hne]
    rw [heq']
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs
      · exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)
      · exact constFun_mem_affineSubspace _
      · exact Submodule.zero_mem _
    · split_ifs
      · exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)
      · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩; dsimp only
    by_cases hr0 : r.val = 0
    · have : r = 0 := Fin.ext hr0; subst this; exact Submodule.mem_sup_left h0
    · by_cases hr8 : r.val = 8
      · have : r = 8 := Fin.ext hr8; subst this; exact Submodule.mem_sup_left h8
      · let s : Fin 7 := ⟨r.val - 1, by omega⟩
        have hrs : r = ⟨s.val + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
        rw [hrs]
        have hrew : boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) ⟨s.val + 1, by omega⟩) =
            (boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) ⟨s.val + 1, by omega⟩) +
             boolFunToZ2 (fun y => polyMulF2Asym 4 4 y s)) +
            boolFunToZ2 (fun y => polyMulF2Asym 4 4 y s) := by
          rw [add_assoc, f2fun_add_self, add_zero]
        rw [hrew]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hmid s))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨s, rfl⟩))
  · apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩; dsimp only
    have hrew : boolFunToZ2 (fun y => polyMulF2Asym 4 4 y s) =
        (boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) ⟨s.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 4 4 y s)) +
        boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) ⟨s.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 5 (embedK1 c0 c4 y) _)), add_assoc, f2fun_add_self, add_zero]
    rw [hrew]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hmid s))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨s.val + 1, by omega⟩, rfl⟩))

private theorem pullback_q08_embedK1 (c0 c4 : Bool) (l : ℕ) (c : ZMod 2) :
    ∃ c' : ZMod 2,
      pullbackFun (embedK1 c0 c4) ((q0_m5 + q8_m5) + linForm (maskOfNat 10 l) + constFun c) =
      linForm (maskOfNat 8 (projCoords coordsK1 (l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0)))) + constFun c' := by
  refine ⟨c + (if l.testBit 0 then boolToZ2 c0 else 0) + (if l.testBit 9 then boolToZ2 c4 else 0), ?_⟩
  funext y
  simp only [pullbackFun, Pi.add_apply, q0_m5, q8_m5, mulOutFun, boolFunToZ2, polyMulF2Asym,
    boolToZ2_z2ToBool, linForm, constFun, maskOfNat, Fin.val_zero, show (8 : Fin 9).val = 8 from rfl]
  have hq0 : (∑ i : Fin 5, ∑ j : Fin 5,
      if i.val + j.val = 0 then boolToZ2 (embedK1 c0 c4 y (Fin.castAdd 5 i)) * boolToZ2 (embedK1 c0 c4 y (Fin.natAdd 5 j)) else 0) =
      boolToZ2 c0 * boolToZ2 (y 4) := by
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · rw [Finset.sum_eq_single (0 : Fin 5)]
      · simp [embedK1]
      · intro j _ hj; have hne : (0 : Fin 5).val + j.val ≠ 0 := by have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp; omega
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val + j.val ≠ 0 := by have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq8 : (∑ i : Fin 5, ∑ j : Fin 5,
      if i.val + j.val = 8 then boolToZ2 (embedK1 c0 c4 y (Fin.castAdd 5 i)) * boolToZ2 (embedK1 c0 c4 y (Fin.natAdd 5 j)) else 0) =
      boolToZ2 c4 * boolToZ2 (y 3) := by
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · rw [Finset.sum_eq_single (4 : Fin 5)]
      · simp [embedK1, mul_comm]
      · intro j _ hj; have hne : (4 : Fin 5).val + j.val ≠ 8 := by have : j.val ≠ 4 := fun h => hj (Fin.ext h); simp; omega
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val + j.val ≠ 8 := by have : i.val ≠ 4 := fun h => hi (Fin.ext h); omega
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hq0, hq8, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : (∑ j : Fin 8, boolToZ2 ((projCoords coordsK1 (l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0))).testBit j.val) * boolToZ2 (y j)) =
      boolToZ2 c0 * boolToZ2 (y 4) + boolToZ2 c4 * boolToZ2 (y 3) +
      ∑ j : Fin 8, boolToZ2 (l.testBit (j.castSucc.succ).val) * boolToZ2 (embedK1 c0 c4 y j.castSucc.succ) := by
    have h34 : boolToZ2 c0 * boolToZ2 (y 4) + boolToZ2 c4 * boolToZ2 (y 3) =
        ∑ j : Fin 8, ((if j.val = 4 then boolToZ2 c0 else 0) + (if j.val = 3 then boolToZ2 c4 else 0)) * boolToZ2 (y j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (4 : Fin 8)]
        · simp
        · intro j _ hj; have : j.val ≠ 4 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (3 : Fin 8)]
        · simp
        · intro j _ hj; have : j.val ≠ 3 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h34, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [testBit_projCoords]
    have h0 : ¬ (j.val + 1 = 0) := by omega
    have h9 : ¬ (j.val + 1 = 9) := by omega
    have h2z : (2 : ZMod 2) = 0 := rfl
    simp only [coordsK1, embedK1, Fin.val_succ, Fin.val_castSucc, h0, h9, ↓reduceDIte, Nat.add_sub_cancel, Nat.testBit_xor]
    have hyj : y ⟨j.val, j.isLt⟩ = y j := rfl
    rw [hyj, ← add_mul]
    congr 1
    fin_cases j <;> cases c0 <;> cases c4 <;> cases l.testBit _ <;> decide
  rw [hmid]
  have h0 : boolToZ2 (l.testBit (0 : Fin 10).val) * boolToZ2 (embedK1 c0 c4 y 0) = if l.testBit 0 then boolToZ2 c0 else 0 := by
    simp only [Fin.val_zero]; cases l.testBit 0 <;> simp [embedK1, boolToZ2]
  have h9 : boolToZ2 (l.testBit (Fin.last 8).succ.val) * boolToZ2 (embedK1 c0 c4 y (Fin.last 8).succ) =
      if l.testBit 9 then boolToZ2 c4 else 0 := by
    have hv : (Fin.last 8).succ.val = 9 := rfl
    rw [hv]; cases l.testBit 9 <;> simp [embedK1, boolToZ2]
  rw [h0, h9]; ring


/-! ## Section 4: Linear Matrix Symmetries `P, R, S` for `(5,5)`, `(4,5)`, `(4,4)` -/


/-- Linear Boolean map defined by a `d × d` Boolean matrix `M`. -/
def linMapOfMat {d : ℕ} (M : Fin d → Fin d → Bool) (x : Fin d → Bool) : Fin d → Bool :=
  fun k => z2ToBool (∑ i : Fin d, if M k i then boolToZ2 (x i) else 0)

/-- Transpose action of `M` on `d`-bit linear functional masks `h`. -/
def actMatT {d : ℕ} (M : Fin d → Fin d → Bool) (h : ℕ) : ℕ :=
  (List.finRange d).foldl (fun acc i =>
    if (List.finRange d).foldl (fun b k => if M k i then xor b (h.testBit k.val) else b) false then
      acc ^^^ (1 <<< i.val)
    else acc) 0

private theorem isAffineMap_linMapOfMat {d : ℕ} (M : Fin d → Fin d → Bool) :
    IsAffineMap (linMapOfMat M) := by
  intro k
  have heq : (fun x => boolToZ2 (linMapOfMat M x k)) = linForm (fun i => if M k i then 1 else 0) := by
    funext x; simp only [linMapOfMat, boolToZ2_z2ToBool, linForm]
    refine Finset.sum_congr rfl fun i _ => by cases M k i <;> simp
  rw [heq]; exact linForm_mem_affineSubspace _

private theorem linMapOfMat_invol {d : ℕ} (M : Fin d → Fin d → Bool)
    (hM : ∀ k i : Fin d, (∑ m : Fin d, if M k m && M m i then (1 : ZMod 2) else 0) = if k = i then 1 else 0)
    (x : Fin d → Bool) : linMapOfMat M (linMapOfMat M x) = x := by
  funext k; apply boolToZ2_inj
  simp only [linMapOfMat, boolToZ2_z2ToBool]
  have hrew : (∑ m : Fin d, if M k m then ∑ i : Fin d, if M m i then boolToZ2 (x i) else 0 else 0) =
      ∑ i : Fin d, (∑ m : Fin d, if M k m && M m i then (1 : ZMod 2) else 0) * boolToZ2 (x i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    cases M k m
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      refine Finset.sum_congr rfl fun i _ => by cases M m i <;> simp
  rw [hrew]; simp_rw [hM]; simp

private theorem boolToZ2_foldl_xor_fin {d : ℕ} (f : Fin d → Bool) :
    ∀ (l : List (Fin d)) (init : Bool), l.Nodup →
      boolToZ2 (l.foldl (fun b k => if f k then xor b true else b) init) =
      boolToZ2 init + ∑ k ∈ l.toFinset, boolToZ2 (f k) := by
  intro l; induction l with
  | nil => intro _ _; simp
  | cons a tl ih =>
      intro init hnd; rw [List.nodup_cons] at hnd
      rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
      have h2z : (2 : ZMod 2) = 0 := rfl
      cases f a <;> cases init <;> simp [boolToZ2]; ring_nf; simp [h2z]

private theorem testBit_actMatT {d : ℕ} (M : Fin d → Fin d → Bool) (h : ℕ) (i : Fin d) :
    boolToZ2 ((actMatT M h).testBit i.val) = ∑ k : Fin d, if M k i then boolToZ2 (h.testBit k.val) else 0 := by
  let colBit : Fin d → Bool := fun j =>
    (List.finRange d).foldl (fun b k => if M k j then xor b (h.testBit k.val) else b) false
  have hbit : (actMatT M h).testBit i.val = colBit i := by
    have hgo : ∀ (l : List (Fin d)) (init : ℕ), l.Nodup →
        (l.foldl (fun acc j => if colBit j then acc ^^^ (1 <<< j.val) else acc) init).testBit i.val =
        xor (init.testBit i.val) (decide (i ∈ l) && colBit i) := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons j js ih =>
          intro init hnd; rw [List.nodup_cons] at hnd
          rw [List.foldl_cons, ih _ hnd.2]
          by_cases hji : j = i
          · subst hji; have hnm : j ∉ js := hnd.1
            cases colBit j <;> simp [hnm, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          · have hne : i ≠ j := Ne.symm hji
            have hnv : j.val ≠ i.val := fun h => hji (Fin.ext h)
            cases colBit j <;> simp [hne, hnv, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simpa [actMatT, colBit] using hgo (List.finRange d) 0 (List.nodup_finRange d)
  rw [hbit]; dsimp only [colBit]
  have hf : (List.finRange d).foldl (fun b k => if M k i then xor b (h.testBit k.val) else b) false =
      (List.finRange d).foldl (fun b k => if (M k i && h.testBit k.val) then xor b true else b) false := by
    congr 1; funext b k; cases M k i <;> cases h.testBit k.val <;> simp
  rw [hf, boolToZ2_foldl_xor_fin _ _ false (List.nodup_finRange d)]
  simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add, List.toFinset_finRange]
  refine Finset.sum_congr rfl fun k _ => by cases M k i <;> cases h.testBit k.val <;> rfl

private theorem dot_linMapOfMat_eq_actMatT {d : ℕ} (M : Fin d → Fin d → Bool) (h : ℕ) (x : Fin d → Bool) :
    (∑ k : Fin d, boolToZ2 (h.testBit k.val) * boolToZ2 (linMapOfMat M x k)) =
    (∑ i : Fin d, boolToZ2 ((actMatT M h).testBit i.val) * boolToZ2 (x i)) := by
  simp_rw [linMapOfMat, boolToZ2_z2ToBool, testBit_actMatT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  cases M k i <;> simp

/-- A hyperplane `h` of `Mul_{na, nb}` is 1-slack sealed for EVERY valid pivot `p` of `h`. -/
def isHypSealed (na nb d : ℕ) (hd : d + 1 = na + nb) (h : ℕ) : Prop :=
  ∀ (p : Fin (d + 1)), h.testBit p.val = true →
    IsOneSlackSealed (ambientSubspace (fun y : Fin d → Bool =>
      polyMulF2Asym na nb (fun k => hyperplaneParam (fun i => h.testBit i.val) p false y (Fin.cast hd.symm k))))

private theorem isHypSealed_of_pivot {na nb d : ℕ} {hd : d + 1 = na + nb} {h : ℕ}
    {p₁ : Fin (d + 1)} (hp₁ : h.testBit p₁.val = true)
    (hSeal : IsOneSlackSealed (ambientSubspace (fun y : Fin d → Bool =>
      polyMulF2Asym na nb (fun k => hyperplaneParam (fun i => h.testBit i.val) p₁ false y (Fin.cast hd.symm k))))) :
    isHypSealed na nb d hd h := by
  intro p₂ hp₂
  exact isOneSlackSealed_hyperplane_orbit
    (fun z => polyMulF2Asym na nb (fun k => z (Fin.cast hd.symm k)))
    id id (fun _ => rfl) (fun _ => rfl) (fun j => by
      dsimp only [id]
      have : (fun x : Fin (d + 1) → Bool => boolToZ2 (x j)) = linForm (Pi.single j 1) := by
        funext x; simp [linForm, Pi.single_apply]
      rw [this]; exact linForm_mem_affineSubspace _)
    (fun j => by
      dsimp only [id]
      have : (fun x : Fin (d + 1) → Bool => boolToZ2 (x j)) = linForm (Pi.single j 1) := by
        funext x; simp [linForm, Pi.single_apply]
      rw [this]; exact linForm_mem_affineSubspace _)
    rfl (fun i => h.testBit i.val) (fun i => h.testBit i.val) p₁ p₂ hp₁ hp₂
    (fun _ hx => hx) (fun _ hx => hx) hSeal

private theorem isHypSealed_of_matSym {na nb d : ℕ} {hd : d + 1 = na + nb}
    (M : Fin (d + 1) → Fin (d + 1) → Bool)
    (hMinv : ∀ k i : Fin (d + 1), (∑ m : Fin (d + 1), if M k m && M m i then (1 : ZMod 2) else 0) = if k = i then 1 else 0)
    (hSym : ambientSubspace (fun z : Fin (d + 1) → Bool =>
        polyMulF2Asym na nb (fun k => linMapOfMat M z (Fin.cast hd.symm k))) =
      ambientSubspace (fun z : Fin (d + 1) → Bool =>
        polyMulF2Asym na nb (fun k => z (Fin.cast hd.symm k))))
    {h : ℕ} (hSeal : isHypSealed na nb d hd h) :
    isHypSealed na nb d hd (actMatT M h) := by
  intro p₂ hp₂
  -- `h` must have some set bit `p₁` (otherwise `actMatT M h = 0`, contradicting `hp₂`)!
  have hex : ∃ p₁ : Fin (d + 1), h.testBit p₁.val = true := by
    by_contra hno; push Not at hno
    have h0 : boolToZ2 ((actMatT M h).testBit p₂.val) = 0 := by
      rw [testBit_actMatT]; refine Finset.sum_eq_zero fun k _ => ?_
      have hk := Bool.eq_false_iff.mpr (hno k); simp [hk, boolToZ2]
    rw [hp₂] at h0; exact absurd h0 (by decide)
  obtain ⟨p₁, hp₁⟩ := hex
  have h1 := hSeal p₁ hp₁
  refine isOneSlackSealed_hyperplane_orbit
    (fun z => polyMulF2Asym na nb (fun k => z (Fin.cast hd.symm k)))
    (linMapOfMat M) (linMapOfMat M) (linMapOfMat_invol M hMinv) (linMapOfMat_invol M hMinv)
    (isAffineMap_linMapOfMat M) (isAffineMap_linMapOfMat M) hSym
    (fun i => h.testBit i.val) (fun i => (actMatT M h).testBit i.val) p₁ p₂ hp₁ hp₂
    (fun x hx => by rw [dot_linMapOfMat_eq_actMatT]; exact hx)
    (fun x hx => by
      have hrew := dot_linMapOfMat_eq_actMatT M h (linMapOfMat M x)
      rw [linMapOfMat_invol M hMinv] at hrew; rw [← hrew]; exact hx)
    h1

/-- Concrete matrices `matP`, `matR`, `matS` for `(na, nb)`. -/
def matP (na nb : ℕ) : Fin (na + nb) → Fin (na + nb) → Bool := fun k i =>
  if k.val < na then (i.val < na) && ((i.val &&& k.val) == k.val)
  else (na ≤ i.val) && (((i.val - na) &&& (k.val - na)) == (k.val - na))

def matR (na nb : ℕ) : Fin (na + nb) → Fin (na + nb) → Bool := fun k i =>
  if k.val < na then (i.val < na) && (i.val == na - 1 - k.val)
  else (na ≤ i.val) && (i.val - na == nb - 1 - (k.val - na))

def matS (n : ℕ) : Fin (n + n) → Fin (n + n) → Bool := fun k i =>
  if k.val < n then i.val == n + k.val else i.val + n == k.val

private theorem ambientSubspace_of_outLin {d r₁ : ℕ} {F G : (Fin d → Bool) → Fin r₁ → Bool}
    (Mout : Fin r₁ → Fin r₁ → Bool)
    (hMinv : ∀ r m : Fin r₁, (∑ s : Fin r₁, if Mout r s && Mout s m then (1 : ZMod 2) else 0) = if r = m then 1 else 0)
    (hFG : ∀ x r, boolToZ2 (G x r) = ∑ m : Fin r₁, if Mout r m then boolToZ2 (F x m) else 0) :
    ambientSubspace G = ambientSubspace F := by
  have hGF : ∀ x r, boolToZ2 (F x r) = ∑ m : Fin r₁, if Mout r m then boolToZ2 (G x m) else 0 := by
    intro x r
    simp_rw [hFG]
    have hrew : (∑ m : Fin r₁, if Mout r m then ∑ s : Fin r₁, if Mout m s then boolToZ2 (F x s) else 0 else 0) =
        ∑ s : Fin r₁, (∑ m : Fin r₁, if Mout r m && Mout m s then (1 : ZMod 2) else 0) * boolToZ2 (F x s) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      cases Mout r m
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        refine Finset.sum_congr rfl fun s _ => by cases Mout m s <;> simp
    rw [hrew]; simp_rw [hMinv]; simp
  apply le_antisymm
  · apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩; dsimp only
    have heq : boolFunToZ2 (fun x => G x r) = ∑ m : Fin r₁, (if Mout r m then (1 : ZMod 2) else 0) • boolFunToZ2 (fun x => F x m) := by
      funext x; simp only [boolFunToZ2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFG x r]
      refine Finset.sum_congr rfl fun m _ => by cases Mout r m <;> simp
    rw [heq]; exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl⟩))
  · apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩; dsimp only
    have heq : boolFunToZ2 (fun x => F x r) = ∑ m : Fin r₁, (if Mout r m then (1 : ZMod 2) else 0) • boolFunToZ2 (fun x => G x m) := by
      funext x; simp only [boolFunToZ2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hGF x r]
      refine Finset.sum_congr rfl fun m _ => by cases Mout r m <;> simp
    rw [heq]; exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl⟩))

private theorem polyMulF2Asym_linMapOfMat_block {na nb : ℕ}
    (M : Fin (na + nb) → Fin (na + nb) → Bool)
    (Mout : Fin (na + nb - 1) → Fin (na + nb - 1) → Bool)
    (hBlockA : ∀ (a : Fin na) (j : Fin nb), M (Fin.castAdd nb a) (Fin.natAdd na j) = false)
    (hBlockB : ∀ (b : Fin nb) (i : Fin na), M (Fin.natAdd na b) (Fin.castAdd nb i) = false)
    (hBil : ∀ (r : Fin (na + nb - 1)) (i : Fin na) (j : Fin nb),
      (∑ a : Fin na, ∑ b : Fin nb,
        if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
           M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) =
      (∑ m : Fin (na + nb - 1), if Mout r m && decide (i.val + j.val = m.val) then (1 : ZMod 2) else 0))
    (x : Fin (na + nb) → Bool) (r : Fin (na + nb - 1)) :
    boolToZ2 (polyMulF2Asym na nb (linMapOfMat M x) r) =
      ∑ m : Fin (na + nb - 1), if Mout r m then boolToZ2 (polyMulF2Asym na nb x m) else 0 := by
  simp only [polyMulF2Asym, boolToZ2_z2ToBool, linMapOfMat]
  have hA : ∀ a : Fin na,
      (∑ p : Fin (na + nb), if M (Fin.castAdd nb a) p then boolToZ2 (x p) else 0) =
      ∑ i : Fin na, if M (Fin.castAdd nb a) (Fin.castAdd nb i) then boolToZ2 (x (Fin.castAdd nb i)) else 0 := fun a => by
    rw [Fin.sum_univ_add]
    have h0 : (∑ j : Fin nb, if M (Fin.castAdd nb a) (Fin.natAdd na j) then boolToZ2 (x (Fin.natAdd na j)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hBlockA a j]
    rw [h0, add_zero]
  have hB : ∀ b : Fin nb,
      (∑ p : Fin (na + nb), if M (Fin.natAdd na b) p then boolToZ2 (x p) else 0) =
      ∑ j : Fin nb, if M (Fin.natAdd na b) (Fin.natAdd na j) then boolToZ2 (x (Fin.natAdd na j)) else 0 := fun b => by
    rw [Fin.sum_univ_add]
    have h0 : (∑ i : Fin na, if M (Fin.natAdd na b) (Fin.castAdd nb i) then boolToZ2 (x (Fin.castAdd nb i)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hBlockB b i]
    rw [h0, zero_add]
  simp_rw [hA, hB]
  have hlhs : (∑ a : Fin na, ∑ b : Fin nb,
      if a.val + b.val = r.val then
        (∑ i : Fin na, if M (Fin.castAdd nb a) (Fin.castAdd nb i) then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
        (∑ j : Fin nb, if M (Fin.natAdd na b) (Fin.natAdd na j) then boolToZ2 (x (Fin.natAdd na j)) else 0)
      else 0) =
      ∑ i : Fin na, ∑ j : Fin nb,
        (∑ a : Fin na, ∑ b : Fin nb,
          if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
             M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) *
        (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
    have hterm : ∀ (a : Fin na) (b : Fin nb),
        (if a.val + b.val = r.val then
          (∑ i : Fin na, if M (Fin.castAdd nb a) (Fin.castAdd nb i) then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
          (∑ j : Fin nb, if M (Fin.natAdd na b) (Fin.natAdd na j) then boolToZ2 (x (Fin.natAdd na j)) else 0)
        else 0) =
        ∑ i : Fin na, ∑ j : Fin nb,
          (if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
              M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
      intro a b; by_cases hr : a.val + b.val = r.val
      · simp only [hr, ↓reduceIte, decide_true, Bool.true_and, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        cases M (Fin.castAdd nb a) (Fin.castAdd nb i) <;> cases M (Fin.natAdd na b) (Fin.natAdd na j) <;> simp
      · simp [hr]
    simp_rw [hterm, Finset.sum_mul]
    have hsw1 : ∀ a : Fin na,
        (∑ b : Fin nb, ∑ i : Fin na, ∑ j : Fin nb,
          (if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
              M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) *
            (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j)))) =
        ∑ i : Fin na, ∑ b : Fin nb, ∑ j : Fin nb,
          (if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
              M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) *
            (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsw2 : ∀ a : Fin na,
        (∑ b : Fin nb, ∑ j : Fin nb,
          (if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
              M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) *
            (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j)))) =
        ∑ j : Fin nb, ∑ b : Fin nb,
          (if decide (a.val + b.val = r.val) && M (Fin.castAdd nb a) (Fin.castAdd nb i) &&
              M (Fin.natAdd na b) (Fin.natAdd na j) then (1 : ZMod 2) else 0) *
            (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw2]
    exact Finset.sum_comm
  have hrhs' : (∑ m : Fin (na + nb - 1), if Mout r m then
        ∑ i : Fin na, ∑ j : Fin nb,
          if i.val + j.val = m.val then boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j)) else 0
        else 0) =
      ∑ i : Fin na, ∑ j : Fin nb,
        (∑ m : Fin (na + nb - 1), if Mout r m && decide (i.val + j.val = m.val) then (1 : ZMod 2) else 0) *
        (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
    have h1 : ∀ m : Fin (na + nb - 1),
        (if Mout r m then ∑ i : Fin na, ∑ j : Fin nb,
          if i.val + j.val = m.val then boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j)) else 0 else 0) =
        ∑ i : Fin na, ∑ j : Fin nb,
          (if Mout r m && decide (i.val + j.val = m.val) then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := fun m => by
      cases Mout r m
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          by_cases h : i.val + j.val = m.val <;> simp [h]
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  rw [hlhs, hrhs']
  simp_rw [hBil]

private theorem polyMulF2Asym_symS (n : ℕ) (x : Fin (n + n) → Bool) :
    polyMulF2Asym n n (linMapOfMat (matS n) x) = polyMulF2Asym n n x := by
  funext r; apply boolToZ2_inj
  simp only [polyMulF2Asym, boolToZ2_z2ToBool]
  have hS1 : ∀ i : Fin n, boolToZ2 (linMapOfMat (matS n) x (Fin.castAdd n i)) = boolToZ2 (x (Fin.natAdd n i)) := fun i => by
    simp only [linMapOfMat, boolToZ2_z2ToBool, matS]
    rw [Finset.sum_eq_single (Fin.natAdd n i)]
    · simp only [Fin.val_castAdd, Fin.val_natAdd, i.isLt, ↓reduceIte, beq_self_eq_true]
    · intro k _ hk; have hne : k.val ≠ n + i.val := fun h => hk (Fin.ext (by simp only [Fin.val_natAdd]; omega))
      simp only [Fin.val_castAdd, i.isLt, ↓reduceIte, beq_iff_eq, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS2 : ∀ j : Fin n, boolToZ2 (linMapOfMat (matS n) x (Fin.natAdd n j)) = boolToZ2 (x (Fin.castAdd n j)) := fun j => by
    simp only [linMapOfMat, boolToZ2_z2ToBool, matS]
    rw [Finset.sum_eq_single (Fin.castAdd n j)]
    · simp only [Fin.val_natAdd, Fin.val_castAdd, show ¬ (n + j.val < n) by omega, ↓reduceIte, beq_iff_eq, Nat.add_comm]
    · intro k _ hk
      have hne : k.val + n ≠ n + j.val := fun h => hk (Fin.ext (by simp; omega))
      simp only [Fin.val_natAdd, show ¬ (n + j.val < n) by omega, ↓reduceIte, beq_iff_eq, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hS1, hS2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm j.val i.val, mul_comm]

private def moutP (r₁ : ℕ) : Fin r₁ → Fin r₁ → Bool := fun r m => (m.val &&& r.val) == r.val
private def moutR (r₁ : ℕ) : Fin r₁ → Fin r₁ → Bool := fun r m => m.val == r₁ - 1 - r.val

-- Instantiate P, R, S symmetries for (5,5), (4,5), (4,4) via 1-line `decide +kernel` checks!
private theorem amb_P55 : ambientSubspace (fun x => polyMulF2Asym 5 5 (linMapOfMat (matP 5 5) x)) = ambientSubspace (polyMulF2Asym 5 5) :=
  ambientSubspace_of_outLin (moutP 9) (by decide +kernel)
    (polyMulF2Asym_linMapOfMat_block (matP 5 5) (moutP 9) (by decide +kernel) (by decide +kernel) (by decide +kernel))
private theorem amb_R55 : ambientSubspace (fun x => polyMulF2Asym 5 5 (linMapOfMat (matR 5 5) x)) = ambientSubspace (polyMulF2Asym 5 5) :=
  ambientSubspace_of_outLin (moutR 9) (by decide +kernel)
    (polyMulF2Asym_linMapOfMat_block (matR 5 5) (moutR 9) (by decide +kernel) (by decide +kernel) (by decide +kernel))
private theorem amb_S55 : ambientSubspace (fun x => polyMulF2Asym 5 5 (linMapOfMat (matS 5) x)) = ambientSubspace (polyMulF2Asym 5 5) := by
  have : (fun x => polyMulF2Asym 5 5 (linMapOfMat (matS 5) x)) = polyMulF2Asym 5 5 := funext (polyMulF2Asym_symS 5)
  rw [this]

private theorem amb_P55_m5 : ambientSubspace (fun x => polyMulF2 5 (linMapOfMat (matP 5 5) x)) = ambientSubspace (polyMulF2 5) := by
  simpa [polyMulF2Asym_5_5] using amb_P55
private theorem amb_R55_m5 : ambientSubspace (fun x => polyMulF2 5 (linMapOfMat (matR 5 5) x)) = ambientSubspace (polyMulF2 5) := by
  simpa [polyMulF2Asym_5_5] using amb_R55
private theorem amb_S55_m5 : ambientSubspace (fun x => polyMulF2 5 (linMapOfMat (matS 5) x)) = ambientSubspace (polyMulF2 5) := by
  simpa [polyMulF2Asym_5_5] using amb_S55

private theorem amb_P45 : ambientSubspace (fun x => polyMulF2Asym 4 5 (linMapOfMat (matP 4 5) x)) = ambientSubspace (polyMulF2Asym 4 5) :=
  ambientSubspace_of_outLin (moutP 8) (by decide +kernel)
    (polyMulF2Asym_linMapOfMat_block (matP 4 5) (moutP 8) (by decide +kernel) (by decide +kernel) (by decide +kernel))
private theorem amb_R45 : ambientSubspace (fun x => polyMulF2Asym 4 5 (linMapOfMat (matR 4 5) x)) = ambientSubspace (polyMulF2Asym 4 5) :=
  ambientSubspace_of_outLin (moutR 8) (by decide +kernel)
    (polyMulF2Asym_linMapOfMat_block (matR 4 5) (moutR 8) (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem amb_P44 : ambientSubspace (fun x => polyMulF2Asym 4 4 (linMapOfMat (matP 4 4) x)) = ambientSubspace (polyMulF2Asym 4 4) :=
  ambientSubspace_of_outLin (moutP 7) (by decide +kernel)
    (polyMulF2Asym_linMapOfMat_block (matP 4 4) (moutP 7) (by decide +kernel) (by decide +kernel) (by decide +kernel))
private theorem amb_R44 : ambientSubspace (fun x => polyMulF2Asym 4 4 (linMapOfMat (matR 4 4) x)) = ambientSubspace (polyMulF2Asym 4 4) :=
  ambientSubspace_of_outLin (moutR 7) (by decide +kernel)
    (polyMulF2Asym_linMapOfMat_block (matR 4 4) (moutR 7) (by decide +kernel) (by decide +kernel) (by decide +kernel))
private theorem amb_S44 : ambientSubspace (fun x => polyMulF2Asym 4 4 (linMapOfMat (matS 4) x)) = ambientSubspace (polyMulF2Asym 4 4) := by
  have : (fun x => polyMulF2Asym 4 4 (linMapOfMat (matS 4) x)) = polyMulF2Asym 4 4 := funext (polyMulF2Asym_symS 4)
  rw [this]

/-- Word action of `{P=0, R=1, S=2}` on hyperplane masks. -/
def applySymWord (na nb : ℕ) : List (Fin 3) → ℕ → ℕ
  | [], h => h
  | g :: gs, h =>
      let h' := match g.val with
        | 0 => actMatT (matP na nb) h
        | 1 => actMatT (matR na nb) h
        | _ => if na = nb then actMatT (matS na) h else h
      applySymWord na nb gs h'

private theorem isHypSealed_word55 (w : List (Fin 3)) (h : ℕ) (hs : isHypSealed 5 5 9 rfl h) :
    isHypSealed 5 5 9 rfl (applySymWord 5 5 w h) := by
  induction w generalizing h with
  | nil => exact hs
  | cons g gs ih =>
      apply ih
      fin_cases g
      · exact isHypSealed_of_matSym (matP 5 5) (by decide +kernel) amb_P55 hs
      · exact isHypSealed_of_matSym (matR 5 5) (by decide +kernel) amb_R55 hs
      · exact isHypSealed_of_matSym (matS 5) (by decide +kernel) amb_S55 hs

private theorem isHypSealed_word45 (w : List (Fin 3)) (h : ℕ) (hs : isHypSealed 4 5 8 rfl h) :
    isHypSealed 4 5 8 rfl (applySymWord 4 5 w h) := by
  induction w generalizing h with
  | nil => exact hs
  | cons g gs ih =>
      apply ih
      fin_cases g
      · exact isHypSealed_of_matSym (matP 4 5) (by decide +kernel) amb_P45 hs
      · exact isHypSealed_of_matSym (matR 4 5) (by decide +kernel) amb_R45 hs
      · exact hs

private theorem isHypSealed_word44 (w : List (Fin 3)) (h : ℕ) (hs : isHypSealed 4 4 7 rfl h) :
    isHypSealed 4 4 7 rfl (applySymWord 4 4 w h) := by
  induction w generalizing h with
  | nil => exact hs
  | cons g gs ih =>
      apply ih
      fin_cases g
      · exact isHypSealed_of_matSym (matP 4 4) (by decide +kernel) amb_P44 hs
      · exact isHypSealed_of_matSym (matR 4 4) (by decide +kernel) amb_R44 hs
      · exact isHypSealed_of_matSym (matS 4) (by decide +kernel) amb_S44 hs


/-! ## Section 5: Exhaustive Orbit Covers (`1023/1023`, `1024/1024`, `1024/1024`) -/

private def m5Reps : Array ℕ := #[2, 3, 4, 5, 9, 13, 14, 15, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 66, 67, 68, 69, 72, 73, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 99, 100, 101, 105, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 132, 133, 134, 135, 137, 139, 141, 142, 143, 145, 147, 151, 155, 165, 167, 169, 171, 173, 174, 175, 177, 178, 179, 180, 182, 183, 185, 186, 187, 189, 190, 297, 299, 301, 302, 303, 305, 306, 310, 311, 314, 315, 318, 429, 430, 431, 433, 438, 462, 463, 495, 497, 1, 33]
private theorem m5Reps_sealed : ∀ i : Fin m5Reps.size, isHypSealed 5 5 9 rfl m5Reps[i] :=
  fun
  | ⟨0, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (2 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard13.sealed_m5_2
  | ⟨1, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (3 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard14.sealed_m5_3
  | ⟨2, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (4 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard13.sealed_m5_4
  | ⟨3, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (5 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_5
  | ⟨4, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (9 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_9
  | ⟨5, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (13 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard8.sealed_m5_d
  | ⟨6, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (14 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_e
  | ⟨7, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (15 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard18.sealed_m5_f
  | ⟨8, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (34 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard15.sealed_m5_22
  | ⟨9, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (35 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard16.sealed_m5_23
  | ⟨10, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (36 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_24
  | ⟨11, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (37 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_25
  | ⟨12, _⟩ => isHypSealed_of_pivot (p₁ := ⟨3, by omega⟩) (by change (40 : ℕ).testBit 3 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_28
  | ⟨13, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (41 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_29
  | ⟨14, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (44 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_2c
  | ⟨15, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (45 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_2d
  | ⟨16, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (46 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_2e
  | ⟨17, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (47 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_2f
  | ⟨18, _⟩ => isHypSealed_of_pivot (p₁ := ⟨4, by omega⟩) (by change (48 : ℕ).testBit 4 = true; decide) MulMCFiniteLadder.Mul5.Shard19.sealed_m5_30
  | ⟨19, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (49 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard18.sealed_m5_31
  | ⟨20, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (50 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_32
  | ⟨21, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (51 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_33
  | ⟨22, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (52 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_34
  | ⟨23, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (53 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_35
  | ⟨24, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (54 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_36
  | ⟨25, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (55 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_37
  | ⟨26, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (66 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard17.sealed_m5_42
  | ⟨27, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (67 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard18.sealed_m5_43
  | ⟨28, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (68 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_44
  | ⟨29, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (69 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_45
  | ⟨30, _⟩ => isHypSealed_of_pivot (p₁ := ⟨3, by omega⟩) (by change (72 : ℕ).testBit 3 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_48
  | ⟨31, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (73 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_49
  | ⟨32, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (76 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_4c
  | ⟨33, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (77 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_4d
  | ⟨34, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (78 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_4e
  | ⟨35, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (79 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_4f
  | ⟨36, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (81 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_51
  | ⟨37, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (82 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_52
  | ⟨38, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (83 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_53
  | ⟨39, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (84 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_54
  | ⟨40, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (85 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_55
  | ⟨41, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (86 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_56
  | ⟨42, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (87 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_57
  | ⟨43, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (99 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard19.sealed_m5_63
  | ⟨44, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (100 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_64
  | ⟨45, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (101 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_65
  | ⟨46, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (105 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_69
  | ⟨47, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (108 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_6c
  | ⟨48, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (109 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_6d
  | ⟨49, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (110 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_6e
  | ⟨50, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (111 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_6f
  | ⟨51, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (113 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_71
  | ⟨52, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (114 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_72
  | ⟨53, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (115 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_73
  | ⟨54, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (116 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_74
  | ⟨55, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (117 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_75
  | ⟨56, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (118 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_76
  | ⟨57, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (119 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_77
  | ⟨58, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (132 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard14.sealed_m5_84
  | ⟨59, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (133 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_85
  | ⟨60, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (134 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_86
  | ⟨61, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (135 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_87
  | ⟨62, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (137 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_89
  | ⟨63, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (139 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_8b
  | ⟨64, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (141 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_8d
  | ⟨65, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (142 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_8e
  | ⟨66, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (143 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_8f
  | ⟨67, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (145 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_91
  | ⟨68, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (147 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_93
  | ⟨69, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (151 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_97
  | ⟨70, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (155 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_9b
  | ⟨71, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (165 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_a5
  | ⟨72, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (167 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_a7
  | ⟨73, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (169 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_a9
  | ⟨74, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (171 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_ab
  | ⟨75, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (173 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_ad
  | ⟨76, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (174 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_ae
  | ⟨77, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (175 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_af
  | ⟨78, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (177 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_b1
  | ⟨79, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (178 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_b2
  | ⟨80, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (179 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_b3
  | ⟨81, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (180 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_b4
  | ⟨82, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (182 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_b6
  | ⟨83, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (183 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_b7
  | ⟨84, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (185 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_b9
  | ⟨85, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (186 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_ba
  | ⟨86, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (187 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_bb
  | ⟨87, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (189 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_bd
  | ⟨88, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (190 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_be
  | ⟨89, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (297 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_129
  | ⟨90, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (299 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_12b
  | ⟨91, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (301 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_12d
  | ⟨92, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (302 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_12e
  | ⟨93, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (303 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_12f
  | ⟨94, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (305 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_131
  | ⟨95, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (306 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m5_132
  | ⟨96, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (310 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_136
  | ⟨97, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (311 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m5_137
  | ⟨98, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (314 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_13a
  | ⟨99, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (315 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_13b
  | ⟨100, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (318 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_13e
  | ⟨101, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (429 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard9.sealed_m5_1ad
  | ⟨102, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (430 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m5_1ae
  | ⟨103, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (431 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m5_1af
  | ⟨104, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (433 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m5_1b1
  | ⟨105, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (438 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard10.sealed_m5_1b6
  | ⟨106, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (462 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m5_1ce
  | ⟨107, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (463 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m5_1cf
  | ⟨108, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (495 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard19.sealed_m5_1ef
  | ⟨109, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (497 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m5_1f1
  | ⟨110, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (1 : ℕ).testBit 0 = true; decide) sealed_m5_1
  | ⟨111, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (33 : ℕ).testBit 0 = true; decide) sealed_m5_21
  | ⟨k + 112, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 112 k))

private def m45Reps : Array ℕ := #[18, 20, 25, 36, 41, 43, 69, 71, 89, 91, 93, 251, 24, 34, 67, 57, 39, 42, 48, 54, 246, 40, 81, 95, 17, 50, 52, 82, 87, 94, 224, 33, 231, 27, 75, 22, 155, 157, 70]
private theorem m45Reps_sealed : ∀ i : Fin m45Reps.size, isHypSealed 4 5 8 rfl m45Reps[i] :=
  fun
  | ⟨0, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (18 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard13.sealed_m45_12
  | ⟨1, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (20 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m45_14
  | ⟨2, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (25 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard12.sealed_m45_19
  | ⟨3, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (36 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m45_24
  | ⟨4, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (41 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m45_29
  | ⟨5, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (43 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m45_2b
  | ⟨6, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (69 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m45_45
  | ⟨7, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (71 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m45_47
  | ⟨8, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (89 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard6.sealed_m45_59
  | ⟨9, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (91 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard2.sealed_m45_5b
  | ⟨10, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (93 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m45_5d
  | ⟨11, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (251 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m45_fb
  | ⟨12, _⟩ => isHypSealed_of_pivot (p₁ := ⟨3, by omega⟩) (by change (24 : ℕ).testBit 3 = true; decide) MulMCFiniteLadder.Mul5.Shard11.sealed_m45_18
  | ⟨13, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (34 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard14.sealed_m45_22
  | ⟨14, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (67 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m45_43
  | ⟨15, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (57 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m45_39
  | ⟨16, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (39 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m45_27
  | ⟨17, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (42 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m45_2a
  | ⟨18, _⟩ => isHypSealed_of_pivot (p₁ := ⟨4, by omega⟩) (by change (48 : ℕ).testBit 4 = true; decide) MulMCFiniteLadder.Mul5.Shard15.sealed_m45_30
  | ⟨19, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (54 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m45_36
  | ⟨20, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (246 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m45_f6
  | ⟨21, _⟩ => isHypSealed_of_pivot (p₁ := ⟨3, by omega⟩) (by change (40 : ℕ).testBit 3 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m45_28
  | ⟨22, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (81 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m45_51
  | ⟨23, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (95 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m45_5f
  | ⟨24, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (17 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard1.sealed_m45_11
  | ⟨25, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (50 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard16.sealed_m45_32
  | ⟨26, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (52 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard7.sealed_m45_34
  | ⟨27, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (82 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m45_52
  | ⟨28, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (87 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m45_57
  | ⟨29, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (94 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard3.sealed_m45_5e
  | ⟨30, _⟩ => isHypSealed_of_pivot (p₁ := ⟨5, by omega⟩) (by change (224 : ℕ).testBit 5 = true; decide) MulMCFiniteLadder.Mul5.Shard4.sealed_m45_e0
  | ⟨31, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (33 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard17.sealed_m45_21
  | ⟨32, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (231 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard5.sealed_m45_e7
  | ⟨33, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (27 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard17.sealed_m45_1b
  | ⟨34, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (75 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard17.sealed_m45_4b
  | ⟨35, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (22 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard13.sealed_m45_16
  | ⟨36, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (155 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard13.sealed_m45_9b
  | ⟨37, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (157 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard14.sealed_m45_9d
  | ⟨38, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (70 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard15.sealed_m45_46
  | ⟨k + 39, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 39 k))

private def m44Reps : Array ℕ := #[25, 121, 24, 37, 41, 43, 38, 46, 20, 26]
private theorem m44Reps_sealed : ∀ i : Fin m44Reps.size, isHypSealed 4 4 7 rfl m44Reps[i] :=
  fun
  | ⟨0, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (25 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard18.sealed_m4_19
  | ⟨1, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (121 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard0.sealed_m4_79
  | ⟨2, _⟩ => isHypSealed_of_pivot (p₁ := ⟨3, by omega⟩) (by change (24 : ℕ).testBit 3 = true; decide) MulMCFiniteLadder.Mul5.Shard19.sealed_m4_18
  | ⟨3, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (37 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard15.sealed_m4_25
  | ⟨4, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (41 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard16.sealed_m4_29
  | ⟨5, _⟩ => isHypSealed_of_pivot (p₁ := ⟨0, by omega⟩) (by change (43 : ℕ).testBit 0 = true; decide) MulMCFiniteLadder.Mul5.Shard12.sealed_m4_2b
  | ⟨6, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (38 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard16.sealed_m4_26
  | ⟨7, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (46 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard17.sealed_m4_2e
  | ⟨8, _⟩ => isHypSealed_of_pivot (p₁ := ⟨2, by omega⟩) (by change (20 : ℕ).testBit 2 = true; decide) MulMCFiniteLadder.Mul5.Shard12.sealed_m4_14
  | ⟨9, _⟩ => isHypSealed_of_pivot (p₁ := ⟨1, by omega⟩) (by change (26 : ℕ).testBit 1 = true; decide) MulMCFiniteLadder.Mul5.Shard11.sealed_m4_1a
  | ⟨k + 10, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 10 k))

private def mul5CovTable : Array (ℕ × List (Fin 3)) := #[
  (110, []), (0, []), (1, []), (2, []), (3, []), (2, [0, 1]), (3, [0, 1, 0]), (0, [1]), (4, []), (0, [0]), (4, [0, 1, 0]), (2, [0]),
  (5, []), (6, []), (7, []), (110, [1]), (7, [0]), (4, [1]), (3, [0]), (3, [1]), (1, [0]), (5, [1]), (4, [0]), (1, [1]),
  (3, [0, 1]), (4, [1, 0]), (5, [0]), (3, [1, 0]), (4, [0, 1]), (7, [1]), (110, [0]), (110, [2]), (111, []), (8, []), (9, []), (10, []),
  (11, []), (10, [0, 1, 0]), (11, [0, 1, 0]), (12, []), (13, []), (12, [0, 1, 0]), (13, [0, 1, 0]), (14, []), (15, []), (16, []), (17, []), (18, []),
  (19, []), (20, []), (21, []), (22, []), (23, []), (24, []), (25, []), (23, [0, 1, 0]), (22, [0, 1, 0]), (25, [0, 1, 0]), (24, [0, 1, 0]), (21, [0, 1, 0]),
  (20, [0, 1, 0]), (19, [0, 1, 0]), (18, [0, 1, 0]), (0, [2]), (8, [2]), (26, []), (27, []), (28, []), (29, []), (28, [0, 1, 0]), (29, [0, 1, 0]), (30, []),
  (31, []), (30, [0, 1, 0]), (31, [0, 1, 0]), (32, []), (33, []), (34, []), (35, []), (12, [1, 2]), (36, []), (37, []), (38, []), (39, []),
  (40, []), (41, []), (42, []), (40, [0, 1, 0]), (39, [0, 1, 0]), (42, [0, 1, 0]), (41, [0, 1, 0]), (38, [0, 1, 0]), (37, [0, 1, 0]), (36, [0, 1, 0]), (12, [0, 1, 2]), (1, [2]),
  (9, [2]), (27, [2]), (43, []), (44, []), (45, []), (44, [0, 1, 0]), (45, [0, 1, 0]), (40, [1, 0, 2]), (46, []), (40, [0, 2]), (46, [0, 1, 0]), (47, []),
  (48, []), (49, []), (50, []), (23, [1, 0, 2]), (51, []), (52, []), (53, []), (54, []), (55, []), (56, []), (57, []), (55, [0, 1, 0]),
  (54, [0, 1, 0]), (57, [0, 1, 0]), (56, [0, 1, 0]), (53, [0, 1, 0]), (52, [0, 1, 0]), (51, [0, 1, 0]), (23, [0, 2]), (2, [2]), (10, [2]), (28, [2]), (44, [2]), (58, []),
  (59, []), (60, []), (61, []), (28, [1, 2]), (62, []), (32, [0, 2]), (63, []), (60, [1]), (64, []), (65, []), (66, []), (10, [1, 2]),
  (67, []), (62, [1]), (68, []), (59, [1]), (47, [0, 2]), (64, [1]), (69, []), (44, [1, 2]), (68, [1]), (63, [1]), (70, []), (61, [1]),
  (69, [1]), (66, [1]), (14, [0, 2]), (3, [2]), (11, [2]), (29, [2]), (45, [2]), (59, [2]), (71, []), (61, [0, 1, 0, 2]), (72, []), (39, [1, 2]),
  (73, []), (38, [0, 2]), (74, []), (68, [0, 2]), (75, []), (76, []), (77, []), (22, [1, 2]), (78, []), (79, []), (80, []), (81, []),
  (53, [0, 2]), (82, []), (83, []), (54, [1, 2]), (84, []), (85, []), (86, []), (84, [1, 0, 2]), (87, []), (88, []), (21, [0, 2]), (2, [0, 1, 2]),
  (10, [0, 1, 0, 2]), (28, [0, 1, 0, 2]), (44, [0, 1, 0, 2]), (60, [2]), (61, [0, 1, 0]), (58, [0, 1]), (59, [0, 1, 0]), (32, [1, 2]), (63, [0, 1, 0]), (28, [0, 1, 2]), (62, [0, 1, 0]), (60, [0, 1]),
  (64, [0, 1, 0]), (65, [0, 1]), (66, [0, 1, 0]), (14, [1, 2]), (66, [0, 1]), (69, [0, 1]), (61, [0, 1]), (68, [0, 1]), (44, [0, 1, 2]), (70, [0, 1]), (63, [0, 1]), (47, [1, 2]),
  (59, [0, 1]), (69, [0, 1, 0]), (64, [0, 1]), (68, [0, 1, 0]), (62, [0, 1]), (67, [0, 1]), (10, [0, 1, 2]), (3, [0, 1, 0, 2]), (11, [0, 1, 0, 2]), (29, [0, 1, 0, 2]), (45, [0, 1, 0, 2]), (61, [2]),
  (72, [2]), (59, [0, 1, 0, 2]), (71, [0, 1, 0]), (38, [1, 0, 2]), (74, [0, 1, 0]), (39, [0, 1, 2]), (73, [0, 1, 0]), (68, [1, 0, 2]), (75, [0, 1, 0]), (76, [0, 1, 0]), (77, [0, 1, 0]), (21, [1, 0, 2]),
  (88, [0, 1, 0]), (87, [0, 1, 0]), (84, [0, 2]), (84, [0, 1, 0]), (54, [0, 1, 2]), (86, [0, 1, 0]), (85, [0, 1, 0]), (53, [1, 0, 2]), (81, [0, 1, 0]), (83, [0, 1, 0]), (82, [0, 1, 0]), (80, [0, 1, 0]),
  (79, [0, 1, 0]), (78, [0, 1, 0]), (22, [0, 1, 2]), (0, [1, 2]), (12, [2]), (30, [1]), (40, [1, 0]), (28, [1]), (39, [1]), (32, [1]), (38, [1, 0]), (26, [1]),
  (37, [1]), (30, [0, 2]), (42, [1, 0]), (28, [1, 0]), (41, [1]), (34, [1]), (36, [1, 0]), (8, [1, 2]), (36, [1]), (31, [1]), (39, [1, 0]), (29, [1]),
  (40, [1]), (33, [1]), (37, [1, 0]), (27, [1]), (38, [1]), (31, [1, 0]), (41, [1, 0]), (29, [1, 0]), (42, [1]), (35, [1]), (12, [0, 2]), (4, [2]),
  (13, [2]), (31, [2]), (46, [2]), (62, [2]), (73, [2]), (63, [0, 1, 0, 2]), (74, [0, 1, 0, 2]), (37, [1, 2]), (89, []), (42, [0, 2]), (90, []), (69, [0, 2]),
  (91, []), (92, []), (93, []), (20, [1, 2]), (94, []), (95, []), (83, [0, 2]), (79, [1, 2]), (57, [0, 2]), (96, []), (97, []), (52, [1, 2]),
  (85, [0, 1, 2]), (98, []), (99, []), (87, [1, 0, 2]), (98, [0, 1, 2]), (100, []), (25, [0, 2]), (0, [0, 2]), (12, [0, 1, 0, 2]), (30, [0, 1]), (40, [0]), (32, [0]),
  (38, [0]), (28, [0, 1]), (39, [0, 1]), (30, [0]), (42, [0]), (26, [0]), (37, [0, 1]), (28, [0]), (41, [0, 1]), (34, [0]), (36, [0]), (12, [1, 0, 2]),
  (35, [0]), (42, [0, 1]), (29, [0]), (38, [0, 1]), (27, [0]), (41, [0]), (31, [0]), (40, [0, 1]), (29, [0, 1]), (37, [0]), (33, [0]), (39, [0]),
  (31, [0, 1]), (36, [0, 1]), (8, [0, 2]), (4, [0, 1, 0, 2]), (13, [0, 1, 0, 2]), (31, [0, 1, 0, 2]), (46, [0, 1, 0, 2]), (63, [2]), (74, [2]), (62, [0, 1, 0, 2]), (73, [0, 1, 0, 2]), (42, [1, 0, 2]),
  (90, [2]), (37, [0, 1, 2]), (89, [0, 1, 0]), (69, [1, 0, 2]), (91, [0, 1, 0]), (92, [0, 1, 0]), (93, [0, 1, 0]), (25, [1, 0, 2]), (100, [0, 1, 0]), (98, [1, 2]), (87, [0, 2]), (85, [1, 2]),
  (52, [0, 1, 2]), (99, [0, 1, 0]), (98, [0, 1, 0]), (57, [1, 0, 2]), (79, [0, 1, 2]), (97, [0, 1, 0]), (96, [0, 1, 0]), (83, [1, 0, 2]), (95, [0, 1, 0]), (94, [0, 1, 0]), (20, [0, 1, 2]), (2, [0, 2]),
  (14, [2]), (32, [2]), (47, [2]), (60, [1, 0]), (68, [0]), (60, [0]), (68, [1, 0]), (28, [1, 0, 2]), (69, [0]), (28, [0, 2]), (69, [1, 0]), (58, [0]),
  (70, [0]), (65, [0]), (67, [0]), (10, [1, 0, 2]), (66, [0]), (63, [1, 0]), (59, [0]), (61, [1, 0]), (44, [0, 2]), (64, [1, 0]), (62, [0]), (44, [1, 0, 2]),
  (61, [0]), (62, [1, 0]), (64, [0]), (59, [1, 0]), (63, [0]), (66, [1, 0]), (10, [0, 2]), (5, [2]), (15, [2]), (33, [2]), (48, [2]), (64, [2]),
  (75, [2]), (64, [0, 1, 0, 2]), (75, [0, 1, 0, 2]), (41, [1, 2]), (91, [2]), (41, [0, 1, 2]), (91, [0, 1, 0, 2]), (70, [0, 2]), (101, []), (102, []), (103, []), (24, [1, 2]),
  (104, []), (96, [1, 2]), (86, [0, 2]), (82, [1, 2]), (56, [0, 1, 2]), (105, []), (99, [0, 2]), (56, [1, 2]), (82, [0, 1, 2]), (99, [1, 0, 2]), (105, [0, 1, 0]), (86, [1, 0, 2]),
  (96, [0, 1, 2]), (104, [0, 1, 0]), (24, [0, 1, 2]), (6, [2]), (16, [2]), (34, [2]), (49, [2]), (65, [2]), (76, [2]), (65, [0, 1, 2]), (76, [0, 1, 0, 2]), (34, [1, 2]),
  (92, [2]), (34, [0, 2]), (92, [0, 1, 0, 2]), (65, [0, 2]), (102, [2]), (106, []), (107, []), (16, [1, 2]), (107, [0]), (92, [1, 2]), (76, [0, 2]), (76, [1, 2]),
  (49, [0, 2]), (102, [1, 2]), (92, [0, 2]), (49, [1, 2]), (76, [0, 1, 2]), (92, [1, 0, 2]), (102, [0, 2]), (76, [1, 0, 2]), (92, [0, 1, 2]), (107, [1]), (16, [0, 2]), (7, [2]),
  (17, [2]), (35, [2]), (50, [2]), (66, [2]), (77, [2]), (66, [0, 1, 0, 2]), (77, [0, 1, 0, 2]), (36, [1, 0, 2]), (93, [2]), (36, [0, 2]), (93, [0, 1, 0, 2]), (67, [0, 2]),
  (103, [2]), (107, [2]), (108, []), (19, [1, 0, 2]), (109, []), (100, [1, 2]), (78, [0, 2]), (88, [1, 2]), (51, [0, 2]), (104, [1, 0, 2]), (94, [0, 2]), (51, [1, 0, 2]),
  (88, [0, 1, 2]), (94, [1, 0, 2]), (104, [0, 2]), (78, [1, 0, 2]), (100, [0, 1, 2]), (109, [0, 1, 0]), (19, [0, 2]), (110, [1, 2]), (18, [1]), (12, [1]), (23, [1, 0]), (10, [1]),
  (22, [1]), (14, [1]), (21, [1, 0]), (8, [1]), (20, [1]), (12, [1, 0]), (25, [1, 0]), (10, [1, 0]), (24, [1]), (16, [1]), (19, [1, 0]), (111, [1]),
  (19, [1]), (13, [1]), (22, [1, 0]), (11, [1]), (23, [1]), (15, [1]), (20, [1, 0]), (9, [1]), (21, [1]), (13, [1, 0]), (24, [1, 0]), (11, [1, 0]),
  (25, [1]), (17, [1]), (18, [0, 2]), (7, [0, 2]), (19, [2]), (36, [2]), (51, [2]), (67, [2]), (78, [2]), (66, [0, 1, 2]), (88, [0, 1, 0, 2]), (36, [1, 2]),
  (94, [2]), (35, [0, 2]), (100, [0, 1, 0, 2]), (66, [0, 2]), (104, [2]), (107, [0, 2]), (109, [0]), (19, [1, 2]), (108, [0]), (94, [1, 2]), (77, [0, 2]), (78, [1, 2]),
  (50, [0, 2]), (104, [1, 2]), (93, [0, 2]), (51, [1, 2]), (77, [0, 1, 2]), (100, [1, 0, 2]), (103, [0, 2]), (88, [1, 0, 2]), (93, [0, 1, 2]), (109, [0, 1]), (17, [0, 2]), (4, [1, 2]),
  (20, [2]), (37, [2]), (52, [2]), (62, [1, 2]), (79, [2]), (69, [0, 1, 2]), (87, [0, 1, 0, 2]), (31, [1, 2]), (95, [1]), (42, [0, 1, 2]), (98, [1]), (63, [1, 0, 2]),
  (96, [1]), (92, [1]), (100, [1]), (13, [1, 2]), (94, [1]), (89, [1]), (85, [0, 2]), (73, [1, 2]), (57, [0, 1, 2]), (91, [1]), (98, [0, 2]), (46, [1, 2]),
  (83, [0, 1, 2]), (90, [1]), (99, [1]), (74, [1, 0, 2]), (97, [1]), (93, [1]), (25, [0, 1, 2]), (3, [0, 2]), (21, [2]), (38, [2]), (53, [2]), (68, [2]),
  (80, [0]), (61, [0, 1, 2]), (84, [0]), (39, [1, 0, 2]), (83, [0]), (29, [0, 2]), (87, [0]), (59, [0, 2]), (86, [0]), (76, [0]), (78, [0]), (22, [1, 0, 2]),
  (77, [0]), (85, [0]), (71, [0]), (84, [1, 2]), (45, [0, 2]), (82, [0]), (73, [0]), (54, [1, 0, 2]), (72, [0]), (79, [0]), (75, [0]), (81, [0]),
  (74, [0]), (88, [0]), (11, [0, 2]), (3, [1, 2]), (22, [2]), (39, [2]), (54, [2]), (59, [1, 2]), (81, [1]), (68, [0, 1, 2]), (84, [0, 1, 0, 2]), (29, [1, 2]),
  (79, [1]), (38, [0, 1, 2]), (85, [1]), (61, [1, 0, 2]), (82, [1]), (76, [1]), (88, [1]), (11, [1, 2]), (78, [1]), (73, [1]), (84, [1]), (71, [1]),
  (53, [0, 1, 2]), (75, [1]), (87, [1]), (45, [1, 2]), (80, [1]), (74, [1]), (86, [1]), (72, [1]), (83, [1]), (77, [1]), (21, [0, 1, 2]), (1, [0, 2]),
  (23, [2]), (40, [2]), (55, [0]), (47, [0]), (53, [0]), (44, [0, 1]), (54, [0, 1]), (40, [1, 2]), (57, [0]), (27, [0, 2]), (52, [0, 1]), (44, [0]),
  (56, [0, 1]), (49, [0]), (51, [0]), (23, [1, 2]), (50, [0]), (57, [0, 1]), (45, [0]), (53, [0, 1]), (43, [0]), (56, [0]), (46, [0]), (55, [0, 1]),
  (45, [0, 1]), (52, [0]), (48, [0]), (54, [0]), (46, [0, 1]), (51, [0, 1]), (9, [0, 2]), (5, [1, 2]), (24, [2]), (41, [2]), (56, [2]), (64, [1, 2]),
  (82, [2]), (70, [0, 1, 2]), (86, [0, 1, 0, 2]), (33, [1, 2]), (96, [2]), (41, [0, 2]), (99, [0, 1, 0, 2]), (64, [1, 0, 2]), (105, [1]), (102, [1]), (104, [1, 0]), (15, [1, 2]),
  (104, [1]), (91, [1, 2]), (82, [0, 2]), (75, [1, 2]), (56, [0, 2]), (101, [1]), (96, [0, 2]), (48, [1, 2]), (86, [0, 1, 2]), (91, [1, 0, 2]), (105, [0, 2]), (75, [1, 0, 2]),
  (99, [0, 1, 2]), (103, [1]), (24, [0, 2]), (4, [0, 2]), (25, [2]), (42, [2]), (57, [2]), (69, [2]), (83, [2]), (63, [0, 1, 2]), (85, [0, 1, 0, 2]), (37, [1, 0, 2]),
  (97, [0]), (31, [0, 2]), (98, [0, 1, 0, 2]), (62, [0, 2]), (99, [0]), (92, [0]), (94, [0]), (20, [1, 0, 2]), (93, [0]), (98, [0]), (73, [0, 2]), (87, [1, 2]),
  (46, [0, 2]), (96, [0]), (89, [0]), (52, [1, 0, 2]), (74, [0, 1, 2]), (95, [0]), (91, [0]), (79, [1, 0, 2]), (90, [0]), (100, [0]), (13, [0, 2]), (1, [1, 2]),
  (23, [0, 1, 0, 2]), (40, [0, 1, 0, 2]), (55, [1, 0]), (44, [1]), (54, [1]), (47, [1]), (53, [1, 0]), (27, [1, 2]), (52, [1]), (40, [0, 1, 2]), (57, [1, 0]), (44, [1, 0]),
  (56, [1]), (49, [1]), (51, [1, 0]), (9, [1, 2]), (51, [1]), (46, [1]), (54, [1, 0]), (45, [1]), (55, [1]), (48, [1]), (52, [1, 0]), (43, [1]),
  (53, [1]), (46, [1, 0]), (56, [1, 0]), (45, [1, 0]), (57, [1]), (50, [1]), (23, [0, 1, 2]), (3, [0, 1, 2]), (22, [0, 1, 0, 2]), (39, [0, 1, 0, 2]), (54, [0, 1, 0, 2]), (68, [1, 2]),
  (84, [2]), (59, [0, 1, 2]), (81, [0, 1]), (38, [1, 2]), (85, [0, 1]), (29, [0, 1, 2]), (79, [0, 1]), (61, [0, 2]), (82, [0, 1]), (76, [0, 1]), (88, [0, 1]), (21, [1, 2]),
  (77, [0, 1]), (83, [0, 1]), (72, [0, 1]), (80, [0, 1]), (45, [0, 1, 2]), (86, [0, 1]), (74, [0, 1]), (53, [1, 2]), (71, [0, 1]), (87, [0, 1]), (75, [0, 1]), (84, [0, 1]),
  (73, [0, 1]), (78, [0, 1]), (11, [0, 1, 2]), (4, [1, 0, 2]), (25, [0, 1, 0, 2]), (42, [0, 1, 0, 2]), (57, [0, 1, 0, 2]), (63, [1, 2]), (85, [2]), (69, [0, 1, 0, 2]), (83, [0, 1, 0, 2]), (31, [1, 0, 2]),
  (98, [2]), (37, [0, 2]), (97, [1, 0]), (62, [1, 0, 2]), (99, [1, 0]), (92, [1, 0]), (94, [1, 0]), (13, [1, 0, 2]), (100, [1, 0]), (90, [1, 0]), (79, [0, 2]), (74, [1, 2]),
  (52, [0, 2]), (91, [1, 0]), (95, [0, 2]), (46, [1, 0, 2]), (87, [0, 1, 2]), (89, [1, 0]), (96, [1, 0]), (73, [1, 0, 2]), (98, [1, 0]), (93, [1, 0]), (20, [0, 2]), (5, [0, 2]),
  (24, [0, 1, 0, 2]), (41, [0, 1, 0, 2]), (56, [0, 1, 0, 2]), (70, [2]), (86, [2]), (64, [0, 1, 2]), (82, [0, 1, 0, 2]), (41, [1, 0, 2]), (99, [2]), (33, [0, 2]), (96, [0, 1, 0, 2]), (64, [0, 2]),
  (105, [0, 1]), (102, [0]), (104, [0]), (24, [1, 0, 2]), (103, [0]), (99, [1, 2]), (75, [0, 2]), (86, [1, 2]), (48, [0, 2]), (105, [0]), (91, [0, 2]), (56, [1, 0, 2]),
  (75, [0, 1, 2]), (96, [1, 0, 2]), (101, [0]), (82, [1, 0, 2]), (91, [0, 1, 2]), (104, [0, 1]), (15, [0, 2]), (3, [1, 0, 2]), (21, [0, 1, 0, 2]), (38, [0, 1, 0, 2]), (53, [0, 1, 0, 2]), (61, [1, 2]),
  (84, [1, 0]), (68, [0, 1, 0, 2]), (80, [1, 0]), (29, [1, 0, 2]), (87, [1, 0]), (39, [0, 2]), (83, [1, 0]), (59, [1, 0, 2]), (86, [1, 0]), (76, [1, 0]), (78, [1, 0]), (11, [1, 0, 2]),
  (88, [1, 0]), (74, [1, 0]), (81, [0, 2]), (72, [1, 0]), (54, [0, 2]), (75, [1, 0]), (79, [1, 0]), (45, [1, 0, 2]), (84, [0, 1, 2]), (73, [1, 0]), (82, [1, 0]), (71, [1, 0]),
  (85, [1, 0]), (77, [1, 0]), (22, [0, 2]), (4, [0, 1, 2]), (20, [0, 1, 0, 2]), (37, [0, 1, 0, 2]), (52, [0, 1, 0, 2]), (69, [1, 2]), (87, [2]), (62, [0, 1, 2]), (79, [0, 1, 0, 2]), (42, [1, 2]),
  (98, [0, 1]), (31, [0, 1, 2]), (95, [0, 1]), (63, [0, 2]), (96, [0, 1]), (92, [0, 1]), (100, [0, 1]), (25, [1, 2]), (93, [0, 1]), (97, [0, 1]), (74, [0, 2]), (83, [1, 2]),
  (46, [0, 1, 2]), (99, [0, 1]), (90, [0, 1]), (57, [1, 2]), (73, [0, 1, 2]), (98, [1, 0, 2]), (91, [0, 1]), (85, [1, 0, 2]), (89, [0, 1]), (94, [0, 1]), (13, [0, 1, 2]), (7, [1, 2]),
  (19, [0, 1, 0, 2]), (36, [0, 1, 0, 2]), (51, [0, 1, 0, 2]), (66, [1, 2]), (88, [2]), (67, [0, 1, 2]), (78, [0, 1, 0, 2]), (35, [1, 2]), (100, [2]), (36, [0, 1, 2]), (94, [0, 1, 0, 2]), (66, [1, 0, 2]),
  (104, [0, 1, 0, 2]), (107, [1, 2]), (109, [1, 0]), (17, [1, 2]), (109, [1]), (93, [1, 2]), (88, [0, 2]), (77, [1, 2]), (51, [0, 1, 2]), (103, [1, 2]), (100, [0, 2]), (50, [1, 2]),
  (78, [0, 1, 2]), (93, [1, 0, 2]), (104, [0, 1, 2]), (77, [1, 0, 2]), (94, [0, 1, 2]), (108, [1]), (19, [0, 1, 2]), (110, [0, 2]), (18, [0, 1]), (12, [0, 1]), (23, [0]), (14, [0]),
  (21, [0]), (10, [0, 1]), (22, [0, 1]), (12, [0]), (25, [0]), (8, [0]), (20, [0, 1]), (10, [0]), (24, [0, 1]), (16, [0]), (19, [0]), (18, [0]),
  (17, [0]), (25, [0, 1]), (11, [0]), (21, [0, 1]), (9, [0]), (24, [0]), (13, [0]), (23, [0, 1]), (11, [0, 1]), (20, [0]), (15, [0]), (22, [0]),
  (13, [0, 1]), (19, [0, 1]), (111, [0])
]

private def mul45Q12Table : Array (Bool × Bool × ℕ × List (Fin 3)) := #[
  (false, false, 39, []), (false, false, 39, []), (false, true, 24, []), (false, true, 24, []), (false, true, 0, []), (false, true, 0, []), (false, true, 0, [0, 1, 0]), (false, true, 0, [0, 1, 0]),
  (false, true, 1, []), (false, true, 1, []), (false, true, 1, [0, 1, 0]), (false, true, 1, [0, 1, 0]), (false, true, 35, []), (false, true, 35, []), (true, false, 30, []), (true, true, 30, []),
  (false, true, 12, []), (false, true, 12, []), (false, true, 2, []), (false, true, 2, []), (true, true, 18, [0]), (true, false, 18, [0]), (false, true, 33, []), (false, true, 33, []),
  (true, false, 18, [1]), (true, true, 18, [1]), (false, true, 33, [0, 1, 0]), (false, true, 33, [0, 1, 0]), (false, true, 2, [0, 1, 0]), (false, true, 2, [0, 1, 0]), (false, true, 12, [0, 1, 0]), (false, true, 12, [0, 1, 0]),
  (false, true, 39, []), (false, true, 39, []), (false, false, 24, []), (false, false, 24, []), (false, false, 0, []), (false, false, 0, []), (false, false, 0, [0, 1, 0]), (false, false, 0, [0, 1, 0]),
  (false, false, 1, []), (false, false, 1, []), (false, false, 1, [0, 1, 0]), (false, false, 1, [0, 1, 0]), (false, false, 35, []), (false, false, 35, []), (true, false, 30, []), (true, true, 30, []),
  (false, false, 12, []), (false, false, 12, []), (false, false, 2, []), (false, false, 2, []), (true, true, 18, [0]), (true, false, 18, [0]), (false, false, 33, []), (false, false, 33, []),
  (true, false, 18, [1]), (true, true, 18, [1]), (false, false, 33, [0, 1, 0]), (false, false, 33, [0, 1, 0]), (false, false, 2, [0, 1, 0]), (false, false, 2, [0, 1, 0]), (false, false, 12, [0, 1, 0]), (false, false, 12, [0, 1, 0]),
  (false, true, 18, []), (false, true, 18, []), (false, false, 31, []), (false, false, 31, []), (false, false, 13, []), (false, false, 13, []), (false, false, 13, [0, 1, 0]), (false, false, 13, [0, 1, 0]),
  (false, false, 3, []), (false, false, 3, []), (false, false, 3, [0, 1, 0]), (false, false, 3, [0, 1, 0]), (false, true, 19, []), (false, true, 19, []), (false, false, 16, []), (false, false, 16, []),
  (false, false, 21, []), (false, false, 21, []), (false, false, 4, []), (false, false, 4, []), (false, false, 17, []), (false, false, 17, []), (false, false, 5, []), (false, false, 5, []),
  (false, false, 17, [0, 1, 0]), (false, false, 17, [0, 1, 0]), (false, false, 5, [0, 1, 0]), (false, false, 5, [0, 1, 0]), (false, false, 4, [0, 1, 0]), (false, false, 4, [0, 1, 0]), (false, false, 21, [0, 1, 0]), (false, false, 21, [0, 1, 0]),
  (false, false, 18, []), (false, false, 18, []), (false, true, 31, []), (false, true, 31, []), (false, false, 25, []), (false, false, 25, []), (false, false, 25, [0, 1, 0]), (false, false, 25, [0, 1, 0]),
  (false, false, 26, []), (false, false, 26, []), (false, false, 26, [0, 1, 0]), (false, false, 26, [0, 1, 0]), (false, false, 19, []), (false, false, 19, []), (false, true, 16, []), (false, true, 16, []),
  (false, true, 21, []), (false, true, 21, []), (false, false, 15, []), (false, false, 15, []), (false, true, 17, []), (false, true, 17, []), (false, true, 5, []), (false, true, 5, []),
  (false, true, 17, [0, 1, 0]), (false, true, 17, [0, 1, 0]), (false, true, 5, [0, 1, 0]), (false, true, 5, [0, 1, 0]), (false, false, 15, [0, 1, 0]), (false, false, 15, [0, 1, 0]), (false, true, 21, [0, 1, 0]), (false, true, 21, [0, 1, 0]),
  (true, true, 0, []), (true, false, 0, []), (false, true, 22, []), (false, true, 22, []), (false, true, 27, []), (false, true, 27, []), (false, false, 14, []), (false, false, 14, []),
  (true, false, 3, [1]), (true, true, 3, [1]), (false, false, 6, []), (false, false, 6, []), (false, false, 38, []), (false, false, 38, []), (false, false, 7, []), (false, false, 7, []),
  (true, false, 1, [1]), (true, true, 1, [1]), (false, true, 8, []), (false, true, 8, []), (false, false, 6, [1]), (false, false, 6, [1]), (false, false, 34, []), (false, false, 34, []),
  (false, false, 14, [1]), (false, false, 14, [1]), (false, false, 34, [1]), (false, false, 34, [1]), (false, false, 7, [1]), (false, false, 7, [1]), (false, true, 23, []), (false, true, 23, []),
  (true, true, 0, []), (true, false, 0, []), (false, false, 22, []), (false, false, 22, []), (false, false, 27, []), (false, false, 27, []), (false, true, 14, []), (false, true, 14, []),
  (true, false, 3, [1]), (true, true, 3, [1]), (false, true, 6, []), (false, true, 6, []), (false, true, 38, []), (false, true, 38, []), (false, false, 28, []), (false, false, 28, []),
  (true, false, 1, [1]), (true, true, 1, [1]), (false, false, 8, []), (false, false, 8, []), (false, true, 6, [1]), (false, true, 6, [1]), (false, false, 9, []), (false, false, 9, []),
  (false, true, 14, [1]), (false, true, 14, [1]), (false, false, 10, []), (false, false, 10, []), (false, false, 29, []), (false, false, 29, []), (false, false, 23, []), (false, false, 23, []),
  (true, true, 0, [0, 1, 0]), (true, false, 0, [0, 1, 0]), (false, true, 22, [0, 1, 0]), (false, true, 22, [0, 1, 0]), (false, false, 14, [0, 1, 0]), (false, false, 14, [0, 1, 0]), (false, true, 27, [0, 1, 0]), (false, true, 27, [0, 1, 0]),
  (false, false, 6, [0, 1, 0]), (false, false, 6, [0, 1, 0]), (true, false, 3, [0, 1]), (true, true, 3, [0, 1]), (false, false, 38, [0, 1]), (false, false, 38, [0, 1]), (false, false, 7, [0, 1, 0]), (false, false, 7, [0, 1, 0]),
  (false, true, 23, [0, 1, 0]), (false, true, 23, [0, 1, 0]), (false, false, 7, [0, 1]), (false, false, 7, [0, 1]), (false, false, 14, [0, 1]), (false, false, 14, [0, 1]), (false, false, 34, [0, 1]), (false, false, 34, [0, 1]),
  (false, false, 6, [0, 1]), (false, false, 6, [0, 1]), (false, false, 34, [0, 1, 0]), (false, false, 34, [0, 1, 0]), (false, true, 8, [0, 1, 0]), (false, true, 8, [0, 1, 0]), (true, true, 1, [0, 1]), (true, false, 1, [0, 1]),
  (true, true, 0, [0, 1, 0]), (true, false, 0, [0, 1, 0]), (false, false, 22, [0, 1, 0]), (false, false, 22, [0, 1, 0]), (false, true, 14, [0, 1, 0]), (false, true, 14, [0, 1, 0]), (false, false, 27, [0, 1, 0]), (false, false, 27, [0, 1, 0]),
  (false, true, 6, [0, 1, 0]), (false, true, 6, [0, 1, 0]), (true, false, 3, [0, 1]), (true, true, 3, [0, 1]), (false, true, 38, [0, 1]), (false, true, 38, [0, 1]), (false, false, 28, [0, 1, 0]), (false, false, 28, [0, 1, 0]),
  (false, false, 23, [0, 1, 0]), (false, false, 23, [0, 1, 0]), (false, false, 29, [0, 1, 0]), (false, false, 29, [0, 1, 0]), (false, true, 14, [0, 1]), (false, true, 14, [0, 1]), (false, false, 10, [0, 1, 0]), (false, false, 10, [0, 1, 0]),
  (false, true, 6, [0, 1]), (false, true, 6, [0, 1]), (false, false, 9, [0, 1, 0]), (false, false, 9, [0, 1, 0]), (false, false, 8, [0, 1, 0]), (false, false, 8, [0, 1, 0]), (true, true, 1, [0, 1]), (true, false, 1, [0, 1]),
  (true, true, 1, []), (true, false, 1, []), (false, false, 21, [1]), (false, false, 21, [1]), (false, false, 3, [1]), (false, false, 3, [1]), (false, false, 17, [1, 0]), (false, false, 17, [1, 0]),
  (false, false, 13, [1]), (false, false, 13, [1]), (false, false, 17, [1]), (false, false, 17, [1]), (true, false, 14, [1, 0]), (true, true, 14, [1, 0]), (false, false, 4, [1, 0]), (false, false, 4, [1, 0]),
  (false, false, 31, [1]), (false, false, 31, [1]), (false, false, 4, [1]), (false, false, 4, [1]), (false, false, 3, [1, 0]), (false, false, 3, [1, 0]), (false, false, 5, [1, 0]), (false, false, 5, [1, 0]),
  (false, false, 13, [1, 0]), (false, false, 13, [1, 0]), (false, false, 5, [1]), (false, false, 5, [1]), (false, false, 16, [1]), (false, false, 16, [1]), (false, false, 21, [1, 0]), (false, false, 21, [1, 0]),
  (true, true, 1, []), (true, false, 1, []), (false, true, 21, [1]), (false, true, 21, [1]), (false, true, 3, [1]), (false, true, 3, [1]), (false, true, 17, [1, 0]), (false, true, 17, [1, 0]),
  (false, true, 13, [1]), (false, true, 13, [1]), (false, true, 17, [1]), (false, true, 17, [1]), (true, false, 14, [1, 0]), (true, true, 14, [1, 0]), (false, true, 4, [1, 0]), (false, true, 4, [1, 0]),
  (false, true, 31, [1]), (false, true, 31, [1]), (false, true, 4, [1]), (false, true, 4, [1]), (false, true, 3, [1, 0]), (false, true, 3, [1, 0]), (false, false, 36, []), (false, false, 36, []),
  (false, true, 13, [1, 0]), (false, true, 13, [1, 0]), (false, false, 37, []), (false, false, 37, []), (false, true, 16, [1]), (false, true, 16, [1]), (false, true, 21, [1, 0]), (false, true, 21, [1, 0]),
  (true, true, 1, [0, 1, 0]), (true, false, 1, [0, 1, 0]), (false, false, 21, [0, 1]), (false, false, 21, [0, 1]), (false, false, 17, [0]), (false, false, 17, [0]), (false, false, 3, [0, 1]), (false, false, 3, [0, 1]),
  (false, false, 17, [0, 1]), (false, false, 17, [0, 1]), (false, false, 13, [0, 1]), (false, false, 13, [0, 1]), (true, false, 14, [0]), (true, true, 14, [0]), (false, false, 4, [0]), (false, false, 4, [0]),
  (false, false, 21, [0]), (false, false, 21, [0]), (false, false, 16, [0]), (false, false, 16, [0]), (false, false, 13, [0]), (false, false, 13, [0]), (false, false, 5, [0, 1]), (false, false, 5, [0, 1]),
  (false, false, 3, [0]), (false, false, 3, [0]), (false, false, 5, [0]), (false, false, 5, [0]), (false, false, 4, [0, 1]), (false, false, 4, [0, 1]), (false, false, 31, [0]), (false, false, 31, [0]),
  (true, true, 1, [0, 1, 0]), (true, false, 1, [0, 1, 0]), (false, true, 21, [0, 1]), (false, true, 21, [0, 1]), (false, true, 17, [0]), (false, true, 17, [0]), (false, true, 3, [0, 1]), (false, true, 3, [0, 1]),
  (false, true, 17, [0, 1]), (false, true, 17, [0, 1]), (false, true, 13, [0, 1]), (false, true, 13, [0, 1]), (true, false, 14, [0]), (true, true, 14, [0]), (false, true, 4, [0]), (false, true, 4, [0]),
  (false, true, 21, [0]), (false, true, 21, [0]), (false, true, 16, [0]), (false, true, 16, [0]), (false, true, 13, [0]), (false, true, 13, [0]), (false, false, 37, [0, 1, 0]), (false, false, 37, [0, 1, 0]),
  (false, true, 3, [0]), (false, true, 3, [0]), (false, false, 36, [0, 1, 0]), (false, false, 36, [0, 1, 0]), (false, true, 4, [0, 1]), (false, true, 4, [0, 1]), (false, true, 31, [0]), (false, true, 31, [0]),
  (true, true, 35, []), (true, false, 35, []), (true, true, 19, []), (true, false, 19, []), (false, false, 6, [1, 0]), (false, false, 6, [1, 0]), (false, false, 6, [0]), (false, false, 6, [0]),
  (false, false, 14, [1, 0]), (false, false, 14, [1, 0]), (false, false, 14, [0]), (false, false, 14, [0]), (false, false, 38, [0]), (false, false, 38, [0]), (true, true, 20, []), (true, false, 20, []),
  (true, false, 35, [1]), (true, false, 20, [0]), (false, false, 7, [0]), (false, false, 7, [0]), (true, true, 19, [0]), (true, false, 19, [0]), (false, false, 34, [1, 0]), (false, false, 34, [1, 0]),
  (true, false, 19, [1]), (true, true, 19, [1]), (false, false, 34, [0]), (false, false, 34, [0]), (false, false, 7, [1, 0]), (false, false, 7, [1, 0]), (true, false, 20, [1]), (true, false, 35, [0]),
  (true, true, 35, []), (true, false, 35, []), (true, true, 19, []), (true, false, 19, []), (false, true, 6, [1, 0]), (false, true, 6, [1, 0]), (false, true, 6, [0]), (false, true, 6, [0]),
  (false, true, 14, [1, 0]), (false, true, 14, [1, 0]), (false, true, 14, [0]), (false, true, 14, [0]), (false, true, 38, [0]), (false, true, 38, [0]), (true, true, 20, []), (true, false, 20, []),
  (true, false, 35, [1]), (true, false, 20, [0]), (false, true, 7, [0]), (false, true, 7, [0]), (true, true, 19, [0]), (true, false, 19, [0]), (false, true, 34, [1, 0]), (false, true, 34, [1, 0]),
  (true, false, 19, [1]), (true, true, 19, [1]), (false, true, 34, [0]), (false, true, 34, [0]), (false, true, 7, [1, 0]), (false, true, 7, [1, 0]), (true, false, 20, [1]), (true, false, 35, [0]),
  (false, false, 30, []), (false, false, 30, []), (true, false, 16, []), (true, true, 16, []), (true, false, 7, []), (true, false, 28, []), (true, false, 7, [0, 1, 0]), (true, false, 28, [0, 1, 0]),
  (true, false, 4, [1, 0]), (true, true, 4, [1, 0]), (true, false, 4, [0]), (true, true, 4, [0]), (false, true, 20, []), (false, true, 20, []), (false, false, 32, []), (false, false, 32, []),
  (true, false, 2, [1, 0]), (true, true, 2, [1, 0]), (false, false, 32, [0]), (false, false, 32, [0]), (true, false, 29, [1]), (true, false, 15, [0]), (false, true, 11, []), (false, true, 11, []),
  (true, false, 15, [1, 0]), (true, false, 29, [0, 1]), (false, true, 11, [0, 1, 0]), (false, true, 11, [0, 1, 0]), (false, false, 32, [1]), (false, false, 32, [1]), (true, true, 2, [0]), (true, false, 2, [0]),
  (false, true, 30, []), (false, true, 30, []), (true, false, 16, []), (true, true, 16, []), (true, false, 7, []), (true, false, 28, []), (true, false, 7, [0, 1, 0]), (true, false, 28, [0, 1, 0]),
  (true, false, 4, [1, 0]), (true, true, 4, [1, 0]), (true, false, 4, [0]), (true, true, 4, [0]), (false, false, 20, []), (false, false, 20, []), (false, true, 32, []), (false, true, 32, []),
  (true, false, 2, [1, 0]), (true, true, 2, [1, 0]), (false, true, 32, [0]), (false, true, 32, [0]), (true, false, 29, [1]), (true, false, 15, [0]), (false, false, 11, []), (false, false, 11, []),
  (true, false, 15, [1, 0]), (true, false, 29, [0, 1]), (false, false, 11, [0, 1, 0]), (false, false, 11, [0, 1, 0]), (false, true, 32, [1]), (false, true, 32, [1]), (true, true, 2, [0]), (true, false, 2, [0]),
  (true, true, 12, []), (true, false, 12, []), (false, false, 12, [1]), (false, false, 12, [1]), (false, false, 1, [1]), (false, false, 1, [1]), (true, true, 23, [0, 1, 0]), (true, false, 23, [0, 1, 0]),
  (false, false, 0, [1]), (false, false, 0, [1]), (true, false, 21, [0]), (true, true, 21, [0]), (false, false, 35, [1]), (false, false, 35, [1]), (false, false, 2, [1, 0]), (false, false, 2, [1, 0]),
  (false, false, 24, [1]), (false, false, 24, [1]), (false, false, 2, [1]), (false, false, 2, [1]), (false, false, 1, [1, 0]), (false, false, 1, [1, 0]), (false, false, 33, [1, 0]), (false, false, 33, [1, 0]),
  (false, false, 0, [1, 0]), (false, false, 0, [1, 0]), (false, false, 33, [1]), (false, false, 33, [1]), (true, false, 22, [1, 0]), (true, true, 22, [1, 0]), (false, false, 12, [1, 0]), (false, false, 12, [1, 0]),
  (true, true, 12, []), (true, false, 12, []), (false, true, 12, [1]), (false, true, 12, [1]), (false, true, 1, [1]), (false, true, 1, [1]), (true, true, 23, [0, 1, 0]), (true, false, 23, [0, 1, 0]),
  (false, true, 0, [1]), (false, true, 0, [1]), (true, false, 21, [0]), (true, true, 21, [0]), (false, false, 20, [0]), (false, false, 20, [0]), (false, true, 2, [1, 0]), (false, true, 2, [1, 0]),
  (false, true, 24, [1]), (false, true, 24, [1]), (false, true, 2, [1]), (false, true, 2, [1]), (false, true, 1, [1, 0]), (false, true, 1, [1, 0]), (false, false, 11, [0, 1]), (false, false, 11, [0, 1]),
  (false, true, 0, [1, 0]), (false, true, 0, [1, 0]), (false, false, 11, [0]), (false, false, 11, [0]), (true, false, 22, [1, 0]), (true, true, 22, [1, 0]), (false, true, 12, [1, 0]), (false, true, 12, [1, 0]),
  (true, true, 2, []), (true, false, 2, []), (false, true, 23, [0]), (false, true, 23, [0]), (true, true, 8, []), (true, false, 8, []), (true, false, 7, [0, 1]), (true, false, 29, [0, 1, 0]),
  (true, false, 4, [1]), (true, true, 4, [1]), (true, false, 16, [0]), (true, true, 16, [0]), (true, false, 7, [0]), (true, true, 7, [0]), (false, true, 8, [0]), (false, true, 8, [0]),
  (true, false, 2, [1]), (true, true, 2, [1]), (false, true, 28, [0]), (false, true, 28, [0]), (false, true, 27, [0]), (false, true, 27, [0]), (false, false, 37, [1]), (false, false, 37, [1]),
  (true, false, 15, [1]), (true, false, 28, [0, 1]), (false, false, 36, [1]), (false, false, 36, [1]), (false, true, 29, [0]), (false, true, 29, [0]), (false, true, 22, [0]), (false, true, 22, [0]),
  (true, true, 2, []), (true, false, 2, []), (false, false, 23, [0]), (false, false, 23, [0]), (true, true, 8, []), (true, false, 8, []), (true, false, 7, [0, 1]), (true, false, 29, [0, 1, 0]),
  (true, false, 4, [1]), (true, true, 4, [1]), (true, false, 16, [0]), (true, true, 16, [0]), (true, false, 7, [0]), (true, true, 7, [0]), (false, false, 8, [0]), (false, false, 8, [0]),
  (true, false, 2, [1]), (true, true, 2, [1]), (false, false, 28, [0]), (false, false, 28, [0]), (false, false, 27, [0]), (false, false, 27, [0]), (false, false, 10, [0]), (false, false, 10, [0]),
  (true, false, 15, [1]), (true, false, 28, [0, 1]), (false, false, 9, [0]), (false, false, 9, [0]), (false, false, 29, [0]), (false, false, 29, [0]), (false, false, 22, [0]), (false, false, 22, [0]),
  (false, true, 18, [0]), (false, true, 18, [0]), (true, false, 17, []), (true, true, 17, []), (true, false, 6, [1]), (true, true, 6, [1]), (false, true, 26, [0, 1]), (false, true, 26, [0, 1]),
  (false, false, 27, [1]), (false, false, 27, [1]), (false, true, 25, [0, 1]), (false, true, 25, [0, 1]), (false, true, 19, [0]), (false, true, 19, [0]), (false, false, 29, [1]), (false, false, 29, [1]),
  (false, false, 22, [1]), (false, false, 22, [1]), (false, false, 8, [1]), (false, false, 8, [1]), (false, true, 25, [0]), (false, true, 25, [0]), (false, false, 10, [1]), (false, false, 10, [1]),
  (false, true, 26, [0]), (false, true, 26, [0]), (false, false, 9, [1]), (false, false, 9, [1]), (false, false, 28, [1]), (false, false, 28, [1]), (false, false, 23, [1]), (false, false, 23, [1]),
  (false, false, 18, [0]), (false, false, 18, [0]), (true, false, 17, []), (true, true, 17, []), (true, false, 6, [1]), (true, true, 6, [1]), (false, false, 26, [0, 1]), (false, false, 26, [0, 1]),
  (false, true, 27, [1]), (false, true, 27, [1]), (false, false, 25, [0, 1]), (false, false, 25, [0, 1]), (false, false, 19, [0]), (false, false, 19, [0]), (false, false, 15, [0]), (false, false, 15, [0]),
  (false, true, 22, [1]), (false, true, 22, [1]), (false, true, 8, [1]), (false, true, 8, [1]), (false, false, 25, [0]), (false, false, 25, [0]), (false, true, 10, [1]), (false, true, 10, [1]),
  (false, false, 26, [0]), (false, false, 26, [0]), (false, true, 9, [1]), (false, true, 9, [1]), (false, false, 15, [0, 1]), (false, false, 15, [0, 1]), (false, true, 23, [1]), (false, true, 23, [1]),
  (true, true, 33, []), (true, false, 33, []), (true, false, 5, []), (true, true, 5, []), (true, false, 34, []), (true, false, 9, []), (true, false, 34, [0, 1]), (true, false, 10, [0, 1, 0]),
  (true, false, 5, [1, 0]), (true, false, 36, []), (true, false, 5, [0, 1]), (true, false, 37, [0, 1, 0]), (true, false, 34, [1, 0]), (true, true, 34, [1, 0]), (true, true, 11, []), (true, false, 11, []),
  (true, false, 33, [1, 0]), (true, false, 11, [0, 1]), (true, false, 37, [1]), (true, false, 10, [0]), (true, false, 10, [1]), (true, true, 10, [1]), (false, true, 37, [0]), (false, true, 37, [0]),
  (true, true, 9, [0, 1]), (true, false, 9, [0, 1]), (false, true, 36, [0]), (false, true, 36, [0]), (true, false, 9, [1, 0]), (true, false, 36, [0, 1]), (true, false, 11, [1, 0]), (true, false, 33, [0, 1]),
  (true, true, 33, []), (true, false, 33, []), (true, false, 5, []), (true, true, 5, []), (true, false, 34, []), (true, false, 9, []), (true, false, 34, [0, 1]), (true, false, 10, [0, 1, 0]),
  (true, false, 5, [1, 0]), (true, false, 36, []), (true, false, 5, [0, 1]), (true, false, 37, [0, 1, 0]), (true, false, 34, [1, 0]), (true, true, 34, [1, 0]), (true, true, 11, []), (true, false, 11, []),
  (true, false, 33, [1, 0]), (true, false, 11, [0, 1]), (true, false, 37, [1]), (true, false, 10, [0]), (true, false, 10, [1]), (true, true, 10, [1]), (false, false, 37, [0]), (false, false, 37, [0]),
  (true, true, 9, [0, 1]), (true, false, 9, [0, 1]), (false, false, 36, [0]), (false, false, 36, [0]), (true, false, 9, [1, 0]), (true, false, 36, [0, 1]), (true, false, 11, [1, 0]), (true, false, 33, [0, 1]),
  (false, false, 18, [1]), (false, false, 18, [1]), (true, false, 17, [0, 1, 0]), (true, true, 17, [0, 1, 0]), (false, false, 26, [1]), (false, false, 26, [1]), (true, false, 6, [0, 1]), (true, true, 6, [0, 1]),
  (false, false, 25, [1]), (false, false, 25, [1]), (false, true, 27, [0, 1]), (false, true, 27, [0, 1]), (false, false, 19, [1]), (false, false, 19, [1]), (false, false, 15, [1, 0]), (false, false, 15, [1, 0]),
  (false, true, 23, [0, 1]), (false, true, 23, [0, 1]), (false, false, 15, [1]), (false, false, 15, [1]), (false, false, 26, [1, 0]), (false, false, 26, [1, 0]), (false, true, 9, [0, 1]), (false, true, 9, [0, 1]),
  (false, false, 25, [1, 0]), (false, false, 25, [1, 0]), (false, true, 10, [0, 1]), (false, true, 10, [0, 1]), (false, true, 8, [0, 1]), (false, true, 8, [0, 1]), (false, true, 22, [0, 1]), (false, true, 22, [0, 1]),
  (false, true, 18, [1]), (false, true, 18, [1]), (true, false, 17, [0, 1, 0]), (true, true, 17, [0, 1, 0]), (false, true, 26, [1]), (false, true, 26, [1]), (true, false, 6, [0, 1]), (true, true, 6, [0, 1]),
  (false, true, 25, [1]), (false, true, 25, [1]), (false, false, 27, [0, 1]), (false, false, 27, [0, 1]), (false, true, 19, [1]), (false, true, 19, [1]), (false, false, 29, [0, 1]), (false, false, 29, [0, 1]),
  (false, false, 23, [0, 1]), (false, false, 23, [0, 1]), (false, false, 28, [0, 1]), (false, false, 28, [0, 1]), (false, true, 26, [1, 0]), (false, true, 26, [1, 0]), (false, false, 9, [0, 1]), (false, false, 9, [0, 1]),
  (false, true, 25, [1, 0]), (false, true, 25, [1, 0]), (false, false, 10, [0, 1]), (false, false, 10, [0, 1]), (false, false, 8, [0, 1]), (false, false, 8, [0, 1]), (false, false, 22, [0, 1]), (false, false, 22, [0, 1]),
  (true, true, 33, [0, 1, 0]), (true, false, 33, [0, 1, 0]), (true, false, 5, [0, 1, 0]), (true, true, 5, [0, 1, 0]), (true, false, 34, [1]), (true, false, 10, []), (true, false, 34, [0, 1, 0]), (true, false, 9, [0, 1, 0]),
  (true, false, 5, [1]), (true, false, 37, []), (true, false, 5, [0]), (true, false, 36, [0, 1, 0]), (true, false, 34, [0]), (true, true, 34, [0]), (true, true, 11, [0, 1, 0]), (true, false, 11, [0, 1, 0]),
  (true, false, 33, [1]), (true, false, 11, [0]), (true, false, 36, [1]), (true, false, 9, [0]), (true, false, 9, [1]), (true, true, 9, [1]), (false, false, 36, [1, 0]), (false, false, 36, [1, 0]),
  (true, true, 10, [0, 1]), (true, false, 10, [0, 1]), (false, false, 37, [1, 0]), (false, false, 37, [1, 0]), (true, false, 10, [1, 0]), (true, false, 37, [0, 1]), (true, false, 11, [1]), (true, false, 33, [0]),
  (true, true, 33, [0, 1, 0]), (true, false, 33, [0, 1, 0]), (true, false, 5, [0, 1, 0]), (true, true, 5, [0, 1, 0]), (true, false, 34, [1]), (true, false, 10, []), (true, false, 34, [0, 1, 0]), (true, false, 9, [0, 1, 0]),
  (true, false, 5, [1]), (true, false, 37, []), (true, false, 5, [0]), (true, false, 36, [0, 1, 0]), (true, false, 34, [0]), (true, true, 34, [0]), (true, true, 11, [0, 1, 0]), (true, false, 11, [0, 1, 0]),
  (true, false, 33, [1]), (true, false, 11, [0]), (true, false, 36, [1]), (true, false, 9, [0]), (true, false, 9, [1]), (true, true, 9, [1]), (false, true, 36, [1, 0]), (false, true, 36, [1, 0]),
  (true, true, 10, [0, 1]), (true, false, 10, [0, 1]), (false, true, 37, [1, 0]), (false, true, 37, [1, 0]), (true, false, 10, [1, 0]), (true, false, 37, [0, 1]), (true, false, 11, [1]), (true, false, 33, [0]),
  (true, true, 2, [0, 1, 0]), (true, false, 2, [0, 1, 0]), (false, false, 23, [1, 0]), (false, false, 23, [1, 0]), (true, false, 7, [1]), (true, false, 29, []), (true, true, 8, [0, 1, 0]), (true, false, 8, [0, 1, 0]),
  (true, false, 16, [1]), (true, true, 16, [1]), (true, false, 4, [0, 1]), (true, true, 4, [0, 1]), (true, false, 7, [1, 0]), (true, true, 7, [1, 0]), (false, false, 8, [1, 0]), (false, false, 8, [1, 0]),
  (false, false, 22, [1, 0]), (false, false, 22, [1, 0]), (false, false, 29, [1, 0]), (false, false, 29, [1, 0]), (true, false, 28, [1]), (true, false, 15, [0, 1]), (false, false, 9, [1, 0]), (false, false, 9, [1, 0]),
  (false, false, 27, [1, 0]), (false, false, 27, [1, 0]), (false, false, 10, [1, 0]), (false, false, 10, [1, 0]), (false, false, 28, [1, 0]), (false, false, 28, [1, 0]), (true, true, 2, [0, 1]), (true, false, 2, [0, 1]),
  (true, true, 2, [0, 1, 0]), (true, false, 2, [0, 1, 0]), (false, true, 23, [1, 0]), (false, true, 23, [1, 0]), (true, false, 7, [1]), (true, false, 29, []), (true, true, 8, [0, 1, 0]), (true, false, 8, [0, 1, 0]),
  (true, false, 16, [1]), (true, true, 16, [1]), (true, false, 4, [0, 1]), (true, true, 4, [0, 1]), (true, false, 7, [1, 0]), (true, true, 7, [1, 0]), (false, true, 8, [1, 0]), (false, true, 8, [1, 0]),
  (false, true, 22, [1, 0]), (false, true, 22, [1, 0]), (false, true, 29, [1, 0]), (false, true, 29, [1, 0]), (true, false, 28, [1]), (true, false, 15, [0, 1]), (false, false, 36, [0, 1]), (false, false, 36, [0, 1]),
  (false, true, 27, [1, 0]), (false, true, 27, [1, 0]), (false, false, 37, [0, 1]), (false, false, 37, [0, 1]), (false, true, 28, [1, 0]), (false, true, 28, [1, 0]), (true, true, 2, [0, 1]), (true, false, 2, [0, 1]),
  (true, true, 12, [0, 1, 0]), (true, false, 12, [0, 1, 0]), (false, true, 12, [0, 1]), (false, true, 12, [0, 1]), (true, true, 23, []), (true, false, 23, []), (false, true, 1, [0, 1]), (false, true, 1, [0, 1]),
  (true, false, 21, [1, 0]), (true, true, 21, [1, 0]), (false, true, 0, [0, 1]), (false, true, 0, [0, 1]), (false, false, 20, [1]), (false, false, 20, [1]), (false, true, 2, [0]), (false, true, 2, [0]),
  (false, true, 12, [0]), (false, true, 12, [0]), (true, true, 22, [0]), (true, false, 22, [0]), (false, true, 0, [0]), (false, true, 0, [0]), (false, false, 11, [1, 0]), (false, false, 11, [1, 0]),
  (false, true, 1, [0]), (false, true, 1, [0]), (false, false, 11, [1]), (false, false, 11, [1]), (false, true, 2, [0, 1]), (false, true, 2, [0, 1]), (false, true, 24, [0]), (false, true, 24, [0]),
  (true, true, 12, [0, 1, 0]), (true, false, 12, [0, 1, 0]), (false, false, 12, [0, 1]), (false, false, 12, [0, 1]), (true, true, 23, []), (true, false, 23, []), (false, false, 1, [0, 1]), (false, false, 1, [0, 1]),
  (true, false, 21, [1, 0]), (true, true, 21, [1, 0]), (false, false, 0, [0, 1]), (false, false, 0, [0, 1]), (false, false, 35, [0]), (false, false, 35, [0]), (false, false, 2, [0]), (false, false, 2, [0]),
  (false, false, 12, [0]), (false, false, 12, [0]), (true, true, 22, [0]), (true, false, 22, [0]), (false, false, 0, [0]), (false, false, 0, [0]), (false, false, 33, [0, 1]), (false, false, 33, [0, 1]),
  (false, false, 1, [0]), (false, false, 1, [0]), (false, false, 33, [0]), (false, false, 33, [0]), (false, false, 2, [0, 1]), (false, false, 2, [0, 1]), (false, false, 24, [0]), (false, false, 24, [0])
]

private def mul44Q3Table : Array (Bool × Bool × Bool × ℕ × List (Fin 3)) := #[
  (false, false, false, 10, []), (false, false, false, 10, []), (false, true, true, 0, []), (false, true, true, 0, []), (false, true, true, 9, []), (false, true, true, 9, []), (true, true, true, 0, [1, 0]), (true, false, true, 0, [1, 0]),
  (false, true, false, 8, []), (false, true, false, 8, []), (false, true, false, 8, [0, 1, 0]), (false, true, false, 8, [0, 1, 0]), (false, true, true, 0, [0, 1, 0]), (false, true, true, 0, [0, 1, 0]), (false, true, true, 2, [0, 1, 0]), (false, true, true, 2, [0, 1, 0]),
  (false, false, true, 10, []), (false, false, true, 10, []), (false, true, false, 0, []), (false, true, false, 0, []), (false, true, false, 9, []), (false, true, false, 9, []), (true, true, true, 0, [1, 0]), (true, false, true, 0, [1, 0]),
  (false, true, false, 9, [0, 1, 0]), (false, true, false, 9, [0, 1, 0]), (false, true, true, 8, [0, 1, 0]), (false, true, true, 8, [0, 1, 0]), (false, true, false, 0, [0, 1, 0]), (false, true, false, 0, [0, 1, 0]), (false, true, false, 2, [0, 1, 0]), (false, true, false, 2, [0, 1, 0]),
  (false, false, true, 2, []), (false, false, true, 2, []), (false, false, true, 0, []), (false, false, true, 0, []), (false, false, true, 9, []), (false, false, true, 9, []), (true, true, true, 0, [1, 0]), (true, false, true, 0, [1, 0]),
  (false, false, false, 8, []), (false, false, false, 8, []), (false, false, false, 8, [0, 1, 0]), (false, false, false, 8, [0, 1, 0]), (false, false, true, 0, [0, 1, 0]), (false, false, true, 0, [0, 1, 0]), (false, false, true, 2, [0, 1, 0]), (false, false, true, 2, [0, 1, 0]),
  (false, false, false, 2, []), (false, false, false, 2, []), (false, false, false, 0, []), (false, false, false, 0, []), (false, false, false, 9, []), (false, false, false, 9, []), (true, true, true, 0, [1, 0]), (true, false, true, 0, [1, 0]),
  (false, false, false, 9, [0, 1, 0]), (false, false, false, 9, [0, 1, 0]), (false, false, true, 8, [0, 1, 0]), (false, false, true, 8, [0, 1, 0]), (false, false, false, 0, [0, 1, 0]), (false, false, false, 0, [0, 1, 0]), (false, false, false, 2, [0, 1, 0]), (false, false, false, 2, [0, 1, 0]),
  (false, false, true, 8, [1, 2]), (false, false, true, 8, [1, 2]), (false, false, true, 4, []), (false, false, true, 4, []), (false, true, true, 3, [0, 2]), (false, true, true, 3, [0, 2]), (false, false, true, 5, []), (false, false, true, 5, []),
  (false, false, true, 3, [1, 0, 2]), (false, false, true, 3, [1, 0, 2]), (false, false, false, 3, []), (false, false, false, 3, []), (false, false, false, 6, []), (false, false, false, 6, []), (false, false, true, 9, [0, 2]), (false, false, true, 9, [0, 2]),
  (false, false, false, 8, [1, 2]), (false, false, false, 8, [1, 2]), (false, false, false, 4, []), (false, false, false, 4, []), (false, true, false, 3, [0, 2]), (false, true, false, 3, [0, 2]), (false, false, false, 5, []), (false, false, false, 5, []),
  (false, false, false, 3, [1, 0, 2]), (false, false, false, 3, [1, 0, 2]), (false, false, true, 3, []), (false, false, true, 3, []), (false, false, false, 7, []), (false, false, false, 7, []), (false, false, false, 9, [0, 2]), (false, false, false, 9, [0, 2]),
  (false, false, true, 9, [1, 0, 2]), (false, false, true, 9, [1, 0, 2]), (false, false, true, 7, [0, 1, 0]), (false, false, true, 7, [0, 1, 0]), (false, false, true, 3, [0, 2]), (false, false, true, 3, [0, 2]), (false, true, true, 5, []), (false, true, true, 5, []),
  (false, false, false, 3, [0, 1, 0]), (false, false, false, 3, [0, 1, 0]), (false, false, true, 5, [0, 1, 0]), (false, false, true, 5, [0, 1, 0]), (false, false, false, 6, [0, 1, 0]), (false, false, false, 6, [0, 1, 0]), (false, false, true, 8, [0, 1, 2]), (false, false, true, 8, [0, 1, 2]),
  (false, false, false, 9, [1, 0, 2]), (false, false, false, 9, [1, 0, 2]), (false, false, false, 7, [0, 1, 0]), (false, false, false, 7, [0, 1, 0]), (false, false, false, 3, [0, 2]), (false, false, false, 3, [0, 2]), (false, true, false, 5, []), (false, true, false, 5, []),
  (false, false, true, 3, [0, 1, 0]), (false, false, true, 3, [0, 1, 0]), (false, false, false, 5, [0, 1, 0]), (false, false, false, 5, [0, 1, 0]), (false, false, false, 4, [0, 1, 0]), (false, false, false, 4, [0, 1, 0]), (false, false, false, 8, [0, 1, 2]), (false, false, false, 8, [0, 1, 2]),
  (false, true, true, 9, [1, 2]), (false, true, true, 9, [1, 2]), (false, false, false, 8, [2]), (false, false, false, 8, [2]), (false, false, true, 3, [1]), (false, false, true, 3, [1]), (false, false, false, 3, [0, 1, 0, 2]), (false, false, false, 3, [0, 1, 0, 2]),
  (false, true, true, 3, [0, 1]), (false, true, true, 3, [0, 1]), (false, false, true, 5, [1]), (false, false, true, 5, [1]), (false, false, false, 6, [1]), (false, false, false, 6, [1]), (false, false, false, 7, [1]), (false, false, false, 7, [1]),
  (false, true, false, 9, [1, 2]), (false, true, false, 9, [1, 2]), (false, false, false, 4, [1]), (false, false, false, 4, [1]), (false, false, false, 3, [1]), (false, false, false, 3, [1]), (false, false, true, 3, [0, 1, 0, 2]), (false, false, true, 3, [0, 1, 0, 2]),
  (false, true, false, 3, [0, 1]), (false, true, false, 3, [0, 1]), (false, false, false, 5, [1]), (false, false, false, 5, [1]), (false, false, true, 6, [1]), (false, false, true, 6, [1]), (false, false, false, 9, [0, 1, 2]), (false, false, false, 9, [0, 1, 2]),
  (false, false, true, 9, [1, 2]), (false, false, true, 9, [1, 2]), (false, false, false, 8, [0, 1, 0, 2]), (false, false, false, 8, [0, 1, 0, 2]), (false, false, false, 3, [2]), (false, false, false, 3, [2]), (false, false, true, 5, [0, 1]), (false, false, true, 5, [0, 1]),
  (false, false, true, 3, [0, 1]), (false, false, true, 3, [0, 1]), (false, true, true, 5, [1]), (false, true, true, 5, [1]), (false, false, false, 6, [0, 1]), (false, false, false, 6, [0, 1]), (false, false, false, 7, [0, 1]), (false, false, false, 7, [0, 1]),
  (false, false, false, 9, [1, 2]), (false, false, false, 9, [1, 2]), (false, false, true, 8, [0, 1, 0, 2]), (false, false, true, 8, [0, 1, 0, 2]), (false, false, true, 3, [2]), (false, false, true, 3, [2]), (false, false, false, 5, [0, 1]), (false, false, false, 5, [0, 1]),
  (false, false, false, 3, [0, 1]), (false, false, false, 3, [0, 1]), (false, true, false, 5, [1]), (false, true, false, 5, [1]), (false, false, false, 4, [0, 1]), (false, false, false, 4, [0, 1]), (false, false, true, 7, [0, 1]), (false, false, true, 7, [0, 1]),
  (false, true, true, 0, [1, 0, 2]), (false, true, true, 0, [1, 0, 2]), (false, true, true, 1, []), (false, true, true, 1, []), (false, false, false, 6, [2]), (false, false, false, 6, [2]), (false, false, false, 6, [0, 1, 0, 2]), (false, false, false, 6, [0, 1, 0, 2]),
  (false, false, false, 6, [1, 2]), (false, false, false, 6, [1, 2]), (false, false, false, 6, [0, 1, 2]), (false, false, false, 6, [0, 1, 2]), (false, true, true, 1, [0, 1, 0]), (false, true, true, 1, [0, 1, 0]), (false, true, true, 0, [0, 2]), (false, true, true, 0, [0, 2]),
  (false, true, false, 0, [1, 0, 2]), (false, true, false, 0, [1, 0, 2]), (false, true, false, 1, []), (false, true, false, 1, []), (false, false, false, 6, [0, 2]), (false, false, false, 6, [0, 2]), (false, false, true, 6, [0, 1, 0, 2]), (false, false, true, 6, [0, 1, 0, 2]),
  (false, false, false, 6, [1, 0, 2]), (false, false, false, 6, [1, 0, 2]), (false, false, true, 6, [0, 1, 2]), (false, false, true, 6, [0, 1, 2]), (false, true, false, 1, [0, 1, 0]), (false, true, false, 1, [0, 1, 0]), (false, true, false, 0, [0, 2]), (false, true, false, 0, [0, 2]),
  (false, false, true, 0, [1, 0, 2]), (false, false, true, 0, [1, 0, 2]), (false, false, true, 1, []), (false, false, true, 1, []), (false, false, true, 4, [0, 2]), (false, false, true, 4, [0, 2]), (false, true, false, 6, [0, 1, 0, 2]), (false, true, false, 6, [0, 1, 0, 2]),
  (false, false, false, 7, [1, 2]), (false, false, false, 7, [1, 2]), (false, false, false, 7, [0, 1, 2]), (false, false, false, 7, [0, 1, 2]), (false, false, true, 1, [0, 1, 0]), (false, false, true, 1, [0, 1, 0]), (false, false, true, 0, [0, 2]), (false, false, true, 0, [0, 2]),
  (false, false, false, 0, [1, 0, 2]), (false, false, false, 0, [1, 0, 2]), (false, false, false, 1, []), (false, false, false, 1, []), (false, false, false, 4, [0, 2]), (false, false, false, 4, [0, 2]), (false, true, true, 6, [0, 1, 0, 2]), (false, true, true, 6, [0, 1, 0, 2]),
  (false, false, false, 4, [1, 0, 2]), (false, false, false, 4, [1, 0, 2]), (false, false, true, 7, [0, 1, 2]), (false, false, true, 7, [0, 1, 2]), (false, false, false, 1, [0, 1, 0]), (false, false, false, 1, [0, 1, 0]), (false, false, false, 0, [0, 2]), (false, false, false, 0, [0, 2]),
  (false, true, true, 0, [1, 2]), (false, true, true, 0, [1, 2]), (false, false, false, 2, [1]), (false, false, false, 2, [1]), (false, false, false, 8, [1]), (false, false, false, 8, [1]), (false, false, false, 9, [1, 0]), (false, false, false, 9, [1, 0]),
  (false, true, false, 4, [1, 2]), (false, true, false, 4, [1, 2]), (false, false, false, 9, [1]), (false, false, false, 9, [1]), (false, true, true, 1, [0, 1]), (false, true, true, 1, [0, 1]), (false, false, false, 0, [1, 0]), (false, false, false, 0, [1, 0]),
  (false, true, false, 0, [1, 2]), (false, true, false, 0, [1, 2]), (false, false, false, 0, [1]), (false, false, false, 0, [1]), (false, false, false, 8, [1, 0]), (false, false, false, 8, [1, 0]), (false, false, true, 9, [1, 0]), (false, false, true, 9, [1, 0]),
  (false, true, false, 7, [1, 0, 2]), (false, true, false, 7, [1, 0, 2]), (false, false, true, 9, [1]), (false, false, true, 9, [1]), (false, true, false, 1, [0, 1]), (false, true, false, 1, [0, 1]), (false, false, false, 2, [0, 2]), (false, false, false, 2, [0, 2]),
  (false, false, true, 0, [1, 2]), (false, false, true, 0, [1, 2]), (false, false, false, 0, [2]), (false, false, false, 0, [2]), (false, false, false, 4, [2]), (false, false, false, 4, [2]), (false, false, false, 7, [0, 1, 0, 2]), (false, false, false, 7, [0, 1, 0, 2]),
  (false, false, false, 4, [1, 2]), (false, false, false, 4, [1, 2]), (false, true, false, 9, [1]), (false, true, false, 9, [1]), (false, false, true, 1, [0, 1]), (false, false, true, 1, [0, 1]), (false, false, false, 1, [0]), (false, false, false, 1, [0]),
  (false, false, false, 0, [1, 2]), (false, false, false, 0, [1, 2]), (false, false, true, 0, [2]), (false, false, true, 0, [2]), (false, false, true, 4, [2]), (false, false, true, 4, [2]), (false, false, true, 7, [0, 1, 0, 2]), (false, false, true, 7, [0, 1, 0, 2]),
  (false, false, false, 7, [1, 0, 2]), (false, false, false, 7, [1, 0, 2]), (false, true, true, 9, [1]), (false, true, true, 9, [1]), (false, false, false, 1, [0, 1]), (false, false, false, 1, [0, 1]), (false, false, true, 1, [0]), (false, false, true, 1, [0]),
  (false, false, true, 8, [1, 0, 2]), (false, false, true, 8, [1, 0, 2]), (false, false, false, 9, [2]), (false, false, false, 9, [2]), (false, true, false, 5, [2]), (false, true, false, 5, [2]), (false, false, false, 3, [0]), (false, false, false, 3, [0]),
  (false, false, false, 3, [1, 2]), (false, false, false, 3, [1, 2]), (false, false, true, 5, [0]), (false, false, true, 5, [0]), (false, false, false, 6, [0]), (false, false, false, 6, [0]), (false, false, false, 4, [0]), (false, false, false, 4, [0]),
  (false, false, false, 8, [1, 0, 2]), (false, false, false, 8, [1, 0, 2]), (false, false, true, 9, [2]), (false, false, true, 9, [2]), (false, true, true, 5, [2]), (false, true, true, 5, [2]), (false, false, true, 3, [0]), (false, false, true, 3, [0]),
  (false, false, true, 3, [1, 2]), (false, false, true, 3, [1, 2]), (false, false, false, 5, [0]), (false, false, false, 5, [0]), (false, false, false, 7, [0]), (false, false, false, 7, [0]), (false, false, true, 4, [0]), (false, false, true, 4, [0]),
  (false, true, true, 8, [1, 0, 2]), (false, true, true, 8, [1, 0, 2]), (false, true, false, 9, [2]), (false, true, false, 9, [2]), (false, false, false, 5, [2]), (false, false, false, 5, [2]), (false, true, false, 3, [0]), (false, true, false, 3, [0]),
  (false, false, true, 5, [1, 0, 2]), (false, false, true, 5, [1, 0, 2]), (false, false, false, 5, [0, 1, 2]), (false, false, false, 5, [0, 1, 2]), (false, true, false, 6, [0]), (false, true, false, 6, [0]), (false, true, false, 4, [0]), (false, true, false, 4, [0]),
  (false, true, false, 8, [1, 0, 2]), (false, true, false, 8, [1, 0, 2]), (false, true, true, 9, [2]), (false, true, true, 9, [2]), (false, false, true, 5, [2]), (false, false, true, 5, [2]), (false, true, true, 3, [0]), (false, true, true, 3, [0]),
  (false, false, false, 5, [1, 0, 2]), (false, false, false, 5, [1, 0, 2]), (false, false, true, 5, [0, 1, 2]), (false, false, true, 5, [0, 1, 2]), (false, true, false, 7, [0]), (false, true, false, 7, [0]), (false, true, true, 4, [0]), (false, true, true, 4, [0]),
  (true, true, true, 0, [0, 1, 0, 2]), (true, false, true, 0, [0, 1, 0, 2]), (false, false, false, 9, [0, 1, 0, 2]), (false, false, false, 9, [0, 1, 0, 2]), (false, false, false, 3, [1, 0]), (false, false, false, 3, [1, 0]), (false, false, true, 5, [1, 0]), (false, false, true, 5, [1, 0]),
  (false, true, false, 5, [1, 2]), (false, true, false, 5, [1, 2]), (false, false, false, 3, [0, 1, 2]), (false, false, false, 3, [0, 1, 2]), (false, false, false, 6, [1, 0]), (false, false, false, 6, [1, 0]), (false, false, false, 4, [1, 0]), (false, false, false, 4, [1, 0]),
  (true, true, true, 0, [0, 1, 0, 2]), (true, false, true, 0, [0, 1, 0, 2]), (false, false, false, 7, [1, 0]), (false, false, false, 7, [1, 0]), (false, false, true, 3, [1, 0]), (false, false, true, 3, [1, 0]), (false, false, false, 5, [1, 0]), (false, false, false, 5, [1, 0]),
  (false, true, true, 5, [1, 2]), (false, true, true, 5, [1, 2]), (false, false, true, 3, [0, 1, 2]), (false, false, true, 3, [0, 1, 2]), (false, false, true, 6, [1, 0]), (false, false, true, 6, [1, 0]), (false, false, false, 8, [0, 2]), (false, false, false, 8, [0, 2]),
  (true, true, true, 0, [0, 1, 0, 2]), (true, false, true, 0, [0, 1, 0, 2]), (false, true, false, 9, [0, 1, 0, 2]), (false, true, false, 9, [0, 1, 0, 2]), (false, false, true, 5, [0, 2]), (false, false, true, 5, [0, 2]), (false, false, false, 5, [0, 1, 0, 2]), (false, false, false, 5, [0, 1, 0, 2]),
  (false, false, false, 5, [1, 2]), (false, false, false, 5, [1, 2]), (false, true, false, 3, [0, 1, 2]), (false, true, false, 3, [0, 1, 2]), (false, true, false, 6, [1, 0]), (false, true, false, 6, [1, 0]), (false, true, false, 4, [1, 0]), (false, true, false, 4, [1, 0]),
  (true, true, true, 0, [0, 1, 0, 2]), (true, false, true, 0, [0, 1, 0, 2]), (false, true, false, 7, [1, 0]), (false, true, false, 7, [1, 0]), (false, false, false, 5, [0, 2]), (false, false, false, 5, [0, 2]), (false, false, true, 5, [0, 1, 0, 2]), (false, false, true, 5, [0, 1, 0, 2]),
  (false, false, true, 5, [1, 2]), (false, false, true, 5, [1, 2]), (false, true, true, 3, [0, 1, 2]), (false, true, true, 3, [0, 1, 2]), (false, true, true, 6, [1, 0]), (false, true, true, 6, [1, 0]), (false, true, false, 8, [0, 2]), (false, true, false, 8, [0, 2]),
  (false, true, true, 2, [0]), (false, true, true, 2, [0]), (false, false, false, 0, [0, 1, 0, 2]), (false, false, false, 0, [0, 1, 0, 2]), (false, false, false, 7, [2]), (false, false, false, 7, [2]), (false, false, false, 4, [0, 1, 0, 2]), (false, false, false, 4, [0, 1, 0, 2]),
  (false, true, false, 9, [0, 1]), (false, true, false, 9, [0, 1]), (false, false, false, 4, [0, 1, 2]), (false, false, false, 4, [0, 1, 2]), (false, true, true, 0, [0, 1]), (false, true, true, 0, [0, 1]), (false, false, false, 1, [1, 0]), (false, false, false, 1, [1, 0]),
  (false, true, false, 2, [0]), (false, true, false, 2, [0]), (false, false, false, 1, [1]), (false, false, false, 1, [1]), (false, false, false, 7, [0, 2]), (false, false, false, 7, [0, 2]), (false, false, true, 4, [0, 1, 0, 2]), (false, false, true, 4, [0, 1, 0, 2]),
  (false, true, false, 8, [0]), (false, true, false, 8, [0]), (false, false, true, 4, [0, 1, 2]), (false, false, true, 4, [0, 1, 2]), (false, true, false, 0, [0, 1]), (false, true, false, 0, [0, 1]), (false, false, false, 0, [0, 1, 2]), (false, false, false, 0, [0, 1, 2]),
  (false, false, true, 2, [0]), (false, false, true, 2, [0]), (false, false, false, 2, [0, 1]), (false, false, false, 2, [0, 1]), (false, false, false, 9, [0]), (false, false, false, 9, [0]), (false, false, false, 8, [0, 1]), (false, false, false, 8, [0, 1]),
  (false, false, false, 9, [0, 1]), (false, false, false, 9, [0, 1]), (false, true, false, 4, [0, 1, 2]), (false, true, false, 4, [0, 1, 2]), (false, false, true, 0, [0, 1]), (false, false, true, 0, [0, 1]), (false, false, false, 0, [0]), (false, false, false, 0, [0]),
  (false, false, false, 2, [0]), (false, false, false, 2, [0]), (false, false, true, 2, [0, 1]), (false, false, true, 2, [0, 1]), (false, false, true, 9, [0]), (false, false, true, 9, [0]), (false, false, true, 8, [0, 1]), (false, false, true, 8, [0, 1]),
  (false, false, false, 8, [0]), (false, false, false, 8, [0]), (false, true, true, 4, [0, 1, 2]), (false, true, true, 4, [0, 1, 2]), (false, false, false, 0, [0, 1]), (false, false, false, 0, [0, 1]), (false, false, true, 0, [0]), (false, false, true, 0, [0]),
  (false, false, false, 10, []), (false, false, false, 10, []), (false, true, true, 0, []), (false, true, true, 0, []), (false, true, true, 9, []), (false, true, true, 9, []), (true, true, false, 0, [1, 0]), (true, false, false, 0, [1, 0]),
  (false, true, false, 8, []), (false, true, false, 8, []), (false, true, false, 8, [0, 1, 0]), (false, true, false, 8, [0, 1, 0]), (false, true, true, 0, [0, 1, 0]), (false, true, true, 0, [0, 1, 0]), (false, true, true, 2, [0, 1, 0]), (false, true, true, 2, [0, 1, 0]),
  (false, false, true, 10, []), (false, false, true, 10, []), (false, true, false, 0, []), (false, true, false, 0, []), (false, true, false, 9, []), (false, true, false, 9, []), (true, true, false, 0, [1, 0]), (true, false, false, 0, [1, 0]),
  (false, true, false, 9, [0, 1, 0]), (false, true, false, 9, [0, 1, 0]), (false, true, true, 8, [0, 1, 0]), (false, true, true, 8, [0, 1, 0]), (false, true, false, 0, [0, 1, 0]), (false, true, false, 0, [0, 1, 0]), (false, true, false, 2, [0, 1, 0]), (false, true, false, 2, [0, 1, 0]),
  (false, false, true, 2, []), (false, false, true, 2, []), (false, false, true, 0, []), (false, false, true, 0, []), (false, false, true, 9, []), (false, false, true, 9, []), (true, true, false, 0, [1, 0]), (true, false, false, 0, [1, 0]),
  (false, false, false, 8, []), (false, false, false, 8, []), (false, false, false, 8, [0, 1, 0]), (false, false, false, 8, [0, 1, 0]), (false, false, true, 0, [0, 1, 0]), (false, false, true, 0, [0, 1, 0]), (false, false, true, 2, [0, 1, 0]), (false, false, true, 2, [0, 1, 0]),
  (false, false, false, 2, []), (false, false, false, 2, []), (false, false, false, 0, []), (false, false, false, 0, []), (false, false, false, 9, []), (false, false, false, 9, []), (true, true, false, 0, [1, 0]), (true, false, false, 0, [1, 0]),
  (false, false, false, 9, [0, 1, 0]), (false, false, false, 9, [0, 1, 0]), (false, false, true, 8, [0, 1, 0]), (false, false, true, 8, [0, 1, 0]), (false, false, false, 0, [0, 1, 0]), (false, false, false, 0, [0, 1, 0]), (false, false, false, 2, [0, 1, 0]), (false, false, false, 2, [0, 1, 0]),
  (false, false, true, 8, [1, 2]), (false, false, true, 8, [1, 2]), (false, false, true, 4, []), (false, false, true, 4, []), (false, true, true, 3, [0, 2]), (false, true, true, 3, [0, 2]), (false, false, true, 5, []), (false, false, true, 5, []),
  (false, false, true, 3, [1, 0, 2]), (false, false, true, 3, [1, 0, 2]), (false, false, false, 3, []), (false, false, false, 3, []), (false, false, false, 6, []), (false, false, false, 6, []), (false, false, true, 9, [0, 2]), (false, false, true, 9, [0, 2]),
  (false, false, false, 8, [1, 2]), (false, false, false, 8, [1, 2]), (false, false, false, 4, []), (false, false, false, 4, []), (false, true, false, 3, [0, 2]), (false, true, false, 3, [0, 2]), (false, false, false, 5, []), (false, false, false, 5, []),
  (false, false, false, 3, [1, 0, 2]), (false, false, false, 3, [1, 0, 2]), (false, false, true, 3, []), (false, false, true, 3, []), (false, false, false, 7, []), (false, false, false, 7, []), (false, false, false, 9, [0, 2]), (false, false, false, 9, [0, 2]),
  (false, false, true, 9, [1, 0, 2]), (false, false, true, 9, [1, 0, 2]), (false, false, true, 7, [0, 1, 0]), (false, false, true, 7, [0, 1, 0]), (false, false, true, 3, [0, 2]), (false, false, true, 3, [0, 2]), (false, true, true, 5, []), (false, true, true, 5, []),
  (false, false, false, 3, [0, 1, 0]), (false, false, false, 3, [0, 1, 0]), (false, false, true, 5, [0, 1, 0]), (false, false, true, 5, [0, 1, 0]), (false, false, false, 6, [0, 1, 0]), (false, false, false, 6, [0, 1, 0]), (false, false, true, 8, [0, 1, 2]), (false, false, true, 8, [0, 1, 2]),
  (false, false, false, 9, [1, 0, 2]), (false, false, false, 9, [1, 0, 2]), (false, false, false, 7, [0, 1, 0]), (false, false, false, 7, [0, 1, 0]), (false, false, false, 3, [0, 2]), (false, false, false, 3, [0, 2]), (false, true, false, 5, []), (false, true, false, 5, []),
  (false, false, true, 3, [0, 1, 0]), (false, false, true, 3, [0, 1, 0]), (false, false, false, 5, [0, 1, 0]), (false, false, false, 5, [0, 1, 0]), (false, false, false, 4, [0, 1, 0]), (false, false, false, 4, [0, 1, 0]), (false, false, false, 8, [0, 1, 2]), (false, false, false, 8, [0, 1, 2]),
  (false, true, true, 9, [1, 2]), (false, true, true, 9, [1, 2]), (false, false, false, 8, [2]), (false, false, false, 8, [2]), (false, false, true, 3, [1]), (false, false, true, 3, [1]), (false, false, false, 3, [0, 1, 0, 2]), (false, false, false, 3, [0, 1, 0, 2]),
  (false, true, true, 3, [0, 1]), (false, true, true, 3, [0, 1]), (false, false, true, 5, [1]), (false, false, true, 5, [1]), (false, false, false, 6, [1]), (false, false, false, 6, [1]), (false, false, false, 7, [1]), (false, false, false, 7, [1]),
  (false, true, false, 9, [1, 2]), (false, true, false, 9, [1, 2]), (false, false, false, 4, [1]), (false, false, false, 4, [1]), (false, false, false, 3, [1]), (false, false, false, 3, [1]), (false, false, true, 3, [0, 1, 0, 2]), (false, false, true, 3, [0, 1, 0, 2]),
  (false, true, false, 3, [0, 1]), (false, true, false, 3, [0, 1]), (false, false, false, 5, [1]), (false, false, false, 5, [1]), (false, false, true, 6, [1]), (false, false, true, 6, [1]), (false, false, false, 9, [0, 1, 2]), (false, false, false, 9, [0, 1, 2]),
  (false, false, true, 9, [1, 2]), (false, false, true, 9, [1, 2]), (false, false, false, 8, [0, 1, 0, 2]), (false, false, false, 8, [0, 1, 0, 2]), (false, false, false, 3, [2]), (false, false, false, 3, [2]), (false, false, true, 5, [0, 1]), (false, false, true, 5, [0, 1]),
  (false, false, true, 3, [0, 1]), (false, false, true, 3, [0, 1]), (false, true, true, 5, [1]), (false, true, true, 5, [1]), (false, false, false, 6, [0, 1]), (false, false, false, 6, [0, 1]), (false, false, false, 7, [0, 1]), (false, false, false, 7, [0, 1]),
  (false, false, false, 9, [1, 2]), (false, false, false, 9, [1, 2]), (false, false, true, 8, [0, 1, 0, 2]), (false, false, true, 8, [0, 1, 0, 2]), (false, false, true, 3, [2]), (false, false, true, 3, [2]), (false, false, false, 5, [0, 1]), (false, false, false, 5, [0, 1]),
  (false, false, false, 3, [0, 1]), (false, false, false, 3, [0, 1]), (false, true, false, 5, [1]), (false, true, false, 5, [1]), (false, false, false, 4, [0, 1]), (false, false, false, 4, [0, 1]), (false, false, true, 7, [0, 1]), (false, false, true, 7, [0, 1]),
  (false, true, true, 0, [1, 0, 2]), (false, true, true, 0, [1, 0, 2]), (false, true, true, 1, []), (false, true, true, 1, []), (false, false, false, 6, [2]), (false, false, false, 6, [2]), (false, false, false, 6, [0, 1, 0, 2]), (false, false, false, 6, [0, 1, 0, 2]),
  (false, false, false, 6, [1, 2]), (false, false, false, 6, [1, 2]), (false, false, false, 6, [0, 1, 2]), (false, false, false, 6, [0, 1, 2]), (false, true, true, 1, [0, 1, 0]), (false, true, true, 1, [0, 1, 0]), (false, true, true, 0, [0, 2]), (false, true, true, 0, [0, 2]),
  (false, true, false, 0, [1, 0, 2]), (false, true, false, 0, [1, 0, 2]), (false, true, false, 1, []), (false, true, false, 1, []), (false, false, false, 6, [0, 2]), (false, false, false, 6, [0, 2]), (false, false, true, 6, [0, 1, 0, 2]), (false, false, true, 6, [0, 1, 0, 2]),
  (false, false, false, 6, [1, 0, 2]), (false, false, false, 6, [1, 0, 2]), (false, false, true, 6, [0, 1, 2]), (false, false, true, 6, [0, 1, 2]), (false, true, false, 1, [0, 1, 0]), (false, true, false, 1, [0, 1, 0]), (false, true, false, 0, [0, 2]), (false, true, false, 0, [0, 2]),
  (false, false, true, 0, [1, 0, 2]), (false, false, true, 0, [1, 0, 2]), (false, false, true, 1, []), (false, false, true, 1, []), (false, false, true, 4, [0, 2]), (false, false, true, 4, [0, 2]), (false, true, false, 6, [0, 1, 0, 2]), (false, true, false, 6, [0, 1, 0, 2]),
  (false, false, false, 7, [1, 2]), (false, false, false, 7, [1, 2]), (false, false, false, 7, [0, 1, 2]), (false, false, false, 7, [0, 1, 2]), (false, false, true, 1, [0, 1, 0]), (false, false, true, 1, [0, 1, 0]), (false, false, true, 0, [0, 2]), (false, false, true, 0, [0, 2]),
  (false, false, false, 0, [1, 0, 2]), (false, false, false, 0, [1, 0, 2]), (false, false, false, 1, []), (false, false, false, 1, []), (false, false, false, 4, [0, 2]), (false, false, false, 4, [0, 2]), (false, true, true, 6, [0, 1, 0, 2]), (false, true, true, 6, [0, 1, 0, 2]),
  (false, false, false, 4, [1, 0, 2]), (false, false, false, 4, [1, 0, 2]), (false, false, true, 7, [0, 1, 2]), (false, false, true, 7, [0, 1, 2]), (false, false, false, 1, [0, 1, 0]), (false, false, false, 1, [0, 1, 0]), (false, false, false, 0, [0, 2]), (false, false, false, 0, [0, 2]),
  (false, true, true, 0, [1, 2]), (false, true, true, 0, [1, 2]), (false, false, false, 2, [1]), (false, false, false, 2, [1]), (false, false, false, 8, [1]), (false, false, false, 8, [1]), (false, false, false, 9, [1, 0]), (false, false, false, 9, [1, 0]),
  (false, true, false, 4, [1, 2]), (false, true, false, 4, [1, 2]), (false, false, false, 9, [1]), (false, false, false, 9, [1]), (false, true, true, 1, [0, 1]), (false, true, true, 1, [0, 1]), (false, false, false, 0, [1, 0]), (false, false, false, 0, [1, 0]),
  (false, true, false, 0, [1, 2]), (false, true, false, 0, [1, 2]), (false, false, false, 0, [1]), (false, false, false, 0, [1]), (false, false, false, 8, [1, 0]), (false, false, false, 8, [1, 0]), (false, false, true, 9, [1, 0]), (false, false, true, 9, [1, 0]),
  (false, true, false, 7, [1, 0, 2]), (false, true, false, 7, [1, 0, 2]), (false, false, true, 9, [1]), (false, false, true, 9, [1]), (false, true, false, 1, [0, 1]), (false, true, false, 1, [0, 1]), (false, false, false, 2, [0, 2]), (false, false, false, 2, [0, 2]),
  (false, false, true, 0, [1, 2]), (false, false, true, 0, [1, 2]), (false, false, false, 0, [2]), (false, false, false, 0, [2]), (false, false, false, 4, [2]), (false, false, false, 4, [2]), (false, false, false, 7, [0, 1, 0, 2]), (false, false, false, 7, [0, 1, 0, 2]),
  (false, false, false, 4, [1, 2]), (false, false, false, 4, [1, 2]), (false, true, false, 9, [1]), (false, true, false, 9, [1]), (false, false, true, 1, [0, 1]), (false, false, true, 1, [0, 1]), (false, false, false, 1, [0]), (false, false, false, 1, [0]),
  (false, false, false, 0, [1, 2]), (false, false, false, 0, [1, 2]), (false, false, true, 0, [2]), (false, false, true, 0, [2]), (false, false, true, 4, [2]), (false, false, true, 4, [2]), (false, false, true, 7, [0, 1, 0, 2]), (false, false, true, 7, [0, 1, 0, 2]),
  (false, false, false, 7, [1, 0, 2]), (false, false, false, 7, [1, 0, 2]), (false, true, true, 9, [1]), (false, true, true, 9, [1]), (false, false, false, 1, [0, 1]), (false, false, false, 1, [0, 1]), (false, false, true, 1, [0]), (false, false, true, 1, [0]),
  (false, false, true, 8, [1, 0, 2]), (false, false, true, 8, [1, 0, 2]), (false, false, false, 9, [2]), (false, false, false, 9, [2]), (false, true, false, 5, [2]), (false, true, false, 5, [2]), (false, false, false, 3, [0]), (false, false, false, 3, [0]),
  (false, false, false, 3, [1, 2]), (false, false, false, 3, [1, 2]), (false, false, true, 5, [0]), (false, false, true, 5, [0]), (false, false, false, 6, [0]), (false, false, false, 6, [0]), (false, false, false, 4, [0]), (false, false, false, 4, [0]),
  (false, false, false, 8, [1, 0, 2]), (false, false, false, 8, [1, 0, 2]), (false, false, true, 9, [2]), (false, false, true, 9, [2]), (false, true, true, 5, [2]), (false, true, true, 5, [2]), (false, false, true, 3, [0]), (false, false, true, 3, [0]),
  (false, false, true, 3, [1, 2]), (false, false, true, 3, [1, 2]), (false, false, false, 5, [0]), (false, false, false, 5, [0]), (false, false, false, 7, [0]), (false, false, false, 7, [0]), (false, false, true, 4, [0]), (false, false, true, 4, [0]),
  (false, true, true, 8, [1, 0, 2]), (false, true, true, 8, [1, 0, 2]), (false, true, false, 9, [2]), (false, true, false, 9, [2]), (false, false, false, 5, [2]), (false, false, false, 5, [2]), (false, true, false, 3, [0]), (false, true, false, 3, [0]),
  (false, false, true, 5, [1, 0, 2]), (false, false, true, 5, [1, 0, 2]), (false, false, false, 5, [0, 1, 2]), (false, false, false, 5, [0, 1, 2]), (false, true, false, 6, [0]), (false, true, false, 6, [0]), (false, true, false, 4, [0]), (false, true, false, 4, [0]),
  (false, true, false, 8, [1, 0, 2]), (false, true, false, 8, [1, 0, 2]), (false, true, true, 9, [2]), (false, true, true, 9, [2]), (false, false, true, 5, [2]), (false, false, true, 5, [2]), (false, true, true, 3, [0]), (false, true, true, 3, [0]),
  (false, false, false, 5, [1, 0, 2]), (false, false, false, 5, [1, 0, 2]), (false, false, true, 5, [0, 1, 2]), (false, false, true, 5, [0, 1, 2]), (false, true, false, 7, [0]), (false, true, false, 7, [0]), (false, true, true, 4, [0]), (false, true, true, 4, [0]),
  (true, true, false, 0, [0, 1, 0, 2]), (true, false, false, 0, [0, 1, 0, 2]), (false, false, false, 9, [0, 1, 0, 2]), (false, false, false, 9, [0, 1, 0, 2]), (false, false, false, 3, [1, 0]), (false, false, false, 3, [1, 0]), (false, false, true, 5, [1, 0]), (false, false, true, 5, [1, 0]),
  (false, true, false, 5, [1, 2]), (false, true, false, 5, [1, 2]), (false, false, false, 3, [0, 1, 2]), (false, false, false, 3, [0, 1, 2]), (false, false, false, 6, [1, 0]), (false, false, false, 6, [1, 0]), (false, false, false, 4, [1, 0]), (false, false, false, 4, [1, 0]),
  (true, true, false, 0, [0, 1, 0, 2]), (true, false, false, 0, [0, 1, 0, 2]), (false, false, false, 7, [1, 0]), (false, false, false, 7, [1, 0]), (false, false, true, 3, [1, 0]), (false, false, true, 3, [1, 0]), (false, false, false, 5, [1, 0]), (false, false, false, 5, [1, 0]),
  (false, true, true, 5, [1, 2]), (false, true, true, 5, [1, 2]), (false, false, true, 3, [0, 1, 2]), (false, false, true, 3, [0, 1, 2]), (false, false, true, 6, [1, 0]), (false, false, true, 6, [1, 0]), (false, false, false, 8, [0, 2]), (false, false, false, 8, [0, 2]),
  (true, true, false, 0, [0, 1, 0, 2]), (true, false, false, 0, [0, 1, 0, 2]), (false, true, false, 9, [0, 1, 0, 2]), (false, true, false, 9, [0, 1, 0, 2]), (false, false, true, 5, [0, 2]), (false, false, true, 5, [0, 2]), (false, false, false, 5, [0, 1, 0, 2]), (false, false, false, 5, [0, 1, 0, 2]),
  (false, false, false, 5, [1, 2]), (false, false, false, 5, [1, 2]), (false, true, false, 3, [0, 1, 2]), (false, true, false, 3, [0, 1, 2]), (false, true, false, 6, [1, 0]), (false, true, false, 6, [1, 0]), (false, true, false, 4, [1, 0]), (false, true, false, 4, [1, 0]),
  (true, true, false, 0, [0, 1, 0, 2]), (true, false, false, 0, [0, 1, 0, 2]), (false, true, false, 7, [1, 0]), (false, true, false, 7, [1, 0]), (false, false, false, 5, [0, 2]), (false, false, false, 5, [0, 2]), (false, false, true, 5, [0, 1, 0, 2]), (false, false, true, 5, [0, 1, 0, 2]),
  (false, false, true, 5, [1, 2]), (false, false, true, 5, [1, 2]), (false, true, true, 3, [0, 1, 2]), (false, true, true, 3, [0, 1, 2]), (false, true, true, 6, [1, 0]), (false, true, true, 6, [1, 0]), (false, true, false, 8, [0, 2]), (false, true, false, 8, [0, 2]),
  (false, true, true, 2, [0]), (false, true, true, 2, [0]), (false, false, false, 0, [0, 1, 0, 2]), (false, false, false, 0, [0, 1, 0, 2]), (false, false, false, 7, [2]), (false, false, false, 7, [2]), (false, false, false, 4, [0, 1, 0, 2]), (false, false, false, 4, [0, 1, 0, 2]),
  (false, true, false, 9, [0, 1]), (false, true, false, 9, [0, 1]), (false, false, false, 4, [0, 1, 2]), (false, false, false, 4, [0, 1, 2]), (false, true, true, 0, [0, 1]), (false, true, true, 0, [0, 1]), (false, false, false, 1, [1, 0]), (false, false, false, 1, [1, 0]),
  (false, true, false, 2, [0]), (false, true, false, 2, [0]), (false, false, false, 1, [1]), (false, false, false, 1, [1]), (false, false, false, 7, [0, 2]), (false, false, false, 7, [0, 2]), (false, false, true, 4, [0, 1, 0, 2]), (false, false, true, 4, [0, 1, 0, 2]),
  (false, true, false, 8, [0]), (false, true, false, 8, [0]), (false, false, true, 4, [0, 1, 2]), (false, false, true, 4, [0, 1, 2]), (false, true, false, 0, [0, 1]), (false, true, false, 0, [0, 1]), (false, false, false, 0, [0, 1, 2]), (false, false, false, 0, [0, 1, 2]),
  (false, false, true, 2, [0]), (false, false, true, 2, [0]), (false, false, false, 2, [0, 1]), (false, false, false, 2, [0, 1]), (false, false, false, 9, [0]), (false, false, false, 9, [0]), (false, false, false, 8, [0, 1]), (false, false, false, 8, [0, 1]),
  (false, false, false, 9, [0, 1]), (false, false, false, 9, [0, 1]), (false, true, false, 4, [0, 1, 2]), (false, true, false, 4, [0, 1, 2]), (false, false, true, 0, [0, 1]), (false, false, true, 0, [0, 1]), (false, false, false, 0, [0]), (false, false, false, 0, [0]),
  (false, false, false, 2, [0]), (false, false, false, 2, [0]), (false, false, true, 2, [0, 1]), (false, false, true, 2, [0, 1]), (false, false, true, 9, [0]), (false, false, true, 9, [0]), (false, false, true, 8, [0, 1]), (false, false, true, 8, [0, 1]),
  (false, false, false, 8, [0]), (false, false, false, 8, [0]), (false, true, true, 4, [0, 1, 2]), (false, true, true, 4, [0, 1, 2]), (false, false, false, 0, [0, 1]), (false, false, false, 0, [0, 1]), (false, false, true, 0, [0]), (false, false, true, 0, [0])
]


private def coordsB0 : Fin 9 → Fin 10 := fun j =>
  if h : j.val < 4 then ⟨j.val + 6, by omega⟩ else ⟨j.val - 4, by omega⟩

private def coordsK2 : Fin 8 → Fin 10 := fun j =>
  if h : j.val < 4 then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩

private def projQ12 (useB0 c0 : Bool) (l : ℕ) : ℕ :=
  if useB0 then projCoords coordsB0 (l ^^^ (if c0 then 1 else 0))
  else projCoords coordsA0 (l ^^^ (if c0 then 32 else 0))

private def projQ3 (useK2 c0 c4 : Bool) (l : ℕ) : ℕ :=
  if useK2 then projCoords coordsK2 (l ^^^ (if c0 then 1 else 0) ^^^ (if c4 then 512 else 0))
  else projCoords coordsK1 (l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0))

private theorem check_mul5CovTable :
    (List.finRange 1023).all (fun i =>
      if h : i.val < mul5CovTable.size then
        let (ri, w) := mul5CovTable[i.val]
        if hr : ri < m5Reps.size then applySymWord 5 5 w m5Reps[ri] == i.val + 1 else false
      else false) = true := by decide +kernel

private theorem check_mul45Q12Table :
    (List.finRange 1024).all (fun l =>
      if h : l.val < mul45Q12Table.size then
        let (ub, c0, ri, w) := mul45Q12Table[l.val]
        let hp := projQ12 ub c0 l.val
        if ri == m45Reps.size then hp == 0
        else if hr : ri < m45Reps.size then applySymWord 4 5 w m45Reps[ri] == hp else false
      else false) = true := by decide +kernel

private theorem check_mul44Q3Table :
    (List.finRange 1024).all (fun l =>
      if h : l.val < mul44Q3Table.size then
        let (uk, c0, c4, ri, w) := mul44Q3Table[l.val]
        let hp := projQ3 uk c0 c4 l.val
        if ri == m44Reps.size then hp == 0
        else if hr : ri < m44Reps.size then applySymWord 4 4 w m44Reps[ri] == hp else false
      else false) = true := by decide +kernel

private theorem mul5_all_hyp_sealed {h : ℕ} (hpos : 0 < h) (hlt : h < 1024) :
    isHypSealed 5 5 9 rfl h := by
  have hc := List.all_eq_true.mp check_mul5CovTable ⟨h - 1, by omega⟩ (List.mem_finRange _)
  dsimp only at hc
  split_ifs at hc with hs hr
  · rw [beq_iff_eq, show h - 1 + 1 = h by omega] at hc
    rw [← hc]; exact isHypSealed_word55 _ _ (m5Reps_sealed ⟨_, hr⟩)

private theorem mul45_q12_cover {l : ℕ} (hl : l < 1024) :
    ∃ (useB0 c0 : Bool),
      let hp := projQ12 useB0 c0 l
      hp = 0 ∨ isHypSealed 4 5 8 rfl hp := by
  have hc := List.all_eq_true.mp check_mul45Q12Table ⟨l, hl⟩ (List.mem_finRange _)
  dsimp only at hc
  split_ifs at hc with hs heq hr
  · exact ⟨mul45Q12Table[l].1, mul45Q12Table[l].2.1, Or.inl (beq_iff_eq.mp hc)⟩
  · refine ⟨mul45Q12Table[l].1, mul45Q12Table[l].2.1, Or.inr ?_⟩
    rw [← beq_iff_eq.mp hc]; exact isHypSealed_word45 _ _ (m45Reps_sealed ⟨_, hr⟩)

private theorem mul44_q3_cover {l : ℕ} (hl : l < 1024) :
    ∃ (useK2 c0 c4 : Bool),
      let hp := projQ3 useK2 c0 c4 l
      hp = 0 ∨ isHypSealed 4 4 7 rfl hp := by
  have hc := List.all_eq_true.mp check_mul44Q3Table ⟨l, hl⟩ (List.mem_finRange _)
  dsimp only at hc
  split_ifs at hc with hs heq hr
  · exact ⟨mul44Q3Table[l].1, mul44Q3Table[l].2.1, mul44Q3Table[l].2.2.1, Or.inl (beq_iff_eq.mp hc)⟩
  · refine ⟨mul44Q3Table[l].1, mul44Q3Table[l].2.1, mul44Q3Table[l].2.2.1, Or.inr ?_⟩
    rw [← beq_iff_eq.mp hc]; exact isHypSealed_word44 _ _ (m44Reps_sealed ⟨_, hr⟩)


/-! ## Section 6: 3-Case Homomorphism Drop-by-1 & Headline `MC(Mul₅) ≥ 12` Theorems -/


/-- Any affine map `φ` pulls back `rk2Closure (ambientSubspace F)` into `rk2Closure (ambientSubspace (F ∘ φ))`. -/
private theorem pullbackFun_mem_rk2Closure {d' d r₁ : ℕ}
    {F : (Fin d → Bool) → Fin r₁ → Bool} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {u : F2Fun d} (hu : u ∈ rk2Closure (ambientSubspace F)) :
    pullbackFun φ u ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) := by
  rcases Submodule.mem_sup.mp hu with ⟨a, ha, q, hq, rfl⟩
  rw [pullbackFun_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (pullbackFun_mem_affineSubspace hφ ha)) ?_
  refine Submodule.span_induction (p := fun x _ => pullbackFun φ x ∈ rk2Closure (ambientSubspace (fun y => F (φ y))))
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨hfA, a₁, b₁, ha₁, hb₁, rfl⟩
    rw [pullbackFun_mul]
    have hA' : pullbackFun φ (a₁ * b₁) ∈ ambientSubspace (fun y => F (φ y)) := by
      rw [ambientSubspace_comp_eq F hφ]
      exact Submodule.mem_sup_right ⟨a₁ * b₁, hfA, rfl⟩
    rw [pullbackFun_mul] at hA'
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨hA', pullbackFun φ a₁, pullbackFun φ b₁, pullbackFun_mem_affineSubspace hφ ha₁,
        pullbackFun_mem_affineSubspace hφ hb₁, rfl⟩)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [pullbackFun_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    have : pullbackFun φ (r • x) = r • pullbackFun φ x := rfl
    rw [this]; exact Submodule.smul_mem _ r hx

/-- If `φ` makes ANY one of `u, v, u + v` constant, then `pullbackFun φ (u * v) ∈ rk2Closure A'`. -/
private theorem pullback_prod_mem_rk2Closure_of_const {d' d r₁ : ℕ}
    {F : (Fin d → Bool) → Fin r₁ → Bool} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {u v : F2Fun d}
    (hu : u ∈ rk2Closure (ambientSubspace F)) (hv : v ∈ rk2Closure (ambientSubspace F))
    (hconst : (∃ c : ZMod 2, pullbackFun φ u = constFun c) ∨
              (∃ c : ZMod 2, pullbackFun φ v = constFun c) ∨
              (∃ c : ZMod 2, pullbackFun φ (u + v) = constFun c)) :
    pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) := by
  have hu' := pullbackFun_mem_rk2Closure hφ hu
  have hv' := pullbackFun_mem_rk2Closure hφ hv
  rw [pullbackFun_mul]
  rcases hconst with ⟨c, hcu⟩ | ⟨c, hcv⟩ | ⟨c, hcuv⟩
  · rw [hcu]; have : constFun c * pullbackFun φ v = c • pullbackFun φ v := rfl
    rw [this]; exact Submodule.smul_mem _ c hv'
  · rw [hcv]; have : pullbackFun φ u * constFun c = c • pullbackFun φ u := by funext y; simp [constFun, mul_comm]
    rw [this]; exact Submodule.smul_mem _ c hu'
  · rw [pullbackFun_add] at hcuv
    have hv_eq : pullbackFun φ v = pullbackFun φ u + constFun c := by
      funext y; have h := congrFun hcuv y; simp only [Pi.add_apply, constFun] at h ⊢
      calc pullbackFun φ v y = pullbackFun φ u y + (pullbackFun φ u y + pullbackFun φ v y) := by
            rw [← add_assoc, z2_add_self, zero_add]
        _ = pullbackFun φ u y + c := by rw [h]
    rw [hv_eq]
    have hmul : pullbackFun φ u * (pullbackFun φ u + constFun c) = (1 + c) • pullbackFun φ u := by
      funext y; simp only [Pi.mul_apply, Pi.add_apply, constFun, Pi.smul_apply, smul_eq_mul]
      have hsq : pullbackFun φ u y * pullbackFun φ u y = pullbackFun φ u y := by
        rcases z2_eq_0_or_1 (pullbackFun φ u y) with h | h <;> simp [h]
      calc pullbackFun φ u y * (pullbackFun φ u y + c)
          = pullbackFun φ u y * pullbackFun φ u y + c * pullbackFun φ u y := by ring
        _ = (1 + c) * pullbackFun φ u y := by rw [hsq]; ring
    rw [hmul]; exact Submodule.smul_mem _ _ hu'

/-- Helper: compose a drop-by-1 map `φ` on `(S^* u, S^* v)` with an affine symmetry `S` of `Mul₅`. -/
private theorem drop_via_sym {u v : F2Fun 10}
    (M : Fin 10 → Fin 10 → Bool)
    (hSym : ambientSubspace (fun x => polyMulF2 5 (linMapOfMat M x)) = ambientSubspace (polyMulF2 5))
    (hDrop : ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
      IsAffineMap φ ∧
      pullbackFun φ (pullbackFun (linMapOfMat M) u * pullbackFun (linMapOfMat M) v) ∈
        rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
      IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y)))) :
    ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
      IsAffineMap φ ∧
      pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
      IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
  rcases hDrop with ⟨d', φ, hφ, hkill, hseal⟩
  let ψ : (Fin d' → Bool) → (Fin 10 → Bool) := fun y => linMapOfMat M (φ y)
  have hψ : IsAffineMap ψ := fun k => comp_mem_affineSubspace_of_affine φ hφ (isAffineMap_linMapOfMat M k)
  have hamb : ambientSubspace (fun y => polyMulF2 5 (ψ y)) = ambientSubspace (fun y => polyMulF2 5 (φ y)) := by
    change ambientSubspace (fun y => (fun x => polyMulF2 5 (linMapOfMat M x)) (φ y)) = _
    rw [ambientSubspace_comp_eq (fun x => polyMulF2 5 (linMapOfMat M x)) hφ, hSym,
        ← ambientSubspace_comp_eq (polyMulF2 5) hφ]
  refine ⟨d', ψ, hψ, ?_, ?_⟩
  · rw [hamb]; exact hkill
  · rw [hamb]; exact hseal

/-- Helper: `pullbackFun (linMapOfMat M)` preserves `rk2Closure (ambientSubspace (polyMulF2 5))`. -/
private theorem pullback_matSym_mem_vstar (M : Fin 10 → Fin 10 → Bool)
    (hSym : ambientSubspace (fun x => polyMulF2 5 (linMapOfMat M x)) = ambientSubspace (polyMulF2 5))
    {u : F2Fun 10} (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2 5))) :
    pullbackFun (linMapOfMat M) u ∈ rk2Closure (ambientSubspace (polyMulF2 5)) := by
  rw [← hSym]; exact pullbackFun_mem_rk2Closure (isAffineMap_linMapOfMat M) hu

/-- Helper: drop-by-1 when `w ∈ {u, v, u + v}` has quadratic part `q0_m5` (Q-Orb 1 & 2)! -/
private theorem drop_of_q0_factor {u v : F2Fun 10}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2 5)))
    (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 5)))
    {w : F2Fun 10} (hw_mem : w = u ∨ w = v ∨ w = u + v)
    {l : ℕ} (hl : l < 1024) {c : ZMod 2}
    (hw_eq : w = q0_m5 + linForm (maskOfNat 10 l) + constFun c) :
    ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
      IsAffineMap φ ∧
      pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
      IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
  -- Helper for `embedA0`: handles `projCoords coordsA0 (l ^^^ (if c0 then 32 else 0))`!
  have hA0_case : ∀ (u' v' w' : F2Fun 10) (l' : ℕ) (c' : ZMod 2) (c0 : Bool),
      u' ∈ rk2Closure (ambientSubspace (polyMulF2 5)) →
      v' ∈ rk2Closure (ambientSubspace (polyMulF2 5)) →
      (w' = u' ∨ w' = v' ∨ w' = u' + v') →
      w' = q0_m5 + linForm (maskOfNat 10 l') + constFun c' →
      let hp := projCoords coordsA0 (l' ^^^ (if c0 then 32 else 0))
      (hp = 0 ∨ isHypSealed 4 5 8 rfl hp) →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u' * v') ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
    intro u' v' w' l' c' c0 hu' hv' hw'm hw'eq hp hcov
    obtain ⟨c1, hpb⟩ := pullback_q0_embedA0 c0 l' c'
    rw [← hw'eq] at hpb
    rcases hcov with hp0 | hpSeal
    · refine ⟨9, embedA0 c0, isAffineMap_embedA0 c0, ?_, ?_⟩
      · have hconst : pullbackFun (embedA0 c0) w' = constFun c1 := by
          rw [hpb]; change linForm (maskOfNat 9 hp) + constFun c1 = constFun c1; rw [hp0]
          have : maskOfNat 9 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
          rw [this, linForm_zero, zero_add]
        refine pullback_prod_mem_rk2Closure_of_const (isAffineMap_embedA0 c0) hu' hv' ?_
        rcases hw'm with rfl | rfl | rfl
        · exact Or.inl ⟨c1, hconst⟩
        · exact Or.inr (Or.inl ⟨c1, hconst⟩)
        · exact Or.inr (Or.inr ⟨c1, hconst⟩)
      · rw [ambientSubspace_embedA0 c0]; exact MulMCFiniteLadder.Mul5.Shard2.sealed_self_m45
    · by_cases hp0 : hp = 0
      · refine ⟨9, embedA0 c0, isAffineMap_embedA0 c0, ?_, ?_⟩
        · have hconst : pullbackFun (embedA0 c0) w' = constFun c1 := by
            rw [hpb]; change linForm (maskOfNat 9 hp) + constFun c1 = constFun c1; rw [hp0]
            have : maskOfNat 9 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
            rw [this, linForm_zero, zero_add]
          refine pullback_prod_mem_rk2Closure_of_const (isAffineMap_embedA0 c0) hu' hv' ?_
          rcases hw'm with rfl | rfl | rfl
          · exact Or.inl ⟨c1, hconst⟩
          · exact Or.inr (Or.inl ⟨c1, hconst⟩)
          · exact Or.inr (Or.inr ⟨c1, hconst⟩)
        · rw [ambientSubspace_embedA0 c0]; exact MulMCFiniteLadder.Mul5.Shard2.sealed_self_m45
      · -- Get lowest set bit `p : Fin 9` of `hp` (`0 < hp < 2^9`):
        have hp_lt : hp < 2 ^ 9 := projCoords_lt coordsA0 _
        have hex_p : ∃ p : Fin 9, hp.testBit p.val = true := by
          by_contra hno; push Not at hno
          apply hp0; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit]
          by_cases hk : k < 9
          · exact Bool.eq_false_iff.mpr (hno ⟨k, hk⟩)
          · exact Nat.testBit_lt_two_pow (hp_lt.trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ k)))
        obtain ⟨p, hpp⟩ := hex_p
        let c_b : Bool := z2ToBool c1
        let hpMap : (Fin 8 → Bool) → (Fin 9 → Bool) := hyperplaneParam (fun i => hp.testBit i.val) p c_b
        let φ : (Fin 8 → Bool) → (Fin 10 → Bool) := fun z => embedA0 c0 (hpMap z)
        have hhp_aff : IsAffineMap hpMap := isAffineMap_hyperplaneParam _ p c_b
        have hφ_aff : IsAffineMap φ := fun k => comp_mem_affineSubspace_of_affine hpMap hhp_aff (isAffineMap_embedA0 c0 k)
        have hconst0 : pullbackFun φ w' = constFun 0 := by
          funext z
          have h1 := congrFun hpb (hpMap z)
          change pullbackFun (embedA0 c0) w' (hpMap z) = _ at h1
          change pullbackFun (embedA0 c0) w' (hpMap z) = 0
          rw [h1]; simp only [Pi.add_apply, linForm, maskOfNat, constFun]
          have hdot := hyperplaneParam_dot_eq (fun i => hp.testBit i.val) p hpp c_b z
          rw [hdot, show boolToZ2 c_b = c1 from boolToZ2_z2ToBool c1, z2_add_self]
        have hamb_eq : ambientSubspace (fun z => polyMulF2 5 (φ z)) =
            ambientSubspace (fun z => polyMulF2Asym 4 5 (hyperplaneParam (fun i => hp.testBit i.val) p false z)) := by
          change ambientSubspace (fun z => (fun y => polyMulF2 5 (embedA0 c0 y)) (hpMap z)) = _
          rw [ambientSubspace_comp_eq (fun y => polyMulF2 5 (embedA0 c0 y)) hhp_aff, ambientSubspace_embedA0 c0,
              ← ambientSubspace_comp_eq (polyMulF2Asym 4 5) hhp_aff]
          exact ambientSubspace_hyperplane_shift (polyMulF2Asym 4 5) (ambientSubspace_mulAsym_le_polySubspace 4 5) _ p c_b
        refine ⟨8, φ, hφ_aff, ?_, ?_⟩
        · refine pullback_prod_mem_rk2Closure_of_const hφ_aff hu' hv' ?_
          rcases hw'm with rfl | rfl | rfl
          · exact Or.inl ⟨0, hconst0⟩
          · exact Or.inr (Or.inl ⟨0, hconst0⟩)
          · exact Or.inr (Or.inr ⟨0, hconst0⟩)
        · rw [hamb_eq]; exact hpSeal p hpp
  obtain ⟨useB0, c0, hcov⟩ := mul45_q12_cover hl
  cases useB0
  · exact hA0_case u v w l c c0 hu hv hw_mem hw_eq hcov
  · -- `useB0 = true`: apply `symS 5` first! `symS 5` fixes `q0_m5`, swaps `l` to `actMatT (matS 5) l`!
    apply drop_via_sym (matS 5) amb_S55_m5
    have hq0_S : pullbackFun (linMapOfMat (matS 5)) q0_m5 = q0_m5 := by
      funext x; simp only [pullbackFun, q0_m5, mulOutFun, boolFunToZ2]
      rw [polyMulF2Asym_symS 5 x]
    have hlin_S : pullbackFun (linMapOfMat (matS 5)) (linForm (maskOfNat 10 l)) =
        linForm (maskOfNat 10 (actMatT (matS 5) l)) := by
      funext x; exact dot_linMapOfMat_eq_actMatT (matS 5) l x
    have hwS : pullbackFun (linMapOfMat (matS 5)) w =
        q0_m5 + linForm (maskOfNat 10 (actMatT (matS 5) l)) + constFun c := by
      rw [hw_eq, pullbackFun_add, pullbackFun_add, hq0_S, hlin_S]; rfl
    have hproj_eq : projCoords coordsA0 (actMatT (matS 5) l ^^^ (if c0 then 32 else 0)) =
        projCoords coordsB0 (l ^^^ (if c0 then 1 else 0)) := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 9
      · rw [testBit_projCoords (j := ⟨k, hk⟩), testBit_projCoords (j := ⟨k, hk⟩)]
        simp only [Nat.testBit_xor]
        have hSbit : ∀ i : Fin 10, (actMatT (matS 5) l).testBit i.val = l.testBit (if i.val < 5 then i.val + 5 else i.val - 5) := fun i => by
          apply boolToZ2_inj; rw [testBit_actMatT]
          by_cases hi : i.val < 5
          · rw [ite_eq_left hi, Finset.sum_eq_single (⟨i.val + 5, by omega⟩ : Fin 10)]
            · simp [matS, show ¬ (i.val + 5 < 5) by omega]
            · intro j _ hj; have hne : ¬ (matS 5 j i = true) := by
                unfold matS; split_ifs with hj5
                · simp; omega
                · simp; intro h; exact hj (Fin.ext (by dsimp only; omega))
              simp [Bool.eq_false_iff.mpr hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hi, Finset.sum_eq_single (⟨i.val - 5, by omega⟩ : Fin 10)]
            · simp [matS, show i.val - 5 < 5 by omega, show 5 + (i.val - 5) = i.val by omega]
            · intro j _ hj; have hne : ¬ (matS 5 j i = true) := by
                unfold matS; split_ifs with hj5
                · simp; intro h; exact hj (Fin.ext (by dsimp only; omega))
                · simp; omega
              simp [Bool.eq_false_iff.mpr hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hSbit (coordsA0 ⟨k, hk⟩)]
        have hstep : ∀ j : Fin 9,
            (l.testBit (if (coordsA0 j).val < 5 then (coordsA0 j).val + 5 else (coordsA0 j).val - 5) ^^
              (if c0 then (32 : ℕ) else 0).testBit (coordsA0 j).val) =
            (l.testBit (coordsB0 j).val ^^ (if c0 then (1 : ℕ) else 0).testBit (coordsB0 j).val) := by
          intro j; fin_cases j <;> cases c0 <;>
            (simp only [coordsA0, coordsB0]; exact congrArg₂ xor (congrArg l.testBit (by decide)) (by decide))
        exact hstep ⟨k, hk⟩
      · rw [Nat.testBit_lt_two_pow ((projCoords_lt coordsA0 _).trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ k))),
            Nat.testBit_lt_two_pow ((projCoords_lt coordsB0 _).trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ k)))]
    refine hA0_case (pullbackFun (linMapOfMat (matS 5)) u) (pullbackFun (linMapOfMat (matS 5)) v)
      (pullbackFun (linMapOfMat (matS 5)) w) (actMatT (matS 5) l) c c0
      (pullback_matSym_mem_vstar (matS 5) amb_S55_m5 hu)
      (pullback_matSym_mem_vstar (matS 5) amb_S55_m5 hv)
      (by rcases hw_mem with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (pullbackFun_add _ _ _)))
      hwS (by rw [hproj_eq]; exact hcov)

/-- Helper: drop-by-1 when `w ∈ {u, v, u + v}` has quadratic part `q0_m5 + q8_m5` (Q-Orb 3)! -/
private theorem drop_of_q08_factor {u v : F2Fun 10}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2 5)))
    (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 5)))
    {w : F2Fun 10} (hw_mem : w = u ∨ w = v ∨ w = u + v)
    {l : ℕ} (hl : l < 1024) {c : ZMod 2}
    (hw_eq : w = (q0_m5 + q8_m5) + linForm (maskOfNat 10 l) + constFun c) :
    ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
      IsAffineMap φ ∧
      pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
      IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
  have hK1_case : ∀ (u' v' w' : F2Fun 10) (l' : ℕ) (c' : ZMod 2) (c0 c4 : Bool),
      u' ∈ rk2Closure (ambientSubspace (polyMulF2 5)) →
      v' ∈ rk2Closure (ambientSubspace (polyMulF2 5)) →
      (w' = u' ∨ w' = v' ∨ w' = u' + v') →
      w' = (q0_m5 + q8_m5) + linForm (maskOfNat 10 l') + constFun c' →
      let hp := projCoords coordsK1 (l' ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0))
      (hp = 0 ∨ isHypSealed 4 4 7 rfl hp) →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u' * v') ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
    intro u' v' w' l' c' c0 c4 hu' hv' hw'm hw'eq hp hcov
    obtain ⟨c1, hpb⟩ := pullback_q08_embedK1 c0 c4 l' c'
    rw [← hw'eq] at hpb
    rcases hcov with hp0 | hpSeal
    · refine ⟨8, embedK1 c0 c4, isAffineMap_embedK1 c0 c4, ?_, ?_⟩
      · have hconst : pullbackFun (embedK1 c0 c4) w' = constFun c1 := by
          rw [hpb]; change linForm (maskOfNat 8 hp) + constFun c1 = constFun c1; rw [hp0]
          have : maskOfNat 8 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
          rw [this, linForm_zero, zero_add]
        refine pullback_prod_mem_rk2Closure_of_const (isAffineMap_embedK1 c0 c4) hu' hv' ?_
        rcases hw'm with rfl | rfl | rfl
        · exact Or.inl ⟨c1, hconst⟩
        · exact Or.inr (Or.inl ⟨c1, hconst⟩)
        · exact Or.inr (Or.inr ⟨c1, hconst⟩)
      · rw [ambientSubspace_embedK1 c0 c4]; exact MulMCFiniteLadder.Mul5.Shard6.sealed_self_m44
    · by_cases hp0 : hp = 0
      · refine ⟨8, embedK1 c0 c4, isAffineMap_embedK1 c0 c4, ?_, ?_⟩
        · have hconst : pullbackFun (embedK1 c0 c4) w' = constFun c1 := by
            rw [hpb]; change linForm (maskOfNat 8 hp) + constFun c1 = constFun c1; rw [hp0]
            have : maskOfNat 8 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
            rw [this, linForm_zero, zero_add]
          refine pullback_prod_mem_rk2Closure_of_const (isAffineMap_embedK1 c0 c4) hu' hv' ?_
          rcases hw'm with rfl | rfl | rfl
          · exact Or.inl ⟨c1, hconst⟩
          · exact Or.inr (Or.inl ⟨c1, hconst⟩)
          · exact Or.inr (Or.inr ⟨c1, hconst⟩)
        · rw [ambientSubspace_embedK1 c0 c4]; exact MulMCFiniteLadder.Mul5.Shard6.sealed_self_m44
      · have hp_lt : hp < 2 ^ 8 := projCoords_lt coordsK1 _
        have hex_p : ∃ p : Fin 8, hp.testBit p.val = true := by
          by_contra hno; push Not at hno
          apply hp0; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit]
          by_cases hk : k < 8
          · exact Bool.eq_false_iff.mpr (hno ⟨k, hk⟩)
          · exact Nat.testBit_lt_two_pow (hp_lt.trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k)))
        obtain ⟨p, hpp⟩ := hex_p
        let c_b : Bool := z2ToBool c1
        let hpMap : (Fin 7 → Bool) → (Fin 8 → Bool) := hyperplaneParam (fun i => hp.testBit i.val) p c_b
        let φ : (Fin 7 → Bool) → (Fin 10 → Bool) := fun z => embedK1 c0 c4 (hpMap z)
        have hhp_aff : IsAffineMap hpMap := isAffineMap_hyperplaneParam _ p c_b
        have hφ_aff : IsAffineMap φ := fun k => comp_mem_affineSubspace_of_affine hpMap hhp_aff (isAffineMap_embedK1 c0 c4 k)
        have hconst0 : pullbackFun φ w' = constFun 0 := by
          funext z
          have h1 := congrFun hpb (hpMap z)
          change pullbackFun (embedK1 c0 c4) w' (hpMap z) = _ at h1
          change pullbackFun (embedK1 c0 c4) w' (hpMap z) = 0
          rw [h1]; simp only [Pi.add_apply, linForm, maskOfNat, constFun]
          have hdot := hyperplaneParam_dot_eq (fun i => hp.testBit i.val) p hpp c_b z
          rw [hdot, show boolToZ2 c_b = c1 from boolToZ2_z2ToBool c1, z2_add_self]
        have hamb_eq : ambientSubspace (fun z => polyMulF2 5 (φ z)) =
            ambientSubspace (fun z => polyMulF2Asym 4 4 (hyperplaneParam (fun i => hp.testBit i.val) p false z)) := by
          change ambientSubspace (fun z => (fun y => polyMulF2 5 (embedK1 c0 c4 y)) (hpMap z)) = _
          rw [ambientSubspace_comp_eq (fun y => polyMulF2 5 (embedK1 c0 c4 y)) hhp_aff, ambientSubspace_embedK1 c0 c4,
              ← ambientSubspace_comp_eq (polyMulF2Asym 4 4) hhp_aff]
          exact ambientSubspace_hyperplane_shift (polyMulF2Asym 4 4) (ambientSubspace_mulAsym_le_polySubspace 4 4) _ p c_b
        refine ⟨7, φ, hφ_aff, ?_, ?_⟩
        · refine pullback_prod_mem_rk2Closure_of_const hφ_aff hu' hv' ?_
          rcases hw'm with rfl | rfl | rfl
          · exact Or.inl ⟨0, hconst0⟩
          · exact Or.inr (Or.inl ⟨0, hconst0⟩)
          · exact Or.inr (Or.inr ⟨0, hconst0⟩)
        · rw [hamb_eq]; exact hpSeal p hpp
  obtain ⟨useK2, c0, c4, hcov⟩ := mul44_q3_cover hl
  cases useK2
  · exact hK1_case u v w l c c0 c4 hu hv hw_mem hw_eq hcov
  · -- `useK2 = true`: apply `symS 5` (which fixes `q0 + q8`!) then `symS 4` on the `Mul_4` hyperplane!
    apply drop_via_sym (matS 5) amb_S55_m5
    have hq08_S : pullbackFun (linMapOfMat (matS 5)) (q0_m5 + q8_m5) = q0_m5 + q8_m5 := by
      funext x; simp only [pullbackFun, Pi.add_apply, q0_m5, q8_m5, mulOutFun, boolFunToZ2]
      rw [polyMulF2Asym_symS 5 x]
    have hlin_S : pullbackFun (linMapOfMat (matS 5)) (linForm (maskOfNat 10 l)) =
        linForm (maskOfNat 10 (actMatT (matS 5) l)) := by
      funext x; exact dot_linMapOfMat_eq_actMatT (matS 5) l x
    have hwS : pullbackFun (linMapOfMat (matS 5)) w =
        (q0_m5 + q8_m5) + linForm (maskOfNat 10 (actMatT (matS 5) l)) + constFun c := by
      rw [hw_eq, pullbackFun_add, pullbackFun_add, hq08_S, hlin_S]; rfl
    have hproj_eq : projCoords coordsK1 (actMatT (matS 5) l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0)) =
        actMatT (matS 4) (projCoords coordsK2 (l ^^^ (if c0 then 1 else 0) ^^^ (if c4 then 512 else 0))) := by
      have hSbit5 : ∀ i : Fin 10, (actMatT (matS 5) l).testBit i.val = l.testBit (if i.val < 5 then i.val + 5 else i.val - 5) := fun i => by
        apply boolToZ2_inj; rw [testBit_actMatT]
        by_cases hi : i.val < 5
        · rw [ite_eq_left hi, Finset.sum_eq_single (⟨i.val + 5, by omega⟩ : Fin 10)]
          · simp [matS, show ¬ (i.val + 5 < 5) by omega]
          · intro j _ hj; have hne : ¬ (matS 5 j i = true) := by
              unfold matS; split_ifs with hj5
              · simp; omega
              · simp; intro h; exact hj (Fin.ext (by dsimp only; omega))
            simp [Bool.eq_false_iff.mpr hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hi, Finset.sum_eq_single (⟨i.val - 5, by omega⟩ : Fin 10)]
          · simp [matS, show i.val - 5 < 5 by omega, show 5 + (i.val - 5) = i.val by omega]
          · intro j _ hj; have hne : ¬ (matS 5 j i = true) := by
              unfold matS; split_ifs with hj5
              · simp; intro h; exact hj (Fin.ext (by dsimp only; omega))
              · simp; omega
            simp [Bool.eq_false_iff.mpr hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hSbit4 : ∀ m (i : Fin 8), (actMatT (matS 4) m).testBit i.val = m.testBit (if i.val < 4 then i.val + 4 else i.val - 4) := fun m i => by
        apply boolToZ2_inj; rw [testBit_actMatT]
        by_cases hi : i.val < 4
        · rw [ite_eq_left hi, Finset.sum_eq_single (⟨i.val + 4, by omega⟩ : Fin 8)]
          · simp [matS, show ¬ (i.val + 4 < 4) by omega]
          · intro j _ hj; have hne : ¬ (matS 4 j i = true) := by
              unfold matS; split_ifs with hj4
              · simp; omega
              · simp; intro h; exact hj (Fin.ext (by dsimp only; omega))
            simp [Bool.eq_false_iff.mpr hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hi, Finset.sum_eq_single (⟨i.val - 4, by omega⟩ : Fin 8)]
          · simp [matS, show i.val - 4 < 4 by omega, show 4 + (i.val - 4) = i.val by omega]
          · intro j _ hj; have hne : ¬ (matS 4 j i = true) := by
              unfold matS; split_ifs with hj4
              · simp; intro h; exact hj (Fin.ext (by dsimp only; omega))
              · simp; omega
            simp [Bool.eq_false_iff.mpr hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hact_lt : ∀ m, actMatT (matS 4) m < 2 ^ 8 := fun m => by
        unfold actMatT
        have hgo : ∀ (ls : List (Fin 8)) (init : ℕ), init < 2 ^ 8 →
            ls.foldl (fun acc j =>
              if (List.finRange 8).foldl (fun b k => if matS 4 k j then xor b (m.testBit k.val) else b) false then
                acc ^^^ (1 <<< j.val) else acc) init < 2 ^ 8 := by
          intro ls; induction ls with
          | nil => intro _ hi; exact hi
          | cons j js ih =>
              intro init hi; rw [List.foldl_cons]; apply ih
              split_ifs
              · exact Nat.xor_lt_two_pow hi (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt)
              · exact hi
        exact hgo _ 0 (Nat.two_pow_pos 8)
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 8
      · have hstep : ∀ j : Fin 8,
            (projCoords coordsK1 (actMatT (matS 5) l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0))).testBit j.val =
            (actMatT (matS 4) (projCoords coordsK2 (l ^^^ (if c0 then 1 else 0) ^^^ (if c4 then 512 else 0)))).testBit j.val := by
          intro j
          rw [testBit_projCoords (j := j), hSbit4 _ j]
          have hidx : (if j.val < 4 then j.val + 4 else j.val - 4) =
              (⟨if j.val < 4 then j.val + 4 else j.val - 4, by split_ifs <;> omega⟩ : Fin 8).val := rfl
          rw [hidx, testBit_projCoords]
          have hcoordsK1_val : ∀ i : Fin 8, (coordsK1 i).val = i.val + 1 := fun _ => rfl
          have hcoordsK2_val : ∀ i : Fin 8, (coordsK2 i).val = if i.val < 4 then i.val else i.val + 2 := fun i => by
            unfold coordsK2; split_ifs <;> rfl
          simp only [Nat.testBit_xor, hSbit5]
          simp only [hcoordsK1_val, hcoordsK2_val]
          fin_cases j <;> cases c0 <;> cases c4 <;>
            exact congrArg₂ xor (congrArg₂ xor (congrArg l.testBit (by decide)) (by decide)) (by decide)
        exact hstep ⟨k, hk⟩
      · rw [Nat.testBit_lt_two_pow ((projCoords_lt coordsK1 _).trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k))),
            Nat.testBit_lt_two_pow ((hact_lt _).trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k)))]
    have hcovS : projCoords coordsK1 (actMatT (matS 5) l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0)) = 0 ∨
        isHypSealed 4 4 7 rfl (projCoords coordsK1 (actMatT (matS 5) l ^^^ (if c0 then 32 else 0) ^^^ (if c4 then 16 else 0))) := by
      rw [hproj_eq]
      rcases hcov with h0 | hs
      · left; unfold projQ3 at h0; simp only [↓reduceIte] at h0; rw [h0]; decide
      · right; exact isHypSealed_of_matSym (matS 4) (by decide +kernel) amb_S44 hs
    refine hK1_case (pullbackFun (linMapOfMat (matS 5)) u) (pullbackFun (linMapOfMat (matS 5)) v)
      (pullbackFun (linMapOfMat (matS 5)) w) (actMatT (matS 5) l) c c0 c4
      (pullback_matSym_mem_vstar (matS 5) amb_S55_m5 hu)
      (pullback_matSym_mem_vstar (matS 5) amb_S55_m5 hv)
      (by rcases hw_mem with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (pullbackFun_add _ _ _)))
      hwS hcovS

private theorem pullback_q8_matR55 : pullbackFun (linMapOfMat (matR 5 5)) q8_m5 = q0_m5 := by
  funext x; simp only [pullbackFun, q8_m5, q0_m5, mulOutFun, boolFunToZ2]
  rw [polyMulF2Asym_linMapOfMat_block (matR 5 5) (moutR 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [Finset.sum_eq_single (0 : Fin 9)]
  · simp [moutR]
  · intro m _ hm; have : m.val ≠ 0 := fun h => hm (Fin.ext h); simp [moutR, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pullback_qS_matP55 : pullbackFun (linMapOfMat (matP 5 5)) qS_m5 = q0_m5 := by
  have hP0 : pullbackFun (linMapOfMat (matP 5 5)) q0_m5 = qS_m5 := by
    funext x; simp only [pullbackFun, q0_m5, qS_m5, mulOutFun, mulQuadMask, boolFunToZ2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [polyMulF2Asym_linMapOfMat_block (matP 5 5) (moutP 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    refine Finset.sum_congr rfl fun m _ => by simp [moutP]
  funext x
  have := congrFun hP0 (linMapOfMat (matP 5 5) x)
  simp only [pullbackFun] at this ⊢
  rw [linMapOfMat_invol (matP 5 5) (by decide +kernel)] at this
  exact this.symm

/-- Main 3-case homomorphism drop-by-1 dispatcher for `polyMulF2 5`! -/
private theorem mul5_homomorphism_drop :
    ∀ u ∈ rk2Closure (ambientSubspace (polyMulF2 5)),
    ∀ v ∈ rk2Closure (ambientSubspace (polyMulF2 5)),
      u * v ∉ ambientSubspace (polyMulF2 5) →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
  intro u hu v hv huv_notA
  obtain ⟨u0, u1, u2, lu, cu, hlu, hu_eq⟩ := mul5_vstar_decomp hu
  obtain ⟨v0, v1, v2, lv, cv, hlv, hv_eq⟩ := mul5_vstar_decomp hv
  -- Helper: Case A (affine factor `w ∈ {u, v, u + v}`)
  have hAffCase : ∀ (w : F2Fun 10) (lw : ℕ) (cw : ZMod 2), lw < 1024 →
      (w = u ∨ w = v ∨ w = u + v) → w = linForm (maskOfNat 10 lw) + constFun cw →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
    intro w lw cw hlw hwm hweq
    have hlw_pos : 0 < lw := by
      by_contra h0; have hlw0 : lw = 0 := by omega
      have hwc : w = constFun cw := by
        rw [hweq, hlw0]; have : maskOfNat 10 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
        rw [this, linForm_zero, zero_add]
      apply huv_notA
      have huA : u ∈ ambientSubspace (polyMulF2 5) := rk2Closure_le le_sup_left hu
      have hvA : v ∈ ambientSubspace (polyMulF2 5) := rk2Closure_le le_sup_left hv
      rcases hwm with rfl | rfl | rfl
      · rw [hwc]; exact Submodule.smul_mem _ cw hvA
      · rw [hwc]; have : u * constFun cw = cw • u := by funext x; simp [constFun, mul_comm]
        rw [this]; exact Submodule.smul_mem _ cw huA
      · have hv_e : v = u + constFun cw := by
          funext x; have h := congrFun hwc x; simp only [Pi.add_apply, constFun] at h ⊢
          calc v x = u x + (u x + v x) := by rw [← add_assoc, z2_add_self, zero_add]
            _ = u x + cw := by rw [h]
        rw [hv_e]
        have hmul : u * (u + constFun cw) = (1 + cw) • u := by
          funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun, Pi.smul_apply, smul_eq_mul]
          have hsq : u x * u x = u x := by rcases z2_eq_0_or_1 (u x) with h | h <;> simp [h]
          calc u x * (u x + cw) = u x * u x + cw * u x := by ring
            _ = (1 + cw) * u x := by rw [hsq]; ring
        rw [hmul]; exact Submodule.smul_mem _ _ huA
    have hex_p : ∃ p : Fin 10, lw.testBit p.val = true := by
      by_contra hno; push Not at hno
      have h0 : lw = 0 := Nat.eq_of_testBit_eq fun k => by
        rw [Nat.zero_testBit]
        by_cases hk : k < 10
        · exact Bool.eq_false_iff.mpr (hno ⟨k, hk⟩)
        · exact Nat.testBit_lt_two_pow (hlw.trans_le (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 10 ≤ k)))
      omega
    obtain ⟨p, hpp⟩ := hex_p
    let c_b : Bool := z2ToBool cw
    let φ : (Fin 9 → Bool) → (Fin 10 → Bool) := hyperplaneParam (fun i => lw.testBit i.val) p c_b
    have hφ : IsAffineMap φ := isAffineMap_hyperplaneParam _ p c_b
    have hconst0 : pullbackFun φ w = constFun 0 := by
      funext y; rw [pullbackFun, hweq]; simp only [Pi.add_apply, linForm, maskOfNat, constFun]
      rw [hyperplaneParam_dot_eq (fun i => lw.testBit i.val) p hpp c_b y,
          show boolToZ2 c_b = cw from boolToZ2_z2ToBool cw, z2_add_self]
    refine ⟨9, φ, hφ, ?_, ?_⟩
    · refine pullback_prod_mem_rk2Closure_of_const hφ hu hv ?_
      rcases hwm with rfl | rfl | rfl
      · exact Or.inl ⟨0, hconst0⟩
      · exact Or.inr (Or.inl ⟨0, hconst0⟩)
      · exact Or.inr (Or.inr ⟨0, hconst0⟩)
    · rw [ambientSubspace_hyperplane_shift (polyMulF2 5) (by simpa [polyMulF2Asym_5_5] using ambientSubspace_mulAsym_le_polySubspace 5 5) _ p c_b]
      simpa [polyMulF2Asym_5_5] using mul5_all_hyp_sealed hlw_pos hlw p hpp
  -- Helper: Case B (weight-1 factor: `q0`, `q8`, or `qS`)
  have hQ8Case : ∀ (w : F2Fun 10) (lw : ℕ) (cw : ZMod 2), lw < 1024 →
      (w = u ∨ w = v ∨ w = u + v) → w = q8_m5 + linForm (maskOfNat 10 lw) + constFun cw →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
    intro w lw cw hlw hwm hweq
    apply drop_via_sym (matR 5 5) amb_R55_m5
    have hlin_R : pullbackFun (linMapOfMat (matR 5 5)) (linForm (maskOfNat 10 lw)) =
        linForm (maskOfNat 10 (actMatT (matR 5 5) lw)) := by
      funext x; exact dot_linMapOfMat_eq_actMatT (matR 5 5) lw x
    have hlt_R : actMatT (matR 5 5) lw < 1024 := by
      unfold actMatT
      have hgo : ∀ (ls : List (Fin 10)) (init : ℕ), init < 2 ^ 10 →
          ls.foldl (fun acc j =>
            if (List.finRange 10).foldl (fun b k => if matR 5 5 k j then xor b (lw.testBit k.val) else b) false then
              acc ^^^ (1 <<< j.val) else acc) init < 2 ^ 10 := by
        intro ls; induction ls with
        | nil => intro _ hi; exact hi
        | cons j js ih =>
            intro init hi; rw [List.foldl_cons]; apply ih
            split_ifs
            · exact Nat.xor_lt_two_pow hi (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt)
            · exact hi
      exact hgo _ 0 (Nat.two_pow_pos 10)
    refine drop_of_q0_factor
      (pullback_matSym_mem_vstar (matR 5 5) amb_R55_m5 hu)
      (pullback_matSym_mem_vstar (matR 5 5) amb_R55_m5 hv)
      (by rcases hwm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (pullbackFun_add _ _ _)))
      hlt_R (by rw [hweq, pullbackFun_add, pullbackFun_add, pullback_q8_matR55, hlin_R]; rfl)
  have hQSCase : ∀ (w : F2Fun 10) (lw : ℕ) (cw : ZMod 2), lw < 1024 →
      (w = u ∨ w = v ∨ w = u + v) → w = qS_m5 + linForm (maskOfNat 10 lw) + constFun cw →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
    intro w lw cw hlw hwm hweq
    apply drop_via_sym (matP 5 5) amb_P55_m5
    have hlin_P : pullbackFun (linMapOfMat (matP 5 5)) (linForm (maskOfNat 10 lw)) =
        linForm (maskOfNat 10 (actMatT (matP 5 5) lw)) := by
      funext x; exact dot_linMapOfMat_eq_actMatT (matP 5 5) lw x
    have hlt_P : actMatT (matP 5 5) lw < 1024 := by
      unfold actMatT
      have hgo : ∀ (ls : List (Fin 10)) (init : ℕ), init < 2 ^ 10 →
          ls.foldl (fun acc j =>
            if (List.finRange 10).foldl (fun b k => if matP 5 5 k j then xor b (lw.testBit k.val) else b) false then
              acc ^^^ (1 <<< j.val) else acc) init < 2 ^ 10 := by
        intro ls; induction ls with
        | nil => intro _ hi; exact hi
        | cons j js ih =>
            intro init hi; rw [List.foldl_cons]; apply ih
            split_ifs
            · exact Nat.xor_lt_two_pow hi (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt)
            · exact hi
      exact hgo _ 0 (Nat.two_pow_pos 10)
    refine drop_of_q0_factor
      (pullback_matSym_mem_vstar (matP 5 5) amb_P55_m5 hu)
      (pullback_matSym_mem_vstar (matP 5 5) amb_P55_m5 hv)
      (by rcases hwm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (pullbackFun_add _ _ _)))
      hlt_P (by rw [hweq, pullbackFun_add, pullbackFun_add, pullback_qS_matP55, hlin_P]; rfl)
  -- Express `u + v` cleanly:
  have huv_eq : u + v =
      (if (u0 ^^ v0) then q0_m5 else 0) + (if (u1 ^^ v1) then q8_m5 else 0) + (if (u2 ^^ v2) then qS_m5 else 0) +
      linForm (maskOfNat 10 (lu ^^^ lv)) + constFun (cu + cv) := by
    rw [hu_eq, hv_eq]
    have hbit : ∀ (a b : Bool) (f : F2Fun 10),
        (if a then f else 0) + (if b then f else 0) = if (a ^^ b) then f else 0 := by
      intro a b f; cases a <;> cases b <;> simp [f2fun_add_self]
    have hlin : linForm (maskOfNat 10 lu) + linForm (maskOfNat 10 lv) = linForm (maskOfNat 10 (lu ^^^ lv)) := by
      funext x; simp only [Pi.add_apply, linForm, maskOfNat, ← Finset.sum_add_distrib, ← add_mul, Nat.testBit_xor]
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      refine Finset.sum_congr rfl fun k _ => by
        cases lu.testBit k.val <;> cases lv.testBit k.val <;> simp [boolToZ2, h11]
    have hconst : constFun (d := 10) cu + constFun cv = constFun (cu + cv) := rfl
    calc ((if u0 then q0_m5 else 0) + (if u1 then q8_m5 else 0) + (if u2 then qS_m5 else 0) + linForm (maskOfNat 10 lu) + constFun cu) +
         ((if v0 then q0_m5 else 0) + (if v1 then q8_m5 else 0) + (if v2 then qS_m5 else 0) + linForm (maskOfNat 10 lv) + constFun cv)
        = ((if u0 then q0_m5 else 0) + (if v0 then q0_m5 else 0)) +
          ((if u1 then q8_m5 else 0) + (if v1 then q8_m5 else 0)) +
          ((if u2 then qS_m5 else 0) + (if v2 then qS_m5 else 0)) +
          (linForm (maskOfNat 10 lu) + linForm (maskOfNat 10 lv)) + (constFun cu + constFun cv) := by ring
      _ = _ := by rw [hbit, hbit, hbit, hlin, hconst]
  have hluv : lu ^^^ lv < 1024 := Nat.xor_lt_two_pow (n := 10) hlu hlv
  -- Exhaustive zero-backtracking dispatch over `(u0, u1, u2, v0, v1, v2) : Bool^6`!
  have hFactor : ∀ (w : F2Fun 10) (lw : ℕ) (cw : ZMod 2) (b0 b1 b2 : Bool),
      lw < 1024 → (w = u ∨ w = v ∨ w = u + v) →
      w = (if b0 then q0_m5 else 0) + (if b1 then q8_m5 else 0) + (if b2 then qS_m5 else 0) +
          linForm (maskOfNat 10 lw) + constFun cw →
      (b2 = false ∨ (b0 = false ∧ b1 = false)) →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 10 → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 5 (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => polyMulF2 5 (φ y))) := by
    intro w lw cw b0 b1 b2 hlw hwm hweq hgood
    cases b0 <;> cases b1 <;> cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hweq
      exact hAffCase w lw cw hlw hwm hweq
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hweq
      exact hQSCase w lw cw hlw hwm hweq
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hweq
      exact hQ8Case w lw cw hlw hwm hweq
    · simp at hgood
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hweq
      exact drop_of_q0_factor hu hv hwm hlw hweq
    · simp at hgood
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hweq
      exact drop_of_q08_factor hu hv hwm hlw hweq
    · simp at hgood
  by_cases hu_good : u2 = false ∨ (u0 = false ∧ u1 = false)
  · exact hFactor u lu cu u0 u1 u2 hlu (Or.inl rfl) hu_eq hu_good
  · by_cases hv_good : v2 = false ∨ (v0 = false ∧ v1 = false)
    · exact hFactor v lv cv v0 v1 v2 hlv (Or.inr (Or.inl rfl)) hv_eq hv_good
    · refine hFactor (u + v) (lu ^^^ lv) (cu + cv) (u0 ^^ v0) (u1 ^^ v1) (u2 ^^ v2) hluv (Or.inr (Or.inr rfl)) huv_eq ?_
      left; cases u2 <;> cases v2 <;> simp_all

/-- **UNCONDITIONAL MULTIPLICATIVE COMPLEXITY LOWER BOUND (`12 ≤ MC(Mul₅)`):**
Every unrestricted-depth `MCCircuit 10 9` computing 5-bit binary polynomial multiplication
`polyMulF2 5` uses at least **12** `AND` gates (`100% Zero-SAT`, kernel-checked)! -/
theorem polyMulF2_5_mc_ge_12 (C : MCCircuit 10 9) (hC : ∀ x, C.eval x = polyMulF2 5 x) :
    12 ≤ C.mcSize := by
  have hfr : Module.finrank (ZMod 2) (ambientSubspace (polyMulF2 5)) = 10 + 1 + 9 :=
    ambientSubspace_mulAsym_finrank (na := 5) (nb := 5) (by omega) (by omega)
  have h := mc_ge_of_homomorphism_drop_by_one (polyMulF2 5)
    (ambientSubspace_mulAsym_le_polySubspace 5 5)
    mul5_not_le_rk2Closure hfr mul5_homomorphism_drop C hC
  omega

/-- **UNCONDITIONAL `B₂` NONLINEAR GATE LOWER BOUND (`12 ≤ C_{B₂}^{nl}(Mul₅)`):**
Every unrestricted-depth `B₂` circuit computing `polyMulF2 5` uses at least **12** nonlinear gates! -/
theorem polyMulF2_5_b2_nonlinear_ge_12 (C : B2Circuit 10 9) (hC : ∀ x, C.eval x = polyMulF2 5 x) :
    12 ≤ C.nonlinearGateCount := by
  have hfr : Module.finrank (ZMod 2) (ambientSubspace (polyMulF2 5)) = 10 + 1 + 9 :=
    ambientSubspace_mulAsym_finrank (na := 5) (nb := 5) (by omega) (by omega)
  have h := b2_nonlinear_ge_of_homomorphism_drop_by_one (polyMulF2 5)
    (ambientSubspace_mulAsym_le_polySubspace 5 5)
    mul5_not_le_rk2Closure hfr mul5_homomorphism_drop C hC
  omega


/-! ## Section 7: Explicit 13-AND Symmetric Montgomery Upper Bound (`MC(Mul₅) ≤ 13`) -/

/-- Bitmasks of the 13 symmetric bilinear Montgomery linear forms for `Mul₅`. -/
def mont5U : Fin 13 → ℕ
  | ⟨0, _⟩ => 27 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 18 | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 24 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 13 | ⟨9, _⟩ => 22
  | ⟨10, _⟩ => 16 | ⟨11, _⟩ => 31 | ⟨12, _⟩ => 2

/-- Output linear combination gate-index lists for the 13-gate symmetric Montgomery `Mul₅` circuit. -/
def mont5OutGates : Fin 9 → List (Fin 13)
  | ⟨0, _⟩ => [1]
  | ⟨1, _⟩ => [1, 6, 12]
  | ⟨2, _⟩ => [2, 4, 6]
  | ⟨3, _⟩ => [0, 1, 2, 3, 7, 8, 9, 11, 12]
  | ⟨4, _⟩ => [1, 5, 6, 7, 8, 9, 10, 11, 12]
  | ⟨5, _⟩ => [0, 2, 4, 6, 9, 10, 11]
  | ⟨6, _⟩ => [2, 3, 7, 9, 12]
  | ⟨7, _⟩ => [5, 7, 10]
  | ⟨8, _⟩ => [10]

/-- Homogeneous `MCAffine w` selecting input wires `offset + i` for `i < n` with `mask.testBit i`. -/
def affineOfMask {w : ℕ} (offset n mask : ℕ) : MCAffine w :=
  ⟨false, fun i => decide (offset ≤ i.val ∧ i.val < offset + n ∧ mask.testBit (i.val - offset))⟩

/-- Homogeneous `MCAffine w` selecting gate wires `offset + g` for `g ∈ gates`. -/
def affineOfGates {w gNum : ℕ} (offset : ℕ) (gates : List (Fin gNum)) : MCAffine w :=
  ⟨false, fun i => decide (offset ≤ i.val ∧ (gates.map Fin.val).contains (i.val - offset))⟩

/-- Depth-1 bilinear `MCProgram` whose `k`-th `AND` gate computes `(u k · A) ∧ (v k · B)`. -/
def mkBilinearProg (na nb : ℕ) (u v : ℕ → ℕ) : (g : ℕ) → MCProgram (na + nb) g
  | 0 => .empty
  | g + 1 => .gate (mkBilinearProg na nb u v g) ⟨affineOfMask 0 na (u g), affineOfMask na nb (v g)⟩

/-- Explicit 13-`AND` symmetric Montgomery `MCCircuit 10 9` computing `polyMulF2 5`. -/
def polyMulF2_5_circuit : MCCircuit 10 9 where
  mcSize := 13
  program := mkBilinearProg 5 5 (fun k => if h : k < 13 then mont5U ⟨k, h⟩ else 0)
    (fun k => if h : k < 13 then mont5U ⟨k, h⟩ else 0) 13
  outputs := fun r => affineOfGates 10 (mont5OutGates r)

private theorem eval_affineOfMask {w : ℕ} (offset n mask : ℕ) (hbound : offset + n ≤ w)
    (wires : Fin w → Bool) :
    boolToZ2 ((affineOfMask (w := w) offset n mask).eval wires) =
      ∑ i : Fin n, if mask.testBit i.val then boolToZ2 (wires ⟨offset + i.val, by omega⟩) else 0 := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfMask
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin n ↪ Fin w := ⟨fun i => ⟨offset + i.val, by omega⟩, fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : offset ≤ offset + i.val := by omega
    have h2 : offset + i.val < offset + n := by omega
    have h3 : offset + i.val - offset = i.val := by omega
    change boolToZ2 (decide (offset ≤ offset + i.val ∧ offset + i.val < offset + n ∧
      mask.testBit (offset + i.val - offset) = true)) * boolToZ2 (wires ⟨offset + i.val, by omega⟩) = _
    rw [h3]
    simp only [h1, h2, true_and]
    cases mask.testBit i.val <;> simp [boolToZ2]
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ k.val < offset + n ∧ mask.testBit (k.val - offset) = true) := by
      rintro ⟨h1, h2, _⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨⟨k.val - offset, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + (k.val - offset) = k.val; omega
    simp [hcond, boolToZ2]

private theorem eval_affineOfGates {w gNum : ℕ} (offset : ℕ) (hbound : offset + gNum ≤ w)
    (gates : List (Fin gNum)) (hnodup : gates.Nodup) (wires : Fin w → Bool) :
    boolToZ2 ((affineOfGates (w := w) offset gates).eval wires) =
      (gates.map (fun g => boolToZ2 (wires ⟨offset + g.val, by omega⟩))).sum := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfGates
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin gNum ↪ Fin w := ⟨fun g => ⟨offset + g.val, by omega⟩, fun g₁ g₂ h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    have hfin : (∑ g : Fin gNum,
        boolToZ2 (decide (offset ≤ (emb g).val ∧ (gates.map Fin.val).contains ((emb g).val - offset) = true)) *
        boolToZ2 (wires (emb g))) =
        ∑ g ∈ gates.toFinset, boolToZ2 (wires (emb g)) := by
      rw [← Finset.sum_subset (Finset.subset_univ gates.toFinset)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        have hmem : g ∈ gates := List.mem_toFinset.mp hg
        have h1 : offset ≤ (emb g).val := by change offset ≤ offset + g.val; omega
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨g, hmem, rfl⟩)
        rw [h2, hc]; simp [h1, boolToZ2]
      · intro g _ hg
        have hnot : g ∉ gates := fun h => hg (List.mem_toFinset.mpr h)
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = false := by
          cases hx : (gates.map Fin.val).contains g.val
          · rfl
          · exfalso
            rcases List.mem_map.mp (List.contains_iff_mem.mp hx) with ⟨g', hg', hval⟩
            exact hnot (Fin.ext hval ▸ hg')
        rw [h2, hc]; simp [boolToZ2]
    rw [hfin, List.sum_toFinset _ hnodup]
    rfl
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ (gates.map Fin.val).contains (k.val - offset) = true) := by
      rintro ⟨h1, hc⟩
      rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨g, _, hval⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨g, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + g.val = k.val; omega
    dsimp only
    rw [decide_eq_false hcond]; simp [boolToZ2]

private theorem mkBilinearProg_allWires_lt (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < na + nb),
      (mkBilinearProg na nb u v g).allWires x ⟨k, by omega⟩ = x ⟨k, hk⟩
  | 0, k, hk => rfl
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      have hcast : (⟨k, show k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
          Fin.castSucc (⟨k, show k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mkBilinearProg_allWires_lt na nb u v x g k hk

private theorem mkBilinearProg_allWires_gate (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < g),
      boolToZ2 ((mkBilinearProg na nb u v g).allWires x ⟨na + nb + k, by omega⟩) =
        (∑ i : Fin na, if (u k).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
        (∑ j : Fin nb, if (v k).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      by_cases hlt : k < g
      · have hcast : (⟨na + nb + k, show na + nb + k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
            Fin.castSucc (⟨na + nb + k, show na + nb + k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        exact mkBilinearProg_allWires_gate na nb u v x g k hlt
      · have heq : k = g := by omega
        subst heq
        have hlast : (⟨na + nb + k, show na + nb + k < na + nb + (k + 1) by omega⟩ : Fin (na + nb + (k + 1))) =
            Fin.last (na + nb + k) := Fin.ext rfl
        rw [hlast]
        have hsnoc : Fin.snoc (α := fun _ => Bool) ((mkBilinearProg na nb u v k).allWires x)
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x))
            (Fin.last (na + nb + k)) =
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x)) :=
          Fin.snoc_last _ _
        rw [hsnoc, boolToZ2_and,
            eval_affineOfMask (w := na + nb + k) 0 na (u k) (by omega),
            eval_affineOfMask (w := na + nb + k) na nb (v k) (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hw := mkBilinearProg_allWires_lt na nb u v x k (0 + i.val) (by omega)
          have hfi : (⟨0 + i.val, by omega⟩ : Fin (na + nb)) = Fin.castAdd nb i := Fin.ext (by simp)
          rw [hw, hfi]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hw := mkBilinearProg_allWires_lt na nb u v x k (na + j.val) (by omega)
          have hfj : (⟨na + j.val, by omega⟩ : Fin (na + nb)) = Fin.natAdd na j := Fin.ext (by simp)
          rw [hw, hfj]

private theorem mont5_bilinear_check :
    ∀ (r : Fin 9) (i j : Fin 5),
      ((mont5OutGates r).map (fun g =>
        if (mont5U g).testBit i.val && (mont5U g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0 := by
  decide +kernel

private theorem mont5_nodup : ∀ r : Fin 9, (mont5OutGates r).Nodup := by decide +kernel

/-- **Explicit 13-`AND` Montgomery Upper Bound (`polyMulF2_5_mc_le_13`):**
`polyMulF2_5_circuit` computes `polyMulF2 5` identically in `13` `AND` gates, bracketing
unrestricted multiplicative complexity to **`12 ≤ MC(Mul₅) ≤ 13`**! -/
theorem polyMulF2_5_mc_le_13 :
    ∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2 5 x := by
  refine ⟨polyMulF2_5_circuit, le_rfl, fun x => funext fun r => ?_⟩
  apply boolToZ2_inj
  let uFn : ℕ → ℕ := fun k => if h : k < 13 then mont5U ⟨k, h⟩ else 0
  let P : MCProgram (5 + 5) 13 := mkBilinearProg 5 5 uFn uFn 13
  have hgate : ∀ g : Fin 13,
      boolToZ2 (P.allWires x ⟨10 + g.val, by omega⟩) =
      (∑ i : Fin 5, if (mont5U g).testBit i.val then boolToZ2 (x (Fin.castAdd 5 i)) else 0) *
      (∑ j : Fin 5, if (mont5U g).testBit j.val then boolToZ2 (x (Fin.natAdd 5 j)) else 0) := by
    intro g
    have hg := mkBilinearProg_allWires_gate 5 5 uFn uFn x 13 g.val g.isLt
    simpa only [uFn, g.isLt, ↓reduceDIte] using hg
  have hout : boolToZ2 (polyMulF2_5_circuit.eval x r) =
      ((mont5OutGates r).map (fun g => boolToZ2 (P.allWires x ⟨10 + g.val, by omega⟩))).sum :=
    eval_affineOfGates (w := 10 + 13) 10 (by omega) (mont5OutGates r) (mont5_nodup r) (P.allWires x)
  rw [hout]
  have hmap : ∀ (l : List (Fin 13)),
      (l.map (fun g => boolToZ2 (P.allWires x ⟨10 + g.val, by omega⟩))).sum =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (l.map (fun g => if (mont5U g).testBit i.val && (mont5U g).testBit j.val then (1 : ZMod 2) else 0)).sum *
        (boolToZ2 (x (Fin.castAdd 5 i)) * boolToZ2 (x (Fin.natAdd 5 j))) := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        rw [List.map_cons, List.sum_cons, ih, hgate g]
        have hterm :
            (∑ i : Fin 5, if (mont5U g).testBit i.val then boolToZ2 (x (Fin.castAdd 5 i)) else 0) *
            (∑ j : Fin 5, if (mont5U g).testBit j.val then boolToZ2 (x (Fin.natAdd 5 j)) else 0) =
            ∑ i : Fin 5, ∑ j : Fin 5,
              (if (mont5U g).testBit i.val && (mont5U g).testBit j.val then (1 : ZMod 2) else 0) *
              (boolToZ2 (x (Fin.castAdd 5 i)) * boolToZ2 (x (Fin.natAdd 5 j))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (mont5U g).testBit i.val <;> cases (mont5U g).testBit j.val <;> simp
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [List.map_cons, List.sum_cons, add_mul]
  rw [hmap]
  simp_rw [mont5_bilinear_check r]
  simp only [polyMulF2, boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp



end MulMCFiniteLadder.Mul5.Floor
