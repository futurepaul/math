module

public import MulMCFiniteLadder.Mul5.CleanTier1Engine
public import MulMCFiniteLadder.Mul5.GenFastBase

/-!
# General Zero-SAT One-Slack Engine (`Mul5GenZeroSATEngine`)

Unconditional, 100% Zero-SAT Lean 4 engine covering ALL **38 / 161** remaining Mission-2 orbits:
- `23` Shared-`Q_trap` non-clean Tier-1 orbits (`dim Q* ∈ {3, 4, 5}` or degenerate `Q*` planes),
- `13` Pure-closed Tier-2 `profile_qtrap` orbits (`max dim Q_trap = 7`),
- `2` Pure-closed Tier-3 `l1_refined_qtrap` orbits (`Mul_4` hyperplanes `0x14, 0x1a` at `q₂ = 1`).

All certificate checks use kernel reduction without an external solver.
Every residue check across all 38 orbits is certified by uniform Dual `T`-matrices (`tauOfT`),
every Type-F check is pure `deg4` dual-comb or pure rank-2 top-degree hyperplane filter,
and every linear system is certified by exact RREF dual-comb witnesses (`RrefWit`).
-/

@[expose] public section


namespace MulMCFiniteLadder.Mul5.GenZeroSATEngine

open MulMCFiniteLadder hiding z2_add_self
open MulMCFiniteLadder.Mul5.Core
open MulMCFiniteLadder.Mul5.ZeroSATBase
open MulMCFiniteLadder.Mul5.CleanTier1Engine hiding anfCoeffAt_pair_eq_altMat
open MulMCFiniteLadder.Mul5.GenFastBase

set_option maxHeartbeats 400000

private theorem constFun_mem_polySubspace {d : ℕ} (c : ZMod 2) :
    constFun c ∈ polySubspace d 0 := by
  have heq : constFun c = c • monomialEvalZ2 (∅ : Finset (Fin d)) := by
    funext x; simp [constFun, monomialEvalZ2]
  rw [heq]; exact Submodule.smul_mem _ c (monomialEvalZ2_mem_polySubspace (by simp))

private theorem mem_polySubspace_iff_anfCoeffAt {d k : ℕ} {f : F2Fun d} :
    f ∈ polySubspace d k ↔ ∀ S : Finset (Fin d), k < S.card → anfCoeffAt S f = 0 := by
  rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
  constructor
  · intro h S hgt
    rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2]
    by_contra hne; exact absurd (h S hne) (by omega)
  · intro h S hne
    by_contra hgt
    have hz := h S (by omega)
    rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
    exact hne hz

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (l : List α) (k : ℕ) (p : α × ℕ), p ∈ l.zipIdx k → p.1 ∈ l
  | [], _, _, h => by simp at h
  | a :: tl, k, p, h => by
      simp only [List.zipIdx_cons, List.mem_cons] at h
      rcases h with rfl | ht
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx tl (k + 1) p ht)

private theorem exists_of_findSome?_eq_some {α β : Type} {f : α → Option β} {b : β} :
    ∀ {l : List α}, l.findSome? f = some b → ∃ a ∈ l, f a = some b
  | [], h => by simp at h
  | a :: tl, h => by
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | none =>
          rw [hfa] at h; obtain ⟨x, hxm, hfx⟩ := exists_of_findSome?_eq_some h
          exact ⟨x, List.mem_cons_of_mem _ hxm, hfx⟩
      | some y =>
          rw [hfa] at h; exact ⟨a, List.mem_cons_self .., by rw [hfa, Option.some.inj h]⟩

/-! ## Section 1: General Basis Masks, Exact Degree-2 ANF Masks, & Hyperplane Restriction -/

/-- XOR-combination of basis masks `B : Fin k → ℕ` selected by bitmask `u : ℕ`. -/
def basisMask {k : ℕ} (B : Fin k → ℕ) (u : ℕ) : ℕ :=
  (List.finRange k).foldl (fun acc j => if u.testBit j.val then acc ^^^ B j else acc) 0

private theorem xor_ite_step_gen (b1 b2 : Bool) (i1 i2 m : ℕ) :
    (if xor b1 b2 then (i1 ^^^ i2) ^^^ m else i1 ^^^ i2) =
    (if b1 then i1 ^^^ m else i1) ^^^ (if b2 then i2 ^^^ m else i2) := by
  apply Nat.eq_of_testBit_eq; intro t
  cases b1 <;> cases b2 <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor]
  all_goals (cases i1.testBit t <;> cases i2.testBit t <;> cases m.testBit t <;> rfl)

theorem basisMask_zero {k : ℕ} (B : Fin k → ℕ) : basisMask B 0 = 0 := by
  unfold basisMask
  have h : ∀ l : List (Fin k),
      l.foldl (fun acc j => if (0 : ℕ).testBit j.val then acc ^^^ B j else acc) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp
  exact h _

theorem basisMask_xor {k : ℕ} (B : Fin k → ℕ) (u₁ u₂ : ℕ) :
    basisMask B (u₁ ^^^ u₂) = basisMask B u₁ ^^^ basisMask B u₂ := by
  unfold basisMask
  have hfold : ∀ (l : List (Fin k)) (i1 i2 : ℕ),
      l.foldl (fun acc j => if (u₁ ^^^ u₂).testBit j.val then acc ^^^ B j else acc) (i1 ^^^ i2) =
      l.foldl (fun acc j => if u₁.testBit j.val then acc ^^^ B j else acc) i1 ^^^
      l.foldl (fun acc j => if u₂.testBit j.val then acc ^^^ B j else acc) i2 := by
    intro l; induction l with
    | nil => intro i1 i2; rfl
    | cons j js ih =>
        intro i1 i2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        have hstep :
            (if (u₁ ^^^ u₂).testBit j.val then (i1 ^^^ i2) ^^^ B j else i1 ^^^ i2) =
            (if u₁.testBit j.val then i1 ^^^ B j else i1) ^^^
            (if u₂.testBit j.val then i2 ^^^ B j else i2) := by
          rw [Nat.testBit_xor]; exact xor_ite_step_gen _ _ _ _ _
        rw [hstep]; exact ih _ _
  simpa using hfold (List.finRange k) 0 0

theorem basisMask_single {k : ℕ} (B : Fin k → ℕ) (i : Fin k) :
    basisMask B (1 <<< i.val) = B i := by
  unfold basisMask
  have hfold : ∀ (l : List (Fin k)) (init : ℕ), l.Nodup →
      l.foldl (fun acc j => if (1 <<< i.val).testBit j.val then acc ^^^ B j else acc) init =
      if i ∈ l then init ^^^ B i else init := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons j js ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases hj : j = i
        · subst hj
          have ht : (1 <<< j.val).testBit j.val = true := by rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
          simp [ht, hnd.1]
        · have hf : (1 <<< i.val).testBit j.val = false := by
            rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_false (fun h => hj (Fin.ext h.symm))
          simp [hf, Ne.symm hj]
  rw [hfold (List.finRange k) 0 (List.nodup_finRange k)]
  simp [List.mem_finRange]

theorem qCombMask_basisMask_eq_fold {r₁ k : ℕ} (qms : Fin r₁ → ℕ) (B : Fin k → ℕ)
    (u : ℕ) (hu : u < 2 ^ k) :
    qCombMask qms (basisMask B u) =
      (List.range k).foldl
        (fun acc b => if u.testBit b then acc ^^^ (if h : b < k then qCombMask qms (B ⟨b, h⟩) else 0) else acc) 0 := by
  have hpow : ∀ m : ℕ, m ≤ k →
      (List.range m).foldl
        (fun acc b => if u.testBit b then acc ^^^ (if h : b < k then qCombMask qms (B ⟨b, h⟩) else 0) else acc) 0 =
      qCombMask qms (basisMask B (u % 2 ^ m)) := by
    intro m; induction m with
    | zero => intro _; simp [Nat.mod_one, basisMask_zero, qCombMask_zero]
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hmod : u % 2 ^ (m + 1) = (u % 2 ^ m) ^^^ (if u.testBit m then 1 <<< m else 0) := by
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
          by_cases hlt : t < m
          · have hlt1 : t < m + 1 := by omega
            have hne : m ≠ t := by omega
            cases u.testBit m <;> simp [hlt, hlt1, Nat.one_shiftLeft, hne]
          · by_cases heq : t = m
            · subst heq; have hlt1 : t < t + 1 := by omega
              cases u.testBit t <;> simp [hlt1, Nat.one_shiftLeft]
            · have hge1 : ¬ t < m + 1 := by omega
              have hne : m ≠ t := by omega
              cases u.testBit m <;> simp [hlt, hge1, Nat.one_shiftLeft, hne]
        rw [hmod, basisMask_xor, qCombMask_xor]
        cases u.testBit m
        · simp [basisMask_zero, qCombMask_zero]
        · have hmk : m < k := by omega
          simp only [↓reduceIte, hmk, ↓reduceDIte]
          congr 1; rw [show (1 <<< m) = (1 <<< (⟨m, hmk⟩ : Fin k).val) from rfl, basisMask_single]
  have h := hpow k le_rfl
  rw [Nat.mod_eq_of_lt hu] at h; exact h.symm

/-- Exact bitmask of the degree-2 ANF of `quadFunOfMask d q * linForm (maskOfNat d w)`. -/
def deg2QLinMask (d q w : ℕ) : ℕ :=
  (List.range d).foldl (fun acc i =>
    (List.range (d - (i + 1))).foldl (fun acc2 off =>
      let j := i + 1 + off
      if q.testBit (pairIdx d i j) && xor (w.testBit i) (w.testBit j) then
        acc2 ^^^ (1 <<< pairIdx d i j)
      else acc2) acc) 0

theorem testBit_deg2QLinMask {d q w i j : ℕ} (hij : i < j) (hj : j < d) :
    (deg2QLinMask d q w).testBit (pairIdx d i j) =
      (q.testBit (pairIdx d i j) && xor (w.testBit i) (w.testBit j)) := by
  unfold deg2QLinMask
  have hinner : ∀ (a : ℕ) (lj : List ℕ) (init : ℕ), lj.Nodup →
      (∀ off ∈ lj, a + 1 + off < d) →
      (lj.foldl (fun acc2 off =>
        let b := a + 1 + off
        if q.testBit (pairIdx d a b) && xor (w.testBit a) (w.testBit b) then
          acc2 ^^^ (1 <<< pairIdx d a b)
        else acc2) init).testBit (pairIdx d i j) =
      xor (init.testBit (pairIdx d i j))
        (decide (a = i ∧ j - (i + 1) ∈ lj) &&
          (q.testBit (pairIdx d i j) && xor (w.testBit i) (w.testBit j))) := by
    intro a lj; induction lj with
    | nil => intro init _ _; simp
    | cons off offs ih =>
        intro init hnd hmem
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))]
        have hlt_b : a + 1 + off < d := hmem off (List.mem_cons_self ..)
        have hidx_eq : pairIdx d a (a + 1 + off) = pairIdx d i j ↔ a = i ∧ off = j - (i + 1) := by
          constructor
          · intro he
            have h2 := pairIdx_inj (by omega) hlt_b hij hj he
            exact ⟨h2.1, by omega⟩
          · rintro ⟨rfl, rfl⟩; congr 1; omega
        by_cases hhit : a = i ∧ off = j - (i + 1)
        · rcases hhit with ⟨hai, hoff⟩
          subst hai; subst hoff
          have hnot : j - (a + 1) ∉ offs := hnd.1
          have hb_eq : a + 1 + (j - (a + 1)) = j := by omega
          simp only [hb_eq, List.mem_cons, true_or, and_true, hnot, and_false, decide_true,
            decide_false, Bool.false_and, Bool.xor_false, Bool.true_and]
          split_ifs with hc
          · rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
            simp [hc]
          · simp [hc]
        · have hne_idx : pairIdx d a (a + 1 + off) ≠ pairIdx d i j := fun h => hhit (hidx_eq.mp h)
          have hbit_same :
              (if q.testBit (pairIdx d a (a + 1 + off)) && xor (w.testBit a) (w.testBit (a + 1 + off)) then
                init ^^^ (1 <<< pairIdx d a (a + 1 + off)) else init).testBit (pairIdx d i j) =
              init.testBit (pairIdx d i j) := by
            split_ifs
            · rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
              simp [hne_idx]
            · rfl
          rw [hbit_same]
          have hmem_iff : (a = i ∧ j - (i + 1) ∈ off :: offs) ↔ (a = i ∧ j - (i + 1) ∈ offs) := by
            simp only [List.mem_cons]; constructor
            · rintro ⟨rfl, rfl | hm⟩; exact absurd ⟨rfl, rfl⟩ hhit; exact ⟨rfl, hm⟩
            · rintro ⟨rfl, hm⟩; exact ⟨rfl, Or.inr hm⟩
          rw [decide_eq_decide.mpr hmem_iff]
  have houter : ∀ (li : List ℕ) (init : ℕ), li.Nodup → (∀ a ∈ li, a < d) →
      (li.foldl (fun acc a =>
        (List.range (d - (a + 1))).foldl (fun acc2 off =>
          let b := a + 1 + off
          if q.testBit (pairIdx d a b) && xor (w.testBit a) (w.testBit b) then
            acc2 ^^^ (1 <<< pairIdx d a b)
          else acc2) acc) init).testBit (pairIdx d i j) =
      xor (init.testBit (pairIdx d i j))
        (decide (i ∈ li) && (q.testBit (pairIdx d i j) && xor (w.testBit i) (w.testBit j))) := by
    intro li; induction li with
    | nil => intro init _ _; simp
    | cons a tl ih =>
        intro init hnd hmem
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx)),
            hinner a (List.range (d - (a + 1))) init List.nodup_range (fun off ho => by rw [List.mem_range] at ho; omega)]
        by_cases hai : a = i
        · subst hai
          have hjmem : j - (a + 1) ∈ List.range (d - (a + 1)) := List.mem_range.mpr (by omega)
          simp [hjmem, hnd.1]
        · have hne : a ≠ i := hai
          have hmem_iff : (i ∈ a :: tl) ↔ (i ∈ tl) := by simp [Ne.symm hne]
          simp [hne, hmem_iff]
  rw [houter (List.range d) 0 List.nodup_range (fun a ha => List.mem_range.mp ha)]
  have hi_mem : i ∈ List.range d := List.mem_range.mpr (by omega)
  simp [hi_mem]

theorem quadBit_deg2QLinMask {d q w : ℕ} {a b : Fin d} :
    quadBit d (deg2QLinMask d q w) a b =
      (quadBit d q a b && xor (w.testBit a.val) (w.testBit b.val)) := by
  unfold quadBit
  by_cases hlt : a.val < b.val
  · simp only [hlt, ↓reduceIte]; exact testBit_deg2QLinMask hlt b.isLt
  · by_cases hgt : b.val < a.val
    · simp only [hlt, hgt, ↓reduceIte, Bool.xor_comm (w.testBit a.val)]
      exact testBit_deg2QLinMask hgt a.isLt
    · simp [hlt, hgt]

theorem quadBit_and (d q₁ q₂ : ℕ) (a b : Fin d) :
    quadBit d (q₁ &&& q₂) a b = (quadBit d q₁ a b && quadBit d q₂ a b) := by
  unfold quadBit; split_ifs <;> simp [Nat.testBit_and]

theorem anfCoeffAt_pair_quadFunOfMask_mul_eq_quadBit {d q₁ q₂ : ℕ} {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) (quadFunOfMask d q₁ * quadFunOfMask d q₂) =
      boolToZ2 (quadBit d (q₁ &&& q₂) a b) := by
  rw [anfCoeffAt_pair_quadFunOfMask_mul hab, quadBit_and]

theorem anfCoeffAt_pair_quadFunOfMask_mul_linForm_eq_quadBit {d q w : ℕ} {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) (quadFunOfMask d q * linForm (maskOfNat d w)) =
      boolToZ2 (quadBit d (deg2QLinMask d q w) a b) := by
  rw [anfCoeffAt_pair_quadFunOfMask_mul_linForm hab, quadBit_deg2QLinMask]

/-- Linear mask obtained by pulling back `linForm (maskOfNat (d+1) l)` along `hyperplaneParam h p false`. -/
def restrictLinToHyp {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (l : ℕ) : ℕ :=
  (List.finRange (d + 1)).foldl (fun acc i =>
    if l.testBit i.val then acc ^^^ origLinMask h p i else acc) 0

theorem pullbackFun_linForm_hyperplaneParam {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (l : ℕ) :
    pullbackFun (hyperplaneParam h p false) (linForm (maskOfNat (d + 1) l)) =
      linForm (maskOfNat d (restrictLinToHyp h p l)) := by
  have hlin_xor : ∀ u v : ℕ, linForm (maskOfNat d (u ^^^ v)) = linForm (maskOfNat d u) + linForm (maskOfNat d v) := by
    intro u v; rw [← linForm_add]; congr 1; funext j; simp [maskOfNat, Nat.testBit_xor, boolToZ2_xor]
  have hfold : ∀ (ls : List (Fin (d + 1))) (init : ℕ), ls.Nodup →
      linForm (maskOfNat d (ls.foldl (fun acc i =>
        if l.testBit i.val then acc ^^^ origLinMask h p i else acc) init)) =
      linForm (maskOfNat d init) +
        ∑ i ∈ ls.toFinset, if l.testBit i.val then linForm (maskOfNat d (origLinMask h p i)) else 0 := by
    intro ls; induction ls with
    | nil => intro init _; simp
    | cons i is ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        cases l.testBit i.val
        · simp
        · simp only [↓reduceIte, hlin_xor]; abel
  unfold restrictLinToHyp
  rw [hfold (List.finRange (d + 1)) 0 (List.nodup_finRange (d + 1))]
  have h0 : linForm (maskOfNat d 0) = 0 := by
    have : maskOfNat d 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
    rw [this, linForm_zero]
  have hfin : (List.finRange (d + 1)).toFinset = Finset.univ := by ext i; simp
  rw [h0, zero_add, hfin]
  funext y
  simp only [pullbackFun, linForm, Finset.sum_apply, maskOfNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : boolToZ2 (hyperplaneParam h p false y i) = linForm (maskOfNat d (origLinMask h p i)) y :=
    hyperplaneParam_coord_eq_linForm h p i y
  rw [hcoord]
  cases l.testBit i.val <;> simp [boolToZ2]

/-- Pure-quadratic mask obtained by pulling back `quadFunOfMask (d+1) qm` along `hyperplaneParam h p false`. -/
def restrictQuadToHyp {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (qm : ℕ) : ℕ :=
  (List.finRange (d + 1)).foldl (fun acc i =>
    (List.finRange (d + 1)).foldl (fun acc2 j =>
      if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
        acc2 ^^^ wedgeQMask d (origLinMask h p i) (origLinMask h p j)
      else acc2) acc) 0

theorem pullbackFun_quadFunOfMask_hyperplaneParam_sub_mem_affine {d : ℕ}
    (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (qm : ℕ) :
    pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) qm) +
      quadFunOfMask d (restrictQuadToHyp h p qm) ∈ affineSubspace d := by
  have hfold_j : ∀ (i : Fin (d + 1)) (ls : List (Fin (d + 1))) (init : ℕ), ls.Nodup →
      quadFunOfMask d (ls.foldl (fun acc2 j =>
        if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
          acc2 ^^^ wedgeQMask d (origLinMask h p i) (origLinMask h p j)
        else acc2) init) =
      quadFunOfMask d init + ∑ j ∈ ls.toFinset,
        if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
          quadFunOfMask d (wedgeQMask d (origLinMask h p i) (origLinMask h p j))
        else 0 := by
    intro i ls; induction ls with
    | nil => intro init _; simp
    | cons j js ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        split_ifs
        · rw [quadFunOfMask_xor]; abel
        · simp
  have hfold_i : ∀ (ls : List (Fin (d + 1))) (init : ℕ), ls.Nodup →
      quadFunOfMask d (ls.foldl (fun acc i =>
        (List.finRange (d + 1)).foldl (fun acc2 j =>
          if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
            acc2 ^^^ wedgeQMask d (origLinMask h p i) (origLinMask h p j)
          else acc2) acc) init) =
      quadFunOfMask d init + ∑ i ∈ ls.toFinset, ∑ j : Fin (d + 1),
        if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
          quadFunOfMask d (wedgeQMask d (origLinMask h p i) (origLinMask h p j))
        else 0 := by
    intro ls; induction ls with
    | nil => intro init _; simp
    | cons i is ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, hfold_j i _ _ (List.nodup_finRange _),
            List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        have hfin : (List.finRange (d + 1)).toFinset = Finset.univ := by ext x; simp
        rw [hfin]; abel
  have hqeq : quadFunOfMask d (restrictQuadToHyp h p qm) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
          quadFunOfMask d (wedgeQMask d (origLinMask h p i) (origLinMask h p j))
        else 0 := by
    unfold restrictQuadToHyp
    rw [hfold_i (List.finRange (d + 1)) 0 (List.nodup_finRange _), quadFunOfMask_zero, zero_add]
    have hfin : (List.finRange (d + 1)).toFinset = Finset.univ := by ext x; simp
    rw [hfin]
  have hpbeq : pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) qm) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i.val < j.val && qm.testBit (pairIdx (d + 1) i.val j.val) then
          linForm (maskOfNat d (origLinMask h p i)) * linForm (maskOfNat d (origLinMask h p j))
        else 0 := by
    funext y
    simp only [pullbackFun, quadFunOfMask_eq_sum_boolToZ2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun he => by subst he; exact Nat.lt_irrefl _ hlt
      simp only [hlt, ↓reduceIte, quadBit, monomialEvalZ2_pair hne,
        hyperplaneParam_coord_eq_linForm]
      cases qm.testBit (pairIdx (d + 1) i.val j.val) <;> simp [boolToZ2]
    · simp [hlt]
  rw [hpbeq, hqeq, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · rw [linForm_mul_linForm_eq_quadFunOfMask_add]
    have hrew : (quadFunOfMask d (wedgeQMask d (origLinMask h p i) (origLinMask h p j)) +
        linForm (maskOfNat d (origLinMask h p i &&& origLinMask h p j))) +
        quadFunOfMask d (wedgeQMask d (origLinMask h p i) (origLinMask h p j)) =
        linForm (maskOfNat d (origLinMask h p i &&& origLinMask h p j)) := by
      funext y; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    rw [hrew]; exact linForm_mem_affineSubspace _
  · rw [add_zero]; exact Submodule.zero_mem _

theorem anfCoeffAt_triple_pullback_qlin {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1))
    (q l : ℕ) {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    anfCoeffAt ({a, b, c} : Finset (Fin d))
      (pullbackFun (hyperplaneParam h p false) (linForm (maskOfNat (d + 1) l) * quadFunOfMask (d + 1) q)) =
    boolToZ2 (deg3QLinBit d (restrictQuadToHyp h p q) (restrictLinToHyp h p l) a b c) := by
  have hmul_pb : pullbackFun (hyperplaneParam h p false) (linForm (maskOfNat (d + 1) l) * quadFunOfMask (d + 1) q) =
      linForm (maskOfNat d (restrictLinToHyp h p l)) *
        pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q) := by
    rw [← pullbackFun_linForm_hyperplaneParam]; rfl
  rw [hmul_pb]
  set qH := quadFunOfMask d (restrictQuadToHyp h p q)
  set lH := linForm (maskOfNat d (restrictLinToHyp h p l))
  have hdiff_p2 : lH * pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q) + qH * lH ∈
      polySubspace d 2 := by
    have hrew : lH * pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q) + qH * lH =
        lH * (pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q) + qH) := by ring
    rw [hrew]
    exact mul_polySubspace_le (by omega)
      (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      (affineSubspace_le_polySubspace le_rfl (pullbackFun_quadFunOfMask_hyperplaneParam_sub_mem_affine h p q))
  have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · omega
    · simp [hbc]
    · simp [hab, hac]
  have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdiff_p2
  rw [map_add, anfCoeffAt_triple_quadFunOfMask_mul_linForm hab hac hbc] at h0
  exact z2_eq_of_add_zero h0

theorem anfCoeffAt_quad_pullback_qq {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1))
    (q₁ q₂ : ℕ) {a b c e : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    anfCoeffAt ({a, b, c, e} : Finset (Fin d))
      (pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂)) =
    boolToZ2 (deg4Bit d (restrictQuadToHyp h p q₁) (restrictQuadToHyp h p q₂) a b c e) := by
  set pb1 := pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q₁)
  set pb2 := pullbackFun (hyperplaneParam h p false) (quadFunOfMask (d + 1) q₂)
  set q1H := quadFunOfMask d (restrictQuadToHyp h p q₁)
  set q2H := quadFunOfMask d (restrictQuadToHyp h p q₂)
  have hdiff_p3 : pb1 * pb2 + q1H * q2H ∈ polySubspace d 3 := by
    have hrew : pb1 * pb2 + q1H * q2H =
        (pb1 + q1H) * pb2 + q1H * (pb2 + q2H) := by
      funext y; simp only [Pi.add_apply, Pi.mul_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    rw [hrew]
    refine Submodule.add_mem _ ?_ ?_
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (pullbackFun_quadFunOfMask_hyperplaneParam_sub_mem_affine h p q₁))
        (pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _) (quadFunOfMask_mem_polySubspace _ _))
    · exact mul_polySubspace_le (by omega)
        (quadFunOfMask_mem_polySubspace _ _)
        (affineSubspace_le_polySubspace le_rfl (pullbackFun_quadFunOfMask_hyperplaneParam_sub_mem_affine h p q₂))
  have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · omega
    · simp [hce]
    · simp [hbc, hbe]
    · simp [hab, hac, hae]
  have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdiff_p3
  rw [map_add, anfCoeffAt_quad_quadFunOfMask_mul hab hac hae hbc hbe hce] at h0
  exact z2_eq_of_add_zero h0

/-- **2-Plane Twin of `typeF_rank2_hyp_deg3_zero` (`typeF_rank2_hyp_deg4_zero`):**
If `g = (Q(q₁) + aff₁) * (Q(q₂) + aff₂)`, `(x₀ + g) * y₀ = f ∈ polySubspace 2`, `f` not rank-2,
`f ≠ y₀`, and `altMat y₀ = altMat (α * β)` (`wedge α β ≠ 0`), then `deg4(q₁|_H, q₂|_H) = 0` on
BOTH `{α · x = 0}` AND `{β · x = 0}`! -/
theorem typeF_rank2_hyp_deg4_zero {d : ℕ}
    {f x₀ y₀ g : F2Fun (d + 1)} {q₁ q₂ α β : ℕ} {pα pβ : Fin (d + 1)}
    (hpα : α.testBit pα.val = true) (hpβ : β.testBit pβ.val = true)
    (hwedge_ne : wedgeQMask (d + 1) α β ≠ 0)
    (hf : f ∈ polySubspace (d + 1) 2)
    (hx₀ : x₀ ∈ polySubspace (d + 1) 2)
    (hy₀ : y₀ ∈ polySubspace (d + 1) 2)
    (halt_y : altMat y₀ = altMat (linForm (maskOfNat (d + 1) α) * linForm (maskOfNat (d + 1) β)))
    (hnot_rk2 : ¬ ∃ a b : F2Fun (d + 1), a ∈ affineSubspace (d + 1) ∧ b ∈ affineSubspace (d + 1) ∧ f = a * b)
    (hfy : f ≠ y₀)
    (hprod_eq : (x₀ + g) * y₀ = f)
    {aff₁ aff₂ : F2Fun (d + 1)} (haff₁ : aff₁ ∈ affineSubspace (d + 1)) (haff₂ : aff₂ ∈ affineSubspace (d + 1))
    (hg_eq : g = (quadFunOfMask (d + 1) q₁ + aff₁) * (quadFunOfMask (d + 1) q₂ + aff₂)) :
    (∀ a b c e : Fin d, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      deg4Bit d (restrictQuadToHyp (fun i => α.testBit i.val) pα q₁)
        (restrictQuadToHyp (fun i => α.testBit i.val) pα q₂) a b c e = false) ∧
    (∀ a b c e : Fin d, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      deg4Bit d (restrictQuadToHyp (fun i => β.testBit i.val) pβ q₁)
        (restrictQuadToHyp (fun i => β.testBit i.val) pβ q₂) a b c e = false) := by
  have hzero : f * (y₀ + 1) = 0 := by
    rw [← hprod_eq]
    funext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
    have h2 := z2_mul_self (y₀ x); have h3 := z2_add_self (y₀ x)
    calc (x₀ x + g x) * y₀ x * (y₀ x + 1) = (x₀ x + g x) * (y₀ x * y₀ x + y₀ x) := by ring
      _ = (x₀ x + g x) * (y₀ x + y₀ x) := by rw [h2]
      _ = 0 := by rw [h3, mul_zero]
  have hαβ : linForm (maskOfNat (d + 1) α) * linForm (maskOfNat (d + 1) β) ∉ affineSubspace (d + 1) := by
    intro haff; apply hwedge_ne; apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
    by_cases ht : t < (d + 1) * ((d + 1) - 1) / 2
    · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
      have halt0 : altMat (linForm (maskOfNat (d + 1) α) * linForm (maskOfNat (d + 1) β)) i j = 0 := by
        rw [altMat_eq_zero_of_affine haff]; rfl
      rw [linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
          altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero, altMat_quadFunOfMask] at halt0
      have hb : quadBit (d + 1) (wedgeQMask (d + 1) α β) i j = false := by simpa [boolToZ2] using halt0
      simpa [quadBit, hij] using hb
    · -- Every bit set by `wedgeQMask (d+1) α β` is `< (d+1)*d/2`!
      have hlt_w : wedgeQMask (d + 1) α β < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) := by
        unfold wedgeQMask
        have hfi : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < d + 1) →
            init < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) →
            l.foldl (fun acc i => (List.range (d + 1 - (i + 1))).foldl (fun acc2 off =>
              let j := i + 1 + off
              if xor (α.testBit i && β.testBit j) (α.testBit j && β.testBit i) then
                acc2 ^^^ (1 <<< pairIdx (d + 1) i j) else acc2) acc) init < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) := by
          intro l; induction l with
          | nil => intro init _ hi; exact hi
          | cons i is ih =>
              intro init hmem hi; rw [List.foldl_cons]
              apply ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
              have hfj : ∀ (lj : List ℕ) (acc : ℕ), (∀ off ∈ lj, i + 1 + off < d + 1) →
                  acc < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) →
                  lj.foldl (fun acc2 off =>
                    let j := i + 1 + off
                    if xor (α.testBit i && β.testBit j) (α.testBit j && β.testBit i) then
                      acc2 ^^^ (1 <<< pairIdx (d + 1) i j) else acc2) acc < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) := by
                intro lj; induction lj with
                | nil => intro acc _ ha; exact ha
                | cons off offs ihj =>
                    intro acc hoff ha; rw [List.foldl_cons]
                    apply ihj _ (fun x hx => hoff x (List.mem_cons_of_mem _ hx))
                    dsimp only; split_ifs
                    · refine Nat.xor_lt_two_pow ha ?_
                      rw [Nat.one_shiftLeft]
                      exact Nat.pow_lt_pow_right (by omega) (pairIdx_lt (by omega) (hoff off (List.mem_cons_self ..)))
                    · exact ha
              exact hfj _ init (fun off hoff => by rw [List.mem_range] at hoff; omega) hi
        exact hfi _ 0 (fun i hi => by rw [List.mem_range] at hi; exact hi) (Nat.two_pow_pos _)
      exact Nat.testBit_lt_two_pow (hlt_w.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  rcases typeF_rank2_hyperplane_deg2 hf hy₀ hαβ halt_y hzero with hrk2 | rfl | ⟨ca, cb, hy1_eq⟩
  · exact absurd hrk2 hnot_rk2
  · exact absurd rfl hfy
  · have hkill_hyp : ∀ (hmask : ℕ) (ph : Fin (d + 1)) (hph : hmask.testBit ph.val = true) (ch : ZMod 2),
        (∀ x : Fin (d + 1) → Bool, linForm (maskOfNat (d + 1) hmask) x = ch → y₀ x = 1) →
        ∀ a b c e : Fin d, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
          deg4Bit d (restrictQuadToHyp (fun i => hmask.testBit i.val) ph q₁)
            (restrictQuadToHyp (fun i => hmask.testBit i.val) ph q₂) a b c e = false := by
      intro hmask ph hph ch hy_on_H a b c e hab hac hae hbc hbe hce
      let φc := hyperplaneParam (fun i => hmask.testBit i.val) ph (z2ToBool ch)
      let φ0 := hyperplaneParam (fun i => hmask.testBit i.val) ph false
      have hg_p2_c : pullbackFun φc g ∈ polySubspace d 2 := by
        have hgeq : pullbackFun φc g = pullbackFun φc (f + x₀) := by
          funext y
          have hdot : linForm (maskOfNat (d + 1) hmask) (φc y) = ch := by
            unfold linForm maskOfNat
            simpa [φc, boolToZ2_z2ToBool] using
              hyperplaneParam_dot_eq (fun i => hmask.testBit i.val) ph hph (z2ToBool ch) y
          have hy1 : y₀ (φc y) = 1 := hy_on_H (φc y) hdot
          have hpe := congrFun hprod_eq (φc y)
          simp only [Pi.mul_apply, Pi.add_apply, hy1, mul_one] at hpe
          change g (φc y) = f (φc y) + x₀ (φc y)
          rw [← hpe, add_comm (x₀ (φc y)) (g (φc y)), add_assoc, z2_add_self, add_zero]
        rw [hgeq]
        exact pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _) (Submodule.add_mem _ hf hx₀)
      have hterm_p3_c : pullbackFun φc (quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂) ∈ polySubspace d 3 := by
        have hrew : quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂ =
            g + (quadFunOfMask (d + 1) q₁ * aff₂ + aff₁ * quadFunOfMask (d + 1) q₂ + aff₁ * aff₂) := by
          rw [hg_eq]; funext x; simp only [Pi.add_apply, Pi.mul_apply]
          have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
        rw [hrew, show pullbackFun φc (_ + _) = pullbackFun φc g + pullbackFun φc _ from rfl]
        refine Submodule.add_mem _ (polySubspace_mono (by omega) hg_p2_c)
          (pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _) ?_)
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace le_rfl haff₂)
        · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl haff₁) (quadFunOfMask_mem_polySubspace _ _)
        · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl haff₁) (affineSubspace_le_polySubspace le_rfl haff₂)
      have hshift_p3 : pullbackFun φ0 (quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂) ∈ polySubspace d 3 := by
        let x0 : Fin (d + 1) → Bool := fun i => if i = ph then z2ToBool ch else false
        have hφ_eq : ∀ y, φc y = xorVec x0 (φ0 y) := fun y => by
          funext i; refine Fin.succAboveCases ph ?_ ?_ i
          · apply boolToZ2_inj
            simp only [φc, φ0, hyperplaneParam, Fin.insertNth_apply_same, boolToZ2_z2ToBool,
              xorVec, x0, ↓reduceIte, boolToZ2_xor]; simp [boolToZ2]
          · intro j; have hne : ph.succAbove j ≠ ph := Fin.succAbove_ne ph j
            simp [φc, φ0, hyperplaneParam, xorVec, x0, hne]
        set a1 := (fun x => quadFunOfMask (d + 1) q₁ (xorVec x0 x)) + quadFunOfMask (d + 1) q₁
        set a2 := (fun x => quadFunOfMask (d + 1) q₂ (xorVec x0 x)) + quadFunOfMask (d + 1) q₂
        have ha1 : a1 ∈ affineSubspace (d + 1) := quad_shift_sub_mem_affine x0 (quadFunOfMask_mem_polySubspace _ _)
        have ha2 : a2 ∈ affineSubspace (d + 1) := quad_shift_sub_mem_affine x0 (quadFunOfMask_mem_polySubspace _ _)
        have hdiff : (fun x => quadFunOfMask (d + 1) q₁ (xorVec x0 x) * quadFunOfMask (d + 1) q₂ (xorVec x0 x)) +
            quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂ ∈ polySubspace (d + 1) 3 := by
          have hrew : (fun x => quadFunOfMask (d + 1) q₁ (xorVec x0 x) * quadFunOfMask (d + 1) q₂ (xorVec x0 x)) +
              quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂ =
              a1 * quadFunOfMask (d + 1) q₂ + quadFunOfMask (d + 1) q₁ * a2 + a1 * a2 := by
            funext x
            have h1x : quadFunOfMask (d + 1) q₁ (xorVec x0 x) = a1 x + quadFunOfMask (d + 1) q₁ x := by
              simp only [a1, Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
            have h2x : quadFunOfMask (d + 1) q₂ (xorVec x0 x) = a2 x + quadFunOfMask (d + 1) q₂ x := by
              simp only [a2, Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
            simp only [Pi.add_apply, Pi.mul_apply, h1x, h2x]
            have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
          rw [hrew]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl ha1) (quadFunOfMask_mem_polySubspace _ _)
          · exact mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace le_rfl ha2)
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl ha1) (affineSubspace_le_polySubspace le_rfl ha2)
        have hpb_eq : pullbackFun φ0 (quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂) =
            pullbackFun φc (quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂) +
            pullbackFun φ0 ((fun x => quadFunOfMask (d + 1) q₁ (xorVec x0 x) * quadFunOfMask (d + 1) q₂ (xorVec x0 x)) +
              quadFunOfMask (d + 1) q₁ * quadFunOfMask (d + 1) q₂) := by
          funext y; simp only [pullbackFun, Pi.add_apply, Pi.mul_apply, hφ_eq y]
          have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
        rw [hpb_eq]
        exact Submodule.add_mem _ hterm_p3_c (pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _) hdiff)
      have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hce]
        · simp [hbc, hbe]
        · simp [hab, hac, hae]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hshift_p3
      rw [anfCoeffAt_quad_pullback_qq _ _ q₁ q₂ hab hac hae hbc hbe hce] at h0
      exact boolToZ2_inj h0
    constructor
    · refine hkill_hyp α pα hpα ca (fun x hx => ?_)
      have h1 := congrFun hy1_eq x
      simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, constFun, hx, z2_add_self, zero_mul] at h1
      exact z2_eq_of_add_zero h1
    · refine hkill_hyp β pβ hpβ cb (fun x hx => ?_)
      have h1 := congrFun hy1_eq x
      simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, constFun, hx, z2_add_self, mul_zero] at h1
      exact z2_eq_of_add_zero h1

/-! ## Section 2: Generic RREF Dual-Comb Solver & Uniform Dual `T`-Matrix Checker -/

/-- One RREF pivot equation certified by a dual-comb `comb : List α` over the linear system's rows. -/
structure PivEq (α : Type) where
  piv : ℕ
  mask : ℕ
  rhs : Bool
  comb : List α

/-- Dual-comb linear-system certificate: either inconsistent (`0 = 1`) or exact affine solution space
`part ⊕ span(kerBasis)` certified by RREF pivot equations! -/
inductive RrefWit (α : Type) where
  | inconsistent (comb : List α)
  | solved (freeVars : List ℕ) (part : ℕ) (kerBasis : List ℕ) (pivEqs : List (PivEq α))

/-- Pure-`Bool` checker for `RrefWit α` over `n_vars` variables. -/
def checkRrefWit {α : Type} (n_vars : ℕ) (rowMask : α → ℕ) (rhs : α → Bool)
    (valid : α → Bool) : RrefWit α → Bool
  | .inconsistent comb =>
      comb.all valid &&
      (comb.foldl (fun acc a => acc ^^^ rowMask a) 0 == 0) &&
      (comb.foldl (fun acc a => xor acc (rhs a)) false == true)
  | .solved freeVars part kerBasis pivEqs =>
      let pivs := pivEqs.map PivEq.piv
      (kerBasis.length == freeVars.length) &&
      decide (part < 2 ^ n_vars) &&
      kerBasis.all (fun kb => decide (kb < 2 ^ n_vars)) &&
      (List.range n_vars).all (fun j => pivs.contains j || freeVars.contains j) &&
      freeVars.all (fun fv => decide (fv < n_vars) && !(part.testBit fv)) &&
      (freeVars.zipIdx 0).all (fun ⟨fv, fi⟩ =>
        (kerBasis.zipIdx 0).all (fun ⟨kb, ki⟩ => kb.testBit fv == (ki == fi))) &&
      pivEqs.all (fun pe =>
        decide (pe.piv < n_vars) &&
        pe.mask.testBit pe.piv &&
        pivs.all (fun p2 => p2 == pe.piv || !(pe.mask.testBit p2)) &&
        pe.comb.all valid &&
        (pe.comb.foldl (fun acc a => acc ^^^ rowMask a) 0 == pe.mask) &&
        (pe.comb.foldl (fun acc a => xor acc (rhs a)) false == pe.rhs) &&
        (parityBits n_vars (pe.mask &&& part) == pe.rhs) &&
        kerBasis.all (fun kb => !(parityBits n_vars (pe.mask &&& kb))))

private theorem testBit_listXorComb (ms : List ℕ) (c t : ℕ) :
    (listXorComb ms c).testBit t =
      (ms.zipIdx 0).foldl (fun acc ⟨m, idx⟩ =>
        if c.testBit idx then xor acc (m.testBit t) else acc) false := by
  unfold listXorComb
  have h : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      (l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) init).testBit t =
      l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then xor acc (m.testBit t) else acc) (init.testBit t) := by
    intro l; induction l with
    | nil => intro init; rfl
    | cons p ps ih =>
        rcases p with ⟨m, idx⟩; intro init
        rw [List.foldl_cons, List.foldl_cons]; dsimp only
        cases c.testBit idx
        · exact ih init
        · simp only [↓reduceIte, ih, Nat.testBit_xor]
  simpa using h (ms.zipIdx 0) 0

private theorem parityBits_listXorComb (n : ℕ) (mask : ℕ) (ms : List ℕ) (c : ℕ)
    (hkill : ∀ m ∈ ms, parityBits n (mask &&& m) = false) :
    parityBits n (mask &&& listXorComb ms c) = false := by
  unfold listXorComb
  have h : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      (∀ p ∈ l, parityBits n (mask &&& p.1) = false) →
      parityBits n (mask &&& init) = false →
      parityBits n (mask &&& l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) init) = false := by
    intro l; induction l with
    | nil => intro init _ hi; exact hi
    | cons p ps ih =>
        rcases p with ⟨m, idx⟩; intro init hall hi
        rw [List.foldl_cons]; dsimp only
        apply ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        cases c.testBit idx
        · exact hi
        · simp only [↓reduceIte]
          have hxor : parityBits n (mask &&& (init ^^^ m)) =
              xor (parityBits n (mask &&& init)) (parityBits n (mask &&& m)) := by
            apply boolToZ2_inj
            rw [boolToZ2_xor, parityBits_eq_sum, parityBits_eq_sum, parityBits_eq_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Nat.testBit_and, Nat.testBit_xor]
            cases mask.testBit j.val <;> cases init.testBit j.val <;> cases m.testBit j.val <;> decide
          rw [hxor, hi, hall (m, idx) (List.mem_cons_self ..)]; rfl
  apply h (ms.zipIdx 0) 0 (fun p hp => hkill p.1 (mem_of_mem_zipIdx ms 0 p hp))
  simp [parityBits]

private theorem testBit_listXorComb_basis {ms : List ℕ} {fv fi : ℕ}
    (hfi : fi < ms.length)
    (hunit : ∀ p ∈ ms.zipIdx 0, p.1.testBit fv = (p.2 == fi)) (c : ℕ) :
    (listXorComb ms c).testBit fv = c.testBit fi := by
  rw [testBit_listXorComb]
  have h : ∀ (l : List (ℕ × ℕ)) (init : Bool), (l.map Prod.snd).Nodup →
      (∀ p ∈ l, p.1.testBit fv = (p.2 == fi)) →
      l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then xor acc (m.testBit fv) else acc) init =
      if fi ∈ l.map Prod.snd then xor init (c.testBit fi) else init := by
    intro l; induction l with
    | nil => intro init _ _; simp
    | cons p ps ih =>
        rcases p with ⟨m, idx⟩; intro init hnd hall
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
        dsimp only
        have hm := hall (m, idx) (List.mem_cons_self ..)
        dsimp only at hm; rw [hm]
        by_cases hidx : idx = fi
        · subst hidx
          simp only [beq_self_eq_true, List.map_cons, List.mem_cons, true_or, ↓reduceIte, hnd.1]
          cases c.testBit idx <;> cases init <;> rfl
        · have hbf : (idx == fi) = false := beq_false_of_ne hidx
          simp only [hbf, Bool.xor_false, ite_self, List.map_cons, List.mem_cons, Ne.symm hidx, false_or]
  have hnd : ((ms.zipIdx 0).map Prod.snd).Nodup := by
    have hmap : ∀ (l : List ℕ) (k : ℕ), (l.zipIdx k).map Prod.snd = List.range' k l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons _ tl ih => intro k; simp [List.zipIdx_cons, List.range'_succ, ih (k + 1)]
    rw [hmap]; exact List.nodup_range'
  have hmem : fi ∈ (ms.zipIdx 0).map Prod.snd := by
    have hmap : ∀ (l : List ℕ) (k : ℕ), (l.zipIdx k).map Prod.snd = List.range' k l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons _ tl ih => intro k; simp [List.zipIdx_cons, List.range'_succ, ih (k + 1)]
    rw [hmap, List.mem_range'_1]; omega
  rw [h (ms.zipIdx 0) false hnd hunit]
  simp only [hmem, ↓reduceIte]; cases c.testBit fi <;> rfl

/-- **Universal RREF Dual-Comb Soundness (`rrefWit_sound`):**
Every solution `V : Fin n_vars → ZMod 2` of `rowMask · V = rhs` is either ruled out (`inconsistent`)
or lies in `part ⊕ span(kerBasis)` (`solved`)! -/
theorem rrefWit_sound {α : Type} {n_vars : ℕ} (rowMask : α → ℕ) (rhs : α → Bool) (valid : α → Bool)
    (V : Fin n_vars → ZMod 2)
    (heq : ∀ a : α, valid a = true →
      (∑ j : Fin n_vars, boolToZ2 ((rowMask a).testBit j.val) * V j) = boolToZ2 (rhs a))
    (w : RrefWit α) (hchk : checkRrefWit n_vars rowMask rhs valid w = true) :
    match w with
    | .inconsistent _ => False
    | .solved _ part kerBasis _ =>
        ∃ c : Fin (2 ^ kerBasis.length), natOfMask V = part ^^^ listXorComb kerBasis c.val := by
  -- Helper: valid-comb XOR validity
  have hcomb : ∀ (comb : List α), comb.all valid = true →
      (∑ j : Fin n_vars, boolToZ2 ((comb.foldl (fun acc a => acc ^^^ rowMask a) 0).testBit j.val) * V j) =
      boolToZ2 (comb.foldl (fun acc a => xor acc (rhs a)) false) := by
    intro comb hval
    have hind : ∀ (l : List α) (im : ℕ) (ir : Bool), l.all valid = true →
        (∑ j : Fin n_vars, boolToZ2 ((l.foldl (fun acc a => acc ^^^ rowMask a) im).testBit j.val) * V j) +
        boolToZ2 (l.foldl (fun acc a => xor acc (rhs a)) ir) =
        (∑ j : Fin n_vars, boolToZ2 (im.testBit j.val) * V j) + boolToZ2 ir := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons a tl ih =>
          intro im ir ha; rw [List.all_cons, Bool.and_eq_true] at ha
          rw [List.foldl_cons, List.foldl_cons, ih _ _ ha.2]
          simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
          rw [heq a ha.1]
          have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    have h0 := hind comb 0 false hval
    have hzf : boolToZ2 false = 0 := rfl
    simp only [Nat.zero_testBit, hzf, zero_mul, Finset.sum_const_zero, add_zero] at h0
    exact z2_eq_of_add_zero h0
  cases w with
  | inconsistent comb =>
      unfold checkRrefWit at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hchk
      have h := hcomb comb hchk.1.1
      rw [hchk.1.2, hchk.2] at h
      simp [boolToZ2] at h
  | solved freeVars part kerBasis pivEqs =>
      unfold checkRrefWit at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hlen, hpart_lt⟩, hker_lt_all⟩, hcov⟩, hfree_part⟩, hfree_ker⟩, hpivs_all⟩
      -- Construct `c < 2 ^ kerBasis.length` from `V` on `freeVars`!
      let cVal : ℕ := (freeVars.zipIdx 0).foldl (fun acc ⟨fv, fi⟩ =>
        if hfv : fv < n_vars then
          if decide (V ⟨fv, hfv⟩ = 1) then acc ^^^ (1 <<< fi) else acc
        else acc) 0
      have hc_lt : cVal < 2 ^ kerBasis.length := by
        rw [hlen]
        have hlt : ∀ (l : List (ℕ × ℕ)) (init : ℕ), (∀ p ∈ l, p.2 < freeVars.length) →
            init < 2 ^ freeVars.length →
            l.foldl (fun acc ⟨fv, fi⟩ =>
              if hfv : fv < n_vars then if decide (V ⟨fv, hfv⟩ = 1) then acc ^^^ (1 <<< fi) else acc
              else acc) init < 2 ^ freeVars.length := by
          intro l; induction l with
          | nil => intro _ _ hi; exact hi
          | cons p ps ih =>
              rcases p with ⟨fv, fi⟩; intro init hall hi
              rw [List.foldl_cons]; dsimp only
              apply ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
              split_ifs
              · refine Nat.xor_lt_two_pow hi ?_
                rw [Nat.one_shiftLeft]
                exact Nat.pow_lt_pow_right (by omega) (hall (fv, fi) (List.mem_cons_self ..))
              · exact hi
              · exact hi
        have hidx_lt : ∀ (l : List ℕ) (k : ℕ) p, p ∈ l.zipIdx k → p.2 < k + l.length := by
          intro l; induction l with
          | nil => intro _ _ h; simp at h
          | cons _ tl ih =>
              intro k p h; simp only [List.zipIdx_cons, List.mem_cons] at h
              rcases h with rfl | ht; · simp only [List.length_cons]; omega
              · have := ih (k + 1) p ht; simp; omega
        exact hlt _ 0 (fun p hp => by simpa using hidx_lt freeVars 0 p hp) (Nat.two_pow_pos _)
      refine ⟨⟨cVal, hc_lt⟩, ?_⟩
      set W := part ^^^ listXorComb kerBasis cVal
      have hc_bit : ∀ fv fi, (fv, fi) ∈ freeVars.zipIdx 0 → ∀ (hfv : fv < n_vars),
          cVal.testBit fi = decide (V ⟨fv, hfv⟩ = 1) := by
        intro fv fi hmem hfv
        have hnd : ((freeVars.zipIdx 0).map Prod.snd).Nodup := by
          have hmap : ∀ (l : List ℕ) (k : ℕ), (l.zipIdx k).map Prod.snd = List.range' k l.length := by
            intro l; induction l with | nil => intro _; simp | cons _ tl ih => intro k; simp [List.zipIdx_cons, List.range'_succ, ih (k + 1)]
          rw [hmap]; exact List.nodup_range'
        have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), (l.map Prod.snd).Nodup →
            (fv, fi) ∈ l →
            (l.foldl (fun acc ⟨fv', fi'⟩ =>
              if hfv' : fv' < n_vars then if decide (V ⟨fv', hfv'⟩ = 1) then acc ^^^ (1 <<< fi') else acc
              else acc) init).testBit fi = xor (init.testBit fi) (decide (V ⟨fv, hfv⟩ = 1)) := by
          intro l; induction l with
          | nil => intro _ _ hm; simp at hm
          | cons p ps ih =>
              rcases p with ⟨fv', fi'⟩; intro init hnd hm
              rw [List.map_cons, List.nodup_cons] at hnd
              rw [List.foldl_cons]; dsimp only
              rcases List.mem_cons.mp hm with heq_p | htail
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_p
                have hno_rest : ∀ (l2 : List (ℕ × ℕ)) (a0 : ℕ), fi ∉ l2.map Prod.snd →
                    (l2.foldl (fun acc ⟨fv2, fi2⟩ =>
                      if hfv2 : fv2 < n_vars then if decide (V ⟨fv2, hfv2⟩ = 1) then acc ^^^ (1 <<< fi2) else acc
                      else acc) a0).testBit fi = a0.testBit fi := by
                  intro l2; induction l2 with
                  | nil => intro _ _; rfl
                  | cons q qs ih2 =>
                      rcases q with ⟨fv2, fi2⟩; intro a0 hni
                      simp only [List.map_cons, List.mem_cons, not_or] at hni
                      rw [List.foldl_cons, ih2 _ hni.2]; dsimp only
                      split_ifs
                      · rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
                        simp [Ne.symm hni.1]
                      · rfl
                      · rfl
                rw [hno_rest ps _ hnd.1]
                simp only [hfv, ↓reduceDIte]
                cases hb : decide (V ⟨fv, hfv⟩ = 1)
                · simp
                · simp [Nat.testBit_xor, Nat.one_shiftLeft]
              · rw [ih _ hnd.2 htail]
                have hne : fi' ≠ fi := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨(fv, fi), htail, rfl⟩)
                split_ifs
                · rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [hne]
                · rfl
                · rfl
        simpa [cVal] using hfold (freeVars.zipIdx 0) 0 hnd hmem
      -- 1. Agreement on `freeVars`:
      have hW_free : ∀ fv ∈ freeVars, W.testBit fv = (natOfMask V).testBit fv := by
        intro fv hfv_mem
        have hfp := List.all_eq_true.mp hfree_part fv hfv_mem
        rw [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at hfp
        obtain ⟨fi, hfi_lt, hfi_eq⟩ := List.getElem_of_mem hfv_mem
        have hzip_mem : (fv, fi) ∈ freeVars.zipIdx 0 := by
          have hmem_z : ∀ (l : List ℕ) (k i : ℕ) (hi : i < l.length), (l[i], k + i) ∈ l.zipIdx k := by
            intro l; induction l with
            | nil => intro _ _ hi; simp at hi
            | cons a tl ih =>
                intro k i hi; cases i with
                | zero => simp [List.zipIdx_cons]
                | succ i' =>
                    simp only [List.zipIdx_cons, List.mem_cons, List.getElem_cons_succ]
                    right; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1) i' (by simpa using hi)
          simpa [hfi_eq] using hmem_z freeVars 0 fi hfi_lt
        have hunit := List.all_eq_true.mp hfree_ker (fv, fi) hzip_mem
        have hkb_bit := testBit_listXorComb_basis (hlen.symm ▸ hfi_lt)
          (fun p hp => by simpa [beq_iff_eq] using List.all_eq_true.mp hunit p hp) cVal
        have htb : (natOfMask V).testBit fv = decide (V ⟨fv, hfp.1⟩ = 1) := testBit_natOfMask V ⟨fv, hfp.1⟩
        rw [Nat.testBit_xor, hfp.2, Bool.false_xor, hkb_bit, hc_bit fv fi hzip_mem hfp.1, htb]
      -- 2. Agreement on `pivEqs`:
      have hW_piv : ∀ pe ∈ pivEqs, W.testBit pe.piv = (natOfMask V).testBit pe.piv := by
        intro pe hpe_mem
        have hp := List.all_eq_true.mp hpivs_all pe hpe_mem
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hp
        rcases hp with ⟨⟨⟨⟨⟨⟨⟨hp_lt, hbit_p⟩, hother_p⟩, hval_c⟩, hfold_m⟩, hfold_r⟩, hpart_ok⟩, hker_ok⟩
        have hV_par : parityBits n_vars (pe.mask &&& natOfMask V) = pe.rhs := by
          apply boolToZ2_inj
          rw [← dotProduct_maskOfNat, maskOfNat_natOfMask]
          have h := hcomb pe.comb hval_c
          rw [hfold_m, hfold_r] at h
          simpa [dotProduct, maskOfNat] using h
        have hW_par : parityBits n_vars (pe.mask &&& W) = pe.rhs := by
          have hxor : parityBits n_vars (pe.mask &&& (part ^^^ listXorComb kerBasis cVal)) =
              xor (parityBits n_vars (pe.mask &&& part))
                  (parityBits n_vars (pe.mask &&& listXorComb kerBasis cVal)) := by
            apply boolToZ2_inj
            rw [boolToZ2_xor, parityBits_eq_sum, parityBits_eq_sum, parityBits_eq_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Nat.testBit_and, Nat.testBit_xor]
            cases pe.mask.testBit j.val <;> cases part.testBit j.val <;> cases (listXorComb kerBasis cVal).testBit j.val <;> decide
          have hk0 : parityBits n_vars (pe.mask &&& listXorComb kerBasis cVal) = false :=
            parityBits_listXorComb n_vars pe.mask kerBasis cVal
              (fun kb hkb => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hker_ok kb hkb)
          rw [hxor, hpart_ok, hk0, Bool.xor_false]
        -- Since `W` and `natOfMask V` agree on all `j ≠ pe.piv` where `pe.mask.testBit j = true`!
        have hdiff_sum : (∑ j : Fin n_vars, (boolToZ2 ((pe.mask &&& W).testBit j.val) +
            boolToZ2 ((pe.mask &&& natOfMask V).testBit j.val))) = 0 := by
          rw [Finset.sum_add_distrib, ← parityBits_eq_sum, ← parityBits_eq_sum, hW_par, hV_par, z2_add_self]
        rw [Finset.sum_eq_single ⟨pe.piv, hp_lt⟩] at hdiff_sum
        · simp only [Nat.testBit_and, hbit_p, Bool.true_and] at hdiff_sum
          exact (boolToZ2_inj (z2_eq_of_add_zero hdiff_sum))
        · intro j _ hjp
          have hj_ne : j.val ≠ pe.piv := fun h => hjp (Fin.ext h)
          by_cases hm : pe.mask.testBit j.val = true
          · have hcov_j := List.all_eq_true.mp hcov j.val (List.mem_range.mpr j.isLt)
            rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at hcov_j
            rcases hcov_j with hjpiv | hjfree
            · have h2 := List.all_eq_true.mp hother_p j.val hjpiv
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', hj_ne, false_or] at h2
              rw [hm] at h2; exact absurd h2 (by decide)
            · simp only [Nat.testBit_and, hm, Bool.true_and, hW_free j.val hjfree, z2_add_self]
          · have hmf : pe.mask.testBit j.val = false := Bool.eq_false_iff.mpr hm
            simp [Nat.testBit_and, hmf, boolToZ2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      -- 3. Combine `< n_vars` and `≥ n_vars`:
      have hW_lt : W < 2 ^ n_vars := by
        refine Nat.xor_lt_two_pow hpart_lt ?_
        unfold listXorComb
        have hfold_lt : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
            (∀ p ∈ l, p.1 < 2 ^ n_vars) → init < 2 ^ n_vars →
            l.foldl (fun acc ⟨m, idx⟩ => if cVal.testBit idx then acc ^^^ m else acc) init < 2 ^ n_vars := by
          intro l; induction l with
          | nil => intro _ _ hi; exact hi
          | cons p ps ih =>
              rcases p with ⟨m, idx⟩; intro init hall hi
              rw [List.foldl_cons]; dsimp only
              apply ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
              cases cVal.testBit idx
              · exact hi
              · exact Nat.xor_lt_two_pow hi (hall (m, idx) (List.mem_cons_self ..))
        exact hfold_lt (kerBasis.zipIdx 0) 0
          (fun p hp => of_decide_eq_true (List.all_eq_true.mp hker_lt_all p.1 (mem_of_mem_zipIdx kerBasis 0 p hp)))
          (Nat.two_pow_pos _)
      have hV_lt : natOfMask V < 2 ^ n_vars := natOfMask_lt V
      apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < n_vars
      · have hcov_t := List.all_eq_true.mp hcov t (List.mem_range.mpr ht)
        rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at hcov_t
        rcases hcov_t with htpiv | htfree
        · obtain ⟨pe, hpe_mem, hpe_eq⟩ := List.mem_map.mp htpiv
          rw [← hpe_eq]; exact (hW_piv pe hpe_mem).symm
        · exact (hW_free t htfree).symm
      · have h1 : (natOfMask V).testBit t = false :=
          Nat.testBit_lt_two_pow (hV_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2 : W.testBit t = false :=
          Nat.testBit_lt_two_pow (hW_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h1, h2]

/-! ### Section 2b: Dual `T`-Matrix `tauOfT`, `q0Perp`/`qtCompT`, Fast `deg3Row`, `B1Same` & `B23In` -/

/-- Frobenius pairing `⟨T, q⟩_F2` over the `C(d, 2)` unordered pairs. -/
def pairDot (d T q : ℕ) : Bool :=
  parityBits (d * (d - 1) / 2) (T &&& q)

/-- Dual-space image `τ(T) ∈ F₂^{r₁}` whose `r`-th bit is `pairDot d T (qms r)`. -/
def tauOfT {r₁ : ℕ} (d : ℕ) (qms : Fin r₁ → ℕ) (T : ℕ) : ℕ :=
  (List.finRange r₁).foldl (fun acc r =>
    if pairDot d T (qms r) then acc ^^^ (1 <<< r.val) else acc) 0

theorem testBit_tauOfT {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (T : ℕ) (r : Fin r₁) :
    (tauOfT d qms T).testBit r.val = pairDot d T (qms r) := by
  unfold tauOfT
  have hfold : ∀ (l : List (Fin r₁)) (init : ℕ), l.Nodup →
      (l.foldl (fun acc s => if pairDot d T (qms s) then acc ^^^ (1 <<< s.val) else acc) init).testBit r.val =
      xor (init.testBit r.val) (decide (r ∈ l) && pairDot d T (qms r)) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons s ss ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have h1 : ∀ (a : ℕ) (b : Bool),
            (if b then a ^^^ (1 <<< s.val) else a).testBit r.val =
            xor (a.testBit r.val) (b && decide (s.val = r.val)) := fun a b => by
          cases b
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rw [h1]
        by_cases hs : s = r
        · subst hs; simp [hnd.1]
        · have hne : s.val ≠ r.val := fun h => hs (Fin.ext h)
          simp [hne, Ne.symm hs]
  rw [hfold (List.finRange r₁) 0 (List.nodup_finRange r₁)]
  simp [List.mem_finRange]

theorem pairDot_qCombMask_eq_parityBits_tauOfT {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (T mf : ℕ) :
    pairDot d T (qCombMask qms mf) = parityBits r₁ (tauOfT d qms T &&& mf) := by
  apply boolToZ2_inj
  rw [parityBits_eq_sum]
  have hfold : ∀ (l : List (Fin r₁)) (init : ℕ), l.Nodup →
      boolToZ2 (pairDot d T (l.foldl (fun acc r => if mf.testBit r.val then acc ^^^ qms r else acc) init)) =
      boolToZ2 (pairDot d T init) +
        ∑ r ∈ l.toFinset, boolToZ2 ((tauOfT d qms T &&& mf).testBit r.val) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        simp only [Nat.testBit_and, testBit_tauOfT]
        cases hmf : mf.testBit r.val
        · simp [boolToZ2]
        · simp only [↓reduceIte, Bool.and_true]
          unfold pairDot; rw [pairDot_xor, boolToZ2_xor]; ring
  unfold qCombMask
  rw [hfold (List.finRange r₁) 0 (List.nodup_finRange r₁)]
  have hfin : (List.finRange r₁).toFinset = Finset.univ := by ext x; simp
  have h0 : pairDot d T 0 = false := by simp [pairDot, parityBits]
  rw [hfin, h0]; simp [boolToZ2]

/-- Pure-`Bool` check that symmetric zero-diagonal `T` annihilates vector `l` (`T *ᵥ l = 0`). -/
def tAnnihilates (d T l : ℕ) : Bool :=
  (List.finRange d).all (fun i => !(parityBits d (l &&& altRowNat d T i)))

theorem tAnnihilates_sound {d T l : ℕ} (h : tAnnihilates d T l = true) (i : Fin d) :
    parityBits d (l &&& altRowNat d T i) = false := by
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa [Bool.not_eq_true'] using hi

/-- Pre-validation of one `tPool` entry `(la, lb, Ts)` for `qtChecks`:
each `Ts[j]` annihilates `la` and `lb` AND satisfies `tauOfT d qms Ts[j] = qtChecks[j]`. -/
def checkTEntry {r₁ : ℕ} (d : ℕ) (qms : Fin r₁ → ℕ) (qtChecks : List ℕ)
    (entry : ℕ × ℕ × List ℕ) : Bool :=
  (entry.2.2.length == qtChecks.length) &&
  (qtChecks.zip entry.2.2).all (fun ⟨chk, T⟩ =>
    tAnnihilates d T entry.1 && tAnnihilates d T entry.2.1 && (tauOfT d qms T == chk))

/-- Soundness of one validated `tPool` entry `(la, lb, Ts)` killing residue `r₀`. -/
theorem tEntry_sound {d r₁ : ℕ} {qms : Fin r₁ → ℕ} {qtChecks : List ℕ} {la lb : ℕ} {Ts : List ℕ}
    (hchk : checkTEntry d qms qtChecks (la, lb, Ts) = true)
    {mf r₀ xa xb : ℕ}
    (halt : altMat (quadFunOfMask d (qCombMask qms mf) + quadFunOfMask d r₀) =
            altMat (linForm (maskOfNat d la) * linForm (maskOfNat d xa) +
                    linForm (maskOfNat d lb) * linForm (maskOfNat d xb)))
    (hkill : Ts.all (fun T => !(pairDot d T r₀)) = true) :
    inDualKernel r₁ qtChecks mf = true := by
  unfold checkTEntry at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hzip⟩
  unfold inDualKernel; rw [List.all_eq_true]
  intro chk hchk_mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hchk_mem
  have hzm : (qtChecks[i], Ts[i]'(hlen.symm ▸ hi)) ∈ qtChecks.zip Ts := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hlen], by simp⟩
  have hp := List.all_eq_true.mp hzip _ hzm
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨hTa, hTb⟩, htau⟩
  have hTr0 : pairDot d (Ts[i]'(hlen.symm ▸ hi)) r₀ = false := by
    have := List.all_eq_true.mp hkill (Ts[i]'(hlen.symm ▸ hi)) (List.getElem_mem _)
    simpa [Bool.not_eq_true'] using this
  have hpeq : pairDot d (Ts[i]'(hlen.symm ▸ hi)) (qCombMask qms mf) =
      pairDot d (Ts[i]'(hlen.symm ▸ hi)) r₀ :=
    pairDot_eq_of_altMat_eq_two_wedges (tAnnihilates_sound hTa) (tAnnihilates_sound hTb) halt
  rw [pairDot_qCombMask_eq_parityBits_tauOfT, htau, hTr0] at hpeq
  simp [hpeq]

/-- Soundness of ZERO-witness `b4_0` filter (`q0Perp` + `qtCompT`). -/
theorem q0Perp_and_qtCompT_sound {d r₁ : ℕ} {qms : Fin r₁ → ℕ} {qtChecks q0Perp qtCompT : List ℕ}
    (hq0 : q0Perp.all (fun T => tauOfT d qms T == 0) = true)
    (hqc : ((qtCompT.length == qtChecks.length) &&
      (qtChecks.zip qtCompT).all (fun ⟨chk, T⟩ => tauOfT d qms T == chk)) = true)
    {mf r₀ : ℕ}
    (halt : altMat (quadFunOfMask d (qCombMask qms mf)) = altMat (quadFunOfMask d r₀))
    (hpass : (q0Perp.any (fun T => pairDot d T r₀) || qtCompT.all (fun T => !(pairDot d T r₀))) = true) :
    inDualKernel r₁ qtChecks mf = true := by
  have halt0 : altMat (quadFunOfMask d (qCombMask qms mf) + quadFunOfMask d r₀) =
      altMat (linForm (maskOfNat d 0) * linForm (maskOfNat d 0) +
              linForm (maskOfNat d 0) * linForm (maskOfNat d 0)) := by
    have h0 : linForm (maskOfNat d 0) = 0 := by
      have : maskOfNat d 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
      rw [this, linForm_zero]
    rw [altMat_add, halt, h0, zero_mul, add_zero, altMat_eq_zero_of_affine (Submodule.zero_mem _)]
    ext i j; simp [z2_add_self]
  have hpeq : ∀ T : ℕ, pairDot d T (qCombMask qms mf) = pairDot d T r₀ := fun T =>
    pairDot_eq_of_altMat_eq_two_wedges
      (fun _ => by simp [parityBits]) (fun _ => by simp [parityBits]) halt0
  rw [Bool.or_eq_true] at hpass
  rcases hpass with hperp | hcomp
  · rw [List.any_eq_true] at hperp
    rcases hperp with ⟨T, hTm, hTr0⟩
    have htau0 : tauOfT d qms T = 0 := beq_iff_eq.mp (List.all_eq_true.mp hq0 T hTm)
    have h1 := hpeq T
    rw [pairDot_qCombMask_eq_parityBits_tauOfT, htau0, hTr0] at h1
    simp [parityBits] at h1
  · rw [Bool.and_eq_true, beq_iff_eq] at hqc
    rcases hqc with ⟨hlen, hzip⟩
    unfold inDualKernel; rw [List.all_eq_true]
    intro chk hchk_mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hchk_mem
    have hzm : (qtChecks[i], qtCompT[i]'(hlen.symm ▸ hi)) ∈ qtChecks.zip qtCompT := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hlen], by simp⟩
    have htau : tauOfT d qms (qtCompT[i]'(hlen.symm ▸ hi)) = qtChecks[i] :=
      beq_iff_eq.mp (List.all_eq_true.mp hzip (qtChecks[i], qtCompT[i]'(hlen.symm ▸ hi)) hzm)
    have hTr0 : pairDot d (qtCompT[i]'(hlen.symm ▸ hi)) r₀ = false := by
      have := List.all_eq_true.mp hcomp (qtCompT[i]'(hlen.symm ▸ hi)) (List.getElem_mem _)
      simpa [Bool.not_eq_true'] using this
    have h1 := hpeq (qtCompT[i]'(hlen.symm ▸ hi))
    rw [pairDot_qCombMask_eq_parityBits_tauOfT, htau, hTr0] at h1
    simp [h1]

/-- Symmetry and linearity of `deg3QLinBit`. -/
theorem deg3QLinBit_swap12 (d q w : ℕ) (a b c : Fin d) :
    deg3QLinBit d q w b a c = deg3QLinBit d q w a b c := by
  unfold deg3QLinBit
  rw [quadBit_symm d q b a]
  cases (quadBit d q a b && w.testBit c.val) <;>
    cases (quadBit d q a c && w.testBit b.val) <;>
    cases (quadBit d q b c && w.testBit a.val) <;> rfl

theorem deg3QLinBit_swap23 (d q w : ℕ) (a b c : Fin d) :
    deg3QLinBit d q w a c b = deg3QLinBit d q w a b c := by
  unfold deg3QLinBit
  rw [quadBit_symm d q c b]
  cases (quadBit d q a c && w.testBit b.val) <;>
    cases (quadBit d q a b && w.testBit c.val) <;>
    cases (quadBit d q b c && w.testBit a.val) <;> rfl

theorem deg3QLinBit_xor_lin (d q w₁ w₂ : ℕ) (a b c : Fin d) :
    deg3QLinBit d q (w₁ ^^^ w₂) a b c =
      xor (deg3QLinBit d q w₁ a b c) (deg3QLinBit d q w₂ a b c) := by
  unfold deg3QLinBit
  simp only [Nat.testBit_xor]
  cases quadBit d q a b <;> cases quadBit d q a c <;> cases quadBit d q b c <;>
    cases w₁.testBit a.val <;> cases w₁.testBit b.val <;> cases w₁.testBit c.val <;>
    cases w₂.testBit a.val <;> cases w₂.testBit b.val <;> cases w₂.testBit c.val <;> rfl

theorem deg3QLinBit_zero_lin (d q : ℕ) (a b c : Fin d) :
    deg3QLinBit d q 0 a b c = false := by
  simp [deg3QLinBit]

/-- Pure-`Bool` check that `deg3(quadFunOfMask d q * linForm l) = 0` on ALL triples! -/
def checkDeg3QLinZero (d q l : ℕ) : Bool :=
  (List.finRange d).all fun a =>
    (List.finRange d).all fun b =>
      !(decide (a.val < b.val)) ||
      (List.finRange d).all fun c =>
        !(decide (b.val < c.val)) || !(deg3QLinBit d q l a b c)

theorem checkDeg3QLinZero_sound {d q l : ℕ} (h : checkDeg3QLinZero d q l = true)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    deg3QLinBit d q l a b c = false := by
  have hord : ∀ x y z : Fin d, x.val < y.val → y.val < z.val → deg3QLinBit d q l x y z = false := by
    intro x y z hxy hyz
    have h1 := List.all_eq_true.mp h x (List.mem_finRange x)
    have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
    rcases h2 with hge | h3
    · omega
    · have h4 := List.all_eq_true.mp h3 z (List.mem_finRange z)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h4
      rcases h4 with hge | hres
      · omega
      · exact hres
  have hab' : a.val ≠ b.val := fun he => hab (Fin.ext he)
  have hac' : a.val ≠ c.val := fun he => hac (Fin.ext he)
  have hbc' : b.val ≠ c.val := fun he => hbc (Fin.ext he)
  rcases lt_or_gt_of_ne hab' with h1 | h1
  · rcases lt_or_gt_of_ne hbc' with h2 | h2
    · exact hord a b c h1 h2
    · rcases lt_or_gt_of_ne hac' with h3 | h3
      · rw [← deg3QLinBit_swap23]; exact hord a c b h3 h2
      · rw [← deg3QLinBit_swap23, ← deg3QLinBit_swap12]; exact hord c a b h3 h1
  · rcases lt_or_gt_of_ne hac' with h2 | h2
    · rw [← deg3QLinBit_swap12]; exact hord b a c h1 h2
    · rcases lt_or_gt_of_ne hbc' with h3 | h3
      · rw [← deg3QLinBit_swap12, ← deg3QLinBit_swap23]; exact hord b c a h3 h2
      · rw [← deg3QLinBit_swap12, ← deg3QLinBit_swap23, ← deg3QLinBit_swap12]; exact hord c b a h3 h1

/-- O(1) `d`-bit row mask of `l ↦ deg3QLinBit d q l a b c` for distinct `a, b, c`. -/
def deg3QLinRowFast (d q : ℕ) (a b c : Fin d) : ℕ :=
  (if quadBit d q b c then 1 <<< a.val else 0) ^^^
  (if quadBit d q a c then 1 <<< b.val else 0) ^^^
  (if quadBit d q a b then 1 <<< c.val else 0)

theorem testBit_deg3QLinRowFast {d q : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : Fin d) :
    (deg3QLinRowFast d q a b c).testBit k.val =
      (if k = a then quadBit d q b c else if k = b then quadBit d q a c else if k = c then quadBit d q a b else false) := by
  unfold deg3QLinRowFast
  simp only [Nat.testBit_xor]
  have h1 : ∀ (cond : Bool) (p : Fin d),
      (if cond then 1 <<< p.val else 0).testBit k.val = (cond && decide (k = p)) := fun cond p => by
    cases cond
    · simp
    · simp only [↓reduceIte, Bool.true_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : k = p
      · subst h; simp
      · have hne : p.val ≠ k.val := fun he => h (Fin.ext he.symm)
        simp [h, hne]
  rw [h1, h1, h1]
  by_cases hka : k = a
  · subst hka; simp [hab, hac]
  · by_cases hkb : k = b
    · subst hkb; simp [hka, hbc]
    · by_cases hkc : k = c
      · subst hkc; simp [hka, hkb]
      · simp [hka, hkb, hkc]

theorem deg3QLinRowFast_lt {d q : ℕ} (a b c : Fin d) : deg3QLinRowFast d q a b c < 2 ^ d := by
  unfold deg3QLinRowFast
  have h1 : ∀ (cond : Bool) (p : Fin d), (if cond then 1 <<< p.val else 0) < 2 ^ d := fun cond p => by
    cases cond
    · exact Nat.two_pow_pos d
    · simp only [↓reduceIte, Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) p.isLt
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (h1 _ a) (h1 _ b)) (h1 _ c)

theorem sum_deg3QLinRowFast {d q l : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ k : Fin d, boolToZ2 ((deg3QLinRowFast d q a b c).testBit k.val) * boolToZ2 (l.testBit k.val)) =
      boolToZ2 (deg3QLinBit d q l a b c) := by
  have hsplit : ∀ f : Fin d → ZMod 2, (∀ k : Fin d, k ≠ a → k ≠ b → k ≠ c → f k = 0) →
      (∑ k : Fin d, f k) = f a + f b + f c := by
    intro f hf
    have hsub : ({a, b, c} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun k _ hk => hf k
      (fun h => hk (by simp [h])) (fun h => hk (by simp [h])) (fun h => hk (by simp [h])))]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]; ring
  rw [hsplit _ (fun k hka hkb hkc => by rw [testBit_deg3QLinRowFast hab hac hbc k]; simp [hka, hkb, hkc, boolToZ2])]
  simp only [testBit_deg3QLinRowFast hab hac hbc, ↓reduceIte, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  unfold deg3QLinBit
  simp only [boolToZ2_xor, boolToZ2_and]; ring

/-- Block extraction `(sol >>> (blk * d)) &&& ((1 <<< d) - 1)` for packed multi-vector RREF solutions. -/
def blockMask (d sol blk : ℕ) : ℕ :=
  (sol >>> (blk * d)) &&& ((1 <<< d) - 1)

theorem testBit_blockMask (d sol blk k : ℕ) :
    (blockMask d sol blk).testBit k = (decide (k < d) && sol.testBit (blk * d + k)) := by
  unfold blockMask
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact Bool.and_comm _ _

theorem blockMask_lt (d sol blk : ℕ) : blockMask d sol blk < 2 ^ d := by
  unfold blockMask
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

/-- Helper: sum over `Fin (B * d)` splits into `B` blocks of `Fin d`. -/
theorem sum_fin_add_d {m d : ℕ} (f : Fin (m + d) → ZMod 2) :
    (∑ j : Fin (m + d), f j) =
      (∑ j : Fin m, f ⟨j.val, by omega⟩) + (∑ k : Fin d, f ⟨m + k.val, by omega⟩) := by
  rw [Fin.sum_univ_add]; rfl

/-- Multi-block degree-3 linear-system rows (1, 2, 3, or 4 blocks of `d` linear variables). -/
def deg3Row1 (d q0 : ℕ) (t : Fin d × Fin d × Fin d) : ℕ :=
  deg3QLinRowFast d q0 t.1 t.2.1 t.2.2

def deg3Row2 (d q0 q1 : ℕ) (t : Fin d × Fin d × Fin d) : ℕ :=
  deg3QLinRowFast d q0 t.1 t.2.1 t.2.2 ^^^ (deg3QLinRowFast d q1 t.1 t.2.1 t.2.2 <<< d)

def deg3Row3 (d q0 q1 q2 : ℕ) (t : Fin d × Fin d × Fin d) : ℕ :=
  deg3Row2 d q0 q1 t ^^^ (deg3QLinRowFast d q2 t.1 t.2.1 t.2.2 <<< (2 * d))

def deg3Row4 (d q0 q1 q2 q3 : ℕ) (t : Fin d × Fin d × Fin d) : ℕ :=
  deg3Row3 d q0 q1 q2 t ^^^ (deg3QLinRowFast d q3 t.1 t.2.1 t.2.2 <<< (3 * d))

def tripleValid {d : ℕ} (t : Fin d × Fin d × Fin d) : Bool :=
  decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

private theorem testBit_xor_shift {m a b t : ℕ} (ha : a < 2 ^ m) :
    (a ^^^ (b <<< m)).testBit t = if t < m then a.testBit t else b.testBit (t - m) := by
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hlt : t < m
  · have hge : ¬ m ≤ t := by omega
    simp [hlt, hge]
  · have hge : m ≤ t := by omega
    have ha0 : a.testBit t = false := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by omega) hge))
    simp [hlt, hge, ha0]

private theorem deg3Row2_lt {d q0 q1 : ℕ} (t : Fin d × Fin d × Fin d) :
    deg3Row2 d q0 q1 t < 2 ^ (2 * d) := by
  unfold deg3Row2
  refine Nat.xor_lt_two_pow ((deg3QLinRowFast_lt t.1 t.2.1 t.2.2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, show 2 ^ (2 * d) = 2 ^ d * 2 ^ d by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_lt_mul_of_pos_right (deg3QLinRowFast_lt t.1 t.2.1 t.2.2) (Nat.two_pow_pos d)

private theorem deg3Row3_lt {d q0 q1 q2 : ℕ} (t : Fin d × Fin d × Fin d) :
    deg3Row3 d q0 q1 q2 t < 2 ^ (3 * d) := by
  unfold deg3Row3
  refine Nat.xor_lt_two_pow ((deg3Row2_lt t).trans_le (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, show 2 ^ (3 * d) = 2 ^ d * 2 ^ (2 * d) by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_lt_mul_of_pos_right (deg3QLinRowFast_lt t.1 t.2.1 t.2.2) (Nat.two_pow_pos (2 * d))

/-- Pack 2, 3, or 4 `d`-bit linear masks (`< 2^d`) into a single `Nat`. -/
def pack2 (d l0 l1 : ℕ) : ℕ := l0 ^^^ (l1 <<< d)
def pack3 (d l0 l1 l2 : ℕ) : ℕ := pack2 d l0 l1 ^^^ (l2 <<< (2 * d))
def pack4 (d l0 l1 l2 l3 : ℕ) : ℕ := pack3 d l0 l1 l2 ^^^ (l3 <<< (3 * d))

theorem pack2_lt {d l0 l1 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) : pack2 d l0 l1 < 2 ^ (2 * d) := by
  unfold pack2
  refine Nat.xor_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, show 2 ^ (2 * d) = 2 ^ d * 2 ^ d by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos d)

theorem pack3_lt {d l0 l1 l2 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) (h2 : l2 < 2 ^ d) :
    pack3 d l0 l1 l2 < 2 ^ (3 * d) := by
  unfold pack3
  refine Nat.xor_lt_two_pow ((pack2_lt h0 h1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, show 2 ^ (3 * d) = 2 ^ d * 2 ^ (2 * d) by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (2 * d))

theorem pack4_lt {d l0 l1 l2 l3 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) (h2 : l2 < 2 ^ d) (h3 : l3 < 2 ^ d) :
    pack4 d l0 l1 l2 l3 < 2 ^ (4 * d) := by
  unfold pack4
  refine Nat.xor_lt_two_pow ((pack3_lt h0 h1 h2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, show 2 ^ (4 * d) = 2 ^ d * 2 ^ (3 * d) by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_lt_mul_of_pos_right h3 (Nat.two_pow_pos (3 * d))

theorem blockMask_pack2 {d l0 l1 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) :
    blockMask d (pack2 d l0 l1) 0 = l0 ∧ blockMask d (pack2 d l0 l1) 1 = l1 := by
  constructor <;> (apply Nat.eq_of_testBit_eq; intro k; rw [testBit_blockMask])
  · by_cases hk : k < d
    · simp only [hk, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add, pack2, testBit_xor_shift h0, ↓reduceIte]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  · by_cases hk : k < d
    · have hge : ¬ d + k < d := by omega
      simp only [hk, decide_true, Bool.true_and, Nat.one_mul, pack2, testBit_xor_shift h0, hge, ↓reduceIte, Nat.add_sub_cancel_left]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) hge))]

theorem blockMask_pack3 {d l0 l1 l2 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) (h2 : l2 < 2 ^ d) :
    blockMask d (pack3 d l0 l1 l2) 0 = l0 ∧
    blockMask d (pack3 d l0 l1 l2) 1 = l1 ∧
    blockMask d (pack3 d l0 l1 l2) 2 = l2 := by
  have hp2 := pack2_lt h0 h1
  refine ⟨?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro k; rw [testBit_blockMask])
  · by_cases hk : k < d
    · have hlt2 : k < 2 * d := by omega
      simp only [hk, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add]
      rw [pack3, testBit_xor_shift hp2, ite_eq_left hlt2, pack2, testBit_xor_shift h0, ite_eq_left hk]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  · by_cases hk : k < d
    · have hlt2 : d + k < 2 * d := by omega
      have hge1 : ¬ d + k < d := by omega
      simp only [hk, decide_true, Bool.true_and, Nat.one_mul]
      rw [pack3, testBit_xor_shift hp2, ite_eq_left hlt2, pack2, testBit_xor_shift h0, ite_eq_right hge1, Nat.add_sub_cancel_left]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  · by_cases hk : k < d
    · have hge2 : ¬ 2 * d + k < 2 * d := by omega
      simp only [hk, decide_true, Bool.true_and]
      rw [pack3, testBit_xor_shift hp2, ite_eq_right hge2, Nat.add_sub_cancel_left]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) hge))]

theorem blockMask_pack4 {d l0 l1 l2 l3 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) (h2 : l2 < 2 ^ d) (h3 : l3 < 2 ^ d) :
    blockMask d (pack4 d l0 l1 l2 l3) 0 = l0 ∧
    blockMask d (pack4 d l0 l1 l2 l3) 1 = l1 ∧
    blockMask d (pack4 d l0 l1 l2 l3) 2 = l2 ∧
    blockMask d (pack4 d l0 l1 l2 l3) 3 = l3 := by
  have hp3 := pack3_lt h0 h1 h2; have hp2 := pack2_lt h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro k; rw [testBit_blockMask])
  · by_cases hk : k < d
    · have hlt3 : k < 3 * d := by omega
      have hlt2 : k < 2 * d := by omega
      simp only [hk, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add]
      rw [pack4, testBit_xor_shift hp3, ite_eq_left hlt3, pack3, testBit_xor_shift hp2, ite_eq_left hlt2,
          pack2, testBit_xor_shift h0, ite_eq_left hk]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  · by_cases hk : k < d
    · have hlt3 : d + k < 3 * d := by omega
      have hlt2 : d + k < 2 * d := by omega
      have hge1 : ¬ d + k < d := by omega
      simp only [hk, decide_true, Bool.true_and, Nat.one_mul]
      rw [pack4, testBit_xor_shift hp3, ite_eq_left hlt3, pack3, testBit_xor_shift hp2, ite_eq_left hlt2,
          pack2, testBit_xor_shift h0, ite_eq_right hge1, Nat.add_sub_cancel_left]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  · by_cases hk : k < d
    · have hlt3 : 2 * d + k < 3 * d := by omega
      have hge2 : ¬ 2 * d + k < 2 * d := by omega
      simp only [hk, decide_true, Bool.true_and]
      rw [pack4, testBit_xor_shift hp3, ite_eq_left hlt3, pack3, testBit_xor_shift hp2, ite_eq_right hge2, Nat.add_sub_cancel_left]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  · by_cases hk : k < d
    · have hge3 : ¬ 3 * d + k < 3 * d := by omega
      simp only [hk, decide_true, Bool.true_and]
      rw [pack4, testBit_xor_shift hp3, ite_eq_right hge3, Nat.add_sub_cancel_left]
    · have hge : d ≤ k := Nat.le_of_not_lt hk
      simp [hk, Nat.testBit_lt_two_pow (h3.trans_le (Nat.pow_le_pow_right (by decide) hge))]

theorem sum_deg3Row2 {d q0 q1 l0 l1 : ℕ} (h0 : l0 < 2 ^ d) {t : Fin d × Fin d × Fin d}
    (ht : tripleValid t = true) :
    (∑ j : Fin (2 * d), boolToZ2 ((deg3Row2 d q0 q1 t).testBit j.val) * maskOfNat (2 * d) (pack2 d l0 l1) j) =
      boolToZ2 (xor (deg3QLinBit d q0 l0 t.1 t.2.1 t.2.2) (deg3QLinBit d q1 l1 t.1 t.2.1 t.2.2)) := by
  rcases of_decide_eq_true ht with ⟨hab, hac, hbc⟩
  have h2d : 2 * d = d + d := by omega
  have hcast : ∀ f : Fin (2 * d) → ZMod 2,
      (∑ j : Fin (2 * d), f j) = (∑ k : Fin d, f ⟨k.val, by omega⟩) + (∑ k : Fin d, f ⟨d + k.val, by omega⟩) := fun f => by
    have := sum_fin_add_d (m := d) (d := d) (fun j => f ⟨j.val, by omega⟩)
    rw [← this]; refine Finset.sum_nbij (fun j => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) (fun _ _ => rfl)
  rw [hcast]
  have hlt0 := deg3QLinRowFast_lt (d := d) (q := q0) t.1 t.2.1 t.2.2
  have s0 : (∑ k : Fin d, boolToZ2 ((deg3Row2 d q0 q1 t).testBit k.val) * maskOfNat (2 * d) (pack2 d l0 l1) ⟨k.val, by omega⟩) =
      boolToZ2 (deg3QLinBit d q0 l0 t.1 t.2.1 t.2.2) := by
    rw [← sum_deg3QLinRowFast hab hac hbc]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [deg3Row2, pack2, maskOfNat, testBit_xor_shift hlt0, testBit_xor_shift h0, k.isLt, ↓reduceIte]
  have s1 : (∑ k : Fin d, boolToZ2 ((deg3Row2 d q0 q1 t).testBit (d + k.val)) * maskOfNat (2 * d) (pack2 d l0 l1) ⟨d + k.val, by omega⟩) =
      boolToZ2 (deg3QLinBit d q1 l1 t.1 t.2.1 t.2.2) := by
    rw [← sum_deg3QLinRowFast hab hac hbc]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hge : ¬ d + k.val < d := by omega
    simp only [deg3Row2, pack2, maskOfNat, testBit_xor_shift hlt0, testBit_xor_shift h0, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [s0, s1, boolToZ2_xor]

theorem sum_deg3Row3 {d q0 q1 q2 l0 l1 l2 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) {t : Fin d × Fin d × Fin d}
    (ht : tripleValid t = true) :
    (∑ j : Fin (3 * d), boolToZ2 ((deg3Row3 d q0 q1 q2 t).testBit j.val) * maskOfNat (3 * d) (pack3 d l0 l1 l2) j) =
      boolToZ2 (xor (xor (deg3QLinBit d q0 l0 t.1 t.2.1 t.2.2) (deg3QLinBit d q1 l1 t.1 t.2.1 t.2.2))
                    (deg3QLinBit d q2 l2 t.1 t.2.1 t.2.2)) := by
  rcases of_decide_eq_true ht with ⟨hab, hac, hbc⟩
  have hcast : ∀ f : Fin (3 * d) → ZMod 2,
      (∑ j : Fin (3 * d), f j) = (∑ j : Fin (2 * d), f ⟨j.val, by have := j.isLt; omega⟩) +
        (∑ k : Fin d, f ⟨2 * d + k.val, by have := k.isLt; omega⟩) := fun f => by
    have := sum_fin_add_d (m := 2 * d) (d := d) (fun j => f ⟨j.val, by have := j.isLt; omega⟩)
    rw [← this]; refine Finset.sum_nbij (fun j => ⟨j.val, by have := j.isLt; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun j _ => congrArg f (Fin.ext rfl))
  rw [hcast]
  have hr2 := deg3Row2_lt (d := d) (q0 := q0) (q1 := q1) t
  have hp2 := pack2_lt h0 h1
  have s01 : (∑ j : Fin (2 * d), boolToZ2 ((deg3Row3 d q0 q1 q2 t).testBit j.val) * maskOfNat (3 * d) (pack3 d l0 l1 l2) ⟨j.val, by have := j.isLt; omega⟩) =
      boolToZ2 (xor (deg3QLinBit d q0 l0 t.1 t.2.1 t.2.2) (deg3QLinBit d q1 l1 t.1 t.2.1 t.2.2)) := by
    rw [← sum_deg3Row2 h0 ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [maskOfNat]
    rw [deg3Row3, pack3, testBit_xor_shift hr2, testBit_xor_shift hp2, ite_eq_left j.isLt, ite_eq_left j.isLt]
  have s2 : (∑ k : Fin d, boolToZ2 ((deg3Row3 d q0 q1 q2 t).testBit (2 * d + k.val)) * maskOfNat (3 * d) (pack3 d l0 l1 l2) ⟨2 * d + k.val, by have := k.isLt; omega⟩) =
      boolToZ2 (deg3QLinBit d q2 l2 t.1 t.2.1 t.2.2) := by
    rw [← sum_deg3QLinRowFast hab hac hbc]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hge : ¬ 2 * d + k.val < 2 * d := by omega
    simp only [maskOfNat]
    rw [deg3Row3, pack3, testBit_xor_shift hr2, testBit_xor_shift hp2, ite_eq_right hge, ite_eq_right hge, Nat.add_sub_cancel_left]
  rw [s01, s2, ← boolToZ2_xor]

theorem sum_deg3Row4 {d q0 q1 q2 q3 l0 l1 l2 l3 : ℕ} (h0 : l0 < 2 ^ d) (h1 : l1 < 2 ^ d) (h2 : l2 < 2 ^ d)
    {t : Fin d × Fin d × Fin d} (ht : tripleValid t = true) :
    (∑ j : Fin (4 * d), boolToZ2 ((deg3Row4 d q0 q1 q2 q3 t).testBit j.val) * maskOfNat (4 * d) (pack4 d l0 l1 l2 l3) j) =
      boolToZ2 (xor (xor (xor (deg3QLinBit d q0 l0 t.1 t.2.1 t.2.2) (deg3QLinBit d q1 l1 t.1 t.2.1 t.2.2))
                         (deg3QLinBit d q2 l2 t.1 t.2.1 t.2.2))
                    (deg3QLinBit d q3 l3 t.1 t.2.1 t.2.2)) := by
  rcases of_decide_eq_true ht with ⟨hab, hac, hbc⟩
  have hcast : ∀ f : Fin (4 * d) → ZMod 2,
      (∑ j : Fin (4 * d), f j) = (∑ j : Fin (3 * d), f ⟨j.val, by have := j.isLt; omega⟩) +
        (∑ k : Fin d, f ⟨3 * d + k.val, by have := k.isLt; omega⟩) := fun f => by
    have := sum_fin_add_d (m := 3 * d) (d := d) (fun j => f ⟨j.val, by have := j.isLt; omega⟩)
    rw [← this]; refine Finset.sum_nbij (fun j => ⟨j.val, by have := j.isLt; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun j _ => congrArg f (Fin.ext rfl))
  rw [hcast]
  have hr3 := deg3Row3_lt (d := d) (q0 := q0) (q1 := q1) (q2 := q2) t
  have hp3 := pack3_lt h0 h1 h2
  have s012 : (∑ j : Fin (3 * d), boolToZ2 ((deg3Row4 d q0 q1 q2 q3 t).testBit j.val) * maskOfNat (4 * d) (pack4 d l0 l1 l2 l3) ⟨j.val, by have := j.isLt; omega⟩) =
      boolToZ2 (xor (xor (deg3QLinBit d q0 l0 t.1 t.2.1 t.2.2) (deg3QLinBit d q1 l1 t.1 t.2.1 t.2.2))
                    (deg3QLinBit d q2 l2 t.1 t.2.1 t.2.2)) := by
    rw [← sum_deg3Row3 h0 h1 ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [maskOfNat]
    rw [deg3Row4, pack4, testBit_xor_shift hr3, testBit_xor_shift hp3, ite_eq_left j.isLt, ite_eq_left j.isLt]
  have s3 : (∑ k : Fin d, boolToZ2 ((deg3Row4 d q0 q1 q2 q3 t).testBit (3 * d + k.val)) * maskOfNat (4 * d) (pack4 d l0 l1 l2 l3) ⟨3 * d + k.val, by have := k.isLt; omega⟩) =
      boolToZ2 (deg3QLinBit d q3 l3 t.1 t.2.1 t.2.2) := by
    rw [← sum_deg3QLinRowFast hab hac hbc]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hge : ¬ 3 * d + k.val < 3 * d := by omega
    simp only [maskOfNat]
    rw [deg3Row4, pack4, testBit_xor_shift hr3, testBit_xor_shift hp3, ite_eq_right hge, ite_eq_right hge, Nat.add_sub_cancel_left]
  rw [s012, s3, ← boolToZ2_xor]

/-- Helper: `altMat (linForm u * linForm v) i j = u i * v j + v i * u j`. -/
theorem altMat_linForm_mul_linForm {d : ℕ} (u v : Fin d → ZMod 2) (i j : Fin d) :
    altMat (linForm u * linForm v) i j = u i * v j + v i * u j := by
  have hu : u = maskOfNat d (natOfMask u) := (maskOfNat_natOfMask u).symm
  have hv : v = maskOfNat d (natOfMask v) := (maskOfNat_natOfMask v).symm
  conv_lhs => rw [hu, hv]
  rw [linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero, altMat_quadFunOfMask,
      quadBit_wedgeQMask]
  by_cases hij : i = j
  · subst hij; simp [boolToZ2]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
  · simp only [boolToZ2_xor, boolToZ2_and]
    have hbu : ∀ k : Fin d, boolToZ2 ((natOfMask u).testBit k.val) = u k := fun k => by
      have := congrFun hu k; simpa [maskOfNat] using this.symm
    have hbv : ∀ k : Fin d, boolToZ2 ((natOfMask v).testBit k.val) = v k := fun k => by
      have := congrFun hv k; simpa [maskOfNat] using this.symm
    simp only [hbu, hbv]; ring

/-- **B1-same witness** ruling out one `(mf, m_vec)` with `Sdiff = Q(mf) + r₀`:
either `rk(Sdiff) ≥ 6` (`pf6`) or `rk(Sdiff) ≥ 4 ∧ ∃ v ∈ ker(Sdiff), ⟨v, m_vec⟩ = 1` (`pf4Ker`). -/
inductive B1SameWit (d : ℕ) where
  | pf6 (i0 i1 i2 i3 i4 i5 : Fin d)
  | pf4Ker (a b c e : Fin d) (kerVec : ℕ)

def checkB1SameWit (d m_vec sdiff : ℕ) : B1SameWit d → Bool
  | .pf6 i0 i1 i2 i3 i4 i5 => pf6Bool d sdiff i0 i1 i2 i3 i4 i5
  | .pf4Ker a b c e v =>
      pf4Bool d sdiff a b c e && tAnnihilates d sdiff v && parityBits d (v &&& m_vec)

/-- Soundness of `B1SameWit`: rules out `altMat(Q(sdiff)) = altMat(u₁*v₁ + m*v₂)`. -/
theorem b1SameWit_sound {d m_vec sdiff : ℕ} {w : B1SameWit d}
    (hchk : checkB1SameWit d m_vec sdiff w = true)
    {u₁ v₁ v₂ : Fin d → ZMod 2}
    (halt : altMat (quadFunOfMask d sdiff) =
            altMat (linForm u₁ * linForm v₁ + linForm (maskOfNat d m_vec) * linForm v₂)) :
    False := by
  cases w with
  | pf6 i0 i1 i2 i3 i4 i5 =>
      have hnot4 := pf6Bool_to_not_hasAltRankLe4 i0 i1 i2 i3 i4 i5 hchk
      apply hnot4
      rw [halt, altMat_add]
      exact hasAltRankLe_add
        (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
        (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
  | pf4Ker a b c e v =>
      unfold checkB1SameWit at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hpf4, hann⟩, hdot⟩
      have hnot2 := pf4Bool_to_not_hasAltRankLe2 a b c e hpf4
      set m := maskOfNat d m_vec
      set vv := maskOfNat d v
      have hmv : (∑ j : Fin d, m j * vv j) = 1 := by
        have h1 := congrArg boolToZ2 hdot
        rw [parityBits_eq_sum] at h1
        have ht1 : boolToZ2 true = 1 := rfl
        rw [ht1] at h1
        simpa [m, vv, maskOfNat, Nat.testBit_and, boolToZ2_and, mul_comm] using h1
      set α : ZMod 2 := ∑ j : Fin d, v₁ j * vv j
      set β : ZMod 2 := ∑ j : Fin d, u₁ j * vv j
      set γ : ZMod 2 := ∑ j : Fin d, v₂ j * vv j
      have hv2_eq : ∀ i : Fin d, v₂ i = α * u₁ i + β * v₁ i + γ * m i := by
        intro i
        have hrow : (∑ j : Fin d, altMat (quadFunOfMask d sdiff) i j * vv j) = 0 := by
          have ha := congrArg boolToZ2 (tAnnihilates_sound hann i)
          rw [parityBits_eq_sum] at ha
          have hf0 : boolToZ2 false = 0 := rfl
          rw [hf0] at ha
          simpa [vv, maskOfNat, altMat_quadFunOfMask, Nat.testBit_and, boolToZ2_and, testBit_altRowNat, mul_comm] using ha
        rw [halt] at hrow
        simp_rw [altMat_add, Matrix.add_apply, altMat_linForm_mul_linForm] at hrow
        have hexp : (∑ j : Fin d, (u₁ i * v₁ j + v₁ i * u₁ j + (m i * v₂ j + v₂ i * m j)) * vv j) =
            α * u₁ i + β * v₁ i + γ * m i + v₂ i := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hmv, mul_one]; ring
        rw [hexp] at hrow
        exact (z2_eq_of_add_zero hrow).symm
      have hrk2_of : ∀ (A B : Fin d → ZMod 2),
          (∀ i j : Fin d, altMat (quadFunOfMask d sdiff) i j = A i * B j + B i * A j) → False := by
        intro A B hAB
        apply hnot2
        have hm_eq : altMat (quadFunOfMask d sdiff) = altMat (linForm A * linForm B) := by
          ext i j; rw [hAB i j, altMat_linForm_mul_linForm]
        rw [hm_eq]
        exact hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _)
      have hSij : ∀ i j : Fin d,
          altMat (quadFunOfMask d sdiff) i j =
            u₁ i * v₁ j + v₁ i * u₁ j + α * (m i * u₁ j + u₁ i * m j) + β * (m i * v₁ j + v₁ i * m j) := by
        intro i j
        rw [halt, altMat_add, Matrix.add_apply, altMat_linForm_mul_linForm, altMat_linForm_mul_linForm,
            hv2_eq i, hv2_eq j]
        have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
      rcases z2_eq_0_or_1 α with hα | hα <;> rcases z2_eq_0_or_1 β with hβ | hβ
      · exact hrk2_of u₁ v₁ (fun i j => by rw [hSij i j, hα, hβ]; simp)
      · exact hrk2_of (u₁ + m) v₁ (fun i j => by rw [hSij i j, hα, hβ]; simp [Pi.add_apply]; ring)
      · exact hrk2_of u₁ (v₁ + m) (fun i j => by rw [hSij i j, hα, hβ]; simp [Pi.add_apply]; ring)
      · exact hrk2_of (u₁ + m) (v₁ + m) (fun i j => by
          rw [hSij i j, hα, hβ]; simp [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2])

/-- **B2-in / B3-in witness** ruling out one `(mf, r₀)` with `Sdiff = Q(mf) + r₀` and active `q_act`:
either `rk(Sdiff) ≥ 4` (`pf4`) or `Sdiff ≠ 0` and every row of `Sdiff` kills `deg3(q_act, ·)`. -/
inductive B23InWit (d : ℕ) where
  | pf4 (a b c e : Fin d)
  | rowsKillDeg3

def checkB23InWit (d q_act sdiff : ℕ) : B23InWit d → Bool
  | .pf4 a b c e => pf4Bool d sdiff a b c e
  | .rowsKillDeg3 =>
      (List.finRange d).any (fun i => altRowNat d sdiff i != 0) &&
      (List.finRange d).all (fun i => checkDeg3QLinZero d q_act (altRowNat d sdiff i))

theorem b23InWit_sound {d q_act sdiff l_act : ℕ} {w : B23InWit d}
    (hchk : checkB23InWit d q_act sdiff w = true)
    (hdeg3_ne : ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ deg3QLinBit d q_act l_act a b c = true)
    {w2 : Fin d → ZMod 2}
    (halt : altMat (quadFunOfMask d sdiff) = altMat (linForm (maskOfNat d l_act) * linForm w2)) :
    False := by
  cases w with
  | pf4 a b c e =>
      have hnot2 := pf4Bool_to_not_hasAltRankLe2 a b c e hchk
      rw [halt] at hnot2
      exact hnot2 (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
  | rowsKillDeg3 =>
      unfold checkB23InWit at hchk
      rw [Bool.and_eq_true, List.any_eq_true] at hchk
      rcases hchk with ⟨⟨i₀, _, hi₀_ne⟩, hrows⟩
      -- Extract `j₀` with `quadBit d sdiff i₀ j₀ = true`:
      have hex_j : ∃ j₀ : Fin d, quadBit d sdiff i₀ j₀ = true := by
        by_contra hno
        push Not at hno
        have h0 : altRowNat d sdiff i₀ = 0 := by
          apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
          by_cases ht : t < d
          · rw [show t = (⟨t, ht⟩ : Fin d).val from rfl, testBit_altRowNat]
            exact Bool.eq_false_iff.mpr (hno ⟨t, ht⟩)
          · have hlt : altRowNat d sdiff i₀ < 2 ^ d := by
              unfold altRowNat
              have hf : ∀ (l : List (Fin d)) (init : ℕ), init < 2 ^ d →
                  l.foldl (fun acc j => if quadBit d sdiff i₀ j then acc ^^^ (1 <<< j.val) else acc) init < 2 ^ d := by
                intro l; induction l with
                | nil => intro _ hi; exact hi
                | cons j js ih =>
                    intro init hi; rw [List.foldl_cons]; apply ih
                    split_ifs
                    · refine Nat.xor_lt_two_pow hi ?_
                      rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt
                    · exact hi
              exact hf _ 0 (Nat.two_pow_pos d)
            exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h0] at hi₀_ne
      rcases hex_j with ⟨j₀, hij₀⟩
      set u := maskOfNat d l_act
      have hdet : u i₀ * w2 j₀ + w2 i₀ * u j₀ = 1 := by
        have h1 := congrFun (congrFun halt i₀) j₀
        rw [altMat_quadFunOfMask, altMat_linForm_mul_linForm, hij₀] at h1
        exact h1.symm
      -- Show `l_act` agrees on `Fin d` with `(if u j₀ = 1 then row i₀ else 0) ^^^ (if u i₀ = 1 then row j₀ else 0)`!
      set r_i := altRowNat d sdiff i₀
      set r_j := altRowNat d sdiff j₀
      set comb := (if u j₀ = 1 then r_i else 0) ^^^ (if u i₀ = 1 then r_j else 0)
      have hbits : ∀ k : Fin d, l_act.testBit k.val = comb.testBit k.val := by
        intro k
        apply boolToZ2_inj
        have hki : boolToZ2 (r_i.testBit k.val) = u k * w2 i₀ + w2 k * u i₀ := by
          rw [testBit_altRowNat, quadBit_symm d sdiff i₀ k]
          have h1 := congrFun (congrFun halt k) i₀
          rw [altMat_quadFunOfMask, altMat_linForm_mul_linForm] at h1; exact h1
        have hkj : boolToZ2 (r_j.testBit k.val) = u k * w2 j₀ + w2 k * u j₀ := by
          rw [testBit_altRowNat, quadBit_symm d sdiff j₀ k]
          have h1 := congrFun (congrFun halt k) j₀
          rw [altMat_quadFunOfMask, altMat_linForm_mul_linForm] at h1; exact h1
        have hcomb_k : boolToZ2 (comb.testBit k.val) = u j₀ * boolToZ2 (r_i.testBit k.val) + u i₀ * boolToZ2 (r_j.testBit k.val) := by
          simp only [comb, Nat.testBit_xor, boolToZ2_xor]
          rcases z2_eq_0_or_1 (u j₀) with h1 | h1 <;> rcases z2_eq_0_or_1 (u i₀) with h2 | h2 <;> simp [h1, h2, boolToZ2]
        rw [hcomb_k, hki, hkj]
        change u k = u j₀ * (u k * w2 i₀ + w2 k * u i₀) + u i₀ * (u k * w2 j₀ + w2 k * u j₀)
        have hcalc : u j₀ * (u k * w2 i₀ + w2 k * u i₀) + u i₀ * (u k * w2 j₀ + w2 k * u j₀) =
            u k * (u i₀ * w2 j₀ + w2 i₀ * u j₀) := by
          have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
        rw [hcalc, hdet, mul_one]
      rcases hdeg3_ne with ⟨a, b, c, hab, hac, hbc, htrue⟩
      have hkill_i : deg3QLinBit d q_act r_i a b c = false :=
        checkDeg3QLinZero_sound (List.all_eq_true.mp hrows i₀ (List.mem_finRange i₀)) hab hac hbc
      have hkill_j : deg3QLinBit d q_act r_j a b c = false :=
        checkDeg3QLinZero_sound (List.all_eq_true.mp hrows j₀ (List.mem_finRange j₀)) hab hac hbc
      have hkill_comb : deg3QLinBit d q_act comb a b c = false := by
        simp only [comb, deg3QLinBit_xor_lin]
        split_ifs <;> simp [hkill_i, hkill_j, deg3QLinBit_zero_lin]
      have heq_bit : deg3QLinBit d q_act l_act a b c = deg3QLinBit d q_act comb a b c := by
        unfold deg3QLinBit; rw [hbits a, hbits b, hbits c]
      rw [heq_bit, hkill_comb] at htrue; exact absurd htrue (by decide)

/-! ## Section 3: General Arbitrary-`kB` 2-Plane Canonicalization & Incremental `sig4` Checker -/

/-- For ANY distinct nonzero `u, v < 2 ^ k`, the 2-plane `{u, v, u ^^^ v}` has a canonical
representative `(i1, i2)` with `0 < i1 < i2 < (i1 ^^^ i2)` and `i1, i2 < 2 ^ k`! -/
theorem exists_canonPlane_of_indep {k u v : ℕ} (hu : u < 2 ^ k) (hv : v < 2 ^ k)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    ∃ i1 i2 : ℕ, 0 < i1 ∧ i1 < i2 ∧ i2 < (i1 ^^^ i2) ∧ i1 < 2 ^ k ∧ i2 < 2 ^ k ∧
      ((i1 = u ∧ i2 = v) ∨ (i1 = v ∧ i2 = u) ∨
       (i1 = u ∧ i2 = u ^^^ v) ∨ (i1 = u ^^^ v ∧ i2 = u) ∨
       (i1 = v ∧ i2 = u ^^^ v) ∨ (i1 = u ^^^ v ∧ i2 = v)) := by
  set w := u ^^^ v
  have hw : w < 2 ^ k := Nat.xor_lt_two_pow hu hv
  have hw0 : w ≠ 0 := by
    intro h; apply huv; apply Nat.eq_of_testBit_eq; intro t
    have ht := congrArg (fun x => x.testBit t) h
    simp only [w, Nat.testBit_xor, Nat.zero_testBit] at ht
    cases hu1 : u.testBit t <;> cases hv1 : v.testBit t <;> simp_all
  have huw : u ≠ w := by
    intro h; apply hv0; apply Nat.eq_of_testBit_eq; intro t
    have ht := congrArg (fun x => x.testBit t) h
    simp only [w, Nat.testBit_xor] at ht
    cases hu1 : u.testBit t <;> cases hv1 : v.testBit t <;> simp_all
  have hvw : v ≠ w := by
    intro h; apply hu0; apply Nat.eq_of_testBit_eq; intro t
    have ht := congrArg (fun x => x.testBit t) h
    simp only [w, Nat.testBit_xor] at ht
    cases hu1 : u.testBit t <;> cases hv1 : v.testBit t <;> simp_all
  have hxu : u ^^^ w = v := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [w, Nat.testBit_xor]
    cases u.testBit t <;> cases v.testBit t <;> rfl
  have hxv : v ^^^ w = u := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [w, Nat.testBit_xor]
    cases u.testBit t <;> cases v.testBit t <;> rfl
  have hwu : w ^^^ u = v := by rw [Nat.xor_comm, hxu]
  have hwv : w ^^^ v = u := by rw [Nat.xor_comm, hxv]
  have hvu : v ^^^ u = w := Nat.xor_comm v u
  rcases lt_or_gt_of_ne huv with h1 | h1
  · rcases lt_or_gt_of_ne hvw with h2 | h2
    · exact ⟨u, v, by omega, h1, h2, hu, hv, Or.inl ⟨rfl, rfl⟩⟩
    · rcases lt_or_gt_of_ne huw with h3 | h3
      · exact ⟨u, w, by omega, h3, by rw [hxu]; exact h2, hu, hw, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨w, u, by omega, h3, by rw [hwu]; exact h1, hw, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  · rcases lt_or_gt_of_ne huw with h2 | h2
    · exact ⟨v, u, by omega, h1, by rw [hvu]; exact h2, hv, hu, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rcases lt_or_gt_of_ne hvw with h3 | h3
      · exact ⟨v, w, by omega, h3, by rw [hxv]; exact h2, hv, hw, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      · exact ⟨w, v, by omega, h3, by rw [hwv]; exact h1, hw, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

/-! ## Section 4: Fast Packed-`ℕ` Helpers, `TrapBaseData`, & One-Slack Master Step -/

/-- Strict CBV XOR-fold over a list of RREF row witnesses. -/
def foldXorComb {α : Type} (rowMask : α → ℕ) : List α → ℕ → ℕ
  | [], acc => acc
  | a :: tl, acc => forceNat (acc ^^^ rowMask a) (foldXorComb rowMask tl)

theorem foldXorComb_eq {α : Type} (rowMask : α → ℕ) (l : List α) (init : ℕ) :
    foldXorComb rowMask l init = l.foldl (fun acc a => acc ^^^ rowMask a) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih => simp only [foldXorComb, forceNat_eq, List.foldl_cons, ih]

/-- Strict CBV Bool XOR-fold over a list of RREF RHS witnesses. -/
def foldXorBool {α : Type} (rhs : α → Bool) : List α → Bool → Bool
  | [], acc => acc
  | a :: tl, false => foldXorBool rhs tl (rhs a)
  | a :: tl, true => foldXorBool rhs tl (!(rhs a))

theorem foldXorBool_eq {α : Type} (rhs : α → Bool) (l : List α) (init : Bool) :
    foldXorBool rhs l init = l.foldl (fun acc a => xor acc (rhs a)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
      cases init <;> simp only [foldXorBool, List.foldl_cons, Bool.false_xor, Bool.true_xor, ih]

/-- Bitmask OR of `1 <<< j` for `j ∈ l` (CBV via `forceNat`). -/
def bitMaskOfList : List ℕ → ℕ → ℕ
  | [], acc => acc
  | j :: js, acc => forceNat (acc ||| (1 <<< j)) (bitMaskOfList js)

/-- Bitmask OR of `1 <<< pe.piv` for `pe ∈ eqs` (CBV via `forceNat`). -/
def pivMaskOfEqs {α : Type} : List (PivEq α) → ℕ → ℕ
  | [], acc => acc
  | pe :: rest, acc => forceNat (acc ||| (1 <<< pe.piv)) (pivMaskOfEqs rest)

private theorem testBit_bitMaskOfList (l : List ℕ) (acc k : ℕ) :
    (bitMaskOfList l acc).testBit k = true ↔ acc.testBit k = true ∨ k ∈ l := by
  induction l generalizing acc with
  | nil => simp [bitMaskOfList]
  | cons j js ih =>
      simp only [bitMaskOfList, forceNat_eq, ih, Nat.testBit_or, Bool.or_eq_true,
        Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
      grind

private theorem testBit_pivMaskOfEqs {α : Type} (eqs : List (PivEq α)) (acc k : ℕ) :
    (pivMaskOfEqs eqs acc).testBit k = true ↔ acc.testBit k = true ∨ k ∈ eqs.map PivEq.piv := by
  induction eqs generalizing acc with
  | nil => simp [pivMaskOfEqs]
  | cons pe rest ih =>
      simp only [pivMaskOfEqs, forceNat_eq, ih, Nat.testBit_or, Bool.or_eq_true,
        Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, List.map_cons, List.mem_cons]
      grind

/-- Ultra-fast bitwise + CBV + SWAR `parity64` checker for `RrefWit α` (`n_vars ≤ 64`). -/
def checkRrefWitFast {α : Type} (n_vars : ℕ) (rowMask : α → ℕ) (rhs : α → Bool)
    (valid : α → Bool) : RrefWit α → Bool
  | .inconsistent comb =>
      comb.all valid &&
      (foldXorComb rowMask comb 0 == 0) &&
      (foldXorBool rhs comb false == true)
  | .solved freeVars part kerBasis pivEqs =>
      (n_vars ≤ 64) &&
      forceNat (1 <<< n_vars) fun bound =>
      forceNat (pivMaskOfEqs pivEqs 0) fun pivMask =>
      forceNat (bitMaskOfList freeVars 0) fun freeMask =>
      (kerBasis.length == freeVars.length) &&
      (part < bound) &&
      (pivMask < bound) &&
      (freeMask < bound) &&
      ((pivMask ||| freeMask) == bound - 1) &&
      ((part &&& freeMask) == 0) &&
      kerBasis.all (fun kb => kb < bound) &&
      (freeVars.zipIdx 0).all (fun ⟨fv, fi⟩ =>
        (kerBasis.zipIdx 0).all (fun ⟨kb, ki⟩ => kb.testBit fv == (ki == fi))) &&
      pivEqs.all (fun pe =>
        (pe.piv < n_vars) &&
        ((pe.mask &&& pivMask) == (1 <<< pe.piv)) &&
        pe.comb.all valid &&
        (foldXorComb rowMask pe.comb 0 == pe.mask) &&
        (foldXorBool rhs pe.comb false == pe.rhs) &&
        (parity64 (pe.mask &&& part) == pe.rhs) &&
        kerBasis.all (fun kb => !(parity64 (pe.mask &&& kb))))

theorem checkRrefWitFast_implies {α : Type} {n_vars : ℕ} {rowMask : α → ℕ} {rhs : α → Bool}
    {valid : α → Bool} {w : RrefWit α}
    (h : checkRrefWitFast n_vars rowMask rhs valid w = true) :
    checkRrefWit n_vars rowMask rhs valid w = true := by
  cases w with
  | inconsistent comb =>
      simp only [checkRrefWitFast, checkRrefWit, foldXorComb_eq, foldXorBool_eq] at h ⊢
      exact h
  | solved freeVars part kerBasis pivEqs =>
      simp only [checkRrefWitFast, checkRrefWit, forceNat_eq, Bool.and_eq_true, decide_eq_true_iff,
        beq_iff_eq, Nat.one_shiftLeft] at h ⊢
      rcases h with ⟨hn, ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hpart_lt⟩, hpiv_lt⟩, hfree_lt⟩, hcov⟩, hpart_free⟩, hker_lt⟩, hfree_k⟩, hpivs⟩⟩
      set pivMask := pivMaskOfEqs pivEqs 0
      set freeMask := bitMaskOfList freeVars 0
      have hpiv_bit : ∀ k, pivMask.testBit k = true ↔ k ∈ pivEqs.map PivEq.piv := fun k => by
        simpa [pivMask] using testBit_pivMaskOfEqs pivEqs 0 k
      have hfree_bit : ∀ k, freeMask.testBit k = true ↔ k ∈ freeVars := fun k => by
        simpa [freeMask] using testBit_bitMaskOfList freeVars 0 k
      refine ⟨⟨⟨⟨⟨⟨hlen, hpart_lt⟩, hker_lt⟩, ?_⟩, ?_⟩, hfree_k⟩, ?_⟩
      · rw [List.all_eq_true]; intro j hj
        have hj_lt : j < n_vars := List.mem_range.mp hj
        have hbit : (pivMask ||| freeMask).testBit j = true := by
          rw [hcov, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj_lt
        rw [Nat.testBit_or, Bool.or_eq_true, hpiv_bit, hfree_bit] at hbit
        rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
        exact hbit
      · rw [List.all_eq_true]; intro fv hfv
        have hfm : freeMask.testBit fv = true := (hfree_bit fv).mpr hfv
        have hfv_lt : fv < n_vars := by
          by_contra hge
          have h0 : freeMask.testBit fv = false :=
            Nat.testBit_lt_two_pow (hfree_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [h0] at hfm; exact absurd hfm (by decide)
        have hpf0 : part.testBit fv = false := by
          have hb := congrArg (fun x => x.testBit fv) hpart_free
          rw [Nat.testBit_and, hfm, Bool.and_true, Nat.zero_testBit] at hb
          exact hb
        simp [hfv_lt, hpf0]
      · rw [List.all_eq_true] at hpivs ⊢
        intro pe hpe
        have hp := hpivs pe hpe
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, foldXorComb_eq, foldXorBool_eq] at hp ⊢
        rcases hp with ⟨⟨⟨⟨⟨⟨h1, hmask_piv⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
        have h2 : pe.mask.testBit pe.piv = true := by
          have hb := congrArg (fun x => x.testBit pe.piv) hmask_piv
          rw [Nat.testBit_and, Nat.testBit_two_pow, decide_eq_true rfl] at hb
          exact (Bool.and_eq_true _ _).mp hb |>.1
        have h3 : (List.map PivEq.piv pivEqs).all (fun p2 => p2 == pe.piv || !pe.mask.testBit p2) = true := by
          rw [List.all_eq_true]; intro p2 hp2
          rw [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
          by_cases heq : p2 = pe.piv
          · left; exact heq
          · right
            have hpm : pivMask.testBit p2 = true := (hpiv_bit p2).mpr hp2
            have hb := congrArg (fun x => x.testBit p2) hmask_piv
            rw [Nat.testBit_and, hpm, Bool.and_true, Nat.testBit_two_pow,
              decide_eq_false (Ne.symm heq)] at hb
            exact hb
        refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, ?_⟩
        · rwa [parity64_eq_parityBits hn (and_lt_two_pow_right hpart_lt)] at h7
        · rw [List.all_eq_true] at h8 ⊢
          intro kb hkb
          have hkb_lt : kb < 2 ^ n_vars := of_decide_eq_true (List.all_eq_true.mp hker_lt kb hkb)
          have hk := h8 kb hkb
          rwa [parity64_eq_parityBits hn (and_lt_two_pow_right hkb_lt)] at hk

theorem rrefWitFast_sound {α : Type} {n_vars : ℕ} (rowMask : α → ℕ) (rhs : α → Bool) (valid : α → Bool)
    (V : Fin n_vars → ZMod 2)
    (heq : ∀ a : α, valid a = true →
      (∑ j : Fin n_vars, boolToZ2 ((rowMask a).testBit j.val) * V j) = boolToZ2 (rhs a))
    (w : RrefWit α) (hchk : checkRrefWitFast n_vars rowMask rhs valid w = true) :
    match w with
    | .inconsistent _ => False
    | .solved _ part kerBasis _ =>
        ∃ c : Fin (2 ^ kerBasis.length), natOfMask V = part ^^^ listXorComb kerBasis c.val := by
  cases w <;> exact rrefWit_sound rowMask rhs valid V heq _ (checkRrefWitFast_implies hchk)

/-- Tree-structured affine-space quantifier `∀ c, f (part ^^^ listXorComb ker c) = true` (1 XOR/node!). -/
def forAllAff (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], cur => f cur
  | m :: ms, cur =>
      forAllAff f ms cur &&
      forceNat (cur ^^^ m) (forAllAff f ms)

theorem forAllAff_sound {f : ℕ → Bool} {ker : List ℕ} {part : ℕ}
    (h : forAllAff f ker part = true) (c : ℕ) :
    f (part ^^^ listXorComb ker c) = true := by
  unfold listXorComb
  have hgo : ∀ (l : List ℕ) (k init : ℕ), forAllAff f l init = true →
      f ((l.zipIdx k).foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) init) = true := by
    intro l; induction l with
    | nil => intro _ init h1; simpa [forAllAff] using h1
    | cons m ms ih =>
        intro k init h1
        simp only [forAllAff, Bool.and_eq_true, forceNat_eq] at h1
        rw [List.zipIdx_cons, List.foldl_cons]; dsimp only
        cases c.testBit k
        · exact ih (k + 1) init h1.1
        · exact ih (k + 1) (init ^^^ m) h1.2
  have hshift : ∀ (l : List (ℕ × ℕ)) (p init : ℕ),
      p ^^^ l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) init =
      l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) (p ^^^ init) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons q qs ih =>
        rcases q with ⟨m, idx⟩; intro p init; rw [List.foldl_cons, List.foldl_cons]; dsimp only
        cases c.testBit idx
        · exact ih p init
        · simp only [↓reduceIte]; rw [Nat.xor_assoc]; exact ih p (init ^^^ m)
  rw [hshift (ker.zipIdx 0) part 0, Nat.xor_zero]
  exact hgo ker 0 part h

/-- Collect the full linear span of a small basis `ker` (`|ker| ≤ 2`, so `≤ 4` entries) for O(1) membership. -/
def collectAffGo : List ℕ → ℕ → List ℕ → List ℕ
  | [], cur, acc => cur :: acc
  | m :: ms, cur, acc =>
      let acc1 := collectAffGo ms cur acc
      forceNat (cur ^^^ m) fun cur' => collectAffGo ms cur' acc1

def collectAff (ker : List ℕ) : List ℕ :=
  collectAffGo ker 0 []

theorem deg3QLinBit_of_mem_collectAff {d q : ℕ} (hd : d ≤ 16) {ker : List ℕ}
    (hall : ker.all (checkDeg3ZeroPacked d (packMatOfMask d q)) = true)
    {v : ℕ} (hv : v ∈ collectAff ker)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    deg3QLinBit d q v a b c = false := by
  have hgo : ∀ (l : List ℕ) (cur : ℕ) (acc : List ℕ),
      l.all (checkDeg3ZeroPacked d (packMatOfMask d q)) = true →
      deg3QLinBit d q cur a b c = false →
      (∀ x ∈ acc, deg3QLinBit d q x a b c = false) →
      ∀ x ∈ collectAffGo l cur acc, deg3QLinBit d q x a b c = false := by
    intro l; induction l with
    | nil =>
        intro cur acc _ hcur hacc x hx
        simp only [collectAffGo, List.mem_cons] at hx
        rcases hx with rfl | ht; exact hcur; exact hacc x ht
    | cons m ms ih =>
        intro cur acc hl hcur hacc x hx
        rw [List.all_cons, Bool.and_eq_true] at hl
        simp only [collectAffGo, forceNat_eq] at hx
        have hm0 : deg3QLinBit d q m a b c = false := checkDeg3ZeroPacked_sound hd hl.1 hab hac hbc
        have hcur' : deg3QLinBit d q (cur ^^^ m) a b c = false := by
          rw [deg3QLinBit_xor_lin, hcur, hm0]; rfl
        have hacc1 : ∀ y ∈ collectAffGo ms cur acc, deg3QLinBit d q y a b c = false :=
          ih cur acc hl.2 hcur hacc
        exact ih (cur ^^^ m) (collectAffGo ms cur acc) hl.2 hcur' hacc1 x hx
  exact hgo ker 0 [] hall (deg3QLinBit_zero_lin d q a b c) (fun _ h => by simp at h) v hv

/-- Bridge lemmas between packed `deg3Row*Packed` and `deg3Row*`. -/
theorem deg3RowOfPacked_eq {d q : ℕ} (hd : d ≤ 16) (a b c : Fin d) :
    deg3RowOfPacked (packMatOfMask d q) a.val b.val c.val = deg3QLinRowFast d q a b c := by
  unfold deg3RowOfPacked deg3QLinRowFast
  rw [testBit_packMatOfMask hd b c, testBit_packMatOfMask hd a c, testBit_packMatOfMask hd a b]

theorem deg3Row1Packed_eq {d q0 t : ℕ} (hd : d ≤ 16) (ha : t0 t < d) (hb : t1 t < d) (hc : t2 t < d) :
    deg3Row1Packed (packMatOfMask d q0) t = deg3Row1 d q0 (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) :=
  deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩

theorem deg3Row2Packed_eq {d q0 q1 t : ℕ} (hd : d ≤ 16) (ha : t0 t < d) (hb : t1 t < d) (hc : t2 t < d) :
    deg3Row2Packed d (packMatOfMask d q0) (packMatOfMask d q1) t =
      deg3Row2 d q0 q1 (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) := by
  unfold deg3Row2Packed deg3Row2; dsimp only
  rw [deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩]

theorem deg3Row3Packed_eq {d q0 q1 q2 t : ℕ} (hd : d ≤ 16) (ha : t0 t < d) (hb : t1 t < d) (hc : t2 t < d) :
    deg3Row3Packed d (packMatOfMask d q0) (packMatOfMask d q1) (packMatOfMask d q2) t =
      deg3Row3 d q0 q1 q2 (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) := by
  unfold deg3Row3Packed deg3Row3 deg3Row2; dsimp only
  rw [deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩]

theorem deg3Row4Packed_eq {d q0 q1 q2 q3 t : ℕ} (hd : d ≤ 16) (ha : t0 t < d) (hb : t1 t < d) (hc : t2 t < d) :
    deg3Row4Packed d (packMatOfMask d q0) (packMatOfMask d q1) (packMatOfMask d q2) (packMatOfMask d q3) t =
      deg3Row4 d q0 q1 q2 q3 (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) := by
  unfold deg3Row4Packed deg3Row4 deg3Row3 deg3Row2; dsimp only
  rw [deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      deg3RowOfPacked_eq hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩]

private theorem deg2QLinMask_lt (d q w : ℕ) : deg2QLinMask d q w < 2 ^ (d * (d - 1) / 2) := by
  unfold deg2QLinMask
  have hfi : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < d) → init < 2 ^ (d * (d - 1) / 2) →
      l.foldl (fun acc i => (List.range (d - (i + 1))).foldl (fun acc2 off =>
        let j := i + 1 + off
        if q.testBit (pairIdx d i j) && xor (w.testBit i) (w.testBit j) then
          acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc) init < 2 ^ (d * (d - 1) / 2) := by
    intro l; induction l with
    | nil => intro _ _ hi; exact hi
    | cons i is ih =>
        intro init hmem hi; rw [List.foldl_cons]
        apply ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        have hfj : ∀ (lj : List ℕ) (acc : ℕ), (∀ off ∈ lj, i + 1 + off < d) → acc < 2 ^ (d * (d - 1) / 2) →
            lj.foldl (fun acc2 off =>
              let j := i + 1 + off
              if q.testBit (pairIdx d i j) && xor (w.testBit i) (w.testBit j) then
                acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc < 2 ^ (d * (d - 1) / 2) := by
          intro lj; induction lj with
          | nil => intro _ _ ha; exact ha
          | cons off offs ihj =>
              intro acc hoff ha; rw [List.foldl_cons]
              apply ihj _ (fun x hx => hoff x (List.mem_cons_of_mem _ hx))
              dsimp only; split_ifs
              · refine Nat.xor_lt_two_pow ha ?_
                rw [Nat.one_shiftLeft]
                exact Nat.pow_lt_pow_right (by omega) (pairIdx_lt (by omega) (hoff off (List.mem_cons_self ..)))
              · exact ha
        exact hfj _ init (fun off hoff => by rw [List.mem_range] at hoff; omega) hi
  exact hfi _ 0 (fun i hi => by rw [List.mem_range] at hi; exact hi) (Nat.two_pow_pos _)

/-- Exact equality `deg2QLinPacked (starMasks d) q w = deg2QLinMask d q w` (unconditional!). -/
theorem deg2QLinPacked_eq_deg2QLinMask (d q w : ℕ) :
    deg2QLinPacked (starMasks d) q w = deg2QLinMask d q w := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < d * (d - 1) / 2
  · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
    have h1 := congrFun (congrFun (deg2QLinPacked_eq d q w) i) j
    simpa [quadBit, hij, testBit_deg2QLinMask hij j.isLt] using h1
  · rw [Nat.testBit_lt_two_pow ((deg2QLinPacked_lt d q w).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow ((deg2QLinMask_lt d q w).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Soundness of packed `checkB1SamePacked` via `b1SameWit_sound`! -/
theorem checkB1SamePacked_sound {d m_vec qA qB : ℕ} (hd : d ≤ 16)
    (hchk : checkB1SamePacked d m_vec (packMatOfMask d qA) (packMatOfMask d qB) = true)
    {u₁ v₁ v₂ : Fin d → ZMod 2}
    (halt : altMat (quadFunOfMask d (qA ^^^ qB)) =
            altMat (linForm u₁ * linForm v₁ + linForm (maskOfNat d m_vec) * linForm v₂)) :
    False := by
  unfold checkB1SamePacked at hchk
  simp only [forceNat_eq, ← packMatOfMask_xor hd] at hchk
  cases hpf : findPf4Packed d (packMatOfMask d (qA ^^^ qB)) with
  | none => rw [hpf] at hchk; simp at hchk
  | some p =>
      rcases p with ⟨p0, p1, p2, p3⟩
      rw [hpf] at hchk; dsimp only at hchk
      obtain ⟨hp0, hp1, hp2, hp3, hpf4⟩ := findPf4Packed_sound hd hpf
      split_ifs at hchk with h6
      · obtain ⟨i5, hi5, hi4_ex⟩ := anyBelow_eq_true.mp h6
        obtain ⟨i4, hi4, hpf6⟩ := anyBelow_eq_true.mp hi4_ex
        have hi4d : i4 < d := by omega
        have hpf6' : pf6Bool d (qA ^^^ qB) ⟨p0, hp0⟩ ⟨p1, hp1⟩ ⟨p2, hp2⟩ ⟨p3, hp3⟩ ⟨i4, hi4d⟩ ⟨i5, hi5⟩ = true :=
          (pf6Packed_eq_pf6Bool hd ⟨p0, hp0⟩ ⟨p1, hp1⟩ ⟨p2, hp2⟩ ⟨p3, hp3⟩ ⟨i4, hi4d⟩ ⟨i5, hi5⟩).symm.trans hpf6
        exact b1SameWit_sound (w := .pf6 ⟨p0, hp0⟩ ⟨p1, hp1⟩ ⟨p2, hp2⟩ ⟨p3, hp3⟩ ⟨i4, hi4d⟩ ⟨i5, hi5⟩) hpf6' halt
      · obtain ⟨k, hk_lt, hk⟩ := anyBelow_eq_true.mp hchk
        by_cases hskip : (k == p0 || k == p1 || k == p2 || k == p3) = true
        · simp [hskip] at hk
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk
          rcases hk with ⟨hk1, hk2⟩
          set c0 := xor (xor (((packMatOfMask d (qA ^^^ qB) >>> (p2 * 16)) &&& 65535).testBit p3 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit k)
                             (((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit p3 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p2 * 16)) &&& 65535).testBit k))
                        (((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit p2 &&
                         ((packMatOfMask d (qA ^^^ qB) >>> (p3 * 16)) &&& 65535).testBit k)
          set c1 := xor (xor (((packMatOfMask d (qA ^^^ qB) >>> (p2 * 16)) &&& 65535).testBit p3 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit k)
                             (((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit p3 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p2 * 16)) &&& 65535).testBit k))
                        (((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit p2 &&
                         ((packMatOfMask d (qA ^^^ qB) >>> (p3 * 16)) &&& 65535).testBit k)
          set c2 := xor (xor (((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit p3 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit k)
                             (((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit p3 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit k))
                        (((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit p1 &&
                         ((packMatOfMask d (qA ^^^ qB) >>> (p3 * 16)) &&& 65535).testBit k)
          set c3 := xor (xor (((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit p2 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit k)
                             (((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit p2 &&
                              ((packMatOfMask d (qA ^^^ qB) >>> (p1 * 16)) &&& 65535).testBit k))
                        (((packMatOfMask d (qA ^^^ qB) >>> (p0 * 16)) &&& 65535).testBit p1 &&
                         ((packMatOfMask d (qA ^^^ qB) >>> (p2 * 16)) &&& 65535).testBit k)
          set v := (1 <<< k) ^^^ (if c0 then 1 <<< p0 else 0) ^^^ (if c1 then 1 <<< p1 else 0) ^^^
                   (if c2 then 1 <<< p2 else 0) ^^^ (if c3 then 1 <<< p3 else 0)
          have hbit_lt : ∀ (b : Bool) (t : ℕ), t < d → (if b then 1 <<< t else 0) < 2 ^ d := fun b t ht => by
            cases b
            · exact Nat.two_pow_pos d
            · simp only [↓reduceIte, Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) ht
          have hv_lt : v < 2 ^ d :=
            Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
              (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk_lt)
              (hbit_lt c0 p0 hp0)) (hbit_lt c1 p1 hp1)) (hbit_lt c2 p2 hp2)) (hbit_lt c3 p3 hp3)
          have hd64 : d ≤ 64 := by omega
          refine b1SameWit_sound (w := .pf4Ker ⟨p0, hp0⟩ ⟨p1, hp1⟩ ⟨p2, hp2⟩ ⟨p3, hp3⟩ v) ?_ halt
          simp only [checkB1SameWit, Bool.and_eq_true, hpf4, true_and]
          refine ⟨?_, ?_⟩
          · unfold tAnnihilates; rw [List.all_eq_true]; intro i _
            have hi := allBelow_eq_true.mp hk1 i.val i.isLt
            rw [row_packMatOfMask hd i, parity64_eq_parityBits hd64 (and_lt_two_pow_left hv_lt)] at hi
            exact hi
          · rwa [parity64_eq_parityBits hd64 (and_lt_two_pow_left hv_lt)] at hk2

/-- Soundness of packed `checkB23InPacked` via `b23InWit_sound`! -/
theorem checkB23InPacked_sound {d q_act qA qB l_act : ℕ} (hd : d ≤ 16)
    (hchk : checkB23InPacked d (packMatOfMask d q_act) (packMatOfMask d qA) (packMatOfMask d qB) = true)
    (hdeg3_ne : ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ deg3QLinBit d q_act l_act a b c = true)
    {w2 : Fin d → ZMod 2}
    (halt : altMat (quadFunOfMask d (qA ^^^ qB)) = altMat (linForm (maskOfNat d l_act) * linForm w2)) :
    False := by
  unfold checkB23InPacked at hchk
  simp only [forceNat_eq, ← packMatOfMask_xor hd, Bool.or_eq_true] at hchk
  rcases hchk with hpf | hrows
  · obtain ⟨a, b, c, e, hpf4⟩ := hasPf4Packed_sound hd hpf
    exact b23InWit_sound (w := .pf4 a b c e) hpf4 hdeg3_ne halt
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hrows
    rcases hrows with ⟨hne, hall⟩
    refine b23InWit_sound (w := .rowsKillDeg3) ?_ hdeg3_ne halt
    simp only [checkB23InWit, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.any_eq_true]
      by_contra hno; push Not at hno
      apply hne; apply Nat.eq_of_testBit_eq; intro t
      rw [testBit_packMatOfMask_general hd, Nat.zero_testBit]
      split_ifs with hi hj
      · have h0 : altRowNat d (qA ^^^ qB) ⟨t / 16, hi⟩ = 0 := by
          have := hno ⟨t / 16, hi⟩ (List.mem_finRange _)
          simpa [bne_iff_ne] using this
        rw [← testBit_altRowNat d (qA ^^^ qB) ⟨t / 16, hi⟩ ⟨t % 16, hj⟩, h0]; exact Nat.zero_testBit _
      · rfl
      · rfl
    · rw [List.all_eq_true]; intro i _
      have hi := allBelow_eq_true.mp hall i.val i.isLt
      simp only [row_packMatOfMask hd i] at hi
      unfold checkDeg3QLinZero
      rw [List.all_eq_true]; intro a _
      rw [List.all_eq_true]; intro b _
      rw [Bool.or_eq_true]
      by_cases hab : a.val < b.val
      · right; rw [List.all_eq_true]; intro c _
        rw [Bool.or_eq_true]
        by_cases hbc : b.val < c.val
        · right
          have h0 := checkDeg3ZeroPacked_sound hd hi (a := a) (b := b) (c := c)
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
          simp [h0]
        · left; simp [hbc]
      · left; simp [hab]

/-- Fast `parity64`-based dual-kernel & coordinate helpers (`r₁ ≤ 64`, checks `< 2^r₁`). -/
def inDualKernelFast (checks : List ℕ) (m : ℕ) : Bool :=
  checks.all (fun c => !(parity64 (c &&& m)))

theorem inDualKernelFast_eq {r₁ : ℕ} (hr₁ : r₁ ≤ 64) {checks : List ℕ}
    (hchk : checks.all (fun c => c < 1 <<< r₁) = true) (m : ℕ) :
    inDualKernelFast checks m = inDualKernel r₁ checks m := by
  unfold inDualKernelFast inDualKernel
  induction checks with
  | nil => rfl
  | cons c cs ih =>
      rw [List.all_cons, Bool.and_eq_true] at hchk
      have hc_lt : c < 2 ^ r₁ := by have := of_decide_eq_true hchk.1; rwa [Nat.one_shiftLeft] at this
      simp only [List.all_cons, parity64_eq_parityBits hr₁ (and_lt_two_pow_left hc_lt), ih hchk.2]

def coordFromDualFast {kB : ℕ} (qtDual : Fin kB → ℕ) (m : ℕ) : ℕ :=
  (List.finRange kB).foldl (fun acc j => if parity64 (qtDual j &&& m) then acc ^^^ (1 <<< j.val) else acc) 0

theorem coordFromDualFast_eq {r₁ kB : ℕ} (hr₁ : r₁ ≤ 64) (qtDual : Fin kB → ℕ) {m : ℕ} (hm : m < 2 ^ r₁) :
    coordFromDualFast qtDual m = coordFromDual r₁ qtDual m := by
  unfold coordFromDualFast coordFromDual
  congr 1; funext acc j
  rw [parity64_eq_parityBits hr₁ (and_lt_two_pow_right hm)]

/-- Fast `parity64`-based `tauOfT` (`d ≤ 11` ⇒ `C(d,2) ≤ 55 ≤ 64`, `T < 2^C(d,2)`). -/
def tauOfTFastGo {r₁ : ℕ} (qms : Fin r₁ → ℕ) (T : ℕ) : List (Fin r₁) → ℕ → ℕ
  | [], acc => acc
  | r :: rs, acc =>
      if parity64 (T &&& qms r) then forceNat (acc ^^^ (1 <<< r.val)) (tauOfTFastGo qms T rs)
      else tauOfTFastGo qms T rs acc

def tauOfTFast {r₁ : ℕ} (qms : Fin r₁ → ℕ) (T : ℕ) : ℕ :=
  tauOfTFastGo qms T (List.finRange r₁) 0

theorem tauOfTFast_eq {d r₁ : ℕ} (hd : d ≤ 11) (qms : Fin r₁ → ℕ) {T : ℕ}
    (hT : T < 2 ^ (d * (d - 1) / 2)) :
    tauOfTFast qms T = tauOfT d qms T := by
  have hc64 : d * (d - 1) / 2 ≤ 64 := by
    have : d * (d - 1) ≤ 11 * 10 := Nat.mul_le_mul hd (by omega)
    omega
  unfold tauOfTFast tauOfT
  have hgo : ∀ (l : List (Fin r₁)) (acc : ℕ),
      tauOfTFastGo qms T l acc = l.foldl (fun a r => if pairDot d T (qms r) then a ^^^ (1 <<< r.val) else a) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons r rs ih =>
        intro acc
        simp only [tauOfTFastGo, List.foldl_cons, pairDot,
          parity64_eq_parityBits hc64 (and_lt_two_pow_left hT)]
        by_cases hp : parityBits (d * (d - 1) / 2) (T &&& qms r) = true <;>
          simp [hp, forceNat_eq, ih, pairDot]
  exact hgo (List.finRange r₁) 0

/-- Fast packed `tAnnihilates` using packed matrix `MT = packMatOfMaskFast d T`. -/
def tAnnihilatesPacked (d MT l : ℕ) : Bool :=
  if l == 0 then true else
  allBelow d (fun i => !(parity64 (l &&& ((MT >>> (i * 16)) &&& 65535))))

theorem tAnnihilatesPacked_implies {d T l : ℕ} (hd : d ≤ 16)
    (h : tAnnihilatesPacked d (packMatOfMask d T) l = true) :
    tAnnihilates d T l = true := by
  have hd64 : d ≤ 64 := by omega
  unfold tAnnihilatesPacked at h; unfold tAnnihilates
  rw [List.all_eq_true]; intro i _
  by_cases hl0 : l = 0
  · subst hl0; simp [parityBits]
  · simp only [beq_false_of_ne hl0, Bool.false_eq_true, ↓reduceIte] at h
    have hi := allBelow_eq_true.mp h i.val i.isLt
    rw [row_packMatOfMask hd i, parity64_eq_parityBits hd64 (and_lt_two_pow_right (altRowNat_lt d T i))] at hi
    exact hi

/-- Fast pre-validation of one `tPool` entry `(la, lb, Ts)` with `T < pBound = 2^C(d,2)`. -/
def checkTEntryFast {r₁ : ℕ} (d pBound : ℕ) (qms : Fin r₁ → ℕ) (qtChecks : List ℕ)
    (entry : ℕ × ℕ × List ℕ) : Bool :=
  (entry.2.2.length == qtChecks.length) &&
  (qtChecks.zip entry.2.2).all (fun ⟨chk, T⟩ =>
    (T < pBound) &&
    forceNat (packMatOfMaskFast d T) fun MT =>
    tAnnihilatesPacked d MT entry.1 &&
    tAnnihilatesPacked d MT entry.2.1 &&
    (tauOfTFast qms T == chk))

theorem checkTEntryFast_implies {d r₁ : ℕ} (hd : d ≤ 11) {qms : Fin r₁ → ℕ} {qtChecks : List ℕ}
    {entry : ℕ × ℕ × List ℕ}
    (h : checkTEntryFast d (1 <<< (d * (d - 1) / 2)) qms qtChecks entry = true) :
    checkTEntry d qms qtChecks entry = true ∧
    ∀ T ∈ entry.2.2, T < 2 ^ (d * (d - 1) / 2) := by
  have hd16 : d ≤ 16 := by omega
  unfold checkTEntryFast at h; unfold checkTEntry
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.one_shiftLeft] at h ⊢
  rcases h with ⟨hlen, hzip⟩
  refine ⟨⟨hlen, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hzip ⊢
    rintro ⟨chk, T⟩ hm
    have hp := hzip (chk, T) hm
    simp only [Bool.and_eq_true, decide_eq_true_iff, forceNat_eq, beq_iff_eq] at hp ⊢
    rcases hp with ⟨hTlt, ⟨hTa, hTb⟩, htau⟩
    rw [packMatOfMaskFast_eq hd16] at hTa hTb
    rw [tauOfTFast_eq hd qms hTlt] at htau
    exact ⟨⟨tAnnihilatesPacked_implies hd16 hTa, tAnnihilatesPacked_implies hd16 hTb⟩, htau⟩
  · intro T hTm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hTm
    have hzm : (qtChecks[i]'(hlen ▸ hi), entry.2.2[i]) ∈ qtChecks.zip entry.2.2 := by
      rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip, ← hlen, min_self]; exact hi, by simp⟩
    have hp := List.all_eq_true.mp hzip _ hzm
    simp only [Bool.and_eq_true, decide_eq_true_iff] at hp
    exact hp.1

/-- Non-dependent data for ONE certified trap subspace `Q_trap ≤ F₂^{r₁}` (packed-`ℕ` + shared `SigTree` + `TPoolTree` + `noneUs`). -/
structure TrapBaseData (dm r₁ : ℕ) where
  kB : ℕ
  qtBasis : Fin kB → ℕ
  qtChecks : List ℕ
  qtDual : Fin kB → ℕ
  m_out : ℕ
  q0Perp : List ℕ
  qtCompT : List ℕ
  quadsL : List ℕ
  bloomMask : ℕ
  sigTree : SigTree
  d4zPlanes : List (ℕ × ℕ)
  tPool : TPoolTree
  noneUs : List ℕ
  tfDeg4 : Array (Option (List (List ℕ)))

/-- CBV unpacker for `TrapBaseData`: reduces `tb` (or `traps[i]`) to WHNF ONCE, avoiding O(N) re-projections! -/
def withTrapBase {dm r₁ : ℕ} {α : Type} (tb : TrapBaseData dm r₁)
    (f : (kB : ℕ) → (Fin kB → ℕ) → List ℕ → (Fin kB → ℕ) → ℕ → List ℕ → List ℕ →
      List ℕ → ℕ → SigTree → List (ℕ × ℕ) → TPoolTree → List ℕ → Array (Option (List (List ℕ))) → α) : α :=
  match tb with
  | ⟨kB, qtBasis, qtChecks, qtDual, m_out, q0Perp, qtCompT, quadsL, bloomMask, sigTree, d4zPlanes, tPool, noneUs, tfDeg4⟩ =>
      f kB qtBasis qtChecks qtDual m_out q0Perp qtCompT quadsL bloomMask sigTree d4zPlanes tPool noneUs tfDeg4

theorem withTrapBase_eq {dm r₁ : ℕ} {α : Type} (tb : TrapBaseData dm r₁)
    (f : (kB : ℕ) → (Fin kB → ℕ) → List ℕ → (Fin kB → ℕ) → ℕ → List ℕ → List ℕ →
      List ℕ → ℕ → SigTree → List (ℕ × ℕ) → TPoolTree → List ℕ → Array (Option (List (List ℕ))) → α) :
    withTrapBase tb f =
      f tb.kB tb.qtBasis tb.qtChecks tb.qtDual tb.m_out tb.q0Perp tb.qtCompT
        tb.quadsL tb.bloomMask tb.sigTree tb.d4zPlanes tb.tPool tb.noneUs tb.tfDeg4 := by
  cases tb; rfl

/-- Pure-`Bool` validator for `TrapBaseData` (run ONCE per distinct trap, single-pass `checkTrapSig4`!). -/
def checkTrapBase {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (qstarBasis : List ℕ) (tb : TrapBaseData dm r₁) : Bool :=
  withTrapBase tb fun kB qtBasis qtChecks qtDual m_out q0Perp qtCompT quadsL bloomMask sigTree d4zPlanes tPool noneUs tfDeg4 =>
  let d := dm + 1
  (d ≤ 11) && (r₁ ≤ 64) &&
  forceNat (1 <<< r₁) fun rBound =>
  forceNat (1 <<< (d * (d - 1) / 2)) fun pBound =>
  qtChecks.all (fun c => c < rBound) &&
  qstarBasis.all (fun b => inDualKernelFast qtChecks b) &&
  (List.finRange kB).all (fun j => inDualKernelFast qtChecks (qtBasis j)) &&
  (m_out < rBound) && !(inDualKernelFast qtChecks m_out) &&
  allBelow rBound (fun m =>
    !(inDualKernelFast qtChecks m) || (basisMask qtBasis (coordFromDualFast qtDual m) == m)) &&
  q0Perp.all (fun T => (T < pBound) && (tauOfTFast qms T == 0)) &&
  (qtCompT.length == qtChecks.length) &&
  (qtChecks.zip qtCompT).all (fun ⟨chk, T⟩ => (T < pBound) && (tauOfTFast qms T == chk)) &&
  tPoolAll (checkTEntryFast d pBound qms qtChecks) tPool &&
  quadsL.all (quadValidNat d) &&
  forceNatList (basisPackedMats d qms) fun bmats =>
  checkTrapSig4 bmats qtBasis quadsL bloomMask sigTree &&
  (sigTreeLookup sigTree 0 == some d4zPlanes) &&
  (tfDeg4.size == (1 <<< kB) - 1) &&
  allBelow ((1 <<< kB) - 1) (fun off =>
    match tfDeg4.getD off none with
    | none => noneUs.contains (off + 1)
    | some wits =>
        forceNat (packMatComb bmats (basisMask qtBasis (off + 1))) fun Mqy =>
        checkTypeFDeg4Packed d bmats qtChecks Mqy wits)

private structure TrapBaseOk {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (qstarBasis : List ℕ) (tb : TrapBaseData dm r₁) : Prop where
  hd11 : dm + 1 ≤ 11
  hr64 : r₁ ≤ 64
  hchkLt : tb.qtChecks.all (fun c => c < 1 <<< r₁) = true
  hqstarIn : qstarBasis.all (fun b => inDualKernel r₁ tb.qtChecks b) = true
  hqtIn : (List.finRange tb.kB).all (fun j => inDualKernel r₁ tb.qtChecks (tb.qtBasis j)) = true
  hmOutLt : tb.m_out < 2 ^ r₁
  hmOutNot : inDualKernel r₁ tb.qtChecks tb.m_out = false
  hspan : ∀ m < 2 ^ r₁, inDualKernel r₁ tb.qtChecks m = true → basisMask tb.qtBasis (coordFromDual r₁ tb.qtDual m) = m
  hq0PerpLt : ∀ T ∈ tb.q0Perp, T < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2)
  hq0Perp : tb.q0Perp.all (fun T => tauOfT (dm + 1) qms T == 0) = true
  hqtCompLt : ∀ T ∈ tb.qtCompT, T < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2)
  hqtComp : ((tb.qtCompT.length == tb.qtChecks.length) &&
    (tb.qtChecks.zip tb.qtCompT).all (fun ⟨chk, T⟩ => tauOfT (dm + 1) qms T == chk)) = true
  htPool : tPoolAll (checkTEntryFast (dm + 1) (1 <<< ((dm + 1) * ((dm + 1) - 1) / 2)) qms tb.qtChecks) tb.tPool = true
  hquadsValid : tb.quadsL.all (quadValidNat (dm + 1)) = true
  hsigTree : checkTrapSig4 (basisPackedMats (dm + 1) qms) tb.qtBasis tb.quadsL tb.bloomMask tb.sigTree = true
  hd4zLookup : sigTreeLookup tb.sigTree 0 = some tb.d4zPlanes
  htfDeg4 : ∀ off < (1 <<< tb.kB) - 1, match tb.tfDeg4.getD off none with
    | none => (off + 1) ∈ tb.noneUs
    | some wits => checkTypeFDeg4Packed (dm + 1) (basisPackedMats (dm + 1) qms) tb.qtChecks
        (packMatOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis (off + 1)))) wits = true

private theorem checkTrapBase_ok {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {qstarBasis : List ℕ}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms qstarBasis tb = true) :
    TrapBaseOk qms qstarBasis tb := by
  unfold checkTrapBase at htb; dsimp only at htb
  simp only [withTrapBase_eq, forceNat_eq, forceNatList_eq] at htb
  simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', beq_iff_eq] at htb
  rcases htb with ⟨⟨hd11, hr64⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hchkLt, hqstar⟩, hqt⟩, hmLt⟩, hmNot⟩, hspan⟩,
    hq0p⟩, hcompLen⟩, hcomp⟩, htPool⟩, hquads⟩, ⟨⟨⟨hsigTree, hd4z⟩, _⟩, htf⟩⟩
  have hd16 : dm + 1 ≤ 16 := by omega
  have hker_eq : ∀ m, inDualKernelFast tb.qtChecks m = inDualKernel r₁ tb.qtChecks m :=
    inDualKernelFast_eq hr64 hchkLt
  refine ⟨hd11, hr64, hchkLt, ?_, ?_, by rwa [Nat.one_shiftLeft] at hmLt, by rwa [← hker_eq],
    ?_, ?_, ?_, ?_, ?_, htPool, hquads, hsigTree, hd4z, ?_⟩
  · rw [List.all_eq_true] at hqstar ⊢; intro b hb; rw [← hker_eq]; exact hqstar b hb
  · rw [List.all_eq_true] at hqt ⊢; intro j hj; rw [← hker_eq]; exact hqt j hj
  · intro m hm hker
    have h1 := allBelow_eq_true.mp hspan m (by rwa [Nat.one_shiftLeft])
    rw [hker_eq, hker, Bool.not_true, Bool.false_or, beq_iff_eq, coordFromDualFast_eq hr64 tb.qtDual hm] at h1
    exact h1
  · intro T hT
    have h1 := List.all_eq_true.mp hq0p T hT
    rw [Bool.and_eq_true, decide_eq_true_iff, Nat.one_shiftLeft] at h1
    exact h1.1
  · rw [List.all_eq_true] at hq0p ⊢; intro T hT
    have h1 := hq0p T hT
    rw [Bool.and_eq_true, decide_eq_true_iff, Nat.one_shiftLeft, beq_iff_eq] at h1
    rw [beq_iff_eq, ← tauOfTFast_eq hd11 qms h1.1]; exact h1.2
  · intro T hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    have hzm : (tb.qtChecks[i]'(hcompLen ▸ hi), tb.qtCompT[i]) ∈ tb.qtChecks.zip tb.qtCompT := by
      rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip, ← hcompLen, min_self]; exact hi, by simp⟩
    have h1 := List.all_eq_true.mp hcomp _ hzm
    rw [Bool.and_eq_true, decide_eq_true_iff, Nat.one_shiftLeft] at h1
    exact h1.1
  · rw [Bool.and_eq_true, beq_iff_eq]; refine ⟨hcompLen, ?_⟩
    rw [List.all_eq_true] at hcomp ⊢; rintro ⟨chk, T⟩ hm
    have h1 := hcomp (chk, T) hm
    rw [Bool.and_eq_true, decide_eq_true_iff, Nat.one_shiftLeft, beq_iff_eq] at h1
    rw [beq_iff_eq, ← tauOfTFast_eq hd11 qms h1.1]; exact h1.2
  · intro off hoff
    have h1 := allBelow_eq_true.mp htf off hoff
    cases hget : tb.tfDeg4.getD off none with
    | none => rw [hget] at h1; exact List.contains_iff_mem.mp h1
    | some wits =>
        rw [hget] at h1; dsimp only at h1
        rwa [packMatComb_eq hd16 qms] at h1

/-- The trap subspace `V_trap = Aff_{dm+1} ⊔ span{Q(tb.qtBasis j)}`! -/
def trapV {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁) :
    Submodule (ZMod 2) (F2Fun (dm + 1)) :=
  affineSubspace (dm + 1) ⊔
    Submodule.span (ZMod 2)
      (Set.range fun j : Fin tb.kB => quadFunOfMask (dm + 1) (qCombMask qms (tb.qtBasis j)))

theorem trapV_le_ambient {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁) :
    trapV qms tb ≤ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) := by
  apply sup_le
  · exact le_sup_left
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact quadFunOfMask_qCombMask_mem_ambient qms (tb.qtBasis j)

theorem quadFunOfMask_basisMask_mem_trapV {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁)
    (u : ℕ) :
    quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) ∈ trapV qms tb := by
  unfold basisMask
  have hfold : ∀ (l : List (Fin tb.kB)) (init : ℕ),
      quadFunOfMask (dm + 1) (qCombMask qms init) ∈ trapV qms tb →
      quadFunOfMask (dm + 1) (qCombMask qms (l.foldl (fun acc j => if u.testBit j.val then acc ^^^ tb.qtBasis j else acc) init)) ∈
        trapV qms tb := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons j js ih =>
        intro init hi; rw [List.foldl_cons]; apply ih
        cases u.testBit j.val
        · exact hi
        · simp only [↓reduceIte, qCombMask_xor, quadFunOfMask_xor]
          exact Submodule.add_mem _ hi (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  exact hfold (List.finRange tb.kB) 0 (by rw [qCombMask_zero, quadFunOfMask_zero]; exact Submodule.zero_mem _)

theorem mem_trapV_of_inDualKernel {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {qstarBasis : List ℕ}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms qstarBasis tb = true)
    {m : ℕ} (hm_lt : m < 2 ^ r₁) (hker : inDualKernel r₁ tb.qtChecks m = true)
    {aff : F2Fun (dm + 1)} (haff : aff ∈ affineSubspace (dm + 1)) :
    quadFunOfMask (dm + 1) (qCombMask qms m) + aff ∈ trapV qms tb := by
  have heq := (checkTrapBase_ok htb).hspan m hm_lt hker
  rw [← heq]
  exact Submodule.add_mem _ (quadFunOfMask_basisMask_mem_trapV qms tb _) (Submodule.mem_sup_left haff)

theorem trapV_decomp {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁)
    {y : F2Fun (dm + 1)} (hy : y ∈ trapV qms tb) :
    ∃ (u : ℕ), u < 2 ^ tb.kB ∧ ∃ aff ∈ affineSubspace (dm + 1),
      y = quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) + aff := by
  rcases Submodule.mem_sup.mp hy with ⟨a, ha, q, hq, rfl⟩
  have hspan : ∀ f ∈ Submodule.span (ZMod 2)
      (Set.range fun j : Fin tb.kB => quadFunOfMask (dm + 1) (qCombMask qms (tb.qtBasis j))),
      ∃ u : ℕ, u < 2 ^ tb.kB ∧ f = quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, rfl⟩
      refine ⟨1 <<< j.val, by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt, ?_⟩
      rw [basisMask_single]
    · exact ⟨0, Nat.two_pow_pos _, by rw [basisMask_zero, qCombMask_zero, quadFunOfMask_zero]⟩
    · rintro _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ ^^^ u₂, Nat.xor_lt_two_pow hu₁ hu₂, by rw [basisMask_xor, qCombMask_xor, quadFunOfMask_xor]⟩
    · rintro c _ _ ⟨u, hu, rfl⟩
      rcases z2_eq_0_or_1 c with rfl | rfl
      · exact ⟨0, Nat.two_pow_pos _, by simp [basisMask_zero, qCombMask_zero, quadFunOfMask_zero]⟩
      · exact ⟨u, hu, by simp⟩
  obtain ⟨u, hu, rfl⟩ := hspan q hq
  exact ⟨u, hu, a, ha, add_comm _ _⟩

theorem inDualKernel_xor (r₁ : ℕ) (checks : List ℕ) (m₁ m₂ : ℕ)
    (h1 : inDualKernel r₁ checks m₁ = true) (h2 : inDualKernel r₁ checks m₂ = true) :
    inDualKernel r₁ checks (m₁ ^^^ m₂) = true := by
  unfold inDualKernel at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro c hc
  have p1 : parityBits r₁ (c &&& m₁) = false := by simpa [Bool.not_eq_true'] using h1 c hc
  have p2 : parityBits r₁ (c &&& m₂) = false := by simpa [Bool.not_eq_true'] using h2 c hc
  have hxor : parityBits r₁ (c &&& (m₁ ^^^ m₂)) = xor (parityBits r₁ (c &&& m₁)) (parityBits r₁ (c &&& m₂)) := by
    apply boolToZ2_inj
    rw [boolToZ2_xor, parityBits_eq_sum, parityBits_eq_sum, parityBits_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases c.testBit j.val <;> cases m₁.testBit j.val <;> cases m₂.testBit j.val <;> decide
  rw [hxor, p1, p2]; rfl

theorem inDualKernel_basisMask {r₁ k : ℕ} {checks : List ℕ} {B : Fin k → ℕ}
    (hB : (List.finRange k).all (fun j => inDualKernel r₁ checks (B j)) = true) (u : ℕ) :
    inDualKernel r₁ checks (basisMask B u) = true := by
  unfold basisMask
  have hf : ∀ (l : List (Fin k)) (init : ℕ), inDualKernel r₁ checks init = true →
      inDualKernel r₁ checks (l.foldl (fun acc j => if u.testBit j.val then acc ^^^ B j else acc) init) = true := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons j js ih =>
        intro init hi; rw [List.foldl_cons]; apply ih
        cases u.testBit j.val
        · exact hi
        · exact inDualKernel_xor r₁ checks init (B j) hi (List.all_eq_true.mp hB j (List.mem_finRange j))
  exact hf (List.finRange k) 0 (by unfold inDualKernel; rw [List.all_eq_true]; intro c _; simp [parityBits])

theorem inDualKernel_of_mem_trapV {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    (hBounds : ∀ r : Fin r₁, qms r < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2))
    {mf : Fin r₁ → ZMod 2} {aff : F2Fun (dm + 1)} (haff : aff ∈ affineSubspace (dm + 1))
    (hmem : quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf)) + aff ∈ trapV qms tb) :
    inDualKernel r₁ tb.qtChecks (natOfMask mf) = true := by
  obtain ⟨u, _, aff₂, haff₂, heq⟩ := trapV_decomp qms tb hmem
  have hdiff_aff : quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf)) +
      quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) ∈ affineSubspace (dm + 1) := by
    have hrew : quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf)) +
        quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) = aff + aff₂ := by
      have := congrArg (fun g => g + quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) + aff) heq
      funext x; have hx := congrFun this x; simp only [Pi.add_apply] at hx ⊢
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf)) x +
            quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) x
          = (quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf)) x + aff x) +
            quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) x + aff x := by ring_nf; simp [h2]
        _ = (quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) x + aff₂ x) +
            quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) x + aff x := by rw [hx]
        _ = aff x + aff₂ x := by ring_nf; simp [h2]
    rw [hrew]; exact Submodule.add_mem _ haff haff₂
  have hq_eq : qCombMask qms (natOfMask mf) = qCombMask qms (basisMask tb.qtBasis u) := by
    have hxor_aff : quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf) ^^^ qCombMask qms (basisMask tb.qtBasis u)) ∈
        affineSubspace (dm + 1) := by rw [quadFunOfMask_xor]; exact hdiff_aff
    have hlt_q : ∀ m : ℕ, qCombMask qms m < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2) := fun m => by
      unfold qCombMask
      have hf : ∀ (l : List (Fin r₁)) (init : ℕ), init < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2) →
          l.foldl (fun acc r => if m.testBit r.val then acc ^^^ qms r else acc) init < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2) := by
        intro l; induction l with
        | nil => intro _ hi; exact hi
        | cons r rs ih =>
            intro init hi; rw [List.foldl_cons]; apply ih
            cases m.testBit r.val
            · exact hi
            · exact Nat.xor_lt_two_pow hi (hBounds r)
      exact hf _ 0 (Nat.two_pow_pos _)
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < (dm + 1) * ((dm + 1) - 1) / 2
    · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
      have h0 : altMat (quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf) ^^^ qCombMask qms (basisMask tb.qtBasis u))) i j = 0 := by
        rw [altMat_eq_zero_of_affine hxor_aff]; rfl
      rw [altMat_quadFunOfMask] at h0
      have hb : quadBit (dm + 1) (qCombMask qms (natOfMask mf) ^^^ qCombMask qms (basisMask tb.qtBasis u)) i j = false :=
        boolToZ2_inj h0
      simp only [quadBit, hij, ↓reduceIte, Nat.testBit_xor] at hb
      cases h1 : (qCombMask qms (natOfMask mf)).testBit (pairIdx (dm + 1) i.val j.val) <;>
        cases h2 : (qCombMask qms (basisMask tb.qtBasis u)).testBit (pairIdx (dm + 1) i.val j.val) <;> simp_all
    · rw [Nat.testBit_lt_two_pow ((hlt_q _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow ((hlt_q _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
  have hmf_eq : mf = maskOfNat r₁ (basisMask tb.qtBasis u) := by
    apply quadFunOfMask_inj_on_qms case1.hIndep hBounds (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp only [add_zero]
    have hm_eq : natOfMask (maskOfNat r₁ (basisMask tb.qtBasis u)) = basisMask tb.qtBasis u % 2 ^ r₁ := by
      apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < r₁
      · rw [show t = (⟨t, ht⟩ : Fin r₁).val from rfl, testBit_natOfMask, Nat.testBit_mod_two_pow]
        simp [ht, maskOfNat, boolToZ2]
      · rw [Nat.testBit_mod_two_pow,
            Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [ht]
    have hqmod : qCombMask qms (basisMask tb.qtBasis u % 2 ^ r₁) = qCombMask qms (basisMask tb.qtBasis u) := by
      unfold qCombMask
      have hf : ∀ (l : List (Fin r₁)) (init : ℕ),
          l.foldl (fun acc r => if (basisMask tb.qtBasis u % 2 ^ r₁).testBit r.val then acc ^^^ qms r else acc) init =
          l.foldl (fun acc r => if (basisMask tb.qtBasis u).testBit r.val then acc ^^^ qms r else acc) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons r rs ih =>
            intro init; rw [List.foldl_cons, List.foldl_cons, Nat.testBit_mod_two_pow]
            simp only [r.isLt, decide_true, Bool.true_and]; exact ih _
      exact hf _ 0
    rw [hm_eq, hqmod, hq_eq]
  have hqt_in := (checkTrapBase_ok htb).hqtIn
  have hker_u := inDualKernel_basisMask hqt_in u
  have hpar_eq : ∀ c : ℕ, parityBits r₁ (c &&& natOfMask mf) = parityBits r₁ (c &&& basisMask tb.qtBasis u) := by
    intro c; apply boolToZ2_inj; rw [parityBits_eq_sum, parityBits_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.testBit_and, Nat.testBit_and, testBit_natOfMask, hmf_eq]
    simp [maskOfNat, boolToZ2]
  unfold inDualKernel at hker_u ⊢
  rw [List.all_eq_true] at hker_u ⊢
  intro c hc; rw [hpar_eq c]; exact hker_u c hc

private theorem listXorComb_eq_basisMask {l : List ℕ} (c : ℕ) :
    listXorComb l c = basisMask (fun j : Fin l.length => l[j]) c := by
  unfold listXorComb basisMask
  have h : ∀ (n : ℕ) (ls : List ℕ) (f : Fin n → ℕ) (k : ℕ) (hk : k + ls.length = n)
      (hf : ∀ (i : ℕ) (hi : i < ls.length), ls[i] = f ⟨k + i, by omega⟩) (init : ℕ),
      (ls.zipIdx k).foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) init =
      ((List.finRange ls.length).map (fun j : Fin ls.length => (⟨k + j.val, by omega⟩ : Fin n))).foldl
        (fun acc j => if c.testBit j.val then acc ^^^ f j else acc) init := by
    intro n ls; induction ls with
    | nil => intro _ _ _ _ _; simp
    | cons a tl ih =>
        intro f k hk hf init
        rw [List.zipIdx_cons, List.foldl_cons]
        have hfr : List.map (fun j : Fin (a :: tl).length => (⟨k + j.val, by omega⟩ : Fin n)) (List.finRange (a :: tl).length) =
            ⟨k, by simp at hk; omega⟩ :: List.map (fun j : Fin tl.length => (⟨(k + 1) + j.val, by simp at hk; omega⟩ : Fin n)) (List.finRange tl.length) := by
          change List.map (fun j : Fin (tl.length + 1) => (⟨k + j.val, by simp at hk; omega⟩ : Fin n)) (List.finRange (tl.length + 1)) = _
          rw [List.finRange_succ, List.map_cons, List.map_map]
          exact congrArg₂ List.cons (Fin.ext (by simp)) (List.map_congr_left fun j _ => Fin.ext (by simp; omega))
        rw [hfr, List.foldl_cons]
        have h0 : a = f ⟨k, by simp at hk; omega⟩ := by
          have := hf 0 (by simp); simpa using this
        rw [← h0]
        exact ih f (k + 1) (by simp at hk; omega)
          (fun i hi => by have := hf (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1] using this) _
  have h0 := h l.length l (fun j => l[j]) 0 (by simp) (fun i hi => by simp) 0
  have hmap_id : List.map (fun j : Fin l.length => (⟨0 + j.val, by omega⟩ : Fin l.length)) (List.finRange l.length) =
      List.finRange l.length := by
    conv_rhs => rw [← List.map_id (List.finRange l.length)]
    exact List.map_congr_left fun j _ => Fin.ext (by simp)
  simpa [hmap_id] using h0

theorem certVstar_le_trapV {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true) :
    certVstar case1 ≤ trapV qms tb := by
  have hq_in := (checkTrapBase_ok htb).hqstarIn
  unfold certVstar
  apply sup_le
  · exact le_sup_left
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨coeff, hcm⟩ := case1.hQstarSpan m hm
    rw [hcm, listXorComb_eq_basisMask]
    have hker : inDualKernel r₁ tb.qtChecks
        (basisMask (fun j : Fin (case1.qstarBasis.map Prod.fst).length => (case1.qstarBasis.map Prod.fst)[j]) coeff.val) = true := by
      apply inDualKernel_basisMask
      rw [List.all_eq_true]; intro j _
      exact List.all_eq_true.mp hq_in _ (List.getElem_mem _)
    have hlt : basisMask (fun j : Fin (case1.qstarBasis.map Prod.fst).length => (case1.qstarBasis.map Prod.fst)[j]) coeff.val < 2 ^ r₁ := by
      rw [← listXorComb_eq_basisMask, ← hcm]; exact m.isLt
    simpa using mem_trapV_of_inDualKernel htb hlt hker (Submodule.zero_mem _)

theorem not_ambient_le_trapV_sup {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    (hBounds : ∀ r : Fin r₁, qms r < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2))
    {g : F2Fun (dm + 1)} (hg_not_p2 : g ∉ polySubspace (dm + 1) 2) :
    ¬ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) ≤
        trapV qms tb ⊔ Submodule.span (ZMod 2) {g} := by
  intro hle
  have hm_lt := (checkTrapBase_ok htb).hmOutLt
  have hm_out := (checkTrapBase_ok htb).hmOutNot
  have hfA : quadFunOfMask (dm + 1) (qCombMask qms tb.m_out) ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) :=
    quadFunOfMask_qCombMask_mem_ambient qms tb.m_out
  rcases Submodule.mem_sup.mp (hle hfA) with ⟨v, hv, s, hs, hvs⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
  rcases z2_eq_0_or_1 c with rfl | rfl
  · simp only [zero_smul, add_zero] at hvs
    have hmem : quadFunOfMask (dm + 1) (qCombMask qms (natOfMask (maskOfNat r₁ tb.m_out))) + 0 ∈ trapV qms tb := by
      rw [natOfMask_maskOfNat hm_lt, add_zero, ← hvs]; exact hv
    have hk := inDualKernel_of_mem_trapV htb hBounds (Submodule.zero_mem _) hmem
    rw [natOfMask_maskOfNat hm_lt, hm_out] at hk; exact absurd hk (by decide)
  · simp only [one_smul] at hvs
    have hg_p2 : g ∈ polySubspace (dm + 1) 2 := by
      have hgeq : g = v + quadFunOfMask (dm + 1) (qCombMask qms tb.m_out) := by
        funext x; have hx := congrFun hvs x; simp only [Pi.add_apply] at hx ⊢
        calc g x = v x + (v x + g x) := by rw [← add_assoc, z2_add_self, zero_add]
          _ = v x + quadFunOfMask (dm + 1) (qCombMask qms tb.m_out) x := by rw [hx]
      rw [hgeq]
      exact Submodule.add_mem _ (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hv))
        (quadFunOfMask_mem_polySubspace _ _)
    exact hg_not_p2 hg_p2

/-- **One-Slack Master Step (`oneSlack_step_of_trap`):**
Given ANY valid `tb` with `V* ≤ trapV tb`, any escape gate `g ∉ polySubspace (dm+1) 2`,
and Type-F + Type-L closure hypotheses into `trapV tb`, produces the strict one-slack trap `W = trapV tb ⊔ span{g}`! -/
theorem oneSlack_step_of_trap {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    (hBounds : ∀ r : Fin r₁, qms r < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2))
    {g : F2Fun (dm + 1)} (hg_not_p2 : g ∉ polySubspace (dm + 1) 2)
    (hTypeF : ∀ x₀ y₀ f : F2Fun (dm + 1),
      x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) →
      (x₀ + g) * y₀ = f → f ∈ trapV qms tb)
    (hTypeL : ∀ x₀ y₀ f : F2Fun (dm + 1),
      x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) →
      g + x₀ * y₀ = f → f ∈ trapV qms tb) :
    ∃ W : Submodule (ZMod 2) (F2Fun (dm + 1)),
      rk2Closure (ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) ⊔ Submodule.span (ZMod 2) {g} ≤ W ∧
      IsMulClosedIn (ambientSubspace (quadMapOfMasks (d := dm + 1) qms) ⊔ Submodule.span (ZMod 2) {g}) W ∧
      ¬ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) ≤ W := by
  set A := ambientSubspace (quadMapOfMasks (d := dm + 1) qms)
  set V := trapV qms tb
  have hVstar_eq : rk2Closure A = certVstar case1 := rk2Closure_eq_certVstar case1
  have hVstar_le : certVstar case1 ≤ V := certVstar_le_trapV htb
  refine ⟨V ⊔ Submodule.span (ZMod 2) {g}, ?_, ?_, not_ambient_le_trapV_sup htb hBounds hg_not_p2⟩
  · exact sup_le ((hVstar_eq.symm ▸ hVstar_le).trans le_sup_left) le_sup_right
  · intro x hx y hy hxy
    rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, sx, hsx, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, sy, hsy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hsx with ⟨cx, rfl⟩
    rcases Submodule.mem_span_singleton.mp hsy with ⟨cy, rfl⟩
    rcases Submodule.mem_sup.mp hxy with ⟨f, hfA, sf, hsf, hf_eq⟩
    rcases Submodule.mem_span_singleton.mp hsf with ⟨cf, rfl⟩
    have hTarget : ∀ f' ∈ A, f' ∈ V → f' + cf • g ∈ V ⊔ Submodule.span (ZMod 2) {g} :=
      fun f' _ hf' => Submodule.add_mem _ (Submodule.mem_sup_left hf')
        (Submodule.mem_sup_right (Submodule.smul_mem _ cf (Submodule.subset_span rfl)))
    rw [← hf_eq]; apply hTarget f hfA
    have hx₀_p2 : x₀ ∈ polySubspace (dm + 1) 2 :=
      ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hx₀)
    have hy₀_p2 : y₀ ∈ polySubspace (dm + 1) 2 :=
      ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hy₀)
    rcases z2_eq_0_or_1 cx with rfl | rfl <;> rcases z2_eq_0_or_1 cy with rfl | rfl <;>
      rcases z2_eq_0_or_1 cf with rfl | rfl
    · simp only [zero_smul, add_zero] at hf_eq
      rcases quad_prod_rigidity x₀ y₀ hx₀_p2 hy₀_p2 (hf_eq ▸ ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA) with
        ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
      · have hf_rk2 : f ∈ rk2Closure A := Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a, b, ha, hb, hf_eq ▸ heq⟩)
        rw [hVstar_eq] at hf_rk2; exact hVstar_le hf_rk2
      · rw [hf_eq, heq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hx₀)
          (Submodule.smul_mem _ β hy₀)) (Submodule.mem_sup_left (Submodule.smul_mem _ c (one_mem_affineSubspace _)))
    · simp only [zero_smul, add_zero, one_smul] at hf_eq
      have hL : g + x₀ * y₀ = f := by
        funext z; have hz := congrFun hf_eq z; simp only [Pi.add_apply] at hz ⊢
        calc g z + (x₀ * y₀) z = g z + (f z + g z) := by rw [hz]
          _ = f z := by rw [add_comm (f z), ← add_assoc, z2_add_self, zero_add]
      exact hTypeL x₀ y₀ f hx₀ hy₀ hfA hL
    · simp only [zero_smul, add_zero, one_smul] at hf_eq
      rw [mul_comm] at hf_eq; exact hTypeF y₀ x₀ f hy₀ hx₀ hfA hf_eq.symm
    · simp only [zero_smul, add_zero, one_smul] at hf_eq
      have hF : (y₀ + g) * (x₀ + 1) = f + y₀ := by
        funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hz ⊢
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc (y₀ z + g z) * (x₀ z + 1) = x₀ z * (y₀ z + g z) + y₀ z + g z := by ring
          _ = (f z + g z) + y₀ z + g z := by rw [hz]
          _ = f z + y₀ z := by ring_nf; simp [h2]
      have hfy := hTypeF y₀ (x₀ + 1) (f + y₀) hy₀
        (Submodule.add_mem _ hx₀ (Submodule.mem_sup_left (one_mem_affineSubspace _)))
        (Submodule.add_mem _ hfA (trapV_le_ambient qms tb hy₀)) hF
      have hf_eq' : f = (f + y₀) + y₀ := by rw [add_assoc, f2fun_add_self y₀, add_zero]
      rw [hf_eq']; exact Submodule.add_mem _ hfy hy₀
    · simp only [zero_smul, add_zero, one_smul] at hf_eq
      exact hTypeF x₀ y₀ f hx₀ hy₀ hfA hf_eq.symm
    · simp only [zero_smul, add_zero, one_smul] at hf_eq
      have hF : (x₀ + g) * (y₀ + 1) = f + x₀ := by
        funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hz ⊢
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc (x₀ z + g z) * (y₀ z + 1) = (x₀ z + g z) * y₀ z + x₀ z + g z := by ring
          _ = (f z + g z) + x₀ z + g z := by rw [hz]
          _ = f z + x₀ z := by ring_nf; simp [h2]
      have hfx := hTypeF x₀ (y₀ + 1) (f + x₀) hx₀
        (Submodule.add_mem _ hy₀ (Submodule.mem_sup_left (one_mem_affineSubspace _)))
        (Submodule.add_mem _ hfA (trapV_le_ambient qms tb hx₀)) hF
      have hf_eq' : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self x₀, add_zero]
      rw [hf_eq']; exact Submodule.add_mem _ hfx hx₀
    · simp only [zero_smul, add_zero, one_smul] at hf_eq
      have hF : (x₀ + g) * (x₀ + y₀ + 1) = f := by
        funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hz ⊢
        have hgx := z2_mul_self (g z); have hxx := z2_mul_self (x₀ z); have h2 : (2 : ZMod 2) = 0 := rfl
        calc (x₀ z + g z) * (x₀ z + y₀ z + 1)
            = (x₀ z * x₀ z + x₀ z) + x₀ z * y₀ z + g z * x₀ z + g z * y₀ z + g z := by ring
          _ = (x₀ z + x₀ z) + x₀ z * y₀ z + g z * x₀ z + g z * y₀ z + g z * g z := by rw [hxx, hgx]
          _ = (x₀ z + g z) * (y₀ z + g z) + 2 * x₀ z := by ring
          _ = f z := by rw [hz, h2, zero_mul, add_zero]
      exact hTypeF x₀ (x₀ + y₀ + 1) f hx₀
        (Submodule.add_mem _ (Submodule.add_mem _ hx₀ hy₀) (Submodule.mem_sup_left (one_mem_affineSubspace _)))
        hfA hF
    · simp only [one_smul] at hf_eq
      have hF : (x₀ + g) * (x₀ + y₀) = f + x₀ := by
        funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply] at hz ⊢
        have hgx := z2_mul_self (g z); have hxx := z2_mul_self (x₀ z); have h2 : (2 : ZMod 2) = 0 := rfl
        calc (x₀ z + g z) * (x₀ z + y₀ z)
            = x₀ z * x₀ z + x₀ z * y₀ z + g z * x₀ z + g z * y₀ z := by ring
          _ = x₀ z + ((x₀ z + g z) * (y₀ z + g z) + g z * g z) := by rw [hxx]; ring_nf; simp [h2]
          _ = x₀ z + (f z + g z + g z) := by rw [hz, hgx]
          _ = f z + x₀ z := by ring_nf; simp [h2]
      have hfx := hTypeF x₀ (x₀ + y₀) (f + x₀) hx₀ (Submodule.add_mem _ hx₀ hy₀)
        (Submodule.add_mem _ hfA (trapV_le_ambient qms tb hx₀)) hF
      have hf_eq' : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self x₀, add_zero]
      rw [hf_eq']; exact Submodule.add_mem _ hfx hx₀

/-! ### Section 4b: Algebraic ANF Expansions, 2-Plane Re-Basing, & Generic Type-F Soundness -/

/-- Exact degree-4, degree-3, and degree-2 (`altMat`) expansion of `(Q(q₁) + l₁) * (Q(q₂) + l₂)`. -/
theorem quad_lin_prod_anf {d : ℕ} (q₁ q₂ l₁ l₂ : ℕ) :
    let P := (quadFunOfMask d q₁ + linForm (maskOfNat d l₁)) *
             (quadFunOfMask d q₂ + linForm (maskOfNat d l₂))
    (∀ a b c e : Fin d, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      anfCoeffAt ({a, b, c, e} : Finset (Fin d)) P = boolToZ2 (deg4Bit d q₁ q₂ a b c e)) ∧
    (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      anfCoeffAt ({a, b, c} : Finset (Fin d)) P =
        boolToZ2 (xor (xor (deg3QQBit d q₁ q₂ a b c) (deg3QLinBit d q₂ l₁ a b c))
                      (deg3QLinBit d q₁ l₂ a b c))) ∧
    (∀ a b : Fin d, a ≠ b →
      anfCoeffAt ({a, b} : Finset (Fin d)) P =
        boolToZ2 (quadBit d ((q₁ &&& q₂) ^^^ deg2QLinMask d q₂ l₁ ^^^ deg2QLinMask d q₁ l₂ ^^^ wedgeQMask d l₁ l₂) a b)) := by
  intro P
  have hP : P = quadFunOfMask d q₁ * quadFunOfMask d q₂ +
                quadFunOfMask d q₂ * linForm (maskOfNat d l₁) +
                quadFunOfMask d q₁ * linForm (maskOfNat d l₂) +
                linForm (maskOfNat d l₁) * linForm (maskOfNat d l₂) := by
    simp only [P]; ring
  have hQ2L1 : quadFunOfMask d q₂ * linForm (maskOfNat d l₁) ∈ polySubspace d 3 :=
    mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _)
      (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  have hQ1L2 : quadFunOfMask d q₁ * linForm (maskOfNat d l₂) ∈ polySubspace d 3 :=
    mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _)
      (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  have hL1L2 : linForm (maskOfNat d l₁) * linForm (maskOfNat d l₂) ∈ polySubspace d 2 :=
    mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  refine ⟨?_, ?_, ?_⟩
  · intro a b c e hab hac hae hbc hbe hce
    have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hae, hbc, hbe, hce, or_self, not_false_eq_true]; omega
    rw [hP, map_add, map_add, map_add,
        anfCoeffAt_quad_quadFunOfMask_mul hab hac hae hbc hbe hce,
        anfCoeffAt_eq_zero_of_mem_polySubspace hcard hQ2L1,
        anfCoeffAt_eq_zero_of_mem_polySubspace hcard hQ1L2,
        anfCoeffAt_eq_zero_of_mem_polySubspace hcard (polySubspace_mono (by omega) hL1L2)]
    simp
  · intro a b c hab hac hbc
    have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
    rw [hP, map_add, map_add, map_add,
        anfCoeffAt_triple_quadFunOfMask_mul hab hac hbc,
        anfCoeffAt_triple_quadFunOfMask_mul_linForm hab hac hbc,
        anfCoeffAt_triple_quadFunOfMask_mul_linForm hab hac hbc,
        anfCoeffAt_eq_zero_of_mem_polySubspace hcard hL1L2, add_zero, boolToZ2_xor, boolToZ2_xor]
  · intro a b hab
    rw [hP, map_add, map_add, map_add,
        anfCoeffAt_pair_quadFunOfMask_mul_eq_quadBit hab,
        anfCoeffAt_pair_quadFunOfMask_mul_linForm_eq_quadBit hab,
        anfCoeffAt_pair_quadFunOfMask_mul_linForm_eq_quadBit hab,
        linForm_mul_linForm_eq_quadFunOfMask_add, map_add,
        anfCoeffAt_pair_quadFunOfMask hab,
        anfCoeffAt_eq_zero_of_mem_polySubspace
          (by rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]; omega)
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _)),
        add_zero]
    simp only [quadBit_xor, boolToZ2_xor]

/-- When a sum of functions `S` lies in `polySubspace d 2` and `f = Q(mf) + aff_f`,
`altMat (Q(mf))` is determined directly by the pair ANF coefficients `anfCoeffAt {a, b}`! -/
theorem altMat_eq_of_anfCoeffAt_pair {d : ℕ} {P Q : F2Fun d}
    (hP : P ∈ polySubspace d 2) (hQ : Q ∈ polySubspace d 2)
    (hpair : ∀ a b : Fin d, a ≠ b → anfCoeffAt ({a, b} : Finset (Fin d)) P = anfCoeffAt ({a, b} : Finset (Fin d)) Q) :
    altMat P = altMat Q := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [altMat_diag, altMat_diag]
  · rw [← anfCoeffAt_pair_eq_altMat hP hij, ← anfCoeffAt_pair_eq_altMat hQ hij, hpair i j hij]

/-- Re-basing a 2-plane product `(Q(p₁) + l₁ + c₁)*(Q(p₂) + l₂ + c₂)` to ANY other basis `(p₁', p₂')`
of the same 2-plane `{p₁, p₂, p₁ ^^^ p₂}`! -/
theorem rebasis_plane_prod {d r₁ : ℕ} {qms : Fin r₁ → ℕ} {p₁ p₂ p₁' p₂' : ℕ}
    (h1' : p₁' = p₁ ∨ p₁' = p₂ ∨ p₁' = p₁ ^^^ p₂)
    (h2' : p₂' = p₁ ∨ p₂' = p₂ ∨ p₂' = p₁ ^^^ p₂)
    (hne : p₁' ≠ p₂')
    {l₁ l₂ : ℕ} {c₁ c₂ : ZMod 2} :
    ∃ (l₁' l₂' : ℕ), l₁' < 2 ^ d ∧ l₂' < 2 ^ d ∧ ∃ c₁' c₂' : ZMod 2,
      (quadFunOfMask d (qCombMask qms p₁) + linForm (maskOfNat d l₁) + constFun c₁) *
      (quadFunOfMask d (qCombMask qms p₂) + linForm (maskOfNat d l₂) + constFun c₂) =
      (quadFunOfMask d (qCombMask qms p₁') + linForm (maskOfNat d l₁') + constFun c₁') *
      (quadFunOfMask d (qCombMask qms p₂') + linForm (maskOfNat d l₂') + constFun c₂') := by
  set a := quadFunOfMask d (qCombMask qms p₁) + linForm (maskOfNat d l₁) + constFun c₁
  set b := quadFunOfMask d (qCombMask qms p₂) + linForm (maskOfNat d l₂) + constFun c₂
  have hl1 : l₁ % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hl2 : l₂ % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hmod : ∀ l : ℕ, maskOfNat d (l % 2 ^ d) = maskOfNat d l := fun l => by
    funext j; simp [maskOfNat, Nat.testBit_mod_two_pow, j.isLt]
  have hsum : a + b + constFun 1 =
      quadFunOfMask d (qCombMask qms (p₁ ^^^ p₂)) + linForm (maskOfNat d ((l₁ % 2 ^ d) ^^^ (l₂ % 2 ^ d))) +
        constFun (c₁ + c₂ + 1) := by
    rw [qCombMask_xor, quadFunOfMask_xor]
    have hlxor : linForm (maskOfNat d ((l₁ % 2 ^ d) ^^^ (l₂ % 2 ^ d))) =
        linForm (maskOfNat d l₁) + linForm (maskOfNat d l₂) := by
      rw [← linForm_add]; congr 1; funext j; simp [maskOfNat, Nat.testBit_xor, Nat.testBit_mod_two_pow, j.isLt, boolToZ2_xor]
    rw [hlxor]; funext x; simp only [a, b, Pi.add_apply, constFun]; ring
  have hab1 : a * b = a * (a + b + constFun 1) := by
    funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun]
    have := z2_mul_self (a x); have h2 : (2 : ZMod 2) = 0 := rfl
    calc a x * b x = a x * b x + (a x * a x + a x) := by rw [this, z2_add_self, add_zero]
      _ = a x * (a x + b x + 1) := by ring
  have hab2 : a * b = (a + b + constFun 1) * b := by
    funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun]
    have := z2_mul_self (b x); have h2 : (2 : ZMod 2) = 0 := rfl
    calc a x * b x = a x * b x + (b x * b x + b x) := by rw [this, z2_add_self, add_zero]
      _ = (a x + b x + 1) * b x := by ring
  rcases h1' with rfl | rfl | rfl <;> rcases h2' with h2 | h2 | h2
  · exact absurd h2.symm hne
  · subst h2; exact ⟨l₁ % 2 ^ d, l₂ % 2 ^ d, hl1, hl2, c₁, c₂, by simp [a, b, hmod]⟩
  · subst h2; exact ⟨l₁ % 2 ^ d, (l₁ % 2 ^ d) ^^^ (l₂ % 2 ^ d), hl1, Nat.xor_lt_two_pow hl1 hl2,
      c₁, c₁ + c₂ + 1, by simp only [hmod]; rw [← hsum]; exact hab1⟩
  · subst h2; exact ⟨l₂ % 2 ^ d, l₁ % 2 ^ d, hl2, hl1, c₂, c₁, by rw [mul_comm]; simp [a, b, hmod]⟩
  · exact absurd h2.symm hne
  · subst h2; exact ⟨l₂ % 2 ^ d, (l₁ % 2 ^ d) ^^^ (l₂ % 2 ^ d), hl2, Nat.xor_lt_two_pow hl1 hl2,
      c₂, c₁ + c₂ + 1, by simp only [hmod]; rw [← hsum, mul_comm _ (a + b + constFun 1)]; exact hab2⟩
  · subst h2; exact ⟨(l₁ % 2 ^ d) ^^^ (l₂ % 2 ^ d), l₁ % 2 ^ d, Nat.xor_lt_two_pow hl1 hl2, hl1,
      c₁ + c₂ + 1, c₁, by simp only [hmod]; rw [← hsum, mul_comm (a + b + constFun 1) _]; exact hab1⟩
  · subst h2; exact ⟨(l₁ % 2 ^ d) ^^^ (l₂ % 2 ^ d), l₂ % 2 ^ d, Nat.xor_lt_two_pow hl1 hl2, hl2,
      c₁ + c₂ + 1, c₂, by simp only [hmod]; rw [← hsum]; exact hab2⟩
  · exact absurd h2.symm hne

/-- Any element `aff ∈ affineSubspace d` decomposes as `linForm (maskOfNat d l) + constFun c` (`l < 2^d`). -/
theorem affineSubspace_decomp_nat {d : ℕ} {aff : F2Fun d} (haff : aff ∈ affineSubspace d) :
    ∃ (l : ℕ), l < 2 ^ d ∧ ∃ c : ZMod 2, aff = linForm (maskOfNat d l) + constFun c := by
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm haff
  exact ⟨natOfMask w, natOfMask_lt w, c, by rw [maskOfNat_natOfMask, add_comm]⟩

/-- Generic product canonicalization in `Aff_d ⊔ span{Q(B j)}`:
if `w = Q(basisMask B u) + aff_w`, `z = Q(basisMask B v) + aff_z`, and `w * z ∉ polySubspace d 2`,
then `w * z` is EITHER cubic `(l₁ + c₁)*(Q(basisMask B u₀) + l₂ + c₂)` with `deg3 ≠ 0`
OR a canonical 2-plane `(Q(basisMask B i1) + l₁ + c₁)*(Q(basisMask B i2) + l₂ + c₂)` with `0 < i1 < i2 < i1 ^^^ i2`! -/
theorem prod_mem_decomp {d r₁ k : ℕ} {qms : Fin r₁ → ℕ} {B : Fin k → ℕ}
    {u v : ℕ} (hu : u < 2 ^ k) (hv : v < 2 ^ k)
    {aff_w aff_z : F2Fun d} (haw : aff_w ∈ affineSubspace d) (haz : aff_z ∈ affineSubspace d)
    (hnot_p2 : (quadFunOfMask d (qCombMask qms (basisMask B u)) + aff_w) *
               (quadFunOfMask d (qCombMask qms (basisMask B v)) + aff_z) ∉ polySubspace d 2) :
    (∃ u₀ : ℕ, 0 < u₀ ∧ u₀ < 2 ^ k ∧ ∃ l₁ l₂ : ℕ, l₁ < 2 ^ d ∧ l₂ < 2 ^ d ∧ ∃ c₁ c₂ : ZMod 2,
      (quadFunOfMask d (qCombMask qms (basisMask B u)) + aff_w) *
      (quadFunOfMask d (qCombMask qms (basisMask B v)) + aff_z) =
      (linForm (maskOfNat d l₁) + constFun c₁) *
      (quadFunOfMask d (qCombMask qms (basisMask B u₀)) + linForm (maskOfNat d l₂) + constFun c₂) ∧
      ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        deg3QLinBit d (qCombMask qms (basisMask B u₀)) l₁ a b c = true) ∨
    (∃ i1 i2 : ℕ, 0 < i1 ∧ i1 < i2 ∧ i2 < (i1 ^^^ i2) ∧ i1 < 2 ^ k ∧ i2 < 2 ^ k ∧
      ∃ l₁ l₂ : ℕ, l₁ < 2 ^ d ∧ l₂ < 2 ^ d ∧ ∃ c₁ c₂ : ZMod 2,
      (quadFunOfMask d (qCombMask qms (basisMask B u)) + aff_w) *
      (quadFunOfMask d (qCombMask qms (basisMask B v)) + aff_z) =
      (quadFunOfMask d (qCombMask qms (basisMask B i1)) + linForm (maskOfNat d l₁) + constFun c₁) *
      (quadFunOfMask d (qCombMask qms (basisMask B i2)) + linForm (maskOfNat d l₂) + constFun c₂)) := by
  obtain ⟨lw, hlw, cw, rfl⟩ := affineSubspace_decomp_nat haw
  obtain ⟨lz, hlz, cz, rfl⟩ := affineSubspace_decomp_nat haz
  have hcubic_deg3 : ∀ (u₀ l₁ l₂ : ℕ) (c₁ c₂ : ZMod 2),
      (linForm (maskOfNat d l₁) + constFun c₁) *
      (quadFunOfMask d (qCombMask qms (basisMask B u₀)) + linForm (maskOfNat d l₂) + constFun c₂) ∉
        polySubspace d 2 →
      ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        deg3QLinBit d (qCombMask qms (basisMask B u₀)) l₁ a b c = true := by
    intro u₀ l₁ l₂ c₁ c₂ hnp
    by_contra hno; push Not at hno
    apply hnp
    have hrew : (linForm (maskOfNat d l₁) + constFun c₁) *
        (quadFunOfMask d (qCombMask qms (basisMask B u₀)) + linForm (maskOfNat d l₂) + constFun c₂) =
        quadFunOfMask d (qCombMask qms (basisMask B u₀)) * linForm (maskOfNat d l₁) +
        (linForm (maskOfNat d l₁) * linForm (maskOfNat d l₂) +
         constFun c₁ * quadFunOfMask d (qCombMask qms (basisMask B u₀)) +
         (constFun c₂ * linForm (maskOfNat d l₁) + constFun c₁ * linForm (maskOfNat d l₂) + constFun c₁ * constFun c₂)) := by ring
    rw [hrew]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
    · rw [mem_polySubspace_iff_anfCoeffAt]
      intro S hScard
      by_cases h3 : S.card = 3
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
        rw [anfCoeffAt_triple_quadFunOfMask_mul_linForm hab hac hbc]
        have hf : deg3QLinBit d (qCombMask qms (basisMask B u₀)) l₁ a b c = false :=
          Bool.eq_false_iff.mpr (hno a b c hab hac hbc)
        rw [hf]; rfl
      · exact anfCoeffAt_eq_zero_of_mem_polySubspace (d := 3) (by omega)
          (mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _)
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _)))
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le (by omega)
        (constFun_mem_polySubspace _) (quadFunOfMask_mem_polySubspace _ _)
    · exact affineSubspace_le_polySubspace (by decide) (Submodule.add_mem _ (Submodule.add_mem _
        (by rw [show constFun c₂ * linForm (maskOfNat d l₁) = c₂ • linForm (maskOfNat d l₁) by funext x; rfl]; exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
        (by rw [show constFun c₁ * linForm (maskOfNat d l₂) = c₁ • linForm (maskOfNat d l₂) by funext x; rfl]; exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
        (by rw [show constFun c₁ * constFun c₂ = (c₁ * c₂) • (1 : F2Fun d) by funext x; simp [constFun]]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
  by_cases hu0 : u = 0
  · subst hu0
    by_cases hv0 : v = 0
    · subst hv0
      exfalso; apply hnot_p2
      rw [basisMask_zero, qCombMask_zero, quadFunOfMask_zero, zero_add, zero_add]
      exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl haw)
        (affineSubspace_le_polySubspace le_rfl haz)
    · left
      have heq : (quadFunOfMask d (qCombMask qms (basisMask B 0)) + (linForm (maskOfNat d lw) + constFun cw)) *
          (quadFunOfMask d (qCombMask qms (basisMask B v)) + (linForm (maskOfNat d lz) + constFun cz)) =
          (linForm (maskOfNat d lw) + constFun cw) *
          (quadFunOfMask d (qCombMask qms (basisMask B v)) + linForm (maskOfNat d lz) + constFun cz) := by
        rw [basisMask_zero, qCombMask_zero, quadFunOfMask_zero, zero_add, add_assoc]
      exact ⟨v, by omega, hv, lw, lz, hlw, hlz, cw, cz, heq, hcubic_deg3 v lw lz cw cz (heq ▸ hnot_p2)⟩
  · by_cases hv0 : v = 0
    · subst hv0; left
      have heq : (quadFunOfMask d (qCombMask qms (basisMask B u)) + (linForm (maskOfNat d lw) + constFun cw)) *
          (quadFunOfMask d (qCombMask qms (basisMask B 0)) + (linForm (maskOfNat d lz) + constFun cz)) =
          (linForm (maskOfNat d lz) + constFun cz) *
          (quadFunOfMask d (qCombMask qms (basisMask B u)) + linForm (maskOfNat d lw) + constFun cw) := by
        rw [basisMask_zero, qCombMask_zero, quadFunOfMask_zero, zero_add, mul_comm, add_assoc]
      exact ⟨u, by omega, hu, lz, lw, hlz, hlw, cz, cw, heq, hcubic_deg3 u lz lw cz cw (heq ▸ hnot_p2)⟩
    · by_cases huv : u = v
      · subst huv; left
        have heq : (quadFunOfMask d (qCombMask qms (basisMask B u)) + (linForm (maskOfNat d lw) + constFun cw)) *
            (quadFunOfMask d (qCombMask qms (basisMask B u)) + (linForm (maskOfNat d lz) + constFun cz)) =
            (linForm (maskOfNat d (lw ^^^ lz)) + constFun (cw + cz + 1)) *
            (quadFunOfMask d (qCombMask qms (basisMask B u)) + linForm (maskOfNat d lz) + constFun cz) := by
          have hlxor : linForm (maskOfNat d (lw ^^^ lz)) = linForm (maskOfNat d lw) + linForm (maskOfNat d lz) := by
            rw [← linForm_add]; congr 1; funext j; simp [maskOfNat, Nat.testBit_xor, boolToZ2_xor]
          rw [hlxor]; funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun]
          set qx := quadFunOfMask d (qCombMask qms (basisMask B u)) x
          set lx := linForm (maskOfNat d lw) x; set ly := linForm (maskOfNat d lz) x
          have hsq : (qx + ly + cz) * (qx + ly + cz) = qx + ly + cz := z2_mul_self _
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (qx + (lx + cw)) * (qx + (ly + cz))
              = (qx + (lx + cw)) * (qx + ly + cz) + ((qx + ly + cz) * (qx + ly + cz) + (qx + ly + cz)) := by
                  rw [hsq, z2_add_self, add_zero]; ring
            _ = ((qx + qx) + (lx + ly + (cw + cz + 1))) * (qx + ly + cz) := by ring
            _ = (lx + ly + (cw + cz + 1)) * (qx + ly + cz) := by rw [z2_add_self, zero_add]
        exact ⟨u, by omega, hu, lw ^^^ lz, lz, Nat.xor_lt_two_pow hlw hlz, hlz, cw + cz + 1, cz,
          heq, hcubic_deg3 u (lw ^^^ lz) lz (cw + cz + 1) cz (heq ▸ hnot_p2)⟩
      · right
        obtain ⟨i1, i2, hi1p, h12, h23, hi1, hi2, hcases⟩ := exists_canonPlane_of_indep hu hv hu0 hv0 huv
        set a := quadFunOfMask d (qCombMask qms (basisMask B u)) + linForm (maskOfNat d lw) + constFun cw
        set b := quadFunOfMask d (qCombMask qms (basisMask B v)) + linForm (maskOfNat d lz) + constFun cz
        have hl_xor : linForm (maskOfNat d (lw ^^^ lz)) = linForm (maskOfNat d lw) + linForm (maskOfNat d lz) := by
          rw [← linForm_add]; congr 1; funext j; simp [maskOfNat, Nat.testBit_xor, boolToZ2_xor]
        have hsum : a + b + constFun 1 =
            quadFunOfMask d (qCombMask qms (basisMask B (u ^^^ v))) + linForm (maskOfNat d (lw ^^^ lz)) +
              constFun (cw + cz + 1) := by
          rw [basisMask_xor, qCombMask_xor, quadFunOfMask_xor, hl_xor]
          funext x; simp only [a, b, Pi.add_apply, constFun]; ring
        have hab1 : a * b = a * (a + b + constFun 1) := by
          funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun]
          have := z2_mul_self (a x)
          calc a x * b x = a x * b x + (a x * a x + a x) := by rw [this, z2_add_self, add_zero]
            _ = a x * (a x + b x + 1) := by ring
        have hab2 : a * b = (a + b + constFun 1) * b := by
          funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun]
          have := z2_mul_self (b x)
          calc a x * b x = a x * b x + (b x * b x + b x) := by rw [this, z2_add_self, add_zero]
            _ = (a x + b x + 1) * b x := by ring
        have hgoal_ab : (quadFunOfMask d (qCombMask qms (basisMask B u)) + (linForm (maskOfNat d lw) + constFun cw)) *
            (quadFunOfMask d (qCombMask qms (basisMask B v)) + (linForm (maskOfNat d lz) + constFun cz)) = a * b := by
          simp [a, b, add_assoc]
        rw [hgoal_ab]
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hi1p h12 h23 hi1; rw [h2] at h12 h23 hi2; exact ⟨u, v, hi1p, h12, h23, hi1, hi2, lw, lz, hlw, hlz, cw, cz, rfl⟩
        · rw [h1] at hi1p h12 h23 hi1; rw [h2] at h12 h23 hi2; exact ⟨v, u, hi1p, h12, h23, hi1, hi2, lz, lw, hlz, hlw, cz, cw, mul_comm a b⟩
        · rw [h1] at hi1p h12 h23 hi1; rw [h2] at h12 h23 hi2; exact ⟨u, u ^^^ v, hi1p, h12, h23, hi1, hi2, lw, lw ^^^ lz, hlw, Nat.xor_lt_two_pow hlw hlz,
            cw, cw + cz + 1, by rw [← hsum, ← hab1]⟩
        · rw [h1] at hi1p h12 h23 hi1; rw [h2] at h12 h23 hi2; exact ⟨u ^^^ v, u, hi1p, h12, h23, hi1, hi2, lw ^^^ lz, lw, Nat.xor_lt_two_pow hlw hlz, hlw,
            cw + cz + 1, cw, by rw [← hsum, mul_comm (a + b + constFun 1) a, ← hab1]⟩
        · rw [h1] at hi1p h12 h23 hi1; rw [h2] at h12 h23 hi2; exact ⟨v, u ^^^ v, hi1p, h12, h23, hi1, hi2, lz, lw ^^^ lz, hlz, Nat.xor_lt_two_pow hlw hlz,
            cz, cw + cz + 1, by rw [← hsum, mul_comm b (a + b + constFun 1), ← hab2]⟩
        · rw [h1] at hi1p h12 h23 hi1; rw [h2] at h12 h23 hi2; exact ⟨u ^^^ v, v, hi1p, h12, h23, hi1, hi2, lw ^^^ lz, lz, Nat.xor_lt_two_pow hlw hlz, hlz,
            cw + cz + 1, cz, by rw [← hsum, ← hab2]⟩

/-! ### Section 4c: Profile-Specific Rank-2 Hyperplane Type-F Checkers & Soundness -/

/-- Rank-2 hyperplane Type-F witness for a cubic profile (`q2` fixed, `l1` unknown; packed `ℕ` triples!). -/
structure HypCubicWit (dm : ℕ) where
  α : ℕ
  β : ℕ
  pα : Fin (dm + 1)
  pβ : Fin (dm + 1)
  rref : RrefWit (Bool × ℕ)

/-- Packed row mask of `l1 ↦ deg3QLinBit dm (q2|_H) (l1|_H) a b c` in `Fin (dm + 1)` coordinates! -/
def hypCubicRowPacked (dm : ℕ) (α : ℕ) (pα : Fin (dm + 1)) (β : ℕ) (pβ : Fin (dm + 1))
    (MqHα MqHβ : ℕ) (t : Bool × ℕ) : ℕ :=
  let h := if t.1 then β else α
  let p := if t.1 then pβ else pα
  let MqH := if t.1 then MqHβ else MqHα
  let a := t0 t.2; let b := t1 t.2; let c := t2 t.2
  (List.finRange (dm + 1)).foldl (fun acc k =>
    if deg3QLinBitPacked MqH (origLinMask (fun i => h.testBit i.val) p k) a b c then
      acc ^^^ (1 <<< k.val)
    else acc) 0

def hypTripleValidNat (dm : ℕ) (t : Bool × ℕ) : Bool :=
  tripleValidNat dm t.2

def checkHypCubicWit {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (q2m M2 qy : ℕ) (w : HypCubicWit dm) : Bool :=
  let d := dm + 1
  forceNat (qCombMask qms qy) fun qym =>
  w.α.testBit w.pα.val && w.β.testBit w.pβ.val &&
  (qym != 0) && (wedgeQMaskFast d w.α w.β == qym) &&
  forceNat (restrictQuadToHyp (fun i => w.α.testBit i.val) w.pα q2m) fun q2Hα =>
  forceNat (restrictQuadToHyp (fun i => w.β.testBit i.val) w.pβ q2m) fun q2Hβ =>
  forceNat (packMatOfMaskFast dm q2Hα) fun MqHα =>
  forceNat (packMatOfMaskFast dm q2Hβ) fun MqHβ =>
  checkRrefWitFast d (hypCubicRowPacked dm w.α w.pα w.β w.pβ MqHα MqHβ)
    (fun _ => false) (hypTripleValidNat dm) w.rref &&
  match w.rref with
  | .inconsistent _ => true
  | .solved _ part ker _ => (part == 0) && ker.all (checkDeg3ZeroPacked d M2)

/-- Rank-2 hyperplane Type-F witness for a 2-plane profile `(q1, q2)`. -/
structure HypPlaneWit (dm : ℕ) where
  α : ℕ
  β : ℕ
  pα : Fin (dm + 1)
  pβ : Fin (dm + 1)
  isBeta : Bool
  a : Fin dm
  b : Fin dm
  c : Fin dm
  e : Fin dm

def checkHypPlaneWit {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (q1m q2m qy : ℕ) (w : HypPlaneWit dm) : Bool :=
  let d := dm + 1
  forceNat (qCombMask qms qy) fun qym =>
  w.α.testBit w.pα.val && w.β.testBit w.pβ.val &&
  (qym != 0) && (wedgeQMaskFast d w.α w.β == qym) &&
  decide (w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.a ≠ w.e ∧ w.b ≠ w.c ∧ w.b ≠ w.e ∧ w.c ≠ w.e) &&
  let h := if w.isBeta then w.β else w.α
  let p := if w.isBeta then w.pβ else w.pα
  deg4Bit dm
    (restrictQuadToHyp (fun i => h.testBit i.val) p q1m)
    (restrictQuadToHyp (fun i => h.testBit i.val) p q2m)
    w.a w.b w.c w.e

/-- Rank-2 hyperplane Type-F witness for a Tier-3 fixed-`(q2, l1)` profile. -/
structure HypFixedL1Wit (dm : ℕ) where
  α : ℕ
  β : ℕ
  pα : Fin (dm + 1)
  pβ : Fin (dm + 1)
  isBeta : Bool
  a : Fin dm
  b : Fin dm
  c : Fin dm

def checkHypFixedL1Wit {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (q2m l1 qy : ℕ) (w : HypFixedL1Wit dm) : Bool :=
  let d := dm + 1
  forceNat (qCombMask qms qy) fun qym =>
  w.α.testBit w.pα.val && w.β.testBit w.pβ.val &&
  (qym != 0) && (wedgeQMaskFast d w.α w.β == qym) &&
  decide (w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.b ≠ w.c) &&
  let h := if w.isBeta then w.β else w.α
  let p := if w.isBeta then w.pβ else w.pα
  deg3QLinBit dm
    (restrictQuadToHyp (fun i => h.testBit i.val) p q2m)
    (restrictLinToHyp (fun i => h.testBit i.val) p l1)
    w.a w.b w.c

/-- O(|noneUs|) Type-F `hypWits` checker (0ms when `noneUs = []`, ZERO `tfDeg4` scans!). -/
def checkHypList {kB : ℕ} {α : Type} (qtBasis : Fin kB → ℕ) (noneUs : List ℕ)
    (checkOne : ℕ → α → Bool) (hypWits : List (ℕ × α)) : Bool :=
  noneUs.all (fun u =>
    match hypWits.find? (fun p => p.1 == u) with
    | none => false
    | some ⟨_, w⟩ => checkOne (basisMask qtBasis u) w)

/-- Shared Type-F dispatcher: handles `y₀ ∈ affine`, `tfDeg4 = some wits`, and hands off ONLY
`u ∈ 1..2^kB-1` with `tfDeg4[u-1] = none` (together with `f ∉ trapV`, `f ≠ y₀`, `¬ rk2 f`)! -/
theorem typeF_dispatch_trap {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    {g x₀ y₀ f : F2Fun (dm + 1)}
    (hg_notA : g ∉ ambientSubspace (quadMapOfMasks (d := dm + 1) qms))
    (hx₀ : x₀ ∈ trapV qms tb) (hy₀ : y₀ ∈ trapV qms tb)
    (hfA : f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms))
    (hprod : (x₀ + g) * y₀ = f)
    (hNone : ∀ u : ℕ, 0 < u → u < 2 ^ tb.kB → tb.tfDeg4.getD (u - 1) none = none →
      ∀ aff_y ∈ affineSubspace (dm + 1),
        y₀ = quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) + aff_y →
        f ∉ trapV qms tb → f ≠ y₀ →
        (¬ ∃ a b : F2Fun (dm + 1), a ∈ affineSubspace (dm + 1) ∧ b ∈ affineSubspace (dm + 1) ∧ f = a * b) →
        False) :
    f ∈ trapV qms tb := by
  by_contra hf_not_trap
  have hVstar_le : rk2Closure (ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) ≤ trapV qms tb := by
    rw [rk2Closure_eq_certVstar case1]; exact certVstar_le_trapV htb
  have hnot_rk2 : ¬ ∃ a b : F2Fun (dm + 1), a ∈ affineSubspace (dm + 1) ∧ b ∈ affineSubspace (dm + 1) ∧ f = a * b := by
    rintro ⟨a, b, ha, hb, heq⟩
    exact hf_not_trap (hVstar_le (Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a, b, ha, hb, heq⟩)))
  have hfy : f ≠ y₀ := fun h => hf_not_trap (h ▸ hy₀)
  obtain ⟨u, hu_lt, aff_y, haff_y, hy₀_eq⟩ := trapV_decomp qms tb hy₀
  by_cases hu0 : u = 0
  · subst hu0
    rw [basisMask_zero, qCombMask_zero, quadFunOfMask_zero, zero_add] at hy₀_eq
    have hzero : f * (y₀ + 1) = 0 := by
      rw [← hprod]; funext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
      have h2 := z2_mul_self (y₀ x); have h3 := z2_add_self (y₀ x)
      calc (x₀ x + g x) * y₀ x * (y₀ x + 1) = (x₀ x + g x) * (y₀ x * y₀ x + y₀ x) := by ring
        _ = (x₀ x + g x) * (y₀ x + y₀ x) := by rw [h2]
        _ = 0 := by rw [h3, mul_zero]
    have hy1_aff : y₀ + 1 ∈ affineSubspace (dm + 1) :=
      Submodule.add_mem _ (hy₀_eq ▸ haff_y) (one_mem_affineSubspace _)
    obtain ⟨c, w, hw_eq⟩ := affineSubspace_eq_const_add_linForm hy1_aff
    have hf_p2 := ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA
    by_cases hw0 : w = 0
    · subst hw0; rw [linForm_zero, add_zero] at hw_eq
      rcases z2_eq_0_or_1 c with rfl | rfl
      · have hy1 : y₀ = 1 := by
          funext x; have hx := congrFun hw_eq x; simp only [Pi.add_apply, Pi.one_apply, constFun] at hx
          exact z2_eq_of_add_zero hx
        rw [hy1, mul_one] at hprod
        have hgA : g ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) := by
          have hgeq : g = f + x₀ := by
            funext x; have hx := congrFun hprod x; simp only [Pi.add_apply] at hx ⊢
            calc g x = (x₀ x + g x) + x₀ x := by rw [add_comm (x₀ x), add_assoc, z2_add_self, add_zero]
              _ = f x + x₀ x := by rw [hx]
          rw [hgeq]; exact Submodule.add_mem _ hfA (trapV_le_ambient qms tb hx₀)
        exact hg_notA hgA
      · have hy0 : y₀ = 0 := by
          funext x; have hx := congrFun hw_eq x; simp only [Pi.add_apply, Pi.one_apply, constFun] at hx
          have : y₀ x + 1 + 1 = 1 + 1 := congrArg (· + 1) hx
          simpa [add_assoc, z2_add_self] using this
        rw [hy0, mul_zero] at hprod
        exact hf_not_trap (hprod ▸ Submodule.zero_mem _)
    · rw [hw_eq] at hzero
      obtain ⟨b, hb, hfb⟩ := mem_rk2_of_mul_affine_eq_zero hf_p2 hw0 hzero
      exact hnot_rk2 ⟨constFun c + linForm w + 1, b,
        Submodule.add_mem _ (hw_eq ▸ hy1_aff) (one_mem_affineSubspace _), hb, hfb⟩
  · have hu_pos : 0 < u := by omega
    cases htf : tb.tfDeg4.getD (u - 1) none with
    | none => exact hNone u hu_pos hu_lt htf aff_y haff_y hy₀_eq hf_not_trap hfy hnot_rk2
    | some wits =>
        obtain ⟨mf, aff_f, haff_f, rfl⟩ := ambientSubspace_quadMapOfMasks_decomp hfA
        have hzero : (quadFunOfMask (dm + 1) (qCombMask qms (natOfMask mf)) + aff_f) *
            (quadFunOfMask (dm + 1) (qCombMask qms (basisMask tb.qtBasis u)) + aff_y + 1) = 0 := by
          rw [← hy₀_eq, ← hprod]
          funext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
          have h2 := z2_mul_self (y₀ x); have h3 := z2_add_self (y₀ x)
          calc (x₀ x + g x) * y₀ x * (y₀ x + 1) = (x₀ x + g x) * (y₀ x * y₀ x + y₀ x) := by ring
            _ = (x₀ x + g x) * (y₀ x + y₀ x) := by rw [h2]
            _ = 0 := by rw [h3, mul_zero]
        have hok := checkTrapBase_ok htb
        have hoff_lt : u - 1 < (1 <<< tb.kB) - 1 := by rw [Nat.one_shiftLeft]; omega
        have hchk := hok.htfDeg4 (u - 1) hoff_lt
        rw [htf, show u - 1 + 1 = u by omega] at hchk
        have hker := checkTypeFDeg4Packed_sound (Nat.succ_pos dm) (by have := hok.hd11; omega) hchk haff_f haff_y hzero
        exact hf_not_trap (mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f)

private theorem testBit_hypCubicRowPacked {dm : ℕ} (hdm : dm ≤ 16)
    (α : ℕ) (pα : Fin (dm + 1)) (β : ℕ) (pβ : Fin (dm + 1))
    (q2Hα q2Hβ : ℕ) (t : Bool × ℕ) (ha : t0 t.2 < dm) (hb : t1 t.2 < dm) (hc : t2 t.2 < dm)
    (k : Fin (dm + 1)) :
    (hypCubicRowPacked dm α pα β pβ (packMatOfMask dm q2Hα) (packMatOfMask dm q2Hβ) t).testBit k.val =
      deg3QLinBit dm (if t.1 then q2Hβ else q2Hα)
        (origLinMask (fun i => (if t.1 then β else α).testBit i.val) (if t.1 then pβ else pα) k)
        ⟨t0 t.2, ha⟩ ⟨t1 t.2, hb⟩ ⟨t2 t.2, hc⟩ := by
  unfold hypCubicRowPacked; dsimp only
  set h := if t.1 then β else α; set p := if t.1 then pβ else pα; set qH := if t.1 then q2Hβ else q2Hα
  have hM : (if t.1 then packMatOfMask dm q2Hβ else packMatOfMask dm q2Hα) = packMatOfMask dm qH := by
    simp only [qH]; cases t.1 <;> rfl
  rw [hM]
  have hfold : ∀ (l : List (Fin (dm + 1))) (init : ℕ), l.Nodup →
      (l.foldl (fun acc s =>
        if deg3QLinBitPacked (packMatOfMask dm qH) (origLinMask (fun i => h.testBit i.val) p s) (t0 t.2) (t1 t.2) (t2 t.2) then
          acc ^^^ (1 <<< s.val) else acc) init).testBit k.val =
      xor (init.testBit k.val)
        (decide (k ∈ l) && deg3QLinBit dm qH (origLinMask (fun i => h.testBit i.val) p k) ⟨t0 t.2, ha⟩ ⟨t1 t.2, hb⟩ ⟨t2 t.2, hc⟩) := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons s ss ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have hbit : deg3QLinBitPacked (packMatOfMask dm qH) (origLinMask (fun i => h.testBit i.val) p s) (t0 t.2) (t1 t.2) (t2 t.2) =
            deg3QLinBit dm qH (origLinMask (fun i => h.testBit i.val) p s) ⟨t0 t.2, ha⟩ ⟨t1 t.2, hb⟩ ⟨t2 t.2, hc⟩ :=
          deg3QLinBitPacked_eq hdm ⟨t0 t.2, ha⟩ ⟨t1 t.2, hb⟩ ⟨t2 t.2, hc⟩
        rw [hbit]
        have h1 : ∀ (a : ℕ) (b : Bool),
            (if b then a ^^^ (1 <<< s.val) else a).testBit k.val =
            xor (a.testBit k.val) (b && decide (s.val = k.val)) := fun a b => by
          cases b
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rw [h1]
        by_cases hs : s = k
        · subst hs; simp [hnd.1]
        · have hne : s.val ≠ k.val := fun he => hs (Fin.ext he)
          simp [hne, Ne.symm hs]
  rw [hfold (List.finRange (dm + 1)) 0 (List.nodup_finRange _)]
  simp [List.mem_finRange]

private theorem deg3QLinBit_restrictLinToHyp {dm : ℕ} (h : Fin (dm + 1) → Bool) (p : Fin (dm + 1))
    (qH l : ℕ) (a b c : Fin dm) :
    boolToZ2 (deg3QLinBit dm qH (restrictLinToHyp h p l) a b c) =
      ∑ k : Fin (dm + 1),
        boolToZ2 (deg3QLinBit dm qH (origLinMask h p k) a b c) * boolToZ2 (l.testBit k.val) := by
  unfold restrictLinToHyp
  have hfold : ∀ (ls : List (Fin (dm + 1))) (init : ℕ), ls.Nodup →
      boolToZ2 (deg3QLinBit dm qH (ls.foldl (fun acc k => if l.testBit k.val then acc ^^^ origLinMask h p k else acc) init) a b c) =
      boolToZ2 (deg3QLinBit dm qH init a b c) +
        ∑ k ∈ ls.toFinset, boolToZ2 (deg3QLinBit dm qH (origLinMask h p k) a b c) * boolToZ2 (l.testBit k.val) := by
    intro ls; induction ls with
    | nil => intro _ _; simp
    | cons k ks ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        cases l.testBit k.val
        · simp [boolToZ2]
        · have ht1 : boolToZ2 true = 1 := rfl
          simp only [↓reduceIte, deg3QLinBit_xor_lin, boolToZ2_xor, ht1, mul_one]; ring
  rw [hfold (List.finRange (dm + 1)) 0 (List.nodup_finRange _)]
  have hfin : (List.finRange (dm + 1)).toFinset = Finset.univ := by ext x; simp
  rw [hfin, deg3QLinBit_zero_lin]; simp [boolToZ2]

private theorem deg3QLinBit_listXorComb_zero_packed {d q : ℕ} (hd : d ≤ 16) {ker : List ℕ}
    (hall : ker.all (checkDeg3ZeroPacked d (packMatOfMask d q)) = true) (c : ℕ)
    {a b c' : Fin d} (hab : a ≠ b) (hac : a ≠ c') (hbc : b ≠ c') :
    deg3QLinBit d q (listXorComb ker c) a b c' = false := by
  unfold listXorComb
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      (∀ p ∈ l, deg3QLinBit d q p.1 a b c' = false) →
      deg3QLinBit d q init a b c' = false →
      deg3QLinBit d q (l.foldl (fun acc ⟨m, idx⟩ => if c.testBit idx then acc ^^^ m else acc) init) a b c' = false := by
    intro l; induction l with
    | nil => intro _ _ hi; exact hi
    | cons p ps ih =>
        rcases p with ⟨m, idx⟩; intro init hm hi
        rw [List.foldl_cons]; dsimp only
        apply ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        cases c.testBit idx
        · exact hi
        · simp only [↓reduceIte, deg3QLinBit_xor_lin, hi, hm (m, idx) (List.mem_cons_self ..)]; rfl
  exact hfold (ker.zipIdx 0) 0
    (fun p hp => checkDeg3ZeroPacked_sound hd
      (List.all_eq_true.mp hall p.1 (mem_of_mem_zipIdx ker 0 p hp)) hab hac hbc)
    (deg3QLinBit_zero_lin d q a b c')

/-- Soundness of packed `checkHypCubicWit`! -/
theorem hypCubicWit_sound {dm r₁ : ℕ} (hd16 : dm + 1 ≤ 16) {qms : Fin r₁ → ℕ} {q2 qy l1 l2 : ℕ} {c1 c2 : ZMod 2}
    {w : HypCubicWit dm}
    (hchk : checkHypCubicWit qms (qCombMask qms q2) (packMatOfMask (dm + 1) (qCombMask qms q2)) qy w = true)
    (hl1_lt : l1 < 2 ^ (dm + 1))
    (hdeg3_ne : ∃ a b c : Fin (dm + 1), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ deg3QLinBit (dm + 1) (qCombMask qms q2) l1 a b c = true)
    {x₀ y₀ f : F2Fun (dm + 1)} {aff_y : F2Fun (dm + 1)}
    (hx₀ : x₀ ∈ polySubspace (dm + 1) 2) (hy₀ : y₀ ∈ polySubspace (dm + 1) 2) (hf : f ∈ polySubspace (dm + 1) 2)
    (haff_y : aff_y ∈ affineSubspace (dm + 1))
    (hy₀_eq : y₀ = quadFunOfMask (dm + 1) (qCombMask qms qy) + aff_y)
    (hnot_rk2 : ¬ ∃ a b : F2Fun (dm + 1), a ∈ affineSubspace (dm + 1) ∧ b ∈ affineSubspace (dm + 1) ∧ f = a * b)
    (hfy : f ≠ y₀)
    (hprod : (x₀ + (linForm (maskOfNat (dm + 1) l1) + constFun c1) *
      (quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2)) * y₀ = f) :
    False := by
  have hdm16 : dm ≤ 16 := by omega
  unfold checkHypCubicWit at hchk
  dsimp only at hchk
  simp only [forceNat_eq, wedgeQMaskFast_eq, packMatOfMaskFast_eq hdm16, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hpα, hpβ⟩, hqy_ne⟩, hwedge_eq⟩, hrref, hker_ok⟩
  have halt_y : altMat y₀ = altMat (linForm (maskOfNat (dm + 1) w.α) * linForm (maskOfNat (dm + 1) w.β)) := by
    rw [hy₀_eq, altMat_add, altMat_eq_zero_of_affine haff_y, add_zero,
        linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
        altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero, hwedge_eq]
  have hwedge_ne : wedgeQMask (dm + 1) w.α w.β ≠ 0 := hwedge_eq.symm ▸ hqy_ne
  set v₂ := quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2
  set x₀' := x₀ + constFun c1 * v₂
  have hv₂_p2 : v₂ ∈ polySubspace (dm + 1) 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _)
      (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))
      (polySubspace_mono (by omega) (constFun_mem_polySubspace _))
  have hx₀'_p2 : x₀' ∈ polySubspace (dm + 1) 2 :=
    Submodule.add_mem _ hx₀ (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) hv₂_p2)
  have hprod' : (x₀' + linForm (maskOfNat (dm + 1) l1) * v₂) * y₀ = f := by
    rw [← hprod]; congr 1; simp only [x₀']; ring
  have hhyp := typeF_rank2_hyp_deg3_zero w.pα w.pβ hpα hpβ hwedge_ne hx₀'_p2 hy₀ hf halt_y hnot_rk2 hfy hprod' rfl
  have hsol : ∀ t : Bool × ℕ, hypTripleValidNat dm t = true →
      (∑ k : Fin (dm + 1), boolToZ2 ((hypCubicRowPacked dm w.α w.pα w.β w.pβ
        (packMatOfMask dm (restrictQuadToHyp (fun i => w.α.testBit i.val) w.pα (qCombMask qms q2)))
        (packMatOfMask dm (restrictQuadToHyp (fun i => w.β.testBit i.val) w.pβ (qCombMask qms q2))) t).testBit k.val) *
        maskOfNat (dm + 1) l1 k) = boolToZ2 false := by
    rintro ⟨isB, tp⟩ ht
    obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
    have hab : (⟨t0 tp, ha⟩ : Fin dm) ≠ ⟨t1 tp, hb⟩ := fun h => h01 (congrArg Fin.val h)
    have hac : (⟨t0 tp, ha⟩ : Fin dm) ≠ ⟨t2 tp, hc⟩ := fun h => h02 (congrArg Fin.val h)
    have hbc : (⟨t1 tp, hb⟩ : Fin dm) ≠ ⟨t2 tp, hc⟩ := fun h => h12 (congrArg Fin.val h)
    simp_rw [testBit_hypCubicRowPacked hdm16 _ _ _ _ _ _ (isB, tp) ha hb hc]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := hhyp.1 ⟨t0 tp, ha⟩ ⟨t1 tp, hb⟩ ⟨t2 tp, hc⟩ hab hac hbc
      rw [anfCoeffAt_triple_pullback_qlin _ _ _ _ hab hac hbc] at h1
      change (∑ k : Fin (dm + 1), _ * boolToZ2 (l1.testBit k.val)) = 0
      exact (deg3QLinBit_restrictLinToHyp _ _ _ l1 ⟨t0 tp, ha⟩ ⟨t1 tp, hb⟩ ⟨t2 tp, hc⟩).symm.trans h1
    · simp only [↓reduceIte]
      have h1 := hhyp.2 ⟨t0 tp, ha⟩ ⟨t1 tp, hb⟩ ⟨t2 tp, hc⟩ hab hac hbc
      rw [anfCoeffAt_triple_pullback_qlin _ _ _ _ hab hac hbc] at h1
      change (∑ k : Fin (dm + 1), _ * boolToZ2 (l1.testBit k.val)) = 0
      exact (deg3QLinBit_restrictLinToHyp _ _ _ l1 ⟨t0 tp, ha⟩ ⟨t1 tp, hb⟩ ⟨t2 tp, hc⟩).symm.trans h1
  generalize hrw : w.rref = rw0 at hrref hker_ok
  cases rw0 with
  | inconsistent comb => exact rrefWitFast_sound _ _ _ (maskOfNat (dm + 1) l1) hsol _ hrref
  | solved fv part ker pivs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hker_ok
      rcases rrefWitFast_sound _ _ _ (maskOfNat (dm + 1) l1) hsol _ hrref with ⟨c, hnat⟩
      rw [natOfMask_maskOfNat hl1_lt, hker_ok.1, Nat.zero_xor] at hnat
      rcases hdeg3_ne with ⟨a, b, c', hab, hac, hbc, htrue⟩
      rw [hnat, deg3QLinBit_listXorComb_zero_packed hd16 hker_ok.2 c.val hab hac hbc] at htrue
      exact absurd htrue (by decide)

/-- Soundness of `checkHypPlaneWit`! -/
theorem hypPlaneWit_sound {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {q1 q2 qy : ℕ}
    {w : HypPlaneWit dm} (hchk : checkHypPlaneWit qms (qCombMask qms q1) (qCombMask qms q2) qy w = true)
    {x₀ y₀ f aff₁ aff₂ aff_y : F2Fun (dm + 1)}
    (hx₀ : x₀ ∈ polySubspace (dm + 1) 2) (hy₀ : y₀ ∈ polySubspace (dm + 1) 2) (hf : f ∈ polySubspace (dm + 1) 2)
    (haff₁ : aff₁ ∈ affineSubspace (dm + 1)) (haff₂ : aff₂ ∈ affineSubspace (dm + 1)) (haff_y : aff_y ∈ affineSubspace (dm + 1))
    (hy₀_eq : y₀ = quadFunOfMask (dm + 1) (qCombMask qms qy) + aff_y)
    (hnot_rk2 : ¬ ∃ a b : F2Fun (dm + 1), a ∈ affineSubspace (dm + 1) ∧ b ∈ affineSubspace (dm + 1) ∧ f = a * b)
    (hfy : f ≠ y₀)
    (hprod : (x₀ + (quadFunOfMask (dm + 1) (qCombMask qms q1) + aff₁) *
      (quadFunOfMask (dm + 1) (qCombMask qms q2) + aff₂)) * y₀ = f) :
    False := by
  unfold checkHypPlaneWit at hchk
  dsimp only at hchk
  simp only [forceNat_eq, wedgeQMaskFast_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_iff] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hpα, hpβ⟩, hqy_ne⟩, hwedge_eq⟩, ⟨hab, hac, hae, hbc, hbe, hce⟩⟩, hd4⟩
  have halt_y : altMat y₀ = altMat (linForm (maskOfNat (dm + 1) w.α) * linForm (maskOfNat (dm + 1) w.β)) := by
    rw [hy₀_eq, altMat_add, altMat_eq_zero_of_affine haff_y, add_zero,
        linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
        altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero, hwedge_eq]
  have hwedge_ne : wedgeQMask (dm + 1) w.α w.β ≠ 0 := hwedge_eq.symm ▸ hqy_ne
  have hhyp := typeF_rank2_hyp_deg4_zero hpα hpβ hwedge_ne hf hx₀ hy₀ halt_y hnot_rk2 hfy hprod haff₁ haff₂ rfl
  cases hb : w.isBeta <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd4
  · rw [hhyp.1 w.a w.b w.c w.e hab hac hae hbc hbe hce] at hd4; exact absurd hd4 (by decide)
  · rw [hhyp.2 w.a w.b w.c w.e hab hac hae hbc hbe hce] at hd4; exact absurd hd4 (by decide)

/-- Soundness of `checkHypFixedL1Wit`! -/
theorem hypFixedL1Wit_sound {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {q2 l1 l2 qy : ℕ} {c1 c2 : ZMod 2}
    {w : HypFixedL1Wit dm} (hchk : checkHypFixedL1Wit qms (qCombMask qms q2) l1 qy w = true)
    {x₀ y₀ f aff_y : F2Fun (dm + 1)}
    (hx₀ : x₀ ∈ polySubspace (dm + 1) 2) (hy₀ : y₀ ∈ polySubspace (dm + 1) 2) (hf : f ∈ polySubspace (dm + 1) 2)
    (haff_y : aff_y ∈ affineSubspace (dm + 1))
    (hy₀_eq : y₀ = quadFunOfMask (dm + 1) (qCombMask qms qy) + aff_y)
    (hnot_rk2 : ¬ ∃ a b : F2Fun (dm + 1), a ∈ affineSubspace (dm + 1) ∧ b ∈ affineSubspace (dm + 1) ∧ f = a * b)
    (hfy : f ≠ y₀)
    (hprod : (x₀ + (linForm (maskOfNat (dm + 1) l1) + constFun c1) *
      (quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2)) * y₀ = f) :
    False := by
  unfold checkHypFixedL1Wit at hchk
  dsimp only at hchk
  simp only [forceNat_eq, wedgeQMaskFast_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_iff] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hpα, hpβ⟩, hqy_ne⟩, hwedge_eq⟩, ⟨hab, hac, hbc⟩⟩, hd3⟩
  have halt_y : altMat y₀ = altMat (linForm (maskOfNat (dm + 1) w.α) * linForm (maskOfNat (dm + 1) w.β)) := by
    rw [hy₀_eq, altMat_add, altMat_eq_zero_of_affine haff_y, add_zero,
        linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
        altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero, hwedge_eq]
  have hwedge_ne : wedgeQMask (dm + 1) w.α w.β ≠ 0 := hwedge_eq.symm ▸ hqy_ne
  set v₂ := quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2
  set x₀' := x₀ + constFun c1 * v₂
  have hv₂_p2 : v₂ ∈ polySubspace (dm + 1) 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _)
      (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))
      (polySubspace_mono (by omega) (constFun_mem_polySubspace _))
  have hx₀'_p2 : x₀' ∈ polySubspace (dm + 1) 2 :=
    Submodule.add_mem _ hx₀ (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) hv₂_p2)
  have hprod' : (x₀' + linForm (maskOfNat (dm + 1) l1) * v₂) * y₀ = f := by
    rw [← hprod]; congr 1; simp only [x₀']; ring
  have hhyp := typeF_rank2_hyp_deg3_zero w.pα w.pβ hpα hpβ hwedge_ne hx₀'_p2 hy₀ hf halt_y hnot_rk2 hfy hprod' rfl
  cases hb : w.isBeta <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd3
  · have h1 := hhyp.1 w.a w.b w.c hab hac hbc
    rw [anfCoeffAt_triple_pullback_qlin _ _ _ _ hab hac hbc, hd3] at h1; exact absurd h1 (by decide)
  · have h1 := hhyp.2 w.a w.b w.c hab hac hbc
    rw [anfCoeffAt_triple_pullback_qlin _ _ _ _ hab hac hbc, hd3] at h1; exact absurd h1 (by decide)

/-! ## Section 5: Unified Profile Checkers (`Cubic`, `FixedL1`, `Plane`) & `GenZeroSATCert` -/

/-- Pre-resolve a small list of `tPool` indices ONCE before `forAllAff` (zero repeated tree lookups!). -/
def resolveTIdxs (tPool : TPoolTree) : List ℕ → List (ℕ × ℕ × List ℕ)
  | [] => []
  | idx :: rest =>
      match tPoolGet tPool idx with
      | none => resolveTIdxs tPool rest
      | some e => e :: resolveTIdxs tPool rest

def forceTList {α : Type} (l : List (ℕ × ℕ × List ℕ)) (k : List (ℕ × ℕ × List ℕ) → α) : α :=
  match l with
  | [] => k []
  | x :: xs => forceTList xs (fun xs' => k (x :: xs'))

theorem forceTList_eq {α : Type} (l : List (ℕ × ℕ × List ℕ)) (k : List (ℕ × ℕ × List ℕ) → α) :
    forceTList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => unfold forceTList; exact ih (fun xs' => k (x :: xs'))

def checkLocalTList (tEs : List (ℕ × ℕ × List ℕ)) (la lb r0 : ℕ) : Bool :=
  tEs.any (fun ⟨ea, eb, eTs⟩ => (ea == la) && (eb == lb) && eTs.all (fun T => !(parity64 (T &&& r0))))

def checkLocalTPoolFast {dm r₁ : ℕ} (tb : TrapBaseData dm r₁) (localIdxs : List ℕ) (la lb r0 : ℕ) : Bool :=
  localIdxs.any (fun idx =>
    match tPoolGet tb.tPool idx with
    | none => false
    | some (ea, eb, eTs) =>
        (ea == la) && (eb == lb) && eTs.all (fun T => !(parity64 (T &&& r0))))

theorem checkLocalTList_implies {dm r₁ : ℕ} {tb : TrapBaseData dm r₁} {localIdxs : List ℕ} {la lb r0 : ℕ}
    (h : checkLocalTList (resolveTIdxs tb.tPool localIdxs) la lb r0 = true) :
    checkLocalTPoolFast tb localIdxs la lb r0 = true := by
  induction localIdxs with
  | nil => simp [resolveTIdxs, checkLocalTList] at h
  | cons idx rest ih =>
      unfold resolveTIdxs at h; unfold checkLocalTPoolFast
      cases hget : tPoolGet tb.tPool idx with
      | none =>
          rw [hget] at h; rw [List.any_cons, hget, Bool.false_or]; exact ih h
      | some e =>
          rw [hget] at h; simp only [checkLocalTList, List.any_cons, Bool.or_eq_true] at h
          rw [List.any_cons, hget, Bool.or_eq_true]
          rcases h with h1 | h2
          · left; exact h1
          · right; exact ih h2

theorem localTPoolFast_sound {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {qstarBasis : List ℕ}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms qstarBasis tb = true)
    {localIdxs : List ℕ} {la lb r0 mf xa xb : ℕ}
    (hchk : checkLocalTPoolFast tb localIdxs la lb r0 = true)
    (halt : altMat (quadFunOfMask (dm + 1) (qCombMask qms mf) + quadFunOfMask (dm + 1) r0) =
            altMat (linForm (maskOfNat (dm + 1) la) * linForm (maskOfNat (dm + 1) xa) +
                    linForm (maskOfNat (dm + 1) lb) * linForm (maskOfNat (dm + 1) xb))) :
    inDualKernel r₁ tb.qtChecks mf = true := by
  have hok := checkTrapBase_ok htb
  have hc64 : (dm + 1) * ((dm + 1) - 1) / 2 ≤ 64 := by
    have := Nat.mul_le_mul hok.hd11 (show (dm + 1) - 1 ≤ 10 by have := hok.hd11; omega); omega
  unfold checkLocalTPoolFast at hchk
  rw [List.any_eq_true] at hchk
  rcases hchk with ⟨idx, _, hidx⟩
  cases hget : tPoolGet tb.tPool idx with
  | none => rw [hget] at hidx; simp at hidx
  | some e =>
      rw [hget] at hidx
      rcases e with ⟨ea, eb, eTs⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hidx
      rcases hidx with ⟨⟨hla, hlb⟩, hkill⟩
      subst hla; subst hlb
      obtain ⟨he_ok, hTs_lt⟩ := checkTEntryFast_implies hok.hd11 (tPoolGet_sound hok.htPool hget)
      have hkill' : eTs.all (fun T => !(pairDot (dm + 1) T r0)) = true := by
        rw [List.all_eq_true] at hkill ⊢; intro T hT
        have h1 := hkill T hT
        unfold pairDot
        rwa [parity64_eq_parityBits hc64 (and_lt_two_pow_left (hTs_lt T hT))] at h1
      exact tEntry_sound he_ok halt hkill'

/-- Helper: `sig4Packed qs (packMat q3m) (packMat q4m) = 0` when `(Q(q3m)+l3+c3)*(Q(q4m)+l4+c4) ∈ polySubspace d 3`. -/
private theorem sig4Packed_eq_zero_of_poly3 {d q3m q4m l3 l4 : ℕ} {c3 c4 : ZMod 2} (hd : d ≤ 16)
    {qs : List ℕ} (hvalid : qs.all (quadValidNat d) = true)
    (hp3 : (quadFunOfMask d q3m + linForm (maskOfNat d l3) + constFun c3) *
           (quadFunOfMask d q4m + linForm (maskOfNat d l4) + constFun c4) ∈ polySubspace d 3) :
    sig4Packed qs (packMatOfMask d q3m) (packMatOfMask d q4m) = 0 := by
  have hd4_all : ∀ q ∈ qs, deg4BitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) q = false := by
    intro q hqm
    obtain ⟨ha, hb, hc, he, h01, h02, h03, h12, h13, h23⟩ :=
      quadValidNat_elim (List.all_eq_true.mp hvalid q hqm)
    rw [deg4BitPacked_eq hd ha hb hc he]
    set a : Fin d := ⟨t0 q, ha⟩; set b : Fin d := ⟨t1 q, hb⟩
    set c : Fin d := ⟨t2 q, hc⟩; set e : Fin d := ⟨t3 q, he⟩
    have hab : a ≠ b := fun h => h01 (congrArg Fin.val h)
    have hac : a ≠ c := fun h => h02 (congrArg Fin.val h)
    have hae : a ≠ e := fun h => h03 (congrArg Fin.val h)
    have hbc : b ≠ c := fun h => h12 (congrArg Fin.val h)
    have hbe : b ≠ e := fun h => h13 (congrArg Fin.val h)
    have hce : c ≠ e := fun h => h23 (congrArg Fin.val h)
    have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hae, hbc, hbe, hce, or_self, not_false_eq_true]; omega
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp3
    have hrew : (quadFunOfMask d q3m + linForm (maskOfNat d l3) + constFun c3) *
        (quadFunOfMask d q4m + linForm (maskOfNat d l4) + constFun c4) =
        (quadFunOfMask d q3m + linForm (maskOfNat d l3)) * (quadFunOfMask d q4m + linForm (maskOfNat d l4)) +
        (constFun c4 * (quadFunOfMask d q3m + linForm (maskOfNat d l3)) +
         constFun c3 * (quadFunOfMask d q4m + linForm (maskOfNat d l4)) + constFun c3 * constFun c4) := by ring
    have hr_p3 : constFun c4 * (quadFunOfMask d q3m + linForm (maskOfNat d l3)) +
        constFun c3 * (quadFunOfMask d q4m + linForm (maskOfNat d l4)) + constFun c3 * constFun c4 ∈ polySubspace d 3 :=
      polySubspace_mono (show 2 ≤ 3 by decide) (Submodule.add_mem _ (Submodule.add_mem _
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _)
          (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _))))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _)
          (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (constFun_mem_polySubspace _)))
    rw [hrew, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace hcard hr_p3, add_zero,
        (quad_lin_prod_anf q3m q4m l3 l4).1 a b c e hab hac hae hbc hbe hce] at h0
    exact boolToZ2_inj h0
  unfold sig4Packed
  have hgo : ∀ (l : List ℕ) (bit : ℕ),
      (∀ q ∈ l, deg4BitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) q = false) →
      sig4PackedGo (packMatOfMask d q3m) (packMatOfMask d q4m) l bit 0 = 0 := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons q tl ih =>
        intro bit hall; simp only [sig4PackedGo, hall q (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  exact hgo qs 1 hd4_all

/-- Helper: `sig4Packed qs (packMat q3m) (packMat q4m) = sig4Packed qs (packMat q1m) (packMat q2m)` when `g + h ∈ polySubspace d 3`! -/
private theorem sig4Packed_eq_of_sum_poly3 {d q1m q2m q3m q4m l1 l2 l3 l4 : ℕ} {c1 c2 c3 c4 : ZMod 2}
    (hd : d ≤ 16) {qs : List ℕ} (hvalid : qs.all (quadValidNat d) = true)
    (hp3 : (quadFunOfMask d q1m + linForm (maskOfNat d l1) + constFun c1) *
           (quadFunOfMask d q2m + linForm (maskOfNat d l2) + constFun c2) +
           (quadFunOfMask d q3m + linForm (maskOfNat d l3) + constFun c3) *
           (quadFunOfMask d q4m + linForm (maskOfNat d l4) + constFun c4) ∈ polySubspace d 3) :
    sig4Packed qs (packMatOfMask d q3m) (packMatOfMask d q4m) =
      sig4Packed qs (packMatOfMask d q1m) (packMatOfMask d q2m) := by
  have hbit : ∀ q ∈ qs, deg4BitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) q =
      deg4BitPacked (packMatOfMask d q1m) (packMatOfMask d q2m) q := by
    intro q hqm
    obtain ⟨ha, hb, hc, he, h01, h02, h03, h12, h13, h23⟩ :=
      quadValidNat_elim (List.all_eq_true.mp hvalid q hqm)
    rw [deg4BitPacked_eq hd ha hb hc he, deg4BitPacked_eq hd ha hb hc he]
    set a : Fin d := ⟨t0 q, ha⟩; set b : Fin d := ⟨t1 q, hb⟩
    set c : Fin d := ⟨t2 q, hc⟩; set e : Fin d := ⟨t3 q, he⟩
    have hab : a ≠ b := fun h => h01 (congrArg Fin.val h)
    have hac : a ≠ c := fun h => h02 (congrArg Fin.val h)
    have hae : a ≠ e := fun h => h03 (congrArg Fin.val h)
    have hbc : b ≠ c := fun h => h12 (congrArg Fin.val h)
    have hbe : b ≠ e := fun h => h13 (congrArg Fin.val h)
    have hce : c ≠ e := fun h => h23 (congrArg Fin.val h)
    have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hae, hbc, hbe, hce, or_self, not_false_eq_true]; omega
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp3
    have hstrip : ∀ (qa qb la lb : ℕ) (ca cb : ZMod 2),
        anfCoeffAt ({a, b, c, e} : Finset (Fin d))
          ((quadFunOfMask d qa + linForm (maskOfNat d la) + constFun ca) *
           (quadFunOfMask d qb + linForm (maskOfNat d lb) + constFun cb)) =
        boolToZ2 (deg4Bit d qa qb a b c e) := fun qa qb la lb ca cb => by
      have hrew : (quadFunOfMask d qa + linForm (maskOfNat d la) + constFun ca) *
          (quadFunOfMask d qb + linForm (maskOfNat d lb) + constFun cb) =
          (quadFunOfMask d qa + linForm (maskOfNat d la)) * (quadFunOfMask d qb + linForm (maskOfNat d lb)) +
          (constFun cb * (quadFunOfMask d qa + linForm (maskOfNat d la)) +
           constFun ca * (quadFunOfMask d qb + linForm (maskOfNat d lb)) + constFun ca * constFun cb) := by ring
      have hr : constFun cb * (quadFunOfMask d qa + linForm (maskOfNat d la)) +
          constFun ca * (quadFunOfMask d qb + linForm (maskOfNat d lb)) + constFun ca * constFun cb ∈ polySubspace d 3 :=
        polySubspace_mono (show 2 ≤ 3 by decide) (Submodule.add_mem _ (Submodule.add_mem _
          (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _)
            (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _))))
          (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _)
            (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))))
          (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (constFun_mem_polySubspace _)))
      rw [hrew, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace hcard hr, add_zero,
          (quad_lin_prod_anf qa qb la lb).1 a b c e hab hac hae hbc hbe hce]
    rw [map_add, hstrip q1m q2m l1 l2 c1 c2, hstrip q3m q4m l3 l4 c3 c4] at h0
    exact (boolToZ2_inj (z2_eq_of_add_zero h0)).symm
  unfold sig4Packed
  have hgo : ∀ (l : List ℕ) (bit acc : ℕ),
      (∀ q ∈ l, deg4BitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) q =
                deg4BitPacked (packMatOfMask d q1m) (packMatOfMask d q2m) q) →
      sig4PackedGo (packMatOfMask d q3m) (packMatOfMask d q4m) l bit acc =
      sig4PackedGo (packMatOfMask d q1m) (packMatOfMask d q2m) l bit acc := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons q tl ih =>
        intro bit acc hall
        simp only [sig4PackedGo, hall q (List.mem_cons_self ..)]
        cases deg4BitPacked (packMatOfMask d q1m) (packMatOfMask d q2m) q
        · exact ih _ acc (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        · simp only [↓reduceIte, forceNat_eq]
          exact ih _ _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  exact hgo qs 1 0 hbit

/-- Helper: `deg3QQBit` & `deg3QLinBit` at `q = 0`. -/
private theorem deg3QQBit_zero_left (d q : ℕ) (a b c : Fin d) : deg3QQBit d 0 q a b c = false := by
  simp [deg3QQBit, quadBit_zero]
private theorem deg3QLinBit_zero_quad (d w : ℕ) (a b c : Fin d) : deg3QLinBit d 0 w a b c = false := by
  simp [deg3QLinBit, quadBit_zero]
private theorem deg2QLinMask_zero_quad (d w : ℕ) : deg2QLinMask d 0 w = 0 := by
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
  by_cases ht : t < d * (d - 1) / 2
  · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
    rw [testBit_deg2QLinMask hij j.isLt]; simp
  · exact Nat.testBit_lt_two_pow ((deg2QLinMask_lt d 0 w).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Helper: exact `deg3` and `deg2` ANF of cubic `linForm l₁ * (Q(q₂) + linForm l₂)`. -/
theorem cubic_prod_anf {d : ℕ} (q₂ l₁ l₂ : ℕ) :
    let P := linForm (maskOfNat d l₁) * (quadFunOfMask d q₂ + linForm (maskOfNat d l₂))
    (∀ a b c e : Fin d, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      anfCoeffAt ({a, b, c, e} : Finset (Fin d)) P = 0) ∧
    (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      anfCoeffAt ({a, b, c} : Finset (Fin d)) P = boolToZ2 (deg3QLinBit d q₂ l₁ a b c)) ∧
    (∀ a b : Fin d, a ≠ b →
      anfCoeffAt ({a, b} : Finset (Fin d)) P =
        boolToZ2 (quadBit d (deg2QLinMask d q₂ l₁ ^^^ wedgeQMask d l₁ l₂) a b)) := by
  have h := quad_lin_prod_anf (d := d) 0 q₂ l₁ l₂
  have hP : (quadFunOfMask d 0 + linForm (maskOfNat d l₁)) * (quadFunOfMask d q₂ + linForm (maskOfNat d l₂)) =
      linForm (maskOfNat d l₁) * (quadFunOfMask d q₂ + linForm (maskOfNat d l₂)) := by
    rw [quadFunOfMask_zero, zero_add]
  simp only [hP] at h
  refine ⟨fun a b c e hab hac hae hbc hbe hce => ?_, fun a b c hab hac hbc => ?_, fun a b hab => ?_⟩
  · rw [h.1 a b c e hab hac hae hbc hbe hce, deg4Bit_zero_left]; rfl
  · rw [h.2.1 a b c hab hac hbc, deg3QQBit_zero_left, deg3QLinBit_zero_quad]; simp
  · rw [h.2.2 a b hab, Nat.zero_and, Nat.zero_xor, deg2QLinMask_zero_quad, Nat.xor_zero]

/-- Helper: `qCombMask qms q` for a cubic/2-plane factor `c • Q(q)` absorbs into `f` while preserving `∈ A` & `∈ trapV`! -/
private theorem absorb_trapV_term {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {tb : TrapBaseData dm r₁}
    {f t : F2Fun (dm + 1)} (hfA : f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms))
    (ht : t ∈ trapV qms tb) :
    (f + t ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) ∧
    (f + t ∈ trapV qms tb → f ∈ trapV qms tb) := by
  refine ⟨Submodule.add_mem _ hfA (trapV_le_ambient qms tb ht), fun h => ?_⟩
  have heq : f = (f + t) + t := by rw [add_assoc, f2fun_add_self t, add_zero]
  rw [heq]; exact Submodule.add_mem _ h ht

/-- Helper: `Q(q)` for `q = basisMask qstarB u` is in `trapV` when `Q* ⊆ Q_trap`. -/
private theorem quadFun_qstar_mem_trapV {dm r₁ : ℕ} {qms : Fin r₁ → ℕ}
    {case1 : Case1Cert (dm + 1) r₁ qms} {tb : TrapBaseData dm r₁}
    (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    (u : ℕ) :
    quadFunOfMask (dm + 1) (qCombMask qms
      (basisMask (fun j : Fin case1.qstarBasis.length => (case1.qstarBasis[j]).1) u)) ∈ trapV qms tb := by
  apply certVstar_le_trapV htb
  unfold basisMask
  have hf : ∀ (l : List (Fin case1.qstarBasis.length)) (init : ℕ),
      quadFunOfMask (dm + 1) (qCombMask qms init) ∈ certVstar case1 →
      quadFunOfMask (dm + 1) (qCombMask qms (l.foldl (fun acc j =>
        if u.testBit j.val then acc ^^^ (case1.qstarBasis[j]).1 else acc) init)) ∈ certVstar case1 := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons j js ih =>
        intro init hi; rw [List.foldl_cons]; apply ih
        cases u.testBit j.val
        · exact hi
        · simp only [↓reduceIte, qCombMask_xor, quadFunOfMask_xor]
          have hfac := List.all_eq_true.mp case1.hQstarFac case1.qstarBasis[j] (List.getElem_mem _)
          simp only [Bool.and_eq_true, decide_eq_true_iff] at hfac
          exact Submodule.add_mem _ hi
            (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(case1.qstarBasis[j]).1, hfac.1.1⟩, hfac.2, rfl⟩))
  exact hf _ 0 (by rw [qCombMask_zero, quadFunOfMask_zero]; exact Submodule.zero_mem _)

/-- Helper: `altMat (Q(mf) + r0) = altMat (L_a * X_a + L_b * X_b)` from pair ANF equality! -/
private theorem altMat_add_r0_eq_two_wedges {d : ℕ} {mf_q r0 la xa lb xb : ℕ}
    {P : F2Fun d} (hP : P ∈ polySubspace d 2)
    (hP_eq : altMat P = altMat (quadFunOfMask d mf_q))
    (hpair : ∀ a b : Fin d, a ≠ b →
      anfCoeffAt ({a, b} : Finset (Fin d)) P =
        boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d la xa ^^^ wedgeQMask d lb xb) a b)) :
    altMat (quadFunOfMask d mf_q + quadFunOfMask d r0) =
      altMat (linForm (maskOfNat d la) * linForm (maskOfNat d xa) +
              linForm (maskOfNat d lb) * linForm (maskOfNat d xb)) := by
  have hQ : quadFunOfMask d (r0 ^^^ wedgeQMask d la xa ^^^ wedgeQMask d lb xb) ∈ polySubspace d 2 :=
    quadFunOfMask_mem_polySubspace _ _
  have hPm : altMat P = altMat (quadFunOfMask d (r0 ^^^ wedgeQMask d la xa ^^^ wedgeQMask d lb xb)) := by
    apply altMat_eq_of_anfCoeffAt_pair hP hQ
    intro a b hab; rw [hpair a b hab, anfCoeffAt_pair_quadFunOfMask hab]
  rw [hP_eq] at hPm
  rw [altMat_add, hPm, quadFunOfMask_xor, quadFunOfMask_xor, altMat_add, altMat_add,
      linForm_mul_linForm_eq_quadFunOfMask_add, linForm_mul_linForm_eq_quadFunOfMask_add,
      altMat_add, altMat_add, altMat_add,
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero]
  ext i j; simp only [Matrix.add_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]

/-- Helper: `altMat (Q(mf) + r0) = altMat (L_a * X_a)` (single wedge, `lb = 0`)! -/
private theorem altMat_add_r0_eq_one_wedge {d : ℕ} {mf_q r0 la xa : ℕ}
    {P : F2Fun d} (hP : P ∈ polySubspace d 2)
    (hP_eq : altMat P = altMat (quadFunOfMask d mf_q))
    (hpair : ∀ a b : Fin d, a ≠ b →
      anfCoeffAt ({a, b} : Finset (Fin d)) P =
        boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d la xa) a b)) :
    altMat (quadFunOfMask d mf_q + quadFunOfMask d r0) =
      altMat (linForm (maskOfNat d la) * linForm (maskOfNat d xa) +
              linForm (maskOfNat d 0) * linForm (maskOfNat d 0)) := by
  have hw0 : wedgeQMask d 0 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
    by_cases ht : t < d * (d - 1) / 2
    · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
      rw [testBit_wedgeQMask hij j.isLt]; simp
    · unfold wedgeQMask
      have h0 : ∀ (l : List ℕ) (init : ℕ), init = 0 →
          l.foldl (fun acc i => (List.range (d - (i + 1))).foldl (fun acc2 off =>
            let j := i + 1 + off
            if xor ((0 : ℕ).testBit i && (0 : ℕ).testBit j) ((0 : ℕ).testBit j && (0 : ℕ).testBit i) then
              acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc) init = 0 := by
        intro l; induction l with
        | nil => intro _ hi; exact hi
        | cons i is ih =>
            intro init hi; rw [List.foldl_cons]; apply ih
            have hj : ∀ (lj : List ℕ) (acc : ℕ), acc = 0 →
                lj.foldl (fun acc2 off =>
                  let j := i + 1 + off
                  if xor ((0 : ℕ).testBit i && (0 : ℕ).testBit j) ((0 : ℕ).testBit j && (0 : ℕ).testBit i) then
                    acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc = 0 := by
              intro lj; induction lj with
              | nil => intro _ h; exact h
              | cons off _ ihj =>
                  intro acc h; rw [List.foldl_cons]; dsimp only
                  have hf0 : xor ((0 : ℕ).testBit i && (0 : ℕ).testBit (i + 1 + off)) ((0 : ℕ).testBit (i + 1 + off) && (0 : ℕ).testBit i) = false := by simp
                  rw [hf0]; exact ihj acc h
            exact hj _ init hi
      rw [h0 _ 0 rfl]; simp
  exact altMat_add_r0_eq_two_wedges hP hP_eq (fun a b hab => by rw [hpair a b hab, hw0, Nat.xor_zero])

/-- Helper: `deg2` mask XOR reassociation for `linForm u * linForm v`. -/
private theorem quadBit_wedge_xor_comm (d u v w : ℕ) (a b : Fin d) :
    quadBit d (wedgeQMask d u v ^^^ wedgeQMask d u w) a b = quadBit d (wedgeQMask d u (v ^^^ w)) a b := by
  rw [quadBit_xor, quadBit_wedgeQMask, quadBit_wedgeQMask, quadBit_wedgeQMask]
  by_cases hab : a = b
  · simp [hab]
  · simp only [Nat.testBit_xor]
    cases u.testBit a.val <;> cases u.testBit b.val <;> cases v.testBit a.val <;>
      cases v.testBit b.val <;> cases w.testBit a.val <;> cases w.testBit b.val <;> rfl

private theorem quadBit_wedge_symm (d u v : ℕ) (a b : Fin d) :
    quadBit d (wedgeQMask d u v) a b = quadBit d (wedgeQMask d v u) a b := by
  rw [quadBit_wedgeQMask, quadBit_wedgeQMask]
  by_cases hab : a = b
  · simp [hab]
  · simp only [Bool.and_comm, Bool.xor_comm]

/-- Helper: `deg2QLinMask` XOR in `w` on `quadBit`. -/
private theorem quadBit_deg2QLin_xor (d q w₁ w₂ : ℕ) (a b : Fin d) :
    quadBit d (deg2QLinMask d q w₁ ^^^ deg2QLinMask d q w₂) a b =
      quadBit d (deg2QLinMask d q (w₁ ^^^ w₂)) a b := by
  rw [quadBit_xor, quadBit_deg2QLinMask, quadBit_deg2QLinMask, quadBit_deg2QLinMask]
  simp only [Nat.testBit_xor]
  cases quadBit d q a b <;> cases w₁.testBit a.val <;> cases w₁.testBit b.val <;>
    cases w₂.testBit a.val <;> cases w₂.testBit b.val <;> rfl

/-! ### Section 5a: Cubic Profile Certificate (`CubicProfData`) & Soundness -/

structure CubicProfData (dm : ℕ) where
  hypWits : List (ℕ × HypCubicWit dm)
  b1SameRref : RrefWit ℕ
  /-- Zipped with `(List.range ((1 <<< tb.kB) - 1)).filter (fun off => basisMask tb.qtBasis (off + 1) != q2)`. -/
  b1DiffWits : List (RrefWit ℕ × List ℕ)
  /-- Zipped with `tb.d4zPlanes`. -/
  b2Wits : List (RrefWit ℕ × List ℕ)

def checkCubicProf {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁)
    (q2 : ℕ) (prof : CubicProfData dm) : Bool :=
  withTrapBase tb fun kB qtBasis qtChecks _ _ _ _ _ _ _ d4zPlanes tPool noneUs _ =>
  forceNat q2 fun q2 =>
  let d := dm + 1
  forceNatList (basisPackedMats d qms) fun bmats =>
  forceNatList (starMasks d) fun stars =>
  forceNat (qCombMask qms q2) fun q2m =>
  forceNat (packMatComb bmats q2) fun M2 =>
  let needOutMs :=
    (match prof.b1SameRref with | .solved _ _ (_ :: _) _ => true | _ => false) ||
    d4zPlanes.any (fun ⟨i3, i4⟩ =>
      let q3 := basisMask qtBasis i3; let q4 := basisMask qtBasis i4
      q2 == q3 || q2 == q4 || q2 == (q3 ^^^ q4))
  forceNatList (if needOutMs then outMfsPacked bmats qtChecks else []) fun outMs =>
  -- 1. Type-F rank-2 hyperplane witnesses (O(|noneUs|), 0ms when noneUs = []!)
  checkHypList qtBasis noneUs (checkHypCubicWit qms q2m M2) prof.hypWits &&
  -- 2. Branch 1-same (`q4 = q2`): `deg3(q2 * m) = 0`, ZERO per-(m, mf) witnesses!
  checkRrefWitFast d (deg3Row1Packed M2) (fun _ => false) (tripleValidNat d) prof.b1SameRref &&
  (match prof.b1SameRref with
   | .inconsistent _ => true
   | .solved _ part ker _ =>
       (part == 0) &&
       ker.all (checkDeg3ZeroPacked d M2) &&
       forAllAff (fun m =>
         if m == 0 then true
         else
           forceNat (packMatOfMaskFast d (deg2QLinPacked stars q2m m)) fun r0M =>
           outMs.all (fun mfM => checkB1SamePacked d m r0M mfM)) ker 0) &&
  -- Precompute O(1)-lookup `deg3ZeroSpan` (`≤ 4` vectors!) for `b1Diff` & `b2_out`!
  forceNatList (match prof.b1SameRref with
    | .solved _ _ ker _ => collectAff ker
    | .inconsistent _ => [0]) fun deg3ZeroSpan =>
  -- 3. Branch 1-diff (`q4 ≠ q2`): packed RREF + pre-resolved `tPool`!
  let b1Targets := (List.range ((1 <<< kB) - 1)).filter (fun off => basisMask qtBasis (off + 1) != q2)
  (prof.b1DiffWits.length == b1Targets.length) &&
  (b1Targets.zip prof.b1DiffWits).all (fun ⟨off, rref, tIdxs⟩ =>
    forceNat (basisMask qtBasis (off + 1)) fun q4 =>
    forceNat (qCombMask qms q4) fun q4m =>
    forceNat (packMatComb bmats q4) fun M4 =>
    checkRrefWitFast (2 * d) (deg3Row2Packed d M2 M4) (fun _ => false) (tripleValidNat d) rref &&
    match rref with
    | .inconsistent _ => true
    | .solved _ part ker _ =>
        forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
        forAllAff (fun sol =>
          forceNat (blockMask d sol 0) fun l1 =>
          deg3ZeroSpan.contains l1 ||
          (forceNat (blockMask d sol 1) fun l3 =>
           forceNat (deg2QLinPacked stars q2m l1 ^^^ deg2QLinPacked stars q4m l3) fun r0 =>
           checkLocalTList tEs l1 l3 r0)) ker part) &&
  -- 4. Branch 2 (`(i3, i4) ∈ d4zPlanes`): B2-in (packed Pfaffian) or B2-out (RREF + pre-resolved `tPool`)!
  (prof.b2Wits.length == d4zPlanes.length) &&
  (d4zPlanes.zip prof.b2Wits).all (fun ⟨⟨i3, i4⟩, rref, tIdxs⟩ =>
    forceNat (basisMask qtBasis i3) fun q3 =>
    forceNat (basisMask qtBasis i4) fun q4 =>
    if q2 == q3 || q2 == q4 || q2 == (q3 ^^^ q4) then
      forceNat (if q2 == q3 then q4 else q3) fun q_oth =>
      forceNat (qCombMask qms q_oth) fun qothm =>
      forceNat (packMatComb bmats q_oth) fun Moth =>
      (q2 != q_oth) &&
      checkRrefWitFast (2 * d) (deg3Row2Packed d M2 Moth) (deg3QQBitPacked M2 Moth) (tripleValidNat d) rref &&
      match rref with
      | .inconsistent _ => true
      | .solved _ part ker _ =>
          forceNat (q2m &&& qothm) fun d2r =>
          forAllAff (fun sol =>
            forceNat (blockMask d sol 0) fun mv =>
            forceNat (blockMask d sol 1) fun l3 =>
            forceNat (d2r ^^^ deg2QLinPacked stars q2m mv ^^^ deg2QLinPacked stars qothm l3 ^^^ wedgeQMaskFast d l3 mv) fun r0 =>
            forceNat (packMatOfMaskFast d r0) fun r0M =>
            outMs.all (fun mfM => checkB23InPacked d M2 r0M mfM)) ker part
    else
      forceNat (qCombMask qms q3) fun q3m =>
      forceNat (qCombMask qms q4) fun q4m =>
      forceNat (packMatComb bmats q3) fun M3 =>
      forceNat (packMatComb bmats q4) fun M4 =>
      checkRrefWitFast (3 * d) (deg3Row3Packed d M2 M4 M3) (deg3QQBitPacked M3 M4) (tripleValidNat d) rref &&
      match rref with
      | .inconsistent _ => true
      | .solved _ part ker _ =>
          forceNat (q3m &&& q4m) fun d234 =>
          forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
          forAllAff (fun sol =>
            forceNat (blockMask d sol 0) fun l1 =>
            deg3ZeroSpan.contains l1 ||
            (forceNat (blockMask d sol 1) fun l3 =>
             forceNat (blockMask d sol 2) fun l4 =>
             forceNat (d234 ^^^ deg2QLinPacked stars q2m l1 ^^^ deg2QLinPacked stars q4m l3 ^^^
               deg2QLinPacked stars q3m l4 ^^^ wedgeQMaskFast d l3 l4) fun r0 =>
             checkLocalTList tEs l1 0 r0)) ker part)

/-- Soundness of `checkCubicProf`: produces BOTH Type-F and Type-L closure into `trapV qms tb`! -/
theorem cubicProf_sound {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    {q2 l1 l2 : ℕ} {c1 c2 : ZMod 2}
    (hq2_mem : quadFunOfMask (dm + 1) (qCombMask qms q2) ∈ trapV qms tb)
    (hl1_lt : l1 < 2 ^ (dm + 1)) (_hl2_lt : l2 < 2 ^ (dm + 1))
    (hdeg3_ne : ∃ a b c : Fin (dm + 1), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      deg3QLinBit (dm + 1) (qCombMask qms q2) l1 a b c = true)
    {prof : CubicProfData dm} (hchk : checkCubicProf qms tb q2 prof = true) :
    let g := (linForm (maskOfNat (dm + 1) l1) + constFun c1) *
             (quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2)
    (g ∉ polySubspace (dm + 1) 2) ∧
    (∀ x₀ y₀ f : F2Fun (dm + 1), x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) → (x₀ + g) * y₀ = f → f ∈ trapV qms tb) ∧
    (∀ x₀ y₀ f : F2Fun (dm + 1), x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) → g + x₀ * y₀ = f → f ∈ trapV qms tb) := by
  have hok := checkTrapBase_ok htb
  have hd16 : dm + 1 ≤ 16 := by have := hok.hd11; omega
  have hVstar_le_top : rk2Closure (ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) ≤ trapV qms tb := by
    rw [rk2Closure_eq_certVstar case1]; exact certVstar_le_trapV htb
  unfold checkCubicProf at hchk; dsimp only at hchk
  simp only [withTrapBase_eq, forceNat_eq, forceNatList_eq, forceTList_eq] at hchk
  simp only [packMatComb_eq hd16 qms, Bool.and_eq_true, beq_iff_eq] at hchk
  set d := dm + 1
  set q2m := qCombMask qms q2
  set g := (linForm (maskOfNat d l1) + constFun c1) *
           (quadFunOfMask d q2m + linForm (maskOfNat d l2) + constFun c2)
  have hg_not_p2 : g ∉ polySubspace d 2 := by
    intro hp2
    rcases hdeg3_ne with ⟨a, b, c, hab, hac, hbc, htrue⟩
    have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp2
    have hrew : g = linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
        (constFun c1 * quadFunOfMask d q2m + constFun c2 * linForm (maskOfNat d l1) +
         constFun c1 * linForm (maskOfNat d l2) + constFun c1 * constFun c2) := by simp only [g]; ring
    have hrem_p2 : constFun c1 * quadFunOfMask d q2m + constFun c2 * linForm (maskOfNat d l1) +
        constFun c1 * linForm (maskOfNat d l2) + constFun c1 * constFun c2 ∈ polySubspace d 2 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (quadFunOfMask_mem_polySubspace _ _))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (constFun_mem_polySubspace _))
    rw [hrew, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace hcard hrem_p2, add_zero,
        (cubic_prod_anf q2m l1 l2).2.1 a b c hab hac hbc, htrue] at h0
    exact absurd h0 (by decide)
  have hg_notA : g ∉ ambientSubspace (quadMapOfMasks (d := d) qms) :=
    fun hA => hg_not_p2 (ambientSubspace_quadMapOfMasks_le_polySubspace qms hA)
  rcases hchk with ⟨⟨⟨hhyp_ok, hb1s_rref⟩, hb1s_body⟩, ⟨⟨hb1d_len, hb1d_all⟩, hb2_len⟩, hb2_all⟩
  -- Every `v ∈ deg3ZeroSpan` satisfies `deg3(q2m, v) = 0`, contradicting `hdeg3_ne`!
  have hspan_zero : ∀ v ∈ (match prof.b1SameRref with | .solved _ _ ker _ => collectAff ker | .inconsistent _ => [0]),
      ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c → deg3QLinBit d q2m v a b c = false := by
    cases hb : prof.b1SameRref with
    | inconsistent _ =>
        intro v hv a b c _ _ _; simp only [List.mem_singleton] at hv; subst hv
        exact deg3QLinBit_zero_lin d q2m a b c
    | solved _ part ker _ =>
        rw [hb] at hb1s_body; simp only [Bool.and_eq_true] at hb1s_body
        intro v hv a b c hab hac hbc
        exact deg3QLinBit_of_mem_collectAff hd16 hb1s_body.1.2 hv hab hac hbc
  refine ⟨hg_not_p2, ?_, ?_⟩
  · -- Type-F:
    intro x₀ y₀ f hx₀ hy₀ hfA hprod
    refine typeF_dispatch_trap htb hg_notA hx₀ hy₀ hfA hprod (fun u hu_pos hu_lt hnone aff_y haff_y hy₀_eq _ hfy hnot_rk2 => ?_)
    have hoff_lt : u - 1 < (1 <<< tb.kB) - 1 := by rw [Nat.one_shiftLeft]; omega
    have hmem_u : u ∈ tb.noneUs := by
      have htf := hok.htfDeg4 (u - 1) hoff_lt
      rw [hnone, show u - 1 + 1 = u by omega] at htf; exact htf
    have h1 := List.all_eq_true.mp hhyp_ok u hmem_u
    cases hfind : prof.hypWits.find? (fun p => p.1 == u) with
    | none => rw [hfind] at h1; simp at h1
    | some pw =>
        rw [hfind] at h1; dsimp only at h1
        exact hypCubicWit_sound hd16 h1 hl1_lt hdeg3_ne
          (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hx₀))
          (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hy₀))
          (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)
          haff_y hy₀_eq hnot_rk2 hfy hprod
  · -- Type-L (`g + x₀ * y₀ = f`):
    intro x₀ y₀ f hx₀ hy₀ hfA hL
    have hxy_not_p2 : x₀ * y₀ ∉ polySubspace d 2 := by
      intro hp2; apply hg_not_p2
      have hgeq : g = f + x₀ * y₀ := by
        funext z; have hz := congrFun hL z; simp only [Pi.add_apply] at hz ⊢
        calc g z = (g z + (x₀ * y₀) z) + (x₀ * y₀) z := by rw [add_assoc, z2_add_self, add_zero]
          _ = f z + (x₀ * y₀) z := by rw [hz]
      rw [hgeq]; exact Submodule.add_mem _ (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA) hp2
    obtain ⟨ux, hux, aff_x, haff_x, rfl⟩ := trapV_decomp qms tb hx₀
    obtain ⟨uy, huy, aff_y, haff_y, rfl⟩ := trapV_decomp qms tb hy₀
    rcases prod_mem_decomp hux huy haff_x haff_y hxy_not_p2 with
      ⟨u4, hu4_pos, hu4_lt, l3, l4, hl3_lt, hl4_lt, c3, c4, hxy_eq, hdeg3_4⟩ |
      ⟨i3, i4, hi3_pos, h34, h45, hi3_lt, hi4_lt, l3, l4, hl3_lt, hl4_lt, c3, c4, hxy_eq⟩
    · -- Branch 1 (`h` is cubic `u4`):
      set q4 := basisMask tb.qtBasis u4
      set q4m := qCombMask qms q4
      set t_abs := c1 • quadFunOfMask d q2m + c3 • quadFunOfMask d q4m
      have ht_mem : t_abs ∈ trapV qms tb :=
        Submodule.add_mem _ (Submodule.smul_mem _ c1 hq2_mem)
          (Submodule.smul_mem _ c3 (quadFunOfMask_basisMask_mem_trapV qms tb u4))
      obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
      apply hret
      obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
      set P := linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
               linForm (maskOfNat d l3) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
      have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
        have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
            aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                     c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
          funext z
          have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
          simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
          rw [h2] at h1
          have h2z : (2 : ZMod 2) = 0 := rfl
          calc (linForm (maskOfNat d l1) z * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                linForm (maskOfNat d l3) z * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
               quadFunOfMask d (qCombMask qms (natOfMask mf)) z
              = (g z + ((linForm (maskOfNat d l3) z + c3) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4))) +
                (c1 * quadFunOfMask d q2m z + c3 * quadFunOfMask d q4m z) +
                quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                 c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by
                  simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
            _ = (f z + (c1 * quadFunOfMask d q2m z + c3 * quadFunOfMask d q4m z)) +
                quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
            _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
            _ = aff_f z + _ := by ring_nf; simp [h2z]
        rw [hrew]
        refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
      have hP_p2 : P ∈ polySubspace d 2 := by
        have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
          rw [add_assoc, f2fun_add_self, add_zero]
        rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
      have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
        have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
        rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
      have hdeg3_eq : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
          xor (deg3QLinBit d q2m l1 a b c) (deg3QLinBit d q4m l3 a b c) = false := by
        intro a b c hab hac hbc
        have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
          simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
            Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
        have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
        rw [show P = _ + _ from rfl, map_add,
            (cubic_prod_anf q2m l1 l2).2.1 a b c hab hac hbc,
            (cubic_prod_anf q4m l3 l4).2.1 a b c hab hac hbc, ← boolToZ2_xor] at h0
        exact boolToZ2_inj h0
      rw [hf'_eq]
      by_cases hqeq : q4 = q2
      · -- Branch 1-same (`q4 = q2`):
        have hq4m_eq : q4m = q2m := congrArg (qCombMask qms) hqeq
        set mv := l1 ^^^ l3
        have hmv_lt : mv < 2 ^ d := Nat.xor_lt_two_pow hl1_lt hl3_lt
        by_cases hmv0 : mv = 0
        · have hl13 : l1 = l3 := by
            apply Nat.eq_of_testBit_eq; intro k
            have hk := congrArg (fun x => x.testBit k) hmv0
            simp only [mv, Nat.testBit_xor, Nat.zero_testBit] at hk
            have hdec : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
            exact hdec _ _ hk
          have hpair0 : ∀ a b : Fin d, a ≠ b →
              anfCoeffAt ({a, b} : Finset (Fin d)) P =
                boolToZ2 (quadBit d (wedgeQMask d l1 (l2 ^^^ l4)) a b) := by
            intro a b hab
            rw [show P = _ + _ from rfl, map_add,
                (cubic_prod_anf q2m l1 l2).2.2 a b hab,
                (cubic_prod_anf q4m l3 l4).2.2 a b hab, hq4m_eq, ← hl13, ← boolToZ2_xor,
                ← quadBit_xor, ← quadBit_wedge_xor_comm]
            congr 1; simp only [quadBit_xor]
            cases quadBit d (deg2QLinMask d q2m l1) a b <;>
              cases quadBit d (wedgeQMask d l1 l2) a b <;>
              cases quadBit d (wedgeQMask d l1 l4) a b <;> rfl
          have halt_rk2 : altMat (quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) =
              altMat (linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4))) := by
            rw [altMat_add, altMat_eq_zero_of_affine haff_f, add_zero, ← hP_alt]
            have hQ := quadFunOfMask_mem_polySubspace d (wedgeQMask d l1 (l2 ^^^ l4))
            conv_rhs => rw [linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
                altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero]
            exact altMat_eq_of_anfCoeffAt_pair hP_p2 hQ (fun a b hab => by rw [hpair0 a b hab, anfCoeffAt_pair_quadFunOfMask hab])
          have hdiff_aff : (quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) +
              linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4)) ∈ affineSubspace d := by
            apply mem_affineSubspace_of_altMat_eq_zero
            · exact Submodule.add_mem _
                (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) haff_f))
                (mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
                  (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _)))
            · rw [altMat_add, halt_rk2]; ext i j; simp [z2_add_self]
          have hprod_A : linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4)) ∈
              ambientSubspace (quadMapOfMasks (d := d) qms) := by
            have heq : linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4)) =
                (quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) +
                ((quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) +
                  linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4))) := by
              rw [← add_assoc, f2fun_add_self, zero_add]
            rw [heq]; exact Submodule.add_mem _ (hf'_eq ▸ hf'A) (Submodule.mem_sup_left hdiff_aff)
          have hprod_rk2 : linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4)) ∈
              rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)) :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨hprod_A, _, _, linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, rfl⟩)
          have hf'_rk2 : quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f ∈
              rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)) := by
            have heq : quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f =
                linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4)) +
                ((quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) +
                  linForm (maskOfNat d l1) * linForm (maskOfNat d (l2 ^^^ l4))) := by
              rw [add_comm (linForm _ * _), add_assoc, f2fun_add_self, add_zero]
            rw [heq]; exact Submodule.add_mem _ hprod_rk2 (Submodule.mem_sup_left hdiff_aff)
          exact hVstar_le_top hf'_rk2
        · -- `mv ≠ 0`: certified by `b1SameRref` + `checkB1SamePacked`!
          have hsol : ∀ t : ℕ, tripleValidNat d t = true →
              (∑ k : Fin d, boolToZ2 ((deg3Row1Packed (packMatOfMask d q2m) t).testBit k.val) * maskOfNat d mv k) =
              boolToZ2 false := by
            intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
            have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
            have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
            have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
            rw [deg3Row1Packed_eq hd16 ha hb hc]
            have := sum_deg3QLinRowFast (q := q2m) (l := mv) hab hac hbc
            have hd := hdeg3_eq ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc
            rw [hq4m_eq, ← deg3QLinBit_xor_lin] at hd
            simpa [deg3Row1, maskOfNat, mv, hd] using this
          generalize hrw : prof.b1SameRref = rw0 at hb1s_rref hb1s_body
          cases rw0 with
          | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat d mv) hsol _ hb1s_rref)
          | solved fv part ker pivs =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hb1s_body
              rcases rrefWitFast_sound _ _ _ (maskOfNat d mv) hsol _ hb1s_rref with ⟨c, hnat⟩
              rw [natOfMask_maskOfNat hmv_lt, hb1s_body.1.1, Nat.zero_xor] at hnat
              have hker_ne : ∃ a tl, ker = a :: tl := by
                cases ker with
                | nil =>
                    have h0 : listXorComb [] c.val = 0 := rfl
                    rw [h0] at hnat; exact absurd hnat hmv0
                | cons a tl => exact ⟨a, tl, rfl⟩
              rcases hker_ne with ⟨ka, ktl, hker_eq⟩
              have hneed : ((match RrefWit.solved fv part ker pivs with | .solved _ _ (_ :: _) _ => true | _ => false) ||
                  tb.d4zPlanes.any (fun x =>
                    q2 == basisMask tb.qtBasis x.1 || q2 == basisMask tb.qtBasis x.2 ||
                      q2 == (basisMask tb.qtBasis x.1 ^^^ basisMask tb.qtBasis x.2))) = true := by
                rw [hker_eq]; rfl
              by_contra hf'_not
              have hout : inDualKernel r₁ tb.qtChecks (natOfMask mf) = false := by
                cases hk : inDualKernel r₁ tb.qtChecks (natOfMask mf)
                · rfl
                · exact absurd (mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hk haff_f) hf'_not
              have hc_all := forAllAff_sound hb1s_body.2 c.val
              rw [Nat.zero_xor, ← hnat] at hc_all
              simp only [hmv0, ↓reduceIte, packMatOfMaskFast_eq hd16,
                deg2QLinPacked_eq_deg2QLinMask] at hc_all
              erw [ite_eq_left hneed] at hc_all
              have hmf_ok := List.all_eq_true.mp hc_all _
                (mem_outMfsPacked hd16 hok.hr64 qms tb.qtChecks hok.hchkLt (natOfMask_lt mf) hout)
              have hpair : ∀ a b : Fin d, a ≠ b →
                  anfCoeffAt ({a, b} : Finset (Fin d)) P =
                    boolToZ2 (quadBit d (deg2QLinMask d q2m mv ^^^ wedgeQMask d l1 (l2 ^^^ l4) ^^^ wedgeQMask d mv l4) a b) := by
                intro a b hab
                rw [show P = _ + _ from rfl, map_add,
                    (cubic_prod_anf q2m l1 l2).2.2 a b hab,
                    (cubic_prod_anf q4m l3 l4).2.2 a b hab, hq4m_eq, ← boolToZ2_xor, ← quadBit_xor]
                congr 1
                have h1 : quadBit d (deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q2m l3) a b =
                    quadBit d (deg2QLinMask d q2m mv) a b := quadBit_deg2QLin_xor d q2m l1 l3 a b
                have h2 : quadBit d (wedgeQMask d l1 l2 ^^^ wedgeQMask d l3 l4) a b =
                    quadBit d (wedgeQMask d l1 (l2 ^^^ l4) ^^^ wedgeQMask d mv l4) a b := by
                  rw [quadBit_xor, quadBit_xor, quadBit_wedgeQMask, quadBit_wedgeQMask,
                      quadBit_wedgeQMask, quadBit_wedgeQMask]
                  simp only [mv, Nat.testBit_xor]
                  have hx : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool,
                      xor (xor (a1 && b2) (b1 && a2)) (xor (a3 && b4) (b3 && a4)) =
                      xor (xor (a1 && (b2 ^^ b4)) (b1 && (a2 ^^ a4))) (xor ((a1 ^^ a3) && b4) ((b1 ^^ b3) && a4)) := by decide
                  exact hx _ _ _ _ _ _ _ _
                simp only [quadBit_xor] at h1 h2 ⊢
                have hre : ∀ x1 x2 x3 x4 y1 y2 : Bool, xor x2 x4 = xor y1 y2 →
                    xor (xor x1 x2) (xor x3 x4) = xor (xor (xor x1 x3) y1) y2 := by decide
                rw [← h1]; exact hre _ _ _ _ _ _ h2
              have halt := altMat_add_r0_eq_two_wedges hP_p2 hP_alt hpair
              rw [← quadFunOfMask_xor, Nat.xor_comm (qCombMask qms (natOfMask mf))] at halt
              exact checkB1SamePacked_sound hd16 hmf_ok halt
      · -- Branch 1-diff (`q4 ≠ q2`):
        have hoff_mem : u4 - 1 ∈ (List.range ((1 <<< tb.kB) - 1)).filter (fun off => basisMask tb.qtBasis (off + 1) != q2) := by
          rw [List.mem_filter, List.mem_range, Nat.one_shiftLeft]
          exact ⟨by omega, by rw [show u4 - 1 + 1 = u4 by omega]; exact bne_iff_ne.mpr hqeq⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hoff_mem
        set b1Targets := (List.range ((1 <<< tb.kB) - 1)).filter (fun off => basisMask tb.qtBasis (off + 1) != q2)
        have hzm : (b1Targets[idx], prof.b1DiffWits[idx]'(hb1d_len.symm ▸ hidx_lt)) ∈ b1Targets.zip prof.b1DiffWits := by
          rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt, hb1d_len], by simp⟩
        have hent := List.all_eq_true.mp hb1d_all _ hzm
        rcases heq_e : prof.b1DiffWits[idx]'(hb1d_len.symm ▸ hidx_lt) with ⟨rref, tIdxs⟩
        rw [hidx_eq, heq_e, show u4 - 1 + 1 = u4 by omega] at hent
        dsimp only at hent
        rw [Bool.and_eq_true] at hent
        have hsol : ∀ t : ℕ, tripleValidNat d t = true →
            (∑ j : Fin (2 * d), boolToZ2 ((deg3Row2Packed d (packMatOfMask d q2m) (packMatOfMask d q4m) t).testBit j.val) *
              maskOfNat (2 * d) (pack2 d l1 l3) j) = boolToZ2 false := by
          intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
          have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
          have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
          have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
          have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
          rw [deg3Row2Packed_eq hd16 ha hb hc, sum_deg3Row2 hl1_lt ht', hdeg3_eq ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc]
        generalize hrw : rref = rw0 at hent
        cases rw0 with
        | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d l1 l3)) hsol _ hent.1)
        | solved fv part ker pivs =>
            rcases rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d l1 l3)) hsol _ hent.1 with ⟨c, hnat⟩
            rw [natOfMask_maskOfNat (pack2_lt hl1_lt hl3_lt)] at hnat
            have hc_ok := forAllAff_sound hent.2 c.val
            rw [← hnat, (blockMask_pack2 hl1_lt hl3_lt).1, (blockMask_pack2 hl1_lt hl3_lt).2, Bool.or_eq_true] at hc_ok
            rcases hc_ok with hz | hpool
            · rcases hdeg3_ne with ⟨a, b, c', hab, hac, hbc, htrue⟩
              rw [hspan_zero l1 (List.contains_iff_mem.mp hz) a b c' hab hac hbc] at htrue; exact absurd htrue (by decide)
            · rw [deg2QLinPacked_eq_deg2QLinMask, deg2QLinPacked_eq_deg2QLinMask] at hpool
              have hpair : ∀ a b : Fin d, a ≠ b →
                  anfCoeffAt ({a, b} : Finset (Fin d)) P =
                    boolToZ2 (quadBit d ((deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q4m l3) ^^^
                      wedgeQMask d l1 l2 ^^^ wedgeQMask d l3 l4) a b) := by
                intro a b hab
                rw [show P = _ + _ from rfl, map_add,
                    (cubic_prod_anf q2m l1 l2).2.2 a b hab,
                    (cubic_prod_anf q4m l3 l4).2.2 a b hab, ← boolToZ2_xor, ← quadBit_xor]
                congr 1; simp only [quadBit_xor]
                cases quadBit d (deg2QLinMask d q2m l1) a b <;> cases quadBit d (wedgeQMask d l1 l2) a b <;>
                  cases quadBit d (deg2QLinMask d q4m l3) a b <;> cases quadBit d (wedgeQMask d l3 l4) a b <;> rfl
              have hker := localTPoolFast_sound htb (checkLocalTList_implies hpool) (altMat_add_r0_eq_two_wedges hP_p2 hP_alt hpair)
              exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f
    · -- Branch 2 (`h` is 2-plane `(i3, i4)`): prove `sig4Packed = 0` ⇒ `(i3, i4) ∈ tb.d4zPlanes`!
      set q3 := basisMask tb.qtBasis i3
      set q4 := basisMask tb.qtBasis i4
      set q3m := qCombMask qms q3
      set q4m := qCombMask qms q4
      have hg_p3 : g ∈ polySubspace d 3 :=
        mul_polySubspace_le (by omega)
          (affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _ (linForm_mem_affineSubspace _)
            (by rw [show constFun c1 = c1 • (1 : F2Fun d) by funext x; simp [constFun]]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace _))))
          (Submodule.add_mem _ (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _)
            (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))
            (polySubspace_mono (by omega) (constFun_mem_polySubspace _)))
      have hxy_p3 : (quadFunOfMask d q3m + linForm (maskOfNat d l3) + constFun c3) *
          (quadFunOfMask d q4m + linForm (maskOfNat d l4) + constFun c4) ∈ polySubspace d 3 := by
        rw [← hxy_eq]
        have hrew : (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
            (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y) = f + g := by
          funext z; have hz := congrFun hL z; simp only [Pi.add_apply] at hz ⊢
          calc ((quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y)) z
              = g z + (g z + ((quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y)) z) := by
                  rw [← add_assoc, z2_add_self, zero_add]
            _ = g z + f z := by rw [hz]
            _ = f z + g z := add_comm _ _
        rw [hrew]; exact Submodule.add_mem _ (polySubspace_mono (by omega) (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)) hg_p3
      have hsig4_zero : sig4Packed tb.quadsL (packMatOfMask d q3m) (packMatOfMask d q4m) = 0 :=
        sig4Packed_eq_zero_of_poly3 hd16 hok.hquadsValid hxy_p3
      have hmem_d4z : (i3, i4) ∈ tb.d4zPlanes :=
        checkTrapSig4_sound hd16 hok.hsigTree hok.hd4zLookup hi3_pos h34 h45 hi3_lt hi4_lt hsig4_zero
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_d4z
      have hzm : (tb.d4zPlanes[idx], prof.b2Wits[idx]'(hb2_len.symm ▸ hidx_lt)) ∈ tb.d4zPlanes.zip prof.b2Wits := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt, hb2_len], by simp⟩
      have hent := List.all_eq_true.mp hb2_all _ hzm
      rcases heq_e : prof.b2Wits[idx]'(hb2_len.symm ▸ hidx_lt) with ⟨rref, tIdxs⟩
      rw [hidx_eq, heq_e] at hent; dsimp only at hent
      by_cases hin : (q2 == q3 || q2 == q4 || q2 == (q3 ^^^ q4)) = true
      · -- Branch 2-in (`q2 ∈ {q3, q4, q3 ^^^ q4}`):
        simp only [q3, q4, hin, ↓reduceIte] at hent
        set q_oth := if q2 == q3 then q4 else q3
        set qothm := qCombMask qms q_oth
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hent
        rcases hent with ⟨⟨hq_ne, hrref⟩, hbody⟩
        have h1' : q2 = q3 ∨ q2 = q4 ∨ q2 = q3 ^^^ q4 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hin; tauto
        have h2' : q_oth = q3 ∨ q_oth = q4 ∨ q_oth = q3 ^^^ q4 := by
          simp only [q_oth]; split_ifs <;> simp
        obtain ⟨l3', l4', hl3'_lt, hl4'_lt, c3', c4', hreb⟩ :=
          rebasis_plane_prod (d := d) (qms := qms) h1' h2' (by simpa [q_oth, q3, q4] using hq_ne) (l₁ := l3) (l₂ := l4) (c₁ := c3) (c₂ := c4)
        rw [hreb] at hxy_eq
        have hqoth_mem : quadFunOfMask d qothm ∈ trapV qms tb := by
          simp only [q_oth, qothm]; split_ifs
          · exact quadFunOfMask_basisMask_mem_trapV qms tb i4
          · exact quadFunOfMask_basisMask_mem_trapV qms tb i3
        set t_abs := (c1 + c4') • quadFunOfMask d q2m + c3' • quadFunOfMask d qothm
        have ht_mem : t_abs ∈ trapV qms tb :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ hq2_mem) (Submodule.smul_mem _ _ hqoth_mem)
        obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
        apply hret
        obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
        set P := linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
                 (quadFunOfMask d q2m + linForm (maskOfNat d l3')) * (quadFunOfMask d qothm + linForm (maskOfNat d l4'))
        have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
          have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
              aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                       c4' • linForm (maskOfNat d l3') + c3' • linForm (maskOfNat d l4') + (c3' * c4') • (1 : F2Fun d)) := by
            funext z
            have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
            simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
            rw [h2] at h1
            have h2z : (2 : ZMod 2) = 0 := rfl
            calc (linForm (maskOfNat d l1) z * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                  (quadFunOfMask d q2m z + linForm (maskOfNat d l3') z) * (quadFunOfMask d qothm z + linForm (maskOfNat d l4') z)) +
                 quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                = (g z + (quadFunOfMask d q2m z + linForm (maskOfNat d l3') z + c3') *
                         (quadFunOfMask d qothm z + linForm (maskOfNat d l4') z + c4')) +
                  ((c1 + c4') * quadFunOfMask d q2m z + c3' * quadFunOfMask d qothm z) +
                  quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                  (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                   c4' * linForm (maskOfNat d l3') z + c3' * linForm (maskOfNat d l4') z + c3' * c4') := by
                    simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
              _ = (f z + ((c1 + c4') * quadFunOfMask d q2m z + c3' * quadFunOfMask d qothm z)) +
                  quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
              _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                  quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
              _ = aff_f z + _ := by ring_nf; simp [h2z]
          rw [hrew]
          refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
            (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
            (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
        have hP_p2 : P ∈ polySubspace d 2 := by
          have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
            rw [add_assoc, f2fun_add_self, add_zero]
          rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
        have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
          have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
          rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
        set mv := l1 ^^^ l4'
        have hmv_lt : mv < 2 ^ d := Nat.xor_lt_two_pow hl1_lt hl4'_lt
        have hsol : ∀ t : ℕ, tripleValidNat d t = true →
            (∑ j : Fin (2 * d), boolToZ2 ((deg3Row2Packed d (packMatOfMask d q2m) (packMatOfMask d qothm) t).testBit j.val) *
              maskOfNat (2 * d) (pack2 d mv l3') j) =
            boolToZ2 (deg3QQBitPacked (packMatOfMask d q2m) (packMatOfMask d qothm) t) := by
          intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
          have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
          have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
          have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
          have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
          rw [deg3Row2Packed_eq hd16 ha hb hc, deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row2 hmv_lt ht']
          have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
            simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
              Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
          have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
          rw [show P = _ + _ from rfl, map_add,
              (cubic_prod_anf q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
              (quad_lin_prod_anf q2m qothm l3' l4').2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
          apply congrArg boolToZ2
          have hb0 : xor (deg3QLinBit d q2m l1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)
              (xor (xor (deg3QQBit d q2m qothm ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d qothm l3' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                (deg3QLinBit d q2m l4' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)) = false :=
            boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
          rw [deg3QLinBit_xor_lin]
          have hdec : ∀ a b c d' : Bool, xor a (xor (xor b c) d') = false → xor (xor a d') c = b := by decide
          exact hdec _ _ _ _ hb0
        have hrref' : checkRrefWitFast (2 * d) (deg3Row2Packed d (packMatOfMask d q2m) (packMatOfMask d qothm))
            (deg3QQBitPacked (packMatOfMask d q2m) (packMatOfMask d qothm)) (tripleValidNat d) rref = true := by
          simpa [q_oth, qothm, q3, q4] using hrref
        have hneed : ((match prof.b1SameRref with | .solved _ _ (_ :: _) _ => true | _ => false) ||
            tb.d4zPlanes.any (fun x =>
              q2 == basisMask tb.qtBasis x.1 || q2 == basisMask tb.qtBasis x.2 ||
                q2 == (basisMask tb.qtBasis x.1 ^^^ basisMask tb.qtBasis x.2))) = true := by
          rw [Bool.or_eq_true]; right; exact List.any_eq_true.mpr ⟨(i3, i4), hmem_d4z, hin⟩
        generalize hrw : rref = rw0 at hrref' hbody
        cases rw0 with
        | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d mv l3')) hsol _ hrref')
        | solved fv part ker pivs =>
            rcases rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d mv l3')) hsol _ hrref' with ⟨c, hnat⟩
            rw [natOfMask_maskOfNat (pack2_lt hmv_lt hl3'_lt)] at hnat
            rw [hf'_eq]; by_contra hf'_not
            have hout : inDualKernel r₁ tb.qtChecks (natOfMask mf) = false := by
              cases hk : inDualKernel r₁ tb.qtChecks (natOfMask mf)
              · rfl
              · exact absurd (mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hk haff_f) hf'_not
            have hc_all := forAllAff_sound hbody c.val
            simp only [packMatOfMaskFast_eq hd16, deg2QLinPacked_eq_deg2QLinMask,
              wedgeQMaskFast_eq] at hc_all
            erw [ite_eq_left hneed] at hc_all
            rw [← hnat, (blockMask_pack2 hmv_lt hl3'_lt).1, (blockMask_pack2 hmv_lt hl3'_lt).2] at hc_all
            have hmf_ok := List.all_eq_true.mp hc_all _
              (mem_outMfsPacked hd16 hok.hr64 qms tb.qtChecks hok.hchkLt (natOfMask_lt mf) hout)
            set r0 := (q2m &&& qothm) ^^^ deg2QLinMask d q2m mv ^^^ deg2QLinMask d qothm l3' ^^^ wedgeQMask d l3' mv
            have hpair : ∀ a b : Fin d, a ≠ b →
                anfCoeffAt ({a, b} : Finset (Fin d)) P =
                  boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d l1 (l2 ^^^ l3')) a b) := by
              intro a b hab
              rw [show P = _ + _ from rfl, map_add,
                  (cubic_prod_anf q2m l1 l2).2.2 a b hab,
                  (quad_lin_prod_anf q2m qothm l3' l4').2.2 a b hab, ← boolToZ2_xor, ← quadBit_xor]
              congr 1
              have h1 := quadBit_deg2QLin_xor d q2m l1 l4' a b
              have h2 : quadBit d (wedgeQMask d l1 l2 ^^^ wedgeQMask d l3' l4') a b =
                  quadBit d (wedgeQMask d l3' mv ^^^ wedgeQMask d l1 (l2 ^^^ l3')) a b := by
                rw [quadBit_xor, quadBit_xor, quadBit_wedgeQMask, quadBit_wedgeQMask,
                    quadBit_wedgeQMask, quadBit_wedgeQMask]
                simp only [mv, Nat.testBit_xor]
                have hx : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool,
                    xor (xor (a1 && b2) (b1 && a2)) (xor (a3 && b4) (b3 && a4)) =
                    xor (xor (a3 && (b1 ^^ b4)) (b3 && (a1 ^^ a4))) (xor (a1 && (b2 ^^ b3)) (b1 && (a2 ^^ a3))) := by decide
                exact hx _ _ _ _ _ _ _ _
              simp only [r0, quadBit_xor] at h1 h2 ⊢
              rw [← h1]
              have hre : ∀ q2o d1 d4' do3' w12 w34 y1 y2 : Bool, xor w12 w34 = xor y1 y2 →
                  xor (xor d1 w12) (xor (xor (xor q2o do3') d4') w34) =
                  xor (xor (xor (xor q2o (xor d1 d4')) do3') y1) y2 := by decide
              exact hre _ _ _ _ _ _ _ _ h2
            have halt := altMat_add_r0_eq_one_wedge hP_p2 hP_alt hpair
            have h0z : linForm (maskOfNat d 0) = 0 := by
              have : maskOfNat d 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
              rw [this, linForm_zero]
            rw [h0z, zero_mul, add_zero, ← quadFunOfMask_xor, Nat.xor_comm (qCombMask qms (natOfMask mf))] at halt
            have hmf_ok' : checkB23InPacked d (packMatOfMask d q2m) (packMatOfMask d r0) (packMatOfMask d (qCombMask qms (natOfMask mf))) = true := by
              simpa [r0, q_oth, qothm, q3, q4] using hmf_ok
            exact checkB23InPacked_sound hd16 hmf_ok' hdeg3_ne halt
      · -- Branch 2-out (`q2 ∉ {q3, q4, q3 ^^^ q4}`):
        rw [ite_eq_right hin, Bool.and_eq_true] at hent
        set t_abs := c1 • quadFunOfMask d q2m + c4 • quadFunOfMask d q3m + c3 • quadFunOfMask d q4m
        have ht_mem : t_abs ∈ trapV qms tb :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hq2_mem)
            (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb i3)))
            (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb i4))
        obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
        apply hret
        obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
        set P := linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
                 (quadFunOfMask d q3m + linForm (maskOfNat d l3)) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
        have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
          have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
              aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                       c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
            funext z
            have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
            simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
            rw [h2] at h1
            have h2z : (2 : ZMod 2) = 0 := rfl
            calc (linForm (maskOfNat d l1) z * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                  (quadFunOfMask d q3m z + linForm (maskOfNat d l3) z) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
                 quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                = (g z + (quadFunOfMask d q3m z + linForm (maskOfNat d l3) z + c3) *
                         (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4)) +
                  (c1 * quadFunOfMask d q2m z + c4 * quadFunOfMask d q3m z + c3 * quadFunOfMask d q4m z) +
                  quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                  (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                   c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by
                    simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
              _ = (f z + (c1 * quadFunOfMask d q2m z + c4 * quadFunOfMask d q3m z + c3 * quadFunOfMask d q4m z)) +
                  quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
              _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                  quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
              _ = aff_f z + _ := by ring_nf; simp [h2z]
          rw [hrew]
          refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
            (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
            (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
        have hP_p2 : P ∈ polySubspace d 2 := by
          have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
            rw [add_assoc, f2fun_add_self, add_zero]
          rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
        have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
          have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
          rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
        have hsol : ∀ t : ℕ, tripleValidNat d t = true →
            (∑ j : Fin (3 * d), boolToZ2 ((deg3Row3Packed d (packMatOfMask d q2m) (packMatOfMask d q4m) (packMatOfMask d q3m) t).testBit j.val) *
              maskOfNat (3 * d) (pack3 d l1 l3 l4) j) =
            boolToZ2 (deg3QQBitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) t) := by
          intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
          have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
          have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
          have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
          have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
          rw [deg3Row3Packed_eq hd16 ha hb hc, deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row3 hl1_lt hl3_lt ht']
          have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
            simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
              Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
          have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
          rw [show P = _ + _ from rfl, map_add,
              (cubic_prod_anf q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
              (quad_lin_prod_anf q3m q4m l3 l4).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
          apply congrArg boolToZ2
          have hb0 : xor (deg3QLinBit d q2m l1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)
              (xor (xor (deg3QQBit d q3m q4m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q4m l3 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                (deg3QLinBit d q3m l4 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)) = false :=
            boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
          have hdec : ∀ a b c d' : Bool, xor a (xor (xor b c) d') = false → xor (xor a c) d' = b := by decide
          exact hdec _ _ _ _ hb0
        generalize hrw : rref = rw0 at hent
        cases rw0 with
        | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (3 * d) (pack3 d l1 l3 l4)) hsol _ hent.1)
        | solved fv part ker pivs =>
            rcases rrefWitFast_sound _ _ _ (maskOfNat (3 * d) (pack3 d l1 l3 l4)) hsol _ hent.1 with ⟨c, hnat⟩
            rw [natOfMask_maskOfNat (pack3_lt hl1_lt hl3_lt hl4_lt)] at hnat
            have hc_ok := forAllAff_sound hent.2 c.val
            rw [← hnat, (blockMask_pack3 hl1_lt hl3_lt hl4_lt).1, (blockMask_pack3 hl1_lt hl3_lt hl4_lt).2.1,
                (blockMask_pack3 hl1_lt hl3_lt hl4_lt).2.2, Bool.or_eq_true] at hc_ok
            rcases hc_ok with hz | hpool
            · rcases hdeg3_ne with ⟨a, b, c', hab, hac, hbc, htrue⟩
              rw [hspan_zero l1 (List.contains_iff_mem.mp hz) a b c' hab hac hbc] at htrue; exact absurd htrue (by decide)
            · simp only [deg2QLinPacked_eq_deg2QLinMask, wedgeQMaskFast_eq] at hpool
              set r0 := (q3m &&& q4m) ^^^ deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q4m l3 ^^^ deg2QLinMask d q3m l4 ^^^ wedgeQMask d l3 l4
              have hpair : ∀ a b : Fin d, a ≠ b →
                  anfCoeffAt ({a, b} : Finset (Fin d)) P = boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d l1 l2) a b) := by
                intro a b hab
                rw [show P = _ + _ from rfl, map_add,
                    (cubic_prod_anf q2m l1 l2).2.2 a b hab,
                    (quad_lin_prod_anf q3m q4m l3 l4).2.2 a b hab, ← boolToZ2_xor, ← quadBit_xor]
                congr 1; simp only [r0, quadBit_xor]
                cases quadBit d (q3m &&& q4m) a b <;> cases quadBit d (deg2QLinMask d q2m l1) a b <;>
                  cases quadBit d (deg2QLinMask d q4m l3) a b <;> cases quadBit d (deg2QLinMask d q3m l4) a b <;>
                  cases quadBit d (wedgeQMask d l1 l2) a b <;> cases quadBit d (wedgeQMask d l3 l4) a b <;> rfl
              have hker := localTPoolFast_sound htb (checkLocalTList_implies hpool) (altMat_add_r0_eq_one_wedge hP_p2 hP_alt hpair)
              rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f

/-! ### Section 5b: Tier-3 Fixed-`(q2, l1)` Profile Certificate (`FixedL1ProfData`) & Soundness -/

structure FixedL1ProfData (dm : ℕ) where
  hypWits : List (ℕ × HypFixedL1Wit dm)
  /-- Zipped with `List.range ((1 <<< tb.kB) - 1)` (ALL `u4 ∈ 1..2^kB-1`). -/
  t3B1Wits : List (RrefWit ℕ × List ℕ)
  /-- Zipped with `tb.d4zPlanes`. -/
  t3B2Wits : List (RrefWit ℕ × List ℕ)

def checkFixedL1Prof {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁)
    (q2 l1 : ℕ) (prof : FixedL1ProfData dm) : Bool :=
  withTrapBase tb fun kB qtBasis _ _ _ _ _ _ _ _ d4zPlanes tPool noneUs _ =>
  forceNat q2 fun q2 =>
  forceNat l1 fun l1 =>
  let d := dm + 1
  forceNatList (basisPackedMats d qms) fun bmats =>
  forceNatList (starMasks d) fun stars =>
  forceNat (qCombMask qms q2) fun q2m =>
  forceNat (packMatComb bmats q2) fun M2 =>
  forceNat (deg2QLinPacked stars q2m l1) fun d2u =>
  checkHypList qtBasis noneUs (checkHypFixedL1Wit qms q2m l1) prof.hypWits &&
  (prof.t3B1Wits.length == (1 <<< kB) - 1) &&
  ((List.range ((1 <<< kB) - 1)).zip prof.t3B1Wits).all (fun ⟨off, rref, tIdxs⟩ =>
    forceNat (basisMask qtBasis (off + 1)) fun q4 =>
    forceNat (qCombMask qms q4) fun q4m =>
    forceNat (packMatComb bmats q4) fun M4 =>
    checkRrefWitFast d (deg3Row1Packed M4)
      (fun t => deg3QLinBitPacked M2 l1 (t0 t) (t1 t) (t2 t)) (tripleValidNat d) rref &&
    match rref with
    | .inconsistent _ => true
    | .solved _ part ker _ =>
        forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
        forAllAff (fun l3 =>
          forceNat (d2u ^^^ deg2QLinPacked stars q4m l3) fun r0 =>
          checkLocalTList tEs l1 l3 r0) ker part) &&
  (prof.t3B2Wits.length == d4zPlanes.length) &&
  (d4zPlanes.zip prof.t3B2Wits).all (fun ⟨⟨i3, i4⟩, rref, tIdxs⟩ =>
    forceNat (basisMask qtBasis i3) fun q3 =>
    forceNat (basisMask qtBasis i4) fun q4 =>
    forceNat (qCombMask qms q3) fun q3m =>
    forceNat (qCombMask qms q4) fun q4m =>
    forceNat (packMatComb bmats q3) fun M3 =>
    forceNat (packMatComb bmats q4) fun M4 =>
    checkRrefWitFast (2 * d) (deg3Row2Packed d M4 M3)
      (fun t => xor (deg3QLinBitPacked M2 l1 (t0 t) (t1 t) (t2 t)) (deg3QQBitPacked M3 M4 t))
      (tripleValidNat d) rref &&
    match rref with
    | .inconsistent _ => true
    | .solved _ part ker _ =>
        forceNat ((q3m &&& q4m) ^^^ d2u) fun d2base =>
        forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
        forAllAff (fun sol =>
          forceNat (blockMask d sol 0) fun l3 =>
          forceNat (blockMask d sol 1) fun l4 =>
          forceNat (d2base ^^^ deg2QLinPacked stars q4m l3 ^^^ deg2QLinPacked stars q3m l4 ^^^ wedgeQMaskFast d l3 l4) fun r0 =>
          checkLocalTList tEs l1 0 r0) ker part)

theorem fixedL1Prof_sound {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    {q2 l1 l2 : ℕ} {c1 c2 : ZMod 2}
    (hq2_mem : quadFunOfMask (dm + 1) (qCombMask qms q2) ∈ trapV qms tb)
    (_hl1_lt : l1 < 2 ^ (dm + 1)) (_hl2_lt : l2 < 2 ^ (dm + 1))
    (hdeg3_ne : ∃ a b c : Fin (dm + 1), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      deg3QLinBit (dm + 1) (qCombMask qms q2) l1 a b c = true)
    {prof : FixedL1ProfData dm} (hchk : checkFixedL1Prof qms tb q2 l1 prof = true) :
    let g := (linForm (maskOfNat (dm + 1) l1) + constFun c1) *
             (quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2)
    (g ∉ polySubspace (dm + 1) 2) ∧
    (∀ x₀ y₀ f : F2Fun (dm + 1), x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) → (x₀ + g) * y₀ = f → f ∈ trapV qms tb) ∧
    (∀ x₀ y₀ f : F2Fun (dm + 1), x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) → g + x₀ * y₀ = f → f ∈ trapV qms tb) := by
  have hok := checkTrapBase_ok htb
  have hd16 : dm + 1 ≤ 16 := by have := hok.hd11; omega
  have hVstar_le_top : rk2Closure (ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) ≤ trapV qms tb := by
    rw [rk2Closure_eq_certVstar case1]; exact certVstar_le_trapV htb
  unfold checkFixedL1Prof at hchk; dsimp only at hchk
  simp only [withTrapBase_eq, forceNat_eq, forceNatList_eq, forceTList_eq] at hchk
  simp only [packMatComb_eq hd16 qms, deg2QLinPacked_eq_deg2QLinMask,
    Bool.and_eq_true, beq_iff_eq] at hchk
  set d := dm + 1
  set q2m := qCombMask qms q2
  set g := (linForm (maskOfNat d l1) + constFun c1) *
           (quadFunOfMask d q2m + linForm (maskOfNat d l2) + constFun c2)
  have hg_not_p2 : g ∉ polySubspace d 2 := by
    intro hp2; rcases hdeg3_ne with ⟨a, b, c, hab, hac, hbc, htrue⟩
    have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp2
    have hrew : g = linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
        (constFun c1 * quadFunOfMask d q2m + constFun c2 * linForm (maskOfNat d l1) +
         constFun c1 * linForm (maskOfNat d l2) + constFun c1 * constFun c2) := by simp only [g]; ring
    have hrem_p2 : constFun c1 * quadFunOfMask d q2m + constFun c2 * linForm (maskOfNat d l1) +
        constFun c1 * linForm (maskOfNat d l2) + constFun c1 * constFun c2 ∈ polySubspace d 2 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (quadFunOfMask_mem_polySubspace _ _))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))))
        (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (constFun_mem_polySubspace _))
    rw [hrew, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace hcard hrem_p2, add_zero,
        (cubic_prod_anf q2m l1 l2).2.1 a b c hab hac hbc, htrue] at h0
    exact absurd h0 (by decide)
  have hg_notA : g ∉ ambientSubspace (quadMapOfMasks (d := d) qms) :=
    fun hA => hg_not_p2 (ambientSubspace_quadMapOfMasks_le_polySubspace qms hA)
  rcases hchk with ⟨⟨⟨⟨hhyp_ok, hb1_len⟩, hb1_all⟩, hb2_len⟩, hb2_all⟩
  refine ⟨hg_not_p2, ?_, ?_⟩
  · intro x₀ y₀ f hx₀ hy₀ hfA hprod
    refine typeF_dispatch_trap htb hg_notA hx₀ hy₀ hfA hprod (fun u hu_pos hu_lt hnone aff_y haff_y hy₀_eq _ hfy hnot_rk2 => ?_)
    have hoff_lt : u - 1 < (1 <<< tb.kB) - 1 := by rw [Nat.one_shiftLeft]; omega
    have hmem_u : u ∈ tb.noneUs := by
      have htf := hok.htfDeg4 (u - 1) hoff_lt
      rw [hnone, show u - 1 + 1 = u by omega] at htf; exact htf
    have h1 := List.all_eq_true.mp hhyp_ok u hmem_u
    cases hfind : prof.hypWits.find? (fun p => p.1 == u) with
    | none => rw [hfind] at h1; simp at h1
    | some pw =>
        rw [hfind] at h1; dsimp only at h1
        exact hypFixedL1Wit_sound h1
          (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hx₀))
          (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hy₀))
          (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)
          haff_y hy₀_eq hnot_rk2 hfy hprod
  · intro x₀ y₀ f hx₀ hy₀ hfA hL
    have hxy_not_p2 : x₀ * y₀ ∉ polySubspace d 2 := by
      intro hp2; apply hg_not_p2
      have hgeq : g = f + x₀ * y₀ := by
        funext z; have hz := congrFun hL z; simp only [Pi.add_apply] at hz ⊢
        calc g z = (g z + (x₀ * y₀) z) + (x₀ * y₀) z := by rw [add_assoc, z2_add_self, add_zero]
          _ = f z + (x₀ * y₀) z := by rw [hz]
      rw [hgeq]; exact Submodule.add_mem _ (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA) hp2
    obtain ⟨ux, hux, aff_x, haff_x, rfl⟩ := trapV_decomp qms tb hx₀
    obtain ⟨uy, huy, aff_y, haff_y, rfl⟩ := trapV_decomp qms tb hy₀
    rcases prod_mem_decomp hux huy haff_x haff_y hxy_not_p2 with
      ⟨u4, hu4_pos, hu4_lt, l3, l4, hl3_lt, hl4_lt, c3, c4, hxy_eq, _⟩ |
      ⟨i3, i4, hi3_pos, h34, h45, hi3_lt, hi4_lt, l3, l4, hl3_lt, hl4_lt, c3, c4, hxy_eq⟩
    · -- T3-B1:
      set q4 := basisMask tb.qtBasis u4; set q4m := qCombMask qms q4
      set t_abs := c1 • quadFunOfMask d q2m + c3 • quadFunOfMask d q4m
      have ht_mem : t_abs ∈ trapV qms tb :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hq2_mem)
          (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb u4))
      obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
      apply hret
      obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
      set P := linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
               linForm (maskOfNat d l3) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
      have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
        have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
            aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                     c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
          funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
          simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
          rw [h2] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
          calc (linForm (maskOfNat d l1) z * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                linForm (maskOfNat d l3) z * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
               quadFunOfMask d (qCombMask qms (natOfMask mf)) z
              = (g z + (linForm (maskOfNat d l3) z + c3) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4)) +
                (c1 * quadFunOfMask d q2m z + c3 * quadFunOfMask d q4m z) + quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                 c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by
                  simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
            _ = (f z + (c1 * quadFunOfMask d q2m z + c3 * quadFunOfMask d q4m z)) + quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
            _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) + quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
            _ = aff_f z + _ := by ring_nf; simp [h2z]
        rw [hrew]
        refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
      have hP_p2 : P ∈ polySubspace d 2 := by
        have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
          rw [add_assoc, f2fun_add_self, add_zero]
        rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
      have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
        have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
        rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
      have hlt_off : u4 - 1 < (List.range ((1 <<< tb.kB) - 1)).length := by rw [List.length_range, Nat.one_shiftLeft]; omega
      have hzm : (u4 - 1, prof.t3B1Wits[u4 - 1]'(by rw [hb1_len, Nat.one_shiftLeft]; omega)) ∈
          (List.range ((1 <<< tb.kB) - 1)).zip prof.t3B1Wits := by
        rw [List.mem_iff_getElem]; refine ⟨u4 - 1, by simp [hb1_len, Nat.one_shiftLeft]; omega, by simp⟩
      have hent := List.all_eq_true.mp hb1_all _ hzm
      rcases heq_e : prof.t3B1Wits[u4 - 1]'(by rw [hb1_len, Nat.one_shiftLeft]; omega) with ⟨rref, tIdxs⟩
      rw [heq_e, show u4 - 1 + 1 = u4 by omega] at hent
      dsimp only at hent
      rw [Bool.and_eq_true] at hent
      have hsol : ∀ t : ℕ, tripleValidNat d t = true →
          (∑ k : Fin d, boolToZ2 ((deg3Row1Packed (packMatOfMask d q4m) t).testBit k.val) * maskOfNat d l3 k) =
          boolToZ2 (deg3QLinBitPacked (packMatOfMask d q2m) l1 (t0 t) (t1 t) (t2 t)) := by
        intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
        have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
        have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
        have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
        rw [deg3Row1Packed_eq hd16 ha hb hc, deg3QLinBitPacked_eq hd16 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩]
        have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
          simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
            Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
        have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
        rw [show P = _ + _ from rfl, map_add,
            (cubic_prod_anf q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
            (cubic_prod_anf q4m l3 l4).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
        have heq := z2_eq_of_add_zero h0
        simpa [deg3Row1, maskOfNat, heq] using sum_deg3QLinRowFast (q := q4m) (l := l3) hab hac hbc
      generalize hrw : rref = rw0 at hent
      cases rw0 with
      | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat d l3) hsol _ hent.1)
      | solved fv part ker pivs =>
          rcases rrefWitFast_sound _ _ _ (maskOfNat d l3) hsol _ hent.1 with ⟨c, hnat⟩
          rw [natOfMask_maskOfNat hl3_lt] at hnat
          have hc_ok := forAllAff_sound hent.2 c.val
          rw [← hnat] at hc_ok
          have hpair : ∀ a b : Fin d, a ≠ b →
              anfCoeffAt ({a, b} : Finset (Fin d)) P =
                boolToZ2 (quadBit d ((deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q4m l3) ^^^
                  wedgeQMask d l1 l2 ^^^ wedgeQMask d l3 l4) a b) := by
            intro a b hab
            rw [show P = _ + _ from rfl, map_add,
                (cubic_prod_anf q2m l1 l2).2.2 a b hab, (cubic_prod_anf q4m l3 l4).2.2 a b hab,
                ← boolToZ2_xor, ← quadBit_xor]
            congr 1; simp only [quadBit_xor]
            cases quadBit d (deg2QLinMask d q2m l1) a b <;> cases quadBit d (wedgeQMask d l1 l2) a b <;>
              cases quadBit d (deg2QLinMask d q4m l3) a b <;> cases quadBit d (wedgeQMask d l3 l4) a b <;> rfl
          have hker := localTPoolFast_sound htb (checkLocalTList_implies hc_ok) (altMat_add_r0_eq_two_wedges hP_p2 hP_alt hpair)
          rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f
    · -- T3-B2:
      set q3 := basisMask tb.qtBasis i3; set q4 := basisMask tb.qtBasis i4
      set q3m := qCombMask qms q3; set q4m := qCombMask qms q4
      have hg_p3 : g ∈ polySubspace d 3 :=
        mul_polySubspace_le (by omega)
          (affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _ (linForm_mem_affineSubspace _)
            (by rw [show constFun c1 = c1 • (1 : F2Fun d) by funext x; simp [constFun]]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace _))))
          (Submodule.add_mem _ (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _)
            (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))
            (polySubspace_mono (by omega) (constFun_mem_polySubspace _)))
      have hxy_p3 : (quadFunOfMask d q3m + linForm (maskOfNat d l3) + constFun c3) *
          (quadFunOfMask d q4m + linForm (maskOfNat d l4) + constFun c4) ∈ polySubspace d 3 := by
        rw [← hxy_eq]
        have hrew : (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
            (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y) = f + g := by
          funext z; have hz := congrFun hL z; simp only [Pi.add_apply] at hz ⊢
          calc ((quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y)) z
              = g z + (g z + ((quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y)) z) := by
                  rw [← add_assoc, z2_add_self, zero_add]
            _ = g z + f z := by rw [hz]
            _ = f z + g z := add_comm _ _
        rw [hrew]; exact Submodule.add_mem _ (polySubspace_mono (by omega) (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)) hg_p3
      have hsig4_zero : sig4Packed tb.quadsL (packMatOfMask d q3m) (packMatOfMask d q4m) = 0 :=
        sig4Packed_eq_zero_of_poly3 hd16 hok.hquadsValid hxy_p3
      have hmem_d4z : (i3, i4) ∈ tb.d4zPlanes :=
        checkTrapSig4_sound hd16 hok.hsigTree hok.hd4zLookup hi3_pos h34 h45 hi3_lt hi4_lt hsig4_zero
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_d4z
      have hzm : (tb.d4zPlanes[idx], prof.t3B2Wits[idx]'(hb2_len.symm ▸ hidx_lt)) ∈ tb.d4zPlanes.zip prof.t3B2Wits := by
        rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt, hb2_len], by simp⟩
      have hent := List.all_eq_true.mp hb2_all _ hzm
      rcases heq_e : prof.t3B2Wits[idx]'(hb2_len.symm ▸ hidx_lt) with ⟨rref, tIdxs⟩
      rw [hidx_eq, heq_e] at hent
      dsimp only at hent
      rw [Bool.and_eq_true] at hent
      set t_abs := c1 • quadFunOfMask d q2m + c4 • quadFunOfMask d q3m + c3 • quadFunOfMask d q4m
      have ht_mem : t_abs ∈ trapV qms tb :=
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hq2_mem)
          (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb i3)))
          (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb i4))
      obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
      apply hret
      obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
      set P := linForm (maskOfNat d l1) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
               (quadFunOfMask d q3m + linForm (maskOfNat d l3)) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
      have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
        have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
            aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                     c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
          funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
          simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
          rw [h2] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
          calc (linForm (maskOfNat d l1) z * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                (quadFunOfMask d q3m z + linForm (maskOfNat d l3) z) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
               quadFunOfMask d (qCombMask qms (natOfMask mf)) z
              = (g z + (quadFunOfMask d q3m z + linForm (maskOfNat d l3) z + c3) *
                       (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4)) +
                (c1 * quadFunOfMask d q2m z + c4 * quadFunOfMask d q3m z + c3 * quadFunOfMask d q4m z) +
                quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                 c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by
                  simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
            _ = (f z + (c1 * quadFunOfMask d q2m z + c4 * quadFunOfMask d q3m z + c3 * quadFunOfMask d q4m z)) +
                quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
            _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
            _ = aff_f z + _ := by ring_nf; simp [h2z]
        rw [hrew]
        refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
      have hP_p2 : P ∈ polySubspace d 2 := by
        have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
          rw [add_assoc, f2fun_add_self, add_zero]
        rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
      have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
        have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
        rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
      have hsol : ∀ t : ℕ, tripleValidNat d t = true →
          (∑ j : Fin (2 * d), boolToZ2 ((deg3Row2Packed d (packMatOfMask d q4m) (packMatOfMask d q3m) t).testBit j.val) *
            maskOfNat (2 * d) (pack2 d l3 l4) j) =
          boolToZ2 (xor (deg3QLinBitPacked (packMatOfMask d q2m) l1 (t0 t) (t1 t) (t2 t))
                        (deg3QQBitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) t)) := by
        intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
        have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
        have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
        have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
        have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
        rw [deg3Row2Packed_eq hd16 ha hb hc, deg3QLinBitPacked_eq hd16 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
            deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row2 hl3_lt ht']
        have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
          simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
            Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
        have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
        rw [show P = _ + _ from rfl, map_add,
            (cubic_prod_anf q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
            (quad_lin_prod_anf q3m q4m l3 l4).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
        apply congrArg boolToZ2
        have hb0 : xor (deg3QLinBit d q2m l1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)
            (xor (xor (deg3QQBit d q3m q4m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q4m l3 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
              (deg3QLinBit d q3m l4 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)) = false :=
          boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
        have hdec : ∀ a b c d' : Bool, xor a (xor (xor b c) d') = false → xor c d' = xor a b := by decide
        exact hdec _ _ _ _ hb0
      generalize hrw : rref = rw0 at hent
      cases rw0 with
      | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d l3 l4)) hsol _ hent.1)
      | solved fv part ker pivs =>
          rcases rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d l3 l4)) hsol _ hent.1 with ⟨c, hnat⟩
          rw [natOfMask_maskOfNat (pack2_lt hl3_lt hl4_lt)] at hnat
          have hc_ok := forAllAff_sound hent.2 c.val
          simp only [wedgeQMaskFast_eq] at hc_ok
          rw [← hnat, (blockMask_pack2 hl3_lt hl4_lt).1, (blockMask_pack2 hl3_lt hl4_lt).2] at hc_ok
          set r0 := (q3m &&& q4m) ^^^ deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q4m l3 ^^^ deg2QLinMask d q3m l4 ^^^ wedgeQMask d l3 l4
          have hpair : ∀ a b : Fin d, a ≠ b →
              anfCoeffAt ({a, b} : Finset (Fin d)) P = boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d l1 l2) a b) := by
            intro a b hab
            rw [show P = _ + _ from rfl, map_add,
                (cubic_prod_anf q2m l1 l2).2.2 a b hab, (quad_lin_prod_anf q3m q4m l3 l4).2.2 a b hab,
                ← boolToZ2_xor, ← quadBit_xor]
            congr 1; simp only [r0, quadBit_xor]
            cases quadBit d (q3m &&& q4m) a b <;> cases quadBit d (deg2QLinMask d q2m l1) a b <;>
              cases quadBit d (deg2QLinMask d q4m l3) a b <;> cases quadBit d (deg2QLinMask d q3m l4) a b <;>
              cases quadBit d (wedgeQMask d l1 l2) a b <;> cases quadBit d (wedgeQMask d l3 l4) a b <;> rfl
          have hker := localTPoolFast_sound htb (checkLocalTList_implies hc_ok) (altMat_add_r0_eq_one_wedge hP_p2 hP_alt hpair)
          rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f

/-! ### Section 5c: 2-Plane Profile Certificate (`PlaneProfData`) & Soundness -/

structure PlaneProfData (dm : ℕ) where
  hypWits : List (ℕ × HypPlaneWit dm)
  d4Zero : Bool
  /-- Zipped with `List.range ((1 <<< tb.kB) - 1)` when `d4Zero = true`. -/
  b3Wits : List (RrefWit ℕ × List ℕ)
  /-- Zipped with `sigTreeLookup tb.sigTree targetSig`. -/
  b4Wits : List (RrefWit ℕ × List ℕ)

def checkPlaneProf {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (tb : TrapBaseData dm r₁)
    (q1 q2 : ℕ) (prof : PlaneProfData dm) : Bool :=
  withTrapBase tb fun kB qtBasis qtChecks _ _ q0Perp qtCompT quadsL _ sigTree _ tPool noneUs _ =>
  forceNat q1 fun q1 =>
  forceNat q2 fun q2 =>
  let d := dm + 1
  (q1 != q2) && (q1 != 0) && (q2 != 0) &&
  forceNatList (basisPackedMats d qms) fun bmats =>
  forceNatList (starMasks d) fun stars =>
  forceNat (qCombMask qms q1) fun q1m =>
  forceNat (qCombMask qms q2) fun q2m =>
  forceNat (packMatComb bmats q1) fun M1 =>
  forceNat (packMatComb bmats q2) fun M2 =>
  forceNat (q1m &&& q2m) fun d212 =>
  -- 0. Type-F (O(|noneUs|), 0ms when noneUs = []!) + shared `SigTree` lookup!
  checkHypList qtBasis noneUs (checkHypPlaneWit qms q1m q2m) prof.hypWits &&
  forceNat (sig4Packed quadsL M1 M2) fun targetSig =>
  (if prof.d4Zero then (targetSig == 0) else (targetSig != 0)) &&
  match sigTreeLookup sigTree targetSig with
  | none => false
  | some planesB =>
      -- 1. Branch 3 (ONLY when `d4Zero = true` — `outMs` computed ONLY here!)
      (if prof.d4Zero then
        forceNatList (outMfsPacked bmats qtChecks) fun outMs =>
        (prof.b3Wits.length == (1 <<< kB) - 1) &&
        ((List.range ((1 <<< kB) - 1)).zip prof.b3Wits).all (fun ⟨off, rref, tIdxs⟩ =>
          forceNat (basisMask qtBasis (off + 1)) fun q4 =>
          forceNat (qCombMask qms q4) fun q4m =>
          forceNat (packMatComb bmats q4) fun M4 =>
          if q4 == q1 || q4 == q2 || q4 == (q1 ^^^ q2) then
            forceNat (if q4 == q1 then q2 else q1) fun q_oth =>
            forceNat (qCombMask qms q_oth) fun qothm =>
            forceNat (packMatComb bmats q_oth) fun Moth =>
            (q4 != q_oth) &&
            checkRrefWitFast (2 * d) (deg3Row2Packed d Moth M4) (deg3QQBitPacked M4 Moth) (tripleValidNat d) rref &&
            match rref with
            | .inconsistent _ => true
            | .solved _ part ker _ =>
                forceNat (q4m &&& qothm) fun d2r =>
                forAllAff (fun sol =>
                  forceNat (blockMask d sol 0) fun l1 =>
                  forceNat (blockMask d sol 1) fun mv =>
                  forceNat (d2r ^^^ deg2QLinPacked stars qothm l1 ^^^ deg2QLinPacked stars q4m mv ^^^ wedgeQMaskFast d l1 mv) fun r0 =>
                  forceNat (packMatOfMaskFast d r0) fun r0M =>
                  outMs.all (fun mfM => checkB23InPacked d M4 r0M mfM)) ker part
          else
            checkRrefWitFast (3 * d) (deg3Row3Packed d M2 M1 M4) (deg3QQBitPacked M1 M2) (tripleValidNat d) rref &&
            match rref with
            | .inconsistent _ => true
            | .solved _ part ker _ =>
                forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
                forAllAff (fun sol =>
                  forceNat (blockMask d sol 2) fun l3 =>
                  checkDeg3ZeroPacked d M4 l3 ||
                  (forceNat (blockMask d sol 0) fun l1 =>
                   forceNat (blockMask d sol 1) fun l2 =>
                   forceNat (d212 ^^^ deg2QLinPacked stars q2m l1 ^^^ deg2QLinPacked stars q1m l2 ^^^
                     deg2QLinPacked stars q4m l3 ^^^ wedgeQMaskFast d l1 l2) fun r0 =>
                   checkLocalTList tEs l3 0 r0)) ker part)
      else true) &&
      -- 2. Branch 4 (`(i3, i4) ∈ planesB`): B4-3, B4-1, or B4-0 (ZERO witnesses!)
      (prof.b4Wits.length == planesB.length) &&
      (planesB.zip prof.b4Wits).all (fun ⟨⟨i3, i4⟩, rref, tIdxs⟩ =>
        forceNat (basisMask qtBasis i3) fun q3 =>
        forceNat (basisMask qtBasis i4) fun q4 =>
        forceNat (qCombMask qms q3) fun q3m =>
        forceNat (qCombMask qms q4) fun q4m =>
        forceNat (packMatComb bmats q3) fun M3 =>
        forceNat (packMatComb bmats q4) fun M4 =>
        (q3 != q4) && (q3 != 0) && (q4 != 0) &&
        let inter := [q1, q2, q1 ^^^ q2].filter (fun x => x == q3 || x == q4 || x == (q3 ^^^ q4))
        if inter.length == 3 then
          checkRrefWitFast (2 * d) (deg3Row2Packed d M2 M1) (fun _ => false) (tripleValidNat d) rref &&
          match rref with
          | .inconsistent _ => true
          | .solved _ part ker _ =>
              forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
              forAllAff (fun sol =>
                forceNat (blockMask d sol 0) fun m1 =>
                forceNat (blockMask d sol 1) fun m2 =>
                (m1 == 0 && m2 == 0) ||
                (forceNat (deg2QLinPacked stars q2m m1 ^^^ deg2QLinPacked stars q1m m2) fun r0 =>
                 checkLocalTList tEs m1 m2 r0)) ker part
        else if inter.length == 1 then
          let qa := inter.headD 0
          let qb := if q1 == qa then q2 else q1
          let qd := if q3 == qa then q4 else q3
          forceNat (qCombMask qms qa) fun qam =>
          forceNat (qCombMask qms qb) fun qbm =>
          forceNat (qCombMask qms qd) fun qdm =>
          forceNat (packMatComb bmats qa) fun Ma =>
          forceNat (packMatComb bmats qb) fun Mb =>
          forceNat (packMatComb bmats qd) fun Md =>
          (qa != qb) && (qa != qd) &&
          checkRrefWitFast (3 * d) (deg3Row3Packed d Ma Mb Md)
            (fun t => xor (deg3QQBitPacked Ma Mb t) (deg3QQBitPacked Ma Md t))
            (tripleValidNat d) rref &&
          match rref with
          | .inconsistent _ => true
          | .solved _ part ker _ =>
              forceNat ((qam &&& qbm) ^^^ (qam &&& qdm)) fun d2abd =>
              forceTList (resolveTIdxs tPool tIdxs) fun tEs =>
              forAllAff (fun sol =>
                forceNat (blockMask d sol 0) fun m2 =>
                forceNat (blockMask d sol 1) fun l1 =>
                forceNat (blockMask d sol 2) fun l3 =>
                forceNat (d2abd ^^^ deg2QLinPacked stars qam m2 ^^^ deg2QLinPacked stars qbm l1 ^^^
                  deg2QLinPacked stars qdm l3 ^^^ wedgeQMaskFast d l1 m2) fun r0 =>
                checkLocalTList tEs (l1 ^^^ l3) 0 r0) ker part
        else
          checkRrefWitFast (4 * d) (deg3Row4Packed d M2 M1 M4 M3)
            (fun t => xor (deg3QQBitPacked M1 M2 t) (deg3QQBitPacked M3 M4 t))
            (tripleValidNat d) rref &&
          match rref with
          | .inconsistent _ => true
          | .solved _ part ker _ =>
              forceNat (d212 ^^^ (q3m &&& q4m)) fun d2all =>
              forAllAff (fun sol =>
                forceNat (blockMask d sol 0) fun l1 =>
                forceNat (blockMask d sol 1) fun l2 =>
                forceNat (blockMask d sol 2) fun l3 =>
                forceNat (blockMask d sol 3) fun l4 =>
                forceNat (d2all ^^^ deg2QLinPacked stars q2m l1 ^^^ deg2QLinPacked stars q1m l2 ^^^
                  deg2QLinPacked stars q4m l3 ^^^ deg2QLinPacked stars q3m l4 ^^^
                  wedgeQMaskFast d l1 l2 ^^^ wedgeQMaskFast d l3 l4) fun r0 =>
                qtCompT.all (fun T => !(parity64 (T &&& r0))) ||
                q0Perp.any (fun T => parity64 (T &&& r0))) ker part)

/-- Soundness of `checkPlaneProf`: produces BOTH Type-F and Type-L closure into `trapV qms tb`! -/
theorem planeProf_sound {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} {case1 : Case1Cert (dm + 1) r₁ qms}
    {tb : TrapBaseData dm r₁} (htb : checkTrapBase qms (case1.qstarBasis.map Prod.fst) tb = true)
    {q1 q2 l1 l2 : ℕ} {c1 c2 : ZMod 2}
    (hq1_mem : quadFunOfMask (dm + 1) (qCombMask qms q1) ∈ trapV qms tb)
    (hq2_mem : quadFunOfMask (dm + 1) (qCombMask qms q2) ∈ trapV qms tb)
    (hl1_lt : l1 < 2 ^ (dm + 1)) (hl2_lt : l2 < 2 ^ (dm + 1))
    (hg_not_p2 : (quadFunOfMask (dm + 1) (qCombMask qms q1) + linForm (maskOfNat (dm + 1) l1) + constFun c1) *
                 (quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2) ∉
                 polySubspace (dm + 1) 2)
    {prof : PlaneProfData dm} (hchk : checkPlaneProf qms tb q1 q2 prof = true) :
    let g := (quadFunOfMask (dm + 1) (qCombMask qms q1) + linForm (maskOfNat (dm + 1) l1) + constFun c1) *
             (quadFunOfMask (dm + 1) (qCombMask qms q2) + linForm (maskOfNat (dm + 1) l2) + constFun c2)
    (∀ x₀ y₀ f : F2Fun (dm + 1), x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) → (x₀ + g) * y₀ = f → f ∈ trapV qms tb) ∧
    (∀ x₀ y₀ f : F2Fun (dm + 1), x₀ ∈ trapV qms tb → y₀ ∈ trapV qms tb →
      f ∈ ambientSubspace (quadMapOfMasks (d := dm + 1) qms) → g + x₀ * y₀ = f → f ∈ trapV qms tb) := by
  have hok := checkTrapBase_ok htb
  have hd16 : dm + 1 ≤ 16 := by have := hok.hd11; omega
  have hc64 : (dm + 1) * ((dm + 1) - 1) / 2 ≤ 64 := by
    have := Nat.mul_le_mul hok.hd11 (show (dm + 1) - 1 ≤ 10 by have := hok.hd11; omega); omega
  have hVstar_le_top : rk2Closure (ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) ≤ trapV qms tb := by
    rw [rk2Closure_eq_certVstar case1]; exact certVstar_le_trapV htb
  unfold checkPlaneProf at hchk; dsimp only at hchk
  simp only [withTrapBase_eq, forceNat_eq, forceNatList_eq, forceTList_eq] at hchk
  simp only [packMatComb_eq hd16 qms, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
  set d := dm + 1
  set q1m := qCombMask qms q1; set q2m := qCombMask qms q2
  set g := (quadFunOfMask d q1m + linForm (maskOfNat d l1) + constFun c1) *
           (quadFunOfMask d q2m + linForm (maskOfNat d l2) + constFun c2)
  have hg_notA : g ∉ ambientSubspace (quadMapOfMasks (d := d) qms) :=
    fun hA => hg_not_p2 (ambientSubspace_quadMapOfMasks_le_polySubspace qms hA)
  rcases hchk with ⟨⟨⟨hq12, hq1_ne0⟩, hq2_ne0⟩, hhyp_ok, hsig_ok, hmatch⟩
  cases hlookup : sigTreeLookup tb.sigTree (sig4Packed tb.quadsL (packMatOfMask d q1m) (packMatOfMask d q2m)) with
  | none => rw [hlookup] at hmatch; simp at hmatch
  | some planesB =>
      rw [hlookup] at hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨⟨hb3_ok, hb4_len⟩, hb4_all⟩
      constructor
      · -- Type-F:
        intro x₀ y₀ f hx₀ hy₀ hfA hprod
        refine typeF_dispatch_trap htb hg_notA hx₀ hy₀ hfA hprod (fun u hu_pos hu_lt hnone aff_y haff_y hy₀_eq _ hfy hnot_rk2 => ?_)
        have hoff_lt : u - 1 < (1 <<< tb.kB) - 1 := by rw [Nat.one_shiftLeft]; omega
        have hmem_u : u ∈ tb.noneUs := by
          have htf := hok.htfDeg4 (u - 1) hoff_lt
          rw [hnone, show u - 1 + 1 = u by omega] at htf; exact htf
        have h1 := List.all_eq_true.mp hhyp_ok u hmem_u
        cases hfind : prof.hypWits.find? (fun p => p.1 == u) with
        | none => rw [hfind] at h1; simp at h1
        | some pw =>
            rw [hfind] at h1; dsimp only at h1
            have ha1 : linForm (maskOfNat d l1) + constFun c1 ∈ affineSubspace d :=
              Submodule.add_mem _ (linForm_mem_affineSubspace _)
                (by rw [show constFun c1 = c1 • (1 : F2Fun d) by funext x; simp [constFun]]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace _))
            have ha2 : linForm (maskOfNat d l2) + constFun c2 ∈ affineSubspace d :=
              Submodule.add_mem _ (linForm_mem_affineSubspace _)
                (by rw [show constFun c2 = c2 • (1 : F2Fun d) by funext x; simp [constFun]]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace _))
            exact hypPlaneWit_sound h1
              (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hx₀))
              (ambientSubspace_quadMapOfMasks_le_polySubspace qms (trapV_le_ambient qms tb hy₀))
              (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)
              ha1 ha2 haff_y hy₀_eq hnot_rk2 hfy (by simpa [g, add_assoc] using hprod)
      · -- Type-L (`g + x₀ * y₀ = f`):
        intro x₀ y₀ f hx₀ hy₀ hfA hL
        have hxy_not_p2 : x₀ * y₀ ∉ polySubspace d 2 := by
          intro hp2; apply hg_not_p2
          have hgeq : g = f + x₀ * y₀ := by
            funext z; have hz := congrFun hL z; simp only [Pi.add_apply] at hz ⊢
            calc g z = (g z + (x₀ * y₀) z) + (x₀ * y₀) z := by rw [add_assoc, z2_add_self, add_zero]
              _ = f z + (x₀ * y₀) z := by rw [hz]
          rw [hgeq]; exact Submodule.add_mem _ (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA) hp2
        obtain ⟨ux, hux, aff_x, haff_x, rfl⟩ := trapV_decomp qms tb hx₀
        obtain ⟨uy, huy, aff_y, haff_y, rfl⟩ := trapV_decomp qms tb hy₀
        rcases prod_mem_decomp hux huy haff_x haff_y hxy_not_p2 with
          ⟨u4, hu4_pos, hu4_lt, l3, l4, hl3_lt, hl4_lt, c3, c4, hxy_eq, hdeg3_4⟩ |
          ⟨i3, i4, hi3_pos, h34, h45, hi3_lt, hi4_lt, l3, l4, hl3_lt, hl4_lt, c3, c4, hxy_eq⟩
        · -- Branch 3 (`h` is cubic `u4`): IMPOSSIBLE if `prof.d4Zero = false`, else checked by `b3Wits`!
          cases hd4z : prof.d4Zero
          · rw [hd4z] at hsig_ok
            simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hsig_ok
            obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, htrue⟩ :=
              exists_deg4Bit_of_sig4Packed_ne_zero hd16 hok.hquadsValid hsig_ok
            have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
              simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
                Finset.mem_singleton, hab, hac, hae, hbc, hbe, hce, or_self, not_false_eq_true]; omega
            have hxy_p3 : (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y) ∈ polySubspace d 3 := by
              rw [hxy_eq]
              exact mul_polySubspace_le (by omega)
                (affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _ (linForm_mem_affineSubspace _)
                  (by rw [show constFun c3 = c3 • (1 : F2Fun d) by funext x; simp [constFun]]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace _))))
                (Submodule.add_mem _ (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _)
                  (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))
                  (polySubspace_mono (by omega) (constFun_mem_polySubspace _)))
            have hg_p3 : g ∈ polySubspace d 3 := by
              have hgeq : g = f + (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                  (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y) := by
                funext z; have hz := congrFun hL z; simp only [Pi.add_apply] at hz ⊢
                set xy := ((quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis ux)) + aff_x) *
                    (quadFunOfMask d (qCombMask qms (basisMask tb.qtBasis uy)) + aff_y)) z
                calc g z = (g z + xy) + xy := by rw [add_assoc, z2_add_self, add_zero]
                  _ = f z + xy := by rw [hz]
              rw [hgeq]; exact Submodule.add_mem _ (polySubspace_mono (by omega) (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)) hxy_p3
            have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hg_p3
            have hrew : g = (quadFunOfMask d q1m + linForm (maskOfNat d l1)) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
                (constFun c2 * (quadFunOfMask d q1m + linForm (maskOfNat d l1)) +
                 constFun c1 * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) + constFun c1 * constFun c2) := by simp only [g]; ring
            have hr_p3 : constFun c2 * (quadFunOfMask d q1m + linForm (maskOfNat d l1)) +
                constFun c1 * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) + constFun c1 * constFun c2 ∈ polySubspace d 3 :=
              polySubspace_mono (show 2 ≤ 3 by decide) (Submodule.add_mem _ (Submodule.add_mem _
                (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _)
                  (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _))))
                (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _)
                  (Submodule.add_mem _ (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace (by decide) (linForm_mem_affineSubspace _)))))
                (mul_polySubspace_le (by omega) (constFun_mem_polySubspace _) (constFun_mem_polySubspace _)))
            rw [hrew, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace hcard hr_p3, add_zero,
                (quad_lin_prod_anf q1m q2m l1 l2).1 a b c e hab hac hae hbc hbe hce, htrue] at h0
            exact absurd h0 (by decide)
          · -- `d4Zero = true`: check `b3Wits[u4 - 1]`!
            rw [hd4z] at hb3_ok; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb3_ok
            rcases hb3_ok with ⟨hb3_len, hb3_all⟩
            set q4 := basisMask tb.qtBasis u4; set q4m := qCombMask qms q4
            have hlt_off : u4 - 1 < (List.range ((1 <<< tb.kB) - 1)).length := by rw [List.length_range, Nat.one_shiftLeft]; omega
            have hzm : (u4 - 1, prof.b3Wits[u4 - 1]'(by rw [hb3_len, Nat.one_shiftLeft]; omega)) ∈
                (List.range ((1 <<< tb.kB) - 1)).zip prof.b3Wits := by
              rw [List.mem_iff_getElem]; refine ⟨u4 - 1, by simp [hb3_len, Nat.one_shiftLeft]; omega, by simp⟩
            have hent := List.all_eq_true.mp hb3_all _ hzm
            rcases heq_e : prof.b3Wits[u4 - 1]'(by rw [hb3_len, Nat.one_shiftLeft]; omega) with ⟨rref, tIdxs⟩
            rw [heq_e, show u4 - 1 + 1 = u4 by omega] at hent
            dsimp only at hent
            by_cases hin : (q4 == q1 || q4 == q2 || q4 == (q1 ^^^ q2)) = true
            · -- Branch 3-in (`q4 ∈ {q1, q2, q1 ^^^ q2}`):
              simp only [q4, hin, ↓reduceIte] at hent
              set q_oth := if q4 == q1 then q2 else q1; set qothm := qCombMask qms q_oth
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hent
              rcases hent with ⟨⟨hq_ne, hrref⟩, hbody⟩
              have h1' : q4 = q1 ∨ q4 = q2 ∨ q4 = q1 ^^^ q2 := by simp only [Bool.or_eq_true, beq_iff_eq] at hin; tauto
              have h2' : q_oth = q1 ∨ q_oth = q2 ∨ q_oth = q1 ^^^ q2 := by simp only [q_oth]; split_ifs <;> simp
              obtain ⟨l1', l2', hl1'_lt, hl2'_lt, c1', c2', hreb⟩ :=
                rebasis_plane_prod (d := d) (qms := qms) h1' h2' (by simpa [q_oth, q4] using hq_ne) (l₁ := l1) (l₂ := l2) (c₁ := c1) (c₂ := c2)
              have hqoth_mem : quadFunOfMask d qothm ∈ trapV qms tb := by
                simp only [q_oth, qothm]; split_ifs; exact hq2_mem; exact hq1_mem
              set t_abs := (c2' + c3) • quadFunOfMask d q4m + c1' • quadFunOfMask d qothm
              have ht_mem : t_abs ∈ trapV qms tb :=
                Submodule.add_mem _ (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb u4))
                  (Submodule.smul_mem _ _ hqoth_mem)
              obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
              apply hret
              obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
              set P := (quadFunOfMask d q4m + linForm (maskOfNat d l1')) * (quadFunOfMask d qothm + linForm (maskOfNat d l2')) +
                       linForm (maskOfNat d l3) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
              have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
                have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
                    aff_f + (c2' • linForm (maskOfNat d l1') + c1' • linForm (maskOfNat d l2') + (c1' * c2') • (1 : F2Fun d) +
                             c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
                  funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z; have h4 := congrFun hreb z
                  simp only [g, P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 h4 ⊢
                  rw [h2, h4] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
                  calc ((quadFunOfMask d q4m z + linForm (maskOfNat d l1') z) * (quadFunOfMask d qothm z + linForm (maskOfNat d l2') z) +
                        linForm (maskOfNat d l3) z * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
                       quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                      = ((quadFunOfMask d q4m z + linForm (maskOfNat d l1') z + c1') * (quadFunOfMask d qothm z + linForm (maskOfNat d l2') z + c2') +
                         (linForm (maskOfNat d l3) z + c3) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4)) +
                        ((c2' + c3) * quadFunOfMask d q4m z + c1' * quadFunOfMask d qothm z) + quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                        (c2' * linForm (maskOfNat d l1') z + c1' * linForm (maskOfNat d l2') z + c1' * c2' +
                         c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by ring_nf; simp [h2z]
                    _ = (f z + ((c2' + c3) * quadFunOfMask d q4m z + c1' * quadFunOfMask d qothm z)) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
                    _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
                    _ = aff_f z + _ := by ring_nf; simp [h2z]
                rw [hrew]
                refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
              have hP_p2 : P ∈ polySubspace d 2 := by
                have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
                  rw [add_assoc, f2fun_add_self, add_zero]
                rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
              have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
                have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
                rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
              set mv := l2' ^^^ l3
              have hmv_lt : mv < 2 ^ d := Nat.xor_lt_two_pow hl2'_lt hl3_lt
              have hsol : ∀ t : ℕ, tripleValidNat d t = true →
                  (∑ j : Fin (2 * d), boolToZ2 ((deg3Row2Packed d (packMatOfMask d qothm) (packMatOfMask d q4m) t).testBit j.val) *
                    maskOfNat (2 * d) (pack2 d l1' mv) j) =
                  boolToZ2 (deg3QQBitPacked (packMatOfMask d q4m) (packMatOfMask d qothm) t) := by
                intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
                have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
                have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
                have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
                have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
                rw [deg3Row2Packed_eq hd16 ha hb hc, deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row2 hl1'_lt ht']
                have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
                  simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
                    Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
                have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
                rw [show P = _ + _ from rfl, map_add,
                    (quad_lin_prod_anf q4m qothm l1' l2').2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
                    (cubic_prod_anf q4m l3 l4).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
                apply congrArg boolToZ2
                have hb0 : xor (xor (xor (deg3QQBit d q4m qothm ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d qothm l1' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d q4m l2' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d q4m l3 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) = false :=
                  boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
                rw [deg3QLinBit_xor_lin]
                have hdec : ∀ a b c d' : Bool, xor (xor (xor a b) c) d' = false → xor b (xor c d') = a := by decide
                exact hdec _ _ _ _ hb0
              have hrref' : checkRrefWitFast (2 * d) (deg3Row2Packed d (packMatOfMask d qothm) (packMatOfMask d q4m))
                  (deg3QQBitPacked (packMatOfMask d q4m) (packMatOfMask d qothm)) (tripleValidNat d) rref = true := by
                simpa [q_oth, qothm, q4] using hrref
              generalize hrw : rref = rw0 at hrref' hbody
              cases rw0 with
              | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d l1' mv)) hsol _ hrref')
              | solved fv part ker pivs =>
                  rcases rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d l1' mv)) hsol _ hrref' with ⟨c, hnat⟩
                  rw [natOfMask_maskOfNat (pack2_lt hl1'_lt hmv_lt)] at hnat
                  rw [hf'_eq]; by_contra hf'_not
                  have hout : inDualKernel r₁ tb.qtChecks (natOfMask mf) = false := by
                    cases hk : inDualKernel r₁ tb.qtChecks (natOfMask mf)
                    · rfl
                    · exact absurd (mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hk haff_f) hf'_not
                  have hc_all := forAllAff_sound hbody c.val
                  simp only [packMatOfMaskFast_eq hd16, deg2QLinPacked_eq_deg2QLinMask,
                    wedgeQMaskFast_eq] at hc_all
                  rw [← hnat, (blockMask_pack2 hl1'_lt hmv_lt).1, (blockMask_pack2 hl1'_lt hmv_lt).2] at hc_all
                  have hmf_ok := List.all_eq_true.mp hc_all _
                    (mem_outMfsPacked hd16 hok.hr64 qms tb.qtChecks hok.hchkLt (natOfMask_lt mf) hout)
                  set r0 := (q4m &&& qothm) ^^^ deg2QLinMask d qothm l1' ^^^ deg2QLinMask d q4m mv ^^^ wedgeQMask d l1' mv
                  have hpair : ∀ a b : Fin d, a ≠ b →
                      anfCoeffAt ({a, b} : Finset (Fin d)) P =
                        boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d l3 (l1' ^^^ l4)) a b) := by
                    intro a b hab
                    rw [show P = _ + _ from rfl, map_add,
                        (quad_lin_prod_anf q4m qothm l1' l2').2.2 a b hab,
                        (cubic_prod_anf q4m l3 l4).2.2 a b hab, ← boolToZ2_xor, ← quadBit_xor]
                    congr 1
                    have h1 := quadBit_deg2QLin_xor d q4m l2' l3 a b
                    have h2 : quadBit d (wedgeQMask d l1' l2' ^^^ wedgeQMask d l3 l4) a b =
                        quadBit d (wedgeQMask d l1' mv ^^^ wedgeQMask d l3 (l1' ^^^ l4)) a b := by
                      rw [quadBit_xor, quadBit_xor, quadBit_wedgeQMask, quadBit_wedgeQMask,
                          quadBit_wedgeQMask, quadBit_wedgeQMask]
                      simp only [mv, Nat.testBit_xor]
                      have hx : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool,
                          xor (xor (a1 && b2) (b1 && a2)) (xor (a3 && b4) (b3 && a4)) =
                          xor (xor (a1 && (b2 ^^ b3)) (b1 && (a2 ^^ a3))) (xor (a3 && (b1 ^^ b4)) (b3 && (a1 ^^ a4))) := by decide
                      exact hx _ _ _ _ _ _ _ _
                    simp only [r0, quadBit_xor] at h1 h2 ⊢
                    rw [← h1]
                    have hre : ∀ q4o do1' d2' d3 w12 w34 y1 y2 : Bool, xor w12 w34 = xor y1 y2 →
                        xor (xor (xor (xor q4o do1') d2') w12) (xor d3 w34) =
                        xor (xor (xor (xor q4o do1') (xor d2' d3)) y1) y2 := by decide
                    exact hre _ _ _ _ _ _ _ _ h2
                  have halt := altMat_add_r0_eq_one_wedge hP_p2 hP_alt hpair
                  have h0z : linForm (maskOfNat d 0) = 0 := by
                    have : maskOfNat d 0 = 0 := by funext j; simp [maskOfNat, boolToZ2]
                    rw [this, linForm_zero]
                  rw [h0z, zero_mul, add_zero, ← quadFunOfMask_xor, Nat.xor_comm (qCombMask qms (natOfMask mf))] at halt
                  have hmf_ok' : checkB23InPacked d (packMatOfMask d q4m) (packMatOfMask d r0) (packMatOfMask d (qCombMask qms (natOfMask mf))) = true := by
                    simpa [r0, q_oth, qothm, q4] using hmf_ok
                  exact checkB23InPacked_sound hd16 hmf_ok' hdeg3_4 halt
            · -- Branch 3-out (`q4 ∉ {q1, q2, q1 ^^^ q2}`):
              rw [ite_eq_right hin] at hent
              rw [Bool.and_eq_true] at hent
              set t_abs := c2 • quadFunOfMask d q1m + c1 • quadFunOfMask d q2m + c3 • quadFunOfMask d q4m
              have ht_mem : t_abs ∈ trapV qms tb :=
                Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hq1_mem) (Submodule.smul_mem _ _ hq2_mem))
                  (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb u4))
              obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
              apply hret
              obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
              set P := (quadFunOfMask d q1m + linForm (maskOfNat d l1)) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
                       linForm (maskOfNat d l3) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
              have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
                have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
                    aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                             c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
                  funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
                  simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
                  rw [h2] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
                  calc ((quadFunOfMask d q1m z + linForm (maskOfNat d l1) z) * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                        linForm (maskOfNat d l3) z * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
                       quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                      = (g z + (linForm (maskOfNat d l3) z + c3) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4)) +
                        (c2 * quadFunOfMask d q1m z + c1 * quadFunOfMask d q2m z + c3 * quadFunOfMask d q4m z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                        (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                         c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by
                          simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
                    _ = (f z + (c2 * quadFunOfMask d q1m z + c1 * quadFunOfMask d q2m z + c3 * quadFunOfMask d q4m z)) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
                    _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
                    _ = aff_f z + _ := by ring_nf; simp [h2z]
                rw [hrew]
                refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
              have hP_p2 : P ∈ polySubspace d 2 := by
                have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
                  rw [add_assoc, f2fun_add_self, add_zero]
                rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
              have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
                have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
                rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
              have hsol : ∀ t : ℕ, tripleValidNat d t = true →
                  (∑ j : Fin (3 * d), boolToZ2 ((deg3Row3Packed d (packMatOfMask d q2m) (packMatOfMask d q1m) (packMatOfMask d q4m) t).testBit j.val) *
                    maskOfNat (3 * d) (pack3 d l1 l2 l3) j) =
                  boolToZ2 (deg3QQBitPacked (packMatOfMask d q1m) (packMatOfMask d q2m) t) := by
                intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
                have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
                have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
                have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
                have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
                rw [deg3Row3Packed_eq hd16 ha hb hc, deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row3 hl1_lt hl2_lt ht']
                have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
                  simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
                    Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
                have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
                rw [show P = _ + _ from rfl, map_add,
                    (quad_lin_prod_anf q1m q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
                    (cubic_prod_anf q4m l3 l4).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
                apply congrArg boolToZ2
                have hb0 : xor (xor (xor (deg3QQBit d q1m q2m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q2m l1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d q1m l2 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d q4m l3 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) = false :=
                  boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
                have hdec : ∀ a b c d' : Bool, xor (xor (xor a b) c) d' = false → xor (xor b c) d' = a := by decide
                exact hdec _ _ _ _ hb0
              generalize hrw : rref = rw0 at hent
              cases rw0 with
              | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (3 * d) (pack3 d l1 l2 l3)) hsol _ hent.1)
              | solved fv part ker pivs =>
                  rcases rrefWitFast_sound _ _ _ (maskOfNat (3 * d) (pack3 d l1 l2 l3)) hsol _ hent.1 with ⟨c, hnat⟩
                  rw [natOfMask_maskOfNat (pack3_lt hl1_lt hl2_lt hl3_lt)] at hnat
                  have hc_ok := forAllAff_sound hent.2 c.val
                  rw [← hnat, (blockMask_pack3 hl1_lt hl2_lt hl3_lt).1, (blockMask_pack3 hl1_lt hl2_lt hl3_lt).2.1,
                      (blockMask_pack3 hl1_lt hl2_lt hl3_lt).2.2, Bool.or_eq_true] at hc_ok
                  rcases hc_ok with hz | hpool
                  · rcases hdeg3_4 with ⟨a, b, c', hab, hac, hbc, htrue⟩
                    rw [checkDeg3ZeroPacked_sound hd16 hz hab hac hbc] at htrue; exact absurd htrue (by decide)
                  · simp only [deg2QLinPacked_eq_deg2QLinMask, wedgeQMaskFast_eq] at hpool
                    set r0 := (q1m &&& q2m) ^^^ deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q1m l2 ^^^ deg2QLinMask d q4m l3 ^^^ wedgeQMask d l1 l2
                    have hpair : ∀ a b : Fin d, a ≠ b →
                        anfCoeffAt ({a, b} : Finset (Fin d)) P = boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d l3 l4) a b) := by
                      intro a b hab
                      rw [show P = _ + _ from rfl, map_add,
                          (quad_lin_prod_anf q1m q2m l1 l2).2.2 a b hab, (cubic_prod_anf q4m l3 l4).2.2 a b hab,
                          ← boolToZ2_xor, ← quadBit_xor]
                      congr 1; simp only [r0, quadBit_xor]
                      cases quadBit d (q1m &&& q2m) a b <;> cases quadBit d (deg2QLinMask d q2m l1) a b <;>
                        cases quadBit d (deg2QLinMask d q1m l2) a b <;> cases quadBit d (deg2QLinMask d q4m l3) a b <;>
                        cases quadBit d (wedgeQMask d l1 l2) a b <;> cases quadBit d (wedgeQMask d l3 l4) a b <;> rfl
                    have hker := localTPoolFast_sound htb (checkLocalTList_implies hpool) (altMat_add_r0_eq_one_wedge hP_p2 hP_alt hpair)
                    rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f
        · -- Branch 4 (`h` is 2-plane `(i3, i4)`): prove `(i3, i4) ∈ planesB` via single-pass `checkTrapSig4_sound`!
          set q3 := basisMask tb.qtBasis i3; set q4 := basisMask tb.qtBasis i4
          set q3m := qCombMask qms q3; set q4m := qCombMask qms q4
          have hsum_p3 : g + (quadFunOfMask d q3m + linForm (maskOfNat d l3) + constFun c3) *
              (quadFunOfMask d q4m + linForm (maskOfNat d l4) + constFun c4) ∈ polySubspace d 3 := by
            rw [← hxy_eq, hL]
            exact polySubspace_mono (by omega) (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA)
          have hseq := sig4Packed_eq_of_sum_poly3 hd16 hok.hquadsValid hsum_p3
          have hmem_pB : (i3, i4) ∈ planesB :=
            checkTrapSig4_sound hd16 hok.hsigTree hlookup hi3_pos h34 h45 hi3_lt hi4_lt hseq
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_pB
          have hzm : (planesB[idx], prof.b4Wits[idx]'(hb4_len.symm ▸ hidx_lt)) ∈ planesB.zip prof.b4Wits := by
            rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt, hb4_len], by simp⟩
          have hent := List.all_eq_true.mp hb4_all _ hzm
          rcases heq_e : prof.b4Wits[idx]'(hb4_len.symm ▸ hidx_lt) with ⟨rref, tIdxs⟩
          rw [hidx_eq, heq_e] at hent
          dsimp only at hent
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hent
          rcases hent with ⟨⟨⟨hq34, hq3_ne0⟩, hq4_ne0⟩, hbranch⟩
          set inter := [q1, q2, q1 ^^^ q2].filter (fun x => x == q3 || x == q4 || x == (q3 ^^^ q4))
          by_cases hi3_eq : inter.length = 3
          · -- Branch 4-3 (`inter.length == 3`):
            rw [ite_eq_left hi3_eq] at hbranch
            rw [Bool.and_eq_true] at hbranch
            have hlen3 : inter.length = 3 := hi3_eq
            have hsub : ∀ x ∈ [q1, q2, q1 ^^^ q2], x ∈ inter := by
              have heq_f : inter = [q1, q2, q1 ^^^ q2] :=
                List.Sublist.eq_of_length (List.filter_sublist) (by simp [hlen3])
              intro x hx; rw [heq_f]; exact hx
            have hq1_in : q1 = q3 ∨ q1 = q4 ∨ q1 = q3 ^^^ q4 := by
              have := (List.mem_filter.mp (hsub q1 (by simp))).2
              simp only [Bool.or_eq_true, beq_iff_eq] at this; tauto
            have hq2_in : q2 = q3 ∨ q2 = q4 ∨ q2 = q3 ^^^ q4 := by
              have := (List.mem_filter.mp (hsub q2 (by simp))).2
              simp only [Bool.or_eq_true, beq_iff_eq] at this; tauto
            obtain ⟨l3', l4', hl3'_lt, hl4'_lt, c3', c4', hreb⟩ :=
              rebasis_plane_prod (d := d) (qms := qms) hq1_in hq2_in hq12 (l₁ := l3) (l₂ := l4) (c₁ := c3) (c₂ := c4)
            rw [hreb] at hxy_eq
            set t_abs := (c2 + c4') • quadFunOfMask d q1m + (c1 + c3') • quadFunOfMask d q2m
            have ht_mem : t_abs ∈ trapV qms tb :=
              Submodule.add_mem _ (Submodule.smul_mem _ _ hq1_mem) (Submodule.smul_mem _ _ hq2_mem)
            obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
            apply hret
            obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
            set P := (quadFunOfMask d q1m + linForm (maskOfNat d l1)) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
                     (quadFunOfMask d q1m + linForm (maskOfNat d l3')) * (quadFunOfMask d q2m + linForm (maskOfNat d l4'))
            have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
              have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
                  aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                           c4' • linForm (maskOfNat d l3') + c3' • linForm (maskOfNat d l4') + (c3' * c4') • (1 : F2Fun d)) := by
                funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
                simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
                rw [h2] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
                calc ((quadFunOfMask d q1m z + linForm (maskOfNat d l1) z) * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                      (quadFunOfMask d q1m z + linForm (maskOfNat d l3') z) * (quadFunOfMask d q2m z + linForm (maskOfNat d l4') z)) +
                     quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                    = (g z + (quadFunOfMask d q1m z + linForm (maskOfNat d l3') z + c3') * (quadFunOfMask d q2m z + linForm (maskOfNat d l4') z + c4')) +
                      ((c2 + c4') * quadFunOfMask d q1m z + (c1 + c3') * quadFunOfMask d q2m z) + quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                      (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                       c4' * linForm (maskOfNat d l3') z + c3' * linForm (maskOfNat d l4') z + c3' * c4') := by
                        simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
                  _ = (f z + ((c2 + c4') * quadFunOfMask d q1m z + (c1 + c3') * quadFunOfMask d q2m z)) +
                      quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
                  _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                      quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
                  _ = aff_f z + _ := by ring_nf; simp [h2z]
              rw [hrew]
              refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
            have hP_p2 : P ∈ polySubspace d 2 := by
              have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
                rw [add_assoc, f2fun_add_self, add_zero]
              rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
            have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
              have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
              rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
            set m1 := l1 ^^^ l3'; set m2 := l2 ^^^ l4'
            have hm1_lt : m1 < 2 ^ d := Nat.xor_lt_two_pow hl1_lt hl3'_lt
            have hm2_lt : m2 < 2 ^ d := Nat.xor_lt_two_pow hl2_lt hl4'_lt
            have hsol : ∀ t : ℕ, tripleValidNat d t = true →
                (∑ j : Fin (2 * d), boolToZ2 ((deg3Row2Packed d (packMatOfMask d q2m) (packMatOfMask d q1m) t).testBit j.val) *
                  maskOfNat (2 * d) (pack2 d m1 m2) j) = boolToZ2 false := by
              intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
              have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
              have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
              have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
              have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
              rw [deg3Row2Packed_eq hd16 ha hb hc, sum_deg3Row2 hm1_lt ht']
              have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
                simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
                  Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
              have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
              rw [show P = _ + _ from rfl, map_add,
                  (quad_lin_prod_anf q1m q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
                  (quad_lin_prod_anf q1m q2m l3' l4').2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
              apply congrArg boolToZ2
              have hb0 : xor (xor (xor (deg3QQBit d q1m q2m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q2m l1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                  (deg3QLinBit d q1m l2 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                  (xor (xor (deg3QQBit d q1m q2m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q2m l3' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                  (deg3QLinBit d q1m l4' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)) = false :=
                boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
              rw [deg3QLinBit_xor_lin, deg3QLinBit_xor_lin]
              have hdec : ∀ a b1 b2 c1 c2 : Bool,
                  xor (xor (xor a b1) c1) (xor (xor a b2) c2) = false → xor (xor b1 b2) (xor c1 c2) = false := by decide
              exact hdec _ _ _ _ _ hb0
            generalize hrw : rref = rw0 at hbranch
            cases rw0 with
            | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d m1 m2)) hsol _ hbranch.1)
            | solved fv part ker pivs =>
                rcases rrefWitFast_sound _ _ _ (maskOfNat (2 * d) (pack2 d m1 m2)) hsol _ hbranch.1 with ⟨c, hnat⟩
                rw [natOfMask_maskOfNat (pack2_lt hm1_lt hm2_lt)] at hnat
                have hc_ok := forAllAff_sound hbranch.2 c.val
                rw [← hnat, (blockMask_pack2 hm1_lt hm2_lt).1, (blockMask_pack2 hm1_lt hm2_lt).2, Bool.or_eq_true] at hc_ok
                rcases hc_ok with hm0 | hpool
                · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hm0
                  have hdec_eq : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
                  have hl13 : l1 = l3' := by
                    apply Nat.eq_of_testBit_eq; intro k
                    have hk := congrArg (fun x => x.testBit k) hm0.1
                    simp only [m1, Nat.testBit_xor, Nat.zero_testBit] at hk
                    exact hdec_eq _ _ hk
                  have hl24 : l2 = l4' := by
                    apply Nat.eq_of_testBit_eq; intro k
                    have hk := congrArg (fun x => x.testBit k) hm0.2
                    simp only [m2, Nat.testBit_xor, Nat.zero_testBit] at hk
                    exact hdec_eq _ _ hk
                  have hP0 : P = 0 := by simp only [P, ← hl13, ← hl24]; exact f2fun_add_self _
                  rw [hP0, zero_add] at hP_aff
                  rw [hf'_eq]; exact Submodule.mem_sup_left (Submodule.add_mem _ hP_aff haff_f)
                · simp only [deg2QLinPacked_eq_deg2QLinMask] at hpool
                  set r0 := deg2QLinMask d q2m m1 ^^^ deg2QLinMask d q1m m2
                  have hpair : ∀ a b : Fin d, a ≠ b →
                      anfCoeffAt ({a, b} : Finset (Fin d)) P =
                        boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d m1 (l2 ^^^ m2) ^^^ wedgeQMask d m2 l1) a b) := by
                    intro a b hab
                    rw [show P = _ + _ from rfl, map_add,
                        (quad_lin_prod_anf q1m q2m l1 l2).2.2 a b hab,
                        (quad_lin_prod_anf q1m q2m l3' l4').2.2 a b hab, ← boolToZ2_xor, ← quadBit_xor]
                    congr 1
                    have h1 := quadBit_deg2QLin_xor d q2m l1 l3' a b
                    have h2 := quadBit_deg2QLin_xor d q1m l2 l4' a b
                    have h3 : quadBit d (wedgeQMask d l1 l2 ^^^ wedgeQMask d l3' l4') a b =
                        quadBit d (wedgeQMask d m1 (l2 ^^^ m2) ^^^ wedgeQMask d m2 l1) a b := by
                      rw [quadBit_xor, quadBit_xor, quadBit_wedgeQMask, quadBit_wedgeQMask,
                          quadBit_wedgeQMask, quadBit_wedgeQMask]
                      simp only [m1, m2, Nat.testBit_xor]
                      have hx : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool,
                          xor (xor (a1 && b2) (b1 && a2)) (xor (a3 && b4) (b3 && a4)) =
                          xor (xor ((a1 ^^ a3) && (b2 ^^ (b2 ^^ b4))) ((b1 ^^ b3) && (a2 ^^ (a2 ^^ a4))))
                              (xor ((a2 ^^ a4) && b1) ((b2 ^^ b4) && a1)) := by decide
                      exact hx _ _ _ _ _ _ _ _
                    simp only [r0, quadBit_xor] at h1 h2 h3 ⊢
                    rw [← h1, ← h2]
                    have hre : ∀ q12 d1 d3' d2 d4' w12 w34 y1 y2 : Bool, xor w12 w34 = xor y1 y2 →
                        xor (xor (xor (xor q12 d1) d2) w12) (xor (xor (xor q12 d3') d4') w34) =
                        xor (xor (xor (xor d1 d3') (xor d2 d4')) y1) y2 := by decide
                    exact hre _ _ _ _ _ _ _ _ _ h3
                  have hker := localTPoolFast_sound htb (checkLocalTList_implies hpool) (altMat_add_r0_eq_two_wedges hP_p2 hP_alt hpair)
                  rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f
          · by_cases hi1_eq : inter.length = 1
            · -- Branch 4-1 (`inter.length == 1`):
              rw [ite_eq_right hi3_eq, ite_eq_left hi1_eq] at hbranch
              set qa := inter.headD 0
              set qb := if q1 = qa then q2 else q1
              set qd := if q3 = qa then q4 else q3
              set qam := qCombMask qms qa; set qbm := qCombMask qms qb; set qdm := qCombMask qms qd
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbranch
              rcases hbranch with ⟨⟨⟨hqab, hqad⟩, hrref⟩, hbody⟩
              have hlen1 : inter.length = 1 := hi1_eq
              have hqa_mem : qa ∈ inter := by
                cases hi : inter with
                | nil => simp [hi] at hlen1
                | cons x xs => simp [qa, hi]
              have hqa_A : qa = q1 ∨ qa = q2 ∨ qa = q1 ^^^ q2 := by
                have := (List.mem_filter.mp hqa_mem).1; simp at this; exact this
              have hqa_B : qa = q3 ∨ qa = q4 ∨ qa = q3 ^^^ q4 := by
                have := (List.mem_filter.mp hqa_mem).2; simp only [Bool.or_eq_true, beq_iff_eq] at this; tauto
              have hqb_A : qb = q1 ∨ qb = q2 ∨ qb = q1 ^^^ q2 := by simp only [qb]; split_ifs <;> simp
              have hqd_B : qd = q3 ∨ qd = q4 ∨ qd = q3 ^^^ q4 := by simp only [qd]; split_ifs <;> simp
              obtain ⟨l1', l2', hl1'_lt, hl2'_lt, c1', c2', hrebA⟩ :=
                rebasis_plane_prod (d := d) (qms := qms) hqa_A hqb_A hqab (l₁ := l1) (l₂ := l2) (c₁ := c1) (c₂ := c2)
              obtain ⟨l3', l4', hl3'_lt, hl4'_lt, c3', c4', hrebB⟩ :=
                rebasis_plane_prod (d := d) (qms := qms) hqa_B hqd_B hqad (l₁ := l3) (l₂ := l4) (c₁ := c3) (c₂ := c4)
              rw [hrebB] at hxy_eq
              have hqa_trap : quadFunOfMask d qam ∈ trapV qms tb := by
                rcases hqa_A with h1 | h2 | h3
                · rw [show qam = q1m from congrArg (qCombMask qms) h1]; exact hq1_mem
                · rw [show qam = q2m from congrArg (qCombMask qms) h2]; exact hq2_mem
                · rw [show qam = qCombMask qms (q1 ^^^ q2) from congrArg (qCombMask qms) h3,
                      qCombMask_xor, quadFunOfMask_xor]; exact Submodule.add_mem _ hq1_mem hq2_mem
              have hqb_trap : quadFunOfMask d qbm ∈ trapV qms tb := by
                simp only [qb, qbm]; split_ifs; exact hq2_mem; exact hq1_mem
              have hqd_trap : quadFunOfMask d qdm ∈ trapV qms tb := by
                simp only [qd, qdm]; split_ifs
                · exact quadFunOfMask_basisMask_mem_trapV qms tb i4
                · exact quadFunOfMask_basisMask_mem_trapV qms tb i3
              set t_abs := (c2' + c4') • quadFunOfMask d qam + c1' • quadFunOfMask d qbm + c3' • quadFunOfMask d qdm
              have ht_mem : t_abs ∈ trapV qms tb :=
                Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hqa_trap) (Submodule.smul_mem _ _ hqb_trap))
                  (Submodule.smul_mem _ _ hqd_trap)
              obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
              apply hret
              obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
              set P := (quadFunOfMask d qam + linForm (maskOfNat d l1')) * (quadFunOfMask d qbm + linForm (maskOfNat d l2')) +
                       (quadFunOfMask d qam + linForm (maskOfNat d l3')) * (quadFunOfMask d qdm + linForm (maskOfNat d l4'))
              have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
                have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
                    aff_f + (c2' • linForm (maskOfNat d l1') + c1' • linForm (maskOfNat d l2') + (c1' * c2') • (1 : F2Fun d) +
                             c4' • linForm (maskOfNat d l3') + c3' • linForm (maskOfNat d l4') + (c3' * c4') • (1 : F2Fun d)) := by
                  funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z; have h4 := congrFun hrebA z
                  simp only [g, P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 h4 ⊢
                  rw [h2, h4] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
                  calc ((quadFunOfMask d qam z + linForm (maskOfNat d l1') z) * (quadFunOfMask d qbm z + linForm (maskOfNat d l2') z) +
                        (quadFunOfMask d qam z + linForm (maskOfNat d l3') z) * (quadFunOfMask d qdm z + linForm (maskOfNat d l4') z)) +
                       quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                      = ((quadFunOfMask d qam z + linForm (maskOfNat d l1') z + c1') * (quadFunOfMask d qbm z + linForm (maskOfNat d l2') z + c2') +
                         (quadFunOfMask d qam z + linForm (maskOfNat d l3') z + c3') * (quadFunOfMask d qdm z + linForm (maskOfNat d l4') z + c4')) +
                        ((c2' + c4') * quadFunOfMask d qam z + c1' * quadFunOfMask d qbm z + c3' * quadFunOfMask d qdm z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                        (c2' * linForm (maskOfNat d l1') z + c1' * linForm (maskOfNat d l2') z + c1' * c2' +
                         c4' * linForm (maskOfNat d l3') z + c3' * linForm (maskOfNat d l4') z + c3' * c4') := by ring_nf; simp [h2z]
                    _ = (f z + ((c2' + c4') * quadFunOfMask d qam z + c1' * quadFunOfMask d qbm z + c3' * quadFunOfMask d qdm z)) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
                    _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
                    _ = aff_f z + _ := by ring_nf; simp [h2z]
                rw [hrew]
                refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
              have hP_p2 : P ∈ polySubspace d 2 := by
                have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
                  rw [add_assoc, f2fun_add_self, add_zero]
                rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
              have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
                have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
                rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
              set m2 := l2' ^^^ l4'
              have hm2_lt : m2 < 2 ^ d := Nat.xor_lt_two_pow hl2'_lt hl4'_lt
              have hsol : ∀ t : ℕ, tripleValidNat d t = true →
                  (∑ j : Fin (3 * d), boolToZ2 ((deg3Row3Packed d (packMatOfMask d qam) (packMatOfMask d qbm) (packMatOfMask d qdm) t).testBit j.val) *
                    maskOfNat (3 * d) (pack3 d m2 l1' l3') j) =
                  boolToZ2 (xor (deg3QQBitPacked (packMatOfMask d qam) (packMatOfMask d qbm) t)
                                (deg3QQBitPacked (packMatOfMask d qam) (packMatOfMask d qdm) t)) := by
                intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
                have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
                have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
                have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
                have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
                rw [deg3Row3Packed_eq hd16 ha hb hc, deg3QQBitPacked_eq hd16 ha hb hc,
                    deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row3 hm2_lt hl1'_lt ht']
                have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
                  simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
                    Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
                have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
                rw [show P = _ + _ from rfl, map_add,
                    (quad_lin_prod_anf qam qbm l1' l2').2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
                    (quad_lin_prod_anf qam qdm l3' l4').2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
                apply congrArg boolToZ2
                have hb0 : xor (xor (xor (deg3QQBit d qam qbm ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d qbm l1' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d qam l2' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (xor (xor (deg3QQBit d qam qdm ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d qdm l3' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d qam l4' ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)) = false :=
                  boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
                rw [deg3QLinBit_xor_lin]
                have hdec : ∀ a1 a2 b1 b2 c1 c2 : Bool,
                    xor (xor (xor a1 b1) c1) (xor (xor a2 b2) c2) = false →
                    xor (xor (xor c1 c2) b1) b2 = xor a1 a2 := by decide
                exact hdec _ _ _ _ _ _ hb0
              generalize hrw : rref = rw0 at hrref hbody
              cases rw0 with
              | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (3 * d) (pack3 d m2 l1' l3')) hsol _ hrref)
              | solved fv part ker pivs =>
                  rcases rrefWitFast_sound _ _ _ (maskOfNat (3 * d) (pack3 d m2 l1' l3')) hsol _ hrref with ⟨c, hnat⟩
                  rw [natOfMask_maskOfNat (pack3_lt hm2_lt hl1'_lt hl3'_lt)] at hnat
                  have hc_ok := forAllAff_sound hbody c.val
                  simp only [deg2QLinPacked_eq_deg2QLinMask, wedgeQMaskFast_eq] at hc_ok
                  rw [← hnat, (blockMask_pack3 hm2_lt hl1'_lt hl3'_lt).1, (blockMask_pack3 hm2_lt hl1'_lt hl3'_lt).2.1,
                      (blockMask_pack3 hm2_lt hl1'_lt hl3'_lt).2.2] at hc_ok
                  set r0 := (qam &&& qbm) ^^^ (qam &&& qdm) ^^^ deg2QLinMask d qam m2 ^^^
                    deg2QLinMask d qbm l1' ^^^ deg2QLinMask d qdm l3' ^^^ wedgeQMask d l1' m2
                  have hpair : ∀ a b : Fin d, a ≠ b →
                      anfCoeffAt ({a, b} : Finset (Fin d)) P =
                        boolToZ2 (quadBit d (r0 ^^^ wedgeQMask d (l1' ^^^ l3') l4') a b) := by
                    intro a b hab
                    rw [show P = _ + _ from rfl, map_add,
                        (quad_lin_prod_anf qam qbm l1' l2').2.2 a b hab,
                        (quad_lin_prod_anf qam qdm l3' l4').2.2 a b hab, ← boolToZ2_xor, ← quadBit_xor]
                    congr 1
                    have h1 := quadBit_deg2QLin_xor d qam l2' l4' a b
                    have h2 : quadBit d (wedgeQMask d l1' l2' ^^^ wedgeQMask d l3' l4') a b =
                        quadBit d (wedgeQMask d l1' m2 ^^^ wedgeQMask d (l1' ^^^ l3') l4') a b := by
                      rw [quadBit_xor, quadBit_xor, quadBit_wedgeQMask, quadBit_wedgeQMask,
                          quadBit_wedgeQMask, quadBit_wedgeQMask]
                      simp only [m2, Nat.testBit_xor]
                      have hx : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : Bool,
                          xor (xor (a1 && b2) (b1 && a2)) (xor (a3 && b4) (b3 && a4)) =
                          xor (xor (a1 && (b2 ^^ b4)) (b1 && (a2 ^^ a4))) (xor ((a1 ^^ a3) && b4) ((b1 ^^ b3) && a4)) := by decide
                      exact hx _ _ _ _ _ _ _ _
                    simp only [r0, quadBit_xor] at h1 h2 ⊢
                    rw [← h1]
                    have hre : ∀ qab qad da2' da4' db1 dd3 w12 w34 y1 y2 : Bool, xor w12 w34 = xor y1 y2 →
                        xor (xor (xor (xor qab db1) da2') w12) (xor (xor (xor qad dd3) da4') w34) =
                        xor (xor (xor (xor (xor (xor qab qad) (xor da2' da4')) db1) dd3) y1) y2 := by decide
                    exact hre _ _ _ _ _ _ _ _ _ _ h2
                  have hker := localTPoolFast_sound htb (checkLocalTList_implies hc_ok) (altMat_add_r0_eq_one_wedge hP_p2 hP_alt hpair)
                  rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f
            · -- Branch 4-0 (disjoint / general 2-planes — ZERO per-solution witnesses!):
              rw [ite_eq_right hi3_eq, ite_eq_right hi1_eq] at hbranch
              rw [Bool.and_eq_true] at hbranch
              set t_abs := c2 • quadFunOfMask d q1m + c1 • quadFunOfMask d q2m +
                           c4 • quadFunOfMask d q3m + c3 • quadFunOfMask d q4m
              have ht_mem : t_abs ∈ trapV qms tb :=
                Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hq1_mem)
                  (Submodule.smul_mem _ _ hq2_mem)) (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb i3)))
                  (Submodule.smul_mem _ _ (quadFunOfMask_basisMask_mem_trapV qms tb i4))
              obtain ⟨hf'A, hret⟩ := absorb_trapV_term hfA ht_mem
              apply hret
              obtain ⟨mf, aff_f, haff_f, hf'_eq⟩ := ambientSubspace_quadMapOfMasks_decomp hf'A
              set P := (quadFunOfMask d q1m + linForm (maskOfNat d l1)) * (quadFunOfMask d q2m + linForm (maskOfNat d l2)) +
                       (quadFunOfMask d q3m + linForm (maskOfNat d l3)) * (quadFunOfMask d q4m + linForm (maskOfNat d l4))
              have hP_aff : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ affineSubspace d := by
                have hrew : P + quadFunOfMask d (qCombMask qms (natOfMask mf)) =
                    aff_f + (c2 • linForm (maskOfNat d l1) + c1 • linForm (maskOfNat d l2) + (c1 * c2) • (1 : F2Fun d) +
                             c4 • linForm (maskOfNat d l3) + c3 • linForm (maskOfNat d l4) + (c3 * c4) • (1 : F2Fun d)) := by
                  funext z; have h1 := congrFun hL z; have h2 := congrFun hxy_eq z; have h3 := congrFun hf'_eq z
                  simp only [P, t_abs, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun, Pi.one_apply] at h1 h2 h3 ⊢
                  rw [h2] at h1; have h2z : (2 : ZMod 2) = 0 := rfl
                  calc ((quadFunOfMask d q1m z + linForm (maskOfNat d l1) z) * (quadFunOfMask d q2m z + linForm (maskOfNat d l2) z) +
                        (quadFunOfMask d q3m z + linForm (maskOfNat d l3) z) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z)) +
                       quadFunOfMask d (qCombMask qms (natOfMask mf)) z
                      = (g z + (quadFunOfMask d q3m z + linForm (maskOfNat d l3) z + c3) * (quadFunOfMask d q4m z + linForm (maskOfNat d l4) z + c4)) +
                        (c2 * quadFunOfMask d q1m z + c1 * quadFunOfMask d q2m z + c4 * quadFunOfMask d q3m z + c3 * quadFunOfMask d q4m z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z +
                        (c2 * linForm (maskOfNat d l1) z + c1 * linForm (maskOfNat d l2) z + c1 * c2 +
                         c4 * linForm (maskOfNat d l3) z + c3 * linForm (maskOfNat d l4) z + c3 * c4) := by
                          simp only [g, Pi.mul_apply, Pi.add_apply, constFun]; ring_nf; simp [h2z]
                    _ = (f z + (c2 * quadFunOfMask d q1m z + c1 * quadFunOfMask d q2m z + c4 * quadFunOfMask d q3m z + c3 * quadFunOfMask d q4m z)) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h1]
                    _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) z + aff_f z) +
                        quadFunOfMask d (qCombMask qms (natOfMask mf)) z + _ := by rw [h3]
                    _ = aff_f z + _ := by ring_nf; simp [h2z]
                rw [hrew]
                refine Submodule.add_mem _ haff_f (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (one_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
                  (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (one_mem_affineSubspace _)))
              have hP_p2 : P ∈ polySubspace d 2 := by
                have hrew : P = (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) + quadFunOfMask d (qCombMask qms (natOfMask mf)) := by
                  rw [add_assoc, f2fun_add_self, add_zero]
                rw [hrew]; exact Submodule.add_mem _ (affineSubspace_le_polySubspace (by decide) hP_aff) (quadFunOfMask_mem_polySubspace _ _)
              have hP_alt : altMat P = altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) := by
                have h0 : altMat (P + quadFunOfMask d (qCombMask qms (natOfMask mf))) = 0 := altMat_eq_zero_of_affine hP_aff
                rw [altMat_add] at h0; ext i j; exact z2_eq_of_add_zero (congrFun (congrFun h0 i) j)
              have hsol : ∀ t : ℕ, tripleValidNat d t = true →
                  (∑ j : Fin (4 * d), boolToZ2 ((deg3Row4Packed d (packMatOfMask d q2m) (packMatOfMask d q1m) (packMatOfMask d q4m) (packMatOfMask d q3m) t).testBit j.val) *
                    maskOfNat (4 * d) (pack4 d l1 l2 l3 l4) j) =
                  boolToZ2 (xor (deg3QQBitPacked (packMatOfMask d q1m) (packMatOfMask d q2m) t)
                                (deg3QQBitPacked (packMatOfMask d q3m) (packMatOfMask d q4m) t)) := by
                intro t ht; obtain ⟨ha, hb, hc, h01, h02, h12⟩ := tripleValidNat_elim ht
                have hab : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t1 t, hb⟩ := fun h => h01 (congrArg Fin.val h)
                have hac : (⟨t0 t, ha⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h02 (congrArg Fin.val h)
                have hbc : (⟨t1 t, hb⟩ : Fin d) ≠ ⟨t2 t, hc⟩ := fun h => h12 (congrArg Fin.val h)
                have ht' : tripleValid (⟨t0 t, ha⟩, ⟨t1 t, hb⟩, ⟨t2 t, hc⟩) = true := decide_eq_true ⟨hab, hac, hbc⟩
                rw [deg3Row4Packed_eq hd16 ha hb hc, deg3QQBitPacked_eq hd16 ha hb hc,
                    deg3QQBitPacked_eq hd16 ha hb hc, sum_deg3Row4 hl1_lt hl2_lt hl3_lt ht']
                have hcard : 2 < ({(⟨t0 t, ha⟩ : Fin d), ⟨t1 t, hb⟩, ⟨t2 t, hc⟩} : Finset (Fin d)).card := by
                  simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
                    Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
                have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hP_p2
                rw [show P = _ + _ from rfl, map_add,
                    (quad_lin_prod_anf q1m q2m l1 l2).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc,
                    (quad_lin_prod_anf q3m q4m l3 l4).2.1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ hab hac hbc] at h0
                apply congrArg boolToZ2
                have hb0 : xor (xor (xor (deg3QQBit d q1m q2m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q2m l1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d q1m l2 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (xor (xor (deg3QQBit d q3m q4m ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩) (deg3QLinBit d q4m l3 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩))
                    (deg3QLinBit d q3m l4 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩)) = false :=
                  boolToZ2_inj (by rw [boolToZ2_xor]; exact h0)
                have hdec : ∀ a1 a2 b1 c1 b2 c2 : Bool,
                    xor (xor (xor a1 b1) c1) (xor (xor a2 b2) c2) = false →
                    xor (xor (xor b1 c1) b2) c2 = xor a1 a2 := by decide
                exact hdec _ _ _ _ _ _ hb0
              generalize hrw : rref = rw0 at hbranch
              cases rw0 with
              | inconsistent comb => exact False.elim (rrefWitFast_sound _ _ _ (maskOfNat (4 * d) (pack4 d l1 l2 l3 l4)) hsol _ hbranch.1)
              | solved fv part ker pivs =>
                  rcases rrefWitFast_sound _ _ _ (maskOfNat (4 * d) (pack4 d l1 l2 l3 l4)) hsol _ hbranch.1 with ⟨c, hnat⟩
                  rw [natOfMask_maskOfNat (pack4_lt hl1_lt hl2_lt hl3_lt hl4_lt)] at hnat
                  have hc_ok := forAllAff_sound hbranch.2 c.val
                  simp only [deg2QLinPacked_eq_deg2QLinMask, wedgeQMaskFast_eq] at hc_ok
                  rw [← hnat, (blockMask_pack4 hl1_lt hl2_lt hl3_lt hl4_lt).1,
                      (blockMask_pack4 hl1_lt hl2_lt hl3_lt hl4_lt).2.1,
                      (blockMask_pack4 hl1_lt hl2_lt hl3_lt hl4_lt).2.2.1,
                      (blockMask_pack4 hl1_lt hl2_lt hl3_lt hl4_lt).2.2.2] at hc_ok
                  set r0 := (q1m &&& q2m) ^^^ (q3m &&& q4m) ^^^ deg2QLinMask d q2m l1 ^^^ deg2QLinMask d q1m l2 ^^^
                    deg2QLinMask d q4m l3 ^^^ deg2QLinMask d q3m l4 ^^^ wedgeQMask d l1 l2 ^^^ wedgeQMask d l3 l4
                  have hpass : (tb.q0Perp.any (fun T => pairDot d T r0) || tb.qtCompT.all (fun T => !(pairDot d T r0))) = true := by
                    rw [Bool.or_eq_true] at hc_ok ⊢
                    rcases hc_ok with hc | hp
                    · right; rw [List.all_eq_true] at hc ⊢
                      intro T hTm; have h1 := hc T hTm
                      unfold pairDot; rwa [parity64_eq_parityBits hc64 (and_lt_two_pow_left (hok.hqtCompLt T hTm))] at h1
                    · left; rw [List.any_eq_true] at hp ⊢
                      rcases hp with ⟨T, hTm, hTp⟩
                      refine ⟨T, hTm, ?_⟩
                      unfold pairDot; rwa [parity64_eq_parityBits hc64 (and_lt_two_pow_left (hok.hq0PerpLt T hTm))] at hTp
                  have halt_r0 : altMat (quadFunOfMask d (qCombMask qms (natOfMask mf))) = altMat (quadFunOfMask d r0) := by
                    rw [← hP_alt]
                    apply altMat_eq_of_anfCoeffAt_pair hP_p2 (quadFunOfMask_mem_polySubspace _ _)
                    intro a b hab
                    rw [show P = _ + _ from rfl, map_add,
                        (quad_lin_prod_anf q1m q2m l1 l2).2.2 a b hab,
                        (quad_lin_prod_anf q3m q4m l3 l4).2.2 a b hab,
                        anfCoeffAt_pair_quadFunOfMask hab, ← boolToZ2_xor, ← quadBit_xor]
                    congr 1; simp only [r0, quadBit_xor]
                    have hre : ∀ q12 q34 d1 d2 d3 d4 w12 w34 : Bool,
                        xor (xor (xor (xor q12 d1) d2) w12) (xor (xor (xor q34 d3) d4) w34) =
                        xor (xor (xor (xor (xor (xor (xor q12 q34) d1) d2) d3) d4) w12) w34 := by decide
                    exact hre _ _ _ _ _ _ _ _
                  have hker := q0Perp_and_qtCompT_sound hok.hq0Perp hok.hqtComp halt_r0 hpass
                  rw [hf'_eq]; exact mem_trapV_of_inDualKernel htb (natOfMask_lt mf) hker haff_f

/-! ### Section 5d: Unified `GenZeroSATCert` & Top-Level `isOneSlackSealed_of_genZeroSATCert` -/

/-- One cubic profile entry for `q2 = basisMask qstarB u`: either a single whole-`q2` trap (Tiers 1 & 2)
or a Tier-3 per-`l1` split table (`entries.size = (1 <<< (dm+1)) - 1`). -/
inductive CubicEntryData (dm : ℕ) where
  | whole (trapIdx : ℕ) (prof : CubicProfData dm)
  | splitL1 (entries : Array (Option (ℕ × FixedL1ProfData dm)))

def checkCubicEntry {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (traps : Array (TrapBaseData dm r₁))
    (q2 : ℕ) : CubicEntryData dm → Bool
  | .whole trapIdx prof =>
      if h : trapIdx < traps.size then checkCubicProf qms traps[trapIdx] q2 prof else false
  | .splitL1 entries =>
      let d := dm + 1
      (d ≤ 16) &&
      forceNat (qCombMask qms q2) fun q2m =>
      forceNat (packMatOfMaskFast d q2m) fun M2 =>
      (entries.size == (1 <<< d) - 1) &&
      allBelow ((1 <<< d) - 1) (fun off =>
        let l1 := off + 1
        match entries.getD off none with
        | none => checkDeg3ZeroPacked d M2 l1
        | some ⟨trapIdx, prof⟩ =>
            if h : trapIdx < traps.size then checkFixedL1Prof qms traps[trapIdx] q2 l1 prof else false)

def checkPlaneEntry {dm r₁ : ℕ} (qms : Fin r₁ → ℕ) (traps : Array (TrapBaseData dm r₁))
    (q1 q2 trapIdx : ℕ) (prof : PlaneProfData dm) : Bool :=
  if h : trapIdx < traps.size then checkPlaneProf qms traps[trapIdx] q1 q2 prof else false

def checkCanonPlanesCov (kA : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  let n := 1 <<< kA
  (List.range (n - 1)).all (fun o1 =>
    let i1 := o1 + 1
    (List.range n).all (fun i2 =>
      !(decide (i1 < i2 && i2 < (i1 ^^^ i2))) || pairs.contains (i1, i2)))

/-- **Unified General Zero-SAT Certificate (`GenZeroSATCert`)** covering ALL 38 remaining orbits:
23 Shared-`Q_trap` non-clean Tier-1 + 13 Tier-2 `profile_qtrap` + 2 Tier-3 `l1_refined_qtrap`! -/
structure GenZeroSATCert (dm r₁ : ℕ) (qms : Fin r₁ → ℕ) where
  case1 : Case1Cert (dm + 1) r₁ qms
  hBounds : ∀ r : Fin r₁, qms r < 2 ^ ((dm + 1) * ((dm + 1) - 1) / 2)
  traps : Array (TrapBaseData dm r₁)
  hTraps : ∀ i : Fin traps.size, checkTrapBase qms (case1.qstarBasis.map Prod.fst) traps[i] = true
  cubicEntries : Array (CubicEntryData dm)
  hCubicLen : cubicEntries.size = (1 <<< case1.qstarBasis.length) - 1
  hCubics : ∀ i : Fin cubicEntries.size,
    checkCubicEntry qms traps
      (basisMask (fun j : Fin case1.qstarBasis.length => (case1.qstarBasis[j]).1) (i.val + 1))
      cubicEntries[i] = true
  planeEntries : Array (ℕ × ℕ × ℕ × PlaneProfData dm)
  hPlanesCov : checkCanonPlanesCov case1.qstarBasis.length
    (planeEntries.toList.map (fun e => (e.1, e.2.1))) = true
  hPlanes : ∀ i : Fin planeEntries.size,
    let e := planeEntries[i]
    let qstarB : Fin case1.qstarBasis.length → ℕ := fun j => (case1.qstarBasis[j]).1
    checkPlaneEntry qms traps (basisMask qstarB e.1) (basisMask qstarB e.2.1) e.2.2.1 e.2.2.2 = true

private theorem certVstar_decomp {dm r₁ : ℕ} {qms : Fin r₁ → ℕ} (case1 : Case1Cert (dm + 1) r₁ qms)
    {y : F2Fun (dm + 1)} (hy : y ∈ certVstar case1) :
    let qstarB : Fin case1.qstarBasis.length → ℕ := fun j => (case1.qstarBasis[j]).1
    ∃ u : ℕ, u < 2 ^ case1.qstarBasis.length ∧ ∃ aff ∈ affineSubspace (dm + 1),
      y = quadFunOfMask (dm + 1) (qCombMask qms (basisMask qstarB u)) + aff := by
  intro qstarB
  rcases Submodule.mem_sup.mp hy with ⟨a, ha, q, hq, rfl⟩
  have hspan : ∀ f ∈ Submodule.span (ZMod 2)
      { g : F2Fun (dm + 1) | ∃ m : Fin (2 ^ r₁), inDualKernel r₁ case1.qstarChecks m.val = true ∧
          g = quadFunOfMask (dm + 1) (qCombMask qms m.val) },
      ∃ u : ℕ, u < 2 ^ case1.qstarBasis.length ∧ f = quadFunOfMask (dm + 1) (qCombMask qms (basisMask qstarB u)) := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨coeff, hcm⟩ := case1.hQstarSpan m hm
      refine ⟨coeff.val, coeff.isLt, ?_⟩
      rw [hcm, listXorComb_eq_basisMask]
      congr 2; unfold basisMask
      have hlen : (case1.qstarBasis.map Prod.fst).length = case1.qstarBasis.length := List.length_map ..
      have hfr : ∀ n m (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ),
          (∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) →
          (List.finRange n).foldl (fun acc j => if coeff.val.testBit j.val then acc ^^^ f j else acc) 0 =
          (List.finRange m).foldl (fun acc j => if coeff.val.testBit j.val then acc ^^^ g j else acc) 0 := by
        intro n m h; subst h; intro f g hfg
        have hfg' : f = g := funext fun j => hfg j.val j.isLt
        rw [hfg']
      exact hfr _ _ hlen _ _ (fun i hi => by simp [qstarB])
    · exact ⟨0, Nat.two_pow_pos _, by rw [basisMask_zero, qCombMask_zero, quadFunOfMask_zero]⟩
    · rintro _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ ^^^ u₂, Nat.xor_lt_two_pow hu₁ hu₂, by rw [basisMask_xor, qCombMask_xor, quadFunOfMask_xor]⟩
    · rintro c _ _ ⟨u, hu, rfl⟩
      rcases z2_eq_0_or_1 c with rfl | rfl
      · exact ⟨0, Nat.two_pow_pos _, by simp [basisMask_zero, qCombMask_zero, quadFunOfMask_zero]⟩
      · exact ⟨u, hu, by simp⟩
  obtain ⟨u, hu, rfl⟩ := hspan q hq
  exact ⟨u, hu, a, ha, add_comm _ _⟩

/-- **MAIN THEOREM (`isOneSlackSealed_of_genZeroSATCert`):**
Any orbit carrying a valid `GenZeroSATCert` is unconditionally **One-Slack Sealed**! -/
theorem isOneSlackSealed_of_genZeroSATCert {dm r₁ : ℕ} {qms : Fin r₁ → ℕ}
    (cert : GenZeroSATCert dm r₁ qms) :
    IsOneSlackSealed (ambientSubspace (quadMapOfMasks (d := dm + 1) qms)) := by
  set d := dm + 1
  set A := ambientSubspace (quadMapOfMasks (d := d) qms)
  set qstarB : Fin cert.case1.qstarBasis.length → ℕ := fun j => (cert.case1.qstarBasis[j]).1
  obtain ⟨hProper, hCase1⟩ := case1_sealed_of_cert cert.case1 cert.hBounds
  refine ⟨le_sup_left, ambientSubspace_quadMapOfMasks_le_polySubspace qms, hProper, ?_⟩
  intro u hu v hv hg_notA
  by_cases hg_p2 : u * v ∈ polySubspace d 2
  · exact hCase1 u hu v hv hg_notA hg_p2
  · rw [rk2Closure_eq_certVstar cert.case1] at hu hv
    obtain ⟨uu, huu, aff_u, haff_u, rfl⟩ := certVstar_decomp cert.case1 hu
    obtain ⟨uv, huv, aff_v, haff_v, rfl⟩ := certVstar_decomp cert.case1 hv
    rcases prod_mem_decomp huu huv haff_u haff_v hg_p2 with
      ⟨u₀, hu₀_pos, hu₀_lt, l1, l2, hl1_lt, hl2_lt, c1, c2, hprod_eq, hdeg3⟩ |
      ⟨i1, i2, hi1_pos, h12, h23, hi1_lt, hi2_lt, l1, l2, hl1_lt, hl2_lt, c1, c2, hprod_eq⟩
    · -- Cubic escape gate `u₀ ∈ 1..2^kA-1`:
      rw [hprod_eq] at hg_p2 ⊢
      have hidx_lt : u₀ - 1 < cert.cubicEntries.size := by
        rw [cert.hCubicLen, Nat.one_shiftLeft]; omega
      have hcub := cert.hCubics ⟨u₀ - 1, hidx_lt⟩
      dsimp only [Fin.getElem_fin] at hcub
      rw [show u₀ - 1 + 1 = u₀ by omega] at hcub
      cases hent : cert.cubicEntries[u₀ - 1] with
      | whole trapIdx prof =>
          rw [hent] at hcub; unfold checkCubicEntry at hcub; dsimp only at hcub
          split_ifs at hcub with ht_lt
          have htb := cert.hTraps ⟨trapIdx, ht_lt⟩
          have hq2_mem := quadFun_qstar_mem_trapV htb u₀
          obtain ⟨_, hTF, hTL⟩ := cubicProf_sound htb hq2_mem hl1_lt hl2_lt hdeg3 hcub
          exact oneSlack_step_of_trap htb cert.hBounds hg_p2 hTF hTL
      | splitL1 entries =>
          rw [hent] at hcub; unfold checkCubicEntry at hcub; dsimp only at hcub
          simp only [forceNat_eq, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hcub
          rcases hcub with ⟨hd16, _, hall⟩
          have hl1_pos : 0 < l1 := by
            by_contra h0; have hl10 : l1 = 0 := by omega
            rcases hdeg3 with ⟨a, b, c, _, _, _, htrue⟩
            rw [hl10, deg3QLinBit_zero_lin] at htrue; exact absurd htrue (by decide)
          have hoff_lt : l1 - 1 < (1 <<< d) - 1 := by rw [Nat.one_shiftLeft]; dsimp only [d]; omega
          have hl1_chk := allBelow_eq_true.mp hall (l1 - 1) hoff_lt
          rw [show l1 - 1 + 1 = l1 by omega] at hl1_chk
          cases he : entries.getD (l1 - 1) none with
          | none =>
              rw [he] at hl1_chk
              rw [packMatOfMaskFast_eq hd16] at hl1_chk
              rcases hdeg3 with ⟨a, b, c, hab, hac, hbc, htrue⟩
              have h0 := checkDeg3ZeroPacked_sound hd16 hl1_chk hab hac hbc
              exact absurd htrue (by simpa using h0)
          | some p =>
              rcases p with ⟨trapIdx, prof⟩
              rw [he] at hl1_chk; dsimp only at hl1_chk; split_ifs at hl1_chk with ht_lt
              have htb := cert.hTraps ⟨trapIdx, ht_lt⟩
              have hq2_mem := quadFun_qstar_mem_trapV htb u₀
              obtain ⟨_, hTF, hTL⟩ := fixedL1Prof_sound htb hq2_mem hl1_lt hl2_lt hdeg3 hl1_chk
              exact oneSlack_step_of_trap htb cert.hBounds hg_p2 hTF hTL
    · -- 2-Plane escape gate `(i1, i2)` with `0 < i1 < i2 < i1 ^^^ i2`:
      rw [hprod_eq] at hg_p2 ⊢
      have hcov := cert.hPlanesCov; unfold checkCanonPlanesCov at hcov; dsimp only at hcov
      have ho1 : i1 - 1 ∈ List.range ((1 <<< cert.case1.qstarBasis.length) - 1) := by
        rw [List.mem_range, Nat.one_shiftLeft]; omega
      have h1 := List.all_eq_true.mp hcov (i1 - 1) ho1
      rw [show i1 - 1 + 1 = i1 by omega] at h1
      have h2 := List.all_eq_true.mp h1 i2 (by rw [List.mem_range, Nat.one_shiftLeft]; exact hi2_lt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', h12, h23, decide_true, Bool.and_self,
        Bool.true_eq_false, false_or, List.contains_iff_mem, List.mem_map] at h2
      rcases h2 with ⟨e, he_mem, he_eq⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := Array.mem_toList_iff.mp he_mem |> fun h =>
        List.getElem_of_mem (Array.mem_toList_iff.mpr h)
      have hidx_size : idx < cert.planeEntries.size := by simpa using hidx_lt
      have hpl := cert.hPlanes ⟨idx, hidx_size⟩
      dsimp only [Fin.getElem_fin] at hpl
      have he_get : cert.planeEntries[idx]'hidx_size = e := by simpa using hidx_eq
      rw [he_get] at hpl
      rcases e with ⟨e1, e2, trapIdx, prof⟩
      rcases Prod.mk.inj he_eq with ⟨rfl, rfl⟩
      unfold checkPlaneEntry at hpl; dsimp only at hpl
      split_ifs at hpl with ht_lt
      have htb := cert.hTraps ⟨trapIdx, ht_lt⟩
      have hq1_mem := quadFun_qstar_mem_trapV htb e1
      have hq2_mem := quadFun_qstar_mem_trapV htb e2
      obtain ⟨hTF, hTL⟩ := planeProf_sound htb hq1_mem hq2_mem hl1_lt hl2_lt hg_p2 hpl
      exact oneSlack_step_of_trap htb cert.hBounds hg_p2 hTF hTL

end MulMCFiniteLadder.Mul5.GenZeroSATEngine
