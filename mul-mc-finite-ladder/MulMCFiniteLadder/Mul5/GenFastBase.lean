module

public import MulMCFiniteLadder.Mul5.ZeroSATBase

/-!
# Wave 36D — Packed-`ℕ` Kernel Accelerator (`Mul5GenFastBase`)

Pure kernel-sound packed-`ℕ` / CBV acceleration layer for `Mul5GenZeroSATEngine`:
1. Call-by-value forcing (`forceNat`, `forceNatList`, `allBelow`, `anyBelow`) so Lean 4's
   call-by-name kernel never re-evaluates intermediate bitmasks inside tight loops.
2. 6-step SWAR bit parity `parity64` (exact equality with `parityBits n` for `n ≤ 64`, `z < 2^n`).
3. Packed `d × d` (`d ≤ 16`) alternating matrices as single `ℕ` (16 bits per row):
   `packMatOfMask`, `basisPackedMats`, `packMatComb`, `packMatOfMaskFast`, so XOR of two entire
   9×9 matrices is ONE `Nat.xor` instruction and `(i, j)` lookup is ONE `Nat.testBit`.
4. Linear-in-`w` star-mask degree-2 bilinear product `deg2QLinPacked stars q w = q &&& deg2AllMask w`
   and sequential-pair `wedgeQMaskFast`.
5. Packed 3-tuples (`a + 16*b + 256*c`) and 4-tuples (`a + 16*b + 256*c + 4096*e`) eliminating all
   `Fin d` tuple elaboration overhead in certificates.
6. Packed Pfaffian rank-≥4 / rank-≥6 / kernel checkers (`hasPf4Packed`, `findPf4Packed`, `pf6Packed`,
   `outMfsPacked`).
7. Single-pass shared `SigTree` + `bloomMask` pruned MSB-down canonical 2-plane `sig4` validator
   (`checkTrapSig4`), reducing `kB = 8` 155-plane verification from ~145s to ~0.9s.
8. Balanced `TPoolTree` (`O(log N)` heap-indexed lookup) and packed `checkTypeFDeg4Packed`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul5.GenFastBase

open scoped BigOperators Matrix
open MulMCFiniteLadder.Mul5.Core
open MulMCFiniteLadder.Mul5.ZeroSATBase


/-- Linear combination `⊕_{j : u.testBit j} B j` over a `k`-element basis `B : Fin k → ℕ`. -/
def basisMaskFast {k : ℕ} (B : Fin k → ℕ) (u : ℕ) : ℕ :=
  (List.finRange k).foldl (fun acc j => if u.testBit j.val then acc ^^^ B j else acc) 0

/-! ## Section 1: CBV Forcing, Structural Countdown Loops, & 6-Op SWAR Parity -/

/-- Call-by-value `ℕ` forcing: reduces `n` to WHNF before substituting into `f`. -/
def forceNat {β : Type} (n : ℕ) (f : ℕ → β) : β :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {β : Type} (n : ℕ) (f : ℕ → β) : forceNat n f = f n := by
  cases n <;> rfl

/-- Call-by-value `List ℕ` forcing. -/
def forceNatList {β : Type} (l : List ℕ) (f : List ℕ → β) : β :=
  match l with
  | [] => f []
  | x :: xs => forceNat x (fun x' => forceNatList xs (fun xs' => f (x' :: xs')))

theorem forceNatList_eq {β : Type} (l : List ℕ) (f : List ℕ → β) : forceNatList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [forceNatList, forceNat_eq, ih]

/-- Structural countdown `∀ i < n, p i = true` (zero `List.range` allocation!). -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allBelow k p

theorem allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
      simp only [allBelow, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hk, hlt⟩ i hi
        by_cases h : i = k
        · subst h; exact hk
        · exact hlt i (by omega)
      · intro h
        exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

/-- Structural countdown `∃ i < n, p i = true`. -/
def anyBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => p k || anyBelow k p

theorem anyBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    anyBelow n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ k ih =>
      simp only [anyBelow, Bool.or_eq_true, ih]
      constructor
      · rintro (hk | ⟨i, hi, hp⟩)
        · exact ⟨k, by omega, hk⟩
        · exact ⟨i, by omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        by_cases h : i = k
        · subst h; exact Or.inl hp
        · exact Or.inr ⟨i, by omega, hp⟩

/-- 6-op SWAR bit parity for any `< 2^64` natural number. -/
def parity64 (z : ℕ) : Bool :=
  forceNat (z ^^^ (z >>> 32)) fun a =>
  forceNat (a ^^^ (a >>> 16)) fun b =>
  forceNat (b ^^^ (b >>> 8)) fun c =>
  forceNat (c ^^^ (c >>> 4)) fun d =>
  forceNat (d ^^^ (d >>> 2)) fun e =>
  ((e ^^^ (e >>> 1)) &&& 1) == 1

private theorem parityBits_double (k z : ℕ) :
    parityBits (2 * k) z = parityBits k (z ^^^ (z >>> k)) := by
  apply boolToZ2_inj
  rw [parityBits_eq_sum, parityBits_eq_sum]
  have hcast : ∀ f : Fin (2 * k) → ZMod 2,
      (∑ j : Fin (2 * k), f j) =
        (∑ j : Fin k, f ⟨j.val, by omega⟩) + (∑ j : Fin k, f ⟨k + j.val, by omega⟩) := fun f => by
    have h1 := Fin.sum_univ_add (a := k) (b := k) (fun j : Fin (k + k) => f ⟨j.val, by omega⟩)
    have h2 : (∑ j : Fin (2 * k), f j) = ∑ j : Fin (k + k), f ⟨j.val, by omega⟩ :=
      Finset.sum_nbij (fun j => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [h2, h1]; rfl
  rw [hcast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, boolToZ2_xor]

private theorem parityBits_eq_of_lt {n m z : ℕ} (hz : z < 2 ^ n) (hnm : n ≤ m) :
    parityBits n z = parityBits m z := by
  apply boolToZ2_inj
  rw [parityBits_eq_sum, parityBits_eq_sum]
  have hcast : (∑ j : Fin m, boolToZ2 (z.testBit j.val)) =
      ∑ j : Fin m, if j.val < n then boolToZ2 (z.testBit j.val) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < n
    · simp [hj]
    · have hge : n ≤ j.val := by omega
      have h0 : z.testBit j.val = false :=
        Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by omega) hge))
      simp [hj, h0, boolToZ2]
  rw [hcast, ← Finset.sum_filter]
  refine (Finset.sum_nbij (fun j : Fin n => (⟨j.val, by omega⟩ : Fin m))
    (fun j _ => by simp [j.isLt])
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun y hy => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨⟨y.val, hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
    (fun _ _ => rfl))

theorem parity64_eq_parityBits {n z : ℕ} (hn : n ≤ 64) (hz : z < 2 ^ n) :
    parity64 z = parityBits n z := by
  rw [parityBits_eq_of_lt hz hn]
  unfold parity64
  simp only [forceNat_eq]
  have hstep : ∀ (x : ℕ), ((x &&& 1) == 1) = parityBits 1 x := fun x => by
    have h1 : parityBits 1 x = x.testBit 0 := by unfold parityBits; simp [List.range_succ]
    rw [h1, Nat.and_one_is_mod, Nat.testBit_zero]
    cases h : x % 2 with
    | zero => simp
    | succ k =>
        have hk : k = 0 := by have := Nat.mod_lt x (by decide : 0 < 2); omega
        subst hk; simp
  rw [hstep]
  conv_rhs =>
    rw [show (64 : ℕ) = 2 * 32 by decide, parityBits_double,
        show (32 : ℕ) = 2 * 16 by decide, parityBits_double,
        show (16 : ℕ) = 2 * 8 by decide, parityBits_double,
        show (8 : ℕ) = 2 * 4 by decide, parityBits_double,
        show (4 : ℕ) = 2 * 2 by decide, parityBits_double,
        show (2 : ℕ) = 2 * 1 by decide, parityBits_double]

theorem and_lt_two_pow_left {a b k : ℕ} (ha : a < 2 ^ k) : a &&& b < 2 ^ k := by
  exact Nat.lt_of_le_of_lt (Nat.and_le_left) ha

theorem and_lt_two_pow_right {a b k : ℕ} (hb : b < 2 ^ k) : a &&& b < 2 ^ k := by
  exact Nat.lt_of_le_of_lt (Nat.and_le_right) hb

/-! ## Section 2: Packed 3-Tuples & 4-Tuples (`ℕ` Encoding) -/

/-- Unpack 4-bit nibbles `0..3` of a packed tuple `ℕ`. -/
@[inline] def t0 (t : ℕ) : ℕ := t &&& 15
@[inline] def t1 (t : ℕ) : ℕ := (t >>> 4) &&& 15
@[inline] def t2 (t : ℕ) : ℕ := (t >>> 8) &&& 15
@[inline] def t3 (t : ℕ) : ℕ := (t >>> 12) &&& 15

def tripleValidNat (d t : ℕ) : Bool :=
  (t0 t < d) && (t1 t < d) && (t2 t < d) &&
  (t0 t != t1 t) && (t0 t != t2 t) && (t1 t != t2 t)

theorem tripleValidNat_elim {d t : ℕ} (h : tripleValidNat d t = true) :
    t0 t < d ∧ t1 t < d ∧ t2 t < d ∧ t0 t ≠ t1 t ∧ t0 t ≠ t2 t ∧ t1 t ≠ t2 t := by
  unfold tripleValidNat at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def quadValidNat (d q : ℕ) : Bool :=
  (t0 q < d) && (t1 q < d) && (t2 q < d) && (t3 q < d) &&
  (t0 q != t1 q) && (t0 q != t2 q) && (t0 q != t3 q) &&
  (t1 q != t2 q) && (t1 q != t3 q) && (t2 q != t3 q)

theorem quadValidNat_elim {d q : ℕ} (h : quadValidNat d q = true) :
    t0 q < d ∧ t1 q < d ∧ t2 q < d ∧ t3 q < d ∧
    t0 q ≠ t1 q ∧ t0 q ≠ t2 q ∧ t0 q ≠ t3 q ∧
    t1 q ≠ t2 q ∧ t1 q ≠ t3 q ∧ t2 q ≠ t3 q := by
  unfold quadValidNat at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
         h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Section 3: Packed `ℕ` Alternating Matrices (16 Bits per Row, `d ≤ 16`) -/

theorem altRowNat_lt (d qm : ℕ) (i : Fin d) : altRowNat d qm i < 2 ^ d := by
  unfold altRowNat
  have hf : ∀ (l : List (Fin d)) (init : ℕ), init < 2 ^ d →
      l.foldl (fun acc j => if quadBit d qm i j then acc ^^^ (1 <<< j.val) else acc) init < 2 ^ d := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons j js ih =>
        intro init hi; rw [List.foldl_cons]; apply ih
        split_ifs
        · refine Nat.xor_lt_two_pow hi ?_
          rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt
        · exact hi
  exact hf _ 0 (Nat.two_pow_pos d)

theorem altRowNat_xor_fast (d q₁ q₂ : ℕ) (i : Fin d) :
    altRowNat d (q₁ ^^^ q₂) i = altRowNat d q₁ i ^^^ altRowNat d q₂ i := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < d
  · rw [Nat.testBit_xor, show t = (⟨t, ht⟩ : Fin d).val from rfl,
        testBit_altRowNat, testBit_altRowNat, testBit_altRowNat, quadBit_xor]
  · rw [Nat.testBit_xor,
        Nat.testBit_lt_two_pow ((altRowNat_lt d _ i).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow ((altRowNat_lt d _ i).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow ((altRowNat_lt d _ i).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

theorem altRowNat_zero (d : ℕ) (i : Fin d) : altRowNat d 0 i = 0 := by
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
  by_cases ht : t < d
  · rw [show t = (⟨t, ht⟩ : Fin d).val from rfl, testBit_altRowNat, quadBit_zero]
  · exact Nat.testBit_lt_two_pow ((altRowNat_lt d 0 i).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Pack a `d × d` (`d ≤ 16`) alternating matrix into ONE `ℕ` (16 bits per row). -/
def packMatOfMask (d qm : ℕ) : ℕ :=
  (List.finRange d).foldl (fun acc i => acc ^^^ (altRowNat d qm i <<< (i.val * 16))) 0

theorem testBit_packMatOfMask_general {d qm : ℕ} (hd : d ≤ 16) (t : ℕ) :
    (packMatOfMask d qm).testBit t =
      if hi : t / 16 < d then
        if hj : t % 16 < d then quadBit d qm ⟨t / 16, hi⟩ ⟨t % 16, hj⟩ else false
      else false := by
  unfold packMatOfMask
  have hfold : ∀ (l : List (Fin d)) (init : ℕ), l.Nodup →
      (l.foldl (fun acc i => acc ^^^ (altRowNat d qm i <<< (i.val * 16))) init).testBit t =
      xor (init.testBit t)
        (if hi : t / 16 < d then
          if hj : t % 16 < d then
            decide ((⟨t / 16, hi⟩ : Fin d) ∈ l) && quadBit d qm ⟨t / 16, hi⟩ ⟨t % 16, hj⟩
          else false
        else false) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
        intro init hnd; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, Nat.testBit_xor, Nat.testBit_shiftLeft]
        have hstep : (decide (r.val * 16 ≤ t) && (altRowNat d qm r).testBit (t - r.val * 16)) =
            (if hi : t / 16 < d then
              if hj : t % 16 < d then
                decide ((⟨t / 16, hi⟩ : Fin d) = r) && quadBit d qm ⟨t / 16, hi⟩ ⟨t % 16, hj⟩
              else false
            else false) := by
          by_cases hdiv : t / 16 = r.val
          · have hge : r.val * 16 ≤ t := by omega
            have hsub : t - r.val * 16 = t % 16 := by omega
            have hi : t / 16 < d := hdiv ▸ r.isLt
            simp only [hge, decide_true, Bool.true_and, hsub, hi, ↓reduceDIte]
            have hreq : (⟨t / 16, hi⟩ : Fin d) = r := Fin.ext hdiv
            simp only [hreq, decide_true, Bool.true_and]
            by_cases hj : t % 16 < d
            · simp only [hj, ↓reduceDIte]
              exact testBit_altRowNat d qm r ⟨t % 16, hj⟩
            · simp only [hj, ↓reduceDIte]
              exact Nat.testBit_lt_two_pow ((altRowNat_lt d qm r).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          · have hrhs : (if hi : t / 16 < d then
                if hj : t % 16 < d then
                  decide ((⟨t / 16, hi⟩ : Fin d) = r) && quadBit d qm ⟨t / 16, hi⟩ ⟨t % 16, hj⟩
                else false
              else false) = false := by
              split_ifs with hi hj
              · have : (⟨t / 16, hi⟩ : Fin d) ≠ r := fun h => hdiv (congrArg Fin.val h)
                simp [this]
              · rfl
              · rfl
            rw [hrhs]
            by_cases hge : r.val * 16 ≤ t
            · have hgt16 : d ≤ t - r.val * 16 := by omega
              have h0 : (altRowNat d qm r).testBit (t - r.val * 16) = false :=
                Nat.testBit_lt_two_pow ((altRowNat_lt d qm r).trans_le (Nat.pow_le_pow_right (by omega) hgt16))
              simp [hge, h0]
            · simp [hge]
        rw [hstep]
        split_ifs with hi hj
        · by_cases heq : (⟨t / 16, hi⟩ : Fin d) = r
          · subst heq; simp [hnd.1]
          · simp [heq]
        · simp
        · simp
  rw [hfold (List.finRange d) 0 (List.nodup_finRange d)]
  simp only [Nat.zero_testBit, Bool.false_xor]
  split_ifs with hi hj
  · simp [List.mem_finRange]
  · rfl
  · rfl

theorem testBit_packMatOfMask {d qm : ℕ} (hd : d ≤ 16) (i j : Fin d) :
    (packMatOfMask d qm).testBit (i.val * 16 + j.val) = quadBit d qm i j := by
  rw [testBit_packMatOfMask_general hd]
  have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
  have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
  have hi : (i.val * 16 + j.val) / 16 < d := by have := i.isLt; omega
  have hj : (i.val * 16 + j.val) % 16 < d := by have := j.isLt; omega
  simp only [hi, hj, ↓reduceDIte]
  congr 1 <;> exact Fin.ext (by assumption)

theorem row_packMatOfMask {d qm : ℕ} (hd : d ≤ 16) (i : Fin d) :
    ((packMatOfMask d qm >>> (i.val * 16)) &&& 65535) = altRowNat d qm i := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
      show (65535 : ℕ) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < d
  · have ht16 : t < 16 := by omega
    simp only [ht16, decide_true, Bool.and_true]
    rw [show t = (⟨t, ht⟩ : Fin d).val from rfl, testBit_packMatOfMask hd i ⟨t, ht⟩, testBit_altRowNat]
  · by_cases ht16 : t < 16
    · simp only [ht16, decide_true, Bool.and_true]
      rw [testBit_packMatOfMask_general hd]
      have hmod : (i.val * 16 + t) % 16 = t := by omega
      have hnot : ¬ (i.val * 16 + t) % 16 < d := by omega
      have h0 : (altRowNat d qm i).testBit t = false :=
        Nat.testBit_lt_two_pow ((altRowNat_lt d qm i).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]
      by_cases hi : (i.val * 16 + t) / 16 < d
      · simp only [hi, hnot, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
    · have h0 : (altRowNat d qm i).testBit t = false :=
        Nat.testBit_lt_two_pow ((altRowNat_lt d qm i).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [ht16, h0]

theorem packMatOfMask_xor {d : ℕ} (hd : d ≤ 16) (q₁ q₂ : ℕ) :
    packMatOfMask d (q₁ ^^^ q₂) = packMatOfMask d q₁ ^^^ packMatOfMask d q₂ := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, testBit_packMatOfMask_general hd,
      testBit_packMatOfMask_general hd, testBit_packMatOfMask_general hd]
  split_ifs
  · exact quadBit_xor d q₁ q₂ _ _
  · rfl
  · rfl

theorem packMatOfMask_zero {d : ℕ} (hd : d ≤ 16) : packMatOfMask d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_packMatOfMask_general hd, Nat.zero_testBit]
  split_ifs
  · exact quadBit_zero d _ _
  · rfl
  · rfl

/-- Precompute the `r₁` basis packed alternating matrices (ONLY `r₁` calls to `packMatOfMask`!). -/
def basisPackedMats {r₁ : ℕ} (d : ℕ) (qms : Fin r₁ → ℕ) : List ℕ :=
  (List.finRange r₁).map (fun r => packMatOfMask d (qms r))

def packMatCombGo : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | b :: bs, m, k, acc =>
      if m.testBit k then forceNat (acc ^^^ b) (packMatCombGo bs m (k + 1))
      else packMatCombGo bs m (k + 1) acc

/-- O(`r₁`) XOR combination of precomputed packed matrices. -/
def packMatComb (bmats : List ℕ) (m : ℕ) : ℕ :=
  packMatCombGo bmats m 0 0

theorem packMatComb_eq {d r₁ : ℕ} (hd : d ≤ 16) (qms : Fin r₁ → ℕ) (m : ℕ) :
    packMatComb (basisPackedMats d qms) m = packMatOfMask d (qCombMask qms m) := by
  unfold packMatComb basisPackedMats qCombMask
  have hgo : ∀ (l : List (Fin r₁)) (k accQ : ℕ),
      (∀ (i : ℕ) (hi : i < l.length), (l[i]).val = k + i) →
      packMatCombGo (l.map fun r => packMatOfMask d (qms r)) m k (packMatOfMask d accQ) =
      packMatOfMask d (l.foldl (fun acc r => if m.testBit r.val then acc ^^^ qms r else acc) accQ) := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons r rs ih =>
        intro k accQ hidx
        have hrk : r.val = k := by have := hidx 0 (by simp); simpa using this
        have hrs : ∀ (i : ℕ) (hi : i < rs.length), (rs[i]).val = (k + 1) + i := fun i hi => by
          have := hidx (i + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this; omega
        simp only [List.map_cons, packMatCombGo, List.foldl_cons, hrk]
        cases m.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (k + 1) accQ hrs
        · simp only [↓reduceIte, forceNat_eq, ← packMatOfMask_xor hd]
          exact ih (k + 1) (accQ ^^^ qms r) hrs
  have hfr : ∀ (i : ℕ) (hi : i < (List.finRange r₁).length), ((List.finRange r₁)[i]).val = 0 + i := by
    intro i hi; simp
  simpa [packMatOfMask_zero hd] using hgo (List.finRange r₁) 0 0 hfr

/-- Fast O(d²) `packMatOfMask` without `pairIdx` divisions (sequential pair index `p`). -/
def packMatInner (qm row : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, p, acc => (p, acc)
  | rem + 1, j, p, acc =>
      if qm.testBit p then
        forceNat (acc ^^^ (1 <<< (row * 16 + j)) ^^^ (1 <<< (j * 16 + row)))
          (packMatInner qm row rem (j + 1) (p + 1))
      else packMatInner qm row rem (j + 1) (p + 1) acc

def packMatOuter (d qm : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | i' + 1, off, acc =>
      let row := d - 2 - i'
      let res := packMatInner qm row (i' + 1) (row + 1) off acc
      packMatOuter d qm i' res.1 res.2

def packMatOfMaskFast (d qm : ℕ) : ℕ :=
  if d == 0 then 0 else packMatOuter d qm (d - 1) 0 0

private theorem pairIdx_succ_j (d i j : ℕ) (hij : i < j) :
    pairIdx d i (j + 1) = pairIdx d i j + 1 := by
  unfold pairIdx; omega

private theorem pairIdx_row_start (d i : ℕ) (hi : i + 1 < d) :
    pairIdx d (i + 1) (i + 2) = pairIdx d i (d - 1) + 1 := by
  unfold pairIdx
  have h1 := Nat.mul_div_cancel' (pairIdx_row_start_even d i (by omega))
  have h2 := Nat.mul_div_cancel' (pairIdx_row_start_even d (i + 1) (by omega))
  have hstep : (i + 1) * (2 * d - (i + 1) - 1) = i * (2 * d - i - 1) + 2 * (d - i - 1) := by
    have hd : d = i + 1 + (d - i - 1) := by omega
    generalize d - i - 1 = t at hd ⊢; subst hd
    have ha : 2 * (i + 1 + t) - (i + 1) - 1 = i + 2 * t := by omega
    have hb : 2 * (i + 1 + t) - i - 1 = i + 1 + 2 * t := by omega
    rw [ha, hb]; ring
  omega

theorem packMatOfMaskFast_eq {d qm : ℕ} (hd : d ≤ 16) :
    packMatOfMaskFast d qm = packMatOfMask d qm := by
  cases d with
  | zero => simp [packMatOfMaskFast, packMatOfMask]
  | succ dm =>
      set d := dm + 1
      have hinner : ∀ (row rem j p acc : ℕ), row < j → j + rem = d → p = pairIdx d row j →
          let res := packMatInner qm row rem j p acc
          res.1 = p + rem ∧
          ∀ t, res.2.testBit t = xor (acc.testBit t)
            (if t / 16 = row ∧ j ≤ t % 16 ∧ t % 16 < d then
               qm.testBit (pairIdx d row (t % 16))
             else if t % 16 = row ∧ j ≤ t / 16 ∧ t / 16 < d then
               qm.testBit (pairIdx d row (t / 16))
             else false) := by
        intro row rem; induction rem with
        | zero =>
            intro j p acc _ hj _
            refine ⟨by simp [packMatInner], fun t => ?_⟩
            simp only [packMatInner]
            split_ifs with h1 h2
            · omega
            · omega
            · simp
        | succ r ih =>
            intro j p acc hlt hj hp
            have hlt1 : row < j + 1 := by omega
            have hj1 : j + 1 + r = d := by omega
            have hp1 : p + 1 = pairIdx d row (j + 1) := by rw [hp, pairIdx_succ_j d row j hlt]
            have hstep : ∀ acc',
                (packMatInner qm row r (j + 1) (p + 1) acc').1 = p + 1 + r ∧
                ∀ t, (packMatInner qm row r (j + 1) (p + 1) acc').2.testBit t =
                  xor (acc'.testBit t)
                    (if t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d then
                       qm.testBit (pairIdx d row (t % 16))
                     else if t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d then
                       qm.testBit (pairIdx d row (t / 16))
                     else false) := fun acc' => ih (j + 1) (p + 1) acc' hlt1 hj1 hp1
            simp only [packMatInner]
            cases hq : qm.testBit p
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hstep acc with ⟨hp', ht'⟩
              refine ⟨by omega, fun t => ?_⟩
              rw [ht' t]; congr 1
              by_cases h1 : t / 16 = row ∧ j ≤ t % 16 ∧ t % 16 < d
              · by_cases heq : t % 16 = j
                · have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                  have hnot2 : ¬ (t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                  rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left h1, heq, ← hp, hq]
                · have h1' : t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d := by omega
                  rw [ite_eq_left h1', ite_eq_left h1]
              · by_cases h2 : t % 16 = row ∧ j ≤ t / 16 ∧ t / 16 < d
                · by_cases heq : t / 16 = j
                  · have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                    have hnot2 : ¬ (t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                    rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right h1, ite_eq_left h2, heq, ← hp, hq]
                  · have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                    have h2' : t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d := by omega
                    rw [ite_eq_right hnot1, ite_eq_left h2', ite_eq_right h1, ite_eq_left h2]
                · have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                  have hnot2 : ¬ (t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                  rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right h1, ite_eq_right h2]
            · simp only [↓reduceIte, forceNat_eq]
              rcases hstep (acc ^^^ (1 <<< (row * 16 + j)) ^^^ (1 <<< (j * 16 + row))) with ⟨hp', ht'⟩
              refine ⟨by omega, fun t => ?_⟩
              rw [ht' t, Nat.testBit_xor, Nat.testBit_xor, Nat.one_shiftLeft, Nat.one_shiftLeft,
                  Nat.testBit_two_pow, Nat.testBit_two_pow]
              have hrow_lt16 : row < 16 := by omega
              have hj_lt16 : j < 16 := by omega
              have hne_idx : row * 16 + j ≠ j * 16 + row := by omega
              by_cases h1 : t / 16 = row ∧ j ≤ t % 16 ∧ t % 16 < d
              · by_cases heq : t % 16 = j
                · have ht_eq : row * 16 + j = t := by omega
                  have ht_ne2 : j * 16 + row ≠ t := by omega
                  have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                  have hnot2 : ¬ (t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                  rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left h1, heq, ← hp, hq]
                  simp [ht_eq, ht_ne2]
                · have ht_ne1 : row * 16 + j ≠ t := by omega
                  have ht_ne2 : j * 16 + row ≠ t := by omega
                  have h1' : t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d := by omega
                  rw [ite_eq_left h1', ite_eq_left h1]; simp [ht_ne1, ht_ne2]
              · by_cases h2 : t % 16 = row ∧ j ≤ t / 16 ∧ t / 16 < d
                · by_cases heq : t / 16 = j
                  · have ht_ne1 : row * 16 + j ≠ t := by omega
                    have ht_eq2 : j * 16 + row = t := by omega
                    have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                    have hnot2 : ¬ (t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                    rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right h1, ite_eq_left h2, heq, ← hp, hq]
                    simp [ht_ne1, ht_eq2]
                  · have ht_ne1 : row * 16 + j ≠ t := by omega
                    have ht_ne2 : j * 16 + row ≠ t := by omega
                    have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                    have h2' : t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d := by omega
                    rw [ite_eq_right hnot1, ite_eq_left h2', ite_eq_right h1, ite_eq_left h2]; simp [ht_ne1, ht_ne2]
                · have ht_ne1 : row * 16 + j ≠ t := by
                    intro he; subst he
                    have : (row * 16 + j) / 16 = row := by omega
                    have : (row * 16 + j) % 16 = j := by omega
                    exact h1 ⟨by assumption, by omega, by omega⟩
                  have ht_ne2 : j * 16 + row ≠ t := by
                    intro he; subst he
                    have : (j * 16 + row) % 16 = row := by omega
                    have : (j * 16 + row) / 16 = j := by omega
                    exact h2 ⟨by assumption, by omega, by omega⟩
                  have hnot1 : ¬ (t / 16 = row ∧ j + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                  have hnot2 : ¬ (t % 16 = row ∧ j + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                  rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right h1, ite_eq_right h2]; simp [ht_ne1, ht_ne2]
      have houter : ∀ (rem off acc : ℕ), rem ≤ dm →
          (rem > 0 → off = pairIdx d (dm - rem) (dm - rem + 1)) →
          ∀ t, (packMatOuter d qm rem off acc).testBit t = xor (acc.testBit t)
            (if dm - rem ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d then
               qm.testBit (pairIdx d (t / 16) (t % 16))
             else if dm - rem ≤ t % 16 ∧ t % 16 < t / 16 ∧ t / 16 < d then
               qm.testBit (pairIdx d (t % 16) (t / 16))
             else false) := by
        intro rem; induction rem with
        | zero =>
            intro off acc _ _ t
            simp only [packMatOuter]
            split_ifs with h1 h2
            · omega
            · omega
            · simp
        | succ r ih =>
            intro off acc hr hoff t
            simp only [packMatOuter]
            have hrow_eq : d - 2 - r = dm - (r + 1) := by omega
            rw [hrow_eq]
            have hoff' := hoff (by omega)
            have hi := hinner (dm - (r + 1)) (r + 1) (dm - (r + 1) + 1) off acc
              (by omega) (by omega) hoff'
            have hnext_off : r > 0 → (packMatInner qm (dm - (r + 1)) (r + 1) (dm - (r + 1) + 1) off acc).1 =
                pairIdx d (dm - r) (dm - r + 1) := fun hrpos => by
              rw [hi.1, hoff']
              have hdm_eq : dm - r = (dm - (r + 1)) + 1 := by omega
              rw [hdm_eq, pairIdx_row_start d (dm - (r + 1)) (by omega)]
              have hp_end : pairIdx d (dm - (r + 1)) (d - 1) = pairIdx d (dm - (r + 1)) (dm - (r + 1) + 1) + r := by
                unfold pairIdx; omega
              omega
            rw [ih _ _ (by omega) hnext_off t, hi.2 t, Bool.xor_assoc]
            congr 1
            by_cases h1 : dm - (r + 1) ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d
            · by_cases heq : t / 16 = dm - (r + 1)
              · have ha : t / 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t % 16 ∧ t % 16 < d := by omega
                have hnb1 : ¬ (dm - r ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d) := by omega
                have hnb2 : ¬ (dm - r ≤ t % 16 ∧ t % 16 < t / 16 ∧ t / 16 < d) := by omega
                rw [ite_eq_left ha, ite_eq_right hnb1, ite_eq_right hnb2, ite_eq_left h1, heq, Bool.xor_false]
              · have hna1 : ¬ (t / 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                have hna2 : ¬ (t % 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                have hb1 : dm - r ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d := by omega
                rw [ite_eq_right hna1, ite_eq_right hna2, ite_eq_left hb1, ite_eq_left h1, Bool.false_xor]
            · by_cases h2 : dm - (r + 1) ≤ t % 16 ∧ t % 16 < t / 16 ∧ t / 16 < d
              · by_cases heq : t % 16 = dm - (r + 1)
                · have hna1 : ¬ (t / 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                  have ha2 : t % 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t / 16 ∧ t / 16 < d := by omega
                  have hnb1 : ¬ (dm - r ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d) := by omega
                  have hnb2 : ¬ (dm - r ≤ t % 16 ∧ t % 16 < t / 16 ∧ t / 16 < d) := by omega
                  rw [ite_eq_right hna1, ite_eq_left ha2, ite_eq_right hnb1, ite_eq_right hnb2, ite_eq_right h1, ite_eq_left h2, heq, Bool.xor_false]
                · have hna1 : ¬ (t / 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                  have hna2 : ¬ (t % 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                  have hnb1 : ¬ (dm - r ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d) := by omega
                  have hb2 : dm - r ≤ t % 16 ∧ t % 16 < t / 16 ∧ t / 16 < d := by omega
                  rw [ite_eq_right hna1, ite_eq_right hna2, ite_eq_right hnb1, ite_eq_left hb2, ite_eq_right h1, ite_eq_left h2, Bool.false_xor]
              · have hna1 : ¬ (t / 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t % 16 ∧ t % 16 < d) := by omega
                have hna2 : ¬ (t % 16 = dm - (r + 1) ∧ dm - (r + 1) + 1 ≤ t / 16 ∧ t / 16 < d) := by omega
                have hnb1 : ¬ (dm - r ≤ t / 16 ∧ t / 16 < t % 16 ∧ t % 16 < d) := by omega
                have hnb2 : ¬ (dm - r ≤ t % 16 ∧ t % 16 < t / 16 ∧ t / 16 < d) := by omega
                rw [ite_eq_right hna1, ite_eq_right hna2, ite_eq_right hnb1, ite_eq_right hnb2, ite_eq_right h1, ite_eq_right h2]; rfl
      apply Nat.eq_of_testBit_eq; intro t
      simp only [packMatOfMaskFast, show (d == 0) = false by simp [d], Bool.false_eq_true, ↓reduceIte,
        show d - 1 = dm by omega]
      rw [houter dm 0 0 le_rfl (fun _ => by simp [pairIdx]), testBit_packMatOfMask_general hd]
      simp only [Nat.zero_testBit, Bool.false_xor, Nat.sub_self, Nat.zero_le, true_and]
      by_cases hi : t / 16 < d
      · by_cases hj : t % 16 < d
        · simp only [hi, hj, ↓reduceDIte]
          by_cases hlt : t / 16 < t % 16
          · have h1 : t / 16 < t % 16 ∧ t % 16 < d := ⟨hlt, hj⟩
            simp only [h1]; unfold quadBit; simp [hlt]
          · by_cases hgt : t % 16 < t / 16
            · have h1 : ¬ (t / 16 < t % 16 ∧ t % 16 < d) := fun h => hlt h.1
              have h2 : t % 16 < t / 16 ∧ t / 16 < d := ⟨hgt, hi⟩
              simp only [h2]; unfold quadBit; simp [hlt, hgt]
            · unfold quadBit; simp [hlt, hgt]
        · have h1 : ¬ (t / 16 < t % 16 ∧ t % 16 < d) := fun h => hj h.2
          have h2 : ¬ (t % 16 < t / 16 ∧ t / 16 < d) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hi, dite_eq_right hj]
      · have h1 : ¬ (t / 16 < t % 16 ∧ t % 16 < d) := by omega
        have h2 : ¬ (t % 16 < t / 16 ∧ t / 16 < d) := fun h => hi h.2
        rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right hi]

/-! ## Section 4: Linear Star-Mask `deg2QLinPacked` & Fast `wedgeQMaskFast` -/

/-- Exact star bitmask `starMask d k`: bit `pairIdx d i j` is `1` iff `i = k ∨ j = k`. -/
def starMaskSingle (d k : ℕ) : ℕ :=
  (List.range d).foldl (fun acc i =>
    (List.range (d - (i + 1))).foldl (fun acc2 off =>
      let j := i + 1 + off
      if i == k || j == k then acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc) 0

def starMasks (d : ℕ) : List ℕ :=
  (List.range d).map (starMaskSingle d)

def deg2AllMaskGo : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | s :: ss, w, k, acc =>
      if w.testBit k then forceNat (acc ^^^ s) (deg2AllMaskGo ss w (k + 1))
      else deg2AllMaskGo ss w (k + 1) acc

/-- O(d) `deg2QLinMask d q w = q &&& deg2AllMask(stars, w)` (ZERO `deg2QLinTable` per `q`!). -/
def deg2QLinPacked (stars : List ℕ) (q w : ℕ) : ℕ :=
  q &&& deg2AllMaskGo stars w 0 0

private theorem testBit_starMaskSingle {d k i j : ℕ} (hij : i < j) (hjd : j < d) :
    (starMaskSingle d k).testBit (pairIdx d i j) = (i == k || j == k) := by
  unfold starMaskSingle
  have hinner : ∀ (a : ℕ) (ha : a < d) (ls : List ℕ) (init : ℕ), ls.Nodup → (∀ o ∈ ls, a + 1 + o < d) →
      (ls.foldl (fun acc2 off =>
        let b := a + 1 + off
        if a == k || b == k then acc2 ^^^ (1 <<< pairIdx d a b) else acc2) init).testBit (pairIdx d i j) =
      xor (init.testBit (pairIdx d i j))
        (decide (a = i ∧ j - (a + 1) ∈ ls) && (i == k || j == k)) := by
    intro a ha ls; induction ls with
    | nil => intro init _ _; simp
    | cons off offs ih =>
        intro init hnd hmem; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))]
        dsimp only
        have hstep : ∀ c : Bool,
            ((if c then init ^^^ (1 <<< pairIdx d a (a + 1 + off)) else init).testBit (pairIdx d i j)) =
            xor (init.testBit (pairIdx d i j)) (c && decide (a = i ∧ j - (a + 1) = off)) := fun c => by
          cases c
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
            congr 1; apply decide_eq_decide.mpr
            have ho : a + 1 + off < d := hmem off (List.mem_cons_self ..)
            constructor
            · intro he; obtain ⟨h1, h2⟩ := pairIdx_inj (by omega) ho hij hjd he; omega
            · rintro ⟨rfl, rfl⟩; congr 1; omega
        rw [hstep]
        by_cases h1 : a = i ∧ j - (a + 1) = off
        · rcases h1 with ⟨rfl, rfl⟩
          have hni : ¬ (a = a ∧ j - (a + 1) ∈ offs) := fun h => hnd.1 h.2
          have hjb : a + 1 + (j - (a + 1)) = j := by omega
          have hmem_c : a = a ∧ j - (a + 1) ∈ (j - (a + 1)) :: offs := ⟨rfl, List.mem_cons_self ..⟩
          rw [decide_eq_false hni, decide_eq_true ⟨rfl, rfl⟩, decide_eq_true hmem_c, hjb]; simp
        · by_cases h2 : a = i ∧ j - (a + 1) ∈ offs
          · rcases h2 with ⟨rfl, hm⟩
            have hmem_c : a = a ∧ j - (a + 1) ∈ off :: offs := ⟨rfl, List.mem_cons_of_mem _ hm⟩
            rw [decide_eq_false h1, decide_eq_true ⟨rfl, hm⟩, decide_eq_true hmem_c]; simp
          · have hnc : ¬ (a = i ∧ j - (a + 1) ∈ off :: offs) := by
              rintro ⟨rfl, hm⟩; rcases List.mem_cons.mp hm with rfl | ht
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, ht⟩
            rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hnc]; simp
  have houter : ∀ (la : List ℕ) (init : ℕ), la.Nodup → (∀ a ∈ la, a < d) →
      (la.foldl (fun acc a =>
        (List.range (d - (a + 1))).foldl (fun acc2 off =>
          let b := a + 1 + off
          if a == k || b == k then acc2 ^^^ (1 <<< pairIdx d a b) else acc2) acc) init).testBit (pairIdx d i j) =
      xor (init.testBit (pairIdx d i j)) (decide (i ∈ la) && (i == k || j == k)) := by
    intro la; induction la with
    | nil => intro init _ _; simp
    | cons a tl ih =>
        intro init hnd hmem; rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx)),
            hinner a (hmem a (List.mem_cons_self ..)) _ init List.nodup_range
              (fun o ho => by rw [List.mem_range] at ho; omega)]
        by_cases hai : a = i
        · subst hai
          have hjmem : j - (a + 1) ∈ List.range (d - (a + 1)) := by rw [List.mem_range]; omega
          simp [hjmem, hnd.1]
        · simp [hai, Ne.symm hai]
  rw [houter (List.range d) 0 List.nodup_range (fun a ha => List.mem_range.mp ha)]
  simp [List.mem_range.mpr (by omega : i < d)]

private theorem starMaskSingle_lt (d k : ℕ) : starMaskSingle d k < 2 ^ (d * (d - 1) / 2) := by
  unfold starMaskSingle
  have hfi : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < d) → init < 2 ^ (d * (d - 1) / 2) →
      l.foldl (fun acc i => (List.range (d - (i + 1))).foldl (fun acc2 off =>
        let j := i + 1 + off
        if i == k || j == k then acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc) init < 2 ^ (d * (d - 1) / 2) := by
    intro l; induction l with
    | nil => intro _ _ hi; exact hi
    | cons i is ih =>
        intro init hm hi; rw [List.foldl_cons]
        apply ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        have hfj : ∀ (lj : List ℕ) (acc : ℕ), (∀ o ∈ lj, i + 1 + o < d) → acc < 2 ^ (d * (d - 1) / 2) →
            lj.foldl (fun acc2 off =>
              let j := i + 1 + off
              if i == k || j == k then acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc < 2 ^ (d * (d - 1) / 2) := by
          intro lj; induction lj with
          | nil => intro _ _ ha; exact ha
          | cons o os ihj =>
              intro acc ho ha; rw [List.foldl_cons]
              apply ihj _ (fun x hx => ho x (List.mem_cons_of_mem _ hx))
              dsimp only; split_ifs
              · refine Nat.xor_lt_two_pow ha ?_
                rw [Nat.one_shiftLeft]
                exact Nat.pow_lt_pow_right (by omega) (pairIdx_lt (by omega) (ho o (List.mem_cons_self ..)))
              · exact ha
        exact hfj _ init (fun o ho => by rw [List.mem_range] at ho; omega) hi
  exact hfi _ 0 (fun i hi => List.mem_range.mp hi) (Nat.two_pow_pos _)

theorem testBit_deg2AllMaskGo {d w i j : ℕ} (hij : i < j) (hjd : j < d) :
    (deg2AllMaskGo (starMasks d) w 0 0).testBit (pairIdx d i j) =
      xor (w.testBit i) (w.testBit j) := by
  unfold starMasks
  have hgo : ∀ (l : List ℕ) (k acc : ℕ), l.Nodup → (∀ x ∈ l, x < d) →
      (∀ (idx : ℕ) (hidx : idx < l.length), l[idx] = k + idx) →
      (deg2AllMaskGo (l.map (starMaskSingle d)) w k acc).testBit (pairIdx d i j) =
      xor (acc.testBit (pairIdx d i j))
        (xor (decide (i ∈ l) && w.testBit i) (decide (j ∈ l) && w.testBit j)) := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; simp [deg2AllMaskGo]
    | cons x xs ih =>
        intro k acc hnd hm hidx; rw [List.nodup_cons] at hnd
        have hxk : x = k := by have := hidx 0 (by simp); simpa using this
        have hxs : ∀ (idx : ℕ) (hidx' : idx < xs.length), xs[idx] = (k + 1) + idx := fun idx hidx' => by
          have := hidx (idx + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this; omega
        subst hxk
        simp only [List.map_cons, deg2AllMaskGo]
        cases hwx : w.testBit x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih (x + 1) acc hnd.2 (fun y hy => hm y (List.mem_cons_of_mem _ hy)) hxs]
          by_cases hxi : i = x
          · subst hxi; simp [hnd.1, hwx, show j ≠ i by omega]
          · by_cases hxj : j = x
            · subst hxj; simp [hnd.1, hwx, show i ≠ j by omega]
            · simp [hxi, hxj]
        · simp only [↓reduceIte, forceNat_eq]
          rw [ih (x + 1) (acc ^^^ starMaskSingle d x) hnd.2 (fun y hy => hm y (List.mem_cons_of_mem _ hy)) hxs,
              Nat.testBit_xor, testBit_starMaskSingle hij hjd]
          by_cases hxi : i = x
          · subst hxi; simp [hnd.1, hwx, show j ≠ i by omega]
            cases acc.testBit (pairIdx d i j) <;> cases decide (j ∈ xs) <;> cases w.testBit j <;> rfl
          · by_cases hxj : j = x
            · subst hxj; simp [hnd.1, hwx, show i ≠ j by omega]
              cases acc.testBit (pairIdx d i j) <;> cases decide (i ∈ xs) <;> cases w.testBit i <;> rfl
            · have hb1 : (i == x) = false := beq_false_of_ne hxi
              have hb2 : (j == x) = false := beq_false_of_ne hxj
              simp [hxi, hxj, hb1, hb2]
  rw [hgo (List.range d) 0 0 List.nodup_range (fun x hx => List.mem_range.mp hx) (fun idx hidx => by simp)]
  simp [List.mem_range.mpr (by omega : i < d), List.mem_range.mpr hjd]

theorem deg2AllMaskGo_lt (d w : ℕ) : deg2AllMaskGo (starMasks d) w 0 0 < 2 ^ (d * (d - 1) / 2) := by
  unfold starMasks
  have hgo : ∀ (l : List ℕ) (k acc : ℕ), acc < 2 ^ (d * (d - 1) / 2) →
      deg2AllMaskGo (l.map (starMaskSingle d)) w k acc < 2 ^ (d * (d - 1) / 2) := by
    intro l; induction l with
    | nil => intro _ _ ha; exact ha
    | cons x xs ih =>
        intro k acc ha; simp only [List.map_cons, deg2AllMaskGo]
        split_ifs
        · simp only [forceNat_eq]; exact ih (k + 1) _ (Nat.xor_lt_two_pow ha (starMaskSingle_lt d x))
        · exact ih (k + 1) _ ha
  exact hgo _ 0 0 (Nat.two_pow_pos _)

theorem deg2QLinPacked_eq (d q w : ℕ) :
    quadBit d (deg2QLinPacked (starMasks d) q w) =
      fun a b => quadBit d q a b && xor (w.testBit a.val) (w.testBit b.val) := by
  funext a b
  unfold deg2QLinPacked quadBit
  by_cases hlt : a.val < b.val
  · simp only [hlt, ↓reduceIte, Nat.testBit_and, testBit_deg2AllMaskGo hlt b.isLt]
  · by_cases hgt : b.val < a.val
    · simp only [hlt, hgt, ↓reduceIte, Nat.testBit_and, testBit_deg2AllMaskGo hgt a.isLt, Bool.xor_comm (w.testBit a.val)]
    · simp [hlt, hgt]

theorem deg2QLinPacked_lt (d q w : ℕ) : deg2QLinPacked (starMasks d) q w < 2 ^ (d * (d - 1) / 2) :=
  and_lt_two_pow_right (deg2AllMaskGo_lt d w)

theorem deg2QLinPacked_eq_mask {d q w : ℕ} (_hq : q < 2 ^ (d * (d - 1) / 2)) :
    ∀ t < d * (d - 1) / 2, (deg2QLinPacked (starMasks d) q w).testBit t =
      (q.testBit t && (deg2AllMaskGo (starMasks d) w 0 0).testBit t) := fun t _ => by
  unfold deg2QLinPacked; exact Nat.testBit_and ..

/-- Sequential-pair `wedgeQMaskFast` (ZERO `pairIdx` calls!). -/
def wedgeInner (u v : ℕ) (ui vi : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, p, acc => (p, acc)
  | rem + 1, j, p, acc =>
      if xor (ui && v.testBit j) (vi && u.testBit j) then
        forceNat (acc ^^^ (1 <<< p)) (wedgeInner u v ui vi rem (j + 1) (p + 1))
      else wedgeInner u v ui vi rem (j + 1) (p + 1) acc

def wedgeOuter (d u v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | i' + 1, off, acc =>
      let row := d - 2 - i'
      let res := wedgeInner u v (u.testBit row) (v.testBit row) (i' + 1) (row + 1) off acc
      wedgeOuter d u v i' res.1 res.2

def wedgeQMaskFast (d u v : ℕ) : ℕ :=
  if d == 0 then 0 else wedgeOuter d u v (d - 1) 0 0

theorem wedgeQMaskFast_eq (d u v : ℕ) : wedgeQMaskFast d u v = wedgeQMask d u v := by
  cases d with
  | zero => simp [wedgeQMaskFast, wedgeQMask]
  | succ dm =>
      set d := dm + 1
      have hinner : ∀ (row rem j p acc : ℕ), row < j → j + rem = d → p = pairIdx d row j →
          let res := wedgeInner u v (u.testBit row) (v.testBit row) rem j p acc
          res.1 = p + rem ∧
          ∀ t, res.2.testBit t = xor (acc.testBit t)
            (if p ≤ t ∧ t < p + rem then
               xor (u.testBit row && v.testBit (j + (t - p))) (v.testBit row && u.testBit (j + (t - p)))
             else false) := by
        intro row rem; induction rem with
        | zero =>
            intro j p acc _ _ _
            refine ⟨by simp [wedgeInner], fun t => ?_⟩
            simp only [wedgeInner]
            have hno : ¬ (p ≤ t ∧ t < p + 0) := by omega
            rw [ite_eq_right hno, Bool.xor_false]
        | succ r ih =>
            intro j p acc hlt hj hp
            have hstep := fun acc' => ih (j + 1) (p + 1) acc' (by omega) (by omega)
              (by rw [hp, pairIdx_succ_j d row j hlt])
            simp only [wedgeInner]
            cases hb : xor (u.testBit row && v.testBit j) (v.testBit row && u.testBit j)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hstep acc with ⟨hp', ht'⟩
              refine ⟨by omega, fun t => ?_⟩
              rw [ht' t]; congr 1
              by_cases ht : p ≤ t ∧ t < p + (r + 1)
              · by_cases heq : t = p
                · subst heq
                  have hnt : ¬ (t + 1 ≤ t ∧ t < t + 1 + r) := by omega
                  rw [ite_eq_left ht, ite_eq_right hnt]; simp [hb]
                · have ht2 : p + 1 ≤ t ∧ t < p + 1 + r := by omega
                  have hjeq : j + 1 + (t - (p + 1)) = j + (t - p) := by omega
                  rw [ite_eq_left ht, ite_eq_left ht2, hjeq]
              · have hnt : ¬ (p + 1 ≤ t ∧ t < p + 1 + r) := by omega
                rw [ite_eq_right ht, ite_eq_right hnt]
            · simp only [↓reduceIte, forceNat_eq]
              rcases hstep (acc ^^^ (1 <<< p)) with ⟨hp', ht'⟩
              refine ⟨by omega, fun t => ?_⟩
              rw [ht' t, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
              by_cases ht : p ≤ t ∧ t < p + (r + 1)
              · by_cases heq : t = p
                · subst heq
                  have hnt : ¬ (t + 1 ≤ t ∧ t < t + 1 + r) := by omega
                  rw [ite_eq_left ht, ite_eq_right hnt]; simp [hb]
                · have ht2 : p + 1 ≤ t ∧ t < p + 1 + r := by omega
                  have hjeq : j + 1 + (t - (p + 1)) = j + (t - p) := by omega
                  rw [ite_eq_left ht, ite_eq_left ht2, hjeq]; simp [Ne.symm heq]
              · have hnt : ¬ (p + 1 ≤ t ∧ t < p + 1 + r) := by omega
                have hne : p ≠ t := by omega
                rw [ite_eq_right ht, ite_eq_right hnt]; simp [hne]
      have houter : ∀ (rem off acc : ℕ), rem ≤ dm →
          (rem > 0 → off = pairIdx d (dm - rem) (dm - rem + 1)) →
          ∀ t, (wedgeOuter d u v rem off acc).testBit t = xor (acc.testBit t)
            (if t < d * (d - 1) / 2 ∧ rem > 0 ∧ off ≤ t then
               (wedgeQMask d u v).testBit t
             else false) := by
        intro rem; induction rem with
        | zero =>
            intro off acc _ _ t; simp [wedgeOuter]
        | succ r ih =>
            intro off acc hr hoff t
            simp only [wedgeOuter]
            have hrow_eq : d - 2 - r = dm - (r + 1) := by omega
            rw [hrow_eq]
            have hoff' := hoff (by omega)
            have hi := hinner (dm - (r + 1)) (r + 1) (dm - (r + 1) + 1) off acc
              (by omega) (by omega) hoff'
            have hnext_off : r > 0 → (wedgeInner u v (u.testBit (dm - (r + 1))) (v.testBit (dm - (r + 1)))
                (r + 1) (dm - (r + 1) + 1) off acc).1 = pairIdx d (dm - r) (dm - r + 1) := fun hrpos => by
              rw [hi.1, hoff']
              have hdm_eq : dm - r = (dm - (r + 1)) + 1 := by omega
              rw [hdm_eq, pairIdx_row_start d (dm - (r + 1)) (by omega)]
              have hp_end : pairIdx d (dm - (r + 1)) (d - 1) = pairIdx d (dm - (r + 1)) (dm - (r + 1) + 1) + r := by
                unfold pairIdx; omega
              omega
            rw [ih _ _ (by omega) hnext_off t, hi.2 t, Bool.xor_assoc]
            congr 1
            have hend : off + (r + 1) ≤ d * (d - 1) / 2 := by
              rw [hoff']
              have hlt := pairIdx_lt (d := d) (i := dm - (r + 1)) (j := d - 1) (by omega) (by omega)
              have hpe : pairIdx d (dm - (r + 1)) (d - 1) = pairIdx d (dm - (r + 1)) (dm - (r + 1) + 1) + r := by
                unfold pairIdx; omega
              omega
            have hr0_end : r = 0 → off + (r + 1) = d * (d - 1) / 2 := fun hr0 => by
              subst hr0; rw [hoff']
              have h1 := Nat.mul_div_cancel' (pairIdx_row_start_even d (dm - 1) (by omega))
              have h2 : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
                have hdd : 2 * d - d - 1 = d - 1 := by omega
                have := Nat.mul_div_cancel' (pairIdx_row_start_even d d le_rfl)
                rwa [hdd] at this
              have hd_eq : d * (d - 1) = (dm - 1) * (2 * d - (dm - 1) - 1) + 2 := by
                cases dm with
                | zero => omega
                | succ m =>
                    have hde : d = m + 2 := rfl
                    have ha : 2 * d - (m + 1 - 1) - 1 = m + 3 := by omega
                    have hb : d - 1 = m + 1 := by omega
                    have hc : m + 1 - 1 = m := by omega
                    rw [ha, hb, hc, hde]; ring
              simp only [Nat.zero_add]
              unfold pairIdx
              have hsub0 : dm - 1 + 1 - (dm - 1) - 1 = 0 := by omega
              rw [hsub0, Nat.add_zero]; omega
            by_cases hin : off ≤ t ∧ t < off + (r + 1)
            · have ht_lt : t < d * (d - 1) / 2 := by omega
              have hnot_next : ¬ (t < d * (d - 1) / 2 ∧ r > 0 ∧ (wedgeInner u v (u.testBit (dm - (r + 1))) (v.testBit (dm - (r + 1)))
                  (r + 1) (dm - (r + 1) + 1) off acc).1 ≤ t) := by rw [hi.1]; omega
              have hcur : t < d * (d - 1) / 2 ∧ r + 1 > 0 ∧ off ≤ t := ⟨ht_lt, by omega, hin.1⟩
              have htp : pairIdx d (dm - (r + 1)) (dm - (r + 1) + 1 + (t - off)) = t := by
                have h1 : pairIdx d (dm - (r + 1)) (dm - (r + 1) + 1 + (t - off)) =
                    pairIdx d (dm - (r + 1)) (dm - (r + 1) + 1) + (t - off) := by unfold pairIdx; omega
                rw [h1, ← hoff']; omega
              have hw := testBit_wedgeQMask (d := d) (u := u) (v := v)
                (i := dm - (r + 1)) (j := dm - (r + 1) + 1 + (t - off)) (by omega) (by omega)
              rw [htp] at hw
              rw [ite_eq_left hin, ite_eq_right hnot_next, ite_eq_left hcur, Bool.xor_false, hw]; simp [Bool.and_comm]
            · by_cases hhi : t < d * (d - 1) / 2 ∧ off + (r + 1) ≤ t
              · have hrpos : r > 0 := by
                  by_contra h0; have : r = 0 := by omega
                  have := hr0_end this; omega
                have hnext_ok : t < d * (d - 1) / 2 ∧ r > 0 ∧ (wedgeInner u v (u.testBit (dm - (r + 1))) (v.testBit (dm - (r + 1)))
                    (r + 1) (dm - (r + 1) + 1) off acc).1 ≤ t := ⟨hhi.1, hrpos, by rw [hi.1]; omega⟩
                have hcur : t < d * (d - 1) / 2 ∧ r + 1 > 0 ∧ off ≤ t := ⟨hhi.1, by omega, by omega⟩
                rw [ite_eq_right hin, ite_eq_left hnext_ok, ite_eq_left hcur, Bool.false_xor]
              · have hnot_next : ¬ (t < d * (d - 1) / 2 ∧ r > 0 ∧ (wedgeInner u v (u.testBit (dm - (r + 1))) (v.testBit (dm - (r + 1)))
                    (r + 1) (dm - (r + 1) + 1) off acc).1 ≤ t) := by
                  rw [hi.1]; intro ⟨hlt, _, hle⟩; exact hhi ⟨hlt, hle⟩
                have hnot_cur : ¬ (t < d * (d - 1) / 2 ∧ r + 1 > 0 ∧ off ≤ t) := by
                  intro ⟨hlt, _, hle⟩; by_cases hlt2 : t < off + (r + 1); exact hin ⟨hle, hlt2⟩; exact hhi ⟨hlt, by omega⟩
                rw [ite_eq_right hin, ite_eq_right hnot_next, ite_eq_right hnot_cur]; rfl
      apply Nat.eq_of_testBit_eq; intro t
      simp only [wedgeQMaskFast, show (d == 0) = false by simp [d], Bool.false_eq_true, ↓reduceIte,
        show d - 1 = dm by omega]
      rw [houter dm 0 0 le_rfl (fun _ => by simp [pairIdx])]
      simp only [Nat.zero_testBit, Bool.false_xor]
      by_cases ht : t < d * (d - 1) / 2
      · have hdm_pos : dm > 0 := by
          by_contra h0; have : dm = 0 := by omega
          subst this; simp [d] at ht
        have hc : t < d * (d - 1) / 2 ∧ dm > 0 ∧ 0 ≤ t := ⟨ht, hdm_pos, Nat.zero_le _⟩
        rw [ite_eq_left hc]
      · have hnc : ¬ (t < d * (d - 1) / 2 ∧ dm > 0 ∧ 0 ≤ t) := fun h => ht h.1
        rw [ite_eq_right hnc]
        -- `wedgeQMask d u v < 2^(d*(d-1)/2)` so bit `t` is `false`!
        have hwlt : wedgeQMask d u v < 2 ^ (d * (d - 1) / 2) := by
          unfold wedgeQMask
          have hfi : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < d) → init < 2 ^ (d * (d - 1) / 2) →
              l.foldl (fun acc i => (List.range (d - (i + 1))).foldl (fun acc2 off =>
                let j := i + 1 + off
                if xor (u.testBit i && v.testBit j) (u.testBit j && v.testBit i) then
                  acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc) init < 2 ^ (d * (d - 1) / 2) := by
            intro l; induction l with
            | nil => intro _ _ hi; exact hi
            | cons i is ih =>
                intro init hm hi; rw [List.foldl_cons]
                apply ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
                have hfj : ∀ (lj : List ℕ) (acc : ℕ), (∀ o ∈ lj, i + 1 + o < d) → acc < 2 ^ (d * (d - 1) / 2) →
                    lj.foldl (fun acc2 off =>
                      let j := i + 1 + off
                      if xor (u.testBit i && v.testBit j) (u.testBit j && v.testBit i) then
                        acc2 ^^^ (1 <<< pairIdx d i j) else acc2) acc < 2 ^ (d * (d - 1) / 2) := by
                  intro lj; induction lj with
                  | nil => intro _ _ ha; exact ha
                  | cons o os ihj =>
                      intro acc ho ha; rw [List.foldl_cons]
                      apply ihj _ (fun x hx => ho x (List.mem_cons_of_mem _ hx))
                      dsimp only; split_ifs
                      · refine Nat.xor_lt_two_pow ha ?_
                        rw [Nat.one_shiftLeft]
                        exact Nat.pow_lt_pow_right (by omega) (pairIdx_lt (by omega) (ho o (List.mem_cons_self ..)))
                      · exact ha
                exact hfj _ init (fun o ho => by rw [List.mem_range] at ho; omega) hi
          exact hfi _ 0 (fun i hi => List.mem_range.mp hi) (Nat.two_pow_pos _)
        exact (Nat.testBit_lt_two_pow (hwlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-! ## Section 5: Packed Degree-3 / Degree-4 & Pfaffian Rank Checkers -/

@[inline] def deg3RowOfPacked (M a b c : ℕ) : ℕ :=
  (if M.testBit (b * 16 + c) then 1 <<< a else 0) ^^^
  (if M.testBit (a * 16 + c) then 1 <<< b else 0) ^^^
  (if M.testBit (a * 16 + b) then 1 <<< c else 0)

def deg3Row1Packed (M0 t : ℕ) : ℕ :=
  deg3RowOfPacked M0 (t0 t) (t1 t) (t2 t)

def deg3Row2Packed (d M0 M1 t : ℕ) : ℕ :=
  let a := t0 t; let b := t1 t; let c := t2 t
  deg3RowOfPacked M0 a b c ^^^ (deg3RowOfPacked M1 a b c <<< d)

def deg3Row3Packed (d M0 M1 M2 t : ℕ) : ℕ :=
  let a := t0 t; let b := t1 t; let c := t2 t
  deg3RowOfPacked M0 a b c ^^^ (deg3RowOfPacked M1 a b c <<< d) ^^^
    (deg3RowOfPacked M2 a b c <<< (2 * d))

def deg3Row4Packed (d M0 M1 M2 M3 t : ℕ) : ℕ :=
  let a := t0 t; let b := t1 t; let c := t2 t
  deg3RowOfPacked M0 a b c ^^^ (deg3RowOfPacked M1 a b c <<< d) ^^^
    (deg3RowOfPacked M2 a b c <<< (2 * d)) ^^^ (deg3RowOfPacked M3 a b c <<< (3 * d))

def deg3QLinBitPacked (M l a b c : ℕ) : Bool :=
  xor (xor (M.testBit (a * 16 + b) && l.testBit c) (M.testBit (a * 16 + c) && l.testBit b))
      (M.testBit (b * 16 + c) && l.testBit a)

def deg3QQBitPacked (M0 M1 t : ℕ) : Bool :=
  let a := t0 t; let b := t1 t; let c := t2 t
  let ab0 := M0.testBit (a * 16 + b); let ac0 := M0.testBit (a * 16 + c); let bc0 := M0.testBit (b * 16 + c)
  let ab1 := M1.testBit (a * 16 + b); let ac1 := M1.testBit (a * 16 + c); let bc1 := M1.testBit (b * 16 + c)
  xor (xor (ab0 && xor ac1 bc1) (ac0 && xor ab1 bc1)) (bc0 && xor ab1 ac1)

def deg4BitPacked (M0 M1 q : ℕ) : Bool :=
  let a := t0 q; let b := t1 q; let c := t2 q; let e := t3 q
  let ab0 := M0.testBit (a * 16 + b); let ac0 := M0.testBit (a * 16 + c); let ae0 := M0.testBit (a * 16 + e)
  let bc0 := M0.testBit (b * 16 + c); let be0 := M0.testBit (b * 16 + e); let ce0 := M0.testBit (c * 16 + e)
  let ab1 := M1.testBit (a * 16 + b); let ac1 := M1.testBit (a * 16 + c); let ae1 := M1.testBit (a * 16 + e)
  let bc1 := M1.testBit (b * 16 + c); let be1 := M1.testBit (b * 16 + e); let ce1 := M1.testBit (c * 16 + e)
  xor (xor (xor (ab0 && ce1) (ce0 && ab1)) (xor (ac0 && be1) (be0 && ac1)))
      (xor (ae0 && bc1) (bc0 && ae1))

theorem deg3QLinBitPacked_eq {d q l : ℕ} (hd : d ≤ 16) (a b c : Fin d) :
    deg3QLinBitPacked (packMatOfMask d q) l a.val b.val c.val = deg3QLinBit d q l a b c := by
  unfold deg3QLinBitPacked deg3QLinBit
  rw [testBit_packMatOfMask hd a b, testBit_packMatOfMask hd a c, testBit_packMatOfMask hd b c]

theorem deg3QQBitPacked_eq {d q0 q1 t : ℕ} (hd : d ≤ 16)
    (ha : t0 t < d) (hb : t1 t < d) (hc : t2 t < d) :
    deg3QQBitPacked (packMatOfMask d q0) (packMatOfMask d q1) t =
      deg3QQBit d q0 q1 ⟨t0 t, ha⟩ ⟨t1 t, hb⟩ ⟨t2 t, hc⟩ := by
  unfold deg3QQBitPacked deg3QQBit
  dsimp only
  rw [testBit_packMatOfMask hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩,
      testBit_packMatOfMask hd ⟨t0 t, ha⟩ ⟨t2 t, hc⟩,
      testBit_packMatOfMask hd ⟨t1 t, hb⟩ ⟨t2 t, hc⟩,
      testBit_packMatOfMask hd ⟨t0 t, ha⟩ ⟨t1 t, hb⟩,
      testBit_packMatOfMask hd ⟨t0 t, ha⟩ ⟨t2 t, hc⟩,
      testBit_packMatOfMask hd ⟨t1 t, hb⟩ ⟨t2 t, hc⟩]
  have hdec : ∀ a1 b1 c1 a2 b2 c2 : Bool,
      xor (xor (a1 && xor b2 c2) (b1 && xor a2 c2)) (c1 && xor a2 b2) =
      xor (xor (xor (a1 && b2) (b1 && a2)) (xor (a1 && c2) (c1 && a2)))
          (xor (b1 && c2) (c1 && b2)) := by decide
  exact hdec _ _ _ _ _ _

theorem deg4BitPacked_eq {d q0 q1 q : ℕ} (hd : d ≤ 16)
    (ha : t0 q < d) (hb : t1 q < d) (hc : t2 q < d) (he : t3 q < d) :
    deg4BitPacked (packMatOfMask d q0) (packMatOfMask d q1) q =
      deg4Bit d q0 q1 ⟨t0 q, ha⟩ ⟨t1 q, hb⟩ ⟨t2 q, hc⟩ ⟨t3 q, he⟩ := by
  unfold deg4BitPacked deg4Bit
  dsimp only
  rw [testBit_packMatOfMask hd ⟨t0 q, ha⟩ ⟨t1 q, hb⟩,
      testBit_packMatOfMask hd ⟨t0 q, ha⟩ ⟨t2 q, hc⟩,
      testBit_packMatOfMask hd ⟨t0 q, ha⟩ ⟨t3 q, he⟩,
      testBit_packMatOfMask hd ⟨t1 q, hb⟩ ⟨t2 q, hc⟩,
      testBit_packMatOfMask hd ⟨t1 q, hb⟩ ⟨t3 q, he⟩,
      testBit_packMatOfMask hd ⟨t2 q, hc⟩ ⟨t3 q, he⟩,
      testBit_packMatOfMask hd ⟨t0 q, ha⟩ ⟨t1 q, hb⟩,
      testBit_packMatOfMask hd ⟨t0 q, ha⟩ ⟨t2 q, hc⟩,
      testBit_packMatOfMask hd ⟨t0 q, ha⟩ ⟨t3 q, he⟩,
      testBit_packMatOfMask hd ⟨t1 q, hb⟩ ⟨t2 q, hc⟩,
      testBit_packMatOfMask hd ⟨t1 q, hb⟩ ⟨t3 q, he⟩,
      testBit_packMatOfMask hd ⟨t2 q, hc⟩ ⟨t3 q, he⟩]
  have hdec : ∀ x1 x2 x3 x4 x5 x6 : Bool,
      xor (xor (xor x1 x4) (xor x2 x5)) (xor x3 x6) =
      xor (xor x1 x2) (xor x3 (xor x4 (xor x5 x6))) := by decide
  exact hdec _ _ _ _ _ _

/-- Ultra-fast packed `deg3(q, l) = 0` checker (O(1) on `l = 0`, zero `List.finRange`!). -/
def checkDeg3ZeroPacked (d M l : ℕ) : Bool :=
  if l == 0 then true else
  allBelow d fun c =>
    forceNat ((M >>> (c * 16)) &&& 65535) fun rc =>
    let lc := l.testBit c
    allBelow c fun b =>
      let bc := rc.testBit b
      let lb := l.testBit b
      forceNat ((M >>> (b * 16)) &&& 65535) fun rb =>
      allBelow b fun a =>
        !(xor (xor (rb.testBit a && lc) (rc.testBit a && lb)) (bc && l.testBit a))

theorem checkDeg3ZeroPacked_sound {d q l : ℕ} (hd : d ≤ 16)
    (h : checkDeg3ZeroPacked d (packMatOfMask d q) l = true)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    deg3QLinBit d q l a b c = false := by
  have hswap12 : ∀ x y z : Fin d, deg3QLinBit d q l y x z = deg3QLinBit d q l x y z := fun x y z => by
    unfold deg3QLinBit; rw [quadBit_symm d q y x]
    cases (quadBit d q x y && l.testBit z.val) <;> cases (quadBit d q x z && l.testBit y.val) <;>
      cases (quadBit d q y z && l.testBit x.val) <;> rfl
  have hswap23 : ∀ x y z : Fin d, deg3QLinBit d q l x z y = deg3QLinBit d q l x y z := fun x y z => by
    unfold deg3QLinBit; rw [quadBit_symm d q z y]
    cases (quadBit d q x z && l.testBit y.val) <;> cases (quadBit d q x y && l.testBit z.val) <;>
      cases (quadBit d q y z && l.testBit x.val) <;> rfl
  unfold checkDeg3ZeroPacked at h
  by_cases hl0 : l = 0
  · subst hl0; simp [deg3QLinBit]
  · simp only [beq_false_of_ne hl0, Bool.false_eq_true, ↓reduceIte] at h
    have hord : ∀ x y z : Fin d, x.val < y.val → y.val < z.val → deg3QLinBit d q l x y z = false := by
      intro x y z hxy hyz
      have h1 := allBelow_eq_true.mp h z.val z.isLt
      simp only [forceNat_eq] at h1
      have h2 := allBelow_eq_true.mp h1 y.val hyz
      have h3 := allBelow_eq_true.mp h2 x.val hxy
      rw [row_packMatOfMask hd z, row_packMatOfMask hd y,
          testBit_altRowNat d q z y, testBit_altRowNat d q y x, testBit_altRowNat d q z x,
          quadBit_symm d q y x, quadBit_symm d q z x, quadBit_symm d q z y] at h3
      unfold deg3QLinBit
      simpa [Bool.not_eq_true'] using h3
    have hab' : a.val ≠ b.val := fun he => hab (Fin.ext he)
    have hac' : a.val ≠ c.val := fun he => hac (Fin.ext he)
    have hbc' : b.val ≠ c.val := fun he => hbc (Fin.ext he)
    rcases lt_or_gt_of_ne hab' with h1 | h1
    · rcases lt_or_gt_of_ne hbc' with h2 | h2
      · exact hord a b c h1 h2
      · rcases lt_or_gt_of_ne hac' with h3 | h3
        · rw [← hswap23]; exact hord a c b h3 h2
        · rw [← hswap23, ← hswap12]; exact hord c a b h3 h1
    · rcases lt_or_gt_of_ne hac' with h2 | h2
      · rw [← hswap12]; exact hord b a c h1 h2
      · rcases lt_or_gt_of_ne hbc' with h3 | h3
        · rw [← hswap12, ← hswap23]; exact hord b c a h3 h2
        · rw [← hswap12, ← hswap23, ← hswap12]; exact hord c b a h3 h1

/-- Fast packed rank-≥4 witness finder: returns `some (i, j, c, e)` with `i, j, c, e < d` and `pf4 = true`. -/
def findPf4DiffE (d diff : ℕ) : ℕ → Option ℕ
  | 0 => none
  | e' + 1 => if diff.testBit e' then some e' else findPf4DiffE d diff e'

def findPf4ScanC (d S ri rj : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | c' + 1 =>
      forceNat ((S >>> (c' * 16)) &&& 65535) fun rc =>
      let d1 := if ri.testBit c' then rc ^^^ rj else rc
      forceNat (if rj.testBit c' then d1 ^^^ ri else d1) fun diff =>
      if diff == 0 then findPf4ScanC d S ri rj c'
      else match findPf4DiffE d diff d with
        | some e' => some (c', e')
        | none => findPf4ScanC d S ri rj c'

def findPf4FindJ (d S ri i' : ℕ) : ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0 => none
  | j' + 1 =>
      if ri.testBit j' then
        forceNat ((S >>> (j' * 16)) &&& 65535) fun rj =>
        match findPf4ScanC d S ri rj d with
        | some (c', e') => some (i', j', c', e')
        | none => none
      else findPf4FindJ d S ri i' j'

def findPf4FindI (d S : ℕ) : ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0 => none
  | i' + 1 =>
      forceNat ((S >>> (i' * 16)) &&& 65535) fun ri =>
      if ri == 0 then findPf4FindI d S i'
      else findPf4FindJ d S ri i' i'

def findPf4Packed (d S : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if S == 0 then none else findPf4FindI d S d

/-- Boolean rank-≥4 check (skips finding `e'` when only existence matters!). -/
def hasPf4FindJ (d S ri : ℕ) : ℕ → Bool
  | 0 => false
  | j' + 1 =>
      if ri.testBit j' then
        forceNat ((S >>> (j' * 16)) &&& 65535) fun rj =>
        anyBelow d fun c =>
          forceNat ((S >>> (c * 16)) &&& 65535) fun rc =>
          let d1 := if ri.testBit c then rc ^^^ rj else rc
          let diff := if rj.testBit c then d1 ^^^ ri else d1
          diff != 0
      else hasPf4FindJ d S ri j'

def hasPf4FindI (d S : ℕ) : ℕ → Bool
  | 0 => false
  | i' + 1 =>
      forceNat ((S >>> (i' * 16)) &&& 65535) fun ri =>
      if ri == 0 then hasPf4FindI d S i'
      else hasPf4FindJ d S ri i'

def hasPf4Packed (d S : ℕ) : Bool :=
  if S == 0 then false else hasPf4FindI d S d

private theorem pf4Bool_of_diff_bit {d s : ℕ} (i j c e : Fin d)
    (hij : quadBit d s i j = true)
    (hdiff : ((altRowNat d s c ^^^ (if (altRowNat d s i).testBit c.val then altRowNat d s j else 0)) ^^^
              (if (altRowNat d s j).testBit c.val then altRowNat d s i else 0)).testBit e.val = true) :
    pf4Bool d s i j c e = true := by
  simp only [Nat.testBit_xor] at hdiff
  have hite : ∀ (b : Bool) (x : ℕ), (if b then x else 0).testBit e.val = (b && x.testBit e.val) := fun b x => by
    cases b <;> simp
  rw [hite, hite, testBit_altRowNat, testBit_altRowNat, testBit_altRowNat,
      testBit_altRowNat, testBit_altRowNat] at hdiff
  unfold pf4Bool
  rw [hij, Bool.true_and]
  have h1 : quadBit d s j c = quadBit d s c j := quadBit_symm d s j c
  rw [← h1] at *
  have hcomm : ∀ a b c d' e' : Bool,
      xor (xor a (b && c)) (d' && e') = xor (xor a (b && c)) (e' && d') := by decide
  rw [← hcomm]; exact hdiff

theorem findPf4Packed_sound {d s a b c e : ℕ} (hd : d ≤ 16)
    (h : findPf4Packed d (packMatOfMask d s) = some (a, b, c, e)) :
    ∃ (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d),
      pf4Bool d s ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ = true := by
  have hE : ∀ (diff k e' : ℕ), findPf4DiffE d diff k = some e' → e' < k ∧ diff.testBit e' = true := by
    intro diff k; induction k with
    | zero => intro _ h1; simp [findPf4DiffE] at h1
    | succ k' ih =>
        intro e' h1; simp only [findPf4DiffE] at h1
        split_ifs at h1 with hb
        · injection h1 with h2; subst h2; exact ⟨by omega, hb⟩
        · obtain ⟨hlt, hb2⟩ := ih e' h1; exact ⟨by omega, hb2⟩
  have hC : ∀ (i j : Fin d) (k c' e' : ℕ), k ≤ d →
      quadBit d s i j = true →
      findPf4ScanC d (packMatOfMask d s) (altRowNat d s i) (altRowNat d s j) k = some (c', e') →
      ∃ (hc : c' < d) (he : e' < d), pf4Bool d s i j ⟨c', hc⟩ ⟨e', he⟩ = true := by
    intro i j k; induction k with
    | zero => intro _ _ _ _ h1; simp [findPf4ScanC] at h1
    | succ k' ih =>
        intro c' e' hk hij h1
        simp only [findPf4ScanC, forceNat_eq] at h1
        have hk' : k' < d := by omega
        rw [row_packMatOfMask hd ⟨k', hk'⟩] at h1
        set d1 := if (altRowNat d s i).testBit k' then altRowNat d s ⟨k', hk'⟩ ^^^ altRowNat d s j else altRowNat d s ⟨k', hk'⟩
        set diff := if (altRowNat d s j).testBit k' then d1 ^^^ altRowNat d s i else d1
        have hdiff_eq : diff = (altRowNat d s ⟨k', hk'⟩ ^^^ (if (altRowNat d s i).testBit k' then altRowNat d s j else 0)) ^^^
            (if (altRowNat d s j).testBit k' then altRowNat d s i else 0) := by
          simp only [diff, d1]; cases (altRowNat d s i).testBit k' <;> cases (altRowNat d s j).testBit k' <;> simp
        by_cases h0 : (diff == 0) = true
        · rw [ite_eq_left h0] at h1; exact ih c' e' (by omega) hij h1
        · rw [ite_eq_right h0] at h1
          cases hde : findPf4DiffE d diff d with
          | none => rw [hde] at h1; exact ih c' e' (by omega) hij h1
          | some ev =>
              rw [hde] at h1; injection h1 with hpair
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              obtain ⟨hev_lt, hev_bit⟩ := hE diff d ev hde
              rw [hdiff_eq] at hev_bit
              exact ⟨hk', hev_lt, pf4Bool_of_diff_bit i j ⟨k', hk'⟩ ⟨ev, hev_lt⟩ hij hev_bit⟩
  have hJ : ∀ (i : Fin d) (k : ℕ), k ≤ d →
      findPf4FindJ d (packMatOfMask d s) (altRowNat d s i) i.val k = some (a, b, c, e) →
      ∃ (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d),
        pf4Bool d s ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ = true := by
    intro i k; induction k with
    | zero => intro _ h1; simp [findPf4FindJ] at h1
    | succ k' ih =>
        intro hk h1; simp only [findPf4FindJ] at h1
        have hk' : k' < d := by omega
        by_cases hb : (altRowNat d s i).testBit k' = true
        · rw [ite_eq_left hb] at h1; simp only [forceNat_eq] at h1
          rw [row_packMatOfMask hd ⟨k', hk'⟩] at h1
          cases hsc : findPf4ScanC d (packMatOfMask d s) (altRowNat d s i) (altRowNat d s ⟨k', hk'⟩) d with
          | none => rw [hsc] at h1; simp at h1
          | some ce =>
              rcases ce with ⟨c', e'⟩; rw [hsc] at h1
              injection h1 with hq
              rcases Prod.mk.inj hq with ⟨rfl, hq2⟩
              rcases Prod.mk.inj hq2 with ⟨rfl, hq3⟩
              rcases Prod.mk.inj hq3 with ⟨rfl, rfl⟩
              have hij : quadBit d s i ⟨k', hk'⟩ = true := by rwa [← testBit_altRowNat]
              obtain ⟨hc, he, hpf⟩ := hC i ⟨k', hk'⟩ d c' e' le_rfl hij hsc
              exact ⟨i.isLt, hk', hc, he, hpf⟩
        · rw [ite_eq_right hb] at h1; exact ih (by omega) h1
  have hI : ∀ (k : ℕ), k ≤ d →
      findPf4FindI d (packMatOfMask d s) k = some (a, b, c, e) →
      ∃ (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d),
        pf4Bool d s ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ = true := by
    intro k; induction k with
    | zero => intro _ h1; simp [findPf4FindI] at h1
    | succ k' ih =>
        intro hk h1; simp only [findPf4FindI, forceNat_eq] at h1
        have hk' : k' < d := by omega
        rw [row_packMatOfMask hd ⟨k', hk'⟩] at h1
        split_ifs at h1
        · exact ih (by omega) h1
        · exact hJ ⟨k', hk'⟩ k' (by omega) h1
  unfold findPf4Packed at h; split_ifs at h
  exact hI d le_rfl h

theorem hasPf4Packed_sound {d s : ℕ} (hd : d ≤ 16)
    (h : hasPf4Packed d (packMatOfMask d s) = true) :
    ∃ a b c e : Fin d, pf4Bool d s a b c e = true := by
  have hJ : ∀ (i : Fin d) (k : ℕ), k ≤ d →
      hasPf4FindJ d (packMatOfMask d s) (altRowNat d s i) k = true →
      ∃ a b c e : Fin d, pf4Bool d s a b c e = true := by
    intro i k; induction k with
    | zero => intro _ h1; simp [hasPf4FindJ] at h1
    | succ k' ih =>
        intro hk h1; simp only [hasPf4FindJ] at h1
        have hk' : k' < d := by omega
        by_cases hb : (altRowNat d s i).testBit k' = true
        · rw [ite_eq_left hb] at h1; simp only [forceNat_eq] at h1
          rw [row_packMatOfMask hd ⟨k', hk'⟩] at h1
          obtain ⟨cv, hcv, hdiff_ne⟩ := anyBelow_eq_true.mp h1
          simp only [bne_iff_ne, ne_eq] at hdiff_ne
          rw [row_packMatOfMask hd ⟨cv, hcv⟩] at hdiff_ne
          set diff := (altRowNat d s ⟨cv, hcv⟩ ^^^ (if (altRowNat d s i).testBit cv then altRowNat d s ⟨k', hk'⟩ else 0)) ^^^
              (if (altRowNat d s ⟨k', hk'⟩).testBit cv then altRowNat d s i else 0)
          have hdiff_eq : (if (altRowNat d s ⟨k', hk'⟩).testBit cv then
              (if (altRowNat d s i).testBit cv then altRowNat d s ⟨cv, hcv⟩ ^^^ altRowNat d s ⟨k', hk'⟩ else altRowNat d s ⟨cv, hcv⟩) ^^^ altRowNat d s i
            else if (altRowNat d s i).testBit cv then altRowNat d s ⟨cv, hcv⟩ ^^^ altRowNat d s ⟨k', hk'⟩ else altRowNat d s ⟨cv, hcv⟩) = diff := by
            simp only [diff]; cases (altRowNat d s i).testBit cv <;> cases (altRowNat d s ⟨k', hk'⟩).testBit cv <;> simp
          rw [hdiff_eq] at hdiff_ne
          have hdiff_lt : diff < 2 ^ d := by
            have hite_lt : ∀ (b : Bool) (x : ℕ), x < 2 ^ d → (if b then x else 0) < 2 ^ d := fun b x hx => by
              cases b; exact Nat.two_pow_pos d; exact hx
            exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (altRowNat_lt d s _) (hite_lt _ _ (altRowNat_lt d s _)))
              (hite_lt _ _ (altRowNat_lt d s _))
          have hex : ∃ ev : ℕ, ev < d ∧ diff.testBit ev = true := by
            by_contra hno; push Not at hno; apply hdiff_ne
            apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
            by_cases ht : t < d
            · exact Bool.eq_false_iff.mpr (hno t ht)
            · exact Nat.testBit_lt_two_pow (hdiff_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          obtain ⟨ev, hev, hev_bit⟩ := hex
          have hij : quadBit d s i ⟨k', hk'⟩ = true := by rwa [← testBit_altRowNat]
          exact ⟨i, ⟨k', hk'⟩, ⟨cv, hcv⟩, ⟨ev, hev⟩, pf4Bool_of_diff_bit i ⟨k', hk'⟩ ⟨cv, hcv⟩ ⟨ev, hev⟩ hij hev_bit⟩
        · rw [ite_eq_right hb] at h1; exact ih (by omega) h1
  have hI : ∀ (k : ℕ), k ≤ d →
      hasPf4FindI d (packMatOfMask d s) k = true →
      ∃ a b c e : Fin d, pf4Bool d s a b c e = true := by
    intro k; induction k with
    | zero => intro _ h1; simp [hasPf4FindI] at h1
    | succ k' ih =>
        intro hk h1; simp only [hasPf4FindI, forceNat_eq] at h1
        have hk' : k' < d := by omega
        rw [row_packMatOfMask hd ⟨k', hk'⟩] at h1
        split_ifs at h1
        · exact ih (by omega) h1
        · exact hJ ⟨k', hk'⟩ k' (by omega) h1
  unfold hasPf4Packed at h; split_ifs at h
  exact hI d le_rfl h

/-- Fast packed 6×6 Pfaffian check on packed matrix `S`. -/
def pf6Packed (S i0 i1 i2 i3 i4 i5 : ℕ) : Bool :=
  let b (x y : ℕ) : Bool := S.testBit (x * 16 + y)
  let pf4 (p q r s : ℕ) : Bool :=
    xor (xor (b p q && b r s) (b p r && b q s)) (b p s && b q r)
  xor (xor (xor (b i0 i1 && pf4 i2 i3 i4 i5) (b i0 i2 && pf4 i1 i3 i4 i5))
           (xor (b i0 i3 && pf4 i1 i2 i4 i5) (b i0 i4 && pf4 i1 i2 i3 i5)))
      (b i0 i5 && pf4 i1 i2 i3 i4)

theorem pf6Packed_eq_pf6Bool {d s : ℕ} (hd : d ≤ 16) (i0 i1 i2 i3 i4 i5 : Fin d) :
    pf6Packed (packMatOfMask d s) i0.val i1.val i2.val i3.val i4.val i5.val =
      pf6Bool d s i0 i1 i2 i3 i4 i5 := by
  unfold pf6Packed pf6Bool pf4Bool
  simp only [testBit_packMatOfMask hd]

/-- Fast packed `b1_same` checker on packed `Nat` matrices `r0M`, `mfM` (`S = r0M ^^^ mfM`). -/
def checkB1SamePacked (d m_vec r0M mfM : ℕ) : Bool :=
  forceNat (r0M ^^^ mfM) fun S =>
  match findPf4Packed d S with
  | none => false
  | some (p0, p1, p2, p3) =>
      if anyBelow d (fun i5 => anyBelow i5 (fun i4 => pf6Packed S p0 p1 p2 p3 i4 i5)) then
        true
      else
        forceNat ((S >>> (p0 * 16)) &&& 65535) fun r0 =>
        forceNat ((S >>> (p1 * 16)) &&& 65535) fun r1 =>
        forceNat ((S >>> (p2 * 16)) &&& 65535) fun r2 =>
        forceNat ((S >>> (p3 * 16)) &&& 65535) fun r3 =>
        let s01 := r0.testBit p1; let s02 := r0.testBit p2; let s03 := r0.testBit p3
        let s12 := r1.testBit p2; let s13 := r1.testBit p3; let s23 := r2.testBit p3
        anyBelow d fun k =>
          if k == p0 || k == p1 || k == p2 || k == p3 then false
          else
            let y0 := r0.testBit k; let y1 := r1.testBit k; let y2 := r2.testBit k; let y3 := r3.testBit k
            let c0 := xor (xor (s23 && y1) (s13 && y2)) (s12 && y3)
            let c1 := xor (xor (s23 && y0) (s03 && y2)) (s02 && y3)
            let c2 := xor (xor (s13 && y0) (s03 && y1)) (s01 && y3)
            let c3 := xor (xor (s12 && y0) (s02 && y1)) (s01 && y2)
            forceNat ((1 <<< k) ^^^
              (if c0 then 1 <<< p0 else 0) ^^^
              (if c1 then 1 <<< p1 else 0) ^^^
              (if c2 then 1 <<< p2 else 0) ^^^
              (if c3 then 1 <<< p3 else 0)) fun v =>
            allBelow d (fun i => !(parity64 (v &&& ((S >>> (i * 16)) &&& 65535)))) &&
            parity64 (v &&& m_vec)

/-- Fast packed `b2_in` / `b3_in` checker on packed `Nat` matrices `Mq`, `r0M`, `mfM`. -/
def checkB23InPacked (d Mq r0M mfM : ℕ) : Bool :=
  forceNat (r0M ^^^ mfM) fun S =>
  hasPf4Packed d S ||
  ((S != 0) &&
   allBelow d fun i =>
     forceNat ((S >>> (i * 16)) &&& 65535) fun ri =>
     checkDeg3ZeroPacked d Mq ri)

/-- Ultra-fast tree-enumerated `outMfsPacked`: returns `List ℕ` of packed matrices for `mf ∉ Q_trap`! -/
def outMfsPackedGo (qtChecks : List ℕ) : List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], _, mf, curM, acc =>
      if qtChecks.all (fun c => !(parity64 (c &&& mf))) then acc else curM :: acc
  | b :: bs, bit, mf, curM, acc =>
      let acc1 := outMfsPackedGo qtChecks bs (bit <<< 1) mf curM acc
      forceNat (curM ^^^ b) fun nextM =>
      outMfsPackedGo qtChecks bs (bit <<< 1) (mf ^^^ bit) nextM acc1

def outMfsPacked (bmats : List ℕ) (qtChecks : List ℕ) : List ℕ :=
  outMfsPackedGo qtChecks bmats 1 0 0 []

theorem mem_outMfsPacked {d r₁ : ℕ} (hd : d ≤ 16) (hr₁ : r₁ ≤ 64)
    (qms : Fin r₁ → ℕ) (qtChecks : List ℕ)
    (hchk_lt : qtChecks.all (fun c => c < 1 <<< r₁) = true)
    {mf : ℕ} (hmf_lt : mf < 2 ^ r₁) (hout : inDualKernel r₁ qtChecks mf = false) :
    packMatOfMask d (qCombMask qms mf) ∈ outMfsPacked (basisPackedMats d qms) qtChecks := by
  have hin_eq : qtChecks.all (fun c => !(parity64 (c &&& mf))) = false := by
    unfold inDualKernel at hout
    rw [List.all_eq_false] at hout ⊢
    rcases hout with ⟨c, hcm, hcf⟩
    refine ⟨c, hcm, ?_⟩
    have hclt : c < 2 ^ r₁ := by
      have := of_decide_eq_true (List.all_eq_true.mp hchk_lt c hcm)
      rwa [Nat.one_shiftLeft] at this
    rwa [parity64_eq_parityBits hr₁ (and_lt_two_pow_left hclt)]
  -- Also prove `outMfsPackedGo` only prepends elements (monotonicity in `acc`):
  have hmono : ∀ (l : List ℕ) (bit curMf curM : ℕ) (acc : List ℕ) (x : ℕ),
      x ∈ acc → x ∈ outMfsPackedGo qtChecks l bit curMf curM acc := by
    intro l; induction l with
    | nil =>
        intro _ _ _ acc x hx; simp only [outMfsPackedGo]
        split_ifs; exact hx; exact List.mem_cons_of_mem _ hx
    | cons b bs ih =>
        intro bit curMf curM acc x hx
        simp only [outMfsPackedGo, forceNat_eq]
        exact ih _ _ _ _ x (ih _ _ _ _ x hx)
  -- Descend `basisPackedMats d qms` along the bits of `mf`!
  have hgo : ∀ (l : List (Fin r₁)) (k curMf curQ : ℕ) (acc : List ℕ),
      (∀ (i : ℕ) (hi : i < l.length), (l[i]).val = k + i) →
      l.length + k = r₁ →
      (∀ t < k, curMf.testBit t = mf.testBit t) →
      (∀ t ≥ k, curMf.testBit t = false) →
      packMatOfMask d (l.foldl (fun a r => if mf.testBit r.val then a ^^^ qms r else a) curQ) ∈
        outMfsPackedGo qtChecks (l.map fun r => packMatOfMask d (qms r)) (1 <<< k) curMf (packMatOfMask d curQ) acc := by
    intro l; induction l with
    | nil =>
        intro k curMf curQ acc _ hlen hlo hhi
        have hk : k = r₁ := by simpa using hlen
        subst hk
        have hmf_eq : curMf = mf := by
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < k
          · exact hlo t ht
          · rw [hhi t (by omega), Nat.testBit_lt_two_pow (hmf_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
        subst hmf_eq
        simp only [List.map_nil, List.foldl_nil, outMfsPackedGo, hin_eq, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_self ..
    | cons r rs ih =>
        intro k curMf curQ acc hidx hlen hlo hhi
        have hrk : r.val = k := by have := hidx 0 (by simp); simpa using this
        have hrs : ∀ (i : ℕ) (hi : i < rs.length), (rs[i]).val = (k + 1) + i := fun i hi => by
          have := hidx (i + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this; omega
        have hbit : (1 <<< k) <<< 1 = 1 <<< (k + 1) := by
          rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.pow_succ]; ring
        simp only [List.map_cons, List.foldl_cons, outMfsPackedGo, forceNat_eq, hrk, hbit]
        cases hbm : mf.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply hmono
          exact ih (k + 1) curMf curQ acc hrs (by simp at hlen; omega)
            (fun t ht => by
              by_cases h : t = k
              · subst h; rw [hhi t le_rfl, hbm]
              · exact hlo t (by omega))
            (fun t ht => hhi t (by omega))
        · simp only [↓reduceIte, ← packMatOfMask_xor hd]
          exact ih (k + 1) (curMf ^^^ (1 <<< k)) (curQ ^^^ qms r) _ hrs (by simp at hlen; omega)
            (fun t ht => by
              rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
              by_cases h : t = k
              · subst h; rw [hhi t le_rfl, hbm]; simp
              · simp [Ne.symm h, hlo t (by omega)])
            (fun t ht => by
              rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, hhi t (by omega)]
              simp [show k ≠ t by omega])
  unfold outMfsPacked basisPackedMats qCombMask
  simpa [packMatOfMask_zero hd] using hgo (List.finRange r₁) 0 0 0 []
    (fun i hi => by simp) (by simp) (fun t ht => by omega) (fun t _ => by simp)

/-! ## Section 6: Single-Pass Shared `SigTree` + Pruned MSB-Down Canonical 2-Plane `sig4` Checker -/

/-- Sorted BST mapping `targetSig ↦ allowedPlanes` (ONE pass per trap checks ALL plane profiles!). -/
inductive SigTree where
  | empty
  | node (key : ℕ) (planes : List (ℕ × ℕ)) (lChild rChild : SigTree)

def sigTreeLookup : SigTree → ℕ → Option (List (ℕ × ℕ))
  | .empty, _ => none
  | .node k ps l r, x =>
      if x == k then some ps
      else if x < k then sigTreeLookup l x
      else sigTreeLookup r x

def sigTreeBloomOk (bloom : ℕ) : SigTree → Bool
  | .empty => true
  | .node k _ l r => bloom.testBit (k &&& 1023) && sigTreeBloomOk bloom l && sigTreeBloomOk bloom r

theorem bloom_of_sigTreeLookup {bloom : ℕ} {t : SigTree} {k : ℕ} {ps : List (ℕ × ℕ)}
    (hok : sigTreeBloomOk bloom t = true) (hget : sigTreeLookup t k = some ps) :
    bloom.testBit (k &&& 1023) = true := by
  induction t with
  | empty => simp [sigTreeLookup] at hget
  | node key val l r ihl ihr =>
      simp only [sigTreeBloomOk, Bool.and_eq_true] at hok
      simp only [sigTreeLookup] at hget
      split_ifs at hget with h1 h2
      · rw [beq_iff_eq.mp h1]; exact hok.1.1
      · exact ihl hok.1.2 hget
      · exact ihr hok.2 hget

/-- Packed `sig4` over `quads : List ℕ` (packed 4-tuples) using packed alternating matrices `M1, M2`. -/
def sig4PackedGo (M1 M2 : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | q :: qs, bit, acc =>
      if deg4BitPacked M1 M2 q then
        forceNat (acc ^^^ bit) (sig4PackedGo M1 M2 qs (bit <<< 1))
      else sig4PackedGo M1 M2 qs (bit <<< 1) acc

def sig4Packed (quads : List ℕ) (M1 M2 : ℕ) : ℕ :=
  sig4PackedGo M1 M2 quads 1 0

theorem sig4Packed_zero_left (quads : List ℕ) (M2 : ℕ) : sig4Packed quads 0 M2 = 0 := by
  unfold sig4Packed
  have h : ∀ (l : List ℕ) (bit : ℕ), sig4PackedGo 0 M2 l bit 0 = 0 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons q qs ih =>
        intro bit; simp only [sig4PackedGo, deg4BitPacked, Nat.zero_testBit, Bool.false_and,
          Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        exact ih _
  exact h quads 1

theorem sig4Packed_zero_right (quads : List ℕ) (M1 : ℕ) : sig4Packed quads M1 0 = 0 := by
  unfold sig4Packed
  have h : ∀ (l : List ℕ) (bit : ℕ), sig4PackedGo M1 0 l bit 0 = 0 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons q qs ih =>
        intro bit; simp only [sig4PackedGo, deg4BitPacked, Nat.zero_testBit,
          Bool.and_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        exact ih _
  exact h quads 1

private theorem deg4BitPacked_xor_left (M1a M1b M2 q : ℕ) :
    deg4BitPacked (M1a ^^^ M1b) M2 q = xor (deg4BitPacked M1a M2 q) (deg4BitPacked M1b M2 q) := by
  unfold deg4BitPacked; simp only [Nat.testBit_xor]
  have hd : ∀ x y p : Bool, (xor x y && p) = xor (x && p) (y && p) := by decide
  have h4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
  have h6 : ∀ a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Bool,
      xor (xor (xor (xor a1 a2) (xor b1 b2)) (xor (xor c1 c2) (xor d1 d2))) (xor (xor e1 e2) (xor f1 f2)) =
      xor (xor (xor (xor a1 b1) (xor c1 d1)) (xor e1 f1))
          (xor (xor (xor a2 b2) (xor c2 d2)) (xor e2 f2)) := by
    intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2
    rw [h4 a1 a2 b1 b2, h4 c1 c2 d1 d2, h4 e1 e2 f1 f2,
        h4 (xor a1 b1) (xor a2 b2) (xor c1 d1) (xor c2 d2), h4]
  rw [hd, hd, hd, hd, hd, hd]; exact h6 _ _ _ _ _ _ _ _ _ _ _ _

private theorem deg4BitPacked_xor_right (M1 M2a M2b q : ℕ) :
    deg4BitPacked M1 (M2a ^^^ M2b) q = xor (deg4BitPacked M1 M2a q) (deg4BitPacked M1 M2b q) := by
  unfold deg4BitPacked; simp only [Nat.testBit_xor]
  have hd : ∀ p x y : Bool, (p && xor x y) = xor (p && x) (p && y) := by decide
  have h4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
  have h6 : ∀ a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Bool,
      xor (xor (xor (xor a1 a2) (xor b1 b2)) (xor (xor c1 c2) (xor d1 d2))) (xor (xor e1 e2) (xor f1 f2)) =
      xor (xor (xor (xor a1 b1) (xor c1 d1)) (xor e1 f1))
          (xor (xor (xor a2 b2) (xor c2 d2)) (xor e2 f2)) := by
    intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2
    rw [h4 a1 a2 b1 b2, h4 c1 c2 d1 d2, h4 e1 e2 f1 f2,
        h4 (xor a1 b1) (xor a2 b2) (xor c1 d1) (xor c2 d2), h4]
  rw [hd, hd, hd, hd, hd, hd]; exact h6 _ _ _ _ _ _ _ _ _ _ _ _

theorem sig4Packed_xor_left (quads : List ℕ) (M1a M1b M2 : ℕ) :
    sig4Packed quads (M1a ^^^ M1b) M2 = sig4Packed quads M1a M2 ^^^ sig4Packed quads M1b M2 := by
  unfold sig4Packed
  have h : ∀ (l : List ℕ) (bit a1 a2 : ℕ),
      sig4PackedGo (M1a ^^^ M1b) M2 l bit (a1 ^^^ a2) =
      sig4PackedGo M1a M2 l bit a1 ^^^ sig4PackedGo M1b M2 l bit a2 := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons q qs ih =>
        intro bit a1 a2
        simp only [sig4PackedGo, deg4BitPacked_xor_left]
        cases deg4BitPacked M1a M2 q <;> cases deg4BitPacked M1b M2 q <;> simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, forceNat_eq]
        · exact ih _ a1 a2
        · rw [← ih (bit <<< 1) a1 (a2 ^^^ bit)]; congr 1; rw [Nat.xor_assoc]
        · rw [← ih (bit <<< 1) (a1 ^^^ bit) a2]; congr 1; apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]; cases a1.testBit t <;> cases a2.testBit t <;> cases bit.testBit t <;> rfl
        · rw [← ih (bit <<< 1) (a1 ^^^ bit) (a2 ^^^ bit)]; congr 1
          apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
          cases a1.testBit t <;> cases a2.testBit t <;> cases bit.testBit t <;> rfl
  simpa using h quads 1 0 0

theorem sig4Packed_xor_right (quads : List ℕ) (M1 M2a M2b : ℕ) :
    sig4Packed quads M1 (M2a ^^^ M2b) = sig4Packed quads M1 M2a ^^^ sig4Packed quads M1 M2b := by
  unfold sig4Packed
  have h : ∀ (l : List ℕ) (bit a1 a2 : ℕ),
      sig4PackedGo M1 (M2a ^^^ M2b) l bit (a1 ^^^ a2) =
      sig4PackedGo M1 M2a l bit a1 ^^^ sig4PackedGo M1 M2b l bit a2 := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons q qs ih =>
        intro bit a1 a2
        simp only [sig4PackedGo, deg4BitPacked_xor_right]
        cases deg4BitPacked M1 M2a q <;> cases deg4BitPacked M1 M2b q <;> simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, forceNat_eq]
        · exact ih _ a1 a2
        · rw [← ih (bit <<< 1) a1 (a2 ^^^ bit)]; congr 1; rw [Nat.xor_assoc]
        · rw [← ih (bit <<< 1) (a1 ^^^ bit) a2]; congr 1; apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]; cases a1.testBit t <;> cases a2.testBit t <;> cases bit.testBit t <;> rfl
        · rw [← ih (bit <<< 1) (a1 ^^^ bit) (a2 ^^^ bit)]; congr 1
          apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
          cases a1.testBit t <;> cases a2.testBit t <;> cases bit.testBit t <;> rfl
  simpa using h quads 1 0 0

theorem exists_deg4Bit_of_sig4Packed_ne_zero {d q1m q2m : ℕ} (hd : d ≤ 16)
    {quads : List ℕ} (hvalid : quads.all (quadValidNat d) = true)
    (hne : sig4Packed quads (packMatOfMask d q1m) (packMatOfMask d q2m) ≠ 0) :
    ∃ a b c e : Fin d, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      deg4Bit d q1m q2m a b c e = true := by
  by_contra hno; push Not at hno
  apply hne; unfold sig4Packed
  have h : ∀ (l : List ℕ) (bit : ℕ), l.all (quadValidNat d) = true →
      sig4PackedGo (packMatOfMask d q1m) (packMatOfMask d q2m) l bit 0 = 0 := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons q qs ih =>
        intro bit hv; rw [List.all_cons, Bool.and_eq_true] at hv
        obtain ⟨ha, hb, hc, he, h01, h02, h03, h12, h13, h23⟩ := quadValidNat_elim hv.1
        have hfalse : deg4BitPacked (packMatOfMask d q1m) (packMatOfMask d q2m) q = false := by
          rw [deg4BitPacked_eq hd ha hb hc he]
          exact Bool.eq_false_iff.mpr (hno ⟨t0 q, ha⟩ ⟨t1 q, hb⟩ ⟨t2 q, hc⟩ ⟨t3 q, he⟩
            (fun h => h01 (congrArg Fin.val h)) (fun h => h02 (congrArg Fin.val h))
            (fun h => h03 (congrArg Fin.val h)) (fun h => h12 (congrArg Fin.val h))
            (fun h => h13 (congrArg Fin.val h)) (fun h => h23 (congrArg Fin.val h)))
        simp only [sig4PackedGo, hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih _ hv.2
  exact h quads 1 hvalid

def msbGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, x, acc => if x < 2 then acc else msbGo f (x >>> 1) (acc + 1)

def msbPosFast (n : ℕ) : ℕ := msbGo 16 n 0

theorem msbPosFast_spec {n : ℕ} (hpos : 0 < n) (hlt : n < 2 ^ 16) :
    2 ^ msbPosFast n ≤ n ∧ n < 2 ^ (msbPosFast n + 1) := by
  unfold msbPosFast
  have h : ∀ (f x acc : ℕ), 0 < x → x < 2 ^ f →
      2 ^ (msbGo f x acc - acc) ≤ x ∧ x < 2 ^ (msbGo f x acc - acc + 1) ∧ acc ≤ msbGo f x acc := by
    intro f; induction f with
    | zero => intro x _ hx hlt; simp at hlt; omega
    | succ f' ih =>
        intro x acc hx hlt
        simp only [msbGo]
        by_cases h2 : x < 2
        · simp only [h2, ↓reduceIte, Nat.sub_self, Nat.zero_add]
          exact ⟨by simp; omega, by simp; omega, le_rfl⟩
        · simp only [h2, ↓reduceIte]
          have hxr : x >>> 1 = x / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
          rw [hxr]
          have hlt' : x / 2 < 2 ^ f' :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rw [Nat.pow_succ] at hlt; omega)
          have h1 := ih (x / 2) (acc + 1) (by omega) hlt'
          have h1a := h1.1; have h1b := h1.2.1; have h1c := h1.2.2
          have hsub : msbGo f' (x / 2) (acc + 1) - acc = (msbGo f' (x / 2) (acc + 1) - (acc + 1)) + 1 := by omega
          rw [hsub, Nat.pow_succ, Nat.pow_succ]
          have hdm := Nat.div_add_mod x 2
          have hml := Nat.mod_lt x (by decide : 0 < 2)
          refine ⟨by omega, by omega, by omega⟩
  have h1 := h 16 n 0 hpos hlt
  simpa using ⟨h1.1, h1.2.1⟩

/-- Pruned MSB-down canonical 2-plane DFS checking ALL target signatures via `bloom` + `sigTree`! -/
def dfsCanonSig (i1 p1 bloom : ℕ) (sigTree : SigTree) :
    List ℕ → ℕ → Bool → ℕ → ℕ → Bool
  | [], _, _, i2, sig =>
      if !(bloom.testBit (sig &&& 1023)) then true
      else match sigTreeLookup sigTree sig with
        | none => true
        | some allowed => allowed.contains (i1, i2)
  | rs :: rest, k, above, i2, sig =>
      if k == p1 then
        if !above then true
        else dfsCanonSig i1 p1 bloom sigTree rest (k - 1) true i2 sig
      else if k > p1 then
        dfsCanonSig i1 p1 bloom sigTree rest (k - 1) above i2 sig &&
        forceNat (sig ^^^ rs) fun sig' =>
        dfsCanonSig i1 p1 bloom sigTree rest (k - 1) true (i2 ^^^ (1 <<< k)) sig'
      else
        dfsCanonSig i1 p1 bloom sigTree rest (k - 1) true i2 sig &&
        forceNat (sig ^^^ rs) fun sig' =>
        dfsCanonSig i1 p1 bloom sigTree rest (k - 1) true (i2 ^^^ (1 <<< k)) sig'

def xorList : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => forceNat (x ^^^ y) fun z => z :: xorList xs ys
  | _, _ => []

def checkSig4Outer (kB bloom : ℕ) (sigTree : SigTree) :
    List (List ℕ) → ℕ → ℕ → List ℕ → Bool
  | [], _, i1, rowRev =>
      if i1 == 0 then true
      else
        forceNat (msbPosFast i1) fun p1 =>
        if p1 + 1 >= kB then true
        else dfsCanonSig i1 p1 bloom sigTree rowRev (kB - 1) false 0 0
  | tRow :: rest, bit, i1, rowRev =>
      checkSig4Outer kB bloom sigTree rest (bit <<< 1) i1 rowRev &&
      forceNatList (xorList rowRev tRow) fun rowRev' =>
      checkSig4Outer kB bloom sigTree rest (bit <<< 1) (i1 ^^^ bit) rowRev'

/-- Build `kB × kB` `sig4` table (`row a` reversed: `b = kB-1 .. 0`) and run ONE pass of `checkSig4Outer`! -/
def checkTrapSig4 {kB : ℕ} (bmats : List ℕ) (qtBasis : Fin kB → ℕ)
    (quads : List ℕ) (bloom : ℕ) (sigTree : SigTree) : Bool :=
  (kB ≤ 16) &&
  sigTreeBloomOk bloom sigTree &&
  forceNatList ((List.finRange kB).map (fun j => packMatComb bmats (qtBasis j))) fun qtMs =>
  let qtMsRev := qtMs.reverse
  let tab : List (List ℕ) := qtMs.map (fun Ma => qtMsRev.map (fun Mb => sig4Packed quads Ma Mb))
  checkSig4Outer kB bloom sigTree tab 1 0 (List.replicate kB 0)

private theorem testBit_msb_zero_of_lt_xor {i1 i2 p1 : ℕ}
    (h1lo : 2 ^ p1 ≤ i1) (h1hi : i1 < 2 ^ (p1 + 1)) (h23 : i2 < (i1 ^^^ i2)) :
    i2.testBit p1 = false := by
  have hi1_p1 : i1.testBit p1 = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : i1 / 2 ^ p1 = 1 := by
      have hpos : 0 < 2 ^ p1 := Nat.two_pow_pos p1
      have hlt2 : i1 < 2 ^ p1 * 2 := by simpa [Nat.pow_succ] using h1hi
      have hge1 : 1 ≤ i1 / 2 ^ p1 := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hlt2' : i1 / 2 ^ p1 < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    rw [this]; rfl
  by_contra htrue
  have hi2_p1 : i2.testBit p1 = true := Bool.eq_true_of_not_eq_false htrue
  -- Above `p1`, `i1 ^^^ i2` equals `i2`; at `p1`, `i2` has `1` while `i1 ^^^ i2` has `0`, so `i1 ^^^ i2 < i2`!
  have hdiv : (i1 ^^^ i2) / 2 ^ (p1 + 1) = i2 / 2 ^ (p1 + 1) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor]
    have h0 : i1.testBit (p1 + 1 + t) = false :=
      Nat.testBit_lt_two_pow (h1hi.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h0]
  have hrem_i2 : 2 ^ p1 ≤ i2 % 2 ^ (p1 + 1) := by
    have hbit : (i2 % 2 ^ (p1 + 1)).testBit p1 = true := by
      rw [Nat.testBit_mod_two_pow]; simp [hi2_p1]
    by_contra hlt
    have h0 : (i2 % 2 ^ (p1 + 1)).testBit p1 = false := Nat.testBit_lt_two_pow (by omega)
    rw [h0] at hbit; exact absurd hbit (by decide)
  have hrem_xor : (i1 ^^^ i2) % 2 ^ (p1 + 1) < 2 ^ p1 := by
    have hlt2 : (i1 ^^^ i2) % 2 ^ (p1 + 1) < 2 ^ (p1 + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbit : ((i1 ^^^ i2) % 2 ^ (p1 + 1)).testBit p1 = false := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, hi1_p1, hi2_p1]; simp
    have hdiv2 : ((i1 ^^^ i2) % 2 ^ (p1 + 1)) / 2 ^ p1 = 0 := by
      have hpos : 0 < 2 ^ p1 := Nat.two_pow_pos p1
      have hle1 : ((i1 ^^^ i2) % 2 ^ (p1 + 1)) / 2 ^ p1 < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.pow_succ] at hlt2; omega)
      have hmod0 : (((i1 ^^^ i2) % 2 ^ (p1 + 1)) / 2 ^ p1) % 2 = 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hbit
        have hltm := Nat.mod_lt (((i1 ^^^ i2) % 2 ^ (p1 + 1)) / 2 ^ p1) (by decide : 0 < 2)
        by_contra hne
        have h1 : (((i1 ^^^ i2) % 2 ^ (p1 + 1)) / 2 ^ p1) % 2 = 1 := by omega
        rw [h1] at hbit; exact absurd hbit (by decide)
      generalize ((i1 ^^^ i2) % 2 ^ (p1 + 1)) / 2 ^ p1 = q at hle1 hmod0 ⊢
      omega
    have hdm := Nat.div_add_mod ((i1 ^^^ i2) % 2 ^ (p1 + 1)) (2 ^ p1)
    rw [hdiv2, mul_zero, zero_add] at hdm
    have hml := Nat.mod_lt ((i1 ^^^ i2) % 2 ^ (p1 + 1)) (Nat.two_pow_pos p1)
    omega
  have hdm1 := Nat.div_add_mod (i1 ^^^ i2) (2 ^ (p1 + 1))
  have hdm2 := Nat.div_add_mod i2 (2 ^ (p1 + 1))
  rw [hdiv] at hdm1
  omega

private theorem exists_bit_above_msb {i1 i2 p1 kB : ℕ}
    (h1lo : 2 ^ p1 ≤ i1) (h12 : i1 < i2) (hi2_lt : i2 < 2 ^ kB) (hz : i2.testBit p1 = false) :
    ∃ b, p1 < b ∧ b < kB ∧ i2.testBit b = true := by
  by_contra hno; push Not at hno
  -- Then every bit of `i2` at `≥ p1` is `false`, so `i2 < 2 ^ p1 ≤ i1`, contradiction!
  have hlt : i2 < 2 ^ p1 := by
    have hdiv0 : i2 / 2 ^ p1 = 0 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.zero_testBit]
      by_cases ht0 : t = 0
      · subst ht0; simpa using hz
      · by_cases hlt_k : p1 + t < kB
        · exact Bool.eq_false_iff.mpr (hno (p1 + t) (by omega) hlt_k)
        · exact Nat.testBit_lt_two_pow (hi2_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdm := Nat.div_add_mod i2 (2 ^ p1)
    rw [hdiv0, mul_zero, zero_add] at hdm
    have hml := Nat.mod_lt i2 (Nat.two_pow_pos p1)
    omega
  omega

theorem checkTrapSig4_sound {d r₁ kB : ℕ} (hd : d ≤ 16)
    {qms : Fin r₁ → ℕ} {qtBasis : Fin kB → ℕ} {quads : List ℕ} {bloom : ℕ} {sigTree : SigTree}
    (hchk : checkTrapSig4 (basisPackedMats d qms) qtBasis quads bloom sigTree = true)
    {targetSig : ℕ} {allowed : List (ℕ × ℕ)} (hget : sigTreeLookup sigTree targetSig = some allowed)
    {i1 i2 : ℕ} (hi1_pos : 0 < i1) (h12 : i1 < i2) (h23 : i2 < (i1 ^^^ i2))
    (hi1_lt : i1 < 2 ^ kB) (hi2_lt : i2 < 2 ^ kB)
    (hsig : sig4Packed quads
      (packMatOfMask d (qCombMask qms (basisMaskFast qtBasis i1)))
      (packMatOfMask d (qCombMask qms (basisMaskFast qtBasis i2))) = targetSig) :
    (i1, i2) ∈ allowed := by
  unfold checkTrapSig4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_iff, forceNatList_eq] at hchk
  rcases hchk with ⟨⟨hkB16, hbloom⟩, houter⟩
  set qtMs : List ℕ := (List.finRange kB).map (fun j => packMatComb (basisPackedMats d qms) (qtBasis j))
  have hqtMs_len : qtMs.length = kB := by simp [qtMs]
  have hqtMs_get : ∀ (j : Fin kB), qtMs[j.val]'(by omega) = packMatOfMask d (qCombMask qms (qtBasis j)) := fun j => by
    simp only [qtMs, List.getElem_map, List.getElem_finRange]
    exact packMatComb_eq hd qms (qtBasis j)
  -- Helper: `basisMask` packed matrix equals XOR over bits of `u` of `qtMs`!
  have hpack_basis : ∀ (u : ℕ), u < 2 ^ kB →
      packMatOfMask d (qCombMask qms (basisMaskFast qtBasis u)) =
      (List.finRange kB).foldl (fun acc j =>
        if u.testBit j.val then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis j)) else acc) 0 := by
    intro u _
    unfold basisMaskFast
    have hf : ∀ (l : List (Fin kB)) (initQ : ℕ),
        packMatOfMask d (qCombMask qms (l.foldl (fun acc j => if u.testBit j.val then acc ^^^ qtBasis j else acc) initQ)) =
        l.foldl (fun acc j => if u.testBit j.val then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis j)) else acc)
          (packMatOfMask d (qCombMask qms initQ)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons j js ih =>
          intro initQ; rw [List.foldl_cons, List.foldl_cons]
          cases u.testBit j.val
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih initQ
          · simp only [↓reduceIte, ← qCombMask_xor, ← packMatOfMask_xor hd]; exact ih _
    simpa [qCombMask_zero, packMatOfMask_zero hd] using hf (List.finRange kB) 0
  -- 1. Extract the leaf check for `i1` from `checkSig4Outer`:
  have houter_reach : ∀ (l : List (List ℕ)) (startIdx curI1 : ℕ) (curRow : List ℕ)
      (hlen : l.length + startIdx = kB) (hclen : curRow.length = kB),
      (∀ (t : ℕ) (ht : t < l.length), l[t] = qtMs.reverse.map (fun Mb => sig4Packed quads (qtMs[startIdx + t]'(by rw [hqtMs_len]; omega)) Mb)) →
      (∀ t < startIdx, curI1.testBit t = i1.testBit t) →
      (∀ t ≥ startIdx, curI1.testBit t = false) →
      (∀ (b : ℕ) (hb : b < kB), curRow[b]'(by omega) =
        sig4Packed quads
          ((List.finRange startIdx).foldl (fun acc j =>
            if i1.testBit j.val then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨j.val, by omega⟩)) else acc) 0)
          (qtMs[kB - 1 - b]'(by rw [hqtMs_len]; omega))) →
      checkSig4Outer kB bloom sigTree l (1 <<< startIdx) curI1 curRow = true →
      msbPosFast i1 + 1 < kB →
      dfsCanonSig i1 (msbPosFast i1) bloom sigTree
        (qtMs.reverse.map (fun Mb => sig4Packed quads (packMatOfMask d (qCombMask qms (basisMaskFast qtBasis i1))) Mb))
        (kB - 1) false 0 0 = true := by
    intro l; induction l with
    | nil =>
        intro startIdx curI1 curRow hlen hclen _ hlo hhi hrow hok hp1
        have hs : startIdx = kB := by simpa using hlen
        subst hs
        have hcur_eq : curI1 = i1 := by
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < startIdx
          · exact hlo t ht
          · rw [hhi t (by omega), Nat.testBit_lt_two_pow (hi1_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
        subst hcur_eq
        simp only [checkSig4Outer, show (curI1 == 0) = false from beq_false_of_ne (by omega),
          Bool.false_eq_true, ↓reduceIte, forceNat_eq] at hok
        rw [ite_eq_right (show ¬ msbPosFast curI1 + 1 ≥ startIdx by omega)] at hok
        have hrow_eq : curRow = qtMs.reverse.map (fun Mb => sig4Packed quads (packMatOfMask d (qCombMask qms (basisMaskFast qtBasis curI1))) Mb) := by
          apply List.ext_getElem
          · simp [hclen, hqtMs_len]
          · intro b hb1 hb2
            rw [hrow b (by omega), ← hpack_basis curI1 hi1_lt]
            simp only [List.getElem_map, List.getElem_reverse, hqtMs_len]
        rwa [hrow_eq] at hok
    | cons r rs ih =>
        intro startIdx curI1 curRow hlen hclen hl hlo hhi hrow hok hp1
        simp only [checkSig4Outer, Bool.and_eq_true, forceNatList_eq] at hok
        have hs_lt : startIdx < kB := by simp only [List.length_cons] at hlen; omega
        have hl' : ∀ (t : ℕ) (ht : t < rs.length), rs[t] = qtMs.reverse.map (fun Mb => sig4Packed quads (qtMs[startIdx + 1 + t]'(by rw [hqtMs_len]; simp only [List.length_cons] at hlen; omega)) Mb) := by
          intro t ht
          have := hl (t + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this
          simpa [Nat.add_assoc, Nat.add_comm 1] using this
        have hbit_shift : (1 <<< startIdx) <<< 1 = 1 <<< (startIdx + 1) := by
          rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.pow_succ]; ring
        cases hbi : i1.testBit startIdx
        · apply ih (startIdx + 1) curI1 curRow (by simp at hlen; omega) hclen hl'
            (fun t ht => by
              by_cases h : t = startIdx
              · subst h; rw [hhi t le_rfl, hbi]
              · exact hlo t (by omega))
            (fun t ht => hhi t (by omega))
            (fun b hb => by
              rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp only [Fin.val_last, hbi, Bool.false_eq_true, ↓reduceIte]
              have hcast : (List.finRange startIdx).map Fin.castSucc = (List.finRange startIdx).map Fin.castSucc := rfl
              rw [List.foldl_map]
              exact hrow b hb)
            (by rw [hbit_shift] at hok; exact hok.1) hp1
        · have hxr_len : (xorList curRow r).length = kB := by
            have hr_len : r.length = kB := by
              have := hl 0 (by simp); simp only [List.getElem_cons_zero] at this
              rw [this]; simp [hqtMs_len]
            have hxlen : ∀ (a b : List ℕ), a.length = b.length → (xorList a b).length = a.length := by
              intro a; induction a with
              | nil => intro b hb; cases b; rfl; simp at hb
              | cons x xs ihx =>
                  intro b hb; cases b with
                  | nil => simp at hb
                  | cons y ys => simp [xorList, forceNat_eq, ihx ys (by simpa using hb)]
            rw [hxlen curRow r (by omega), hclen]
          have hxr_get : ∀ (a b : List ℕ) (idx : ℕ) (ha : idx < a.length) (hb : idx < b.length),
              (xorList a b)[idx]'(by
                have hxlen : ∀ (l1 l2 : List ℕ), l1.length = l2.length → (xorList l1 l2).length = l1.length := by
                  intro l1; induction l1 with
                  | nil => intro l2 h; cases l2; rfl; simp at h
                  | cons x xs ihx => intro l2 h; cases l2; simp at h; simp [xorList, forceNat_eq, ihx _ (by simpa using h)]
                -- Actually simple induction on `idx`!
                clear hxr_len hrow hlo hhi hok hclen hl hl'
                induction a generalizing b idx with
                | nil => simp at ha
                | cons x xs ihx =>
                    cases b with
                    | nil => simp at hb
                    | cons y ys =>
                        cases idx with
                        | zero => simp [xorList, forceNat_eq]
                        | succ j => simp [xorList, forceNat_eq]; exact ihx ys j (by simpa using ha) (by simpa using hb)) =
              a[idx] ^^^ b[idx] := by
            intro a; induction a with
            | nil => intro _ _ ha _; simp at ha
            | cons x xs ihx =>
                intro b idx ha hb; cases b with
                | nil => simp at hb
                | cons y ys =>
                    cases idx with
                    | zero => simp [xorList, forceNat_eq]
                    | succ j => simp only [xorList, forceNat_eq, List.getElem_cons_succ]; exact ihx ys j (by simpa using ha) (by simpa using hb)
          apply ih (startIdx + 1) (curI1 ^^^ (1 <<< startIdx)) (xorList curRow r)
            (by simp at hlen; omega) hxr_len hl'
            (fun t ht => by
              rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
              by_cases h : t = startIdx
              · subst h; rw [hhi t le_rfl, hbi]; simp
              · simp [Ne.symm h, hlo t (by omega)])
            (fun t ht => by
              rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, hhi t (by omega)]
              simp [show startIdx ≠ t by omega])
            (fun b hb => by
              have hr_eq : r = qtMs.reverse.map (fun Mb => sig4Packed quads (qtMs[startIdx]'(by rw [hqtMs_len]; omega)) Mb) := by
                have := hl 0 (by simp); simpa using this
              have hrb_lt : b < r.length := by rw [hr_eq]; simp [hqtMs_len, hb]
              have hrb : r[b]'hrb_lt =
                  sig4Packed quads (packMatOfMask d (qCombMask qms (qtBasis ⟨startIdx, hs_lt⟩))) (qtMs[kB - 1 - b]'(by rw [hqtMs_len]; omega)) := by
                have h1 : (qtMs.reverse.map (fun Mb => sig4Packed quads (qtMs[startIdx]'(by rw [hqtMs_len]; omega)) Mb))[b]'(by simp [hqtMs_len, hb]) =
                    sig4Packed quads (packMatOfMask d (qCombMask qms (qtBasis ⟨startIdx, hs_lt⟩))) (qtMs[kB - 1 - b]'(by rw [hqtMs_len]; omega)) := by
                  simp only [List.getElem_map, List.getElem_reverse, hqtMs_len]
                  congr 1; exact hqtMs_get ⟨startIdx, hs_lt⟩
                exact (by subst hr_eq; exact h1)
              have hg := hxr_get curRow r b (by omega) hrb_lt
              rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
              simp only [Fin.val_last, Fin.val_castSucc, hbi, ↓reduceIte, sig4Packed_xor_left]
              rw [← hrow b hb, ← hrb]; exact hg)
            (by rw [hbit_shift] at hok; exact hok.2) hp1
  -- 2. Apply `houter_reach` to get `dfsCanonSig ... = true`:
  obtain ⟨h1lo, h1hi⟩ := msbPosFast_spec hi1_pos (hi1_lt.trans_le (Nat.pow_le_pow_right (by omega) hkB16))
  have hz_p1 := testBit_msb_zero_of_lt_xor h1lo h1hi h23
  obtain ⟨b_abv, hb_gt, hb_lt, hb_bit⟩ := exists_bit_above_msb h1lo h12 hi2_lt hz_p1
  have hp1_lt : msbPosFast i1 + 1 < kB := by omega
  have hrep_len : (List.replicate kB 0).length = kB := List.length_replicate
  have hdfs := houter_reach _ 0 0 (List.replicate kB 0) (by simp [hqtMs_len]) hrep_len
    (fun t ht => by simp only [List.getElem_map, Nat.zero_add])
    (fun t ht => by omega)
    (fun t _ => by simp)
    (fun b hb => by simp [sig4Packed_zero_left])
    houter hp1_lt
  -- 3. Descend `dfsCanonSig` along the bits of `i2` from `k = kB - 1` down to `0`!
  set p1 := msbPosFast i1
  set M1 := packMatOfMask d (qCombMask qms (basisMaskFast qtBasis i1))
  have hdesc : ∀ (k : ℕ) (hk : k ≤ kB) (above : Bool) (curI2 curSig : ℕ),
      (above = true ↔ ∃ b, p1 < b ∧ k ≤ b ∧ b < kB ∧ i2.testBit b = true) →
      (∀ t ≥ k, curI2.testBit t = i2.testBit t) →
      (∀ t < k, curI2.testBit t = false) →
      curSig = sig4Packed quads M1
        ((List.range (kB - k)).foldl (fun acc off =>
          if hbk : k + off < kB then
            if i2.testBit (k + off) then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨k + off, hbk⟩)) else acc
          else acc) 0) →
      dfsCanonSig i1 p1 bloom sigTree
        ((List.range k).reverse.map (fun b => sig4Packed quads M1 (qtMs.getD b 0)))
        (k - 1) above curI2 curSig = true →
      (i1, i2) ∈ allowed := by
    intro k; induction k with
    | zero =>
        intro _ _ curI2 curSig _ hge _ hsig_cur hok
        simp only [List.range_zero, List.reverse_nil, List.map_nil, dfsCanonSig] at hok
        have hi2_eq : curI2 = i2 := by
          apply Nat.eq_of_testBit_eq; intro t; exact hge t (Nat.zero_le t)
        subst hi2_eq
        -- Show `curSig = targetSig`!
        have hsig_eq : curSig = targetSig := by
          rw [hsig_cur, ← hsig]; congr 1
          rw [hpack_basis curI2 hi2_lt]
          have hfin_eq : ∀ (m : ℕ) (hm : m ≤ kB),
              (List.range m).foldl (fun acc off =>
                if hbk : 0 + off < kB then
                  if curI2.testBit (0 + off) then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨0 + off, hbk⟩)) else acc
                else acc) 0 =
              (List.finRange m).foldl (fun acc j =>
                if curI2.testBit j.val then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨j.val, by omega⟩)) else acc) 0 := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m' ihm =>
                intro hm
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                    List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
                simp only [Fin.val_castSucc, Fin.val_last]
                rw [ihm (by omega), dite_eq_left (by omega : 0 + m' < kB)]
                simp only [Nat.zero_add]
          simpa using hfin_eq kB le_rfl
        rw [hsig_eq, bloom_of_sigTreeLookup hbloom hget, hget] at hok
        simpa [List.contains_iff_mem] using hok
    | succ k' ih =>
        intro hk above curI2 curSig habove hge hlt hsig_cur hok
        have hrev : (List.range (k' + 1)).reverse = k' :: (List.range k').reverse := by
          rw [List.range_succ, List.reverse_append]; rfl
        rw [hrev, List.map_cons] at hok
        simp only [dfsCanonSig, Nat.add_sub_cancel] at hok
        have hstep_fold : ∀ (bval : Bool), i2.testBit k' = bval →
            (List.range (kB - k')).foldl (fun acc off =>
              if hbk : k' + off < kB then
                if i2.testBit (k' + off) then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨k' + off, hbk⟩)) else acc
              else acc) 0 =
            (if bval then packMatOfMask d (qCombMask qms (qtBasis ⟨k', hk⟩)) else 0) ^^^
            (List.range (kB - (k' + 1))).foldl (fun acc off =>
              if hbk : k' + 1 + off < kB then
                if i2.testBit (k' + 1 + off) then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨k' + 1 + off, hbk⟩)) else acc
              else acc) 0 := by
          intro bval hbval
          have hsub : kB - k' = (kB - (k' + 1)) + 1 := by omega
          rw [hsub]
          have hcons : List.range ((kB - (k' + 1)) + 1) = 0 :: (List.range (kB - (k' + 1))).map (· + 1) := by
            rw [List.range_succ_eq_map]
          rw [hcons, List.foldl_cons, List.foldl_map]
          have h1 : ∀ (l : List ℕ) (init x : ℕ),
              l.foldl (fun acc o =>
                if hbk : k' + (o + 1) < kB then
                  if i2.testBit (k' + (o + 1)) then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨k' + (o + 1), hbk⟩)) else acc
                else acc) (x ^^^ init) =
              x ^^^ l.foldl (fun acc o =>
                if hbk : k' + 1 + o < kB then
                  if i2.testBit (k' + 1 + o) then acc ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨k' + 1 + o, hbk⟩)) else acc
                else acc) init := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons o os iho =>
                intro init x
                rw [List.foldl_cons, List.foldl_cons]
                have hadd : k' + (o + 1) = k' + 1 + o := by omega
                simp only [hadd]
                split_ifs
                · rw [Nat.xor_assoc]; exact iho _ x
                · exact iho init x
                · exact iho init x
          have hhead : (if hbk : k' + 0 < kB then
              if i2.testBit (k' + 0) then 0 ^^^ packMatOfMask d (qCombMask qms (qtBasis ⟨k' + 0, hbk⟩)) else 0
            else 0) = (if bval then packMatOfMask d (qCombMask qms (qtBasis ⟨k', hk⟩)) else 0) := by
            have hk0 : k' + 0 < kB := by omega
            rw [dite_eq_left hk0]; simp only [Nat.add_zero, hbval, Nat.zero_xor]
          rw [hhead]
          have hgoal := h1 (List.range (kB - (k' + 1))) 0 (if bval then packMatOfMask d (qCombMask qms (qtBasis ⟨k', hk⟩)) else 0)
          simpa [Nat.xor_zero] using hgoal
        have hqt_k' : qtMs.getD k' 0 = packMatOfMask d (qCombMask qms (qtBasis ⟨k', hk⟩)) := by
          have hlt : k' < qtMs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hqtMs_get ⟨k', hk⟩
        by_cases hkp : k' = p1
        · subst hkp
          simp only [beq_self_eq_true, ↓reduceIte] at hok
          have habv_true : above = true := habove.mpr ⟨b_abv, hb_gt, by omega, hb_lt, hb_bit⟩
          rw [habv_true] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          refine ih (by omega) true curI2 curSig (by simp; exact ⟨b_abv, hb_gt, by omega, hb_lt, hb_bit⟩)
            (fun t ht => by
              by_cases h : t = p1
              · subst h; rw [hlt p1 (by omega), hz_p1]
              · exact hge t (by omega))
            (fun t ht => hlt t (by omega)) ?_ hok
          rw [hstep_fold false hz_p1]; simpa using hsig_cur
        · have hbf : (k' == p1) = false := beq_false_of_ne hkp
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hgt : k' > p1
          · simp only [hgt, ↓reduceIte, Bool.and_eq_true, forceNat_eq] at hok
            cases hbi2 : i2.testBit k'
            · refine ih (by omega) above curI2 curSig
                (by rw [habove]; constructor
                    · rintro ⟨b, hb1, hb2, hb3, hb4⟩; exact ⟨b, hb1, by omega, hb3, hb4⟩
                    · rintro ⟨b, hb1, hb2, hb3, hb4⟩
                      by_cases hb_eq : b = k'
                      · subst hb_eq; rw [hbi2] at hb4; exact absurd hb4 (by decide)
                      · exact ⟨b, hb1, by omega, hb3, hb4⟩)
                (fun t ht => by
                  by_cases h : t = k'
                  · subst h; rw [hlt t (by omega), hbi2]
                  · exact hge t (by omega))
                (fun t ht => hlt t (by omega))
                (by rw [hstep_fold false hbi2]; simpa using hsig_cur) hok.1
            · refine ih (by omega) true (curI2 ^^^ (1 <<< k')) (curSig ^^^ sig4Packed quads M1 (qtMs.getD k' 0))
                (by simp; exact ⟨k', by omega, le_rfl, hk, hbi2⟩)
                (fun t ht => by
                  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
                  by_cases h : t = k'
                  · subst h; rw [hlt t (by omega), hbi2]; simp
                  · simp [Ne.symm h, hge t (by omega)])
                (fun t ht => by
                  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, hlt t (by omega)]
                  simp [show k' ≠ t by omega])
                (by rw [hstep_fold true hbi2]; simp only [↓reduceIte, sig4Packed_xor_right, hqt_k', hsig_cur]; exact Nat.xor_comm _ _)
                hok.2
          · simp only [hgt, ↓reduceIte, Bool.and_eq_true, forceNat_eq] at hok
            cases hbi2 : i2.testBit k'
            · refine ih (by omega) true curI2 curSig
                (by simp; exact ⟨b_abv, hb_gt, by omega, hb_lt, hb_bit⟩)
                (fun t ht => by
                  by_cases h : t = k'
                  · subst h; rw [hlt t (by omega), hbi2]
                  · exact hge t (by omega))
                (fun t ht => hlt t (by omega))
                (by rw [hstep_fold false hbi2]; simpa using hsig_cur) hok.1
            · refine ih (by omega) true (curI2 ^^^ (1 <<< k')) (curSig ^^^ sig4Packed quads M1 (qtMs.getD k' 0))
                (by simp; exact ⟨b_abv, hb_gt, by omega, hb_lt, hb_bit⟩)
                (fun t ht => by
                  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
                  by_cases h : t = k'
                  · subst h; rw [hlt t (by omega), hbi2]; simp
                  · simp [Ne.symm h, hge t (by omega)])
                (fun t ht => by
                  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, hlt t (by omega)]
                  simp [show k' ≠ t by omega])
                (by rw [hstep_fold true hbi2]; simp only [↓reduceIte, sig4Packed_xor_right, hqt_k', hsig_cur]; exact Nat.xor_comm _ _)
                hok.2
  -- Relate `qtMs.reverse.map ...` to `(List.range kB).reverse.map ...`!
  have hlist_eq : qtMs.reverse.map (fun Mb => sig4Packed quads M1 Mb) =
      (List.range kB).reverse.map (fun b => sig4Packed quads M1 (qtMs.getD b 0)) := by
    apply List.ext_getElem
    · simp [hqtMs_len]
    · intro idx hi1 hi2
      simp only [List.getElem_map, List.getElem_reverse, hqtMs_len, List.length_range, List.getElem_range]
      have hlt : kB - 1 - idx < qtMs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hlist_eq] at hdfs
  exact hdesc kB le_rfl false 0 0 (by simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro b _ hge hlt; omega)
    (fun t ht => by rw [Nat.zero_testBit, Nat.testBit_lt_two_pow (hi2_lt.trans_le (Nat.pow_le_pow_right (by omega) ht))])
    (fun _ _ => by simp)
    (by simp [sig4Packed_zero_right]) hdfs

/-! ## Section 7: Balanced `TPoolTree` (`O(log N)` Lookup) & Packed `checkTypeFDeg4Packed` -/

/-- Balanced 0-based binary heap tree of `(la, lb, Ts)` dual-`T` pool entries. -/
inductive TPoolTree where
  | empty
  | node (la lb : ℕ) (Ts : List ℕ) (lChild rChild : TPoolTree)

def tPoolAll (P : ℕ × ℕ × List ℕ → Bool) : TPoolTree → Bool
  | .empty => true
  | .node la lb Ts l r => P (la, lb, Ts) && tPoolAll P l && tPoolAll P r

def tPoolGetGo : ℕ → TPoolTree → ℕ → Option (ℕ × ℕ × List ℕ)
  | 0, _, _ => none
  | _, .empty, _ => none
  | f + 1, .node la lb Ts l r, idx =>
      if idx == 0 then some (la, lb, Ts)
      else if (idx &&& 1) == 1 then tPoolGetGo f l (idx >>> 1)
      else tPoolGetGo f r ((idx >>> 1) - 1)

def tPoolGet (t : TPoolTree) (idx : ℕ) : Option (ℕ × ℕ × List ℕ) :=
  tPoolGetGo 12 t idx

theorem tPoolGet_sound {P : ℕ × ℕ × List ℕ → Bool} {t : TPoolTree} {idx : ℕ} {e : ℕ × ℕ × List ℕ}
    (hall : tPoolAll P t = true) (hget : tPoolGet t idx = some e) : P e = true := by
  unfold tPoolGet at hget
  generalize (12 : ℕ) = f at hget
  induction f generalizing t idx with
  | zero => simp [tPoolGetGo] at hget
  | succ f ih =>
      cases t with
      | empty => simp [tPoolGetGo] at hget
      | node la lb Ts l r =>
          simp only [tPoolAll, Bool.and_eq_true] at hall
          simp only [tPoolGetGo] at hget
          split_ifs at hget
          · injection hget with h; subst h; exact hall.1.1
          · exact ih hall.1.2 hget
          · exact ih hall.2 hget

/-- Packed pure-`deg4` Type-F row `r ↦ deg4BitPacked (bmats[r]) Mqy q`. -/
def typeFDeg4RowPackedGo (Mqy q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | Mr :: rest, bit, acc =>
      if deg4BitPacked Mr Mqy q then
        forceNat (acc ^^^ bit) (typeFDeg4RowPackedGo Mqy q rest (bit <<< 1))
      else typeFDeg4RowPackedGo Mqy q rest (bit <<< 1) acc

def typeFDeg4RowPacked (bmats : List ℕ) (Mqy q : ℕ) : ℕ :=
  typeFDeg4RowPackedGo Mqy q bmats 1 0

def foldXorTypeF (bmats : List ℕ) (Mqy : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | q :: qs, acc => forceNat (acc ^^^ typeFDeg4RowPacked bmats Mqy q) (foldXorTypeF bmats Mqy qs)

/-- Packed pure-`deg4` Type-F dual-combination validator (`wits : List (List ℕ)` of packed 4-tuples!). -/
def checkTypeFDeg4Packed (d : ℕ) (bmats : List ℕ) (qtChecks : List ℕ) (Mqy : ℕ)
    (wits : List (List ℕ)) : Bool :=
  (wits.length == qtChecks.length) &&
  (qtChecks.zip wits).all (fun ⟨target, comb⟩ =>
    comb.all (quadValidNat d) &&
    (foldXorTypeF bmats Mqy comb 0 == target))

theorem typeFDeg4RowPacked_eq {d r₁ : ℕ} (hd : d ≤ 16) (qms : Fin r₁ → ℕ) (qy q : ℕ)
    (ha : t0 q < d) (hb : t1 q < d) (hc : t2 q < d) (he : t3 q < d) :
    typeFDeg4RowPacked (basisPackedMats d qms) (packMatOfMask d (qCombMask qms qy)) q =
      typeFDeg4Row qms qy (⟨t0 q, ha⟩, ⟨t1 q, hb⟩, ⟨t2 q, hc⟩, ⟨t3 q, he⟩) := by
  unfold typeFDeg4RowPacked basisPackedMats typeFDeg4Row
  have hgo : ∀ (l : List (Fin r₁)) (k acc : ℕ),
      (∀ (i : ℕ) (hi : i < l.length), (l[i]).val = k + i) →
      typeFDeg4RowPackedGo (packMatOfMask d (qCombMask qms qy)) q (l.map fun r => packMatOfMask d (qms r)) (1 <<< k) acc =
      l.foldl (fun a r => if deg4Bit d (qms r) (qCombMask qms qy) ⟨t0 q, ha⟩ ⟨t1 q, hb⟩ ⟨t2 q, hc⟩ ⟨t3 q, he⟩ then
        a ^^^ (1 <<< r.val) else a) acc := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons r rs ih =>
        intro k acc hidx
        have hrk : r.val = k := by have := hidx 0 (by simp); simpa using this
        have hrs : ∀ (i : ℕ) (hi : i < rs.length), (rs[i]).val = (k + 1) + i := fun i hi => by
          have := hidx (i + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this; omega
        have hbit : (1 <<< k) <<< 1 = 1 <<< (k + 1) := by
          rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.pow_succ]; ring
        simp only [List.map_cons, typeFDeg4RowPackedGo, List.foldl_cons, deg4BitPacked_eq hd ha hb hc he, hrk]
        cases deg4Bit d (qms r) (qCombMask qms qy) ⟨t0 q, ha⟩ ⟨t1 q, hb⟩ ⟨t2 q, hc⟩ ⟨t3 q, he⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hbit]; exact ih (k + 1) acc hrs
        · simp only [↓reduceIte, forceNat_eq, hbit]; exact ih (k + 1) (acc ^^^ (1 <<< k)) hrs
  simpa using hgo (List.finRange r₁) 0 0 (fun i hi => by simp)

theorem checkTypeFDeg4Packed_sound {d r₁ : ℕ} (hd0 : 0 < d) (hd : d ≤ 16) {qms : Fin r₁ → ℕ}
    {qtChecks : List ℕ} {qy : ℕ} {wits : List (List ℕ)}
    (hchk : checkTypeFDeg4Packed d (basisPackedMats d qms) qtChecks
      (packMatOfMask d (qCombMask qms qy)) wits = true)
    {mf : Fin r₁ → ZMod 2} {aff_f aff_y : F2Fun d}
    (haf : aff_f ∈ affineSubspace d) (hay : aff_y ∈ affineSubspace d)
    (hzero : (quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) *
             (quadFunOfMask d (qCombMask qms qy) + aff_y + 1) = 0) :
    inDualKernel r₁ qtChecks (natOfMask mf) = true := by
  let unpackQ (q : ℕ) : Fin d × Fin d × Fin d × Fin d :=
    if h : t0 q < d ∧ t1 q < d ∧ t2 q < d ∧ t3 q < d then
      (⟨t0 q, h.1⟩, ⟨t1 q, h.2.1⟩, ⟨t2 q, h.2.2.1⟩, ⟨t3 q, h.2.2.2⟩)
    else (⟨0, hd0⟩, ⟨0, hd0⟩, ⟨0, hd0⟩, ⟨0, hd0⟩)
  refine typeF_deg4_forces_inDualKernel (wits := wits.map (fun c => c.map unpackQ)) ?_ haf hay hzero
  unfold checkTypeFDeg4Packed at hchk; unfold checkTypeFDeg4
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk ⊢
  refine ⟨by simp [hchk.1], ?_⟩
  rw [List.all_eq_true]
  rintro ⟨target, comb'⟩ hmem
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_zip, List.length_map] at hi
  simp only [List.getElem_zip, List.getElem_map] at heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hzm : (qtChecks[i]'(by omega), wits[i]'(by omega)) ∈ qtChecks.zip wits := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  have hp := List.all_eq_true.mp hchk.2 _ hzm
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rw [List.all_eq_true]; intro q' hq'
    rcases List.mem_map.mp hq' with ⟨q, hqm, rfl⟩
    obtain ⟨ha, hb, hc, he, h01, h02, h03, h12, h13, h23⟩ := quadValidNat_elim (List.all_eq_true.mp hp.1 q hqm)
    simp only [unpackQ, ha, hb, hc, he, and_self, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨fun h => h01 (congrArg Fin.val h), fun h => h02 (congrArg Fin.val h),
           fun h => h03 (congrArg Fin.val h), fun h => h12 (congrArg Fin.val h),
           fun h => h13 (congrArg Fin.val h), fun h => h23 (congrArg Fin.val h)⟩
  · rw [← hp.2]
    have hfold : ∀ (l : List ℕ) (acc : ℕ), l.all (quadValidNat d) = true →
        (l.map unpackQ).foldl (fun a q' => a ^^^ typeFDeg4Row qms qy q') acc =
        foldXorTypeF (basisPackedMats d qms) (packMatOfMask d (qCombMask qms qy)) l acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons q qs ih =>
          intro acc hv; rw [List.all_cons, Bool.and_eq_true] at hv
          obtain ⟨ha, hb, hc, he, _⟩ := quadValidNat_elim hv.1
          simp only [List.map_cons, List.foldl_cons, foldXorTypeF, forceNat_eq,
            unpackQ, ha, hb, hc, he, and_self, ↓reduceDIte]
          rw [typeFDeg4RowPacked_eq hd qms qy q ha hb hc he]
          exact ih _ hv.2
    exact hfold (wits[i]'(by omega)) 0 hp.1

end MulMCFiniteLadder.Mul5.GenFastBase
