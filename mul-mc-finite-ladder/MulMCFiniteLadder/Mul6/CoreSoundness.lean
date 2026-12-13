module

public import MulMCFiniteLadder.Mul6.CoreBase

/-!
# Bit-Parallel Tier-1 Engine Master Soundness (Section 3.3)

Proves `oneSlackSealed_of_tier1Cert` for `Tier1Cert` (`d ≤ 12, r₁ ≤ 12`).
Split cleanly from `Mul6.Core` to keep every file well under 10,000 lines.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul6.Core

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation

/-! ### 3.3 Master Soundness Theorem (`oneSlackSealed_of_tier1Cert`) -/

theorem linForm_add {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm (u + v) = linForm u + linForm v := by
  funext x; simp [linForm, add_mul, Finset.sum_add_distrib]

theorem linForm_zero {d : ℕ} : linForm (0 : Fin d → ZMod 2) = 0 := by
  funext x; simp [linForm]

theorem linForm_smul {d : ℕ} (r : ZMod 2) (u : Fin d → ZMod 2) :
    linForm (r • u) = r • linForm u := by
  funext x; simp [linForm, Finset.mul_sum, mul_assoc]

theorem hadamardVec_natToVec (d u v : ℕ) :
    hadamardVec (natToVec d u) (natToVec d v) = natToVec d (u &&& v) := by
  funext i
  simp only [hadamardVec, natToVec, Nat.testBit_and]
  cases u.testBit i.val <;> cases v.testBit i.val <;> decide

theorem wedgeMat_symm {d : ℕ} (u v : Fin d → ZMod 2) :
    wedgeMat u v = wedgeMat v u := by
  ext i j; simp [wedgeMat]; ring

theorem wedgeMat_add_left {d : ℕ} (u₁ u₂ v : Fin d → ZMod 2) :
    wedgeMat (u₁ + u₂) v = wedgeMat u₁ v + wedgeMat u₂ v := by
  ext i j; simp [wedgeMat]; ring

theorem wedgeMat_add_right {d : ℕ} (u v₁ v₂ : Fin d → ZMod 2) :
    wedgeMat u (v₁ + v₂) = wedgeMat u v₁ + wedgeMat u v₂ := by
  ext i j; simp [wedgeMat]; ring

theorem wedgeMat_self {d : ℕ} (u : Fin d → ZMod 2) :
    wedgeMat u u = 0 := by
  ext i j
  simp only [wedgeMat, Matrix.of_apply, Matrix.zero_apply]
  rw [mul_comm (u j), z2_add_self]

theorem xorList_xorList_map (bP : List Nat) :
    ∀ (ms : List Nat) (idx acc : Nat),
      xorList bP (xorList ms idx acc) 0 =
      xorList bP acc 0 ^^^ xorList (ms.map (fun m => xorList bP m 0)) idx 0
  | [], idx, acc => by simp [xorList]
  | m :: ms, idx, acc => by
      by_cases h0 : idx = 0
      · subst h0; simp [xorList]
      · conv_lhs => arg 2; unfold xorList
        conv_rhs => arg 2; rw [List.map_cons]; unfold xorList
        simp only [beq_iff_eq, h0, ↓reduceIte]
        by_cases h1 : (idx &&& 1) = 1
        · simp only [h1, ↓reduceIte, Nat.zero_xor]
          rw [xorList_xorList_map bP ms (idx >>> 1) (acc ^^^ m), xorList_xor,
              xorList_acc _ (idx >>> 1) (xorList bP m 0)]
          ac_rfl
        · simp only [h1, ↓reduceIte]
          exact xorList_xorList_map bP ms (idx >>> 1) acc

theorem xorList_append :
    ∀ (xs ys : List Nat) (idx acc : Nat),
      xorList (xs ++ ys) idx acc =
      xorList xs idx acc ^^^ xorList ys (idx >>> xs.length) 0
  | [], ys, idx, acc => by
      simp only [List.nil_append, List.length_nil, Nat.shiftRight_zero, xorList]
      rw [xorList_acc, Nat.xor_comm]
  | x :: xs, ys, idx, acc => by
      by_cases h0 : idx = 0
      · subst h0
        have hys : xorList ys 0 0 = 0 := by cases ys <;> rfl
        simp [xorList, hys]
      · conv_lhs => rw [List.cons_append]; unfold xorList
        conv_rhs => arg 1; unfold xorList
        have h0b : (idx == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hsh : (idx >>> 1) >>> xs.length = idx >>> (xs.length + 1) := by
          simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
          rw [mul_comm 2]
        rw [← hsh]
        exact xorList_append xs ys (idx >>> 1) (if idx &&& 1 == 1 then acc ^^^ x else acc)

theorem xorList_and_mask (xs : List Nat) (idx : Nat) :
    xorList xs (idx &&& ((1 <<< xs.length) - 1)) 0 = xorList xs idx 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hz : (if (xorList xs (idx &&& ((1 <<< xs.length) - 1)) 0).testBit k then (1 : ZMod 2) else 0) =
      (if (xorList xs idx 0).testBit k then (1 : ZMod 2) else 0) := by
    rw [xorList_testBit_z2, xorList_testBit_z2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.shiftLeft_eq, i.isLt]
  cases a : (xorList xs (idx &&& ((1 <<< xs.length) - 1)) 0).testBit k <;>
    cases b : (xorList xs idx 0).testBit k <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem xorList_two_pow :
    ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length),
      xorList xs (1 <<< j) 0 = xs[j]'hj
  | [], j, hj => by simp at hj
  | x :: xs, 0, _ => by
      have h1 : (1 <<< 0 : Nat) = 1 := rfl
      rw [h1]
      unfold xorList
      have hxs : xorList xs 0 x = x := by cases xs <;> rfl
      simpa using hxs
  | x :: xs, j + 1, hj => by
      have hne : 1 <<< (j + 1) ≠ 0 := by simp [Nat.shiftLeft_eq]
      have hand : (1 <<< (j + 1)) &&& 1 = 0 := by
        rw [Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hsh : (1 <<< (j + 1)) >>> 1 = 1 <<< j := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
        rw [Nat.mul_div_cancel _ (by omega)]
      conv_lhs => unfold xorList
      simp only [beq_iff_eq, hne, ↓reduceIte, hand, hsh]
      have h01 : (0 : Nat) ≠ 1 := by omega
      simp only [h01, ↓reduceIte]
      exact xorList_two_pow xs j (by simpa using hj)

theorem xorList_lt_two_pow {L : ℕ} :
    ∀ (xs : List Nat) (m acc : Nat),
      (∀ x ∈ xs, x < 2 ^ L) → acc < 2 ^ L → xorList xs m acc < 2 ^ L
  | [], _, acc, _, hacc => by simpa [xorList] using hacc
  | x :: xs, m, acc, hxs, hacc => by
      unfold xorList
      split_ifs with h0 h1
      · exact hacc
      · exact xorList_lt_two_pow xs (m >>> 1) (acc ^^^ x)
          (fun y hy => hxs y (by simp [hy]))
          (Nat.xor_lt_two_pow hacc (hxs x (by simp)))
      · exact xorList_lt_two_pow xs (m >>> 1) acc
          (fun y hy => hxs y (by simp [hy])) hacc

theorem wedgePacked_testBit_out {d u v k : ℕ} (hd : d ≤ 16)
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (hout : d ≤ k / 16 ∨ d ≤ k % 16) :
    (wedgePacked d u v).testBit k = false := by
  have hgo : ∀ (n acc : ℕ), n ≤ d → acc.testBit k = false →
      (wedgePackedGo u v n acc).testBit k = false := by
    intro n
    induction n with
    | zero => intro acc _ hacc; simpa [wedgePackedGo] using hacc
    | succ n ih =>
        intro acc hn hacc
        unfold wedgePackedGo
        apply ih _ (by omega)
        rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft]
        set row := (if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)
        have hrow_lt : row < 2 ^ d := by
          have h1 : (if u.testBit n then v else 0) < 2 ^ d := by split_ifs <;> [exact hv; positivity]
          have h2 : (if v.testBit n then u else 0) < 2 ^ d := by split_ifs <;> [exact hu; positivity]
          exact Nat.xor_lt_two_pow h1 h2
        by_cases hle : n <<< 4 ≤ k
        · simp only [hle, decide_true, Bool.true_and]
          have hsh : n <<< 4 = n * 16 := by simp [Nat.shiftLeft_eq]
          rw [hsh]
          have hge_d : d ≤ k - n * 16 := by
            rcases hout with hdiv | hmod
            · have : d * 16 ≤ k := by omega
              have : (n + 1) * 16 ≤ d * 16 := Nat.mul_le_mul_right 16 hn
              omega
            · by_cases hlt : k / 16 = n
              · have := Nat.div_add_mod k 16; omega
              · have h1 : n + 1 ≤ k / 16 := by omega
                have := Nat.div_add_mod k 16
                omega
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrow_lt (Nat.pow_le_pow_right (by omega) hge_d))
        · simp [hle]
  exact hgo d 0 le_rfl (by simp)

theorem wedgePacked_eq_of_wedgeMat_eq {d u v x y : ℕ} (hd : d ≤ 16)
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : wedgeMat (natToVec d u) (natToVec d v) = wedgeMat (natToVec d x) (natToVec d y)) :
    wedgePacked d u v = wedgePacked d x y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hin : k / 16 < d ∧ k % 16 < d
  · have hk : k = ((k / 16) <<< 4) + k % 16 := by
      simp only [Nat.shiftLeft_eq]; have := Nat.div_add_mod k 16; omega
    have hmat := congrFun (congrFun h ⟨k / 16, hin.1⟩) ⟨k % 16, hin.2⟩
    rw [← natToAltMat_wedgePacked hd hu hv, ← natToAltMat_wedgePacked hd hx hy] at hmat
    simp only [natToAltMat, Matrix.of_apply, matBit] at hmat
    rw [hk]
    cases a : (wedgePacked d u v).testBit (((k / 16) <<< 4) + k % 16) <;>
      cases b : (wedgePacked d x y).testBit (((k / 16) <<< 4) + k % 16) <;>
      simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hmat ⊢
    · exact absurd hmat (by decide)
    · exact absurd hmat (by decide)
  · have hout : d ≤ k / 16 ∨ d ≤ k % 16 := by omega
    rw [wedgePacked_testBit_out hd hu hv hout, wedgePacked_testBit_out hd hx hy hout]

theorem allOnes_sub_one_testBit {N m : ℕ} (hN : 0 < N) :
    (((1 <<< N) - 1) - 1).testBit m = true ↔ 0 < m ∧ m < N := by
  have hsub : ((1 <<< N) - 1) - 1 = 2 * (2 ^ (N - 1) - 1) := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
    omega
  rw [hsub]
  cases m with
  | zero => simp
  | succ m' =>
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by omega), Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      omega

theorem exists_testBit_false_of_lt_allOnes {N x : ℕ} (hx : x < (1 <<< N) - 1) :
    ∃ m < N, x.testBit m = false := by
  by_contra hall
  push Not at hall
  have hge : (1 <<< N) - 1 ≤ x := by
    have haux : ∀ k ≤ N, (∀ m < k, x.testBit m = true) → 2 ^ k - 1 ≤ x := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
          intro hk hbits
          have hprev := ih (by omega) (fun m hm => hbits m (by omega))
          have hbk := hbits k (by omega)
          have hpow : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
            have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
          have hdiv : 1 ≤ x / 2 ^ k := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbk
            cases hq : x / 2 ^ k with
            | zero => rw [hq] at hbk; simp at hbk
            | succ _ => omega
          have hmod : 2 ^ k - 1 ≤ x % 2 ^ k := by
            have hrem : ∀ m < k, (x % 2 ^ k).testBit m = true := fun m hm => by
              rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]; exact hbits m (by omega)
            have hlt_rem : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
            have hsub_eq : x % 2 ^ k = 2 ^ k - 1 := by
              apply Nat.eq_of_testBit_eq
              intro m
              by_cases hm : m < k
              · rw [hrem m hm, Nat.testBit_two_pow_sub_one, decide_eq_true hm]
              · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_rem (Nat.pow_le_pow_right (by omega) (by omega))),
                    Nat.testBit_two_pow_sub_one, decide_eq_false hm]
            omega
          have hdm := Nat.div_add_mod x (2 ^ k)
          have hmul : 2 ^ k ≤ 2 ^ k * (x / 2 ^ k) := Nat.le_mul_of_pos_right _ hdiv
          omega
    have := haux N le_rfl (fun m hm => Bool.eq_true_of_not_eq_false (hall m hm))
    simpa [Nat.shiftLeft_eq] using this
  omega

theorem foldl_or_testBit {α : Type*} (f : α → Nat) :
    ∀ (xs : List α) (init m : Nat),
      (xs.foldl (fun acc e => acc ||| f e) init).testBit m = true ↔
      init.testBit m = true ∨ ∃ e ∈ xs, (f e).testBit m = true
  | [], init, m => by simp
  | x :: xs, init, m => by
      simp only [List.foldl_cons, foldl_or_testBit f xs, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((hi | hx) | ⟨e, he, hfe⟩)
        · exact Or.inl hi
        · exact Or.inr ⟨x, Or.inl rfl, hx⟩
        · exact Or.inr ⟨e, Or.inr he, hfe⟩
      · rintro (hi | ⟨e, rfl | he, hfe⟩)
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hfe)
        · exact Or.inr ⟨e, he, hfe⟩

theorem foldl_and_testBit {α : Type*} (f : α → Nat) :
    ∀ (xs : List α) (init m : Nat),
      (xs.foldl (fun acc e => acc &&& f e) init).testBit m = true ↔
      init.testBit m = true ∧ ∀ e ∈ xs, (f e).testBit m = true
  | [], init, m => by simp
  | x :: xs, init, m => by
      simp only [List.foldl_cons, foldl_and_testBit f xs, Nat.testBit_and, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨hi, hx⟩, hxs⟩
        refine ⟨hi, fun e he => ?_⟩
        rcases he with rfl | he'
        · exact hx
        · exact hxs e he'
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x (Or.inl rfl)⟩, fun e he => hall e (Or.inr he)⟩

theorem foldl_xor_filter {α : Type*} (f : α → Nat) (p : α → Bool) :
    ∀ (xs : List α) (init : Nat),
      (∀ x ∈ xs, p x = false → f x = 0) →
      (xs.filter p).foldl (fun acc x => acc ^^^ f x) init =
      xs.foldl (fun acc x => acc ^^^ f x) init
  | [], init, _ => rfl
  | x :: xs, init, h0 => by
      simp only [List.filter_cons, List.foldl_cons]
      cases hp : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h0 x (by simp) hp, Nat.xor_zero]
        exact foldl_xor_filter f p xs init (fun y hy => h0 y (by simp [hy]))
      · simp only [↓reduceIte, List.foldl_cons]
        exact foldl_xor_filter f p xs (init ^^^ f x) (fun y hy => h0 y (by simp [hy]))

theorem deg4Packed_comm (S1 S2 a b c e : Nat) :
    deg4Packed S1 S2 a b c e = deg4Packed S2 S1 a b c e := by
  unfold deg4Packed
  cases matBit S1 a b <;> cases matBit S2 c e <;>
  cases matBit S1 c e <;> cases matBit S2 a b <;>
  cases matBit S1 a c <;> cases matBit S2 b e <;>
  cases matBit S1 b e <;> cases matBit S2 a c <;>
  cases matBit S1 a e <;> cases matBit S2 b c <;>
  cases matBit S1 b c <;> cases matBit S2 a e <;> rfl

theorem deg4Packed_zero_left (S2 a b c e : Nat) : deg4Packed 0 S2 a b c e = false := by
  simp [deg4Packed, matBit]

theorem deg4Packed_xor_left (S1 S1' S2 a b c e : Nat) :
    deg4Packed (S1 ^^^ S1') S2 a b c e = xor (deg4Packed S1 S2 a b c e) (deg4Packed S1' S2 a b c e) := by
  have hz : (if deg4Packed (S1 ^^^ S1') S2 a b c e then (1 : ZMod 2) else 0) =
      (if xor (deg4Packed S1 S2 a b c e) (deg4Packed S1' S2 a b c e) then (1 : ZMod 2) else 0) := by
    unfold deg4Packed matBit
    simp only [Nat.testBit_xor]
    repeat rw [ite_z2_xor]
    repeat rw [ite_z2_and]
    repeat rw [ite_z2_xor]
    ring
  cases u : deg4Packed (S1 ^^^ S1') S2 a b c e <;>
    cases v : xor (deg4Packed S1 S2 a b c e) (deg4Packed S1' S2 a b c e) <;>
    simp only [u, v, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem deg4Packed_xor_right (S1 S2 S2' a b c e : Nat) :
    deg4Packed S1 (S2 ^^^ S2') a b c e = xor (deg4Packed S1 S2 a b c e) (deg4Packed S1 S2' a b c e) := by
  rw [deg4Packed_comm, deg4Packed_xor_left, deg4Packed_comm S2, deg4Packed_comm S2']

theorem deg4Packed_xorList_left (xs : List Nat) (idx S2 a b c e : Nat) :
    (if deg4Packed (xorList xs idx 0) S2 a b c e then (1 : ZMod 2) else 0) =
    ∑ i : Fin xs.length,
      (if idx.testBit i.val then (1 : ZMod 2) else 0) *
      (if deg4Packed (xs[i.val]'i.isLt) S2 a b c e then (1 : ZMod 2) else 0) := by
  induction xs generalizing idx with
  | nil => simp [xorList, deg4Packed_zero_left]
  | cons x xs ih =>
      by_cases h0 : idx = 0
      · subst h0; simp [xorList, deg4Packed_zero_left]
      · conv_lhs => unfold xorList
        simp only [beq_iff_eq, h0, ↓reduceIte]
        have hsum := Fin.sum_univ_succ (n := xs.length) (fun i : Fin (xs.length + 1) =>
          (if idx.testBit i.val then (1 : ZMod 2) else 0) *
          (if deg4Packed ((x :: xs)[i.val]'i.isLt) S2 a b c e then (1 : ZMod 2) else 0))
        change _ = ∑ i : Fin (xs.length + 1), _
        rw [hsum]
        by_cases h1 : (idx &&& 1) = 1
        · simp only [h1, ↓reduceIte, Nat.zero_xor]
          rw [xorList_acc, deg4Packed_xor_left, ite_z2_xor, ih (idx >>> 1)]
          have htb0 : idx.testBit 0 = true := by
            rw [Nat.testBit_zero, decide_eq_true_eq]; rwa [Nat.and_one_is_mod] at h1
          simp only [Fin.val_zero, htb0, ↓reduceIte, one_mul, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ, Nat.testBit_succ]
          rfl
        · simp only [h1, ↓reduceIte]
          rw [ih (idx >>> 1)]
          have htb0 : idx.testBit 0 = false := by
            rw [Nat.testBit_zero, decide_eq_false_iff_not]; rwa [Nat.and_one_is_mod] at h1
          simp only [Fin.val_zero, htb0, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add,
            Fin.val_succ, List.getElem_cons_succ, Nat.testBit_succ]
          rfl

theorem deg4RowBitmask_testBit (Ss a b cc e : Nat) :
    ∀ (xs : List Nat) (sh acc k : Nat),
      (deg4RowBitmask Ss a b cc e xs (1 <<< sh) acc).testBit k =
      (acc.testBit k ||
        (decide (sh ≤ k ∧ k < sh + xs.length) && deg4Packed (xs.getD (k - sh) 0) Ss a b cc e))
  | [], sh, acc, k => by
      simp only [deg4RowBitmask, List.length_nil, add_zero]
      have hnot : ¬ (sh ≤ k ∧ k < sh) := by omega
      simp [hnot]
  | Sr :: rest, sh, acc, k => by
      unfold deg4RowBitmask
      have hsh1 : (1 <<< sh) <<< 1 = 1 <<< (sh + 1) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
      rw [hsh1, deg4RowBitmask_testBit Ss a b cc e rest (sh + 1)]
      by_cases hks : k = sh
      · subst hks
        have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
        have hin : k ≤ k ∧ k < k + (Sr :: rest).length := by simp
        rw [decide_eq_false hnot, decide_eq_true hin]
        simp only [Bool.false_and, Bool.or_false, Bool.true_and, Nat.sub_self, List.getD_cons_zero]
        cases deg4Packed Sr Ss a b cc e
        · simp
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
      · have hbit_ne : (1 <<< sh).testBit k = false := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hks)
        have hacc' : (if deg4Packed Sr Ss a b cc e then acc ||| (1 <<< sh) else acc).testBit k = acc.testBit k := by
          split_ifs <;> simp [Nat.testBit_or, hbit_ne]
        rw [hacc']
        by_cases hgt : sh + 1 ≤ k ∧ k < sh + 1 + rest.length
        · have hin : sh ≤ k ∧ k < sh + (Sr :: rest).length := by simp; omega
          have hsub : k - sh = (k - (sh + 1)) + 1 := by omega
          have hget : (Sr :: rest).getD (k - sh) 0 = rest.getD (k - (sh + 1)) 0 := by rw [hsub]; rfl
          rw [decide_eq_true hgt, decide_eq_true hin, hget]
        · have hnot : ¬ (sh ≤ k ∧ k < sh + (Sr :: rest).length) := by simp; omega
          rw [decide_eq_false hgt, decide_eq_false hnot]; simp

theorem deg4RowBitmask_zero_testBit (Ss a b cc e : Nat) (xs : List Nat) (k : Nat) :
    (deg4RowBitmask Ss a b cc e xs 1 0).testBit k =
    (decide (k < xs.length) && deg4Packed (xs.getD k 0) Ss a b cc e) := by
  have h := deg4RowBitmask_testBit Ss a b cc e xs 0 0 k
  simpa using h

theorem deg4RowBitmask_dotProduct (Ss a b cc e : Nat) (xs : List Nat) (m : Nat) :
    dotProduct (natToVec xs.length (deg4RowBitmask Ss a b cc e xs 1 0)) (natToVec xs.length m) =
    if deg4Packed (xorList xs m 0) Ss a b cc e then 1 else 0 := by
  rw [deg4Packed_xorList_left]
  simp only [dotProduct, natToVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deg4RowBitmask_zero_testBit, decide_eq_true i.isLt, Bool.true_and,
      getD_eq_getElem_nat i.isLt, mul_comm]

theorem d3RowPacked_lt {d S tri : ℕ} (htri : tripleOrdered d tri = true) :
    d3RowPacked S tri < 2 ^ d := by
  simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri
  unfold d3RowPacked
  have h1 : (if matBit S (tri &&& 15) ((tri >>> 4) &&& 15) then 1 <<< ((tri >>> 8) &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) htri.2
    · positivity
  have h2 : (if matBit S (tri &&& 15) ((tri >>> 8) &&& 15) then 1 <<< ((tri >>> 4) &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    · positivity
  have h3 : (if matBit S ((tri >>> 4) &&& 15) ((tri >>> 8) &&& 15) then 1 <<< (tri &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    · positivity
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3

theorem packKer0Row_lt {d tri : ℕ} (htri : tripleOrdered d tri = true) :
    ∀ (xs : List Nat) (sh acc : Nat), acc < 2 ^ sh →
      packKer0Row d tri xs sh acc < 2 ^ (sh + xs.length * d)
  | [], sh, acc, hacc => by simpa [packKer0Row] using hacc
  | Sj :: rest, sh, acc, hacc => by
      unfold packKer0Row
      have h1 : acc < 2 ^ (sh + d) := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : (d3RowPacked Sj tri <<< sh) < 2 ^ (sh + d) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add, mul_comm (2 ^ sh)]
        exact Nat.mul_lt_mul_of_pos_right (d3RowPacked_lt htri) (Nat.two_pow_pos sh)
      have hrec := packKer0Row_lt htri rest (sh + d) (acc ||| (d3RowPacked Sj tri <<< sh)) (Nat.or_lt_two_pow h1 h2)
      have hexp : sh + d + rest.length * d = sh + (Sj :: rest).length * d := by simp [Nat.add_mul]; omega
      rwa [hexp] at hrec

theorem packKer0Row_testBit {d tri : ℕ} (htri : tripleOrdered d tri = true) :
    ∀ (xs : List Nat) (sh acc k : Nat),
      (packKer0Row d tri xs sh acc).testBit k = true ↔
      acc.testBit k = true ∨
      ∃ j : Fin xs.length, sh + j.val * d ≤ k ∧ k < sh + (j.val + 1) * d ∧
        (d3RowPacked (xs[j.val]'j.isLt) tri).testBit (k - (sh + j.val * d)) = true
  | [], sh, acc, k => by simp [packKer0Row]
  | Sj :: rest, sh, acc, k => by
      unfold packKer0Row
      rw [packKer0Row_testBit htri rest (sh + d), Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((hacc | ⟨hle, htb⟩) | ⟨j, hge, hlt, htb⟩)
        · exact Or.inl hacc
        · have hlt_d : k - sh < d := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (d3RowPacked_lt (S := Sj) htri)
              (Nat.pow_le_pow_right (by omega) (show d ≤ k - sh by omega)))
            rw [this] at htb; contradiction
          exact Or.inr ⟨⟨0, by simp⟩, by simp only [zero_mul, add_zero]; exact hle,
            by simp only [zero_add, one_mul]; omega, by simpa using htb⟩
        · refine Or.inr ⟨⟨j.val + 1, by simp [j.isLt]⟩, ?_, ?_, ?_⟩
          · dsimp only; rw [Nat.add_mul, one_mul]; omega
          · dsimp only; rw [Nat.add_mul, Nat.add_mul, one_mul]; rw [Nat.add_mul, one_mul] at hlt; omega
          · have heq : k - (sh + (j.val + 1) * d) = k - (sh + d + j.val * d) := by
              rw [Nat.add_mul, one_mul]; omega
            rw [heq]; exact htb
      · rintro (hacc | ⟨j, hge, hlt, htb⟩)
        · exact Or.inl (Or.inl hacc)
        · cases hj : j.val with
          | zero =>
              simp only [hj, zero_mul, add_zero, List.getElem_cons_zero] at hge hlt htb
              exact Or.inl (Or.inr ⟨hge, htb⟩)
          | succ j' =>
              have hj'_lt : j' < rest.length := by have := j.isLt; simp [hj] at this; omega
              refine Or.inr ⟨⟨j', hj'_lt⟩, ?_, ?_, ?_⟩
              · dsimp only; simp only [hj, Nat.add_mul, one_mul] at hge; omega
              · dsimp only; simp only [hj, Nat.add_mul, one_mul] at hlt; rw [Nat.add_mul, one_mul]; omega
              · simp only [hj, List.getElem_cons_succ] at htb
                have heq : k - (sh + d + j' * d) = k - (sh + (j' + 1) * d) := by
                  rw [Nat.add_mul, one_mul]; omega
                rw [heq]; exact htb

def flattenVec {m d : ℕ} (hd : 0 < d) (M : Fin m → (Fin d → ZMod 2)) : Fin (m * d) → ZMod 2 :=
  fun idx => M ⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm m d ▸ idx.isLt)⟩
               ⟨idx.val % d, Nat.mod_lt _ hd⟩

def unflattenVec {m d : ℕ} (v : Fin (m * d) → ZMod 2) : Fin m → (Fin d → ZMod 2) :=
  fun j i => v ⟨j.val * d + i.val, by
    have : j.val * d + i.val < (j.val + 1) * d := by rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right d j.isLt)⟩

theorem unflattenVec_flattenVec {m d : ℕ} (hd : 0 < d) (M : Fin m → (Fin d → ZMod 2)) :
    unflattenVec (flattenVec hd M) = M := by
  funext j i
  simp only [unflattenVec, flattenVec]
  have hdiv : (j.val * d + i.val) / d = j.val := by
    rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmod : (j.val * d + i.val) % d = i.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

theorem packKer0Row_dotProduct {d tri : ℕ} (hd : 0 < d) (htri : tripleOrdered d tri = true)
    (xs : List Nat) (M : Fin xs.length → (Fin d → ZMod 2)) :
    dotProduct (natToVec (xs.length * d) (packKer0Row d tri xs 0 0)) (flattenVec hd M) =
    ∑ j : Fin xs.length, dotProduct (natToVec d (d3RowPacked (xs[j.val]'j.isLt) tri)) (M j) := by
  let e : Fin xs.length × Fin d ≃ Fin (xs.length * d) :=
    { toFun := fun p => ⟨p.1.val * d + p.2.val, by
        have : p.1.val * d + p.2.val < (p.1.val + 1) * d := by rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right d p.1.isLt)⟩
      invFun := fun idx => (⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm xs.length d ▸ idx.isLt)⟩,
                            ⟨idx.val % d, Nat.mod_lt _ hd⟩)
      left_inv := fun ⟨j, i⟩ => by
        ext
        · simp [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt]
        · simp [mul_comm, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun idx => by
        ext; dsimp only; have := Nat.div_add_mod idx.val d; rw [mul_comm]; omega }
  simp only [dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hflat : flattenVec hd M (e (j, i)) = M j i := by
    have := congrFun (congrFun (unflattenVec_flattenVec hd M) j) i
    exact this
  rw [hflat]
  congr 1
  simp only [natToVec]
  have htb : (packKer0Row d tri xs 0 0).testBit (e (j, i)).val =
      (d3RowPacked (xs[j.val]'j.isLt) tri).testBit i.val := by
    have hiff := packKer0Row_testBit htri xs 0 0 (e (j, i)).val
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, zero_add] at hiff
    have hev : (e (j, i)).val = j.val * d + i.val := rfl
    cases a : (packKer0Row d tri xs 0 0).testBit (e (j, i)).val <;>
      cases b : (d3RowPacked (xs[j.val]'j.isLt) tri).testBit i.val
    · rfl
    · have htr := hiff.mpr ⟨j, by rw [hev]; omega,
        by rw [hev, Nat.add_mul, one_mul]; omega,
        by rw [hev, Nat.add_sub_cancel_left]; exact b⟩
      rw [a] at htr; contradiction
    · obtain ⟨j', hge, hlt, htb'⟩ := hiff.mp a
      rw [hev] at hge hlt htb'
      have hjj' : j' = j := by
        apply Fin.ext
        have h1 : j'.val ≤ j.val := by
          by_contra hgt; have : (j.val + 1) * d ≤ j'.val * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have h2 : j.val ≤ j'.val := by
          by_contra hgt; have : (j'.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d (by omega)
          omega
        omega
      subst hjj'
      rw [Nat.add_sub_cancel_left] at htb'; rw [b] at htb'; contradiction
    · rfl
  rw [htb]

theorem mem_spanList_of_mem_span {d : ℕ} {bs : List Nat}
    (hbs : ∀ b ∈ bs, b < 2 ^ d) {v : Fin d → ZMod 2}
    (hv : v ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin bs.length => natToVec d (bs[j.val]'j.isLt))) :
    vecToNat v ∈ spanList bs [0] := by
  have hlin : ∃ idx < 2 ^ bs.length, v = natToVec d (xorList bs idx 0) := by
    refine Submodule.span_induction
      (p := fun w _ => ∃ idx < 2 ^ bs.length, w = natToVec d (xorList bs idx 0)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      refine ⟨1 <<< j.val, ?_, ?_⟩
      · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) j.isLt
      · rw [xorList_two_pow bs j.val j.isLt]
    · exact ⟨0, Nat.two_pow_pos _, by
        have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
        rw [hx0, natToVec_zero]⟩
    · rintro w₁ w₂ _ _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, rfl⟩
      exact ⟨i₁ ^^^ i₂, Nat.xor_lt_two_pow hi₁ hi₂, by rw [xorList_xor, natToVec_xor]⟩
    · rintro r w _ ⟨i, hi, rfl⟩
      rcases z2_eq_zero_or_one r with rfl | rfl
      · exact ⟨0, Nat.two_pow_pos _, by
          have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
          rw [zero_smul, hx0, natToVec_zero]⟩
      · exact ⟨i, hi, by simp⟩
  rcases hlin with ⟨idx, hidx, rfl⟩
  have hlt : xorList bs idx 0 < 2 ^ d := xorList_lt_two_pow bs idx 0 hbs (Nat.two_pow_pos d)
  have hvec : vecToNat (natToVec d (xorList bs idx 0)) = xorList bs idx 0 := by
    apply natToVec_inj (vecToNat_lt _) hlt
    rw [natToVec_vecToNat]
  rw [hvec, ← spanList_getElem bs idx hidx]
  exact List.getElem_mem _

theorem mem_tail_of_mem_spanList_ne_zero {bs : List Nat} {x : ℕ}
    (hx : x ∈ spanList bs [0]) (hne : x ≠ 0) :
    x ∈ (spanList bs [0]).tail! := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen := spanList_length bs
  have h0 : idx ≠ 0 := by
    intro hz; subst hz
    have hget := spanList_getElem bs 0 (Nat.two_pow_pos _)
    have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
    rw [hx0] at hget; exact hne hget
  have hne_nil : spanList bs [0] ≠ [] := by
    intro h; rw [h] at hlen; have := Nat.two_pow_pos bs.length; simp at hlen; omega
  obtain ⟨a, rest, hsp⟩ := List.exists_cons_of_ne_nil hne_nil
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hidx' : j + 1 < (a :: rest).length := by simpa [hsp] using hidx
  have hj_lt : j < rest.length := by simpa using hidx'
  have hget_eq : (spanList bs [0])[j + 1]'hidx = rest[j]'hj_lt := by simp [hsp]
  rw [hget_eq, hsp, List.tail!_cons]
  exact List.getElem_mem hj_lt

private theorem nat_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem nat_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem nat_xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by rw [← nat_xor_cancel_right a b, h, Nat.zero_xor], fun h => by subst h; exact Nat.xor_self a⟩

theorem triple_min_two {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    ∃ x y, (x = u ∨ x = v ∨ x = u ^^^ v) ∧ (y = u ∨ y = v ∨ y = u ^^^ v) ∧
      0 < x ∧ x < y ∧ y < x ^^^ y := by
  set w := u ^^^ v
  have hw : 0 < w := by
    by_contra h0; have hw0 : u ^^^ v = 0 := by omega
    exact huv (nat_xor_eq_zero_iff.mp hw0)
  have huw : u ≠ w := fun h => by
    have : v = 0 := by rw [← nat_xor_cancel_left u v, show u ^^^ v = w from rfl, ← h, Nat.xor_self]
    omega
  have hvw : v ≠ w := fun h => by
    have : u = 0 := by rw [← nat_xor_cancel_right u v, show u ^^^ v = w from rfl, ← h, Nat.xor_self]
    omega
  by_cases h1 : u < v
  · by_cases h2 : v < w
    · exact ⟨u, v, Or.inl rfl, Or.inr (Or.inl rfl), hu, h1, h2⟩
    · by_cases h3 : u < w
      · exact ⟨u, w, Or.inl rfl, Or.inr (Or.inr rfl), hu, h3, by
          have : u ^^^ w = v := nat_xor_cancel_left u v
          rw [this]; omega⟩
      · exact ⟨w, u, Or.inr (Or.inr rfl), Or.inl rfl, hw, by omega, by
          have : w ^^^ u = v := by rw [Nat.xor_comm]; exact nat_xor_cancel_left u v
          rw [this]; exact h1⟩
  · by_cases h2 : u < w
    · exact ⟨v, u, Or.inr (Or.inl rfl), Or.inl rfl, hv, by omega, by rwa [Nat.xor_comm]⟩
    · by_cases h3 : v < w
      · exact ⟨v, w, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hv, h3, by
          have : v ^^^ w = u := by rw [Nat.xor_comm]; exact nat_xor_cancel_right u v
          rw [this]; omega⟩
      · exact ⟨w, v, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hw, by omega, by
          have : w ^^^ v = u := nat_xor_cancel_right u v
          rw [this]; omega⟩

theorem buildTrieAGoA2_sound (hasCommon : Bool) {L : Nat} (limM a1 : Nat) (qTTs : List Nat) (hLen : qTTs.length = L) :
    ∀ (fuel a2 : Nat) (tIn tOut : SigTrie),
      tIn.HasDepth L →
      buildTrieAGoA2 hasCommon limM a1 qTTs fuel a2 tIn = some tOut →
      tOut.HasDepth L ∧
      (∀ bs p, p ∈ tIn.lookup bs → p ∈ tOut.lookup bs) ∧
      (∀ y, a2 ≤ y → y < limM → y < a2 + fuel → y < a1 ^^^ y →
        let bits := qTTs.map (·.testBit y)
        (bits.all (· == false) = true ∧ hasCommon = true ∧ a1 = 1 ∧ y = 2) ∨
        (bits.all (· == false) = false ∧ (a1, y) ∈ tOut.lookup bits))
  | 0, a2, tIn, tOut, hd, h => by
      simp only [buildTrieAGoA2, Option.some.injEq] at h; subst h
      exact ⟨hd, fun _ _ hp => hp, fun _ h1 _ h2 => by omega⟩
  | fuel + 1, a2, tIn, tOut, hd, h => by
      unfold buildTrieAGoA2 at h
      by_cases hge : a2 >= limM
      · simp only [hge, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨hd, fun _ _ hp => hp, fun _ h1 h2 => by omega⟩
      · simp only [hge, ↓reduceIte] at h
        by_cases hlt : a2 < (a1 ^^^ a2)
        · simp only [hlt, ↓reduceIte] at h
          set bits := qTTs.map (·.testBit a2)
          have hblen : bits.length = L := by simp [bits, hLen]
          by_cases hzero : bits.all (· == false) = true
          · simp only [hzero, ↓reduceIte] at h
            by_cases hspec : (hasCommon && (a1 == 1) && (a2 == 2)) = true
            · simp only [hspec, ↓reduceIte] at h
              obtain ⟨hdOut, hmono, hrec⟩ := buildTrieAGoA2_sound hasCommon limM a1 qTTs hLen fuel (a2 + 1) tIn tOut hd h
              refine ⟨hdOut, hmono, fun y hy1 hy2 hy3 hy4 => ?_⟩
              by_cases hya : y = a2
              · subst hya
                simp only [Bool.and_eq_true, beq_iff_eq] at hspec
                exact Or.inl ⟨hzero, hspec.1.1, hspec.1.2, hspec.2⟩
              · exact hrec y (by omega) hy2 (by omega) hy4
            · have hspec_f : (hasCommon && (a1 == 1) && (a2 == 2)) = false := Bool.eq_false_iff.mpr hspec
              simp [hspec_f] at h
          · have hzero_f : bits.all (· == false) = false := Bool.eq_false_iff.mpr hzero
            simp only [hzero_f, Bool.false_eq_true, ↓reduceIte] at h
            have hd' : (tIn.insert bits (a1, a2)).HasDepth L := by
              rw [← hblen]; exact SigTrie.insert_hasDepth bits (a1, a2) tIn (hblen ▸ hd)
            obtain ⟨hdOut, hmono, hrec⟩ :=
              buildTrieAGoA2_sound hasCommon limM a1 qTTs hLen fuel (a2 + 1) (tIn.insert bits (a1, a2)) tOut hd' h
            refine ⟨hdOut, fun bs p hp => hmono bs p (SigTrie.mem_lookup_insert_mono bits bs (a1, a2) p tIn (hblen ▸ hd) hp),
              fun y hy1 hy2 hy3 hy4 => ?_⟩
            by_cases hya : y = a2
            · subst hya
              exact Or.inr ⟨hzero_f, hmono bits (a1, y) (SigTrie.mem_lookup_insert_self bits (a1, y) tIn (hblen ▸ hd))⟩
            · exact hrec y (by omega) hy2 (by omega) hy4
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨hdOut, hmono, hrec⟩ := buildTrieAGoA2_sound hasCommon limM a1 qTTs hLen fuel (a2 + 1) tIn tOut hd h
          refine ⟨hdOut, hmono, fun y hy1 hy2 hy3 hy4 => ?_⟩
          by_cases hya : y = a2
          · subst hya; exact absurd hy4 hlt
          · exact hrec y (by omega) hy2 (by omega) hy4

theorem buildTrieA_sound (hasCommon : Bool) (limM L : Nat) :
    ∀ (a1 : Nat) (rows : List (List Nat)) (tIn tOut : SigTrie),
      (∀ r ∈ rows, r.length = L) →
      tIn.HasDepth L →
      buildTrieA hasCommon limM a1 rows tIn = some tOut →
      tOut.HasDepth L ∧
      (∀ bs p, p ∈ tIn.lookup bs → p ∈ tOut.lookup bs) ∧
      (∀ x y, a1 ≤ x → 0 < x → x < limM → (hxlen : x - a1 < rows.length) →
        x < y → y < limM → y < x ^^^ y →
        let bits := (rows[x - a1]'hxlen).map (·.testBit y)
        (bits.all (· == false) = true ∧ hasCommon = true ∧ x = 1 ∧ y = 2) ∨
        (bits.all (· == false) = false ∧ (x, y) ∈ tOut.lookup bits))
  | _, [], tIn, tOut, _, hd, h => by
      simp only [buildTrieA, Option.some.injEq] at h; subst h
      exact ⟨hd, fun _ _ hp => hp, fun _ _ _ _ _ hlt => by simp at hlt⟩
  | a1, qTTs :: rest, tIn, tOut, hrows, hd, h => by
      unfold buildTrieA at h
      have hqLen : qTTs.length = L := hrows qTTs (by simp)
      have hrest : ∀ r ∈ rest, r.length = L := fun r hr => hrows r (by simp [hr])
      by_cases ha0 : a1 = 0
      · subst ha0
        simp only [beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨hdOut, hmono, hrec⟩ := buildTrieA_sound hasCommon limM L 1 rest tIn tOut hrest hd h
        refine ⟨hdOut, hmono, fun x y hx1 hxpos hxlim hxlen hxy hy1 hy2 => ?_⟩
        have hrec' := hrec x y (by omega) hxpos hxlim (by simp at hxlen; omega) hxy hy1 hy2
        have hidx : (qTTs :: rest)[x - 0]'hxlen = rest[x - 1]'(by simp at hxlen; omega) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
          simp
        dsimp only
        rw [hidx]; exact hrec'
      · simp only [beq_iff_eq, ha0, ↓reduceIte] at h
        by_cases hge : a1 >= limM
        · simp only [hge, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨hd, fun _ _ hp => hp, fun x _ hx1 _ hxlim => by omega⟩
        · simp only [hge, ↓reduceIte] at h
          match hm : buildTrieAGoA2 hasCommon limM a1 qTTs limM (a1 + 1) tIn with
          | none => rw [hm] at h; simp at h
          | some tMid =>
              rw [hm] at h
              obtain ⟨hdMid, hmonoMid, hA2⟩ :=
                buildTrieAGoA2_sound hasCommon limM a1 qTTs hqLen limM (a1 + 1) tIn tMid hd hm
              obtain ⟨hdOut, hmonoOut, hrec⟩ :=
                buildTrieA_sound hasCommon limM L (a1 + 1) rest tMid tOut hrest hdMid h
              refine ⟨hdOut, fun bs p hp => hmonoOut bs p (hmonoMid bs p hp),
                fun x y hx1 hxpos hxlim hxlen hxy hy1 hy2 => ?_⟩
              by_cases hxa : x = a1
              · subst hxa
                have hget : (qTTs :: rest)[x - x]'hxlen = qTTs := by simp
                have hres := hA2 y (by omega) hy1 (by omega) hy2
                dsimp only; rw [hget]
                rcases hres with h1 | ⟨h2, hmem⟩
                · exact Or.inl h1
                · exact Or.inr ⟨h2, hmonoOut _ _ hmem⟩
              · have hrec' := hrec x y (by omega) hxpos hxlim (by simp at hxlen; omega) hxy hy1 hy2
                have hget : (qTTs :: rest)[x - a1]'hxlen = rest[x - (a1 + 1)]'(by simp at hxlen; omega) := by
                  have hsub : x - a1 = (x - (a1 + 1)) + 1 := by omega
                  simp [hsub]
                dsimp only; rw [hget]; exact hrec'

theorem scanTrieX_sound (kDim limM limK allOnesK maskOutQstar : Nat) (trieA : SigTrie)
    (pairHit : Nat → Nat → Nat → Nat → Bool)
    (hLimK : limK = 1 <<< kDim) (hAll : allOnesK = (1 <<< limK) - 1)
    (hMaskOut : maskOutQstar = allOnesK ^^^ ((1 <<< limM) - 1)) :
    ∀ (x0 : Nat) (rows : List (List Nat)),
      (∀ r ∈ rows, trieA.HasDepth r.length) →
      scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit x0 rows = true →
      ∀ x y, x0 ≤ x → 0 < x → x < y → y < limK → limM ≤ y → y < x ^^^ y →
        (hxlen : x - x0 < rows.length) →
        ∀ p ∈ trieA.lookup ((rows[x - x0]'hxlen).map (·.testBit y)),
          pairHit p.1 p.2 x y = true
  | _, [], _, _, _, _, _, _, _, _, _, _, hxlen, _, _ => by simp at hxlen
  | x0, qTTs :: rest, hdp, hchk, x, y, hx0, hxpos, hxy, hylim, hyM, hyxor, hxlen, p, hp => by
      unfold scanTrieX at hchk
      have hdpRest : ∀ r ∈ rest, trieA.HasDepth r.length := fun r hr => hdp r (by simp [hr])
      by_cases h0 : x0 = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hchk
        have hidx : (qTTs :: rest)[x - 0]'hxlen = rest[x - 1]'(by simp at hxlen; omega) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0); simp
        exact scanTrieX_sound kDim limM limK allOnesK maskOutQstar trieA pairHit hLimK hAll hMaskOut
          1 rest hdpRest hchk x y (by omega) hxpos hxy hylim hyM hyxor (by simp at hxlen; omega) p (hidx ▸ hp)
      · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases hxx : x = x0
        · subst hxx
          have hget : (qTTs :: rest)[x - x]'hxlen = qTTs := by simp
          rw [hget] at hp
          set maskX := (allOnesK ^^^ ((1 <<< (x + 1)) - 1)) &&&
                       (allOnesK ^^^ bitTT kDim (msbNat kDim x)) &&&
                       maskOutQstar
          have hmask_y : maskX.testBit y = true := by
            have hall_y : allOnesK.testBit y = true := by
              rw [hAll, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hylim
            have hgt_x : ((1 <<< (x + 1)) - 1).testBit y = false := by
              rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
            have hxlim : x < 2 ^ kDim := by rw [hLimK, Nat.shiftLeft_eq, Nat.one_mul] at hylim; omega
            have hylim2 : y < 2 ^ kDim := by rw [hLimK, Nat.shiftLeft_eq, Nat.one_mul] at hylim; exact hylim
            have hmsb_lt : msbNat kDim x < kDim := (msbNat_spec kDim x hxpos hxlim).1
            have hmsb_f : (bitTT kDim (msbNat kDim x)).testBit y = false := by
              rw [bitTT_testBit hmsb_lt hylim2]
              exact msbNat_lt_xor_false hxpos hxlim hyxor
            have hout_y : maskOutQstar.testBit y = true := by
              rw [hMaskOut, Nat.testBit_xor, hall_y, Nat.shiftLeft_eq, Nat.one_mul,
                  Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)]; rfl
            simp [maskX, Nat.testBit_and, Nat.testBit_xor, hall_y, hgt_x, hmsb_f, hout_y]
          exact SigTrie.checkHits_sound limK allOnesK x pairHit hAll trieA qTTs maskX
            (hdp qTTs (by simp)) hchk.1 y hylim hmask_y p hp
        · have hget : (qTTs :: rest)[x - x0]'hxlen = rest[x - (x0 + 1)]'(by simp at hxlen; omega) := by
            have hsub : x - x0 = (x - (x0 + 1)) + 1 := by omega
            simp [hsub]
          exact scanTrieX_sound kDim limM limK allOnesK maskOutQstar trieA pairHit hLimK hAll hMaskOut
            (x0 + 1) rest hdpRest hchk.2 x y (by omega) hxpos hxy hylim hyM hyxor (by simp at hxlen; omega) p (hget ▸ hp)

theorem checkTFLoop_sound (qtrapDual : List Nat) :
    ∀ (rows : List (List Nat)) (wits : List (List Nat)),
      checkTFLoop qtrapDual rows wits = true →
      ∀ idx (hidx : idx < rows.length), ∀ H ∈ qtrapDual,
        ∃ w, xorList (rows[idx]'hidx) w 0 = H
  | [], [], _, idx, hidx => by simp at hidx
  | r :: rs, w :: ws, h, idx, hidx => by
      simp only [checkTFLoop, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      cases idx with
      | zero =>
          intro H hH
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hH
          have hpair : (qtrapDual[j], w[j]'(by omega)) ∈ qtrapDual.zip w :=
            List.mem_iff_getElem.mpr ⟨j, by simp [h.1.1, hj], by simp⟩
          exact ⟨w[j]'(by omega), h.1.2 _ hpair⟩
      | succ idx' =>
          exact checkTFLoop_sound qtrapDual rs ws h.2 idx' (by simpa using hidx)
  | [], _ :: _, h, _, _ => by simp [checkTFLoop] at h
  | _ :: _, [], h, _, _ => by simp [checkTFLoop] at h

theorem checkQpLoop_sound (d mDim limD limK maskD shQp : Nat)
    (ker0Rows triples3 qtP : List Nat) (qstarP_diags : List (Nat × Nat)) (allLpsBST : NatBST) :
    ∀ (ss : List Nat)
      (es : List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat))),
      checkQpLoop d mDim limD limK maskD shQp ker0Rows triples3 qtP qstarP_diags allLpsBST ss es = true →
      ∀ idx (hidx : idx < ss.length),
        ∃ (e : List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat)),
          let (uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits) := e
          let Sqp := ss[idx]'hidx
          let combRows := (ker0Rows.zip triples3).map fun (kr, tri) => kr ||| (d3RowPacked Sqp tri <<< shQp)
          (uBasis.all (· < limD) = true) ∧
          (checkRrefDual d uBasis uPivs uDual uFrees uFCombs = true) ∧
          (uDual.length = uWits.length) ∧
          ((uDual.zip uWits).all (fun (u, w) => xorList combRows w 0 == (u <<< shQp)) = true) ∧
          ((spanList uBasis [0]).tail!.all (fun lp =>
            if lp == 0 then true else
            allLpsBST.mem lp &&
            match redWits.find? (fun rw => rw.1 == lp) with
            | none => false
            | some (_, qtRed, wRed, mRed) =>
                qtRed < limK && wRed < limD && mRed.length == mDim && mRed.all (· < limD) &&
                let Sqt := xorList qtP qtRed 0
                let mPairs := (qstarP_diags.zip mRed).filter (fun (_, mj) => mj != 0)
                let okDeg3 := allPairsBound d fun a b =>
                  let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b)
                              (row3QL maskD Sqp lp a b)
                  (w3 >>> (b + 1)) == 0
                let d2Init := deg2QLMat d maskD Sqp lp ^^^ Sqt ^^^ wedgePacked d lp wRed
                let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
                  acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) d2Init
                okDeg3 && d2Tot == 0) = true)
  | [], [], _, idx, hidx => by simp at hidx
  | Sqp :: ss, (uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits) :: es, h, idx, hidx => by
      simp only [checkQpLoop, Bool.and_eq_true] at h
      cases idx with
      | zero =>
          exact ⟨(uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits),
            h.1.1.1.1.1, h.1.1.1.1.2, beq_iff_eq.mp h.1.1.1.2, h.1.1.2, h.1.2⟩
      | succ idx' =>
          exact checkQpLoop_sound d mDim limD limK maskD shQp ker0Rows triples3 qtP qstarP_diags allLpsBST
            ss es h.2 idx' (by simpa using hidx)
  | [], _ :: _, h, _, _ => by simp [checkQpLoop] at h
  | _ :: _, [], h, _, _ => by simp [checkQpLoop] at h

def certQstarP (c : Tier1Cert) : List Nat :=
  (c.rk2Basis.map (·.1)).map (fun m => xorList c.basisS m 0)

def certQprimeP (c : Tier1Cert) : List Nat :=
  c.qprimeBasis.map (fun m => xorList c.basisS m 0)

def certQtP (c : Tier1Cert) : List Nat :=
  certQstarP c ++ certQprimeP c

def certQstarDiags (c : Tier1Cert) : List Nat :=
  c.rk2Basis.map (fun (_, aj, bj) => aj &&& bj)

def certQstarSpace (c : Tier1Cert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin (certQstarP c).length =>
      quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)))

def certQtrapSpace (c : Tier1Cert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin (certQtP c).length =>
      quadFunOfAlt (natToAltMat c.d ((certQtP c)[j.val]'j.isLt)))

def certQTilde (c : Tier1Cert) (idx : Nat) : F2Fun c.d :=
  quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) +
  linForm (natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0))

theorem certQTilde_zero (c : Tier1Cert) : certQTilde c 0 = 0 := by
  unfold certQTilde
  have h1 : xorList (certQtP c) 0 0 = 0 := by cases certQtP c <;> rfl
  have h2 : xorList (certQstarDiags c) (0 &&& ((1 <<< c.rk2Basis.length) - 1)) 0 = 0 := by
    simp only [Nat.zero_and]; cases certQstarDiags c <;> rfl
  rw [h1, h2, natToAltMat_zero, quadFunOfAlt_zero, natToVec_zero, linForm_zero, add_zero]

private theorem nat_xor_and_distrib_right (a b m : ℕ) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases m.testBit k <;> rfl

theorem certQTilde_xor (c : Tier1Cert) (i₁ i₂ : Nat) :
    certQTilde c (i₁ ^^^ i₂) = certQTilde c i₁ + certQTilde c i₂ := by
  unfold certQTilde
  rw [nat_xor_and_distrib_right, xorList_xor, xorList_xor, natToAltMat_xor, quadFunOfAlt_add,
      natToVec_xor, linForm_add]
  ring

theorem linForm_mem_polySubspace_one {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ polySubspace d 1 :=
  polySubspace_one_eq_affineSubspace d ▸ linForm_mem_affineSubspace w

theorem polySubspace_mul_mem_of_le {d a b k : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) (hab : a + b ≤ k) :
    f * g ∈ polySubspace d k :=
  polySubspace_mono hab (polySubspace_mul_mem hf hg)

theorem certQTilde_mem_polySubspace (c : Tier1Cert) (idx : Nat) :
    certQTilde c idx ∈ polySubspace c.d 2 :=
  Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _)
    (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one _))

theorem quadFunOfAlt_xorList_mem_span {d : ℕ} (xs : List Nat) (idx : Nat) :
    quadFunOfAlt (natToAltMat d (xorList xs idx 0)) ∈
    Submodule.span (ZMod 2) (Set.range fun j : Fin xs.length =>
      quadFunOfAlt (natToAltMat d (xs[j.val]'j.isLt))) := by
  rw [natToAltMat_xorList]
  let Q : Matrix (Fin d) (Fin d) (ZMod 2) →ₗ[ZMod 2] F2Fun d :=
    { toFun := quadFunOfAlt, map_add' := quadFunOfAlt_add, map_smul' := quadFunOfAlt_smul }
  change Q (∑ i : Fin xs.length, _) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem certQTilde_mem_qtrap (c : Tier1Cert) (idx : Nat) :
    certQTilde c idx ∈ certQtrapSpace c :=
  Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span _ _))
    (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

theorem certQTilde_mem_qstar (c : Tier1Cert) {idx : Nat} (hidx : idx < 2 ^ c.rk2Basis.length) :
    certQTilde c idx ∈ certQstarSpace c := by
  unfold certQTilde
  have hsh0 : idx >>> (certQstarP c).length = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
    rw [hlen]; exact Nat.div_eq_of_lt hidx
  have hqt : xorList (certQtP c) idx 0 = xorList (certQstarP c) idx 0 := by
    rw [certQtP, xorList_append, hsh0]
    have h0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
    rw [h0, Nat.xor_zero]
  rw [hqt]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span _ _))
    (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

theorem certQTilde_j_eq (c : Tier1Cert) (j : Fin c.rk2Basis.length) :
    certQTilde c (1 <<< j.val) =
    quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'(by simp [certQstarP]))) +
    linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by simp [certQstarDiags]))) := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  have hj_q : j.val < (certQstarP c).length := by rw [hqlen]; exact j.isLt
  have hj_d : j.val < (certQstarDiags c).length := by rw [hdlen]; exact j.isLt
  have hj_qt : j.val < (certQtP c).length := by simp [certQtP, hqlen]; omega
  have hqt_j : (certQtP c)[j.val]'hj_qt = (certQstarP c)[j.val]'hj_q := by
    simp [certQtP, List.getElem_append_left hj_q]
  have hmask_j : (1 <<< j.val) &&& ((1 <<< c.rk2Basis.length) - 1) = 1 <<< j.val := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hjk : j.val = k
    · subst hjk; simp [j.isLt]
    · simp [hjk]
  unfold certQTilde
  rw [xorList_two_pow _ j.val hj_qt, hqt_j, hmask_j, xorList_two_pow _ j.val hj_d]

theorem certQTilde_two_pow_rk2 (c : Tier1Cert) (hd : c.d ≤ 16)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (j : Fin c.rk2Basis.length) :
    certQTilde c (1 <<< j.val) =
    linForm (natToVec c.d (c.rk2Basis[j.val]'j.isLt).2.1) *
    linForm (natToVec c.d (c.rk2Basis[j.val]'j.isLt).2.2) := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hj_q : j.val < (certQstarP c).length := by rw [hqlen]; exact j.isLt
  have hj_d : j.val < (certQstarDiags c).length := by simp [certQstarDiags]
  have hpair : (c.rk2Basis[j.val]'j.isLt, (certQstarP c)[j.val]'hj_q) ∈
      c.rk2Basis.zip (certQstarP c) :=
    List.mem_iff_getElem.mpr ⟨j.val, by simp [hqlen, j.isLt], by simp⟩
  have hok := List.all_eq_true.mp hokRk2 _ hpair
  rcases hrel : c.rk2Basis[j.val]'j.isLt with ⟨cj, aj, bj⟩
  rw [hrel] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
  rcases hok with ⟨⟨⟨_, haj⟩, hbj⟩, hSj⟩
  have hdiag_j : (certQstarDiags c)[j.val]'hj_d = aj &&& bj := by
    simp [certQstarDiags, hrel]
  rw [certQTilde_j_eq c j, hSj, hdiag_j, natToAltMat_wedgePacked hd haj hbj,
      ← hadamardVec_natToVec, ← linForm_mul_linForm_eq]

theorem certQTilde_split (c : Tier1Cert) (idx : Nat) :
    certQTilde c idx =
    (∑ j : Fin c.rk2Basis.length, if idx.testBit j.val then certQTilde c (1 <<< j.val) else 0) +
    quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) (idx >>> c.rk2Basis.length) 0)) := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  let Q : Matrix (Fin c.d) (Fin c.d) (ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := quadFunOfAlt, map_add' := quadFunOfAlt_add, map_smul' := quadFunOfAlt_smul }
  let L : (Fin c.d → ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := linForm, map_add' := linForm_add, map_smul' := linForm_smul }
  have hsum_q : quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) =
      ∑ j : Fin c.rk2Basis.length,
        if idx.testBit j.val then quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'(by rw [hqlen]; exact j.isLt))) else 0 := by
    rw [natToAltMat_xorList]
    change Q _ = _
    rw [map_sum, ← Equiv.sum_comp (finCongr hqlen).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp only [finCongr_symm_apply, Fin.val_cast]
    split_ifs with h <;> simp [Q, h]
  have hsum_d : linForm (natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) =
      ∑ j : Fin c.rk2Basis.length,
        if idx.testBit j.val then linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by rw [hdlen]; exact j.isLt))) else 0 := by
    rw [show ((1 <<< c.rk2Basis.length) - 1) = ((1 <<< (certQstarDiags c).length) - 1) by rw [hdlen],
        xorList_and_mask, natToVec_xorList]
    change L _ = _
    rw [map_sum, ← Equiv.sum_comp (finCongr hdlen).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp only [finCongr_symm_apply, Fin.val_cast]
    split_ifs with h <;> simp [L, h]
  unfold certQTilde
  rw [certQtP, xorList_append, hqlen, natToAltMat_xor, quadFunOfAlt_add, hsum_q, hsum_d,
      add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact (certQTilde_j_eq c j).symm
  · simp

private theorem rk2_common_of_match : ∀ (rks : List (Nat × Nat × Nat)),
    (match rks with | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1 | _ => false) = true →
    ∃ (h2 : 2 ≤ rks.length), (rks[0]'(by omega)).2.1 = (rks[1]'(by omega)).2.1
  | (_, a0, _) :: (_, a1, _) :: _, h => ⟨by simp, beq_iff_eq.mp h⟩
  | [], h => by simp at h
  | [_], h => by simp at h

theorem certQTilde_common_mul (c : Tier1Cert) (hd : c.d ≤ 16)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hCommon : c.hasCommon = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true) :
    ∃ (h2 : 2 ≤ c.rk2Basis.length),
      let b1 := (c.rk2Basis[1]'(by omega)).2.2
      certQTilde c 1 * certQTilde c 2 = certQTilde c 1 * linForm (natToVec c.d b1) ∧
      ∀ r1 r4, 1 ≤ r1 → r1 ≤ 3 → 1 ≤ r4 → r4 ≤ 3 → r1 ≠ r4 →
        ∃ v ∈ certQtrapSpace c,
          certQTilde c r1 * certQTilde c r4 = certQTilde c 1 * linForm (natToVec c.d b1) + v := by
  rw [hCommon] at hokCommon
  simp only [Bool.not_true, Bool.false_or] at hokCommon
  obtain ⟨hlen2, ha_eq⟩ := rk2_common_of_match c.rk2Basis hokCommon
  have h12 : certQTilde c 1 * certQTilde c 2 =
      certQTilde c 1 * linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2) := by
    have hq1 := certQTilde_two_pow_rk2 c hd hokRk2 ⟨0, by omega⟩
    have hq2 := certQTilde_two_pow_rk2 c hd hokRk2 ⟨1, by omega⟩
    change certQTilde c 1 = _ at hq1
    change certQTilde c 2 = _ at hq2
    rw [← ha_eq] at hq2
    rw [hq1, hq2]
    have hsq : linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
        linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) =
        linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) := f2fun_mul_self _
    calc (linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
            linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.2)) *
          (linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
            linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2))
        = (linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
            linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1)) *
          linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.2) *
          linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2) := by ring
      _ = linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
          linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.2) *
          linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2) := by rw [hsq]
  refine ⟨hlen2, h12, ?_⟩
  have h3 : certQTilde c 3 = certQTilde c 1 + certQTilde c 2 := by
    rw [show (3 : Nat) = 1 ^^^ 2 from rfl, certQTilde_xor]
  intro r1 r4 hr1a hr1b hr4a hr4b hne
  have hr1 : r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  have hr4 : r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by omega
  rcases hr1 with rfl | rfl | rfl <;> rcases hr4 with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨0, Submodule.zero_mem _, by rw [h12, add_zero]⟩
  · refine ⟨certQTilde c 1, certQTilde_mem_qtrap c 1, ?_⟩
    rw [h3, mul_add, f2fun_mul_self, h12, add_comm]
  · exact ⟨0, Submodule.zero_mem _, by rw [mul_comm, h12, add_zero]⟩
  · exact absurd rfl hne
  · refine ⟨certQTilde c 2, certQTilde_mem_qtrap c 2, ?_⟩
    rw [h3, mul_add, mul_comm (certQTilde c 2) (certQTilde c 1), f2fun_mul_self, h12]
  · refine ⟨certQTilde c 1, certQTilde_mem_qtrap c 1, ?_⟩
    rw [h3, add_mul, f2fun_mul_self, mul_comm (certQTilde c 2), h12, add_comm]
  · refine ⟨certQTilde c 2, certQTilde_mem_qtrap c 2, ?_⟩
    rw [h3, add_mul, f2fun_mul_self, h12]
  · exact absurd rfl hne

theorem plane_change_mod_qtrap (c : Tier1Cert) (p1 p2 q1 q2 : Nat)
    (hne : q1 ≠ q2)
    (h1 : q1 = p1 ∨ q1 = p2 ∨ q1 = p1 ^^^ p2)
    (h2 : q2 = p1 ∨ q2 = p2 ∨ q2 = p1 ^^^ p2)
    (l1 l2 : Fin c.d → ZMod 2) :
    ∃ (l1' l2' : Fin c.d → ZMod 2) (v : F2Fun c.d),
      v ∈ certQtrapSpace c ∧
      (certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2) =
      (certQTilde c q1 + linForm l1') * (certQTilde c q2 + linForm l2') + v := by
  have hmem : ∀ idx (l : Fin c.d → ZMod 2), certQTilde c idx + linForm l ∈ certQtrapSpace c :=
    fun idx l => Submodule.add_mem _ (certQTilde_mem_qtrap c idx) (Submodule.mem_sup_left (linForm_mem_affineSubspace l))
  have hshear : ∀ (X Y : F2Fun c.d), X * Y = X * (X + Y) + X := fun X Y => by
    rw [mul_add, f2fun_mul_self, add_comm X (X * Y), add_assoc, f2fun_add_self, add_zero]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]; exact ⟨l1, l2, 0, Submodule.zero_mem _, by rw [add_zero]⟩
  · rw [h1, h2]
    refine ⟨l1, l1 + l2, certQTilde c p1 + linForm l1, hmem p1 l1, ?_⟩
    rw [certQTilde_xor, linForm_add]
    have hs := hshear (certQTilde c p1 + linForm l1) (certQTilde c p2 + linForm l2)
    convert hs using 2; ring
  · rw [h1, h2]; exact ⟨l2, l1, 0, Submodule.zero_mem _, by rw [add_zero, mul_comm]⟩
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]
    refine ⟨l2, l1 + l2, certQTilde c p2 + linForm l2, hmem p2 l2, ?_⟩
    rw [certQTilde_xor, linForm_add]
    have hs := hshear (certQTilde c p2 + linForm l2) (certQTilde c p1 + linForm l1)
    rw [mul_comm (certQTilde c p1 + linForm l1)]
    convert hs using 2; ring
  · rw [h1, h2]
    refine ⟨l1 + l2, l1, certQTilde c p1 + linForm l1, hmem p1 l1, ?_⟩
    rw [certQTilde_xor, linForm_add, mul_comm (certQTilde c p1 + certQTilde c p2 + (linForm l1 + linForm l2))]
    have hs := hshear (certQTilde c p1 + linForm l1) (certQTilde c p2 + linForm l2)
    convert hs using 2; ring
  · rw [h1, h2]
    refine ⟨l1 + l2, l2, certQTilde c p2 + linForm l2, hmem p2 l2, ?_⟩
    rw [certQTilde_xor, linForm_add, mul_comm (certQTilde c p1 + certQTilde c p2 + (linForm l1 + linForm l2)),
        mul_comm (certQTilde c p1 + linForm l1)]
    have hs := hshear (certQTilde c p2 + linForm l2) (certQTilde c p1 + linForm l1)
    convert hs using 2; ring
  · exact absurd (h1.trans h2.symm) hne

theorem plane_normalize_mod_qtrap (c : Tier1Cert) {lim : Nat} {k : Nat} (hlim : lim = 2 ^ k)
    (p1 p2 : Nat) (hp1 : p1 < lim) (hp2 : p2 < lim) (l1 l2 : Fin c.d → ZMod 2) :
    ∃ (q1 q2 : Nat) (l1' l2' : Fin c.d → ZMod 2) (v : F2Fun c.d),
      q1 < lim ∧ q2 < lim ∧
      ((q1 = 0 ∧ (p1 ≠ 0 ∨ p2 ≠ 0 → 0 < q2)) ∨ (0 < q1 ∧ q1 < q2 ∧ q2 < q1 ^^^ q2)) ∧
      v ∈ certQtrapSpace c ∧
      (certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2) =
      (certQTilde c q1 + linForm l1') * (certQTilde c q2 + linForm l2') + v := by
  by_cases h1 : p1 = 0
  · subst h1
    exact ⟨0, p2, l1, l2, 0, hp1, hp2, Or.inl ⟨rfl, fun h => by rcases h with h | h <;> omega⟩,
      Submodule.zero_mem _, by rw [add_zero]⟩
  · by_cases h2 : p2 = 0
    · subst h2
      exact ⟨0, p1, l2, l1, 0, hp2, hp1, Or.inl ⟨rfl, fun _ => by omega⟩,
        Submodule.zero_mem _, by rw [add_zero, mul_comm]⟩
    · by_cases heq : p1 = p2
      · subst heq
        refine ⟨0, p1, l1 + l2, l1, certQTilde c p1 + linForm l1, by omega, hp1,
          Or.inl ⟨rfl, fun _ => by omega⟩,
          Submodule.add_mem _ (certQTilde_mem_qtrap c p1) (Submodule.mem_sup_left (linForm_mem_affineSubspace l1)), ?_⟩
        simp only [certQTilde_zero, zero_add, linForm_add]
        have hshear : ∀ (X Y : F2Fun c.d), X * Y = X * (X + Y) + X := fun X Y => by
          rw [mul_add, f2fun_mul_self, add_comm X (X * Y), add_assoc, f2fun_add_self, add_zero]
        rw [hshear (certQTilde c p1 + linForm l1) (certQTilde c p1 + linForm l2),
            mul_comm (linForm l1 + linForm l2)]
        congr 2
        calc (certQTilde c p1 + linForm l1) + (certQTilde c p1 + linForm l2)
            = (certQTilde c p1 + certQTilde c p1) + (linForm l1 + linForm l2) := by ring
          _ = linForm l1 + linForm l2 := by rw [f2fun_add_self, zero_add]
      · obtain ⟨x, y, hx, hy, hxpos, hxy, hyxor⟩ := triple_min_two (by omega : 0 < p1) (by omega : 0 < p2) heq
        have hxlt : x < lim := by
          rcases hx with rfl | rfl | rfl
          · exact hp1
          · exact hp2
          · rw [hlim] at hp1 hp2 ⊢; exact Nat.xor_lt_two_pow hp1 hp2
        have hylt : y < lim := by
          rcases hy with rfl | rfl | rfl
          · exact hp1
          · exact hp2
          · rw [hlim] at hp1 hp2 ⊢; exact Nat.xor_lt_two_pow hp1 hp2
        obtain ⟨l1', l2', v, hv, hprod⟩ := plane_change_mod_qtrap c p1 p2 x y (by omega) hx hy l1 l2
        exact ⟨x, y, l1', l2', v, hxlt, hylt, Or.inr ⟨hxpos, hxy, hyxor⟩, hv, hprod⟩

private theorem deg2QLMat_zero_w (d maskD S : Nat) : deg2QLMat d maskD S 0 = 0 := by
  have hgo : ∀ n, deg2QLMatGo maskD S 0 n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [deg2QLMatGo, ih]
  exact hgo d

private theorem wedgePacked_zero_u (d v : Nat) : wedgePacked d 0 v = 0 := by
  have hgo : ∀ n, wedgePackedGo 0 v n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [wedgePackedGo, ih]
  exact hgo d

private theorem row3QL_zero_w (maskD S a b : Nat) : row3QL maskD S 0 a b = 0 := by
  simp [row3QL]

private theorem foldl_xor_testBit_z2 {α : Type*} (f : α → Nat) (k : Nat) :
    ∀ (xs : List α) (init : Nat),
      (if (xs.foldl (fun acc x => acc ^^^ f x) init).testBit k then (1 : ZMod 2) else 0) =
      (if init.testBit k then (1 : ZMod 2) else 0) +
      ∑ j : Fin xs.length, (if (f (xs[j.val]'j.isLt)).testBit k then (1 : ZMod 2) else 0)
  | [], init => by
      change (if init.testBit k then (1 : ZMod 2) else 0) = (if init.testBit k then 1 else 0) + ∑ j : Fin 0, _
      rw [Fin.sum_univ_zero, add_zero]
  | x :: xs, init => by
      change (if (xs.foldl (fun acc y => acc ^^^ f y) (init ^^^ f x)).testBit k then (1 : ZMod 2) else 0) = _
      rw [foldl_xor_testBit_z2 f k xs, Nat.testBit_xor, ite_z2_xor]
      have hsum := Fin.sum_univ_succ (n := xs.length) (fun j : Fin (xs.length + 1) =>
        if (f ((x :: xs)[j.val]'j.isLt)).testBit k then (1 : ZMod 2) else 0)
      change _ = (if init.testBit k then 1 else 0) + ∑ j : Fin (xs.length + 1), _
      rw [hsum]; simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [add_assoc]; rfl

theorem anfCoeffAt_certQTilde_mul_deg4 (c : Tier1Cert) (p q : Nat)
    {a b cc e : Fin c.d} (hab : a.val < b.val) (hbc : b.val < cc.val) (hce : cc.val < e.val) :
    anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (certQTilde c p * certQTilde c q) =
    if (row4QQ ((1 <<< c.d) - 1) (xorList (certQtP c) p 0) (xorList (certQtP c) q 0) a.val b.val cc.val).testBit e.val
      then 1 else 0 := by
  have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a ≠ cc := fun h => by subst h; omega
    have h3 : a ≠ e := fun h => by subst h; omega
    have h4 : b ≠ cc := fun h => by subst h; omega
    have h5 : b ≠ e := fun h => by subst h; omega
    have h6 : cc ≠ e := fun h => by subst h; omega
    simp [h1, h2, h3, h4, h5, h6]
  unfold certQTilde
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
  have h01 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
      (quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) p 0)) *
       linForm (natToVec c.d (xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _))
  have h02 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
      (linForm (natToVec c.d (xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) *
       quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) q 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (quadFunOfAlt_mem_polySubspace _))
  have h03 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
      (linForm (natToVec c.d (xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) *
       linForm (natToVec c.d (xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mono (by omega : 2 ≤ 3)
        (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _)))
  rw [h01, h02, h03, add_zero, add_zero, add_zero, row4QQ_testBit b.isLt cc.isLt e.isLt, deg4Packed_z2 hab hbc hce]

theorem anfCoeffAt_certQTilde_mul_deg3 (c : Tier1Cert) (p q : Nat)
    {a b cc : Fin c.d} (hab : a.val < b.val) (hbc : b.val < cc.val) :
    let maskD := (1 <<< c.d) - 1
    let maskM := (1 <<< c.rk2Basis.length) - 1
    let Sp := xorList (certQtP c) p 0; let dp := xorList (certQstarDiags c) (p &&& maskM) 0
    let Sq := xorList (certQtP c) q 0; let dq := xorList (certQstarDiags c) (q &&& maskM) 0
    anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (certQTilde c p * certQTilde c q) =
    if (row3QQ maskD Sp Sq a.val b.val ^^^ row3QL maskD Sp dq a.val b.val ^^^
        row3QL maskD Sq dp a.val b.val).testBit cc.val then 1 else 0 := by
  dsimp only
  have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a ≠ cc := fun h => by subst h; omega
    have h3 : b ≠ cc := fun h => by subst h; omega
    simp [h1, h2, h3]
  unfold certQTilde
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
  have hll0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
      (linForm (natToVec c.d (xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) *
       linForm (natToVec c.d (xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _))
  rw [hll0, add_zero, mul_comm (linForm _),
      anfCoeffAt_quad_mul_quad_deg3 _ _ hab hbc,
      anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc,
      anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc]
  simp only [Nat.testBit_xor, ite_z2_xor, row3QQ_testBit b.isLt cc.isLt, row3QL_testBit cc.isLt,
    natToAltMat, Matrix.of_apply, natToVec]
  repeat rw [ite_z2_and]
  ring

theorem altMat_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → F2Fun d) :
    altMat (∑ i ∈ s, f i) = ∑ i ∈ s, altMat (f i) :=
  map_sum ({ toFun := altMat, map_add' := altMat_add, map_smul' := altMat_smul } :
    F2Fun d →ₗ[ZMod 2] Matrix (Fin d) (Fin d) (ZMod 2)) f s

private theorem altMat_qtilde_bool_eq (sp sq pa pb qa qb w : Bool) :
    ((if sp then (1 : ZMod 2) else 0) * (if sq then 1 else 0) +
     (if sp then 1 else 0) * ((if qa then 1 else 0) + (if qb then 1 else 0)) +
     (if sq then 1 else 0) * ((if pa then 1 else 0) + (if pb then 1 else 0)) +
     (if w then 1 else 0)) =
    (if xor (xor (xor (sp && sq) (sp && xor qa qb)) (sq && xor pa pb)) w then 1 else 0) := by
  cases sp <;> cases sq <;> cases pa <;> cases pb <;> cases qa <;> cases qb <;> cases w <;> decide

theorem altMat_certQTilde_mul (c : Tier1Cert) (hd : c.d ≤ 16)
    (hqtAlt : ∀ S ∈ certQtP c, IsAltMat (natToAltMat c.d S))
    (hdiagsLt : ∀ x ∈ certQstarDiags c, x < 2 ^ c.d)
    (p q : Nat) {a b : Fin c.d} (hab : a.val < b.val) :
    let maskD := (1 <<< c.d) - 1
    let maskM := (1 <<< c.rk2Basis.length) - 1
    let Sp := xorList (certQtP c) p 0; let dp := xorList (certQstarDiags c) (p &&& maskM) 0
    let Sq := xorList (certQtP c) q 0; let dq := xorList (certQstarDiags c) (q &&& maskM) 0
    altMat (certQTilde c p * certQTilde c q) a b =
    if matBit ((Sp &&& Sq) ^^^ deg2QLMat c.d maskD Sp dq ^^^ deg2QLMat c.d maskD Sq dp ^^^
        wedgePacked c.d dp dq) a.val b.val then 1 else 0 := by
  dsimp only
  unfold certQTilde
  have hSp : IsAltMat (natToAltMat c.d (xorList (certQtP c) p 0)) := isAltMat_xorList hqtAlt p
  have hSq : IsAltMat (natToAltMat c.d (xorList (certQtP c) q 0)) := isAltMat_xorList hqtAlt q
  have hdp_lt : xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0 < 2 ^ c.d :=
    xorList_lt_two_pow _ _ 0 hdiagsLt (Nat.two_pow_pos c.d)
  have hdq_lt : xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0 < 2 ^ c.d :=
    xorList_lt_two_pow _ _ 0 hdiagsLt (Nat.two_pow_pos c.d)
  rw [add_mul, mul_add, mul_add, altMat_add, altMat_add, altMat_add]
  simp only [Matrix.add_apply]
  rw [altMat_quad_mul_quad hSp hSq hab, altMat_quad_mul_lin hSp _ hab,
      mul_comm (linForm _), altMat_quad_mul_lin hSq _ hab,
      altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd hdp_lt hdq_lt]
  have hd1 := deg2QLMat_testBit (d := c.d) (S := xorList (certQtP c) p 0)
    (w := xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0) hd a.isLt b.isLt
  have hd2 := deg2QLMat_testBit (d := c.d) (S := xorList (certQtP c) q 0)
    (w := xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0) hd a.isLt b.isLt
  unfold matBit at hd1 hd2 ⊢
  simp only [Nat.testBit_xor, Nat.testBit_and, hd1, hd2, natToAltMat, Matrix.of_apply, natToVec, matBit]
  rw [← add_assoc]
  exact altMat_qtilde_bool_eq _ _ _ _ _ _ _

private theorem certQstarDiags_lt (c : Tier1Cert)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true) :
    ∀ x ∈ certQstarDiags c, x < 2 ^ c.d := by
  intro x hx
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' : j < c.rk2Basis.length := hdlen ▸ hj
  have hjq : j < (certQstarP c).length := by rw [hqlen]; exact hj'
  have hpair : (c.rk2Basis[j]'hj', (certQstarP c)[j]'hjq) ∈ c.rk2Basis.zip (certQstarP c) :=
    List.mem_iff_getElem.mpr ⟨j, by simp [hqlen, hj'], by simp⟩
  have hok := List.all_eq_true.mp hokRk2 _ hpair
  rcases hrel : c.rk2Basis[j]'hj' with ⟨cj, aj, bj⟩
  rw [hrel] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
  have hget : (certQstarDiags c)[j]'hj = aj &&& bj := by simp [certQstarDiags, hrel]
  rw [hget]; exact lt_of_le_of_lt Nat.and_le_left hok.1.1.2

private theorem foldl_mPairs_row3QL_z2 (c : Tier1Cert) (mVec : List Nat)
    (hmLen : mVec.length = c.rk2Basis.length) (init : Nat)
    {a b cc : Fin c.d} (hab : a.val < b.val) (hbc : b.val < cc.val) :
    let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip mVec).filter (fun (_, mj) => mj != 0)
    (if (mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL ((1 <<< c.d) - 1) Sj mj a.val b.val) init).testBit cc.val
      then (1 : ZMod 2) else 0) =
    (if init.testBit cc.val then (1 : ZMod 2) else 0) +
    ∑ j : Fin c.rk2Basis.length,
      anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
        (certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mVec[j.val]'(by rw [hmLen]; exact j.isLt)))) := by
  dsimp only
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a ≠ cc := fun h => by subst h; omega
    have h3 : b ≠ cc := fun h => by subst h; omega
    simp [h1, h2, h3]
  have hfilt := foldl_xor_filter (fun (x : (Nat × Nat) × Nat) => row3QL ((1 <<< c.d) - 1) x.1.1 x.2 a.val b.val)
    (fun (_, mj) => mj != 0) (((certQstarP c).zip (certQstarDiags c)).zip mVec) init
    (fun x _ h => by have hm0 : x.2 = 0 := (by simpa using h); rw [hm0]; exact row3QL_zero_w _ _ _ _)
  rw [hfilt, foldl_xor_testBit_z2]
  congr 1
  have hzlen : (((certQstarP c).zip (certQstarDiags c)).zip mVec).length = c.rk2Basis.length := by
    simp [hqlen, hdlen, hmLen]
  rw [← Equiv.sum_comp (finCongr hzlen).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [certQTilde_j_eq c j, add_mul, map_add]
  have hdl0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
      (linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by rw [hdlen]; exact j.isLt))) *
       linForm (natToVec c.d (mVec[j.val]'(by rw [hmLen]; exact j.isLt)))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _))
  rw [hdl0, add_zero, anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc]
  simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_zip, row3QL_testBit cc.isLt,
    natToAltMat, Matrix.of_apply, natToVec]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]

private theorem foldl_mPairs_d2_z2 (c : Tier1Cert) (hd : c.d ≤ 16)
    (hqAlt : ∀ S ∈ certQstarP c, IsAltMat (natToAltMat c.d S))
    (hdiagsLt : ∀ x ∈ certQstarDiags c, x < 2 ^ c.d)
    (mVec : List Nat) (hmLen : mVec.length = c.rk2Basis.length) (hmLt : ∀ m ∈ mVec, m < 2 ^ c.d)
    (init : Nat) {a b : Fin c.d} (hab : a.val < b.val) :
    let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip mVec).filter (fun (_, mj) => mj != 0)
    (if matBit (mPairs.foldl (fun acc ((Sj, dj), mj) =>
        acc ^^^ deg2QLMat c.d ((1 <<< c.d) - 1) Sj mj ^^^ wedgePacked c.d mj dj) init) a.val b.val
      then (1 : ZMod 2) else 0) =
    (if matBit init a.val b.val then (1 : ZMod 2) else 0) +
    ∑ j : Fin c.rk2Basis.length,
      altMat (certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mVec[j.val]'(by rw [hmLen]; exact j.isLt)))) a b := by
  dsimp only
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  have hassoc : ∀ (xs : List ((Nat × Nat) × Nat)) (i0 : Nat),
      xs.foldl (fun acc ((Sj, dj), mj) => acc ^^^ deg2QLMat c.d ((1 <<< c.d) - 1) Sj mj ^^^ wedgePacked c.d mj dj) i0 =
      xs.foldl (fun acc x => acc ^^^ (deg2QLMat c.d ((1 <<< c.d) - 1) x.1.1 x.2 ^^^ wedgePacked c.d x.2 x.1.2)) i0 :=
    fun xs i0 => by congr 1; funext acc x; exact Nat.xor_assoc _ _ _
  have hfilt := foldl_xor_filter
    (fun (x : (Nat × Nat) × Nat) => deg2QLMat c.d ((1 <<< c.d) - 1) x.1.1 x.2 ^^^ wedgePacked c.d x.2 x.1.2)
    (fun (_, mj) => mj != 0) (((certQstarP c).zip (certQstarDiags c)).zip mVec) init
    (fun x _ h => by have hm0 : x.2 = 0 := (by simpa using h); rw [hm0, deg2QLMat_zero_w, wedgePacked_zero_u]; rfl)
  rw [hassoc, hfilt]
  unfold matBit
  rw [foldl_xor_testBit_z2]
  congr 1
  have hzlen : (((certQstarP c).zip (certQstarDiags c)).zip mVec).length = c.rk2Basis.length := by
    simp [hqlen, hdlen, hmLen]
  rw [← Equiv.sum_comp (finCongr hzlen).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_q : j.val < (certQstarP c).length := by rw [hqlen]; exact j.isLt
  have hj_d : j.val < (certQstarDiags c).length := by rw [hdlen]; exact j.isLt
  have hj_m : j.val < mVec.length := by rw [hmLen]; exact j.isLt
  rw [certQTilde_j_eq c j, add_mul, altMat_add, Matrix.add_apply,
      altMat_quad_mul_lin (hqAlt _ (List.getElem_mem hj_q)) _ hab,
      mul_comm (linForm (natToVec c.d ((certQstarDiags c)[j.val]'hj_d))),
      altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd (hmLt _ (List.getElem_mem hj_m)) (hdiagsLt _ (List.getElem_mem hj_d))]
  have hdeg := deg2QLMat_testBit (d := c.d) (S := (certQstarP c)[j.val]'hj_q) (w := mVec[j.val]'hj_m) hd a.isLt b.isLt
  unfold matBit at hdeg
  simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_zip, Nat.testBit_xor, ite_z2_xor,
    hdeg, natToAltMat, Matrix.of_apply, natToVec, matBit, ite_z2_and]
  rfl

theorem poly4_red_sound (c : Tier1Cert) (hd : c.d ≤ 16)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (Sqp lp qtRed wRed : Nat) (mRed : List Nat)
    (hSqpAlt : IsAltMat (natToAltMat c.d Sqp))
    (hlp : lp < 2 ^ c.d) (hwRed : wRed < 2 ^ c.d)
    (hmLen : mRed.length = c.rk2Basis.length) (hmLt : ∀ m ∈ mRed, m < 2 ^ c.d)
    (hDeg3 : allPairsBound c.d (fun a b =>
      let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip mRed).filter (fun (_, mj) => mj != 0)
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL ((1 <<< c.d) - 1) Sj mj a b)
                  (row3QL ((1 <<< c.d) - 1) Sqp lp a b)
      (w3 >>> (b + 1)) == 0) = true)
    (hDeg2 : (((((certQstarP c).zip (certQstarDiags c)).zip mRed).filter (fun (_, mj) => mj != 0)).foldl
      (fun acc ((Sj, dj), mj) => acc ^^^ deg2QLMat c.d ((1 <<< c.d) - 1) Sj mj ^^^ wedgePacked c.d mj dj)
      (deg2QLMat c.d ((1 <<< c.d) - 1) Sqp lp ^^^ xorList (certQtP c) qtRed 0 ^^^ wedgePacked c.d lp wRed) == 0) = true) :
    quadFunOfAlt (natToAltMat c.d Sqp) * linForm (natToVec c.d lp) +
    (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mRed[j.val]'(by rw [hmLen]; exact j.isLt)))) +
    certQTilde c qtRed +
    linForm (natToVec c.d lp) * linForm (natToVec c.d wRed) ∈ affineSubspace c.d := by
  have hqAlt : ∀ S ∈ certQstarP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQstarP, List.mem_map] at hS; rcases hS with ⟨_, _, rfl⟩; exact isAltMat_xorList hbAlt _
  have hqtAlt : ∀ S ∈ certQtP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQtP, certQstarP, certQprimeP, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact isAltMat_xorList hbAlt _
  have hdiagsLt := certQstarDiags_lt c hokRk2
  have hp3 : quadFunOfAlt (natToAltMat c.d Sqp) * linForm (natToVec c.d lp) +
      (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mRed[j.val]'(by rw [hmLen]; exact j.isLt)))) +
      certQTilde c qtRed +
      linForm (natToVec c.d lp) * linForm (natToVec c.d wRed) ∈ polySubspace c.d 3 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _) (by omega)
    · exact Submodule.sum_mem _ fun j _ =>
        polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c (1 <<< j.val)) (linForm_mem_polySubspace_one _) (by omega)
    · exact polySubspace_mono (by omega : 2 ≤ 3) (certQTilde_mem_polySubspace c qtRed)
    · exact polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega)
  apply mem_affineSubspace_of_poly4_anf_zero (polySubspace_mono (by omega : 3 ≤ 4) hp3)
  · intro a b cc e hab hbc hce
    have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : a ≠ e := fun h => by subst h; omega
      have h4 : b ≠ cc := fun h => by subst h; omega
      have h5 : b ≠ e := fun h => by subst h; omega
      have h6 : cc ≠ e := fun h => by subst h; omega
      simp [h1, h2, h3, h4, h5, h6]
    exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hp3
  · intro a b cc hab hbc
    have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : b ≠ cc := fun h => by subst h; omega
      simp [h1, h2, h3]
    have hpair := beq_iff_eq.mp (allPairsBound_sound hDeg3 hab b.isLt)
    have hbit0 := congrArg (fun n => if n.testBit (cc.val - (b.val + 1)) then (1 : ZMod 2) else 0) hpair
    rw [Nat.testBit_shiftRight, show b.val + 1 + (cc.val - (b.val + 1)) = cc.val by omega,
        Nat.zero_testBit, foldl_mPairs_row3QL_z2 c mRed hmLen _ hab hbc] at hbit0
    simp only [Bool.false_eq_true, ↓reduceIte] at hbit0
    have hqt0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (certQTilde c qtRed) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (certQTilde_mem_polySubspace c qtRed)
    have hll0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (linForm (natToVec c.d lp) * linForm (natToVec c.d wRed)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _))
    simp only [map_add, map_sum, hqt0, hll0, add_zero]
    rw [← hbit0]; congr 1
    rw [anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc, row3QL_testBit cc.isLt]
    simp only [natToAltMat, Matrix.of_apply, natToVec]
    repeat rw [ite_z2_xor]
    repeat rw [ite_z2_and]
  · intro a b hab
    have hd2_0 := beq_iff_eq.mp hDeg2
    have hbit0 := congrArg (fun n => if matBit n a.val b.val then (1 : ZMod 2) else 0) hd2_0
    rw [foldl_mPairs_d2_z2 c hd hqAlt hdiagsLt mRed hmLen hmLt _ hab] at hbit0
    simp only [matBit, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte] at hbit0
    rw [altMat_add, altMat_add, altMat_add, altMat_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply]
    rw [altMat_quad_mul_lin hSqpAlt _ hab, altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd hlp hwRed]
    have halt_qt : altMat (certQTilde c qtRed) a b =
        if (xorList (certQtP c) qtRed 0).testBit ((a.val <<< 4) + b.val) then 1 else 0 := by
      unfold certQTilde
      rw [altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
          altMat_quadFunOfAlt (isAltMat_xorList hqtAlt qtRed)]; rfl
    rw [halt_qt]
    have hdeg := deg2QLMat_testBit (d := c.d) (S := Sqp) (w := lp) hd a.isLt b.isLt
    unfold matBit at hdeg
    have hbool : ∀ (s pa pb q w : Bool),
        (if s then (1 : ZMod 2) else 0) * ((if pa then 1 else 0) + (if pb then 1 else 0)) +
        (if q then 1 else 0) + (if w then 1 else 0) =
        (if xor (xor (s && xor pa pb) q) w then 1 else 0) := by
      intro s pa pb q w; cases s <;> cases pa <;> cases pb <;> cases q <;> cases w <;> decide
    calc (natToAltMat c.d Sqp a b * (natToVec c.d lp a + natToVec c.d lp b) +
          ∑ x : Fin c.rk2Basis.length,
            altMat (certQTilde c (1 <<< x.val) * linForm (natToVec c.d (mRed[x.val]'(by rw [hmLen]; exact x.isLt)))) a b) +
          (if (xorList (certQtP c) qtRed 0).testBit ((a.val <<< 4) + b.val) then (1 : ZMod 2) else 0) +
          natToAltMat c.d (wedgePacked c.d lp wRed) a b
        = (natToAltMat c.d Sqp a b * (natToVec c.d lp a + natToVec c.d lp b) +
            (if (xorList (certQtP c) qtRed 0).testBit ((a.val <<< 4) + b.val) then (1 : ZMod 2) else 0) +
            natToAltMat c.d (wedgePacked c.d lp wRed) a b) +
          ∑ x : Fin c.rk2Basis.length,
            altMat (certQTilde c (1 <<< x.val) * linForm (natToVec c.d (mRed[x.val]'(by rw [hmLen]; exact x.isLt)))) a b := by ring
      _ = (if (deg2QLMat c.d ((1 <<< c.d) - 1) Sqp lp ^^^ xorList (certQtP c) qtRed 0 ^^^ wedgePacked c.d lp wRed).testBit
              ((a.val <<< 4) + b.val) then (1 : ZMod 2) else 0) +
          ∑ x : Fin c.rk2Basis.length,
            altMat (certQTilde c (1 <<< x.val) * linForm (natToVec c.d (mRed[x.val]'(by rw [hmLen]; exact x.isLt)))) a b := by
          congr 1
          simp only [Nat.testBit_xor, hdeg, natToAltMat, Matrix.of_apply, natToVec, matBit]
          exact hbool _ _ _ _ _
      _ = 0 := hbit0

theorem poly4_pair_sound (c : Tier1Cert) (hd : c.d ≤ 16)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (a1 a2 r1p r2p qtc : Nat) (Ms : List Nat)
    (hmLen : Ms.length = c.rk2Basis.length) (hmLt : ∀ m ∈ Ms, m < 2 ^ c.d)
    (hDeg4 : allTriplesBound c.d (fun a b cc =>
      let maskD := (1 <<< c.d) - 1
      let wR := row4QQ maskD (xorList (certQtP c) r1p 0) (xorList (certQtP c) r2p 0) a b cc
      let wA := if a1 != 0 then row4QQ maskD (xorList (certQtP c) a1 0) (xorList (certQtP c) a2 0) a b cc else 0
      ((wR ^^^ wA) >>> (cc + 1)) == 0) = true)
    (hDeg3 : allPairsBound c.d (fun a b =>
      let maskD := (1 <<< c.d) - 1
      let maskM := (1 <<< c.rk2Basis.length) - 1
      let SA1 := xorList (certQtP c) a1 0; let dA1 := xorList (certQstarDiags c) (a1 &&& maskM) 0
      let SA2 := xorList (certQtP c) a2 0; let dA2 := xorList (certQstarDiags c) (a2 &&& maskM) 0
      let SR1 := xorList (certQtP c) r1p 0; let dR1 := xorList (certQstarDiags c) (r1p &&& maskM) 0
      let SR2 := xorList (certQtP c) r2p 0; let dR2 := xorList (certQstarDiags c) (r2p &&& maskM) 0
      let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip Ms).filter (fun (_, mj) => mj != 0)
      let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
      let wA := if a1 != 0 then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
      (w3 >>> (b + 1)) == 0) = true)
    (hDeg2 : (let maskD := (1 <<< c.d) - 1
      let maskM := (1 <<< c.rk2Basis.length) - 1
      let SA1 := xorList (certQtP c) a1 0; let dA1 := xorList (certQstarDiags c) (a1 &&& maskM) 0
      let SA2 := xorList (certQtP c) a2 0; let dA2 := xorList (certQstarDiags c) (a2 &&& maskM) 0
      let SR1 := xorList (certQtP c) r1p 0; let dR1 := xorList (certQstarDiags c) (r1p &&& maskM) 0
      let SR2 := xorList (certQtP c) r2p 0; let dR2 := xorList (certQstarDiags c) (r2p &&& maskM) 0
      let Sqt := xorList (certQtP c) qtc 0
      let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip Ms).filter (fun (_, mj) => mj != 0)
      let d2R := (SR1 &&& SR2) ^^^ deg2QLMat c.d maskD SR1 dR2 ^^^ deg2QLMat c.d maskD SR2 dR1 ^^^ wedgePacked c.d dR1 dR2
      let d2A := if a1 != 0 then (SA1 &&& SA2) ^^^ deg2QLMat c.d maskD SA1 dA2 ^^^ deg2QLMat c.d maskD SA2 dA1 ^^^ wedgePacked c.d dA1 dA2 else 0
      let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
        acc ^^^ deg2QLMat c.d maskD Sj mj ^^^ wedgePacked c.d mj dj) (d2R ^^^ d2A ^^^ Sqt)
      d2Tot == 0) = true) :
    certQTilde c r1p * certQTilde c r2p +
    (if a1 != 0 then certQTilde c a1 * certQTilde c a2 else 0) +
    certQTilde c qtc +
    (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (Ms[j.val]'(by rw [hmLen]; exact j.isLt)))) ∈
    affineSubspace c.d := by
  have hqAlt : ∀ S ∈ certQstarP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQstarP, List.mem_map] at hS; rcases hS with ⟨_, _, rfl⟩; exact isAltMat_xorList hbAlt _
  have hqtAlt : ∀ S ∈ certQtP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQtP, certQstarP, certQprimeP, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact isAltMat_xorList hbAlt _
  have hdiagsLt := certQstarDiags_lt c hokRk2
  have hp4 : certQTilde c r1p * certQTilde c r2p +
      (if a1 != 0 then certQTilde c a1 * certQTilde c a2 else 0) +
      certQTilde c qtc +
      (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (Ms[j.val]'(by rw [hmLen]; exact j.isLt)))) ∈
      polySubspace c.d 4 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c r1p) (certQTilde_mem_polySubspace c r2p) (by omega)
    · split_ifs
      · exact polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c a1) (certQTilde_mem_polySubspace c a2) (by omega)
      · exact Submodule.zero_mem _
    · exact polySubspace_mono (by omega : 2 ≤ 4) (certQTilde_mem_polySubspace c qtc)
    · exact Submodule.sum_mem _ fun j _ =>
        polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c (1 <<< j.val)) (linForm_mem_polySubspace_one _) (by omega)
  apply mem_affineSubspace_of_poly4_anf_zero hp4
  · intro a b cc e hab hbc hce
    have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : a ≠ e := fun h => by subst h; omega
      have h4 : b ≠ cc := fun h => by subst h; omega
      have h5 : b ≠ e := fun h => by subst h; omega
      have h6 : cc ≠ e := fun h => by subst h; omega
      simp [h1, h2, h3, h4, h5, h6]
    have htri := beq_iff_eq.mp (allTriplesBound_sound hDeg4 hab hbc cc.isLt)
    have hbit0 := congrArg (fun n => if n.testBit (e.val - (cc.val + 1)) then (1 : ZMod 2) else 0) htri
    rw [Nat.testBit_shiftRight, show cc.val + 1 + (e.val - (cc.val + 1)) = e.val by omega,
        Nat.zero_testBit, Nat.testBit_xor, ite_z2_xor] at hbit0
    simp only [Bool.false_eq_true, ↓reduceIte] at hbit0
    have hqt0 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (certQTilde c qtc) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (certQTilde_mem_polySubspace c qtc)
    have hsum0 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
        (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (Ms[j.val]'(by rw [hmLen]; exact j.isLt)))) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (Submodule.sum_mem _ fun j _ =>
        polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c (1 <<< j.val)) (linForm_mem_polySubspace_one _) (by omega : 2 + 1 ≤ 3))
    simp only [map_add, hqt0, hsum0, add_zero, anfCoeffAt_certQTilde_mul_deg4 c r1p r2p hab hbc hce]
    cases ha1 : (a1 != 0)
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero, Nat.zero_testBit] at hbit0 ⊢
      exact hbit0
    · simp only [ha1, ↓reduceIte] at hbit0 ⊢
      rw [anfCoeffAt_certQTilde_mul_deg4 c a1 a2 hab hbc hce]; exact hbit0
  · intro a b cc hab hbc
    have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : b ≠ cc := fun h => by subst h; omega
      simp [h1, h2, h3]
    have hpair := beq_iff_eq.mp (allPairsBound_sound hDeg3 hab b.isLt)
    have hbit0 := congrArg (fun n => if n.testBit (cc.val - (b.val + 1)) then (1 : ZMod 2) else 0) hpair
    rw [Nat.testBit_shiftRight, show b.val + 1 + (cc.val - (b.val + 1)) = cc.val by omega,
        Nat.zero_testBit, foldl_mPairs_row3QL_z2 c Ms hmLen _ hab hbc, Nat.testBit_xor, ite_z2_xor] at hbit0
    simp only [Bool.false_eq_true, ↓reduceIte] at hbit0
    have hqt0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (certQTilde c qtc) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (certQTilde_mem_polySubspace c qtc)
    simp only [map_add, map_sum, hqt0, add_zero, anfCoeffAt_certQTilde_mul_deg3 c r1p r2p hab hbc]
    cases ha1 : (a1 != 0)
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero, Nat.zero_testBit] at hbit0 ⊢
      exact hbit0
    · simp only [ha1, ↓reduceIte] at hbit0 ⊢
      rw [anfCoeffAt_certQTilde_mul_deg3 c a1 a2 hab hbc]; exact hbit0
  · intro a b hab
    have hd2_0 := beq_iff_eq.mp hDeg2
    have hbit0 := congrArg (fun n => if matBit n a.val b.val then (1 : ZMod 2) else 0) hd2_0
    rw [foldl_mPairs_d2_z2 c hd hqAlt hdiagsLt Ms hmLen hmLt _ hab] at hbit0
    simp only [matBit, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, ite_z2_xor] at hbit0
    have halt_qt : altMat (certQTilde c qtc) a b =
        if (xorList (certQtP c) qtc 0).testBit ((a.val <<< 4) + b.val) then 1 else 0 := by
      unfold certQTilde
      rw [altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
          altMat_quadFunOfAlt (isAltMat_xorList hqtAlt qtc)]; rfl
    rw [altMat_add, altMat_add, altMat_add, altMat_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply, altMat_certQTilde_mul c hd hqtAlt hdiagsLt r1p r2p hab,
      halt_qt, matBit, Nat.testBit_xor, ite_z2_xor]
    cases ha1 : (a1 != 0)
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, altMat_eq_zero_of_affine (Submodule.zero_mem _),
        Matrix.zero_apply, add_zero, Nat.zero_testBit] at hbit0 ⊢
      exact hbit0
    · simp only [ha1, ↓reduceIte] at hbit0 ⊢
      rw [altMat_certQTilde_mul c hd hqtAlt hdiagsLt a1 a2 hab]
      simp only [matBit, Nat.testBit_xor, ite_z2_xor] at hbit0 ⊢
      exact hbit0

theorem deg4RowBitmask_xor_right (S1 S2 a b cc e : Nat) (bP : List Nat) :
    deg4RowBitmask (S1 ^^^ S2) a b cc e bP 1 0 =
    deg4RowBitmask S1 a b cc e bP 1 0 ^^^ deg4RowBitmask S2 a b cc e bP 1 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, deg4RowBitmask_zero_testBit, deg4RowBitmask_zero_testBit,
      deg4RowBitmask_zero_testBit, deg4Packed_xor_right]
  cases decide (k < bP.length) <;> simp

theorem deg4RowBitmask_zero_right (a b cc e : Nat) (bP : List Nat) :
    deg4RowBitmask 0 a b cc e bP 1 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [deg4RowBitmask_zero_testBit, deg4Packed_comm, deg4Packed_zero_left]
  simp

theorem deg4RowBitmask_xorList (a b cc e : Nat) (bP : List Nat) :
    ∀ (xs : List Nat) (iz : Nat),
      xorList (xs.map (fun Ss => deg4RowBitmask Ss a b cc e bP 1 0)) iz 0 =
      deg4RowBitmask (xorList xs iz 0) a b cc e bP 1 0
  | [], iz => by simp [xorList, deg4RowBitmask_zero_right]
  | S :: rest, iz => by
      by_cases h0 : iz = 0
      · subst h0; simp [xorList, deg4RowBitmask_zero_right]
      · conv_lhs => rw [List.map_cons]; unfold xorList
        conv_rhs => arg 1; unfold xorList
        simp only [beq_iff_eq, h0, ↓reduceIte]
        by_cases h1 : (iz &&& 1) = 1
        · simp only [h1, ↓reduceIte, Nat.zero_xor]
          rw [xorList_acc, xorList_acc rest (iz >>> 1) S, deg4RowBitmask_xor_right,
              deg4RowBitmask_xorList a b cc e bP rest (iz >>> 1)]
        · simp only [h1, ↓reduceIte]
          exact deg4RowBitmask_xorList a b cc e bP rest (iz >>> 1)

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

theorem cert_inj (c : Tier1Cert) (_hr1_pos : 0 < c.r1) (hbLen : c.basisS.length = c.r1)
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
    ext i j; simp [z2_add_self]
  exact nat_xor_eq_zero_iff.mp (hinj (m₁ ^^^ m₂) (Nat.xor_lt_two_pow hm₁ hm₂) h0)

private theorem cert_altMat_of_rep (c : Tier1Cert)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    {f a : F2Fun c.d} {m : ℕ} (ha : a ∈ affineSubspace c.d)
    (hf : f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a) :
    altMat f = natToAltMat c.d (xorList c.basisS m 0) := by
  rw [hf, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m)]

theorem cert_rk2Closure_eq_qstar (c : Tier1Cert) (hd : c.d ≤ 16)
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

private theorem cert_case1_sealed (c : Tier1Cert) (_hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hokCase1 : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let limD := 1 <<< c.d; let maskD := limD - 1
      let allOnes := (1 <<< limR1) - 1; let bitTTs := (List.range c.r1).map (bitTT c.r1)
      let rk2Masks := c.rk2Basis.map (·.1); let qstarTT := spanTT rk2Masks
      let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
      match c.case1 with
      | .univ lam =>
          0 < lam && lam < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam &&& b) false) &&
          ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
      | .ch1 lam0 rk4Out ch1Planes =>
          let rk4TT := rk4Out.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
          let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
          let lookupSm (m : Nat) : Nat :=
            match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
          let wedgeBST := NatBST.ofList (ch1Planes.map fun (u, v, _, _) => wedgePacked c.d u v)
          let okRk4 := rk4Out.all fun (m, b4, colMasks) =>
            let Sm := lookupSm m
            m < limR1 && b4.length == 4 && b4.all (· < limD) && colMasks.length == c.d &&
            ((List.range c.d).zip colMasks).all (fun (j, cm) => ((Sm >>> (j <<< 4)) &&& maskD) == xorList b4 cm 0) &&
            let sp := (spanList b4 [0]).tail!
            sp.all fun x => sp.all fun y =>
              !(x < y && y < (x ^^^ y)) || wedgeBST.mem (wedgePacked c.d x y)
          let okPlanes := ch1Planes.all fun (u, v, lamp, kl) =>
            let Sg := wedgePacked c.d u v
            u < limD && v < limD && 0 < lamp && lamp < limR1 &&
            rk2Masks.all (fun b => !parityNat c.r1 (lamp &&& b) false) &&
            rk4Out.all fun (m, _, _) =>
              !parityNat c.r1 (lamp &&& m) false ||
              kl.any fun (m', q) => m' == m && quadValid c.d q && pf4Packed (lookupSm m ^^^ Sg) q
          0 < lam0 && lam0 < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam0 &&& b) false) &&
          ((covM6 ||| qstarTT ||| rk4TT) == allOnes) && okRk4 && okPlanes) = true)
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
  | ch1 lam0 rk4Out ch1Planes =>
      rw [hc1] at hokCase1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokCase1
      rcases hokCase1 with ⟨⟨⟨⟨⟨hl0p, hl0lt⟩, hl0perp⟩, hcov⟩, hokRk4⟩, hokPlanes⟩
      let uN := vecToNat u_g; let vN := vecToNat v_g
      have huN_lt : uN < 2 ^ c.d := vecToNat_lt u_g
      have hvN_lt : vN < 2 ^ c.d := vecToNat_lt v_g
      let Sg := wedgePacked c.d uN vN
      have halt_g_Sg : altMat g = natToAltMat c.d Sg := by
        rw [halt_g, natToAltMat_wedgePacked hd huN_lt hvN_lt, natToVec_vecToNat, natToVec_vecToNat]
      let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
      let lookupSm (m : Nat) : Nat :=
        match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
      have hlookup : ∀ (m : Nat) (b4 cm : List Nat), (m, b4, cm) ∈ rk4Out → lookupSm m = xorList c.basisS m 0 := by
        intro m b4 cm hmem
        have hex : ∃ p ∈ rk4Packed, (p.1 == m) = true :=
          ⟨(m, xorList c.basisS m 0), List.mem_map.mpr ⟨(m, b4, cm), hmem, rfl⟩, by simp⟩
        unfold lookupSm
        match hfn : rk4Packed.find? (fun p => p.1 == m) with
        | none =>
            rcases hex with ⟨p, hp, hpb⟩
            exact absurd (List.find?_eq_none.mp hfn p hp) (by simp [hpb])
        | some p =>
            have hpm := List.mem_of_find?_eq_some hfn
            have hp1_b := List.find?_some hfn
            have hp1 : p.1 = m := beq_iff_eq.mp hp1_b
            rcases List.mem_map.mp hpm with ⟨e, _, he_eq⟩
            simp only [hfn]
            rw [← he_eq] at hp1 ⊢
            exact congrArg (fun x => xorList c.basisS x 0) hp1
      by_cases hmatch : ∃ e ∈ ch1Planes, wedgePacked c.d e.1 e.2.1 = Sg
      · rcases hmatch with ⟨⟨u0, v0, lamp, kl⟩, he_mem, hSg_eq⟩
        have hokP := List.all_eq_true.mp hokPlanes _ he_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hokP
        rcases hokP with ⟨⟨⟨⟨⟨_, _⟩, hlpp⟩, hlplt⟩, hlpperp⟩, hklAll⟩
        refine hbuild_W lamp hlpp hlplt hlpperp fun f a' b' m hm hfA ha' hb' hf_eq halt => ?_
        by_contra hpar_t
        have hpar : parityNat c.r1 (lamp &&& m) false = true := Bool.eq_true_of_not_eq_false hpar_t
        have hrk4 : HasAltRankLe 4 (altMat f) := by
          rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
        have h6f := hcovM6_false hm halt hrk4
        have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
          by_contra hqt
          have hq := Bool.eq_true_of_not_eq_false hqt
          rw [spanTT_testBit] at hq
          rcases hq with ⟨idx, _, rfl⟩
          have hz : (if parityNat c.r1 (lamp &&& xorList (c.rk2Basis.map (·.1)) idx 0) false then (1 : ZMod 2) else 0) = 0 := by
            rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
            have hok := List.all_eq_true.mp hlpperp _ (List.getElem_mem j.isLt)
            simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
          rw [hpar] at hz; exact absurd hz (by decide)
        have hbit := congrArg (fun n => n.testBit m) hcov
        rw [Nat.testBit_or, Nat.testBit_or, h6f, hqsf, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_sub_one, decide_eq_true hm, foldl_or_testBit] at hbit
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
        rcases hbit with ⟨⟨m1, b4, cm⟩, hm1_mem, htb⟩
        have hm1_eq : m1 = m := by
          simp only [Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
        subst m1
        have hkl := List.all_eq_true.mp hklAll (m, b4, cm) hm1_mem
        simp only [hpar, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hkl
        rcases hkl with ⟨⟨m', q⟩, _, ⟨hm'_eq, hqval⟩, hpf4⟩
        have hSm := hlookup m b4 cm hm1_mem
        have hmat_eq : natToAltMat c.d (lookupSm m ^^^ wedgePacked c.d u0 v0) = altMat (a' * b') := by
          rw [hSm, hSg_eq, natToAltMat_xor, ← halt, ← halt_g_Sg, hf_eq, altMat_add, add_assoc]
          ext i j; simp [z2_add_self]
        have hpf_z2 := pf4Packed_z2 (S := lookupSm m ^^^ wedgePacked c.d u0 v0) hqval
        rw [hpf4, hmat_eq] at hpf_z2; simp only [↓reduceIte] at hpf_z2
        have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat (a' * b'))
          (by rw [← hpf_z2]; decide)
        have h2 := hasAltRankLe_aff_mul_aff ha' hb'
        unfold HasAltRankLe at h2; omega
      · refine hbuild_W lam0 hl0p hl0lt hl0perp fun f a' b' m hm hfA ha' hb' hf_eq halt => ?_
        by_contra hpar_t
        have hpar : parityNat c.r1 (lam0 &&& m) false = true := Bool.eq_true_of_not_eq_false hpar_t
        have hrk4 : HasAltRankLe 4 (altMat f) := by
          rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
        have h6f := hcovM6_false hm halt hrk4
        have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
          by_contra hqt
          have hq := Bool.eq_true_of_not_eq_false hqt
          rw [spanTT_testBit] at hq
          rcases hq with ⟨idx, _, rfl⟩
          have hz : (if parityNat c.r1 (lam0 &&& xorList (c.rk2Basis.map (·.1)) idx 0) false then (1 : ZMod 2) else 0) = 0 := by
            rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
            have hok := List.all_eq_true.mp hl0perp _ (List.getElem_mem j.isLt)
            simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
          rw [hpar] at hz; exact absurd hz (by decide)
        have hbit := congrArg (fun n => n.testBit m) hcov
        rw [Nat.testBit_or, Nat.testBit_or, h6f, hqsf, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_sub_one, decide_eq_true hm, foldl_or_testBit] at hbit
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
        rcases hbit with ⟨⟨m1, b4, cm⟩, hm1_mem, htb⟩
        have hm1_eq : m1 = m := by
          simp only [Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
        subst m1
        have h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat f)) := by
          have hb4 := congrArg (fun n => n.testBit m) hm4Cov
          have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
          rw [Nat.testBit_or, hqsf, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hb4
          simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hb4
          rcases hb4 with ⟨q, hq_mem, hq_bit⟩
          have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm
          rw [hq_bit, ← halt] at hpf; simp only [↓reduceIte] at hpf
          exact four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat f) (by rw [← hpf]; decide)
        obtain ⟨ca', wa', rfl⟩ := affineSubspace_eq_const_add_linForm ha'
        obtain ⟨cb', wb', rfl⟩ := affineSubspace_eq_const_add_linForm hb'
        have halt_ab : altMat ((constFun ca' + linForm wa') * (constFun cb' + linForm wb')) = wedgeMat wa' wb' := by
          have hexp : (constFun ca' + linForm wa') * (constFun cb' + linForm wb') =
              linForm wa' * linForm wb' + (constFun (ca' * cb') + ca' • linForm wb' + cb' • linForm wa') := by
            funext x; simp [constFun]; ring
          rw [hexp, altMat_add, altMat_linForm_mul_linForm,
              altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
                (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))),
              add_zero]
        have halt_f_sum : altMat f = wedgeMat u_g v_g + wedgeMat wa' wb' := by
          rw [hf_eq, altMat_add, halt_ab, halt_g, add_comm]
        obtain ⟨hu_ne0, hu_col, hv_col⟩ := mem_colSpace_of_eq_sum_two_wedges halt_f_sum h4
        have hv_ne0 : v_g ≠ 0 := fun hv0 => hgA (by
          rw [show u * v = (constFun ca + linForm u_g) * (constFun cb + linForm v_g) from hg_eq, hv0, linForm_zero, add_zero]
          exact Submodule.mem_sup_left (by
            have : (constFun ca + linForm u_g) * constFun cb = constFun (ca * cb) + cb • linForm u_g := by
              funext x; simp [constFun]; ring
            rw [this]; exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))))
        have huv_ne : u_g ≠ v_g := fun huv => hgA (by
          have h0 : altMat g = 0 := by rw [halt_g, huv, wedgeMat_self]
          obtain ⟨a_aff, ha_aff, hrep⟩ := eq_quadFunOfAlt_add_affine hgP2
          rw [hrep, h0, quadFunOfAlt_zero, zero_add]; exact Submodule.mem_sup_left ha_aff)
        have hok4 := List.all_eq_true.mp hokRk4 (m, b4, cm) hm1_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok4
        rcases hok4 with ⟨⟨⟨⟨⟨_, _⟩, hb4_lt⟩, hcm_len⟩, hcols⟩, hsp_bst⟩
        have hb4_lt' : ∀ b ∈ b4, b < 2 ^ c.d := fun b hb => by
          have := List.all_eq_true.mp hb4_lt b hb; simpa [Nat.shiftLeft_eq] using this
        have hcol_le : colSpace (altMat f) ≤
            Submodule.span (ZMod 2) (Set.range fun j : Fin b4.length => natToVec c.d (b4[j.val]'j.isLt)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          have hpair_cm : (j.val, cm[j.val]'(by omega)) ∈ (List.range c.d).zip cm :=
            List.mem_iff_getElem.mpr ⟨j.val, by simp [hcm_len, j.isLt], by simp⟩
          have hcol_eq : ((lookupSm m >>> (j.val <<< 4)) &&& ((1 <<< c.d) - 1)) = xorList b4 (cm[j.val]'(by omega)) 0 := by
            have := beq_iff_eq.mp (List.all_eq_true.mp hcols _ hpair_cm)
            simpa [lookupSm, rk4Packed, Nat.shiftLeft_eq] using this
          have hcol_vec : (fun i : Fin c.d => altMat f i j) =
              natToVec c.d (xorList b4 (cm[j.val]'(by omega)) 0) := by
            funext i
            rw [← hcol_eq, (altMat_isAltMat f).2 i j, halt, ← hlookup m b4 cm hm1_mem]
            simp only [natToAltMat, Matrix.of_apply, natToVec, matBit, Nat.testBit_and,
              Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
              i.isLt, decide_true, Bool.and_true]
          dsimp only; rw [SetLike.mem_coe, hcol_vec, natToVec_xorList]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have huN_pos : 0 < uN := by
          by_contra h0; apply hu_ne0
          rw [← natToVec_vecToNat u_g, show vecToNat u_g = 0 by omega, natToVec_zero]
        have hvN_pos : 0 < vN := by
          by_contra h0; apply hv_ne0
          rw [← natToVec_vecToNat v_g, show vecToNat v_g = 0 by omega, natToVec_zero]
        have huvN_ne : uN ≠ vN := fun h => huv_ne (by
          rw [← natToVec_vecToNat u_g, ← natToVec_vecToNat v_g]; exact congrArg (natToVec c.d) h)
        obtain ⟨x, y, hx_in, hy_in, hxpos, hxy, hyxor⟩ := triple_min_two huN_pos hvN_pos huvN_ne
        have hmem_sp : ∀ w, (w = uN ∨ w = vN ∨ w = uN ^^^ vN) → 0 < w → w ∈ (spanList b4 [0]).tail! := by
          intro w hw hwpos
          apply mem_tail_of_mem_spanList_ne_zero _ (by omega)
          rcases hw with rfl | rfl | rfl
          · exact mem_spanList_of_mem_span hb4_lt' (hcol_le hu_col)
          · exact mem_spanList_of_mem_span hb4_lt' (hcol_le hv_col)
          · have hvec : vecToNat (u_g + v_g) = uN ^^^ vN := by
              apply natToVec_inj (vecToNat_lt _) (Nat.xor_lt_two_pow huN_lt hvN_lt)
              rw [natToVec_vecToNat, natToVec_xor, natToVec_vecToNat, natToVec_vecToNat]
            rw [← hvec]
            exact mem_spanList_of_mem_span hb4_lt' (Submodule.add_mem _ (hcol_le hu_col) (hcol_le hv_col))
        have hx_sp := hmem_sp x hx_in hxpos
        have hy_sp := hmem_sp y hy_in (by omega)
        have hbst := List.all_eq_true.mp (List.all_eq_true.mp hsp_bst x hx_sp) y hy_sp
        simp only [hxy, hyxor, decide_true] at hbst
        have hmem_map := NatBST.mem_ofList hbst
        have hxy_lt : x < 2 ^ c.d ∧ y < 2 ^ c.d := by
          constructor
          · rcases hx_in with rfl | rfl | rfl <;> [exact huN_lt; exact hvN_lt; exact Nat.xor_lt_two_pow huN_lt hvN_lt]
          · rcases hy_in with rfl | rfl | rfl <;> [exact huN_lt; exact hvN_lt; exact Nat.xor_lt_two_pow huN_lt hvN_lt]
        have hwm_eq : wedgeMat (natToVec c.d x) (natToVec c.d y) = wedgeMat (natToVec c.d uN) (natToVec c.d vN) := by
          have hxy_ne : x ≠ y := by omega
          rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
          · exact absurd rfl hxy_ne
          · rfl
          · rw [natToVec_xor, wedgeMat_add_right, wedgeMat_self, zero_add]
          · exact wedgeMat_symm _ _
          · exact absurd rfl hxy_ne
          · rw [natToVec_xor, wedgeMat_add_right, wedgeMat_self, add_zero, wedgeMat_symm]
          · rw [natToVec_xor, wedgeMat_add_left, wedgeMat_self, zero_add, wedgeMat_symm]
          · rw [natToVec_xor, wedgeMat_add_left, wedgeMat_self, add_zero]
          · exact absurd rfl hxy_ne
        have hwp_eq : wedgePacked c.d x y = Sg :=
          wedgePacked_eq_of_wedgeMat_eq hd hxy_lt.1 hxy_lt.2 huN_lt hvN_lt hwm_eq
        rw [hwp_eq, List.mem_map] at hmem_map
        rcases hmem_map with ⟨e, he_mem, he_eq⟩
        exact hmatch ⟨e, he_mem, he_eq⟩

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
    · rw [hy, add_zero, mul_one, z2_add_self, mul_zero]
    · rw [hy, z2_add_self, zero_mul, add_zero, mul_zero]
    · rw [hy, mul_one, one_mul] at hp
      have hfx : f p + x₀ p = 0 := by
        calc f p + x₀ p = f p + x₀ p + (g p + g p) := by rw [z2_add_self, add_zero]
          _ = (f p + g p) + (x₀ p + g p) := by ring
          _ = (x₀ p + g p) + (x₀ p + g p) := by rw [← hp]
          _ = 0 := z2_add_self _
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
    · have hy0 : y₀ = 0 := by simpa [z, z2_add_self] using hz0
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
          rw [z2_add_self, add_zero]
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

theorem bool_guard_not_false {b c : Bool} (h : (if (!b) = true then false else c) = true) :
    b = true ∧ c = true := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

theorem bool_guard_bne_false {a b : Nat} {c : Bool} (h : (if (a != b) = true then false else c) = true) :
    a = b ∧ c = true := by
  by_cases hab : a = b
  · subst hab; exact ⟨rfl, by simpa using h⟩
  · have hne : (a != b) = true := bne_iff_ne.mpr hab
    simp [hne] at h

/-- **Master Pure-Kernel Tier-1 Certificate Soundness Theorem:**
If `checkTier1Cert c = true`, then `certAmbientSubspace c` is 1-slack sealed (`OneSlackSealed`). -/
theorem oneSlackSealed_of_tier1Cert (c : Tier1Cert) (hchk : checkTier1Cert c = true) :
    OneSlackSealed (certAmbientSubspace c) := by
  unfold checkTier1Cert at hchk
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
  rcases hdims with ⟨⟨⟨⟨hd_pos, hd12⟩, hr1_pos⟩, _⟩, hbLen⟩
  have hd16 : c.d ≤ 16 := by omega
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


end MulMCFiniteLadder.Mul6.Core
