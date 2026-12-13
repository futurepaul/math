module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section

namespace ApspSethTropical

open scoped BigOperators Classical

/-! ## Section 1 — Exact `n³` Tropical `(min, +)` & Monotone Arithmetic `(+, ×)` Circuit Lower Bounds, Monotone Boolean Bounds, & Strassen's `7`-Mul (`7^k < 8^k`) Ring-Negation Separation -/

section Section1MonotoneTropicalAndStrassen

/-! ### Common Support-Algebra & Graph-Connectivity Helpers (for Exact `n³` and `n²(n-1)` Bounds) -/

/-- Variable index space for two `n × n` matrices `A` and `B`: `Sum.inl (i, j)` is `A_{ij}`
and `Sum.inr (j, k)` is `B_{jk}`. -/
abbrev MatVar (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Exponent vector (nonnegative integer multiplicities on the `2 n²` matrix variables). -/
abbrev ExpVec (n : ℕ) : Type := MatVar n → ℕ

/-- Unit basis vector for variable `v : MatVar n`. -/
def unitExp {n : ℕ} (v : MatVar n) : ExpVec n :=
  fun w => if w = v then 1 else 0

/-- Target exponent vector `e_{A_{ij}} + e_{B_{jk}}` for the `(i, j, k)` matrix product term. -/
def prodExp {n : ℕ} (i j k : Fin n) : ExpVec n :=
  unitExp (Sum.inl (i, j)) + unitExp (Sum.inr (j, k))

/-- Total degree `∑_v u(v)` of an exponent vector `u : ExpVec n`. -/
def expDeg {n : ℕ} (u : ExpVec n) : ℕ :=
  ∑ v : MatVar n, u v

lemma expDeg_zero {n : ℕ} : expDeg (0 : ExpVec n) = 0 := by
  simp [expDeg]

lemma expDeg_add {n : ℕ} (u v : ExpVec n) : expDeg (u + v) = expDeg u + expDeg v := by
  simp [expDeg, Finset.sum_add_distrib]

lemma expDeg_eq_zero_iff {n : ℕ} (u : ExpVec n) : expDeg u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext v
    have hv : u v = 0 := by
      have hle : u v ≤ ∑ w : MatVar n, u w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      dsimp only [expDeg] at h
      omega
    exact hv
  · rintro rfl
    exact expDeg_zero

lemma expDeg_unitExp {n : ℕ} (v : MatVar n) : expDeg (unitExp v) = 1 := by
  simp [expDeg, unitExp]

lemma expDeg_prodExp {n : ℕ} (i j k : Fin n) : expDeg (prodExp i j k) = 2 := by
  rw [prodExp, expDeg_add, expDeg_unitExp, expDeg_unitExp]

lemma unitExp_apply_self {n : ℕ} (v : MatVar n) : unitExp v v = 1 := by
  simp [unitExp]

lemma unitExp_apply_ne {n : ℕ} {v w : MatVar n} (h : w ≠ v) : unitExp v w = 0 := by
  simp [unitExp, h]

lemma prodExp_apply_inl {n : ℕ} (i j k i' j' : Fin n) :
    prodExp i j k (Sum.inl (i', j')) = if (i', j') = (i, j) then 1 else 0 := by
  simp [prodExp, unitExp]

lemma prodExp_apply_inr {n : ℕ} (i j k j' k' : Fin n) :
    prodExp i j k (Sum.inr (j', k')) = if (j', k') = (j, k) then 1 else 0 := by
  simp [prodExp, unitExp]

lemma prodExp_injective {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (h : prodExp i₁ j₁ k₁ = prodExp i₂ j₂ k₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have h1 := congrFun h (Sum.inl (i₁, j₁))
  have h2 := congrFun h (Sum.inr (j₁, k₁))
  rw [prodExp_apply_inl, prodExp_apply_inl] at h1
  rw [prodExp_apply_inr, prodExp_apply_inr] at h2
  simp only [↓reduceIte] at h1 h2
  have ha : (i₁, j₁) = (i₂, j₂) := by
    by_contra hne
    simp [hne] at h1
  have hb : (j₁, k₁) = (j₂, k₂) := by
    by_contra hne
    simp [hne] at h2
  exact ⟨congrArg Prod.fst ha, congrArg Prod.snd ha, congrArg Prod.snd hb⟩

/-- Target exponent-vector set `T_{ik} = {e_{A_{ij}} + e_{B_{jk}} : j ∈ Fin n}` for entry `(i, k)`. -/
def targetExpSet {n : ℕ} (i k : Fin n) : Finset (ExpVec n) :=
  Finset.univ.image (fun j : Fin n => prodExp i j k)

lemma mem_targetExpSet_iff {n : ℕ} {i k : Fin n} {u : ExpVec n} :
    u ∈ targetExpSet i k ↔ ∃ j : Fin n, u = prodExp i j k := by
  simp [targetExpSet, eq_comm]

lemma targetExpSet_disjoint {n : ℕ} {i₁ k₁ i₂ k₂ : Fin n} (h : (i₁, k₁) ≠ (i₂, k₂)) :
    Disjoint (targetExpSet i₁ k₁) (targetExpSet i₂ k₂) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases mem_targetExpSet_iff.mp hu1 with ⟨j₁, rfl⟩
  rcases mem_targetExpSet_iff.mp hu2 with ⟨j₂, heq⟩
  obtain ⟨hi, _, hk⟩ := prodExp_injective heq
  exact h (Prod.ext hi hk)

/-- Any degree-1 exponent vector equals `unitExp v` for a unique `v`. -/
lemma eq_unitExp_of_expDeg_one {n : ℕ} {u : ExpVec n} (h : expDeg u = 1) :
    ∃ v : MatVar n, u = unitExp v := by
  have hex : ∃ v : MatVar n, 0 < u v := by
    by_contra hall
    push Not at hall
    have hz : u = 0 := by
      funext v
      exact Nat.eq_zero_of_le_zero (hall v)
    rw [hz, expDeg_zero] at h
    exact absurd h (by omega)
  rcases hex with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  funext w
  by_cases hw : w = v
  · subst hw
    have hle : u w ≤ expDeg u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    rw [unitExp_apply_self]
    omega
  · rw [unitExp_apply_ne hw]
    have hsum : u v + u w ≤ expDeg u := by
      have hsub : ({v, w} : Finset (MatVar n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ x ∈ ({v, w} : Finset (MatVar n)), u x ≤ ∑ x : MatVar n, u x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hw)] at hle
      exact hle
    omega

/-- Key structural lemma: if two nonempty exponent-vector sets `S, T` satisfy `S + T ⊆ T_{ik}`
and neither is `{0}`, then BOTH `S` and `T` are singletons (so `S + T` is a singleton `{prodExp i j k}`). -/
lemma sum_subset_targetExpSet_singleton {n : ℕ} {i k : Fin n}
    {S T : Finset (ExpVec n)}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hS0 : S ≠ {0}) (hT0 : T ≠ {0})
    (hsub : ∀ u ∈ S, ∀ v ∈ T, u + v ∈ targetExpSet i k) :
    ∃ j : Fin n, ∀ u ∈ S, ∀ v ∈ T, u + v = prodExp i j k := by
  -- First show neither S nor T contains 0
  have h0S : (0 : ExpVec n) ∉ S := by
    intro h0
    have hne : ∃ u ∈ S, u ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hS0
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨fun hu => hall u hu, fun hu => hu ▸ h0⟩
    rcases hne with ⟨u, huS, hu0⟩
    rcases hT with ⟨v, hvT⟩
    have hv2 : expDeg v = 2 := by
      have hm := hsub 0 h0 v hvT
      rw [zero_add] at hm
      rcases mem_targetExpSet_iff.mp hm with ⟨j, rfl⟩
      exact expDeg_prodExp i j k
    have huv2 : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u huS v hvT) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add, hv2] at huv2
    have hu_deg0 : expDeg u = 0 := by omega
    exact hu0 ((expDeg_eq_zero_iff u).mp hu_deg0)
  have h0T : (0 : ExpVec n) ∉ T := by
    intro h0
    have hne : ∃ v ∈ T, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hT0
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨fun hv => hall v hv, fun hv => hv ▸ h0⟩
    rcases hne with ⟨v, hvT, hv0⟩
    rcases hS with ⟨u, huS⟩
    have hu2 : expDeg u = 2 := by
      have hm := hsub u huS 0 h0
      rw [add_zero] at hm
      rcases mem_targetExpSet_iff.mp hm with ⟨j, rfl⟩
      exact expDeg_prodExp i j k
    have huv2 : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u huS v hvT) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add, hu2] at huv2
    have hv_deg0 : expDeg v = 0 := by omega
    exact hv0 ((expDeg_eq_zero_iff v).mp hv_deg0)
  -- Therefore every u ∈ S and every v ∈ T has degree 1
  have hdegS : ∀ u ∈ S, expDeg u = 1 := by
    intro u hu
    rcases hT with ⟨v, hv⟩
    have hu0 : expDeg u ≠ 0 := fun h => h0S ((expDeg_eq_zero_iff u).mp h ▸ hu)
    have hv0 : expDeg v ≠ 0 := fun h => h0T ((expDeg_eq_zero_iff v).mp h ▸ hv)
    have huv : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u hu v hv) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add] at huv
    omega
  have hdegT : ∀ v ∈ T, expDeg v = 1 := by
    intro v hv
    rcases hS with ⟨u, hu⟩
    have hu0 : expDeg u ≠ 0 := fun h => h0S ((expDeg_eq_zero_iff u).mp h ▸ hu)
    have hv0 : expDeg v ≠ 0 := fun h => h0T ((expDeg_eq_zero_iff v).mp h ▸ hv)
    have huv : expDeg (u + v) = 2 := by
      rcases mem_targetExpSet_iff.mp (hsub u hu v hv) with ⟨j, heq⟩
      rw [heq, expDeg_prodExp]
    rw [expDeg_add] at huv
    omega
  -- Pick one base pair (u₀, v₀) ∈ S × T
  rcases hS with ⟨u₀, hu₀⟩
  rcases hT with ⟨v₀, hv₀⟩
  rcases mem_targetExpSet_iff.mp (hsub u₀ hu₀ v₀ hv₀) with ⟨j₀, hj₀⟩
  refine ⟨j₀, ?_⟩
  rcases eq_unitExp_of_expDeg_one (hdegS u₀ hu₀) with ⟨x₀, rfl⟩
  rcases eq_unitExp_of_expDeg_one (hdegT v₀ hv₀) with ⟨y₀, rfl⟩
  -- Identify {x₀, y₀} = {Sum.inl (i, j₀), Sum.inr (j₀, k)}
  have hxy : (x₀ = Sum.inl (i, j₀) ∧ y₀ = Sum.inr (j₀, k)) ∨
      (x₀ = Sum.inr (j₀, k) ∧ y₀ = Sum.inl (i, j₀)) := by
    have ha := congrFun hj₀ (Sum.inl (i, j₀))
    have hb := congrFun hj₀ (Sum.inr (j₀, k))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inl, prodExp_apply_inr, ↓reduceIte] at ha hb
    by_cases hx1 : Sum.inl (i, j₀) = x₀
    · left
      refine ⟨hx1.symm, ?_⟩
      by_contra hny
      have hne1 : Sum.inr (j₀, k) ≠ x₀ := by
        rw [← hx1]; exact Sum.inr_ne_inl
      have hne2 : Sum.inr (j₀, k) ≠ y₀ := fun h => hny h.symm
      simp [hne1, hne2] at hb
    · right
      have hy1 : Sum.inl (i, j₀) = y₀ := by
        by_contra hny
        simp [hx1, hny] at ha
      refine ⟨?_, hy1.symm⟩
      by_contra hnx
      have hne2 : Sum.inr (j₀, k) ≠ y₀ := by
        rw [← hy1]; exact Sum.inr_ne_inl
      have hne1 : Sum.inr (j₀, k) ≠ x₀ := fun h => hnx h.symm
      simp [hne1, hne2] at hb
  -- Helper: if unitExp a + unitExp b = prodExp i j k, then a uniquely determines j
  have hA_uniq : ∀ (v : ExpVec n), v ∈ T → unitExp (Sum.inl (i, j₀)) + v ∈ targetExpSet i k →
      v = unitExp (Sum.inr (j₀, k)) := by
    intro v hv hmem
    rcases eq_unitExp_of_expDeg_one (hdegT v hv) with ⟨y, rfl⟩
    rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
    have ha := congrFun hj (Sum.inl (i, j₀))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
    have hjj : j = j₀ := by
      by_contra hne
      have hpair : (i, j₀) ≠ (i, j) := fun h => hne (congrArg Prod.snd h).symm
      simp [hpair] at ha
    subst hjj
    have hb := congrFun hj (Sum.inr (j, k))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
    have hy : y = Sum.inr (j, k) := by
      by_contra hne
      have h1 : (Sum.inr (j, k) : MatVar n) ≠ Sum.inl (i, j) := Sum.inr_ne_inl
      have h2 : (Sum.inr (j, k) : MatVar n) ≠ y := fun h => hne h.symm
      simp [h1, h2] at hb
    rw [hy]
  have hB_uniq : ∀ (u : ExpVec n), u ∈ S → u + unitExp (Sum.inr (j₀, k)) ∈ targetExpSet i k →
      u = unitExp (Sum.inl (i, j₀)) := by
    intro u hu hmem
    rcases eq_unitExp_of_expDeg_one (hdegS u hu) with ⟨x, rfl⟩
    rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
    have hb := congrFun hj (Sum.inr (j₀, k))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
    have hjj : j = j₀ := by
      by_contra hne
      have hpair : (j₀, k) ≠ (j, k) := fun h => hne (congrArg Prod.fst h).symm
      simp [hpair] at hb
    subst hjj
    have ha := congrFun hj (Sum.inl (i, j))
    simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
    have hx : x = Sum.inl (i, j) := by
      by_contra hne
      have h1 : (Sum.inl (i, j) : MatVar n) ≠ Sum.inr (j, k) := Sum.inl_ne_inr
      have h2 : (Sum.inl (i, j) : MatVar n) ≠ x := fun h => hne h.symm
      simp [h1, h2] at ha
    rw [hx]
  -- Now prove every u ∈ S equals unitExp x₀ and every v ∈ T equals unitExp y₀
  intro u hu v hv
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu_eq : u = unitExp (Sum.inl (i, j₀)) :=
      hB_uniq u hu (hsub u hu _ hv₀)
    have hv_eq : v = unitExp (Sum.inr (j₀, k)) :=
      hA_uniq v hv (hsub _ hu₀ v hv)
    rw [hu_eq, hv_eq, prodExp]
  · have hu_eq : u = unitExp (Sum.inr (j₀, k)) := by
      have hmem := hsub u hu _ hv₀
      rw [add_comm] at hmem
      rcases eq_unitExp_of_expDeg_one (hdegS u hu) with ⟨x, rfl⟩
      rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
      have ha := congrFun hj (Sum.inl (i, j₀))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
      have hjj : j = j₀ := by
        by_contra hne
        have hpair : (i, j₀) ≠ (i, j) := fun h => hne (congrArg Prod.snd h).symm
        simp [hpair] at ha
      subst hjj
      have hb := congrFun hj (Sum.inr (j, k))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
      have hx : x = Sum.inr (j, k) := by
        by_contra hne
        have h1 : (Sum.inr (j, k) : MatVar n) ≠ Sum.inl (i, j) := Sum.inr_ne_inl
        have h2 : (Sum.inr (j, k) : MatVar n) ≠ x := fun h => hne h.symm
        simp [h1, h2] at hb
      rw [hx]
    have hv_eq : v = unitExp (Sum.inl (i, j₀)) := by
      have hmem := hsub _ hu₀ v hv
      rw [add_comm] at hmem
      rcases eq_unitExp_of_expDeg_one (hdegT v hv) with ⟨y, rfl⟩
      rcases mem_targetExpSet_iff.mp hmem with ⟨j, hj⟩
      have hb := congrFun hj (Sum.inr (j₀, k))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inr, ↓reduceIte] at hb
      have hjj : j = j₀ := by
        by_contra hne
        have hpair : (j₀, k) ≠ (j, k) := fun h => hne (congrArg Prod.fst h).symm
        simp [hpair] at hb
      subst hjj
      have ha := congrFun hj (Sum.inl (i, j))
      simp only [Pi.add_apply, unitExp, prodExp_apply_inl, ↓reduceIte] at ha
      have hy : y = Sum.inl (i, j) := by
        by_contra hne
        have h1 : (Sum.inl (i, j) : MatVar n) ≠ Sum.inr (j, k) := Sum.inl_ne_inr
        have h2 : (Sum.inl (i, j) : MatVar n) ≠ y := fun h => hne h.symm
        simp [h1, h2] at ha
      rw [hy]
    rw [hu_eq, hv_eq, add_comm, prodExp]

/-- Elementary finite-graph connectivity edge-count lower bound (zero heavy graph imports!):
starting from a partition `P` of `Fin n` into `n` singletons, merging at most one pair of classes
per step requires at least `n - 1` merges to put all `n` elements in the same equivalence class. -/
def edgeReach {n : ℕ} (es : List (Fin n × Fin n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun a b => (a, b) ∈ es)

lemma edgeReach_refl {n : ℕ} (es : List (Fin n × Fin n)) (a : Fin n) : edgeReach es a a :=
  Relation.EqvGen.refl a

lemma edgeReach_symm {n : ℕ} (es : List (Fin n × Fin n)) {a b : Fin n}
    (h : edgeReach es a b) : edgeReach es b a :=
  Relation.EqvGen.symm a b h

lemma edgeReach_trans {n : ℕ} (es : List (Fin n × Fin n)) {a b c : Fin n}
    (h1 : edgeReach es a b) (h2 : edgeReach es b c) : edgeReach es a c :=
  Relation.EqvGen.trans a b c h1 h2

lemma edgeReach_mono {n : ℕ} {es₁ es₂ : List (Fin n × Fin n)}
    (hsub : ∀ e ∈ es₁, e ∈ es₂) {a b : Fin n} (h : edgeReach es₁ a b) : edgeReach es₂ a b := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel x y (hsub (x, y) hxy)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2

/-- Equivalence classes of `edgeReach es` as a `Finset (Finset (Fin n))`. -/
noncomputable def reachClasses {n : ℕ} (es : List (Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun a : Fin n => Finset.univ.filter (fun b : Fin n => edgeReach es a b))

lemma reachClasses_nil_card {n : ℕ} : (reachClasses ([] : List (Fin n × Fin n))).card = n := by
  have h1 : ∀ a b : Fin n, edgeReach ([] : List (Fin n × Fin n)) a b ↔ a = b := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel x y hxy => simp at hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact edgeReach_refl [] a
  have h2 : reachClasses ([] : List (Fin n × Fin n)) =
      Finset.univ.image (fun a : Fin n => ({a} : Finset (Fin n))) := by
    ext s
    simp only [reachClasses, Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨a, rfl⟩ <;> refine ⟨a, ?_⟩ <;> ext b <;>
      simp [h1, eq_comm]
  rw [h2, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
    Finset.card_univ, Fintype.card_fin]

lemma edgeReach_cons_iff {n : ℕ} (u v : Fin n) (es : List (Fin n × Fin n)) (a b : Fin n) :
    edgeReach ((u, v) :: es) a b ↔
      edgeReach es a b ∨
      (edgeReach es a u ∧ edgeReach es v b) ∨
      (edgeReach es a v ∧ edgeReach es u b) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      simp only [List.mem_cons, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | hmem
      · right; left; exact ⟨edgeReach_refl es x, edgeReach_refl es y⟩
      · left; exact Relation.EqvGen.rel x y hmem
    | refl x => left; exact edgeReach_refl es x
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact edgeReach_symm es h
      · right; right; exact ⟨edgeReach_symm es h2, edgeReach_symm es h1⟩
      · right; left; exact ⟨edgeReach_symm es h2, edgeReach_symm es h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · left; exact edgeReach_trans es h1 h2
      · right; left; exact ⟨edgeReach_trans es h1 h2a, h2b⟩
      · right; right; exact ⟨edgeReach_trans es h1 h2a, h2b⟩
      · right; left; exact ⟨h1a, edgeReach_trans es h1b h2⟩
      · right; left; exact ⟨h1a, h2b⟩
      · left; exact edgeReach_trans es h1a h2b
      · right; right; exact ⟨h1a, edgeReach_trans es h1b h2⟩
      · left; exact edgeReach_trans es h1a h2b
      · right; right; exact ⟨h1a, h2b⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h
    · exact edgeReach_trans _
        (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h1)
        (edgeReach_trans _ (Relation.EqvGen.rel u v (List.mem_cons_self ..))
          (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h2))
    · exact edgeReach_trans _
        (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h1)
        (edgeReach_trans _ (Relation.EqvGen.symm u v (Relation.EqvGen.rel u v (List.mem_cons_self ..)))
          (edgeReach_mono (fun _ he => List.mem_cons_of_mem _ he) h2))

lemma reachClasses_cons_le {n : ℕ} (u v : Fin n) (es : List (Fin n × Fin n)) :
    (reachClasses es).card ≤ (reachClasses ((u, v) :: es)).card + 1 := by
  let cl (es' : List (Fin n × Fin n)) (a : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun b : Fin n => edgeReach es' a b)
  -- Map each old class `s = cl es a` to its new class `cl ((u,v)::es) a`;
  -- at most the two classes `cl es u` and `cl es v` can collide!
  have hmap : ∀ a b : Fin n, cl ((u, v) :: es) a = cl ((u, v) :: es) b →
      cl es a = cl es b ∨ (cl es a = cl es u ∧ cl es b = cl es v) ∨
      (cl es a = cl es v ∧ cl es b = cl es u) := by
    intro a b hab
    have hmem : b ∈ cl ((u, v) :: es) a := by
      rw [hab]; simp [cl, edgeReach_refl]
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [edgeReach_cons_iff] at hmem
    rcases hmem with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      ext x; simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => edgeReach_trans es (edgeReach_symm es h) hx,
             fun hx => edgeReach_trans es h hx⟩
    · right; left
      constructor <;> (ext x; simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and])
      · exact ⟨fun hx => edgeReach_trans es (edgeReach_symm es h1) hx,
               fun hx => edgeReach_trans es h1 hx⟩
      · exact ⟨fun hx => edgeReach_trans es h2 hx,
               fun hx => edgeReach_trans es (edgeReach_symm es h2) hx⟩
    · right; right
      constructor <;> (ext x; simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and])
      · exact ⟨fun hx => edgeReach_trans es (edgeReach_symm es h1) hx,
               fun hx => edgeReach_trans es h1 hx⟩
      · exact ⟨fun hx => edgeReach_trans es h2 hx,
               fun hx => edgeReach_trans es (edgeReach_symm es h2) hx⟩
  -- Remove `cl es v` from `reachClasses es`: on the remaining classes, sending `cl es a ↦ cl ((u,v)::es) a` is injective
  let S := (reachClasses es).erase (cl es v)
  have hS_card : (reachClasses es).card ≤ S.card + 1 := by
    dsimp only [S]
    by_cases hmem : cl es v ∈ reachClasses es
    · rw [Finset.card_erase_of_mem hmem]
      have hpos : 0 < (reachClasses es).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  -- Define a function f : S → reachClasses ((u, v) :: es) via picking a representative in s
  have hrep : ∀ s ∈ S, ∃ a : Fin n, cl es a = s := by
    intro s hs
    have hmem : s ∈ reachClasses es := Finset.mem_of_mem_erase hs
    simpa [reachClasses, cl] using hmem
  let f (s : Finset (Fin n)) : Finset (Fin n) :=
    if hs : s ∈ S then cl ((u, v) :: es) (Classical.choose (hrep s hs)) else ∅
  have hf_maps : ∀ s ∈ S, f s ∈ reachClasses ((u, v) :: es) := by
    intro s hs
    simp only [f, hs, ↓reduceDIte, reachClasses, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Classical.choose (hrep s hs), rfl⟩
  have hf_inj : Set.InjOn f (S : Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    simp only [Finset.mem_coe] at hs₁ hs₂
    simp only [f, hs₁, hs₂, ↓reduceDIte] at hfeq
    set a := Classical.choose (hrep s₁ hs₁)
    set b := Classical.choose (hrep s₂ hs₂)
    have ha : cl es a = s₁ := Classical.choose_spec (hrep s₁ hs₁)
    have hb : cl es b = s₂ := Classical.choose_spec (hrep s₂ hs₂)
    have hne1 : s₁ ≠ cl es v := Finset.ne_of_mem_erase hs₁
    have hne2 : s₂ ≠ cl es v := Finset.ne_of_mem_erase hs₂
    rcases hmap a b hfeq with h | ⟨_, hbv⟩ | ⟨hav, _⟩
    · rw [← ha, ← hb, h]
    · exact absurd (hb.symm.trans hbv) hne2
    · exact absurd (ha.symm.trans hav) hne1
  have hcard_le : S.card ≤ (reachClasses ((u, v) :: es)).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  omega

lemma reachClasses_card_add_length_ge {n : ℕ} (es : List (Fin n × Fin n)) :
    n ≤ (reachClasses es).card + es.length := by
  induction es with
  | nil =>
    rw [reachClasses_nil_card, List.length_nil, add_zero]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have hstep := reachClasses_cons_le u v rest
    simp only [List.length_cons]
    omega

/-- If every pair of vertices in `Fin n` is connected by `es`, then `n - 1 ≤ es.length`. -/
lemma connected_edge_list_length_ge {n : ℕ} (es : List (Fin n × Fin n))
    (hconn : ∀ a b : Fin n, edgeReach es a b) : n - 1 ≤ es.length := by
  rcases n with _ | m
  · simp
  · have h1 : (reachClasses es).card = 1 := by
      have heq : reachClasses es = {Finset.univ} := by
        ext s
        simp only [reachClasses, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hconn a b
        · rintro rfl
          refine ⟨⟨0, Nat.zero_lt_succ m⟩, ?_⟩
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hconn _ b
      rw [heq, Finset.card_singleton]
    have hge := reachClasses_card_add_length_ge es
    rw [h1] at hge
    omega

/-! ### Section 1A — Exact Unrestricted `n³` Tropical `(min, +)` Circuit Lower Bound (cf. Kerr 1970; Jerrum–Snir 1982, §4.1) -/

/-- Exact min-plus matrix product on finite integer matrices `A, B : Fin n → Fin n → ℤ`
(defined for `n ≥ 1` via `Finset.inf'` on `Finset.univ`). -/
def minPlusMulInt {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i k : Fin n) : ℤ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => A i j + B j k)

lemma minPlusMulInt_le {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i j k : Fin n) :
    minPlusMulInt hn A B i k ≤ A i j + B j k :=
  Finset.inf'_le (f := fun j' : Fin n => A i j' + B j' k) (Finset.mem_univ j)

lemma le_minPlusMulInt_iff {n : ℕ} (hn : 0 < n) (A B : Fin n → Fin n → ℤ) (i k : Fin n) (z : ℤ) :
    z ≤ minPlusMulInt hn A B i k ↔ ∀ j : Fin n, z ≤ A i j + B j k := by
  constructor
  · intro hz j
    exact le_trans hz (minPlusMulInt_le hn A B i j k)
  · intro h
    exact Finset.le_inf' _ _ (fun j _ => h j)

/-- Single gate instruction in a straight-line tropical `(min, +)` DAG of size `m` at index `idx`.
Arbitrary integer constants `const c` and arbitrary unary constant shifts `shift w c` are FREE
(do NOT count toward `addCount` or `minCount`). -/
inductive TropicalGate (n : ℕ) (idx : ℕ) where
  | varA (i j : Fin n)
  | varB (j k : Fin n)
  | const (c : ℤ)
  | shift (w : Fin idx) (c : ℤ)
  | minGate (l r : Fin idx)
  | addGate (l r : Fin idx)

/-- Straight-line tropical `(min, +)` circuit with arbitrary fan-out and arbitrary depth
computing an `n × n` matrix of integer outputs. -/
structure TropicalCircuit (n : ℕ) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, TropicalGate n g.val
  out : Fin n → Fin n → Fin numGates

/-- Evaluate gate `g` of a tropical circuit on finite integer inputs `A, B`. -/
def TropicalCircuit.evalAux {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) : ∀ (g : ℕ), g < C.numGates → ℤ
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => A i j
    | .varB j k => B j k
    | .const c => c
    | .shift w c => C.evalAux A B w.val (Nat.lt_trans w.isLt hg) + c
    | .minGate l r =>
      min (C.evalAux A B l.val (Nat.lt_trans l.isLt hg))
          (C.evalAux A B r.val (Nat.lt_trans r.isLt hg))
    | .addGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) +
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
termination_by g => g

def TropicalCircuit.eval {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) (g : Fin C.numGates) : ℤ :=
  C.evalAux A B g.val g.isLt

def TropicalCircuit.isAddGate {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .addGate _ _ => true
  | _ => false

def TropicalCircuit.isMinGate {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .minGate _ _ => true
  | _ => false

def TropicalCircuit.addCount {n : ℕ} (C : TropicalCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true)).card

def TropicalCircuit.minCount {n : ℕ} (C : TropicalCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true)).card

/-- A tropical circuit computes `MinPlusMM_n` on ALL finite integer matrices `A, B : Fin n → Fin n → ℤ`. -/
def TropicalCircuit.ComputesMinPlusMM {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n) : Prop :=
  ∀ (A B : Fin n → Fin n → ℤ) (i k : Fin n),
    C.eval A B (C.out i k) = minPlusMulInt hn A B i k

/-- Affine linear form `c + ∑_v u(v) * x(v)` over `ℤ`. -/
def evalAff {n : ℕ} (t : ℤ × ExpVec n) (A B : Fin n → Fin n → ℤ) : ℤ :=
  t.1 + ∑ v : MatVar n, (t.2 v : ℤ) * (match v with | Sum.inl (i, j) => A i j | Sum.inr (j, k) => B j k)

/-- Formal set of affine terms computed by gate `g` in a tropical circuit. -/
noncomputable def TropicalCircuit.affTermsAux {n : ℕ} (C : TropicalCircuit n) :
    ∀ (g : ℕ), g < C.numGates → Finset (ℤ × ExpVec n)
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => {(0, unitExp (Sum.inl (i, j)))}
    | .varB j k => {(0, unitExp (Sum.inr (j, k)))}
    | .const c => {(c, 0)}
    | .shift w c =>
      (C.affTermsAux w.val (Nat.lt_trans w.isLt hg)).image (fun t => (t.1 + c, t.2))
    | .minGate l r =>
      C.affTermsAux l.val (Nat.lt_trans l.isLt hg) ∪
      C.affTermsAux r.val (Nat.lt_trans r.isLt hg)
    | .addGate l r =>
      ((C.affTermsAux l.val (Nat.lt_trans l.isLt hg)) ×ˢ
       (C.affTermsAux r.val (Nat.lt_trans r.isLt hg))).image
        (fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2))
termination_by g => g

noncomputable def TropicalCircuit.affTerms {n : ℕ} (C : TropicalCircuit n)
    (g : Fin C.numGates) : Finset (ℤ × ExpVec n) :=
  C.affTermsAux g.val g.isLt

/-- Exponent-vector support `suppExp g ⊆ ExpVec n` of a tropical gate (projecting away constants). -/
noncomputable def TropicalCircuit.suppExp {n : ℕ} (C : TropicalCircuit n)
    (g : Fin C.numGates) : Finset (ExpVec n) :=
  (C.affTerms g).image Prod.snd

lemma TropicalCircuit.affTerms_nonempty {n : ℕ} (C : TropicalCircuit n) :
    ∀ (g : ℕ) (hg : g < C.numGates), (C.affTermsAux g hg).Nonempty := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    unfold TropicalCircuit.affTermsAux
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j => exact Finset.singleton_nonempty _
    | varB j k => exact Finset.singleton_nonempty _
    | const c => exact Finset.singleton_nonempty _
    | shift w c =>
      exact (ih w.val w.isLt (Nat.lt_trans w.isLt hg)).image _
    | minGate l r =>
      exact (ih l.val l.isLt (Nat.lt_trans l.isLt hg)).mono Finset.subset_union_left
    | addGate l r =>
      exact ((ih l.val l.isLt (Nat.lt_trans l.isLt hg)).product
             (ih r.val r.isLt (Nat.lt_trans r.isLt hg))).image _

lemma TropicalCircuit.suppExp_nonempty {n : ℕ} (C : TropicalCircuit n) (g : Fin C.numGates) :
    (C.suppExp g).Nonempty :=
  (C.affTerms_nonempty g.val g.isLt).image Prod.snd

lemma evalAff_add {n : ℕ} (t₁ t₂ : ℤ × ExpVec n) (A B : Fin n → Fin n → ℤ) :
    evalAff (t₁.1 + t₂.1, t₁.2 + t₂.2) A B = evalAff t₁ A B + evalAff t₂ A B := by
  simp only [evalAff, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

lemma TropicalCircuit.eval_le_affTerms {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) :
    ∀ (g : ℕ) (hg : g < C.numGates) (t : ℤ × ExpVec n),
      t ∈ C.affTermsAux g hg → C.evalAux A B g hg ≤ evalAff t A B := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg t ht
    unfold TropicalCircuit.evalAux
    unfold TropicalCircuit.affTermsAux at ht
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j =>
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      simp [evalAff, unitExp]
    | varB j k =>
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      simp [evalAff, unitExp]
    | const c =>
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      simp [evalAff]
    | shift w c =>
      rw [hgate] at ht
      rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
      have hle := ih w.val w.isLt (Nat.lt_trans w.isLt hg) t₀ ht₀
      simp only [evalAff] at hle ⊢
      linarith
    | minGate l r =>
      rw [hgate] at ht
      rcases Finset.mem_union.mp ht with hl | hr
      · exact le_trans (min_le_left _ _) (ih l.val l.isLt (Nat.lt_trans l.isLt hg) t hl)
      · exact le_trans (min_le_right _ _) (ih r.val r.isLt (Nat.lt_trans r.isLt hg) t hr)
    | addGate l r =>
      rw [hgate] at ht
      rcases Finset.mem_image.mp ht with ⟨⟨t₁, t₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨ht₁, ht₂⟩
      rw [evalAff_add]
      exact add_le_add (ih l.val l.isLt (Nat.lt_trans l.isLt hg) t₁ ht₁)
                       (ih r.val r.isLt (Nat.lt_trans r.isLt hg) t₂ ht₂)

lemma TropicalCircuit.eval_exists_affTerm {n : ℕ} (C : TropicalCircuit n)
    (A B : Fin n → Fin n → ℤ) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      ∃ t ∈ C.affTermsAux g hg, C.evalAux A B g hg = evalAff t A B := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    unfold TropicalCircuit.evalAux
    unfold TropicalCircuit.affTermsAux
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j =>
      refine ⟨(0, unitExp (Sum.inl (i, j))), Finset.mem_singleton_self _, ?_⟩
      simp [evalAff, unitExp]
    | varB j k =>
      refine ⟨(0, unitExp (Sum.inr (j, k))), Finset.mem_singleton_self _, ?_⟩
      simp [evalAff, unitExp]
    | const c =>
      refine ⟨(c, 0), Finset.mem_singleton_self _, ?_⟩
      simp [evalAff]
    | shift w c =>
      rcases ih w.val w.isLt (Nat.lt_trans w.isLt hg) with ⟨t₀, ht₀, heq⟩
      refine ⟨(t₀.1 + c, t₀.2), Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩, ?_⟩
      simp only [evalAff] at heq ⊢
      linarith
    | minGate l r =>
      rcases ih l.val l.isLt (Nat.lt_trans l.isLt hg) with ⟨t₁, ht₁, heq₁⟩
      rcases ih r.val r.isLt (Nat.lt_trans r.isLt hg) with ⟨t₂, ht₂, heq₂⟩
      rcases le_total (C.evalAux A B l.val (Nat.lt_trans l.isLt hg))
                      (C.evalAux A B r.val (Nat.lt_trans r.isLt hg)) with hlr | hrl
      · refine ⟨t₁, Finset.mem_union_left _ ht₁, ?_⟩
        dsimp only
        rw [min_eq_left hlr, heq₁]
      · refine ⟨t₂, Finset.mem_union_right _ ht₂, ?_⟩
        dsimp only
        rw [min_eq_right hrl, heq₂]
    | addGate l r =>
      rcases ih l.val l.isLt (Nat.lt_trans l.isLt hg) with ⟨t₁, ht₁, heq₁⟩
      rcases ih r.val r.isLt (Nat.lt_trans r.isLt hg) with ⟨t₂, ht₂, heq₂⟩
      refine ⟨(t₁.1 + t₂.1, t₁.2 + t₂.2),
        Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_product.mpr ⟨ht₁, ht₂⟩, rfl⟩, ?_⟩
      dsimp only
      rw [evalAff_add, heq₁, heq₂]

/-- Exact Newton-support characterization of ANY tropical `(min, +)` circuit computing
`MinPlusMM_n` on finite integer matrices: `suppExp (C.out i k) = targetExpSet i k`. -/
theorem TropicalCircuit.out_suppExp_eq {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) (i k : Fin n) :
    C.suppExp (C.out i k) = targetExpSet i k := by
  -- Helper: scaling inequality kills the additive constant c
  have hlin : ∀ (t : ℤ × ExpVec n), t ∈ C.affTerms (C.out i k) →
      ∀ (A B : Fin n → Fin n → ℤ),
        minPlusMulInt hn A B i k ≤
          ∑ v : MatVar n, (t.2 v : ℤ) * (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) := by
    intro t ht A B
    set S := ∑ v : MatVar n, (t.2 v : ℤ) * (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d)
    set M : ℤ := |t.1| + 1
    have hM_pos : 0 < M := by positivity
    let As : Fin n → Fin n → ℤ := fun a b => M * A a b
    let Bs : Fin n → Fin n → ℤ := fun b d => M * B b d
    have h1 := C.eval_le_affTerms As Bs (C.out i k).val (C.out i k).isLt t ht
    change C.eval As Bs (C.out i k) ≤ evalAff t As Bs at h1
    rw [hC As Bs i k] at h1
    have hmin_scale : M * minPlusMulInt hn A B i k ≤ minPlusMulInt hn As Bs i k := by
      rw [le_minPlusMulInt_iff]
      intro j
      have hj := minPlusMulInt_le hn A B i j k
      have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hM_pos)
      calc M * minPlusMulInt hn A B i k ≤ M * (A i j + B j k) := hmul
        _ = As i j + Bs j k := by simp [As, Bs, mul_add]
    have heval_scale : evalAff t As Bs = t.1 + M * S := by
      simp only [evalAff, S, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      cases v with
      | inl p => simp only [As]; ring
      | inr p => simp only [Bs]; ring
    rw [heval_scale] at h1
    have hdiff : M * (minPlusMulInt hn A B i k - S) ≤ t.1 := by linarith
    by_contra hlt
    push Not at hlt
    have hge1 : 1 ≤ minPlusMulInt hn A B i k - S := by omega
    have hgeM : M ≤ M * (minPlusMulInt hn A B i k - S) := by nlinarith
    have htabs : t.1 ≤ |t.1| := le_abs_self t.1
    omega
  -- Reusable soundness proof: every affine term of C.out i k has slope in targetExpSet i k
  have hsound : ∀ t ∈ C.affTerms (C.out i k), t.2 ∈ targetExpSet i k := by
    intro t ht
    have hI := hlin t ht
    -- 1. All A-variables outside row i have weight 0
    have hA_out : ∀ i' j' : Fin n, i' ≠ i → t.2 (Sum.inl (i', j')) = 0 := by
      intro i' j' hne
      let A : Fin n → Fin n → ℤ := fun a b => if a = i' ∧ b = j' then -1 else 0
      let B : Fin n → Fin n → ℤ := fun _ _ => 0
      have hval := hI A B
      have hmin0 : 0 ≤ minPlusMulInt hn A B i k := by
        rw [le_minPlusMulInt_iff]
        intro j
        simp [A, B, hne.symm]
      have hsum : ∑ v : MatVar n, (t.2 v : ℤ) *
          (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) =
          -(t.2 (Sum.inl (i', j')) : ℤ) := by
        rw [Finset.sum_eq_single (Sum.inl (i', j'))]
        · simp [A]
        · intro v _ hv
          cases v with
          | inl p =>
            rcases p with ⟨a, b⟩
            have hp : ¬ (a = i' ∧ b = j') := by
              rintro ⟨rfl, rfl⟩; exact hv rfl
            simp [A, hp]
          | inr p => simp [B]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hval
      omega
    -- 2. All B-variables outside col k have weight 0
    have hB_out : ∀ j' k' : Fin n, k' ≠ k → t.2 (Sum.inr (j', k')) = 0 := by
      intro j' k' hne
      let A : Fin n → Fin n → ℤ := fun _ _ => 0
      let B : Fin n → Fin n → ℤ := fun b d => if b = j' ∧ d = k' then -1 else 0
      have hval := hI A B
      have hmin0 : 0 ≤ minPlusMulInt hn A B i k := by
        rw [le_minPlusMulInt_iff]
        intro j
        simp [A, B, hne.symm]
      have hsum : ∑ v : MatVar n, (t.2 v : ℤ) *
          (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) =
          -(t.2 (Sum.inr (j', k')) : ℤ) := by
        rw [Finset.sum_eq_single (Sum.inr (j', k'))]
        · simp [B]
        · intro v _ hv
          cases v with
          | inl p => simp [A]
          | inr p =>
            rcases p with ⟨b, d⟩
            have hp : ¬ (b = j' ∧ d = k') := by
              rintro ⟨rfl, rfl⟩; exact hv rfl
            simp [B, hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hval
      omega
    -- Helper: split full sum into row i of A + col k of B
    have hsum_split : ∀ (A B : Fin n → Fin n → ℤ),
        (∑ v : MatVar n, (t.2 v : ℤ) *
          (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d)) =
        (∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) * A i j) +
        (∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) * B j k) := by
      intro A B
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_single i
          (fun i' _ hi' => Finset.sum_eq_zero (fun j' _ => by rw [hA_out i' j' hi']; simp))
          (fun h => absurd (Finset.mem_univ _) h)
      · rw [Fintype.sum_prod_type_right]
        exact Finset.sum_eq_single k
          (fun k' _ hk' => Finset.sum_eq_zero (fun j' _ => by rw [hB_out j' k' hk']; simp))
          (fun h => absurd (Finset.mem_univ _) h)
    -- 3. Sum over row i of A equals 1
    have hA_sum : ∑ j : Fin n, t.2 (Sum.inl (i, j)) = 1 := by
      have hge1 : 1 ≤ ∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) := by
        have h1 := hI (fun _ _ => 1) (fun _ _ => 0)
        rw [hsum_split] at h1
        have hmin1 : 1 ≤ minPlusMulInt hn (fun _ _ => 1) (fun _ _ => 0) i k := by
          rw [le_minPlusMulInt_iff]; intro j; omega
        simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h1
        omega
      have hle1 : ∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) ≤ 1 := by
        have h1 := hI (fun _ _ => -1) (fun _ _ => 0)
        rw [hsum_split] at h1
        have hmin1 : minPlusMulInt hn (fun _ _ => -1) (fun _ _ => 0) i k = -1 := by
          apply le_antisymm
          · exact le_trans (minPlusMulInt_le hn _ _ i ⟨0, hn⟩ k) (by omega)
          · rw [le_minPlusMulInt_iff]; intro j; omega
        rw [hmin1] at h1
        simp only [mul_neg_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at h1
        omega
      have hcast : ((∑ j : Fin n, t.2 (Sum.inl (i, j)) : ℕ) : ℤ) = 1 := by
        push_cast; omega
      exact_mod_cast hcast
    -- 4. Sum over col k of B equals 1
    have hB_sum : ∑ j : Fin n, t.2 (Sum.inr (j, k)) = 1 := by
      have hge1 : 1 ≤ ∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) := by
        have h1 := hI (fun _ _ => 0) (fun _ _ => 1)
        rw [hsum_split] at h1
        have hmin1 : 1 ≤ minPlusMulInt hn (fun _ _ => 0) (fun _ _ => 1) i k := by
          rw [le_minPlusMulInt_iff]; intro j; omega
        simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_add] at h1
        omega
      have hle1 : ∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) ≤ 1 := by
        have h1 := hI (fun _ _ => 0) (fun _ _ => -1)
        rw [hsum_split] at h1
        have hmin1 : minPlusMulInt hn (fun _ _ => 0) (fun _ _ => -1) i k = -1 := by
          apply le_antisymm
          · exact le_trans (minPlusMulInt_le hn _ _ i ⟨0, hn⟩ k) (by omega)
          · rw [le_minPlusMulInt_iff]; intro j; omega
        rw [hmin1] at h1
        simp only [mul_neg_one, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib] at h1
        omega
      have hcast : ((∑ j : Fin n, t.2 (Sum.inr (j, k)) : ℕ) : ℤ) = 1 := by
        push_cast; omega
      exact_mod_cast hcast
    -- 5. Extract unique j₁ in row i and unique j₂ in col k
    have hexA : ∃ j₁ : Fin n, t.2 (Sum.inl (i, j₁)) = 1 ∧
        ∀ j : Fin n, j ≠ j₁ → t.2 (Sum.inl (i, j)) = 0 := by
      have hex : ∃ j₁ : Fin n, 0 < t.2 (Sum.inl (i, j₁)) := by
        by_contra hall; push Not at hall
        have hz : ∑ j : Fin n, t.2 (Sum.inl (i, j)) = 0 :=
          Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
        omega
      rcases hex with ⟨j₁, hj₁⟩
      refine ⟨j₁, ?_, ?_⟩
      · have hle : t.2 (Sum.inl (i, j₁)) ≤ ∑ j : Fin n, t.2 (Sum.inl (i, j)) :=
          Finset.single_le_sum (f := fun j => t.2 (Sum.inl (i, j)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₁)
        omega
      · intro j hj
        have hsum2 : ∑ j' ∈ ({j₁, j} : Finset (Fin n)), t.2 (Sum.inl (i, j')) ≤
            ∑ j' : Fin n, t.2 (Sum.inl (i, j')) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hj)] at hsum2
        omega
    have hexB : ∃ j₂ : Fin n, t.2 (Sum.inr (j₂, k)) = 1 ∧
        ∀ j : Fin n, j ≠ j₂ → t.2 (Sum.inr (j, k)) = 0 := by
      have hex : ∃ j₂ : Fin n, 0 < t.2 (Sum.inr (j₂, k)) := by
        by_contra hall; push Not at hall
        have hz : ∑ j : Fin n, t.2 (Sum.inr (j, k)) = 0 :=
          Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
        omega
      rcases hex with ⟨j₂, hj₂⟩
      refine ⟨j₂, ?_, ?_⟩
      · have hle : t.2 (Sum.inr (j₂, k)) ≤ ∑ j : Fin n, t.2 (Sum.inr (j, k)) :=
          Finset.single_le_sum (f := fun j => t.2 (Sum.inr (j, k)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₂)
        omega
      · intro j hj
        have hsum2 : ∑ j' ∈ ({j₂, j} : Finset (Fin n)), t.2 (Sum.inr (j', k)) ≤
            ∑ j' : Fin n, t.2 (Sum.inr (j', k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hj)] at hsum2
        omega
    rcases hexA with ⟨j₁, hj₁_one, hj₁_zero⟩
    rcases hexB with ⟨j₂, hj₂_one, hj₂_zero⟩
    -- 6. Prove j₁ = j₂ by testing A_{i, j₁} = -1, B_{j₂, k} = -1, all else +1
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      let A : Fin n → Fin n → ℤ := fun a b => if a = i ∧ b = j₁ then -1 else 1
      let B : Fin n → Fin n → ℤ := fun b d => if b = j₂ ∧ d = k then -1 else 1
      have hval := hI A B
      rw [hsum_split] at hval
      have hmin0 : 0 ≤ minPlusMulInt hn A B i k := by
        rw [le_minPlusMulInt_iff]
        intro j
        by_cases h1 : j = j₁
        · subst h1; simp [A, B, hne]
        · by_cases h2 : j = j₂
          · subst h2; simp [A, B, h1]
          · simp [A, B, h1, h2]
      have hsA : ∑ j : Fin n, (t.2 (Sum.inl (i, j)) : ℤ) * A i j = -1 := by
        rw [Finset.sum_eq_single j₁]
        · simp [hj₁_one, A]
        · intro j _ hj; rw [hj₁_zero j hj]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsB : ∑ j : Fin n, (t.2 (Sum.inr (j, k)) : ℤ) * B j k = -1 := by
        rw [Finset.sum_eq_single j₂]
        · simp [hj₂_one, B]
        · intro j _ hj; rw [hj₂_zero j hj]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsA, hsB] at hval
      omega
    subst hj_eq
    rw [mem_targetExpSet_iff]
    refine ⟨j₁, ?_⟩
    funext v
    cases v with
    | inl p =>
      rcases p with ⟨i', j'⟩
      rw [prodExp_apply_inl]
      by_cases hi' : i' = i
      · subst hi'
        by_cases hj' : j' = j₁
        · subst hj'; simp [hj₁_one]
        · have hpair : (i', j') ≠ (i', j₁) := fun h => hj' (congrArg Prod.snd h)
          simp [hj₁_zero j' hj', hpair]
      · have hpair : (i', j') ≠ (i, j₁) := fun h => hi' (congrArg Prod.fst h)
        simp [hA_out i' j' hi', hpair]
    | inr p =>
      rcases p with ⟨j', k'⟩
      rw [prodExp_apply_inr]
      by_cases hk' : k' = k
      · subst hk'
        by_cases hj' : j' = j₁
        · subst hj'; simp [hj₂_one]
        · have hpair : (j', k') ≠ (j₁, k') := fun h => hj' (congrArg Prod.fst h)
          simp [hj₂_zero j' hj', hpair]
      · have hpair : (j', k') ≠ (j₁, k) := fun h => hk' (congrArg Prod.snd h)
        simp [hB_out j' k' hk', hpair]
  ext u
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    exact hsound t ht
  · -- Completeness: every prodExp i j k lies in suppExp (C.out i k)
    intro hu
    rcases mem_targetExpSet_iff.mp hu with ⟨j, rfl⟩
    let M : ℤ := (∑ t ∈ C.affTerms (C.out i k), |t.1|) + 1
    have hM_gt : ∀ t ∈ C.affTerms (C.out i k), |t.1| < M := by
      intro t ht
      have hle : |t.1| ≤ ∑ t' ∈ C.affTerms (C.out i k), |t'.1| :=
        Finset.single_le_sum (f := fun t' : ℤ × ExpVec n => |t'.1|) (fun _ _ => abs_nonneg _) ht
      omega
    let A : Fin n → Fin n → ℤ := fun a b => if a = i ∧ b = j then -M else 0
    let B : Fin n → Fin n → ℤ := fun b d => if b = j ∧ d = k then -M else 0
    rcases C.eval_exists_affTerm A B (C.out i k).val (C.out i k).isLt with ⟨t, ht, heq⟩
    change C.eval A B (C.out i k) = evalAff t A B at heq
    rw [hC A B i k] at heq
    have hM0 : 0 ≤ M := by
      have : 0 ≤ ∑ t' ∈ C.affTerms (C.out i k), |t'.1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      omega
    have hmin_eq : minPlusMulInt hn A B i k = -2 * M := by
      apply le_antisymm
      · have hle := minPlusMulInt_le hn A B i j k
        simp only [A, B, and_self, ↓reduceIte] at hle
        linarith
      · rw [le_minPlusMulInt_iff]
        intro j'
        by_cases hj' : j' = j
        · subst hj'; simp [A, B]; linarith
        · simp [A, B, hj']; linarith
    have ht_supp : t.2 ∈ targetExpSet i k := hsound t ht
    rcases mem_targetExpSet_iff.mp ht_supp with ⟨j', hj'⟩
    have hj_eq : j' = j := by
      by_contra hne
      rw [hmin_eq] at heq
      have heval0 : evalAff t A B = t.1 := by
        simp only [evalAff, hj']
        have hz : ∑ v : MatVar n, (prodExp i j' k v : ℤ) *
            (match v with | Sum.inl (a, b) => A a b | Sum.inr (b, d) => B b d) = 0 := by
          apply Finset.sum_eq_zero
          intro v _
          cases v with
          | inl p =>
            rcases p with ⟨a, b⟩
            rw [prodExp_apply_inl]
            by_cases hp : (a, b) = (i, j')
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              simp [A, hne]
            · simp [hp]
          | inr p =>
            rcases p with ⟨b, d⟩
            rw [prodExp_apply_inr]
            by_cases hp : (b, d) = (j', k)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              simp [B, hne]
            · simp [hp]
        rw [hz, add_zero]
      rw [heval0] at heq
      have hlt := hM_gt t ht
      have hneg : -|t.1| ≤ t.1 := neg_abs_le t.1
      omega
    subst hj_eq
    exact Finset.mem_image.mpr ⟨t, ht, hj'⟩

/-- Recursive gate-reachability (`FeedsInto C u v`): wire `u` has a directed path to wire `v`
in the tropical circuit DAG `C`. -/
inductive TropicalCircuit.FeedsInto {n : ℕ} (C : TropicalCircuit n) :
    Fin C.numGates → Fin C.numGates → Prop where
  | refl (g : Fin C.numGates) : C.FeedsInto g g
  | step_shift {u g : Fin C.numGates} {w : Fin g.val} {c : ℤ}
      (hg : C.gates g = .shift w c)
      (h : C.FeedsInto u ⟨w.val, Nat.lt_trans w.isLt g.isLt⟩) : C.FeedsInto u g
  | step_min_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .minGate l r)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_min_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .minGate l r)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g

lemma TropicalCircuit.feedsInto_trans {n : ℕ} (C : TropicalCircuit n)
    {a b c : Fin C.numGates} (h1 : C.FeedsInto a b) (h2 : C.FeedsInto b c) :
    C.FeedsInto a c := by
  induction h2 with
  | refl => exact h1
  | step_shift hg _ ih => exact .step_shift hg ih
  | step_min_l hg _ ih => exact .step_min_l hg ih
  | step_min_r hg _ ih => exact .step_min_r hg ih
  | step_add_l hg _ ih => exact .step_add_l hg ih
  | step_add_r hg _ ih => exact .step_add_r hg ih

/-- Monotonicity of exponent support along directed paths in a tropical circuit:
if `u` feeds into `v`, there exists an additive shift `d : ExpVec n` such that
`suppExp u + d ⊆ suppExp v`. -/
lemma TropicalCircuit.suppExp_shift_of_feedsInto {n : ℕ} (C : TropicalCircuit n)
    {u v : Fin C.numGates} (h : C.FeedsInto u v) :
    ∃ d : ExpVec n, ∀ x ∈ C.suppExp u, x + d ∈ C.suppExp v := by
  induction h with
  | refl =>
    exact ⟨0, fun x hx => by simpa using hx⟩
  | @step_shift g w c hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨t, ht, hteq⟩
    refine Finset.mem_image.mpr ⟨(t.1 + c, t.2), ?_, hteq⟩
    unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
    rw [hg]
    exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
  | @step_min_l g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨t, ht, hteq⟩
    refine Finset.mem_image.mpr ⟨t, ?_, hteq⟩
    unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
    rw [hg]
    exact Finset.mem_union_left _ ht
  | @step_min_r g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨t, ht, hteq⟩
    refine Finset.mem_image.mpr ⟨t, ?_, hteq⟩
    unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
    rw [hg]
    exact Finset.mem_union_right _ ht
  | @step_add_l g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases C.affTerms_nonempty r.val (Nat.lt_trans r.isLt g.isLt) with ⟨tr, htr⟩
    refine ⟨d + tr.2, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨tl, htl, hteq⟩
    refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, ?_⟩
    · unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
      rw [hg]
      exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
    · simp only [hteq, add_assoc]
  | @step_add_r g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases C.affTerms_nonempty l.val (Nat.lt_trans l.isLt g.isLt) with ⟨tl, htl⟩
    refine ⟨d + tl.2, fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hd x hx) with ⟨tr, htr, hteq⟩
    refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, ?_⟩
    · unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
      rw [hg]
      exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
    · simp only [hteq, add_comm, add_left_comm]

/-- **Exact `n³` Tropical `(min, +)` Addition Lower Bound (cf. Kerr 1970; Jerrum–Snir 1982, §4.1):**
EVERY unrestricted tropical `(min, +)` circuit (arbitrary fan-out DAG, arbitrary depth, arbitrary
integer constants, free unary shifts `w ↦ w + c`) computing `MinPlusMM_n` on finite integer
matrices requires **at least `n³` binary `+` gates**. -/
theorem minPlusMM_tropical_add_ge_cube {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : n ^ 3 ≤ C.addCount := by
  -- For every triple (i, j, k), find the topologically FIRST gate g that feeds into out i k
  -- and contains prodExp i j k in its support; show it MUST be an addGate whose support is
  -- the singleton {prodExp i j k}!
  have hex_gate : ∀ (i j k : Fin n),
      ∃ g : Fin C.numGates, C.isAddGate g = true ∧ C.suppExp g = {prodExp i j k} := by
    intro i j k
    let P (m : ℕ) : Prop :=
      ∃ hm : m < C.numGates, C.FeedsInto ⟨m, hm⟩ (C.out i k) ∧
        prodExp i j k ∈ C.suppExp ⟨m, hm⟩
    have hex : ∃ m : ℕ, P m := by
      refine ⟨(C.out i k).val, (C.out i k).isLt, .refl _, ?_⟩
      rw [C.out_suppExp_eq hn hC i k, mem_targetExpSet_iff]
      exact ⟨j, rfl⟩
    let m₀ := Nat.find hex
    have hm₀_spec : P m₀ := Nat.find_spec hex
    rcases hm₀_spec with ⟨hm₀, hfeeds, hmem⟩
    let g₀ : Fin C.numGates := ⟨m₀, hm₀⟩
    have hmin_m₀ : ∀ m' < m₀, ¬ P m' := fun m' hlt => Nat.find_min hex hlt
    -- Because g₀ feeds into out i k and contains a degree-2 vector, its shift d MUST be 0,
    -- so suppExp g₀ ⊆ targetExpSet i k!
    have hsub_target : C.suppExp g₀ ⊆ targetExpSet i k := by
      rcases C.suppExp_shift_of_feedsInto hfeeds with ⟨d, hd⟩
      have hd0 : d = 0 := by
        have hmd := hd (prodExp i j k) hmem
        rw [C.out_suppExp_eq hn hC i k, mem_targetExpSet_iff] at hmd
        rcases hmd with ⟨j', hj'⟩
        have hdeg : expDeg (prodExp i j k + d) = 2 := by rw [hj', expDeg_prodExp]
        rw [expDeg_add, expDeg_prodExp] at hdeg
        exact (expDeg_eq_zero_iff d).mp (by omega)
      intro x hx
      have hxd := hd x hx
      rw [hd0, add_zero, C.out_suppExp_eq hn hC i k] at hxd
      exact hxd
    -- Case-split on C.gates g₀: only addGate can be minimal!
    cases hgate : C.gates g₀ with
    | varA a b =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      have hdeg := congrArg expDeg hteq
      simp only [expDeg_unitExp, expDeg_prodExp] at hdeg
      omega
    | varB b d =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      have hdeg := congrArg expDeg hteq
      simp only [expDeg_unitExp, expDeg_prodExp] at hdeg
      omega
    | const c =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      have hdeg := congrArg expDeg hteq
      simp only [expDeg_zero, expDeg_prodExp] at hdeg
      omega
    | shift w c =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
      exact hmin_m₀ w.val w.isLt ⟨Nat.lt_trans w.isLt hm₀,
        C.feedsInto_trans (.step_shift hgate (.refl _)) hfeeds,
        Finset.mem_image.mpr ⟨t₀, ht₀, hteq⟩⟩
    | minGate l r =>
      exfalso
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
      rw [hgate] at ht
      rcases Finset.mem_union.mp ht with hl | hr
      · exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_min_l hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨t, hl, hteq⟩⟩
      · exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_min_r hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨t, hr, hteq⟩⟩
    | addGate l r =>
      let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hm₀⟩
      let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hm₀⟩
      have hsub_add : ∀ u ∈ C.suppExp gl, ∀ v ∈ C.suppExp gr, u + v ∈ targetExpSet i k := by
        intro u hu v hv
        rcases Finset.mem_image.mp hu with ⟨tl, htl, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨tr, htr, rfl⟩
        apply hsub_target
        refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, rfl⟩
        unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
        rw [hgate]
        exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
      -- Neither suppExp gl nor suppExp gr can be {0}, else the other already contains prodExp i j k!
      have hgl0 : C.suppExp gl ≠ {0} := by
        intro h0
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
        unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
        rw [hgate] at ht
        rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
        have htl_mem : tl.2 ∈ C.suppExp gl := Finset.mem_image.mpr ⟨tl, htl, rfl⟩
        rw [h0, Finset.mem_singleton] at htl_mem
        have htr_eq : tr.2 = prodExp i j k := by
          simpa [htl_mem] using hteq
        exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_add_r hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨tr, htr, htr_eq⟩⟩
      have hgr0 : C.suppExp gr ≠ {0} := by
        intro h0
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
        unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
        rw [hgate] at ht
        rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
        have htr_mem : tr.2 ∈ C.suppExp gr := Finset.mem_image.mpr ⟨tr, htr, rfl⟩
        rw [h0, Finset.mem_singleton] at htr_mem
        have htl_eq : tl.2 = prodExp i j k := by
          simpa [htr_mem] using hteq
        exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_add_l hgate (.refl _)) hfeeds,
          Finset.mem_image.mpr ⟨tl, htl, htl_eq⟩⟩
      rcases sum_subset_targetExpSet_singleton (C.suppExp_nonempty gl) (C.suppExp_nonempty gr)
        hgl0 hgr0 hsub_add with ⟨j₀, hj₀⟩
      have hsing : C.suppExp g₀ = {prodExp i j₀ k} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht
          rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
          exact hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                    tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
        · rintro rfl
          rcases C.affTerms_nonempty l.val (Nat.lt_trans l.isLt hm₀) with ⟨tl, htl⟩
          rcases C.affTerms_nonempty r.val (Nat.lt_trans r.isLt hm₀) with ⟨tr, htr⟩
          have heq := hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                          tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
          refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, heq⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
          rw [hgate]
          exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
      have hj_eq : prodExp i j k = prodExp i j₀ k := by
        rw [hsing, Finset.mem_singleton] at hmem
        exact hmem
      refine ⟨g₀, ?_, ?_⟩
      · simp [TropicalCircuit.isAddGate, hgate]
      · rw [hsing, ← hj_eq]
  -- Now inject (Fin n × Fin n × Fin n) into the filtered set of add gates!
  let φ : Fin n × Fin n × Fin n → Fin C.numGates :=
    fun t => Classical.choose (hex_gate t.1 t.2.1 t.2.2)
  have hφ_maps : ∀ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
      φ t ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true) := by
    intro t _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Classical.choose_spec (hex_gate t.1 t.2.1 t.2.2)).1⟩
  have hφ_inj : Set.InjOn φ ((Finset.univ : Finset (Fin n × Fin n × Fin n)) : Set _) := by
    intro t₁ _ t₂ _ heq
    have hs1 := (Classical.choose_spec (hex_gate t₁.1 t₁.2.1 t₁.2.2)).2
    have hs2 := (Classical.choose_spec (hex_gate t₂.1 t₂.2.1 t₂.2.2)).2
    change C.suppExp (φ t₁) = {prodExp t₁.1 t₁.2.1 t₁.2.2} at hs1
    change C.suppExp (φ t₂) = {prodExp t₂.1 t₂.2.1 t₂.2.2} at hs2
    rw [heq] at hs1
    have hpeq := Finset.singleton_injective (hs1.symm.trans hs2)
    obtain ⟨hi, hj, hk⟩ := prodExp_injective hpeq
    exact Prod.ext hi (Prod.ext hj hk)
  have hcard := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  simpa [TropicalCircuit.addCount, pow_three, mul_assoc] using hcard

/-- **Exact `n²(n - 1)` Tropical `(min, +)` `min`-Gate Lower Bound:**
EVERY unrestricted tropical `(min, +)` circuit computing `MinPlusMM_n` on finite integer matrices
requires **at least `n² * (n - 1)` binary `min` gates**. -/
theorem minPlusMM_tropical_min_ge {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : n ^ 2 * (n - 1) ≤ C.minCount := by
  -- For each output (i, k), define the set M_{ik} of min-gates g with suppExp g ⊆ targetExpSet i k
  let M (i k : Fin n) : Finset (Fin C.numGates) :=
    Finset.univ.filter (fun g : Fin C.numGates =>
      C.isMinGate g = true ∧ C.suppExp g ⊆ targetExpSet i k)
  -- 1. Sets M_{ik} are pairwise disjoint across (i, k)
  have hdisj : ∀ (p₁ p₂ : Fin n × Fin n), p₁ ≠ p₂ → Disjoint (M p₁.1 p₁.2) (M p₂.1 p₂.2) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    rcases C.suppExp_nonempty g with ⟨u, hu⟩
    exact Finset.disjoint_left.mp (targetExpSet_disjoint hne) (hg1.2 hu) (hg2.2 hu)
  -- 2. Every M_{ik} is a subset of all min gates
  have hsub_all : ∀ p : Fin n × Fin n, M p.1 p.2 ⊆
      Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true) := by
    intro p g hg
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.1
  -- 3. For each fixed (i, k), prove `n - 1 ≤ (M i k).card` via our graph-connectivity lemma
  have hM_ge : ∀ i k : Fin n, n - 1 ≤ (M i k).card := by
    intro i k
    -- Map each element of `targetExpSet i k` back to its unique index `j : Fin n`
    let idxOf (u : ExpVec n) : Fin n :=
      if h : u ∈ targetExpSet i k then Classical.choose (mem_targetExpSet_iff.mp h) else ⟨0, hn⟩
    have hidx_prod : ∀ j : Fin n, idxOf (prodExp i j k) = j := by
      intro j
      have hmem : prodExp i j k ∈ targetExpSet i k := mem_targetExpSet_iff.mpr ⟨j, rfl⟩
      simp only [idxOf, hmem, ↓reduceDIte]
      have hspec := Classical.choose_spec (mem_targetExpSet_iff.mp hmem)
      exact (prodExp_injective hspec).2.1.symm
    have hprod_idx : ∀ u ∈ targetExpSet i k, prodExp i (idxOf u) k = u := by
      intro u hu
      simp only [idxOf, hu, ↓reduceDIte]
      exact (Classical.choose_spec (mem_targetExpSet_iff.mp hu)).symm
    -- Associate ONE edge `(u_l, u_r) : Fin n × Fin n` to each gate `g ∈ M i k`
    let edgeOf (g : Fin C.numGates) : Fin n × Fin n :=
      match C.gates g with
      | .minGate l r =>
        let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩
        let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩
        (idxOf (Classical.choose (C.suppExp_nonempty gl)),
         idxOf (Classical.choose (C.suppExp_nonempty gr)))
      | _ => (⟨0, hn⟩, ⟨0, hn⟩)
    let es : List (Fin n × Fin n) := (M i k).toList.map edgeOf
    have hes_len : es.length = (M i k).card := by
      simp [es]
    -- Show by strong induction on g that for EVERY gate g with suppExp g ⊆ targetExpSet i k,
    -- all pairs u, v ∈ suppExp g have `edgeReach es (idxOf u) (idxOf v)`!
    have hclique : ∀ (g : ℕ) (hg : g < C.numGates),
        C.suppExp ⟨g, hg⟩ ⊆ targetExpSet i k →
        ∀ u ∈ C.suppExp ⟨g, hg⟩, ∀ v ∈ C.suppExp ⟨g, hg⟩,
          edgeReach es (idxOf u) (idxOf v) := by
      intro g
      induction g using Nat.strong_induction_on with
      | ind g ih =>
        intro hg hsub u hu v hv
        let gg : Fin C.numGates := ⟨g, hg⟩
        cases hgate : C.gates gg with
        | varA a b =>
          exfalso
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht; simp only [Finset.mem_singleton] at ht; subst ht
          rcases mem_targetExpSet_iff.mp (hsub hu) with ⟨j, hj⟩
          have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | varB b d =>
          exfalso
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht; simp only [Finset.mem_singleton] at ht; subst ht
          rcases mem_targetExpSet_iff.mp (hsub hu) with ⟨j, hj⟩
          have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | const c =>
          exfalso
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
          rw [hgate] at ht; simp only [Finset.mem_singleton] at ht; subst ht
          rcases mem_targetExpSet_iff.mp (hsub hu) with ⟨j, hj⟩
          have hd := congrArg expDeg hj; simp [expDeg_zero, expDeg_prodExp] at hd
        | shift w c =>
          let gw : Fin C.numGates := ⟨w.val, Nat.lt_trans w.isLt hg⟩
          have hsupp_eq : C.suppExp gg = C.suppExp gw := by
            ext x
            simp only [TropicalCircuit.suppExp, Finset.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
              rw [hgate] at ht
              rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
              exact ⟨t₀, ht₀, rfl⟩
            · rintro ⟨t₀, ht₀, rfl⟩
              refine ⟨(t₀.1 + c, t₀.2), ?_, rfl⟩
              unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
              rw [hgate]
              exact Finset.mem_image.mpr ⟨t₀, ht₀, rfl⟩
          rw [hsupp_eq] at hsub hu hv
          exact ih w.val w.isLt (Nat.lt_trans w.isLt hg) hsub u hu v hv
        | addGate l r =>
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hsub_add : ∀ x ∈ C.suppExp gl, ∀ y ∈ C.suppExp gr, x + y ∈ targetExpSet i k := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨tl, htl, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨tr, htr, rfl⟩
            apply hsub
            refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, rfl⟩
            unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
            rw [hgate]
            exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
          by_cases hl0 : C.suppExp gl = {0}
          · have hsupp_eq : C.suppExp gg = C.suppExp gr := by
              ext x
              constructor
              · intro hx
                rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                rw [hgate] at ht
                rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                have htl0 : tl.2 = 0 := by
                  have hm : tl.2 ∈ C.suppExp gl := Finset.mem_image.mpr ⟨tl, htl, rfl⟩
                  rw [hl0, Finset.mem_singleton] at hm; exact hm
                exact Finset.mem_image.mpr ⟨tr, htr, by simp [htl0]⟩
              · intro hx
                rcases Finset.mem_image.mp hx with ⟨tr, htr, rfl⟩
                have h0mem : (0 : ExpVec n) ∈ C.suppExp gl := by rw [hl0]; exact Finset.mem_singleton_self 0
                rcases Finset.mem_image.mp h0mem with ⟨tl, htl, htl0⟩
                refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, by simp [htl0]⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
                rw [hgate]
                exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
            rw [hsupp_eq] at hsub hu hv
            exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub u hu v hv
          · by_cases hr0 : C.suppExp gr = {0}
            · have hsupp_eq : C.suppExp gg = C.suppExp gl := by
                ext x
                constructor
                · intro hx
                  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
                  unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                  rw [hgate] at ht
                  rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                  have htr0 : tr.2 = 0 := by
                    have hm : tr.2 ∈ C.suppExp gr := Finset.mem_image.mpr ⟨tr, htr, rfl⟩
                    rw [hr0, Finset.mem_singleton] at hm; exact hm
                  exact Finset.mem_image.mpr ⟨tl, htl, by simp [htr0]⟩
                · intro hx
                  rcases Finset.mem_image.mp hx with ⟨tl, htl, rfl⟩
                  have h0mem : (0 : ExpVec n) ∈ C.suppExp gr := by rw [hr0]; exact Finset.mem_singleton_self 0
                  rcases Finset.mem_image.mp h0mem with ⟨tr, htr, htr0⟩
                  refine Finset.mem_image.mpr ⟨(tl.1 + tr.1, tl.2 + tr.2), ?_, by simp [htr0]⟩
                  unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux
                  rw [hgate]
                  exact Finset.mem_image.mpr ⟨(tl, tr), Finset.mem_product.mpr ⟨htl, htr⟩, rfl⟩
              rw [hsupp_eq] at hsub hu hv
              exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub u hu v hv
            · -- Both nontrivial: suppExp gg is a singleton, so u = v!
              rcases sum_subset_targetExpSet_singleton (C.suppExp_nonempty gl) (C.suppExp_nonempty gr)
                hl0 hr0 hsub_add with ⟨j₀, hj₀⟩
              have hu_eq : u = prodExp i j₀ k := by
                rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                rw [hgate] at ht
                rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                exact hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                          tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
              have hv_eq : v = prodExp i j₀ k := by
                rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
                rw [hgate] at ht
                rcases Finset.mem_image.mp ht with ⟨⟨tl, tr⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨htl, htr⟩
                exact hj₀ tl.2 (Finset.mem_image.mpr ⟨tl, htl, rfl⟩)
                          tr.2 (Finset.mem_image.mpr ⟨tr, htr, rfl⟩)
              rw [hu_eq, hv_eq]
              exact edgeReach_refl es _
        | minGate l r =>
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hsupp_union : C.suppExp gg = C.suppExp gl ∪ C.suppExp gr := by
            ext x
            simp only [TropicalCircuit.suppExp, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨t, ht, rfl⟩
              unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux at ht
              rw [hgate] at ht
              rcases Finset.mem_union.mp ht with hl | hr
              · left; exact ⟨t, hl, rfl⟩
              · right; exact ⟨t, hr, rfl⟩
            · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
              · refine ⟨t, ?_, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux; rw [hgate]
                exact Finset.mem_union_left _ ht
              · refine ⟨t, ?_, rfl⟩
                unfold TropicalCircuit.affTerms TropicalCircuit.affTermsAux; rw [hgate]
                exact Finset.mem_union_right _ ht
          have hsub_l : C.suppExp gl ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_left) hsub
          have hsub_r : C.suppExp gr ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_right) hsub
          have hmemM : gg ∈ M i k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [TropicalCircuit.isMinGate, hgate], hsub⟩
          have hedge_mem : edgeOf gg ∈ es :=
            List.mem_map.mpr ⟨gg, Finset.mem_toList.mpr hmemM, rfl⟩
          set rl := Classical.choose (C.suppExp_nonempty gl)
          set rr := Classical.choose (C.suppExp_nonempty gr)
          have hrl : rl ∈ C.suppExp gl := Classical.choose_spec (C.suppExp_nonempty gl)
          have hrr : rr ∈ C.suppExp gr := Classical.choose_spec (C.suppExp_nonempty gr)
          have hbridge : edgeReach es (idxOf rl) (idxOf rr) := by
            have hpair : (idxOf rl, idxOf rr) ∈ es := by
              simpa [edgeOf, hgate, gl, gr, rl, rr] using hedge_mem
            exact Relation.EqvGen.rel _ _ hpair
          rw [hsupp_union, Finset.mem_union] at hu hv
          rcases hu with hul | hur <;> rcases hv with hvl | hvr
          · exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul v hvl
          · exact edgeReach_trans es
              (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul rl hrl)
              (edgeReach_trans es hbridge
                (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r rr hrr v hvr))
          · exact edgeReach_trans es
              (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur rr hrr)
              (edgeReach_trans es (edgeReach_symm es hbridge)
                (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l rl hrl v hvl))
          · exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur v hvr
    -- Apply hclique at C.out i k where suppExp = targetExpSet i k!
    have hconn : ∀ a b : Fin n, edgeReach es a b := by
      intro a b
      have hEq := C.out_suppExp_eq hn hC i k
      have ha : prodExp i a k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨a, rfl⟩
      have hb : prodExp i b k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨b, rfl⟩
      have hreach := hclique (C.out i k).val (C.out i k).isLt (by rw [hEq]) _ ha _ hb
      simpa [hidx_prod] using hreach
    rw [← hes_len]
    exact connected_edge_list_length_ge es hconn
  -- 4. Sum over all n^2 pairwise-disjoint sets M_{ik}
  have hbiUnion_sub :
      (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun p => M p.1 p.2) ⊆
      Finset.univ.filter (fun g : Fin C.numGates => C.isMinGate g = true) := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, _, hgp⟩
    exact hsub_all p hgp
  have hcard_le := Finset.card_le_card hbiUnion_sub
  rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => hdisj p₁ p₂ hne)] at hcard_le
  have hsum_ge : n ^ 2 * (n - 1) ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card := by
    calc n ^ 2 * (n - 1)
        = ∑ _p : Fin n × Fin n, (n - 1) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      _ ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card :=
          Finset.sum_le_sum (fun p _ => hM_ge p.1 p.2)
  exact le_trans hsum_ge hcard_le

/-- Combined exact `2 n³ - n²` total-gate lower bound for unrestricted tropical `(min, +)`
circuits computing `MinPlusMM_n`. -/
theorem minPlusMM_tropical_total_ge {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : 2 * n ^ 3 - n ^ 2 ≤ C.addCount + C.minCount := by
  have h1 := minPlusMM_tropical_add_ge_cube hn C hC
  have h2 := minPlusMM_tropical_min_ge hn C hC
  have hpow : n ^ 3 = n ^ 2 * n := by ring
  have hsub : n ^ 2 * (n - 1) = n ^ 3 - n ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
  have hle : n ^ 2 ≤ n ^ 3 := by
    rw [hpow]; exact Nat.le_mul_of_pos_right _ hn
  omega

/-- Exact sharpness upper bound: the explicit schoolbook tropical `(min, +)` circuit computes
`MinPlusMM_n` using **EXACTLY `n³` `+` gates and `n²(n - 1)` `min` gates**! -/
def schoolbookTropicalCircuit (n : ℕ) (hn : 0 < n) : TropicalCircuit n where
  numGates := 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
  gates := fun g =>
    if h1 : g.val < n ^ 2 then
      .varA ⟨g.val / n, Nat.div_lt_of_lt_mul (by rwa [← sq])⟩
            ⟨g.val % n, Nat.mod_lt _ hn⟩
    else if h2 : g.val < 2 * n ^ 2 then
      let idx := g.val - n ^ 2
      .varB ⟨idx / n, Nat.div_lt_of_lt_mul (by rw [← sq]; omega)⟩
            ⟨idx % n, Nat.mod_lt _ hn⟩
    else if h3 : g.val < 2 * n ^ 2 + n ^ 3 then
      let idx := g.val - 2 * n ^ 2
      let ik := idx / n
      let j := idx % n
      let i := ik / n
      let k := ik % n
      let wa := i * n + j
      let wb := n ^ 2 + j * n + k
      have hik_lt : ik < n ^ 2 := by
        apply Nat.div_lt_of_lt_mul
        have hpow : n * n ^ 2 = n ^ 3 := by ring
        omega
      have hi_lt : i < n := Nat.div_lt_of_lt_mul (by rwa [← sq])
      have hj_lt : j < n := Nat.mod_lt _ hn
      have hk_lt : k < n := Nat.mod_lt _ hn
      have hwa : wa < n ^ 2 := by
        calc i * n + j < i * n + n := Nat.add_lt_add_left hj_lt _
          _ = (i + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hi_lt
          _ = n ^ 2 := by ring
      have hwb : wb < 2 * n ^ 2 := by
        have hjn : j * n + k < n ^ 2 := by
          calc j * n + k < j * n + n := Nat.add_lt_add_left hk_lt _
            _ = (j + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hj_lt
            _ = n ^ 2 := by ring
        omega
      .addGate ⟨wa, by omega⟩ ⟨wb, by omega⟩
    else
      let idx := g.val - (2 * n ^ 2 + n ^ 3)
      have hn1 : 0 < n - 1 := by
        by_contra h0
        have hle1 : n - 1 = 0 := by omega
        have hmul0 : n ^ 2 * (n - 1) = 0 := by rw [hle1, mul_zero]
        have hlt : g.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1) := g.isLt
        omega
      let ik := idx / (n - 1)
      let t := idx % (n - 1)
      let prodBase := 2 * n ^ 2 + ik * n
      let minBase := 2 * n ^ 2 + n ^ 3 + ik * (n - 1)
      have hik_lt : ik < n ^ 2 := by
        apply Nat.div_lt_of_lt_mul
        have hlt : g.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1) := g.isLt
        rw [mul_comm]
        omega
      have ht_lt : t < n - 1 := Nat.mod_lt _ hn1
      have hprev_lt : (if t = 0 then prodBase else minBase + (t - 1)) < g.val := by
        have hdiv : ik * (n - 1) + t = idx := by
          have := Nat.div_add_mod idx (n - 1)
          rw [mul_comm] at this
          exact this
        split_ifs with ht0
        · have h1' : ik * n < n ^ 3 := by
            calc ik * n < n ^ 2 * n := Nat.mul_lt_mul_of_pos_right hik_lt hn
              _ = n ^ 3 := by ring
          omega
        · omega
      have hnext_lt : prodBase + (t + 1) < g.val := by
        have h1' : ik * n + (t + 1) < n ^ 3 := by
          calc ik * n + (t + 1) < ik * n + n := Nat.add_lt_add_left (by omega) _
            _ = (ik + 1) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
            _ = n ^ 3 := by ring
        omega
      .minGate ⟨if t = 0 then prodBase else minBase + (t - 1), hprev_lt⟩
               ⟨prodBase + (t + 1), hnext_lt⟩
  out := fun i k =>
    let ik := i.val * n + k.val
    have hik_lt : ik < n ^ 2 := by
      calc i.val * n + k.val < i.val * n + n := Nat.add_lt_add_left k.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
        _ = n ^ 2 := by ring
    if hn1 : n = 1 then
      ⟨2 * n ^ 2 + ik * n, by subst hn1; simp only [one_pow, mul_one, Nat.sub_self]; omega⟩
    else
      ⟨2 * n ^ 2 + n ^ 3 + ik * (n - 1) + (n - 2), by
        have h1 : ik * (n - 1) + (n - 2) < n ^ 2 * (n - 1) := by
          calc ik * (n - 1) + (n - 2)
              < ik * (n - 1) + (n - 1) := Nat.add_lt_add_left (by omega) _
            _ = (ik + 1) * (n - 1) := by ring
            _ ≤ n ^ 2 * (n - 1) := Nat.mul_le_mul_right (n - 1) hik_lt
        omega⟩

lemma schoolbookTropicalCircuit_addCount (n : ℕ) (hn : 0 < n) :
    (schoolbookTropicalCircuit n hn).addCount = n ^ 3 := by
  unfold TropicalCircuit.addCount
  let f : Fin (n ^ 3) → Fin (schoolbookTropicalCircuit n hn).numGates :=
    fun x => ⟨2 * n ^ 2 + x.val, by
      show 2 * n ^ 2 + x.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
      omega⟩
  have hset : Finset.univ.filter (fun g => (schoolbookTropicalCircuit n hn).isAddGate g = true) =
      Finset.univ.image f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hg
      unfold TropicalCircuit.isAddGate schoolbookTropicalCircuit at hg
      dsimp only at hg
      by_cases h1 : g.val < n ^ 2
      · simp [h1] at hg
      · by_cases h2 : g.val < 2 * n ^ 2
        · simp [h1, h2] at hg
        · by_cases h3 : g.val < 2 * n ^ 2 + n ^ 3
          · refine ⟨⟨g.val - 2 * n ^ 2, by omega⟩, ?_⟩
            apply Fin.ext; simp [f]; omega
          · simp [h1, h2, h3] at hg
    · rintro ⟨x, rfl⟩
      unfold TropicalCircuit.isAddGate schoolbookTropicalCircuit
      dsimp only [f]
      have h1 : ¬ (2 * n ^ 2 + x.val < n ^ 2) := by omega
      have h2 : ¬ (2 * n ^ 2 + x.val < 2 * n ^ 2) := by omega
      have h3 : 2 * n ^ 2 + x.val < 2 * n ^ 2 + n ^ 3 := by omega
      simp [h1, h2, h3]
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by
    apply Fin.ext; have := congrArg Fin.val h; simp [f] at this; omega),
    Finset.card_univ, Fintype.card_fin]

lemma schoolbookTropicalCircuit_minCount (n : ℕ) (hn : 0 < n) :
    (schoolbookTropicalCircuit n hn).minCount = n ^ 2 * (n - 1) := by
  unfold TropicalCircuit.minCount
  let f : Fin (n ^ 2 * (n - 1)) → Fin (schoolbookTropicalCircuit n hn).numGates :=
    fun x => ⟨2 * n ^ 2 + n ^ 3 + x.val, by
      show 2 * n ^ 2 + n ^ 3 + x.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
      omega⟩
  have hset : Finset.univ.filter (fun g => (schoolbookTropicalCircuit n hn).isMinGate g = true) =
      Finset.univ.image f := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hg
      unfold TropicalCircuit.isMinGate schoolbookTropicalCircuit at hg
      dsimp only at hg
      by_cases h1 : g.val < n ^ 2
      · simp [h1] at hg
      · by_cases h2 : g.val < 2 * n ^ 2
        · simp [h1, h2] at hg
        · by_cases h3 : g.val < 2 * n ^ 2 + n ^ 3
          · simp [h1, h2, h3] at hg
          · refine ⟨⟨g.val - (2 * n ^ 2 + n ^ 3), by
              have hlt : g.val < 2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1) := g.isLt
              omega⟩, ?_⟩
            apply Fin.ext; simp [f]; omega
    · rintro ⟨x, rfl⟩
      unfold TropicalCircuit.isMinGate schoolbookTropicalCircuit
      dsimp only [f]
      have h1 : ¬ (2 * n ^ 2 + n ^ 3 + x.val < n ^ 2) := by omega
      have h2 : ¬ (2 * n ^ 2 + n ^ 3 + x.val < 2 * n ^ 2) := by omega
      have h3 : ¬ (2 * n ^ 2 + n ^ 3 + x.val < 2 * n ^ 2 + n ^ 3) := by omega
      simp [h1, h2, h3]
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by
    apply Fin.ext; have := congrArg Fin.val h; simp [f] at this; omega),
    Finset.card_univ, Fintype.card_fin]

lemma schoolbookTropicalCircuit_computes (n : ℕ) (hn : 0 < n) :
    (schoolbookTropicalCircuit n hn).ComputesMinPlusMM hn := by
  intro A B i k
  let C := schoolbookTropicalCircuit n hn
  have hevalA : ∀ (a b : Fin n) (h : a.val * n + b.val < C.numGates),
      C.evalAux A B (a.val * n + b.val) h = A a b := by
    intro a b h
    have h1 : a.val * n + b.val < n ^ 2 := by
      calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n a.isLt
        _ = n ^ 2 := by ring
    unfold TropicalCircuit.evalAux
    have hgate : C.gates ⟨a.val * n + b.val, h⟩ = .varA a b := by
      simp only [C, schoolbookTropicalCircuit, h1, ↓reduceDIte]
      congr 1
      · apply Fin.ext
        show (a.val * n + b.val) / n = a.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
      · apply Fin.ext
        show (a.val * n + b.val) % n = b.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hgate]
  have hevalB : ∀ (a b : Fin n) (h : n ^ 2 + a.val * n + b.val < C.numGates),
      C.evalAux A B (n ^ 2 + a.val * n + b.val) h = B a b := by
    intro a b h
    have hlt : a.val * n + b.val < n ^ 2 := by
      calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n a.isLt
        _ = n ^ 2 := by ring
    have h1 : ¬ (n ^ 2 + a.val * n + b.val < n ^ 2) := by omega
    have h2 : n ^ 2 + a.val * n + b.val < 2 * n ^ 2 := by omega
    unfold TropicalCircuit.evalAux
    have hsub : n ^ 2 + a.val * n + b.val - n ^ 2 = a.val * n + b.val := by omega
    have hgate : C.gates ⟨n ^ 2 + a.val * n + b.val, h⟩ = .varB a b := by
      simp only [C, schoolbookTropicalCircuit, h1, h2, ↓reduceDIte, hsub]
      congr 1
      · apply Fin.ext
        show (a.val * n + b.val) / n = a.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
      · apply Fin.ext
        show (a.val * n + b.val) % n = b.val
        rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hgate]
  have hik_lt : i.val * n + k.val < n ^ 2 := by
    calc i.val * n + k.val < i.val * n + n := Nat.add_lt_add_left k.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
      _ = n ^ 2 := by ring
  have hevalProd : ∀ (j : Fin n) (h : 2 * n ^ 2 + (i.val * n + k.val) * n + j.val < C.numGates),
      C.evalAux A B (2 * n ^ 2 + (i.val * n + k.val) * n + j.val) h = A i j + B j k := by
    intro j h
    have hlt3 : (i.val * n + k.val) * n + j.val < n ^ 3 := by
      calc (i.val * n + k.val) * n + j.val
          < (i.val * n + k.val) * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val * n + k.val + 1) * n := by ring
        _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
        _ = n ^ 3 := by ring
    have h1 : ¬ (2 * n ^ 2 + (i.val * n + k.val) * n + j.val < n ^ 2) := by omega
    have h2 : ¬ (2 * n ^ 2 + (i.val * n + k.val) * n + j.val < 2 * n ^ 2) := by omega
    have h3 : 2 * n ^ 2 + (i.val * n + k.val) * n + j.val < 2 * n ^ 2 + n ^ 3 := by omega
    have hsub : 2 * n ^ 2 + (i.val * n + k.val) * n + j.val - 2 * n ^ 2 =
        (i.val * n + k.val) * n + j.val := by omega
    have hdiv1 : ((i.val * n + k.val) * n + j.val) / n = i.val * n + k.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod1 : ((i.val * n + k.val) * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hdiv2 : (i.val * n + k.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod2 : (i.val * n + k.val) % n = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hwa_lt : i.val * n + j.val < 2 * n ^ 2 + (i.val * n + k.val) * n + j.val := by
      have : i.val * n + j.val < n ^ 2 := by
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
          _ = n ^ 2 := by ring
      omega
    have hwb_lt : n ^ 2 + j.val * n + k.val < 2 * n ^ 2 + (i.val * n + k.val) * n + j.val := by
      have : j.val * n + k.val < n ^ 2 := by
        calc j.val * n + k.val < j.val * n + n := Nat.add_lt_add_left k.isLt _
          _ = (j.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n j.isLt
          _ = n ^ 2 := by ring
      omega
    have hgate : C.gates ⟨2 * n ^ 2 + (i.val * n + k.val) * n + j.val, h⟩ =
        .addGate ⟨i.val * n + j.val, hwa_lt⟩ ⟨n ^ 2 + j.val * n + k.val, hwb_lt⟩ := by
      simp only [C, schoolbookTropicalCircuit, h1, h2, h3, ↓reduceDIte, hsub,
        hdiv1, hmod1, hdiv2, hmod2]
    unfold TropicalCircuit.evalAux
    rw [hgate]
    exact congrArg₂ (· + ·) (hevalA i j _) (hevalB j k _)
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    subst hi0 hk0
    have hout : C.out ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
        ⟨2 * 1 ^ 2 + (0 * 1 + 0) * 1 + 0, by show 2 * 1 ^ 2 + (0 * 1 + 0) * 1 + 0 < 2 * 1 ^ 2 + 1 ^ 3 + 1 ^ 2 * (1 - 1); omega⟩ := by
      apply Fin.ext
      simp only [C, schoolbookTropicalCircuit, ↓reduceDIte]
    change C.eval A B (C.out ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) = _
    rw [hout]
    unfold TropicalCircuit.eval
    rw [hevalProd ⟨0, Nat.zero_lt_one⟩ _]
    apply le_antisymm
    · rw [le_minPlusMulInt_iff]
      intro j
      have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      rw [hj0]
    · exact minPlusMulInt_le Nat.zero_lt_one A B _ ⟨0, Nat.zero_lt_one⟩ _
  · have hn2 : 2 ≤ n := by omega
    have hchain : ∀ (t : ℕ) (ht : t < n - 1)
        (hg : 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t < C.numGates),
        C.evalAux A B (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t) hg =
        (Finset.univ.filter (fun j : Fin n => j.val ≤ t + 1)).inf'
          ⟨⟨0, hn⟩, by simp⟩ (fun j : Fin n => A i j + B j k) := by
      intro t
      induction t with
      | zero =>
        intro ht hg
        have h1 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) < n ^ 2) := by omega
        have h2 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) < 2 * n ^ 2) := by omega
        have h3 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) < 2 * n ^ 2 + n ^ 3) := by omega
        have hsub : 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) - (2 * n ^ 2 + n ^ 3) =
            (i.val * n + k.val) * (n - 1) := by omega
        have hdiv : (i.val * n + k.val) * (n - 1) / (n - 1) = i.val * n + k.val :=
          Nat.mul_div_cancel _ (by omega)
        have hmod : (i.val * n + k.val) * (n - 1) % (n - 1) = 0 :=
          Nat.mul_mod_left _ _
        have hlt_ikn : (i.val * n + k.val) * n + 1 < n ^ 3 := by
          calc (i.val * n + k.val) * n + 1 < (i.val * n + k.val) * n + n := Nat.add_lt_add_left (by omega) _
            _ = (i.val * n + k.val + 1) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
            _ = n ^ 3 := by ring
        have hgate : C.gates ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + 0, hg⟩ =
            .minGate ⟨2 * n ^ 2 + (i.val * n + k.val) * n + 0, by
                        show 2 * n ^ 2 + (i.val * n + k.val) * n + 0 <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + 0; omega⟩
                     ⟨2 * n ^ 2 + (i.val * n + k.val) * n + 1, by
                        show 2 * n ^ 2 + (i.val * n + k.val) * n + 1 <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + 0; omega⟩ := by
          simp only [C, schoolbookTropicalCircuit, add_zero, h1, h2, h3, ↓reduceDIte, hsub,
            hdiv, hmod, ↓reduceIte]
        unfold TropicalCircuit.evalAux
        rw [hgate]
        dsimp only
        rw [hevalProd ⟨0, hn⟩ _, hevalProd ⟨1, by omega⟩ _]
        apply le_antisymm
        · apply Finset.le_inf'
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h0 | h1'
          · have : j = ⟨0, hn⟩ := Fin.ext h0; rw [this]; exact min_le_left _ _
          · have : j = ⟨1, by omega⟩ := Fin.ext h1'; rw [this]; exact min_le_right _ _
        · apply le_min
          · exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp)
          · exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp)
      | succ t' ih =>
        intro ht hg
        have ht'_lt : t' < n - 1 := by omega
        have h1 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) < n ^ 2) := by omega
        have h2 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) < 2 * n ^ 2) := by omega
        have h3 : ¬ (2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) < 2 * n ^ 2 + n ^ 3) := by omega
        have hsub : 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1) - (2 * n ^ 2 + n ^ 3) =
            (i.val * n + k.val) * (n - 1) + (t' + 1) := by omega
        have hdiv : ((i.val * n + k.val) * (n - 1) + (t' + 1)) / (n - 1) = i.val * n + k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
        have hmod : ((i.val * n + k.val) * (n - 1) + (t' + 1)) % (n - 1) = t' + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
        have hlt_ikn : (i.val * n + k.val) * n + (t' + 1 + 1) < n ^ 3 := by
          calc (i.val * n + k.val) * n + (t' + 1 + 1)
              < (i.val * n + k.val) * n + n := Nat.add_lt_add_left (by omega) _
            _ = (i.val * n + k.val + 1) * n := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n hik_lt
            _ = n ^ 3 := by ring
        have hgate : C.gates ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1), hg⟩ =
            .minGate ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t', by
                        show 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + t' <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1); omega⟩
                     ⟨2 * n ^ 2 + (i.val * n + k.val) * n + (t' + 1 + 1), by
                        show 2 * n ^ 2 + (i.val * n + k.val) * n + (t' + 1 + 1) <
                          2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (t' + 1); omega⟩ := by
          simp only [C, schoolbookTropicalCircuit, h1, h2, h3, ↓reduceDIte, hsub,
            hdiv, hmod, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        unfold TropicalCircuit.evalAux
        rw [hgate]
        dsimp only
        rw [ih ht'_lt _, hevalProd ⟨t' + 1 + 1, by omega⟩ _]
        apply le_antisymm
        · apply Finset.le_inf'
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hle : j.val ≤ t' + 1
          · exact le_trans (min_le_left _ _) (Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp [hle]))
          · have heq : j = ⟨t' + 1 + 1, by omega⟩ := Fin.ext (by show j.val = t' + 1 + 1; omega)
            rw [heq]; exact min_le_right _ _
        · apply le_min
          · apply Finset.le_inf'
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp; omega)
          · exact Finset.inf'_le (f := fun j : Fin n => A i j + B j k) (by simp)
    have hout : C.out i k =
        ⟨2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (n - 2), by
          have h1 : (i.val * n + k.val) * (n - 1) + (n - 2) < n ^ 2 * (n - 1) := by
            calc (i.val * n + k.val) * (n - 1) + (n - 2)
                < (i.val * n + k.val) * (n - 1) + (n - 1) := Nat.add_lt_add_left (by omega) _
              _ = (i.val * n + k.val + 1) * (n - 1) := by ring
              _ ≤ n ^ 2 * (n - 1) := Nat.mul_le_mul_right (n - 1) hik_lt
          show 2 * n ^ 2 + n ^ 3 + (i.val * n + k.val) * (n - 1) + (n - 2) <
            2 * n ^ 2 + n ^ 3 + n ^ 2 * (n - 1)
          omega⟩ := by
      apply Fin.ext
      simp only [C, schoolbookTropicalCircuit, hn1, ↓reduceDIte]
    change C.eval A B (C.out i k) = _
    rw [hout]
    unfold TropicalCircuit.eval
    rw [hchain (n - 2) (by omega) _]
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val ≤ n - 2 + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    simp only [minPlusMulInt, hfilt]

/-! ### Section 1B — Exact Unrestricted `n³` Monotone Arithmetic `(+, ×)` Circuit Lower Bound Over `ℕ` (Schnorr 1976 / Jerrum–Snir 1982) -/

/-- Exact matrix multiplication over `ℕ`. -/
def matMulNat {n : ℕ} (A B : Fin n → Fin n → ℕ) (i k : Fin n) : ℕ :=
  ∑ j : Fin n, A i j * B j k

/-- Single gate in a straight-line monotone arithmetic `(+, ×)` DAG over `ℕ`.
Arbitrary nonnegative integer constants `const c` and positive scalar multiplications `scale w c`
are FREE (do not count toward `mulCount` or `addCount`). -/
inductive MonoArithGate (n : ℕ) (idx : ℕ) where
  | varA (i j : Fin n)
  | varB (j k : Fin n)
  | const (c : ℕ)
  | scale (w : Fin idx) (c : ℕ)
  | addGate (l r : Fin idx)
  | mulGate (l r : Fin idx)

structure MonoArithCircuit (n : ℕ) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, MonoArithGate n g.val
  out : Fin n → Fin n → Fin numGates

def MonoArithCircuit.evalAux {n : ℕ} (C : MonoArithCircuit n)
    (A B : Fin n → Fin n → ℕ) : ∀ (g : ℕ), g < C.numGates → ℕ
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => A i j
    | .varB j k => B j k
    | .const c => c
    | .scale w c => c * C.evalAux A B w.val (Nat.lt_trans w.isLt hg)
    | .addGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) +
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
    | .mulGate l r =>
      C.evalAux A B l.val (Nat.lt_trans l.isLt hg) *
      C.evalAux A B r.val (Nat.lt_trans r.isLt hg)
termination_by g => g

def MonoArithCircuit.eval {n : ℕ} (C : MonoArithCircuit n)
    (A B : Fin n → Fin n → ℕ) (g : Fin C.numGates) : ℕ :=
  C.evalAux A B g.val g.isLt

def MonoArithCircuit.isMulGate {n : ℕ} (C : MonoArithCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .mulGate _ _ => true
  | _ => false

def MonoArithCircuit.isAddGate {n : ℕ} (C : MonoArithCircuit n) (g : Fin C.numGates) : Bool :=
  match C.gates g with
  | .addGate _ _ => true
  | _ => false

def MonoArithCircuit.mulCount {n : ℕ} (C : MonoArithCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isMulGate g = true)).card

def MonoArithCircuit.addCount {n : ℕ} (C : MonoArithCircuit n) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true)).card

def MonoArithCircuit.ComputesMM {n : ℕ} (C : MonoArithCircuit n) : Prop :=
  ∀ (A B : Fin n → Fin n → ℕ) (i k : Fin n),
    C.eval A B (C.out i k) = matMulNat A B i k

/-- Monomial evaluation `∏_v x(v)^{u(v)}` over `ℕ`. -/
def evalMonoNat {n : ℕ} (u : ExpVec n) (A B : Fin n → Fin n → ℕ) : ℕ :=
  ∏ v : MatVar n, (match v with | Sum.inl (i, j) => A i j | Sum.inr (j, k) => B j k) ^ (u v)

lemma evalMonoNat_zero {n : ℕ} (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (0 : ExpVec n) A B = 1 := by
  simp [evalMonoNat]

lemma evalMonoNat_add {n : ℕ} (u v : ExpVec n) (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (u + v) A B = evalMonoNat u A B * evalMonoNat v A B := by
  simp only [evalMonoNat, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma evalMonoNat_unitA {n : ℕ} (i j : Fin n) (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (unitExp (Sum.inl (i, j))) A B = A i j := by
  unfold evalMonoNat
  rw [Finset.prod_eq_single (Sum.inl (i, j))]
  · simp [unitExp]
  · intro v _ hv; simp [unitExp, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalMonoNat_unitB {n : ℕ} (j k : Fin n) (A B : Fin n → Fin n → ℕ) :
    evalMonoNat (unitExp (Sum.inr (j, k))) A B = B j k := by
  unfold evalMonoNat
  rw [Finset.prod_eq_single (Sum.inr (j, k))]
  · simp [unitExp]
  · intro v _ hv; simp [unitExp, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalMonoNat_const_all {n : ℕ} (u : ExpVec n) (M : ℕ) :
    evalMonoNat u (fun _ _ => M) (fun _ _ => M) = M ^ expDeg u := by
  unfold evalMonoNat expDeg
  have h1 : ∀ v : MatVar n,
      (match v with | Sum.inl (i, j) => (fun _ _ : Fin n => M) i j | Sum.inr (j, k) => (fun _ _ : Fin n => M) j k) ^ u v = M ^ u v := by
    intro v; cases v <;> rfl
  simp only [h1, Finset.prod_pow_eq_pow_sum]

/-- Exact positive-coefficient monomial support of each gate in a monotone arithmetic circuit
over `ℕ` (zero cancellation and zero zero-divisors!). -/
noncomputable def MonoArithCircuit.suppExpAux {n : ℕ} (C : MonoArithCircuit n) :
    ∀ (g : ℕ), g < C.numGates → Finset (ExpVec n)
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .varA i j => {unitExp (Sum.inl (i, j))}
    | .varB j k => {unitExp (Sum.inr (j, k))}
    | .const c => if c = 0 then ∅ else {0}
    | .scale w c => if c = 0 then ∅ else C.suppExpAux w.val (Nat.lt_trans w.isLt hg)
    | .addGate l r =>
      C.suppExpAux l.val (Nat.lt_trans l.isLt hg) ∪
      C.suppExpAux r.val (Nat.lt_trans r.isLt hg)
    | .mulGate l r =>
      ((C.suppExpAux l.val (Nat.lt_trans l.isLt hg)) ×ˢ
       (C.suppExpAux r.val (Nat.lt_trans r.isLt hg))).image (fun p => p.1 + p.2)
termination_by g => g

noncomputable def MonoArithCircuit.suppExp {n : ℕ} (C : MonoArithCircuit n)
    (g : Fin C.numGates) : Finset (ExpVec n) :=
  C.suppExpAux g.val g.isLt

/-- Exact positive-monomial expansion invariant for monotone arithmetic circuits over `ℕ`:
for every gate `g`, every monomial in `suppExp g` lower-bounds `eval g`, and `eval g = 0`
whenever all monomials in `suppExp g` evaluate to `0`. -/
lemma MonoArithCircuit.suppExp_spec {n : ℕ} (C : MonoArithCircuit n) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (∀ (A B : Fin n → Fin n → ℕ) (u : ExpVec n),
        u ∈ C.suppExpAux g hg → evalMonoNat u A B ≤ C.evalAux A B g hg) ∧
      (∀ (A B : Fin n → Fin n → ℕ),
        (∀ u ∈ C.suppExpAux g hg, evalMonoNat u A B = 0) → C.evalAux A B g hg = 0) := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    unfold MonoArithCircuit.suppExpAux MonoArithCircuit.evalAux
    cases hgate : C.gates ⟨g, hg⟩ with
    | varA i j =>
      constructor
      · intro A B u hu
        simp only [Finset.mem_singleton] at hu; subst hu
        rw [evalMonoNat_unitA]
      · intro A B hz
        have h1 := hz _ (Finset.mem_singleton_self _)
        rwa [evalMonoNat_unitA] at h1
    | varB j k =>
      constructor
      · intro A B u hu
        simp only [Finset.mem_singleton] at hu; subst hu
        rw [evalMonoNat_unitB]
      · intro A B hz
        have h1 := hz _ (Finset.mem_singleton_self _)
        rwa [evalMonoNat_unitB] at h1
    | const c =>
      by_cases hc : c = 0
      · subst hc; simp
      · simp only [hc, ↓reduceIte]
        constructor
        · intro A B u hu
          simp only [Finset.mem_singleton] at hu; subst hu
          rw [evalMonoNat_zero]; omega
        · intro A B hz
          have h1 := hz 0 (Finset.mem_singleton_self 0)
          rw [evalMonoNat_zero] at h1; omega
    | scale w c =>
      have hw := ih w.val w.isLt (Nat.lt_trans w.isLt hg)
      by_cases hc : c = 0
      · subst hc; simp
      · simp only [hc, ↓reduceIte]
        constructor
        · intro A B u hu
          have hle := hw.1 A B u hu
          calc evalMonoNat u A B = 1 * evalMonoNat u A B := (one_mul _).symm
            _ ≤ c * C.evalAux A B w.val (Nat.lt_trans w.isLt hg) :=
                Nat.mul_le_mul (by omega) hle
        · intro A B hz
          rw [hw.2 A B hz, mul_zero]
    | addGate l r =>
      have hl := ih l.val l.isLt (Nat.lt_trans l.isLt hg)
      have hr := ih r.val r.isLt (Nat.lt_trans r.isLt hg)
      dsimp only
      constructor
      · intro A B u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact le_trans (hl.1 A B u h1) (Nat.le_add_right _ _)
        · exact le_trans (hr.1 A B u h2) (Nat.le_add_left _ _)
      · intro A B hz
        rw [hl.2 A B (fun u hu => hz u (Finset.mem_union_left _ hu)),
            hr.2 A B (fun u hu => hz u (Finset.mem_union_right _ hu)), add_zero]
    | mulGate l r =>
      have hl := ih l.val l.isLt (Nat.lt_trans l.isLt hg)
      have hr := ih r.val r.isLt (Nat.lt_trans r.isLt hg)
      dsimp only
      constructor
      · intro A B u hu
        rcases Finset.mem_image.mp hu with ⟨⟨u₁, u₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [evalMonoNat_add]
        exact Nat.mul_le_mul (hl.1 A B u₁ h1) (hr.1 A B u₂ h2)
      · intro A B hz
        by_cases hlz : ∀ u₁ ∈ C.suppExpAux l.val (Nat.lt_trans l.isLt hg), evalMonoNat u₁ A B = 0
        · rw [hl.2 A B hlz, zero_mul]
        · push Not at hlz
          rcases hlz with ⟨u₁, hu₁, hne1⟩
          have hrz : ∀ u₂ ∈ C.suppExpAux r.val (Nat.lt_trans r.isLt hg), evalMonoNat u₂ A B = 0 := by
            intro u₂ hu₂
            have hmul0 := hz (u₁ + u₂)
              (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩)
            rw [evalMonoNat_add] at hmul0
            rcases Nat.mul_eq_zero.mp hmul0 with h1 | h2
            · exact absurd h1 hne1
            · exact h2
          rw [hr.2 A B hrz, mul_zero]

/-- Exact monomial-support characterization of ANY unrestricted monotone arithmetic circuit
computing `MM_n` over `ℕ`: `suppExp (C.out i k) = targetExpSet i k`. -/
theorem MonoArithCircuit.out_suppExp_eq {n : ℕ} (C : MonoArithCircuit n)
    (hC : C.ComputesMM) (i k : Fin n) :
    C.suppExp (C.out i k) = targetExpSet i k := by
  have hspec := C.suppExp_spec (C.out i k).val (C.out i k).isLt
  have hsound : ∀ u ∈ C.suppExp (C.out i k), u ∈ targetExpSet i k := by
    intro u hu
    -- 1. Total degree ≤ 2 (evaluating at all-M with M = n + 1)
    have hdeg_le2 : expDeg u ≤ 2 := by
      let M : ℕ := n + 1
      have hle := hspec.1 (fun _ _ => M) (fun _ _ => M) u hu
      change evalMonoNat u (fun _ _ => M) (fun _ _ => M) ≤ C.eval (fun _ _ => M) (fun _ _ => M) (C.out i k) at hle
      rw [hC, evalMonoNat_const_all] at hle
      have hmat : matMulNat (fun _ _ => M) (fun _ _ => M) i k = n * (M * M) := by
        simp [matMulNat]
      rw [hmat] at hle
      by_contra hgt
      have hge3 : 3 ≤ expDeg u := by omega
      have hpow : M ^ 3 ≤ M ^ expDeg u := Nat.pow_le_pow_right (by omega) hge3
      have hstrict : n * (M * M) < M ^ 3 := by
        have h3 : M ^ 3 = M * (M * M) := by ring
        rw [h3]
        exact Nat.mul_lt_mul_of_pos_right (by omega : n < M) (by positivity)
      omega
    -- 2. At least one A-var and one B-var (setting A=0,B=1 and A=1,B=0)
    have hA_pos : 0 < ∑ p : Fin n × Fin n, u (Sum.inl p) := by
      by_contra h0
      have hz : ∀ p : Fin n × Fin n, u (Sum.inl p) = 0 := by
        intro p
        have hle : u (Sum.inl p) ≤ ∑ q : Fin n × Fin n, u (Sum.inl q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inl q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        omega
      have hle := hspec.1 (fun _ _ => 0) (fun _ _ => 1) u hu
      change evalMonoNat u (fun _ _ => 0) (fun _ _ => 1) ≤ C.eval (fun _ _ => 0) (fun _ _ => 1) (C.out i k) at hle
      rw [hC] at hle
      have hm0 : matMulNat (fun _ _ => 0) (fun _ _ => 1) i k = 0 := by simp [matMulNat]
      have hev1 : evalMonoNat u (fun _ _ => 0) (fun _ _ => 1) = 1 := by
        unfold evalMonoNat
        apply Finset.prod_eq_one
        intro v _
        cases v with
        | inl p => rw [hz p]; simp
        | inr p => simp
      rw [hm0, hev1] at hle; omega
    have hB_pos : 0 < ∑ p : Fin n × Fin n, u (Sum.inr p) := by
      by_contra h0
      have hz : ∀ p : Fin n × Fin n, u (Sum.inr p) = 0 := by
        intro p
        have hle : u (Sum.inr p) ≤ ∑ q : Fin n × Fin n, u (Sum.inr q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inr q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        omega
      have hle := hspec.1 (fun _ _ => 1) (fun _ _ => 0) u hu
      change evalMonoNat u (fun _ _ => 1) (fun _ _ => 0) ≤ C.eval (fun _ _ => 1) (fun _ _ => 0) (C.out i k) at hle
      rw [hC] at hle
      have hm0 : matMulNat (fun _ _ => 1) (fun _ _ => 0) i k = 0 := by simp [matMulNat]
      have hev1 : evalMonoNat u (fun _ _ => 1) (fun _ _ => 0) = 1 := by
        unfold evalMonoNat
        apply Finset.prod_eq_one
        intro v _
        cases v with
        | inl p => simp
        | inr p => rw [hz p]; simp
      rw [hm0, hev1] at hle; omega
    -- 3. Combine with expDeg u ≤ 2: ∑ A = 1 and ∑ B = 1!
    have hsplit : expDeg u = (∑ p : Fin n × Fin n, u (Sum.inl p)) +
        (∑ p : Fin n × Fin n, u (Sum.inr p)) := by
      unfold expDeg; exact Fintype.sum_sum_type _
    have hA_eq1 : ∑ p : Fin n × Fin n, u (Sum.inl p) = 1 := by omega
    have hB_eq1 : ∑ p : Fin n × Fin n, u (Sum.inr p) = 1 := by omega
    -- 4. Extract unique pA = (i₁, j₁) and unique pB = (j₂, k₂)
    have hexA : ∃ pA : Fin n × Fin n, u (Sum.inl pA) = 1 ∧ ∀ q, q ≠ pA → u (Sum.inl q) = 0 := by
      have hex : ∃ pA, 0 < u (Sum.inl pA) := by
        by_contra hall; push Not at hall
        have hz : ∑ q : Fin n × Fin n, u (Sum.inl q) = 0 :=
          Finset.sum_eq_zero (fun q _ => Nat.eq_zero_of_le_zero (hall q))
        omega
      rcases hex with ⟨pA, hpA⟩
      refine ⟨pA, ?_, ?_⟩
      · have hle : u (Sum.inl pA) ≤ ∑ q : Fin n × Fin n, u (Sum.inl q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inl q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ pA)
        omega
      · intro q hq
        have hle : ∑ x ∈ ({pA, q} : Finset (Fin n × Fin n)), u (Sum.inl x) ≤
            ∑ x : Fin n × Fin n, u (Sum.inl x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hq)] at hle; omega
    have hexB : ∃ pB : Fin n × Fin n, u (Sum.inr pB) = 1 ∧ ∀ q, q ≠ pB → u (Sum.inr q) = 0 := by
      have hex : ∃ pB, 0 < u (Sum.inr pB) := by
        by_contra hall; push Not at hall
        have hz : ∑ q : Fin n × Fin n, u (Sum.inr q) = 0 :=
          Finset.sum_eq_zero (fun q _ => Nat.eq_zero_of_le_zero (hall q))
        omega
      rcases hex with ⟨pB, hpB⟩
      refine ⟨pB, ?_, ?_⟩
      · have hle : u (Sum.inr pB) ≤ ∑ q : Fin n × Fin n, u (Sum.inr q) :=
          Finset.single_le_sum (f := fun q => u (Sum.inr q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ pB)
        omega
      · intro q hq
        have hle : ∑ x ∈ ({pB, q} : Finset (Fin n × Fin n)), u (Sum.inr x) ≤
            ∑ x : Fin n × Fin n, u (Sum.inr x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hq)] at hle; omega
    rcases hexA with ⟨⟨i₁, j₁⟩, hA1, hA0⟩
    rcases hexB with ⟨⟨j₂, k₂⟩, hB1, hB0⟩
    -- 5. Test single-entry matrices E_{i₁, j₁} and E_{j₂, k₂}: must give matMulNat i k ≥ 1!
    let A : Fin n → Fin n → ℕ := fun a b => if a = i₁ ∧ b = j₁ then 1 else 0
    let B : Fin n → Fin n → ℕ := fun b d => if b = j₂ ∧ d = k₂ then 1 else 0
    have hle := hspec.1 A B u hu
    change evalMonoNat u A B ≤ C.eval A B (C.out i k) at hle
    rw [hC] at hle
    have hev1 : evalMonoNat u A B = 1 := by
      unfold evalMonoNat
      apply Finset.prod_eq_one
      intro v _
      cases v with
      | inl q =>
        by_cases hq : q = (i₁, j₁)
        · subst hq; simp [A, hA1]
        · rw [hA0 q hq]; simp
      | inr q =>
        by_cases hq : q = (j₂, k₂)
        · subst hq; simp [B, hB1]
        · rw [hB0 q hq]; simp
    rw [hev1] at hle
    have hpos : ∃ j : Fin n, 0 < A i j * B j k := by
      by_contra hall; push Not at hall
      have hz : matMulNat A B i k = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
      omega
    rcases hpos with ⟨j, hj⟩
    have hAi : A i j = 1 := by
      by_contra hne
      have h0 : A i j = 0 := by simp only [A] at hne ⊢; split_ifs at hne ⊢ <;> omega
      rw [h0, zero_mul] at hj; omega
    have hBk : B j k = 1 := by
      by_contra hne
      have h0 : B j k = 0 := by simp only [B] at hne ⊢; split_ifs at hne ⊢ <;> omega
      rw [h0, mul_zero] at hj; omega
    have ⟨hi_eq, hj1_eq⟩ : i = i₁ ∧ j = j₁ := by
      simp only [A] at hAi
      split_ifs at hAi with h
      exact h
    have ⟨hj2_eq, hk_eq⟩ : j = j₂ ∧ k = k₂ := by
      simp only [B] at hBk
      split_ifs at hBk with h
      exact h
    rw [mem_targetExpSet_iff]
    refine ⟨j, ?_⟩
    funext v
    cases v with
    | inl q =>
      rcases q with ⟨a, b⟩; rw [prodExp_apply_inl]
      by_cases hq : (a, b) = (i, j)
      · rw [hq, hi_eq, hj1_eq]; simp [hA1]
      · have hq' : (a, b) ≠ (i₁, j₁) := by rwa [← hi_eq, ← hj1_eq]
        simp [hA0 _ hq', hq]
    | inr q =>
      rcases q with ⟨b, d⟩; rw [prodExp_apply_inr]
      by_cases hq : (b, d) = (j, k)
      · rw [hq, hj2_eq, hk_eq]; simp [hB1]
      · have hq' : (b, d) ≠ (j₂, k₂) := by rwa [← hj2_eq, ← hk_eq]
        simp [hB0 _ hq', hq]
  ext u
  constructor
  · exact hsound u
  · intro hu
    rcases mem_targetExpSet_iff.mp hu with ⟨j, rfl⟩
    let A : Fin n → Fin n → ℕ := fun a b => if a = i ∧ b = j then 1 else 0
    let B : Fin n → Fin n → ℕ := fun b d => if b = j ∧ d = k then 1 else 0
    have hmat1 : matMulNat A B i k = 1 := by
      unfold matMulNat
      rw [Finset.sum_eq_single j]
      · simp [A, B]
      · intro j' _ hj'; simp [A, B, hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hex : ∃ u' ∈ C.suppExp (C.out i k), evalMonoNat u' A B ≠ 0 := by
      by_contra hall; push Not at hall
      have hz := hspec.2 A B hall
      change C.eval A B (C.out i k) = 0 at hz
      rw [hC, hmat1] at hz; omega
    rcases hex with ⟨u', hu', hne0⟩
    rcases mem_targetExpSet_iff.mp (hsound u' hu') with ⟨j', rfl⟩
    have hj_eq : j' = j := by
      by_contra hne
      have hev0 : evalMonoNat (prodExp i j' k) A B = 0 := by
        rw [prodExp, evalMonoNat_add, evalMonoNat_unitA, evalMonoNat_unitB]
        simp [A, hne]
      exact hne0 hev0
    subst hj_eq
    exact hu'

/-- Support-propagating reachability in a monotone arithmetic circuit DAG: directed paths excluding
zero scalings (`c = 0`) and multiplication edges whose sibling gate has empty exponent support. -/
inductive MonoArithCircuit.FeedsInto {n : ℕ} (C : MonoArithCircuit n) :
    Fin C.numGates → Fin C.numGates → Prop where
  | refl (g : Fin C.numGates) : C.FeedsInto g g
  | step_scale {u g : Fin C.numGates} {w : Fin g.val} {c : ℕ}
      (hg : C.gates g = .scale w c) (hc : c ≠ 0)
      (h : C.FeedsInto u ⟨w.val, Nat.lt_trans w.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_add_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .addGate l r)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g
  | step_mul_l {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .mulGate l r)
      (hr : (C.suppExp ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩).Nonempty)
      (h : C.FeedsInto u ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩) : C.FeedsInto u g
  | step_mul_r {u g : Fin C.numGates} {l r : Fin g.val}
      (hg : C.gates g = .mulGate l r)
      (hl : (C.suppExp ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩).Nonempty)
      (h : C.FeedsInto u ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩) : C.FeedsInto u g

lemma MonoArithCircuit.feedsInto_trans {n : ℕ} (C : MonoArithCircuit n)
    {a b c : Fin C.numGates} (h1 : C.FeedsInto a b) (h2 : C.FeedsInto b c) :
    C.FeedsInto a c := by
  induction h2 with
  | refl => exact h1
  | step_scale hg hc _ ih => exact .step_scale hg hc ih
  | step_add_l hg _ ih => exact .step_add_l hg ih
  | step_add_r hg _ ih => exact .step_add_r hg ih
  | step_mul_l hg hr _ ih => exact .step_mul_l hg hr ih
  | step_mul_r hg hl _ ih => exact .step_mul_r hg hl ih

lemma MonoArithCircuit.suppExp_shift_of_feedsInto {n : ℕ} (C : MonoArithCircuit n)
    {u v : Fin C.numGates} (h : C.FeedsInto u v) :
    ∃ d : ExpVec n, ∀ x ∈ C.suppExp u, x + d ∈ C.suppExp v := by
  induction h with
  | refl => exact ⟨0, fun x hx => by simpa using hx⟩
  | @step_scale g w c hg hc _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]; simp only [hc, ↓reduceIte]
    exact hd x hx
  | @step_add_l g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]; exact Finset.mem_union_left _ (hd x hx)
  | @step_add_r g l r hg _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨d, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]; exact Finset.mem_union_right _ (hd x hx)
  | @step_mul_l g l r hg hr _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases hr with ⟨yr, hyr⟩
    refine ⟨d + yr, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]
    exact Finset.mem_image.mpr ⟨(x + d, yr), Finset.mem_product.mpr ⟨hd x hx, hyr⟩, by simp [add_assoc]⟩
  | @step_mul_r g l r hg hl _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases hl with ⟨yl, hyl⟩
    refine ⟨d + yl, fun x hx => ?_⟩
    unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
    rw [hg]
    exact Finset.mem_image.mpr ⟨(yl, x + d), Finset.mem_product.mpr ⟨hyl, hd x hx⟩, by simp [add_comm, add_left_comm]⟩

/-- **Jerrum–Snir (1982, §4.1) Exact `n³` Monotone Arithmetic Multiplication Lower Bound:**
EVERY unrestricted monotone arithmetic `(+, ×)` circuit over `ℕ` computing `MM_n` requires
**at least `n³` binary `×` gates** (even with arbitrary free constants & free scalar multiplications!). -/
theorem mm_monotone_arith_mul_ge_cube {n : ℕ} (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : n ^ 3 ≤ C.mulCount := by
  have hex_gate : ∀ (i j k : Fin n),
      ∃ g : Fin C.numGates, C.isMulGate g = true ∧ C.suppExp g = {prodExp i j k} := by
    intro i j k
    let P (m : ℕ) : Prop :=
      ∃ hm : m < C.numGates, C.FeedsInto ⟨m, hm⟩ (C.out i k) ∧
        prodExp i j k ∈ C.suppExp ⟨m, hm⟩
    have hex : ∃ m : ℕ, P m := by
      refine ⟨(C.out i k).val, (C.out i k).isLt, .refl _, ?_⟩
      rw [C.out_suppExp_eq hC i k, mem_targetExpSet_iff]; exact ⟨j, rfl⟩
    let m₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨hm₀, hfeeds, hmem⟩
    let g₀ : Fin C.numGates := ⟨m₀, hm₀⟩
    have hmin_m₀ : ∀ m' < m₀, ¬ P m' := fun m' hlt => Nat.find_min hex hlt
    have hsub_target : C.suppExp g₀ ⊆ targetExpSet i k := by
      rcases C.suppExp_shift_of_feedsInto hfeeds with ⟨d, hd⟩
      have hd0 : d = 0 := by
        have hmd := hd (prodExp i j k) hmem
        rw [C.out_suppExp_eq hC i k, mem_targetExpSet_iff] at hmd
        rcases hmd with ⟨j', hj'⟩
        have hdeg : expDeg (prodExp i j k + d) = 2 := by rw [hj', expDeg_prodExp]
        rw [expDeg_add, expDeg_prodExp] at hdeg
        exact (expDeg_eq_zero_iff d).mp (by omega)
      intro x hx
      have hxd := hd x hx
      rw [hd0, add_zero, C.out_suppExp_eq hC i k] at hxd
      exact hxd
    have hmem_g₀ : prodExp i j k ∈ C.suppExp g₀ := hmem
    cases hgate : C.gates g₀ with
    | varA a b =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀; simp only [Finset.mem_singleton] at hmem_g₀
      have hd := congrArg expDeg hmem_g₀; simp [expDeg_unitExp, expDeg_prodExp] at hd
    | varB b d =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀; simp only [Finset.mem_singleton] at hmem_g₀
      have hd := congrArg expDeg hmem_g₀; simp [expDeg_unitExp, expDeg_prodExp] at hd
    | const c =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀
      by_cases hc : c = 0
      · simp [hc] at hmem_g₀
      · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hmem_g₀
        have hd := congrArg expDeg hmem_g₀; simp [expDeg_zero, expDeg_prodExp] at hd
    | scale w c =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀
      by_cases hc : c = 0
      · simp [hc] at hmem_g₀
      · simp only [hc, ↓reduceIte] at hmem_g₀
        exact hmin_m₀ w.val w.isLt ⟨Nat.lt_trans w.isLt hm₀,
          C.feedsInto_trans (.step_scale hgate hc (.refl _)) hfeeds, hmem_g₀⟩
    | addGate l r =>
      exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
      change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
      rw [hgate] at hmem_g₀
      rcases Finset.mem_union.mp hmem_g₀ with hl | hr
      · exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_add_l hgate (.refl _)) hfeeds, hl⟩
      · exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_add_r hgate (.refl _)) hfeeds, hr⟩
    | mulGate l r =>
      let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hm₀⟩
      let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hm₀⟩
      have hmem' : prodExp i j k ∈ ((C.suppExp gl) ×ˢ (C.suppExp gr)).image (fun p => p.1 + p.2) := by
        unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hmem_g₀
        change prodExp i j k ∈ match C.gates g₀ with | _ => _ at hmem_g₀
        rw [hgate] at hmem_g₀; exact hmem_g₀
      rcases Finset.mem_image.mp hmem' with ⟨⟨u₀, v₀⟩, hp₀, huv₀⟩
      rcases Finset.mem_product.mp hp₀ with ⟨hu₀, hv₀⟩
      have hgl_ne : (C.suppExp gl).Nonempty := ⟨u₀, hu₀⟩
      have hgr_ne : (C.suppExp gr).Nonempty := ⟨v₀, hv₀⟩
      have hsub_mul : ∀ u ∈ C.suppExp gl, ∀ v ∈ C.suppExp gr, u + v ∈ targetExpSet i k := by
        intro u hu v hv
        apply hsub_target
        unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
        rw [hgate]
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
      have hgl0 : C.suppExp gl ≠ {0} := by
        intro h0
        have hu0 : u₀ = 0 := by rw [h0, Finset.mem_singleton] at hu₀; exact hu₀
        have hv_eq : v₀ = prodExp i j k := by simpa [hu0] using huv₀
        exact hmin_m₀ r.val r.isLt ⟨Nat.lt_trans r.isLt hm₀,
          C.feedsInto_trans (.step_mul_r hgate hgl_ne (.refl _)) hfeeds, hv_eq ▸ hv₀⟩
      have hgr0 : C.suppExp gr ≠ {0} := by
        intro h0
        have hv0 : v₀ = 0 := by rw [h0, Finset.mem_singleton] at hv₀; exact hv₀
        have hu_eq : u₀ = prodExp i j k := by simpa [hv0] using huv₀
        exact hmin_m₀ l.val l.isLt ⟨Nat.lt_trans l.isLt hm₀,
          C.feedsInto_trans (.step_mul_l hgate hgr_ne (.refl _)) hfeeds, hu_eq ▸ hu₀⟩
      rcases sum_subset_targetExpSet_singleton hgl_ne hgr_ne hgl0 hgr0 hsub_mul with ⟨j₀, hj₀⟩
      have hsing : C.suppExp g₀ = {prodExp i j₀ k} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hx
          rw [hgate] at hx
          rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
          exact hj₀ u hu v hv
        · rintro rfl
          unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux
          rw [hgate]
          exact Finset.mem_image.mpr ⟨(u₀, v₀), Finset.mem_product.mpr ⟨hu₀, hv₀⟩, hj₀ u₀ hu₀ v₀ hv₀⟩
      have hj_eq : prodExp i j k = prodExp i j₀ k := by
        rw [hsing, Finset.mem_singleton] at hmem; exact hmem
      exact ⟨g₀, by simp [MonoArithCircuit.isMulGate, hgate], by rw [hsing, ← hj_eq]⟩
  let φ : Fin n × Fin n × Fin n → Fin C.numGates :=
    fun t => Classical.choose (hex_gate t.1 t.2.1 t.2.2)
  have hφ_maps : ∀ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
      φ t ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isMulGate g = true) := by
    intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hex_gate t.1 t.2.1 t.2.2)).1⟩
  have hφ_inj : Set.InjOn φ ((Finset.univ : Finset (Fin n × Fin n × Fin n)) : Set _) := by
    intro t₁ _ t₂ _ heq
    have hs1 := (Classical.choose_spec (hex_gate t₁.1 t₁.2.1 t₁.2.2)).2
    have hs2 := (Classical.choose_spec (hex_gate t₂.1 t₂.2.1 t₂.2.2)).2
    change C.suppExp (φ t₁) = {prodExp t₁.1 t₁.2.1 t₁.2.2} at hs1
    change C.suppExp (φ t₂) = {prodExp t₂.1 t₂.2.1 t₂.2.2} at hs2
    rw [heq] at hs1
    obtain ⟨hi, hj, hk⟩ := prodExp_injective (Finset.singleton_injective (hs1.symm.trans hs2))
    exact Prod.ext hi (Prod.ext hj hk)
  have hcard := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  simpa [MonoArithCircuit.mulCount, pow_three, mul_assoc] using hcard

/-- **Schnorr (1976, Theorem 4.3) Exact `n²(n - 1)` Monotone Arithmetic Addition Lower Bound:**
EVERY unrestricted monotone arithmetic `(+, ×)` circuit over `ℕ` computing `MM_n` requires
**at least `n² * (n - 1)` binary `+` gates**. -/
theorem mm_monotone_arith_add_ge {n : ℕ} (hn : 0 < n) (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : n ^ 2 * (n - 1) ≤ C.addCount := by
  let M (i k : Fin n) : Finset (Fin C.numGates) :=
    Finset.univ.filter (fun g : Fin C.numGates =>
      C.isAddGate g = true ∧ (C.suppExp g).Nonempty ∧ C.suppExp g ⊆ targetExpSet i k)
  have hdisj : ∀ (p₁ p₂ : Fin n × Fin n), p₁ ≠ p₂ → Disjoint (M p₁.1 p₁.2) (M p₂.1 p₂.2) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    rcases hg1.2.1 with ⟨u, hu⟩
    exact Finset.disjoint_left.mp (targetExpSet_disjoint hne) (hg1.2.2 hu) (hg2.2.2 hu)
  have hM_ge : ∀ i k : Fin n, n - 1 ≤ (M i k).card := by
    intro i k
    let idxOf (u : ExpVec n) : Fin n :=
      if h : u ∈ targetExpSet i k then Classical.choose (mem_targetExpSet_iff.mp h) else ⟨0, hn⟩
    have hidx_prod : ∀ j : Fin n, idxOf (prodExp i j k) = j := by
      intro j
      have hmem : prodExp i j k ∈ targetExpSet i k := mem_targetExpSet_iff.mpr ⟨j, rfl⟩
      simp only [idxOf, hmem, ↓reduceDIte]
      exact (prodExp_injective (Classical.choose_spec (mem_targetExpSet_iff.mp hmem))).2.1.symm
    let edgeOf (g : Fin C.numGates) : Fin n × Fin n :=
      match C.gates g with
      | .addGate l r =>
        let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt g.isLt⟩
        let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt g.isLt⟩
        if h : (C.suppExp gl).Nonempty ∧ (C.suppExp gr).Nonempty then
          (idxOf (Classical.choose h.1), idxOf (Classical.choose h.2))
        else (⟨0, hn⟩, ⟨0, hn⟩)
      | _ => (⟨0, hn⟩, ⟨0, hn⟩)
    let es : List (Fin n × Fin n) := (M i k).toList.map edgeOf
    have hes_len : es.length = (M i k).card := by simp [es]
    have hclique : ∀ (g : ℕ) (hg : g < C.numGates),
        C.suppExp ⟨g, hg⟩ ⊆ targetExpSet i k →
        ∀ u ∈ C.suppExp ⟨g, hg⟩, ∀ v ∈ C.suppExp ⟨g, hg⟩,
          edgeReach es (idxOf u) (idxOf v) := by
      intro g
      induction g using Nat.strong_induction_on with
      | ind g ih =>
        intro hg hsub u hu v hv
        let gg : Fin C.numGates := ⟨g, hg⟩
        cases hgate : C.gates gg with
        | varA a b =>
          exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
          rw [hgate] at hu; simp only [Finset.mem_singleton] at hu
          rcases mem_targetExpSet_iff.mp (hsub (by unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate]; exact Finset.mem_singleton.mpr hu)) with ⟨j, hj⟩
          rw [hu] at hj; have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | varB b d =>
          exfalso; unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
          rw [hgate] at hu; simp only [Finset.mem_singleton] at hu
          rcases mem_targetExpSet_iff.mp (hsub (by unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate]; exact Finset.mem_singleton.mpr hu)) with ⟨j, hj⟩
          rw [hu] at hj; have hd := congrArg expDeg hj; simp [expDeg_unitExp, expDeg_prodExp] at hd
        | const c =>
          exfalso; dsimp only [gg] at hgate
          unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
          rw [hgate] at hu
          by_cases hc : c = 0
          · simp [hc] at hu
          · simp only [hc, ↓reduceIte, Finset.mem_singleton] at hu
            have hmem0 : (0 : ExpVec n) ∈ targetExpSet i k := by
              rw [← hu]; apply hsub
              unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate]
              simp [hc, hu]
            rcases mem_targetExpSet_iff.mp hmem0 with ⟨j, hj⟩
            have hd := congrArg expDeg hj; simp [expDeg_zero, expDeg_prodExp] at hd
        | scale w c =>
          by_cases hc : c = 0
          · exfalso; dsimp only [gg] at hgate
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu
            rw [hgate] at hu; simp [hc] at hu
          · have hsupp_eq : C.suppExp gg = C.suppExp ⟨w.val, Nat.lt_trans w.isLt hg⟩ := by
              have hgate' : C.gates ⟨g, hg⟩ = .scale w c := hgate
              unfold MonoArithCircuit.suppExp
              rw [MonoArithCircuit.suppExpAux, hgate']; simp [hc]
            rw [hsupp_eq] at hsub hu hv
            exact ih w.val w.isLt (Nat.lt_trans w.isLt hg) hsub u hu v hv
        | mulGate l r =>
          have hgate' : C.gates ⟨g, hg⟩ = .mulGate l r := hgate
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hu' : u ∈ ((C.suppExp gl) ×ˢ (C.suppExp gr)).image (fun p => p.1 + p.2) := by
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hu; rw [hgate'] at hu; exact hu
          have hv' : v ∈ ((C.suppExp gl) ×ˢ (C.suppExp gr)).image (fun p => p.1 + p.2) := by
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux at hv; rw [hgate'] at hv; exact hv
          rcases Finset.mem_image.mp hu' with ⟨⟨u₁, u₂⟩, hpu, rfl⟩
          rcases Finset.mem_product.mp hpu with ⟨hu₁, hu₂⟩
          rcases Finset.mem_image.mp hv' with ⟨⟨v₁, v₂⟩, hpv, rfl⟩
          rcases Finset.mem_product.mp hpv with ⟨hv₁, hv₂⟩
          have hsub_mul : ∀ x ∈ C.suppExp gl, ∀ y ∈ C.suppExp gr, x + y ∈ targetExpSet i k := by
            intro x hx y hy; apply hsub
            unfold MonoArithCircuit.suppExp MonoArithCircuit.suppExpAux; rw [hgate']
            exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
          by_cases hl0 : C.suppExp gl = {0}
          · have hsupp_eq : C.suppExp gg = C.suppExp gr := by
              ext x; constructor
              · intro hx; unfold MonoArithCircuit.suppExp at hx
                rw [MonoArithCircuit.suppExpAux, hgate'] at hx
                rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
                rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
                have ha0 : a = 0 := by
                  have ha' : a ∈ C.suppExp gl := ha
                  rw [hl0, Finset.mem_singleton] at ha'; exact ha'
                rw [ha0, zero_add]; exact hb
              · intro hx; unfold MonoArithCircuit.suppExp
                rw [MonoArithCircuit.suppExpAux, hgate']
                have h0l : (0 : ExpVec n) ∈ C.suppExp gl := by rw [hl0]; exact Finset.mem_singleton_self 0
                exact Finset.mem_image.mpr ⟨(0, x), Finset.mem_product.mpr ⟨h0l, hx⟩, zero_add x⟩
            rw [hsupp_eq] at hsub hu hv
            exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub _ hu _ hv
          · by_cases hr0 : C.suppExp gr = {0}
            · have hsupp_eq : C.suppExp gg = C.suppExp gl := by
                ext x; constructor
                · intro hx; unfold MonoArithCircuit.suppExp at hx
                  rw [MonoArithCircuit.suppExpAux, hgate'] at hx
                  rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
                  have hb0 : b = 0 := by
                    have hb' : b ∈ C.suppExp gr := hb
                    rw [hr0, Finset.mem_singleton] at hb'; exact hb'
                  rw [hb0, add_zero]; exact ha
                · intro hx; unfold MonoArithCircuit.suppExp
                  rw [MonoArithCircuit.suppExpAux, hgate']
                  have h0r : (0 : ExpVec n) ∈ C.suppExp gr := by rw [hr0]; exact Finset.mem_singleton_self 0
                  exact Finset.mem_image.mpr ⟨(x, 0), Finset.mem_product.mpr ⟨hx, h0r⟩, add_zero x⟩
              rw [hsupp_eq] at hsub hu hv
              exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub _ hu _ hv
            · rcases sum_subset_targetExpSet_singleton ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hl0 hr0 hsub_mul with ⟨j₀, hj₀⟩
              rw [hj₀ u₁ hu₁ u₂ hu₂, hj₀ v₁ hv₁ v₂ hv₂]
              exact edgeReach_refl es _
        | addGate l r =>
          have hgate' : C.gates ⟨g, hg⟩ = .addGate l r := hgate
          let gl : Fin C.numGates := ⟨l.val, Nat.lt_trans l.isLt hg⟩
          let gr : Fin C.numGates := ⟨r.val, Nat.lt_trans r.isLt hg⟩
          have hsupp_union : C.suppExp gg = C.suppExp gl ∪ C.suppExp gr := by
            unfold MonoArithCircuit.suppExp
            rw [MonoArithCircuit.suppExpAux, hgate']
          have hsub_l : C.suppExp gl ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_left) hsub
          have hsub_r : C.suppExp gr ⊆ targetExpSet i k :=
            Finset.Subset.trans (by rw [hsupp_union]; exact Finset.subset_union_right) hsub
          rw [hsupp_union, Finset.mem_union] at hu hv
          rcases hu with hul | hur <;> rcases hv with hvl | hvr
          · exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul v hvl
          · have hne : (C.suppExp gl).Nonempty ∧ (C.suppExp gr).Nonempty := ⟨⟨u, hul⟩, ⟨v, hvr⟩⟩
            have hmemM : gg ∈ M i k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MonoArithCircuit.isAddGate, hgate],
                ⟨u, by rw [hsupp_union]; exact Finset.mem_union_left _ hul⟩, hsub⟩
            have hedge : edgeOf gg ∈ es := List.mem_map.mpr ⟨gg, Finset.mem_toList.mpr hmemM, rfl⟩
            have hpair : (idxOf (Classical.choose hne.1), idxOf (Classical.choose hne.2)) ∈ es := by
              simpa [edgeOf, hgate, gl, gr, hne] using hedge
            exact edgeReach_trans es
              (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l u hul _ (Classical.choose_spec hne.1))
              (edgeReach_trans es (Relation.EqvGen.rel _ _ hpair)
                (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r _ (Classical.choose_spec hne.2) v hvr))
          · have hne : (C.suppExp gl).Nonempty ∧ (C.suppExp gr).Nonempty := ⟨⟨v, hvl⟩, ⟨u, hur⟩⟩
            have hmemM : gg ∈ M i k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MonoArithCircuit.isAddGate, hgate],
                ⟨v, by rw [hsupp_union]; exact Finset.mem_union_left _ hvl⟩, hsub⟩
            have hedge : edgeOf gg ∈ es := List.mem_map.mpr ⟨gg, Finset.mem_toList.mpr hmemM, rfl⟩
            have hpair : (idxOf (Classical.choose hne.1), idxOf (Classical.choose hne.2)) ∈ es := by
              simpa [edgeOf, hgate, gl, gr, hne] using hedge
            exact edgeReach_trans es
              (ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur _ (Classical.choose_spec hne.2))
              (edgeReach_trans es (edgeReach_symm es (Relation.EqvGen.rel _ _ hpair))
                (ih l.val l.isLt (Nat.lt_trans l.isLt hg) hsub_l _ (Classical.choose_spec hne.1) v hvl))
          · exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hsub_r u hur v hvr
    have hconn : ∀ a b : Fin n, edgeReach es a b := by
      intro a b
      have hEq := C.out_suppExp_eq hC i k
      have ha : prodExp i a k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨a, rfl⟩
      have hb : prodExp i b k ∈ C.suppExp (C.out i k) := by rw [hEq, mem_targetExpSet_iff]; exact ⟨b, rfl⟩
      simpa [hidx_prod] using hclique (C.out i k).val (C.out i k).isLt (by rw [hEq]) _ ha _ hb
    rw [← hes_len]
    exact connected_edge_list_length_ge es hconn
  have hbiUnion_sub :
      (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun p => M p.1 p.2) ⊆
      Finset.univ.filter (fun g : Fin C.numGates => C.isAddGate g = true) := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, _, hgp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hgp).2.1⟩
  have hcard_le := Finset.card_le_card hbiUnion_sub
  rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => hdisj p₁ p₂ hne)] at hcard_le
  have hsum_ge : n ^ 2 * (n - 1) ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card := by
    calc n ^ 2 * (n - 1)
        = ∑ _p : Fin n × Fin n, (n - 1) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      _ ≤ ∑ p : Fin n × Fin n, (M p.1 p.2).card :=
          Finset.sum_le_sum (fun p _ => hM_ge p.1 p.2)
  exact le_trans hsum_ge hcard_le

theorem mm_monotone_arith_total_ge {n : ℕ} (hn : 0 < n) (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : 2 * n ^ 3 - n ^ 2 ≤ C.mulCount + C.addCount := by
  have h1 := mm_monotone_arith_mul_ge_cube C hC
  have h2 := mm_monotone_arith_add_ge hn C hC
  have hpow : n ^ 3 = n ^ 2 * n := by ring
  have hsub : n ^ 2 * (n - 1) = n ^ 3 - n ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
  have hle : n ^ 2 ≤ n ^ 3 := by
    rw [hpow]; exact Nat.le_mul_of_pos_right _ hn
  omega

/-! ### Section 1C — Unrestricted Monotone Boolean `(∨, ∧)` Circuit Lower Bounds (`IP_n`, Vector-Matrix `1 × p × q`, & Formal-Monomial `BMM_n`) -/

/-- Boolean Matrix Multiplication `(A * B)_{ik} = ⋁_j (A_{ij} ∧ B_{jk})`. -/
def bmm {r p q : ℕ} (A : Fin r → Fin p → Bool) (B : Fin p → Fin q → Bool) (i : Fin r) (k : Fin q) : Bool :=
  Finset.univ.fold (· || ·) false (fun j : Fin p => A i j && B j k)

lemma bmm_eq_true_iff {r p q : ℕ} (A : Fin r → Fin p → Bool) (B : Fin p → Fin q → Bool)
    (i : Fin r) (k : Fin q) :
    bmm A B i k = true ↔ ∃ j : Fin p, A i j = true ∧ B j k = true := by
  unfold bmm
  suffices h : ∀ (s : Finset (Fin p)),
      s.fold (· || ·) false (fun j : Fin p => A i j && B j k) = true ↔
      ∃ j ∈ s, A i j = true ∧ B j k = true by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    simp only [Bool.or_eq_true, Bool.and_eq_true, ih, Finset.mem_insert, exists_eq_or_imp]

/-- Straight-line monotone Boolean `(∨, ∧)` circuit over an arbitrary input type `ι`,
with arbitrary fan-out, arbitrary depth, and free `false` / `true` constants. -/
inductive MonoBoolGate (ι : Type*) (idx : ℕ) where
  | input (v : ι)
  | const (b : Bool)
  | orGate (l r : Fin idx)
  | andGate (l r : Fin idx)

structure MonoBoolCircuit (ι : Type*) (outIdx : Type*) where
  numGates : ℕ
  gates : ∀ g : Fin numGates, MonoBoolGate ι g.val
  out : outIdx → Fin numGates

def MonoBoolCircuit.evalAux {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) : ∀ (g : ℕ), g < C.numGates → Bool
  | g, hg =>
    match C.gates ⟨g, hg⟩ with
    | .input v => x v
    | .const b => b
    | .orGate l r =>
      C.evalAux x l.val (Nat.lt_trans l.isLt hg) ||
      C.evalAux x r.val (Nat.lt_trans r.isLt hg)
    | .andGate l r =>
      C.evalAux x l.val (Nat.lt_trans l.isLt hg) &&
      C.evalAux x r.val (Nat.lt_trans r.isLt hg)
termination_by g => g

def MonoBoolCircuit.eval {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) (g : Fin C.numGates) : Bool :=
  C.evalAux x g.val g.isLt

def MonoBoolCircuit.isAndGate {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (g : Fin C.numGates) : Bool :=
  match C.gates g with | .andGate _ _ => true | _ => false

def MonoBoolCircuit.isOrGate {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (g : Fin C.numGates) : Bool :=
  match C.gates g with | .orGate _ _ => true | _ => false

def MonoBoolCircuit.andCount {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card

def MonoBoolCircuit.orCount {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx) : ℕ :=
  (Finset.univ.filter (fun g : Fin C.numGates => C.isOrGate g = true)).card

/-- Monotonicity of every wire of a monotone Boolean circuit. -/
lemma MonoBoolCircuit.eval_mono {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    {x y : ι → Bool} (hxy : ∀ v, x v = true → y v = true) :
    ∀ (g : ℕ) (hg : g < C.numGates), C.evalAux x g hg = true → C.evalAux y g hg = true := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg hx
    unfold MonoBoolCircuit.evalAux at hx ⊢
    cases hgate : C.gates ⟨g, hg⟩ with
    | input v => rw [hgate] at hx; exact hxy v hx
    | const b => rw [hgate] at hx; exact hx
    | orGate l r =>
      rw [hgate] at hx
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with hl | hr
      · left; exact ih l.val l.isLt (Nat.lt_trans l.isLt hg) hl
      · right; exact ih r.val r.isLt (Nat.lt_trans r.isLt hg) hr
    | andGate l r =>
      rw [hgate] at hx
      simp only [Bool.and_eq_true] at hx ⊢
      exact ⟨ih l.val l.isLt (Nat.lt_trans l.isLt hg) hx.1,
             ih r.val r.isLt (Nat.lt_trans r.isLt hg) hx.2⟩

/-- Substitute a single input variable `v₀` with constant `b₀` in a monotone circuit,
preserving `andCount` and `orCount`. -/
def MonoBoolCircuit.substVar {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) : MonoBoolCircuit ι outIdx where
  numGates := C.numGates
  gates := fun g =>
    match C.gates g with
    | .input v => if v = v₀ then .const b₀ else .input v
    | gt => gt
  out := C.out

lemma MonoBoolCircuit.evalAux_eq {ι outIdx : Type*} (C : MonoBoolCircuit ι outIdx)
    (x : ι → Bool) (g : ℕ) (hg : g < C.numGates) :
    C.evalAux x g hg =
      match C.gates ⟨g, hg⟩ with
      | .input v => x v
      | .const b => b
      | .orGate l r =>
        C.evalAux x l.val (Nat.lt_trans l.isLt hg) || C.evalAux x r.val (Nat.lt_trans r.isLt hg)
      | .andGate l r =>
        C.evalAux x l.val (Nat.lt_trans l.isLt hg) && C.evalAux x r.val (Nat.lt_trans r.isLt hg) := by
  rw [MonoBoolCircuit.evalAux]

lemma MonoBoolCircuit.substVar_eval {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) (x : ι → Bool) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (C.substVar v₀ b₀).evalAux x g hg = C.evalAux (Function.update x v₀ b₀) g hg := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    cases hgate : C.gates ⟨g, hg⟩ with
    | input v =>
      by_cases hv : v = v₀
      · subst hv
        have hg' : (C.substVar v b₀).gates ⟨g, hg⟩ = .const b₀ := by
          dsimp only [MonoBoolCircuit.substVar]; rw [hgate]; simp
        rw [(C.substVar v b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]; simp
      · have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .input v := by
          dsimp only [MonoBoolCircuit.substVar]; rw [hgate]; simp [hv]
        rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]
        simp [Function.update_of_ne hv]
    | const b =>
      have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .const b := by
        dsimp only [MonoBoolCircuit.substVar]; rw [hgate]
      rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]
    | orGate l r =>
      have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .orGate l r := by
        dsimp only [MonoBoolCircuit.substVar]; rw [hgate]
      rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]; dsimp only
      rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
    | andGate l r =>
      have hg' : (C.substVar v₀ b₀).gates ⟨g, hg⟩ = .andGate l r := by
        dsimp only [MonoBoolCircuit.substVar]; rw [hgate]
      rw [(C.substVar v₀ b₀).evalAux_eq x g hg, hg', C.evalAux_eq _ g hg, hgate]; dsimp only
      rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]

lemma MonoBoolCircuit.substVar_andCount {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) :
    (C.substVar v₀ b₀).andCount = C.andCount := by
  unfold MonoBoolCircuit.andCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isAndGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; by_cases hv : v = v₀ <;> simp [hv] at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isAndGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rfl

lemma MonoBoolCircuit.substVar_orCount {ι outIdx : Type*} [DecidableEq ι]
    (C : MonoBoolCircuit ι outIdx) (v₀ : ι) (b₀ : Bool) :
    (C.substVar v₀ b₀).orCount = C.orCount := by
  unfold MonoBoolCircuit.orCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isOrGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; by_cases hv : v = v₀ <;> simp [hv] at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
    | andGate _ _ => rw [hcg] at hg; simp at hg
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isOrGate at hg ⊢
    dsimp only [MonoBoolCircuit.substVar]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rfl
    | andGate _ _ => rw [hcg] at hg; simp at hg

/-- Replace a single gate `g₀` by a constant `b₀` (or an earlier wire via `orGate w w`),
strictly reducing `andCount` when `g₀` is an `andGate`. -/
def MonoBoolCircuit.replaceByWire {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (w : Fin g₀.val) :
    MonoBoolCircuit ι outIdx where
  numGates := C.numGates
  gates := fun g =>
    if h : g = g₀ then .orGate ⟨w.val, h ▸ w.isLt⟩ ⟨w.val, h ▸ w.isLt⟩
    else C.gates g
  out := C.out

def MonoBoolCircuit.replaceByConst {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (b₀ : Bool) :
    MonoBoolCircuit ι outIdx where
  numGates := C.numGates
  gates := fun g => if g = g₀ then .const b₀ else C.gates g
  out := C.out

lemma MonoBoolCircuit.replaceByWire_andCount {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (w : Fin g₀.val)
    (hAnd : C.isAndGate g₀ = true) :
    (C.replaceByWire g₀ w).andCount + 1 = C.andCount := by
  have his : ∀ (g : Fin C.numGates),
      (C.replaceByWire g₀ w).isAndGate ⟨g.val, g.isLt⟩ =
        if g = g₀ then false else C.isAndGate g := by
    intro g
    unfold MonoBoolCircuit.isAndGate
    by_cases h : g = g₀
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g.val, g.isLt⟩ =
          .orGate ⟨w.val, h ▸ w.isLt⟩ ⟨w.val, h ▸ w.isLt⟩ := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      rw [hg']; simp [h]
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g.val, g.isLt⟩ = C.gates g := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      rw [hg']; simp only [h, ↓reduceIte]; cases C.gates g <;> rfl
  unfold MonoBoolCircuit.andCount
  have hmem : g₀ ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd⟩
  have hcard : (Finset.univ.filter (fun g : Fin (C.replaceByWire g₀ w).numGates =>
      (C.replaceByWire g₀ w).isAndGate g = true)).card =
      ((Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).erase g₀).card := by
    apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hg ⊢
      have hg' := his ⟨g.val, g.isLt⟩
      rw [show (⟨g.val, g.isLt⟩ : Fin (C.replaceByWire g₀ w).numGates) = g from Fin.ext rfl] at hg'
      rw [hg'] at hg
      by_cases h : (⟨g.val, g.isLt⟩ : Fin C.numGates) = g₀
      · simp [h] at hg
      · simp only [h, ↓reduceIte] at hg; exact ⟨h, hg⟩
    · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
    · intro g hg
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, his g, hg.1, ↓reduceIte]
      exact hg.2
  rw [hcard, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card :=
    Finset.card_pos.mpr ⟨g₀, hmem⟩
  omega

lemma MonoBoolCircuit.replaceByConst_andCount {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (b₀ : Bool)
    (hAnd : C.isAndGate g₀ = true) :
    (C.replaceByConst g₀ b₀).andCount + 1 = C.andCount := by
  have his : ∀ (g : Fin C.numGates),
      (C.replaceByConst g₀ b₀).isAndGate ⟨g.val, g.isLt⟩ =
        if g = g₀ then false else C.isAndGate g := by
    intro g
    unfold MonoBoolCircuit.isAndGate
    by_cases h : g = g₀
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g.val, g.isLt⟩ = .const b₀ := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      rw [hg']; simp [h]
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g.val, g.isLt⟩ = C.gates g := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      rw [hg']; simp only [h, ↓reduceIte]; cases C.gates g <;> rfl
  unfold MonoBoolCircuit.andCount
  have hmem : g₀ ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd⟩
  have hcard : (Finset.univ.filter (fun g : Fin (C.replaceByConst g₀ b₀).numGates =>
      (C.replaceByConst g₀ b₀).isAndGate g = true)).card =
      ((Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).erase g₀).card := by
    apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hg ⊢
      have hg' := his ⟨g.val, g.isLt⟩
      rw [show (⟨g.val, g.isLt⟩ : Fin (C.replaceByConst g₀ b₀).numGates) = g from Fin.ext rfl] at hg'
      rw [hg'] at hg
      by_cases h : (⟨g.val, g.isLt⟩ : Fin C.numGates) = g₀
      · simp [h] at hg
      · simp only [h, ↓reduceIte] at hg; exact ⟨h, hg⟩
    · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
    · intro g hg
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, his g, hg.1, ↓reduceIte]
      exact hg.2
  rw [hcard, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card :=
    Finset.card_pos.mpr ⟨g₀, hmem⟩
  omega

lemma MonoBoolCircuit.replaceByWire_eval_eq {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (w : Fin g₀.val) (x : ι → Bool)
    (heq : C.evalAux x g₀.val g₀.isLt = C.evalAux x w.val (Nat.lt_trans w.isLt g₀.isLt)) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (C.replaceByWire g₀ w).evalAux x g hg = C.evalAux x g hg := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    by_cases h : (⟨g, hg⟩ : Fin C.numGates) = g₀
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g, hg⟩ =
          .orGate ⟨w.val, h ▸ w.isLt⟩ ⟨w.val, h ▸ w.isLt⟩ := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg']; dsimp only
      rw [ih w.val (h ▸ w.isLt) (Nat.lt_trans (h ▸ w.isLt) hg), Bool.or_self]
      cases h; exact heq.symm
    · have hg' : (C.replaceByWire g₀ w).gates ⟨g, hg⟩ = C.gates ⟨g, hg⟩ := by
        dsimp only [MonoBoolCircuit.replaceByWire]; simp only [h, ↓reduceDIte]
      cases hgate : C.gates ⟨g, hg⟩ with
      | input v =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | const b =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | orGate l r =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
      | andGate l r =>
        rw [(C.replaceByWire g₀ w).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]

lemma MonoBoolCircuit.replaceByConst_eval_eq {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) (g₀ : Fin C.numGates) (b₀ : Bool) (x : ι → Bool)
    (heq : C.evalAux x g₀.val g₀.isLt = b₀) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (C.replaceByConst g₀ b₀).evalAux x g hg = C.evalAux x g hg := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    by_cases h : (⟨g, hg⟩ : Fin C.numGates) = g₀
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g, hg⟩ = .const b₀ := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg']
      cases h; exact heq.symm
    · have hg' : (C.replaceByConst g₀ b₀).gates ⟨g, hg⟩ = C.gates ⟨g, hg⟩ := by
        dsimp only [MonoBoolCircuit.replaceByConst]; simp only [h, ↓reduceIte]
      cases hgate : C.gates ⟨g, hg⟩ with
      | input v =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | const b =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]
      | orGate l r =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
      | andGate l r =>
        rw [(C.replaceByConst g₀ b₀).evalAux_eq x g hg, hg', hgate, C.evalAux_eq x g hg, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]

/-- Any wire in a monotone circuit with NO `andGate` at or before index `g` computes a pure
disjunction of inputs (or constant `true`/`false`). -/
lemma MonoBoolCircuit.or_only_eval_characterization {ι outIdx : Type*}
    (C : MonoBoolCircuit ι outIdx) :
    ∀ (g : ℕ) (hg : g < C.numGates),
      (∀ (m : ℕ) (hm : m ≤ g), C.isAndGate ⟨m, Nat.lt_of_le_of_lt hm hg⟩ = false) →
      (∀ x, C.evalAux x g hg = true) ∨
      ∃ (S : Finset ι), ∀ x, C.evalAux x g hg = true ↔ ∃ v ∈ S, x v = true := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg hnoAnd
    cases hgate : C.gates ⟨g, hg⟩ with
    | input v =>
      right; refine ⟨{v}, fun x => ?_⟩
      unfold MonoBoolCircuit.evalAux; rw [hgate]; simp
    | const b =>
      cases b with
      | false =>
        right; refine ⟨∅, fun x => ?_⟩
        unfold MonoBoolCircuit.evalAux; rw [hgate]; simp
      | true =>
        left; intro x
        unfold MonoBoolCircuit.evalAux; rw [hgate]
    | andGate l r =>
      exfalso
      have h0 := hnoAnd g (le_refl g)
      simp [MonoBoolCircuit.isAndGate, hgate] at h0
    | orGate l r =>
      have hl := ih l.val l.isLt (Nat.lt_trans l.isLt hg)
        (fun m hm => hnoAnd m (le_trans hm (le_of_lt l.isLt)))
      have hr := ih r.val r.isLt (Nat.lt_trans r.isLt hg)
        (fun m hm => hnoAnd m (le_trans hm (le_of_lt r.isLt)))
      rcases hl with hlT | ⟨Sl, hSl⟩
      · left; intro x; unfold MonoBoolCircuit.evalAux; rw [hgate]; dsimp only; rw [hlT x]; rfl
      · rcases hr with hrT | ⟨Sr, hSr⟩
        · left; intro x; unfold MonoBoolCircuit.evalAux; rw [hgate]; dsimp only; rw [hrT x]; simp
        · right; refine ⟨Sl ∪ Sr, fun x => ?_⟩
          unfold MonoBoolCircuit.evalAux; rw [hgate]; dsimp only
          simp only [Bool.or_eq_true, hSl x, hSr x, Finset.mem_union]
          constructor
          · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
            · exact ⟨v, Or.inl hv, hx⟩
            · exact ⟨v, Or.inr hv, hx⟩
          · rintro ⟨v, hv | hv, hx⟩
            · exact Or.inl ⟨v, hv, hx⟩
            · exact Or.inr ⟨v, hv, hx⟩

/-- **Unrestricted Generalized Vector-Matrix Monotone Boolean Lower Bound (`∑ k, (J k).card ≤ C.andCount`):**
For EVERY `p, q : ℕ` and EVERY unrestricted monotone Boolean circuit `C` (arbitrary fan-out DAG,
arbitrary depth, free constants) computing the vector-matrix Boolean product
`O_k(a, B) = (⋁_{j ∉ J_k} a_j) ∨ (⋁_{j ∈ J_k} (a_j ∧ B_{jk}))` — generalized to arbitrary subsets
`J : Fin q → Finset (Fin p)` — the total number of `∧` gates `C.andCount` is **at least `∑ k, (J k).card`**! -/
theorem boolVecMat_monotone_and_ge_general {p q : ℕ} :
    ∀ (m : ℕ) (C : MonoBoolCircuit (Fin p ⊕ (Fin p × Fin q)) (Fin q))
      (J : Fin q → Finset (Fin p)),
      C.andCount ≤ m →
      (∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
        C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) = true ↔
          (∃ j : Fin p, j ∉ J k ∧ a j = true) ∨
          (∃ j : Fin p, j ∈ J k ∧ a j = true ∧ B j k = true)) →
      ∑ k : Fin q, (J k).card ≤ C.andCount := by
  intro m
  induction m with
  | zero =>
    intro C J hC0 hcomp
    have hnoAnd : ∀ (g : ℕ) (hg : g < C.numGates), C.isAndGate ⟨g, hg⟩ = false := by
      intro g hg
      by_contra hne
      have ht : C.isAndGate ⟨g, hg⟩ = true := by cases h : C.isAndGate ⟨g, hg⟩ <;> simp_all
      have hpos : 0 < C.andCount := Finset.card_pos.mpr ⟨⟨g, hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      omega
    -- Every J k must be empty!
    have hempty : ∀ k : Fin q, J k = ∅ := by
      intro k
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j₀, hj₀⟩
      rcases C.or_only_eval_characterization (C.out k).val (C.out k).isLt
          (fun m' _ => hnoAnd m' _) with hT | ⟨S, hS⟩
      · have h0 := (hcomp (fun _ => false) (fun _ _ => false) k).mp (hT _)
        simp at h0
      · have h1 := (hcomp (fun j => decide (j = j₀)) (fun j k' => decide (j = j₀ ∧ k' = k)) k).mpr
          (Or.inr ⟨j₀, hj₀, by simp, by simp⟩)
        rcases (hS _).mp h1 with ⟨v, hvS, hvT⟩
        cases v with
        | inl j =>
          have hjj : j = j₀ := by simpa using hvT
          subst hjj
          have hfalse : C.eval (Sum.elim (fun j' => decide (j' = j)) (fun jb => (fun _ _ => false) jb.1 jb.2)) (C.out k) = true :=
            (hS _).mpr ⟨Sum.inl j, hvS, by simp⟩
          rcases (hcomp (fun j' => decide (j' = j)) (fun _ _ => false) k).mp hfalse with ⟨j', hj'n, hj'eq⟩ | ⟨_, _, _, hbot⟩
          · have : j' = j := by simpa using hj'eq
            subst this; exact hj'n hj₀
          · simp at hbot
        | inr jk =>
          rcases jk with ⟨j, k'⟩
          have hjk : j = j₀ ∧ k' = k := by simpa using hvT
          rcases hjk with ⟨hj_eq, hk_eq⟩
          subst hj_eq hk_eq
          have hfalse : C.eval (Sum.elim (fun _ => false) (fun jb => (fun a b => decide (a = j ∧ b = k')) jb.1 jb.2)) (C.out k') = true :=
            (hS _).mpr ⟨Sum.inr (j, k'), hvS, by simp⟩
          rcases (hcomp (fun _ => false) (fun a b => decide (a = j ∧ b = k')) k').mp hfalse with ⟨_, _, hbot⟩ | ⟨_, _, hbot, _⟩ <;> simp at hbot
    simp [hempty]
  | succ m ih =>
    intro C J hCm hcomp
    by_cases hsum0 : ∑ k : Fin q, (J k).card = 0
    · omega
    -- Find the topologically FIRST andGate g₀ in C!
    have hexAnd : ∃ g : ℕ, ∃ hg : g < C.numGates, C.isAndGate ⟨g, hg⟩ = true := by
      by_contra hno
      push Not at hno
      have h0 : C.andCount = 0 := by
        unfold MonoBoolCircuit.andCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _; exact hno g.val g.isLt
      have hle0 := ih C J (by omega) hcomp
      omega
    let g₀_val := Nat.find hexAnd
    rcases Nat.find_spec hexAnd with ⟨hg₀, hAnd₀⟩
    let g₀ : Fin C.numGates := ⟨g₀_val, hg₀⟩
    have hnoBefore : ∀ (t : ℕ) (ht : t < g₀_val),
        C.isAndGate ⟨t, Nat.lt_trans ht hg₀⟩ = false := by
      intro t ht
      have hnot := Nat.find_min hexAnd ht
      push Not at hnot
      have hne := hnot (Nat.lt_trans ht hg₀)
      cases h : C.isAndGate ⟨t, Nat.lt_trans ht hg₀⟩ <;> simp_all
    cases hgate : C.gates g₀ with
    | input _ => exfalso; have hA' : C.isAndGate g₀ = true := hAnd₀; unfold MonoBoolCircuit.isAndGate at hA'; rw [hgate] at hA'; simp at hA'
    | const _ => exfalso; have hA' : C.isAndGate g₀ = true := hAnd₀; unfold MonoBoolCircuit.isAndGate at hA'; rw [hgate] at hA'; simp at hA'
    | orGate _ _ => exfalso; have hA' : C.isAndGate g₀ = true := hAnd₀; unfold MonoBoolCircuit.isAndGate at hA'; rw [hgate] at hA'; simp at hA'
    | andGate l r =>
      have hgate' : C.gates ⟨g₀_val, hg₀⟩ = .andGate l r := hgate
      have hl := C.or_only_eval_characterization l.val (Nat.lt_trans l.isLt hg₀)
        (fun t ht => hnoBefore t (Nat.lt_of_le_of_lt ht l.isLt))
      have hr := C.or_only_eval_characterization r.val (Nat.lt_trans r.isLt hg₀)
        (fun t ht => hnoBefore t (Nat.lt_of_le_of_lt ht r.isLt))
      -- Helper: if L or R is identically true, replace g₀ by the other wire (andCount drops by 1!)
      rcases hl with hlT | ⟨Sl, hSl⟩
      · let C' := C.replaceByWire g₀ r
        have hcnt : C'.andCount + 1 = C.andCount := C.replaceByWire_andCount g₀ r hAnd₀
        have heq_g₀ : ∀ x, C.evalAux x g₀.val g₀.isLt = C.evalAux x r.val (Nat.lt_trans r.isLt hg₀) := by
          intro x; rw [MonoBoolCircuit.evalAux]; change (match C.gates ⟨g₀_val, hg₀⟩ with | _ => _) = _
          rw [hgate']; dsimp only; rw [hlT x]; simp
        have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
            C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
            (∃ j, j ∉ J k ∧ a j = true) ∨ (∃ j, j ∈ J k ∧ a j = true ∧ B j k = true) := by
          intro a B k
          have hv := C.replaceByWire_eval_eq g₀ r (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C.out k).val (C.out k).isLt
          have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
              C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) := hv
          rw [heq]; exact hcomp a B k
        have hrec := ih C' J (by omega) hcomp'
        omega
      · rcases hr with hrT | ⟨Sr, hSr⟩
        · let C' := C.replaceByWire g₀ l
          have hcnt : C'.andCount + 1 = C.andCount := C.replaceByWire_andCount g₀ l hAnd₀
          have heq_g₀ : ∀ x, C.evalAux x g₀.val g₀.isLt = C.evalAux x l.val (Nat.lt_trans l.isLt hg₀) := by
            intro x; rw [MonoBoolCircuit.evalAux]; change (match C.gates ⟨g₀_val, hg₀⟩ with | _ => _) = _
            rw [hgate']; dsimp only; rw [hrT x]; simp
          have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
              C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
              (∃ j, j ∉ J k ∧ a j = true) ∨ (∃ j, j ∈ J k ∧ a j = true ∧ B j k = true) := by
            intro a B k
            have hv := C.replaceByWire_eval_eq g₀ l (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C.out k).val (C.out k).isLt
            have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
                C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) := hv
            rw [heq]; exact hcomp a B k
          have hrec := ih C' J (by omega) hcomp'
          omega
        · -- Both Sl and Sr are Finsets of inputs! Check if Sl or Sr contains any B_{j₀, k₀}
          by_cases hB : ∃ jk : Fin p × Fin q, Sum.inr jk ∈ Sl ∪ Sr
          · rcases hB with ⟨⟨j₀, k₀⟩, hjk⟩
            -- Set B_{j₀, k₀} := true! That makes L or R identically true, killing g₀,
            -- and removes AT MOST ONE element j₀ from J k₀!
            let C₁ := C.substVar (Sum.inr (j₀, k₀)) true
            have hcnt1 : C₁.andCount = C.andCount := C.substVar_andCount _ _
            have hAnd1 : C₁.isAndGate g₀ = true := by
              simp [C₁, MonoBoolCircuit.isAndGate, MonoBoolCircuit.substVar, hgate]
            let J' : Fin q → Finset (Fin p) := fun k => if k = k₀ then (J k).erase j₀ else J k
            have hsum_J' : ∑ k : Fin q, (J k).card ≤ (∑ k : Fin q, (J' k).card) + 1 := by
              have hdiff : ∑ k : Fin q, (J k).card =
                  (J k₀).card + ∑ k ∈ Finset.univ.erase k₀, (J k).card :=
                (Finset.add_sum_erase Finset.univ (fun k => (J k).card) (Finset.mem_univ k₀)).symm
              have hdiff' : ∑ k : Fin q, (J' k).card =
                  (J' k₀).card + ∑ k ∈ Finset.univ.erase k₀, (J' k).card :=
                (Finset.add_sum_erase Finset.univ (fun k => (J' k).card) (Finset.mem_univ k₀)).symm
              have hrest : ∑ k ∈ Finset.univ.erase k₀, (J' k).card =
                  ∑ k ∈ Finset.univ.erase k₀, (J k).card := by
                apply Finset.sum_congr rfl
                intro k hk; simp [J', Finset.ne_of_mem_erase hk]
              have hk0_le : (J k₀).card ≤ (J' k₀).card + 1 := by
                simp only [J', ↓reduceIte]
                by_cases hm : j₀ ∈ J k₀
                · rw [Finset.card_erase_of_mem hm]
                  have hpos : 0 < (J k₀).card := Finset.card_pos.mpr ⟨j₀, hm⟩
                  omega
                · rw [Finset.erase_eq_of_notMem hm]; omega
              omega
            have hcomp1 : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) = true ↔
                (∃ j, j ∉ J' k ∧ a j = true) ∨ (∃ j, j ∈ J' k ∧ a j = true ∧ B j k = true) := by
              intro a B k
              let B' : Fin p → Fin q → Bool := fun j' k' => if (j', k') = (j₀, k₀) then true else B j' k'
              have hev : C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) =
                  C.eval (Sum.elim a (fun jb => B' jb.1 jb.2)) (C.out k) := by
                unfold MonoBoolCircuit.eval
                have hs := C.substVar_eval (Sum.inr (j₀, k₀)) true (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k).val (C.out k).isLt
                have hupd : Function.update (Sum.elim a (fun jb => B jb.1 jb.2)) (Sum.inr (j₀, k₀)) true =
                    Sum.elim a (fun jb => B' jb.1 jb.2) := by
                  funext v; cases v with
                  | inl j => simp [Function.update_of_ne]
                  | inr jb =>
                    rcases jb with ⟨j', k'⟩
                    by_cases hjb : (j', k') = (j₀, k₀)
                    · simp [B', hjb]
                    · have hne : (Sum.inr (j', k') : Fin p ⊕ Fin p × Fin q) ≠ Sum.inr (j₀, k₀) :=
                        fun h => hjb (Sum.inr.inj h)
                      rw [Function.update_of_ne hne]; simp only [Sum.elim_inr, B', hjb, ↓reduceIte]
                have heq_lhs : C₁.evalAux (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k).val (C₁.out k).isLt =
                    (C.substVar (Sum.inr (j₀, k₀)) true).evalAux (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k).val (C.out k).isLt := rfl
                rw [heq_lhs, hs, hupd]
              rw [hev, hcomp a B' k]
              by_cases hk : k = k₀
              · subst hk
                simp only [J', B', ↓reduceIte, Finset.mem_erase]
                constructor
                · rintro (⟨j, hj, ha⟩ | ⟨j, hj, ha, hB'⟩)
                  · left; exact ⟨j, fun h => hj h.2, ha⟩
                  · by_cases hj0 : j = j₀
                    · subst hj0; left; exact ⟨j, fun h => h.1 rfl, ha⟩
                    · right; exact ⟨j, ⟨hj0, hj⟩, ha, by simpa [hj0] using hB'⟩
                · rintro (⟨j, hj, ha⟩ | ⟨j, ⟨hj0, hj⟩, ha, hB'⟩)
                  · by_cases hj0 : j = j₀
                    · subst hj0
                      by_cases hmem : j ∈ J k
                      · right; exact ⟨j, hmem, ha, by simp⟩
                      · left; exact ⟨j, hmem, ha⟩
                    · left; exact ⟨j, fun hm => hj ⟨hj0, hm⟩, ha⟩
                  · right; exact ⟨j, hj, ha, by simp [hj0, hB']⟩
              · simp only [J', B', hk, ↓reduceIte]
                have hne_pair : ∀ j : Fin p, (j, k) ≠ (j₀, k₀) := fun j h => hk (congrArg Prod.snd h)
                simp [hne_pair]
            -- Kill g₀ in C₁ by replacing it with r (if in Sl) or l (if in Sr)!
            rcases Finset.mem_union.mp hjk with hSl_mem | hSr_mem
            · let C' := C₁.replaceByWire g₀ r
              have hcnt' : C'.andCount + 1 = C₁.andCount := C₁.replaceByWire_andCount g₀ r hAnd1
              have heq_g₀ : ∀ x, C₁.evalAux x g₀.val g₀.isLt = C₁.evalAux x r.val (Nat.lt_trans r.isLt hg₀) := by
                intro x
                have hL1 : C₁.evalAux x l.val (Nat.lt_trans l.isLt hg₀) = true := by
                  have hsub_l := C.substVar_eval (Sum.inr (j₀, k₀)) true x l.val (Nat.lt_trans l.isLt hg₀)
                  change (C.substVar (Sum.inr (j₀, k₀)) true).evalAux x l.val (Nat.lt_trans l.isLt hg₀) = true
                  rw [hsub_l]
                  exact (hSl _).mpr ⟨Sum.inr (j₀, k₀), hSl_mem, by simp⟩
                have hg1 : C₁.gates ⟨g₀.val, g₀.isLt⟩ = .andGate l r := by
                  dsimp only [C₁, MonoBoolCircuit.substVar]; rw [hgate']
                rw [C₁.evalAux_eq x g₀.val g₀.isLt, hg1]; dsimp only
                rw [hL1]; simp
              have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                  C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
                  (∃ j, j ∉ J' k ∧ a j = true) ∨ (∃ j, j ∈ J' k ∧ a j = true ∧ B j k = true) := by
                intro a B k
                have hv := C₁.replaceByWire_eval_eq g₀ r (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C₁.out k).val (C₁.out k).isLt
                have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
                    C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) := hv
                rw [heq]; exact hcomp1 a B k
              have hrec := ih C' J' (by omega) hcomp'
              omega
            · let C' := C₁.replaceByWire g₀ l
              have hcnt' : C'.andCount + 1 = C₁.andCount := C₁.replaceByWire_andCount g₀ l hAnd1
              have heq_g₀ : ∀ x, C₁.evalAux x g₀.val g₀.isLt = C₁.evalAux x l.val (Nat.lt_trans l.isLt hg₀) := by
                intro x
                have hR1 : C₁.evalAux x r.val (Nat.lt_trans r.isLt hg₀) = true := by
                  have hsub_r := C.substVar_eval (Sum.inr (j₀, k₀)) true x r.val (Nat.lt_trans r.isLt hg₀)
                  change (C.substVar (Sum.inr (j₀, k₀)) true).evalAux x r.val (Nat.lt_trans r.isLt hg₀) = true
                  rw [hsub_r]
                  exact (hSr _).mpr ⟨Sum.inr (j₀, k₀), hSr_mem, by simp⟩
                have hg1 : C₁.gates ⟨g₀.val, g₀.isLt⟩ = .andGate l r := by
                  dsimp only [C₁, MonoBoolCircuit.substVar]; rw [hgate']
                rw [C₁.evalAux_eq x g₀.val g₀.isLt, hg1]; dsimp only
                rw [hR1]; simp
              have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                  C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
                  (∃ j, j ∉ J' k ∧ a j = true) ∨ (∃ j, j ∈ J' k ∧ a j = true ∧ B j k = true) := by
                intro a B k
                have hv := C₁.replaceByWire_eval_eq g₀ l (Sum.elim a (fun jb => B jb.1 jb.2)) (heq_g₀ _) (C₁.out k).val (C₁.out k).isLt
                have heq : C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) =
                    C₁.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C₁.out k) := hv
                rw [heq]; exact hcomp1 a B k
              have hrec := ih C' J' (by omega) hcomp'
              omega
          · -- Neither Sl nor Sr contains any B-variable: g₀ is pure-a!
            -- Replace g₀ by the pure-OR prefix `⋁_{j ∈ Sl ∩ Sr} a_j` (0 extra `∧` gates!):
            --  * `C'(a, B) ≤ C(a, B)` on all inputs;
            --  * `C'(e_j, B) = C(e_j, B)` on all weight-1 `a` inputs;
            --  * By monotonicity, `C'` computes the exact same function with `andCount - 1`.
            push Not at hB
            let common : List (Fin p) :=
              (Finset.univ.filter (fun j : Fin p => Sum.inl j ∈ Sl ∧ Sum.inl j ∈ Sr)).toList
            let P := 2 * common.length + 1
            have hP_pos : 0 < P := by dsimp only [P]; omega
            let C' : MonoBoolCircuit (Fin p ⊕ (Fin p × Fin q)) (Fin q) := {
              numGates := P + C.numGates
              gates := fun g =>
                if h0 : g.val = 0 then .const false
                else if hp : g.val < P then
                  if hodd : g.val % 2 = 1 then
                    .input (Sum.inl (common.get ⟨(g.val - 1) / 2, by dsimp only [P] at hp; omega⟩))
                  else
                    .orGate ⟨g.val - 2, by omega⟩ ⟨g.val - 1, by omega⟩
                else
                  let orig : Fin C.numGates := ⟨g.val - P, by have := g.isLt; omega⟩
                  if orig = g₀ then
                    .orGate ⟨P - 1, by omega⟩ ⟨P - 1, by omega⟩
                  else
                    match C.gates orig with
                    | .input v => .input v
                    | .const b => .const b
                    | .orGate l' r' =>
                        .orGate ⟨P + l'.val, by have := l'.isLt; dsimp only [orig] at this; omega⟩
                                ⟨P + r'.val, by have := r'.isLt; dsimp only [orig] at this; omega⟩
                    | .andGate l' r' =>
                        .andGate ⟨P + l'.val, by have := l'.isLt; dsimp only [orig] at this; omega⟩
                                 ⟨P + r'.val, by have := r'.isLt; dsimp only [orig] at this; omega⟩
              out := fun k => ⟨P + (C.out k).val, by have := (C.out k).isLt; omega⟩
            }
            have hC'num : C'.numGates = P + C.numGates := rfl
            have hC'_gate_eq : ∀ (g : ℕ) (hg : g < C.numGates),
                C'.gates ⟨P + g, by rw [hC'num]; omega⟩ =
                  if (⟨g, hg⟩ : Fin C.numGates) = g₀ then
                    .orGate ⟨P - 1, show P - 1 < P + g by omega⟩ ⟨P - 1, show P - 1 < P + g by omega⟩
                  else
                    match C.gates ⟨g, hg⟩ with
                    | .input v => .input v
                    | .const b => .const b
                    | .orGate l' r' =>
                        .orGate ⟨P + l'.val, show P + l'.val < P + g from Nat.add_lt_add_left l'.isLt P⟩
                                ⟨P + r'.val, show P + r'.val < P + g from Nat.add_lt_add_left r'.isLt P⟩
                    | .andGate l' r' =>
                        .andGate ⟨P + l'.val, show P + l'.val < P + g from Nat.add_lt_add_left l'.isLt P⟩
                                 ⟨P + r'.val, show P + r'.val < P + g from Nat.add_lt_add_left r'.isLt P⟩ := by
              intro g hg
              have hne0 : P + g ≠ 0 := by omega
              have hnotP : ¬ (P + g < P) := by omega
              dsimp only [C']
              simp only [hne0, hnotP, ↓reduceDIte]
              have hsub : P + g - P = g := Nat.add_sub_cancel_left P g
              have hgen : ∀ (m : ℕ) (hm : m < C.numGates) (heq : m = g),
                  (if (⟨m, hm⟩ : Fin C.numGates) = g₀ then
                      MonoBoolGate.orGate ⟨P - 1, show P - 1 < P + g by omega⟩ ⟨P - 1, show P - 1 < P + g by omega⟩
                    else
                      match C.gates ⟨m, hm⟩ with
                      | .input v => .input v
                      | .const b => .const b
                      | .orGate l' r' =>
                          .orGate ⟨P + l'.val, show P + l'.val < P + g by have hlt : l'.val < m := l'.isLt; omega⟩
                                  ⟨P + r'.val, show P + r'.val < P + g by have hlt : r'.val < m := r'.isLt; omega⟩
                      | .andGate l' r' =>
                          .andGate ⟨P + l'.val, show P + l'.val < P + g by have hlt : l'.val < m := l'.isLt; omega⟩
                                   ⟨P + r'.val, show P + r'.val < P + g by have hlt : r'.val < m := r'.isLt; omega⟩) =
                  (if (⟨g, hg⟩ : Fin C.numGates) = g₀ then
                      MonoBoolGate.orGate ⟨P - 1, show P - 1 < P + g by omega⟩ ⟨P - 1, show P - 1 < P + g by omega⟩
                    else
                      match C.gates ⟨g, hg⟩ with
                      | .input v => .input v
                      | .const b => .const b
                      | .orGate l' r' => .orGate ⟨P + l'.val, Nat.add_lt_add_left l'.isLt P⟩ ⟨P + r'.val, Nat.add_lt_add_left r'.isLt P⟩
                      | .andGate l' r' => .andGate ⟨P + l'.val, Nat.add_lt_add_left l'.isLt P⟩ ⟨P + r'.val, Nat.add_lt_add_left r'.isLt P⟩) := by
                rintro m hm rfl; rfl
              convert hgen (P + g - P) (by omega) hsub
              cases C.gates ⟨P + g - P, by omega⟩ <;> rfl
            -- 1. C'.andCount + 1 = C.andCount
            have hcnt' : C'.andCount + 1 = C.andCount := by
              unfold MonoBoolCircuit.andCount
              let f : Fin C.numGates → Fin C'.numGates := fun g => ⟨P + g.val, by rw [hC'num]; omega⟩
              have hset : Finset.univ.filter (fun g : Fin C'.numGates => C'.isAndGate g = true) =
                  ((Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).erase g₀).image f := by
                ext g
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
                constructor
                · intro hg
                  have hgeP : P ≤ g.val := by
                    by_contra hlt
                    simp only [C', MonoBoolCircuit.isAndGate] at hg
                    by_cases h0 : g.val = 0
                    · simp [h0] at hg
                    · have hlt' : g.val < P := by omega
                      by_cases hodd : g.val % 2 = 1 <;> simp [h0, hlt', hodd] at hg
                  have hglt : g.val < P + C.numGates := g.isLt
                  let orig : Fin C.numGates := ⟨g.val - P, by omega⟩
                  have hg_eq : g = ⟨P + orig.val, by rw [hC'num]; omega⟩ := Fin.ext (by simp [orig]; omega)
                  rw [hg_eq] at hg
                  unfold MonoBoolCircuit.isAndGate at hg
                  rw [hC'_gate_eq orig.val orig.isLt] at hg
                  by_cases hgo : orig = g₀
                  · simp [hgo] at hg
                  · refine ⟨orig, ⟨hgo, ?_⟩, hg_eq.symm⟩
                    simp only [show (⟨orig.val, orig.isLt⟩ : Fin C.numGates) ≠ g₀ from hgo, ↓reduceIte] at hg
                    unfold MonoBoolCircuit.isAndGate
                    cases hcg : C.gates orig <;> simp [hcg] at hg ⊢
                · rintro ⟨orig, ⟨hne, hA⟩, rfl⟩
                  unfold MonoBoolCircuit.isAndGate at hA ⊢
                  dsimp only [f]
                  rw [hC'_gate_eq orig.val orig.isLt]
                  simp only [show (⟨orig.val, orig.isLt⟩ : Fin C.numGates) ≠ g₀ from hne, ↓reduceIte]
                  cases hcg : C.gates orig <;> simp [hcg] at hA ⊢
              rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have := congrArg Fin.val h; simp [f] at this; omega))]
              have hmem : g₀ ∈ Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd₀⟩
              rw [Finset.card_erase_of_mem hmem]
              have hpos : 0 < (Finset.univ.filter (fun g : Fin C.numGates => C.isAndGate g = true)).card :=
                Finset.card_pos.mpr ⟨g₀, hmem⟩
              omega
            -- 2. Prefix wire `P - 1` computes `∃ j ∈ common, x (Sum.inl j) = true`
            have hprefix : ∀ (x : (Fin p ⊕ (Fin p × Fin q)) → Bool) (t : ℕ) (ht : t ≤ common.length),
                C'.evalAux x (2 * t) (by rw [hC'num]; dsimp only [P]; omega) = true ↔
                ∃ idx : Fin common.length, idx.val < t ∧ x (Sum.inl (common.get idx)) = true := by
              intro x t
              induction t with
              | zero =>
                intro _; rw [MonoBoolCircuit.evalAux_eq]
                have hg0 : C'.gates ⟨0, by rw [hC'num]; omega⟩ = .const false := by simp [C']
                rw [hg0]; simp
              | succ t' iht =>
                intro ht
                have h2t1_odd : (2 * t' + 1) % 2 = 1 := by omega
                have h2t1_ltP : 2 * t' + 1 < P := by dsimp only [P]; omega
                have h2t2_ltP : 2 * (t' + 1) < P := by dsimp only [P]; omega
                have h2t1_gate : C'.gates ⟨2 * t' + 1, by rw [hC'num]; omega⟩ =
                    .input (Sum.inl (common.get ⟨t', by omega⟩)) := by
                  simp only [C', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                    h2t1_ltP, h2t1_odd]
                  congr 2; apply Fin.ext; simp
                have h2t2_gate : C'.gates ⟨2 * (t' + 1), by rw [hC'num]; omega⟩ =
                    .orGate ⟨2 * t', by dsimp only; omega⟩ ⟨2 * t' + 1, by dsimp only; omega⟩ := by
                  simp only [C', show 2 * (t' + 1) ≠ 0 by omega, ↓reduceDIte,
                    h2t2_ltP, show ¬ (2 * (t' + 1) % 2 = 1) by omega]
                  congr 1
                rw [MonoBoolCircuit.evalAux_eq, h2t2_gate]; dsimp only
                rw [Bool.or_eq_true, iht (by omega)]
                have hev_odd : C'.evalAux x (2 * t' + 1) (by rw [hC'num]; omega) = x (Sum.inl (common.get ⟨t', by omega⟩)) := by
                  rw [MonoBoolCircuit.evalAux_eq, h2t1_gate]
                rw [hev_odd]
                constructor
                · rintro (⟨idx, hlt, hx⟩ | hx)
                  · exact ⟨idx, by omega, hx⟩
                  · refine ⟨⟨t', by omega⟩, ?_, hx⟩; show t' < t' + 1; omega
                · rintro ⟨idx, hlt, hx⟩
                  by_cases hlt' : idx.val < t'
                  · left; exact ⟨idx, hlt', hx⟩
                  · right
                    have heq : idx = ⟨t', by omega⟩ := Fin.ext (show idx.val = t' by omega)
                    rwa [← heq]
            have hcommon_eval : ∀ x, C'.evalAux x (P - 1) (by rw [hC'num]; omega) = true ↔
                ∃ j : Fin p, Sum.inl j ∈ Sl ∧ Sum.inl j ∈ Sr ∧ x (Sum.inl j) = true := by
              intro x
              have hP1 : P - 1 = 2 * common.length := by dsimp only [P]; omega
              have hrew_gen : ∀ (a b : ℕ) (ha : a < C'.numGates) (hb : b < C'.numGates),
                  a = b → C'.evalAux x a ha = C'.evalAux x b hb := by
                rintro a _ ha hb rfl; rfl
              rw [hrew_gen (P - 1) (2 * common.length) _ (by rw [hC'num]; dsimp only [P]; omega) hP1]
              rw [hprefix x common.length (le_refl _)]
              constructor
              · rintro ⟨idx, _, hx⟩
                have hm := Finset.mem_toList.mp (List.get_mem common idx)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                exact ⟨common.get idx, hm.1, hm.2, hx⟩
              · rintro ⟨j, hjl, hjr, hx⟩
                have hmem : j ∈ common :=
                  Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl, hjr⟩)
                rcases List.mem_iff_get.mp hmem with ⟨idx, rfl⟩
                exact ⟨idx, idx.isLt, hx⟩
            -- 3. Compare C' and C on ALL inputs (`C' ≤ C`) and on single-`a` inputs (`C' = C`)!
            have hle_C : ∀ x (g : ℕ) (hg : g < C.numGates),
                C'.evalAux x (P + g) (by rw [hC'num]; omega) = true → C.evalAux x g hg = true := by
              intro x g
              induction g using Nat.strong_induction_on with
              | ind g ihg =>
                intro hg hx'
                rw [MonoBoolCircuit.evalAux_eq, hC'_gate_eq g hg] at hx'
                by_cases hgo : (⟨g, hg⟩ : Fin C.numGates) = g₀
                · simp only [hgo, ↓reduceIte] at hx'
                  rw [Bool.or_self] at hx'
                  rcases (hcommon_eval x).mp hx' with ⟨j, hjl, hjr, hxj⟩
                  have hge : g = g₀_val := congrArg Fin.val hgo
                  subst hge
                  rw [MonoBoolCircuit.evalAux_eq, hgate']; dsimp only
                  rw [Bool.and_eq_true]
                  exact ⟨(hSl x).mpr ⟨Sum.inl j, hjl, hxj⟩, (hSr x).mpr ⟨Sum.inl j, hjr, hxj⟩⟩
                · simp only [hgo, ↓reduceIte] at hx'
                  cases hcg : C.gates ⟨g, hg⟩ with
                  | input v => rw [hcg] at hx'; rw [MonoBoolCircuit.evalAux_eq, hcg]; exact hx'
                  | const b => rw [hcg] at hx'; rw [MonoBoolCircuit.evalAux_eq, hcg]; exact hx'
                  | orGate l' r' =>
                    rw [hcg] at hx'; dsimp only at hx'
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    simp only [Bool.or_eq_true] at hx' ⊢
                    rcases hx' with h1 | h2
                    · left; exact ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg) h1
                    · right; exact ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg) h2
                  | andGate l' r' =>
                    rw [hcg] at hx'; dsimp only at hx'
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    simp only [Bool.and_eq_true] at hx' ⊢
                    exact ⟨ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg) hx'.1,
                           ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg) hx'.2⟩
            have heq_singleA : ∀ (j₁ : Fin p) (B : Fin p → Fin q → Bool) (g : ℕ) (hg : g < C.numGates),
                let x := Sum.elim (fun j => decide (j = j₁)) (fun jb => B jb.1 jb.2)
                C'.evalAux x (P + g) (by rw [hC'num]; omega) = C.evalAux x g hg := by
              intro j₁ B g
              induction g using Nat.strong_induction_on with
              | ind g ihg =>
                intro hg x
                rw [MonoBoolCircuit.evalAux_eq, hC'_gate_eq g hg]
                by_cases hgo : (⟨g, hg⟩ : Fin C.numGates) = g₀
                · simp only [hgo, ↓reduceIte]
                  rw [Bool.or_self]
                  apply Bool.eq_iff_iff.mpr
                  rw [hcommon_eval x]
                  have hge : g = g₀_val := congrArg Fin.val hgo
                  subst hge
                  have hC_g0 : C.evalAux x g₀_val hg = true ↔
                      (∃ v ∈ Sl, x v = true) ∧ (∃ v ∈ Sr, x v = true) := by
                    rw [MonoBoolCircuit.evalAux_eq, hgate']; dsimp only
                    rw [Bool.and_eq_true, hSl x, hSr x]
                  rw [hC_g0]
                  constructor
                  · rintro ⟨j, hjl, hjr, hxj⟩
                    exact ⟨⟨Sum.inl j, hjl, hxj⟩, ⟨Sum.inl j, hjr, hxj⟩⟩
                  · rintro ⟨⟨v₁, hv₁, hx₁⟩, ⟨v₂, hv₂, hx₂⟩⟩
                    cases v₁ with
                    | inr jk => exact absurd (Finset.mem_union_left _ hv₁) (hB jk)
                    | inl jA =>
                      cases v₂ with
                      | inr jk => exact absurd (Finset.mem_union_right _ hv₂) (hB jk)
                      | inl jB =>
                        have hA : jA = j₁ := by simpa [x] using hx₁
                        have hB' : jB = j₁ := by simpa [x] using hx₂
                        exact ⟨jA, hv₁, by rwa [hA, ← hB'], hx₁⟩
                · simp only [hgo, ↓reduceIte]
                  cases hcg : C.gates ⟨g, hg⟩ with
                  | input v => rw [MonoBoolCircuit.evalAux_eq, hcg]
                  | const b => rw [MonoBoolCircuit.evalAux_eq, hcg]
                  | orGate l' r' =>
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    rw [ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg),
                        ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg)]
                  | andGate l' r' =>
                    rw [MonoBoolCircuit.evalAux_eq, hcg]; dsimp only
                    rw [ihg l'.val l'.isLt (Nat.lt_trans l'.isLt hg),
                        ihg r'.val r'.isLt (Nat.lt_trans r'.isLt hg)]
            -- 4. C' computes the EXACT SAME vector-matrix product with C'.andCount = C.andCount - 1!
            have hcomp' : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
                C'.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C'.out k) = true ↔
                (∃ j, j ∉ J k ∧ a j = true) ∨ (∃ j, j ∈ J k ∧ a j = true ∧ B j k = true) := by
              intro a B k
              constructor
              · intro h1
                exact (hcomp a B k).mp (hle_C _ (C.out k).val (C.out k).isLt h1)
              · rintro (⟨j, hj, ha⟩ | ⟨j, hj, ha, hBj⟩)
                · have hsingle : C'.eval (Sum.elim (fun j' => decide (j' = j)) (fun jb => B jb.1 jb.2)) (C'.out k) = true := by
                    unfold MonoBoolCircuit.eval
                    change C'.evalAux _ (P + (C.out k).val) _ = true
                    rw [heq_singleA j B (C.out k).val (C.out k).isLt]
                    exact (hcomp _ B k).mpr (Or.inl ⟨j, hj, by simp⟩)
                  exact C'.eval_mono (fun v hv => by
                    cases v with
                    | inl j' =>
                      have hje : j' = j := by simpa using hv
                      subst hje; exact ha
                    | inr jb => exact hv) _ _ hsingle
                · have hsingle : C'.eval (Sum.elim (fun j' => decide (j' = j)) (fun jb => B jb.1 jb.2)) (C'.out k) = true := by
                    unfold MonoBoolCircuit.eval
                    change C'.evalAux _ (P + (C.out k).val) _ = true
                    rw [heq_singleA j B (C.out k).val (C.out k).isLt]
                    exact (hcomp _ B k).mpr (Or.inr ⟨j, hj, by simp, hBj⟩)
                  exact C'.eval_mono (fun v hv => by
                    cases v with
                    | inl j' =>
                      have hje : j' = j := by simpa using hv
                      subst hje; exact ha
                    | inr jb => exact hv) _ _ hsingle
            have hrec := ih C' J (by omega) hcomp'
            omega

/-- **Arbitrary Monotone Boolean Vector-Matrix Product Lower Bound (`p * q ≤ C.andCount`):**
Specializing `J k := Finset.univ` proves that every arbitrary monotone Boolean circuit
computing `O_k(a, B) = ⋁_{j=0}^{p-1} (a_j ∧ B_{jk})` requires at least `p * q` `∧` gates. -/
theorem boolVecMat_monotone_and_ge {p q : ℕ}
    (C : MonoBoolCircuit (Fin p ⊕ (Fin p × Fin q)) (Fin q))
    (hC : ∀ (a : Fin p → Bool) (B : Fin p → Fin q → Bool) (k : Fin q),
      C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out k) = true ↔
        ∃ j : Fin p, a j = true ∧ B j k = true) :
    p * q ≤ C.andCount := by
  have h := boolVecMat_monotone_and_ge_general C.andCount C (fun _ => Finset.univ) (le_refl _) (by
    intro a B k; simpa using hC a B k)
  simpa [mul_comm] using h

/-- **Arbitrary Monotone Boolean Inner-Product `IP_n` Lower Bound (`n ≤ C.andCount`):**
Immediate `q = 1` specialization of `boolVecMat_monotone_and_ge`. -/
theorem boolIP_monotone_and_ge {n : ℕ}
    (C : MonoBoolCircuit (Fin n ⊕ (Fin n × Fin 1)) (Fin 1))
    (hC : ∀ (a : Fin n → Bool) (B : Fin n → Fin 1 → Bool),
      C.eval (Sum.elim a (fun jb => B jb.1 jb.2)) (C.out 0) = true ↔
        ∃ j : Fin n, a j = true ∧ B j 0 = true) :
    n ≤ C.andCount := by
  have h := boolVecMat_monotone_and_ge C (fun a B k => by
    have hk : k = 0 := Subsingleton.elim _ _; subst hk; exact hC a B)
  simpa using h

/-- **Arbitrary Monotone Boolean Matrix Multiplication Quadratic Floor (`n² ≤ C.andCount`):**
Fixing row `0` of `A` (and setting all other rows to `false`) embeds vector-matrix product
`1 × n × n` into `BMM_n`. -/
theorem bmm_monotone_and_ge_sq {n : ℕ} (hn : 0 < n)
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hC : ∀ (A B : Fin n → Fin n → Bool) (i k : Fin n),
      C.eval (Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)) (C.out (i, k)) = bmm A B i k) :
    n ^ 2 ≤ C.andCount := by
  let i₀ : Fin n := ⟨0, hn⟩
  let C' : MonoBoolCircuit (Fin n ⊕ (Fin n × Fin n)) (Fin n) := {
    numGates := C.numGates
    gates := fun g =>
      match C.gates g with
      | .input (Sum.inl (i, j)) => if i = i₀ then .input (Sum.inl j) else .const false
      | .input (Sum.inr (j, k)) => .input (Sum.inr (j, k))
      | .const b => .const b
      | .orGate l r => .orGate l r
      | .andGate l r => .andGate l r
    out := fun k => C.out (i₀, k)
  }
  have hev : ∀ (a : Fin n → Bool) (B : Fin n → Fin n → Bool) (g : ℕ) (hg : g < C.numGates),
      C'.evalAux (Sum.elim a (fun jb => B jb.1 jb.2)) g hg =
      C.evalAux (Sum.elim (fun p => if p.1 = i₀ then a p.2 else false) (fun p => B p.1 p.2)) g hg := by
    intro a B g
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      intro hg
      cases hgate : C.gates ⟨g, hg⟩ with
      | input v =>
        cases v with
        | inl ij =>
          by_cases hi : ij.1 = i₀
          · have hg' : C'.gates ⟨g, hg⟩ = .input (Sum.inl ij.2) := by
              dsimp only [C']; rw [hgate]; simp [hi]
            conv_lhs => rw [MonoBoolCircuit.evalAux, hg']
            conv_rhs => rw [MonoBoolCircuit.evalAux, hgate]
            simp [hi]
          · have hg' : C'.gates ⟨g, hg⟩ = .const false := by
              dsimp only [C']; rw [hgate]; simp [hi]
            conv_lhs => rw [MonoBoolCircuit.evalAux, hg']
            conv_rhs => rw [MonoBoolCircuit.evalAux, hgate]
            simp [hi]
        | inr jk =>
          have hg' : C'.gates ⟨g, hg⟩ = .input (Sum.inr jk) := by
            dsimp only [C']; rw [hgate]
          rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]; rfl
      | const b =>
        have hg' : C'.gates ⟨g, hg⟩ = .const b := by
          dsimp only [C']; rw [hgate]
        rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]
      | orGate l r =>
        have hg' : C'.gates ⟨g, hg⟩ = .orGate l r := by
          dsimp only [C']; rw [hgate]
        rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
      | andGate l r =>
        have hg' : C'.gates ⟨g, hg⟩ = .andGate l r := by
          dsimp only [C']; rw [hgate]
        rw [C'.evalAux_eq, hg', C.evalAux_eq, hgate]; dsimp only
        rw [ih l.val l.isLt (Nat.lt_trans l.isLt hg), ih r.val r.isLt (Nat.lt_trans r.isLt hg)]
  have hcnt : C'.andCount = C.andCount := by
    unfold MonoBoolCircuit.andCount
    apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      unfold MonoBoolCircuit.isAndGate at hg ⊢
      cases hcg : C.gates ⟨g.val, g.isLt⟩ with
      | input v =>
        cases v with
        | inl ij =>
          have hg' : C'.gates g = if ij.1 = i₀ then .input (Sum.inl ij.2) else .const false := by
            simp [C', hcg]
          rw [hg'] at hg; by_cases hi : ij.1 = i₀ <;> simp [hi] at hg
        | inr jk =>
          have hg' : C'.gates g = .input (Sum.inr jk) := by simp [C', hcg]
          rw [hg'] at hg; simp at hg
      | const b =>
        have hg' : C'.gates g = .const b := by simp [C', hcg]
        rw [hg'] at hg; simp at hg
      | orGate l r =>
        have hg' : C'.gates g = .orGate l r := by simp [C', hcg]
        rw [hg'] at hg; simp at hg
      | andGate _ _ => rfl
    · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
    · intro g hg
      refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      unfold MonoBoolCircuit.isAndGate at hg ⊢
      cases hcg : C.gates g with
      | input _ => rw [hcg] at hg; simp at hg
      | const _ => rw [hcg] at hg; simp at hg
      | orGate _ _ => rw [hcg] at hg; simp at hg
      | andGate l r =>
        have hg' : C'.gates ⟨g.val, g.isLt⟩ = .andGate l r := by simp [C', hcg]
        rw [hg']
  have hlb := boolVecMat_monotone_and_ge C' (fun a B k => by
    unfold MonoBoolCircuit.eval
    change C'.evalAux _ (C.out (i₀, k)).val (C.out (i₀, k)).isLt = true ↔ _
    rw [hev a B (C.out (i₀, k)).val (C.out (i₀, k)).isLt]
    have h1 := hC (fun i j => if i = i₀ then a j else false) B i₀ k
    unfold MonoBoolCircuit.eval at h1
    rw [h1, bmm_eq_true_iff]
    simp)
  rw [hcnt, ← sq] at hlb
  exact hlb

/-- **Formal-Monomial-Faithful (Absorption-Free) `BMM_n` Exact `n³` & `n²(n - 1)` Lower Bounds:**
Any monotone Boolean circuit `C` whose formal monomial expansion (evaluating `∨ ↦ +`, `∧ ↦ ×`
over `ℕ`) computes `MM_n` without cross-term absorption requires **EXACTLY `≥ n³` `∧` gates**
and **EXACTLY `≥ n²(n - 1)` `∨` gates**. -/
def MonoBoolCircuit.toMonoArith {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) : MonoArithCircuit n where
  numGates := C.numGates
  gates := fun g =>
    match C.gates g with
    | .input (Sum.inl (i, j)) => .varA i j
    | .input (Sum.inr (j, k)) => .varB j k
    | .const false => .const 0
    | .const true => .const 1
    | .orGate l r => .addGate l r
    | .andGate l r => .mulGate l r
  out := fun i k => C.out (i, k)

lemma MonoBoolCircuit.toMonoArith_mulCount {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) :
    C.toMonoArith.mulCount = C.andCount := by
  unfold MonoArithCircuit.mulCount MonoBoolCircuit.andCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoArithCircuit.isMulGate at hg; unfold MonoBoolCircuit.isAndGate
    dsimp only [MonoBoolCircuit.toMonoArith] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; cases v <;> simp at hg
    | const b => rw [hcg] at hg; cases b <;> simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isAndGate at hg; unfold MonoArithCircuit.isMulGate
    dsimp only [MonoBoolCircuit.toMonoArith]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rw [hcg] at hg; simp at hg
    | andGate _ _ => rfl

lemma MonoBoolCircuit.toMonoArith_addCount {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n)) :
    C.toMonoArith.addCount = C.orCount := by
  unfold MonoArithCircuit.addCount MonoBoolCircuit.orCount
  apply Finset.card_bij (fun g _ => (⟨g.val, g.isLt⟩ : Fin C.numGates))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoArithCircuit.isAddGate at hg; unfold MonoBoolCircuit.isOrGate
    dsimp only [MonoBoolCircuit.toMonoArith] at hg
    cases hcg : C.gates g with
    | input v => rw [hcg] at hg; cases v <;> simp at hg
    | const b => rw [hcg] at hg; cases b <;> simp at hg
    | orGate _ _ => rw [show (⟨g.val, g.isLt⟩ : Fin C.numGates) = g from Fin.ext rfl, hcg]
    | andGate _ _ => rw [hcg] at hg; simp at hg
  · intro a _ b _ h; exact Fin.ext (congrArg Fin.val h)
  · intro g hg
    refine ⟨⟨g.val, g.isLt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    unfold MonoBoolCircuit.isOrGate at hg; unfold MonoArithCircuit.isAddGate
    dsimp only [MonoBoolCircuit.toMonoArith]
    cases hcg : C.gates g with
    | input _ => rw [hcg] at hg; simp at hg
    | const _ => rw [hcg] at hg; simp at hg
    | orGate _ _ => rfl
    | andGate _ _ => rw [hcg] at hg; simp at hg

theorem bmm_formal_monomial_and_ge_cube {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hFaithful : C.toMonoArith.ComputesMM) : n ^ 3 ≤ C.andCount := by
  rw [← C.toMonoArith_mulCount]
  exact mm_monotone_arith_mul_ge_cube C.toMonoArith hFaithful

theorem bmm_formal_monomial_or_ge {n : ℕ} (hn : 0 < n)
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hFaithful : C.toMonoArith.ComputesMM) : n ^ 2 * (n - 1) ≤ C.orCount := by
  rw [← C.toMonoArith_addCount]
  exact mm_monotone_arith_add_ge hn C.toMonoArith hFaithful

/-! ### Section 1D — Strassen's Explicit `7`-Multiplication Circuit (`7 < 8`, `7^k < 8^k`) & Ring-Negation Separation -/

/-- Standard `2 × 2` matrix product over ANY commutative ring `R`. -/
def matMul2 {R : Type*} [CommRing R] (A B : Fin 2 → Fin 2 → R) (i k : Fin 2) : R :=
  A i 0 * B 0 k + A i 1 * B 1 k

/-- Strassen's (1969) explicit `7`-multiplication algorithm for `2 × 2` matrix multiplication
over ANY `CommRing R` (crucially using ring subtraction `-`!). -/
def strassen2 {R : Type*} [CommRing R] (A B : Fin 2 → Fin 2 → R) : Fin 2 → Fin 2 → R :=
  let m1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let m2 := (A 1 0 + A 1 1) * B 0 0
  let m3 := A 0 0 * (B 0 1 - B 1 1)
  let m4 := A 1 1 * (B 1 0 - B 0 0)
  let m5 := (A 0 0 + A 0 1) * B 1 1
  let m6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let m7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  fun i k =>
    match i, k with
    | 0, 0 => m1 + m4 - m5 + m7
    | 0, 1 => m3 + m5
    | 1, 0 => m2 + m4
    | 1, 1 => m1 - m2 + m3 + m6

/-- **Exact Correctness of Strassen's `7`-Multiplication Identity Over ANY `CommRing R`**
(including `ℤ` AND `ZMod 2`, where `-1 = 1` still yields `x + x = 0` additive cancellation!). -/
theorem strassen_2x2_correct {R : Type*} [CommRing R]
    (A B : Fin 2 → Fin 2 → R) (i k : Fin 2) :
    strassen2 A B i k = matMul2 A B i k := by
  fin_cases i <;> fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, strassen2, matMul2]
    ring

/-- Explicit `ZMod 2` (`F2MM_2`) instantiation of Strassen's `7`-multiplication identity. -/
theorem strassen_f2mm2_correct (A B : Fin 2 → Fin 2 → ZMod 2) (i k : Fin 2) :
    strassen2 A B i k = matMul2 A B i k :=
  strassen_2x2_correct A B i k

/-- **Ring-Negation Separation at `n = 2` (`7 < 8 = 2³`):**
Strassen's `7` multiplications over any `CommRing R` strictly beat EVERY unrestricted tropical
`(min, +)` circuit for `MinPlusMM_2` (`≥ 8`) AND EVERY unrestricted monotone arithmetic circuit
for `MM_2` (`≥ 8`). -/
theorem strassen_7_lt_tropical_and_monotone_8
    (Ct : TropicalCircuit 2) (hCt : Ct.ComputesMinPlusMM (by omega))
    (Cm : MonoArithCircuit 2) (hCm : Cm.ComputesMM) :
    7 < Ct.addCount ∧ 7 < Cm.mulCount := by
  have ht : 2 ^ 3 ≤ Ct.addCount := minPlusMM_tropical_add_ge_cube (by omega) Ct hCt
  have hm : 2 ^ 3 ≤ Cm.mulCount := mm_monotone_arith_mul_ge_cube Cm hCm
  omega

/-- Recursive `2^k × 2^k` block matrices over a `CommRing R`, enabling clean induction for
recursive Strassen multiplication (`7^k` base-ring multiplications). -/
abbrev Mat2Pow (R : Type*) : ℕ → Type _
  | 0 => R
  | k + 1 => Fin 2 → Fin 2 → Mat2Pow R k

def mat2PowAdd {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x + y
  | _ + 1, A, B => fun i j => mat2PowAdd (A i j) (B i j)

def mat2PowSub {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x - y
  | _ + 1, A, B => fun i j => mat2PowSub (A i j) (B i j)

def mat2PowNeg {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k
  | 0, x => -x
  | _ + 1, A => fun i j => mat2PowNeg (A i j)

def mat2PowZero {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k
  | 0 => 0
  | _ + 1 => fun _ _ => mat2PowZero

def mat2PowMul {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x * y
  | _ + 1, A, B => fun i j => mat2PowAdd (mat2PowMul (A i 0) (B 0 j)) (mat2PowMul (A i 1) (B 1 j))

/-- Recursive 7-call Strassen block multiplication on `2^k × 2^k` matrices over any `CommRing R`.
Its algebraic correctness is proved separately (`strassenRec_correct`), alongside the standalone
multiplication-count recurrence `strassenRecMulCount`. -/
def strassenRec {R : Type*} [CommRing R] : ∀ {k : ℕ}, Mat2Pow R k → Mat2Pow R k → Mat2Pow R k
  | 0, x, y => x * y
  | _ + 1, A, B =>
    let m1 := strassenRec (mat2PowAdd (A 0 0) (A 1 1)) (mat2PowAdd (B 0 0) (B 1 1))
    let m2 := strassenRec (mat2PowAdd (A 1 0) (A 1 1)) (B 0 0)
    let m3 := strassenRec (A 0 0) (mat2PowSub (B 0 1) (B 1 1))
    let m4 := strassenRec (A 1 1) (mat2PowSub (B 1 0) (B 0 0))
    let m5 := strassenRec (mat2PowAdd (A 0 0) (A 0 1)) (B 1 1)
    let m6 := strassenRec (mat2PowSub (A 1 0) (A 0 0)) (mat2PowAdd (B 0 0) (B 0 1))
    let m7 := strassenRec (mat2PowSub (A 0 1) (A 1 1)) (mat2PowAdd (B 1 0) (B 1 1))
    fun i j =>
      match i, j with
      | 0, 0 => mat2PowAdd (mat2PowSub (mat2PowAdd m1 m4) m5) m7
      | 0, 1 => mat2PowAdd m3 m5
      | 1, 0 => mat2PowAdd m2 m4
      | 1, 1 => mat2PowAdd (mat2PowAdd (mat2PowSub m1 m2) m3) m6

/-- Standalone recurrence for the `7^k` scalar-multiplication count of recursive Strassen at level `k`
(defined independently of `strassenRec`; no instrumented execution-count theorem links the two). -/
def strassenRecMulCount : ℕ → ℕ := Nat.rec 1 (fun _ count => 7 * count)

lemma strassenRecMulCount_eq (k : ℕ) : strassenRecMulCount k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 7 * strassenRecMulCount k = 7 ^ (k + 1)
    rw [ih, pow_succ']

/-- `Mat2Pow R k` is a genuine `AddCommGroup` at every depth `k` with pointwise `+`, `-`, `0`. -/
@[reducible] def mat2PowAddCommGroup {R : Type*} [CommRing R] : ∀ (k : ℕ), AddCommGroup (Mat2Pow R k)
  | 0 => inferInstanceAs (AddCommGroup R)
  | k + 1 =>
    @Pi.addCommGroup (Fin 2) _ (fun _ => @Pi.addCommGroup (Fin 2) _ (fun _ => mat2PowAddCommGroup k))

lemma mat2PowAdd_eq_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b : Mat2Pow R k),
      @HAdd.hAdd _ _ _ (@instHAdd _ (mat2PowAddCommGroup k).toAdd) a b = mat2PowAdd a b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    funext i j
    exact mat2PowAdd_eq_add k (a i j) (b i j)

lemma mat2PowSub_eq_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b : Mat2Pow R k),
      @HSub.hSub _ _ _ (@instHSub _ (mat2PowAddCommGroup k).toSub) a b = mat2PowSub a b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    funext i j
    exact mat2PowSub_eq_sub k (a i j) (b i j)

lemma mat2PowMul_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul (mat2PowAdd a b) c = mat2PowAdd (mat2PowMul a c) (mat2PowMul b c)
  | 0, a, b, c => add_mul a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowAdd, mat2PowMul_add k]
    simp only [hadd]
    abel

lemma mat2PowMul_right_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul a (mat2PowAdd b c) = mat2PowAdd (mat2PowMul a b) (mat2PowMul a c)
  | 0, a, b, c => mul_add a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowAdd, mat2PowMul_right_add k]
    simp only [hadd]
    abel

lemma mat2PowMul_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul (mat2PowSub a b) c = mat2PowSub (mat2PowMul a c) (mat2PowMul b c)
  | 0, a, b, c => sub_mul a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    have hsub : ∀ x y : Mat2Pow R k, mat2PowSub x y = x - y := fun x y => (mat2PowSub_eq_sub k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowSub, mat2PowMul_sub k]
    simp only [hadd, hsub]
    abel

lemma mat2PowMul_right_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (a b c : Mat2Pow R k),
      mat2PowMul a (mat2PowSub b c) = mat2PowSub (mat2PowMul a b) (mat2PowMul a c)
  | 0, a, b, c => mul_sub a b c
  | k + 1, a, b, c => by
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    have hsub : ∀ x y : Mat2Pow R k, mat2PowSub x y = x - y := fun x y => (mat2PowSub_eq_sub k x y).symm
    funext i j
    simp only [mat2PowMul, mat2PowSub, mat2PowMul_right_sub k]
    simp only [hadd, hsub]
    abel

theorem strassenRec_correct {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (A B : Mat2Pow R k), strassenRec A B = mat2PowMul A B := by
  intro k
  induction k with
  | zero => intro A B; rfl
  | succ k ih =>
    intro A B
    let _ : AddCommGroup (Mat2Pow R k) := mat2PowAddCommGroup k
    have hadd : ∀ x y : Mat2Pow R k, mat2PowAdd x y = x + y := fun x y => (mat2PowAdd_eq_add k x y).symm
    have hsub : ∀ x y : Mat2Pow R k, mat2PowSub x y = x - y := fun x y => (mat2PowSub_eq_sub k x y).symm
    funext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, strassenRec, mat2PowMul, ih,
        mat2PowMul_add k, mat2PowMul_right_add k, mat2PowMul_sub k, mat2PowMul_right_sub k]
      simp only [hadd, hsub]
      abel

/-- **Comparison of `strassenRecMulCount k = 7^k` with the `(2^k)^3 = 8^k` Monotone Floors:**
For every `k ≥ 1`, the separately defined Strassen recurrence `strassenRecMulCount k = 7^k` is
strictly smaller than both the tropical `(min, +)` addition count (`≥ 8^k`) and the monotone
arithmetic multiplication count (`≥ 8^k`) for `2^k × 2^k` matrix multiplication. (Algebraic
correctness of the 7-call recursive function `strassenRec` over any `CommRing R` is proved
separately in `strassenRec_correct`.) -/
theorem strassen_recursive_beats_monotone_cube {k : ℕ} (hk : 1 ≤ k)
    (Ct : TropicalCircuit (2 ^ k)) (hCt : Ct.ComputesMinPlusMM (Nat.two_pow_pos k))
    (Cm : MonoArithCircuit (2 ^ k)) (hCm : Cm.ComputesMM) :
    strassenRecMulCount k < Ct.addCount ∧ strassenRecMulCount k < Cm.mulCount := by
  rw [strassenRecMulCount_eq]
  have ht : (2 ^ k) ^ 3 ≤ Ct.addCount := minPlusMM_tropical_add_ge_cube (by positivity) Ct hCt
  have hm : (2 ^ k) ^ 3 ≤ Cm.mulCount := mm_monotone_arith_mul_ge_cube Cm hCm
  have h8 : (2 ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlt : 7 ^ k < 8 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

end Section1MonotoneTropicalAndStrassen

end ApspSethTropical
