module

public import ApspSethTropical.CircuitBounds

@[expose] public section

namespace ApspSethTropical

open scoped BigOperators Classical

/-! ## Section 2 — Vassilevska Williams–Williams (FOCS 2010 / JACM 2018) Subcubic Equivalence Web (`APSP ↔ MinPlusMM ↔ NegativeTriangle`) -/

section Section2ApspSubcubicEquivalenceWeb

/-! ### Section 2A — Tropical `(min, +)` Matrix Semiring over `WithTop ℤ`, Walks, & Bellman–Ford Stabilization -/

/-- Tropical matrix over `WithTop ℤ` (`⊤` encodes `+∞` / absent edge). -/
abbrev TropMat (α β : Type*) := α → β → WithTop ℤ

lemma withTop_add_min_left (a b c : WithTop ℤ) :
    a + min b c = min (a + b) (a + c) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add (le_refl a) h)]
  · rw [min_eq_right h, min_eq_right (add_le_add (le_refl a) h)]

lemma withTop_min_add_right (a b c : WithTop ℤ) :
    min a b + c = min (a + c) (b + c) := by
  rw [add_comm, withTop_add_min_left, add_comm c a, add_comm c b]

lemma withTop_add_inf {ι : Type*} (s : Finset ι) (a : WithTop ℤ) (f : ι → WithTop ℤ) :
    a + s.inf f = s.inf (fun x => a + f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    change a + min (f x) (t.inf f) = min (a + f x) (t.inf (fun y => a + f y))
    rw [withTop_add_min_left, ih]

lemma withTop_inf_add {ι : Type*} (s : Finset ι) (f : ι → WithTop ℤ) (b : WithTop ℤ) :
    s.inf f + b = s.inf (fun x => f x + b) := by
  rw [add_comm, withTop_add_inf]
  apply Finset.inf_congr rfl
  intro x _; exact add_comm b (f x)

lemma withTop_exists_eq_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → WithTop ℤ) :
    ∃ x ∈ s, s.inf f = f x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨x, hxt, hfx⟩
      rw [Finset.inf_insert, hfx]
      rcases le_total (f a) (f x) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a t, min_eq_left hle⟩
      · exact ⟨x, Finset.mem_insert_of_mem hxt, min_eq_right hle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, by simp⟩

lemma withTop_inf_eq_top_or_exists {ι : Type*} (s : Finset ι) (f : ι → WithTop ℤ) :
    s.inf f = ⊤ ∨ ∃ x ∈ s, s.inf f = f x := by
  by_cases hs : s.Nonempty
  · exact Or.inr (withTop_exists_eq_inf s hs f)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs; exact Or.inl rfl

lemma withTop_le_add_of_nonneg_right {a c : WithTop ℤ} (hc : (0 : WithTop ℤ) ≤ c) :
    a ≤ a + c := by
  simpa using add_le_add (le_refl a) hc

/-- Exact tropical `(min, +)` matrix multiplication over `WithTop ℤ`. -/
def minPlusMul {α β γ : Type*} [Fintype β] (A : TropMat α β) (B : TropMat β γ) : TropMat α γ :=
  fun i k => Finset.univ.inf (fun j => A i j + B j k)

/-- Tropical identity matrix (`0` on diagonal, `⊤` off-diagonal). -/
def tropId (α : Type*) [DecidableEq α] : TropMat α α :=
  fun i j => if i = j then (0 : WithTop ℤ) else ⊤

/-- Pointwise tropical addition (`min`). -/
def tropMin {α β : Type*} (A B : TropMat α β) : TropMat α β :=
  fun i j => min (A i j) (B i j)

lemma minPlusMul_le {α β γ : Type*} [Fintype β]
    (A : TropMat α β) (B : TropMat β γ) (i : α) (j : β) (k : γ) :
    minPlusMul A B i k ≤ A i j + B j k :=
  Finset.inf_le (Finset.mem_univ j)

lemma le_minPlusMul_iff {α β γ : Type*} [Fintype β]
    (A : TropMat α β) (B : TropMat β γ) (i : α) (k : γ) (z : WithTop ℤ) :
    z ≤ minPlusMul A B i k ↔ ∀ j : β, z ≤ A i j + B j k := by
  simp only [minPlusMul, Finset.le_inf_iff, Finset.mem_univ, forall_true_left]

lemma minPlusMul_mono {α β γ : Type*} [Fintype β]
    {A₁ A₂ : TropMat α β} {B₁ B₂ : TropMat β γ}
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ j k, B₁ j k ≤ B₂ j k) :
    ∀ i k, minPlusMul A₁ B₁ i k ≤ minPlusMul A₂ B₂ i k := by
  intro i k
  rw [le_minPlusMul_iff]
  intro j
  exact le_trans (minPlusMul_le A₁ B₁ i j k) (add_le_add (hA i j) (hB j k))

lemma minPlusMul_assoc {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : TropMat α β) (B : TropMat β γ) (C : TropMat γ δ) :
    minPlusMul (minPlusMul A B) C = minPlusMul A (minPlusMul B C) := by
  funext i l
  apply le_antisymm
  · rw [le_minPlusMul_iff]
    intro j
    unfold minPlusMul
    rw [withTop_add_inf, Finset.le_inf_iff]
    intro k _
    calc minPlusMul (minPlusMul A B) C i l
        ≤ minPlusMul A B i k + C k l := minPlusMul_le _ _ i k l
      _ ≤ (A i j + B j k) + C k l := add_le_add (minPlusMul_le A B i j k) (le_refl _)
      _ = A i j + (B j k + C k l) := add_assoc _ _ _
  · rw [le_minPlusMul_iff]
    intro k
    unfold minPlusMul
    rw [withTop_inf_add, Finset.le_inf_iff]
    intro j _
    calc minPlusMul A (minPlusMul B C) i l
        ≤ A i j + minPlusMul B C j l := minPlusMul_le _ _ i j l
      _ ≤ A i j + (B j k + C k l) := add_le_add (le_refl _) (minPlusMul_le B C j k l)
      _ = (A i j + B j k) + C k l := (add_assoc _ _ _).symm

lemma minPlusMul_tropId {α β : Type*} [Fintype β] [DecidableEq β] (A : TropMat α β) :
    minPlusMul A (tropId β) = A := by
  funext i j
  apply le_antisymm
  · simpa [tropId] using minPlusMul_le A (tropId β) i j j
  · rw [le_minPlusMul_iff]
    intro k
    by_cases h : k = j
    · subst h; simp [tropId]
    · simp [tropId, h]

lemma tropId_minPlusMul {α β : Type*} [Fintype α] [DecidableEq α] (A : TropMat α β) :
    minPlusMul (tropId α) A = A := by
  funext i j
  apply le_antisymm
  · simpa [tropId] using minPlusMul_le (tropId α) A i i j
  · rw [le_minPlusMul_iff]
    intro k
    by_cases h : i = k
    · subst h; simp [tropId]
    · simp [tropId, h]

/-- Directed walks on a vertex type `V`, carrying exact length and tropical edge-weight sum. -/
inductive DWalk (V : Type*) : V → V → Type _ where
  | nil (u : V) : DWalk V u u
  | cons {u v w : V} (rest : DWalk V v w) : DWalk V u w

def DWalk.length {V : Type*} : ∀ {u v : V}, DWalk V u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons rest => rest.length + 1

def DWalk.weight {V : Type*} (W : TropMat V V) : ∀ {u v : V}, DWalk V u v → WithTop ℤ
  | _, _, .nil _ => 0
  | u, _, @DWalk.cons _ _ v _ rest => W u v + rest.weight W

def DWalk.append {V : Type*} : ∀ {u v w : V}, DWalk V u v → DWalk V v w → DWalk V u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons rest, q => .cons (rest.append q)

lemma DWalk.length_append {V : Type*} {u v w : V} (p : DWalk V u v) (q : DWalk V v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [DWalk.append, DWalk.length]
  | cons rest ih => simp [DWalk.append, DWalk.length, ih]; omega

lemma DWalk.weight_append {V : Type*} (W : TropMat V V) {u v w : V}
    (p : DWalk V u v) (q : DWalk V v w) :
    (p.append q).weight W = p.weight W + q.weight W := by
  induction p with
  | nil _ => simp [DWalk.append, DWalk.weight]
  | cons rest ih => simp [DWalk.append, DWalk.weight, ih, add_assoc]

def DWalk.verts {V : Type*} : ∀ {u v : V}, DWalk V u v → List V
  | _, _, .nil u => [u]
  | u, _, .cons rest => u :: rest.verts

lemma DWalk.verts_length {V : Type*} {u v : V} (p : DWalk V u v) :
    p.verts.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons rest ih => simp [DWalk.verts, DWalk.length, ih]

lemma DWalk.split_at_mem {V : Type*} (W : TropMat V V) {u v x : V}
    (p : DWalk V u v) (hx : x ∈ p.verts) :
    ∃ (p₁ : DWalk V u x) (p₂ : DWalk V x v),
      p₁.length + p₂.length = p.length ∧
      p.weight W = p₁.weight W + p₂.weight W := by
  induction p with
  | nil u =>
    simp only [DWalk.verts, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil x, .nil x, by simp [DWalk.length], by simp [DWalk.weight]⟩
  | @cons a b c rest ih =>
    simp only [DWalk.verts, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨.nil x, .cons rest, by simp [DWalk.length], by simp [DWalk.weight]⟩
    · rcases ih hmem with ⟨p₁, p₂, hlen, hwt⟩
      exact ⟨.cons p₁, p₂, by simp [DWalk.length]; omega, by simp [DWalk.weight, hwt, add_assoc]⟩

lemma DWalk.cycle_split_of_not_nodup {V : Type*} (W : TropMat V V) {u v : V}
    (p : DWalk V u v) (hnd : ¬ p.verts.Nodup) :
    ∃ (x : V) (p₁ : DWalk V u x) (c : DWalk V x x) (p₂ : DWalk V x v),
      0 < c.length ∧ p₁.length + p₂.length < p.length ∧
      p.weight W = p₁.weight W + c.weight W + p₂.weight W := by
  induction p with
  | nil u =>
    exact absurd (List.nodup_singleton u) hnd
  | @cons a b d rest ih =>
    simp only [DWalk.verts, List.nodup_cons, not_and] at hnd
    by_cases hmem : a ∈ rest.verts
    · rcases rest.split_at_mem W hmem with ⟨r₁, r₂, hlen, hwt⟩
      refine ⟨a, .nil a, .cons r₁, r₂, by simp [DWalk.length], by simp [DWalk.length]; omega, ?_⟩
      simp [DWalk.weight, hwt, add_assoc]
    · rcases ih (hnd hmem) with ⟨x, p₁, c, p₂, hcl, hlen, hwt⟩
      refine ⟨x, .cons p₁, c, p₂, hcl, by simp [DWalk.length]; omega, ?_⟩
      simp [DWalk.weight, hwt, add_assoc]

/-- Absence of negative-weight directed cycles: every closed walk has tropical weight `≥ 0`. -/
def NoNegCycle {V : Type*} (W : TropMat V V) : Prop :=
  ∀ (x : V) (c : DWalk V x x), (0 : WithTop ℤ) ≤ c.weight W

/-- Pigeonhole cycle elimination: under `NoNegCycle W`, every walk of arbitrary length can be
reduced to a walk of length `≤ Fintype.card V - 1` with no greater weight. -/
theorem dwalk_reduce_noNegCycle {V : Type*} [Fintype V] (W : TropMat V V)
    (hNNC : NoNegCycle W) :
    ∀ (L : ℕ) {u v : V} (p : DWalk V u v), p.length ≤ L →
      ∃ (q : DWalk V u v), q.length ≤ Fintype.card V - 1 ∧ q.weight W ≤ p.weight W := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u v p hpL
    by_cases hlen : p.length ≤ Fintype.card V - 1
    · exact ⟨p, hlen, le_refl _⟩
    · have hnd : ¬ p.verts.Nodup := by
        intro hnodup
        have hcard : p.verts.length ≤ Fintype.card V := hnodup.length_le_card
        rw [p.verts_length] at hcard
        omega
      rcases p.cycle_split_of_not_nodup W hnd with ⟨x, p₁, c, p₂, _, hlt, hwt⟩
      let p' : DWalk V u v := p₁.append p₂
      have hp'_len : p'.length < p.length := by rw [DWalk.length_append]; exact hlt
      have hp'_wt : p'.weight W ≤ p.weight W := by
        rw [DWalk.weight_append, hwt]
        exact add_le_add (withTop_le_add_of_nonneg_right (hNNC x c)) (le_refl _)
      rcases ih p'.length (by omega) p' (le_refl _) with ⟨q, hql, hqw⟩
      exact ⟨q, hql, le_trans hqw hp'_wt⟩

/-- Bellman–Ford minimum-weight path DP matrix using at most `k` edges. -/
def distAtMost {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) : ℕ → TropMat V V
  | 0 => tropId V
  | k + 1 => tropMin (distAtMost W k) (minPlusMul (distAtMost W k) W)

/-- Minimum-weight directed walk distance matrix over walks of at most `Fintype.card V - 1` edges
(equals the unconstrained all-pairs shortest-path distance under `NoNegCycle W`). -/
def apspDist {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) : TropMat V V :=
  distAtMost W (Fintype.card V - 1)

lemma distAtMost_mono_steps {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (u v : V) :
    distAtMost W k₂ u v ≤ distAtMost W k₁ u v := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans (min_le_left _ _) ih

lemma distAtMost_le_dwalk {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) :
    ∀ (k : ℕ) {u v : V} (p : DWalk V u v), p.length ≤ k →
      distAtMost W k u v ≤ p.weight W := by
  intro k
  induction k with
  | zero =>
    intro u v p hp
    cases p with
    | nil u => simp [distAtMost, tropId, DWalk.weight]
    | cons rest => simp [DWalk.length] at hp
  | succ k ih =>
    intro u v p hp
    cases p with
    | nil u =>
      exact le_trans (min_le_left _ _) (ih (.nil u) (by simp [DWalk.length]))
    | cons rest =>
      have hsplit_last : ∀ {x y : V} (q : DWalk V x y), 0 < q.length →
          ∃ (z : V) (q₁ : DWalk V x z), q₁.length + 1 = q.length ∧
            q.weight W = q₁.weight W + W z y := by
        intro x y q
        induction q with
        | nil _ => intro h; simp [DWalk.length] at h
        | @cons x' y' z' r ihr =>
          intro _
          cases r with
          | nil _ =>
            exact ⟨x', .nil x', by simp [DWalk.length], by simp [DWalk.weight]⟩
          | cons r' =>
            rcases ihr (by simp [DWalk.length]) with ⟨w, q₁, hl, hw⟩
            refine ⟨w, .cons q₁, by simp only [DWalk.length] at hl ⊢; omega, ?_⟩
            calc (DWalk.cons (DWalk.cons r')).weight W
                = W x' y' + (DWalk.cons r').weight W := rfl
              _ = W x' y' + (q₁.weight W + W w z') := by rw [hw]
              _ = (W x' y' + q₁.weight W) + W w z' := (add_assoc _ _ _).symm
              _ = (DWalk.cons q₁).weight W + W w z' := rfl
      rcases hsplit_last (.cons rest) (by simp [DWalk.length]) with ⟨z, q₁, hlen, hwt⟩
      rw [hwt]
      calc distAtMost W (k + 1) u v
          ≤ minPlusMul (distAtMost W k) W u v := min_le_right _ _
        _ ≤ distAtMost W k u z + W z v := minPlusMul_le _ _ u z v
        _ ≤ q₁.weight W + W z v := add_le_add (ih q₁ (by simp only [DWalk.length] at hp hlen; omega)) (le_refl _)

lemma exists_dwalk_eq_distAtMost {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V) :
    ∀ (k : ℕ) (u v : V),
      distAtMost W k u v = ⊤ ∨ ∃ p : DWalk V u v, p.length ≤ k ∧ p.weight W = distAtMost W k u v := by
  intro k
  induction k with
  | zero =>
    intro u v
    by_cases h : u = v
    · subst h; right; exact ⟨.nil u, le_refl 0, by simp [distAtMost, tropId, DWalk.weight]⟩
    · left; simp [distAtMost, tropId, h]
  | succ k ih =>
    intro u v
    have hdef : distAtMost W (k + 1) u v = min (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v) := rfl
    rw [hdef]
    rcases le_total (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v) with hle | hle
    · rw [min_eq_left hle]
      rcases ih u v with htop | ⟨p, hl, hw⟩
      · exact Or.inl htop
      · exact Or.inr ⟨p, by omega, hw⟩
    · rw [min_eq_right hle]
      rcases withTop_inf_eq_top_or_exists Finset.univ (fun x => distAtMost W k u x + W x v) with htop | ⟨x, _, hfx⟩
      · exact Or.inl htop
      · have hfx' : minPlusMul (distAtMost W k) W u v = distAtMost W k u x + W x v := hfx
        rcases ih u x with hxtop | ⟨p, hl, hw⟩
        · left; rw [hfx', hxtop, top_add]
        · right
          refine ⟨p.append (.cons (u := x) (.nil v)), by rw [DWalk.length_append]; simp [DWalk.length]; omega, ?_⟩
          rw [DWalk.weight_append, hw, hfx']; simp [DWalk.weight]

/-- **Bellman–Ford Stabilization Theorem:** under `NoNegCycle W`, for ALL `k ≥ |V| - 1`,
`distAtMost W k = apspDist W` (and `apspDist W u v` lower-bounds EVERY walk of ANY length!). -/
theorem apspDist_le_dwalk {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) {u v : V} (p : DWalk V u v) :
    apspDist W u v ≤ p.weight W := by
  rcases dwalk_reduce_noNegCycle W hNNC p.length p (le_refl _) with ⟨q, hql, hqw⟩
  exact le_trans (distAtMost_le_dwalk W (Fintype.card V - 1) q hql) hqw

theorem distAtMost_stabilizes {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    distAtMost W k = apspDist W := by
  funext u v
  apply le_antisymm
  · exact distAtMost_mono_steps W hk u v
  · rcases exists_dwalk_eq_distAtMost W k u v with htop | ⟨p, _, hw⟩
    · rw [htop]; exact le_top
    · rw [← hw]; exact apspDist_le_dwalk W hNNC p

lemma apspDist_self_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) (u : V) :
    apspDist W u u = 0 := by
  apply le_antisymm
  · simpa [DWalk.weight] using apspDist_le_dwalk W hNNC (.nil u)
  · rcases exists_dwalk_eq_distAtMost W (Fintype.card V - 1) u u with htop | ⟨p, _, hw⟩
    · change apspDist W u u = ⊤ at htop; rw [htop]; exact le_top
    · change p.weight W = apspDist W u u at hw; rw [← hw]; exact hNNC u p

lemma apspDist_le_edge {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) (u v : V) :
    apspDist W u v ≤ W u v := by
  simpa [DWalk.weight] using apspDist_le_dwalk W hNNC (.cons (.nil v) : DWalk V u v)

lemma apspDist_triangle {V : Type*} [Fintype V] [DecidableEq V] (W : TropMat V V)
    (hNNC : NoNegCycle W) (u v w : V) :
    apspDist W u w ≤ apspDist W u v + apspDist W v w := by
  rcases exists_dwalk_eq_distAtMost W (Fintype.card V - 1) u v with ht1 | ⟨p₁, _, hw1⟩
  · change apspDist W u v = ⊤ at ht1; rw [ht1, top_add]; exact le_top
  · rcases exists_dwalk_eq_distAtMost W (Fintype.card V - 1) v w with ht2 | ⟨p₂, _, hw2⟩
    · change apspDist W v w = ⊤ at ht2; rw [ht2, add_top]; exact le_top
    · change p₁.weight W = apspDist W u v at hw1
      change p₂.weight W = apspDist W v w at hw2
      rw [← hw1, ← hw2, ← DWalk.weight_append]
      exact apspDist_le_dwalk W hNNC (p₁.append p₂)

/-! ### Section 2B — `MinPlusMM ≤_3 APSP` via Explicit `3n`-Vertex Directed Tripartite Graph -/

/-- Explicit `3n`-vertex directed tripartite graph encoding `A ⋆ B` inside `APSP(3n)`:
layer `0 → 1` carries `A`, layer `1 → 2` carries `B`, all other edges have weight `⊤`. -/
def tripartiteWeight {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    TropMat (Fin 3 × Fin n) (Fin 3 × Fin n) :=
  fun u v =>
    if u.1 = 0 ∧ v.1 = 1 then A u.2 v.2
    else if u.1 = 1 ∧ v.1 = 2 then B u.2 v.2
    else ⊤

lemma tripartiteWeight_dwalk_layer {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    ∀ {u v : Fin 3 × Fin n} (p : DWalk (Fin 3 × Fin n) u v),
      p.weight (tripartiteWeight A B) ≠ ⊤ → u.1.val + p.length = v.1.val := by
  intro u v p
  induction p with
  | nil u => intro _; simp [DWalk.length]
  | @cons x y z rest ih =>
    intro hne
    simp only [DWalk.weight] at hne
    have hx_ne : tripartiteWeight A B x y ≠ ⊤ := fun h => hne (by rw [h, top_add])
    have hr_ne : rest.weight (tripartiteWeight A B) ≠ ⊤ := fun h => hne (by rw [h, add_top])
    have hstep : x.1.val + 1 = y.1.val := by
      unfold tripartiteWeight at hx_ne
      split_ifs at hx_ne with h1 h2
      · rw [h1.1, h1.2]; decide
      · rw [h2.1, h2.2]; decide
      · exact absurd rfl hx_ne
    have hrest := ih hr_ne
    simp only [DWalk.length]; omega

/-- The `3n`-vertex tripartite graph is a DAG and therefore has **zero negative cycles**
for ALL tropical matrices `A, B` (even with arbitrary negative integer weights!). -/
theorem tripartiteWeight_noNegCycle {n : ℕ} (A B : TropMat (Fin n) (Fin n)) :
    NoNegCycle (tripartiteWeight A B) := by
  intro x c
  cases c with
  | nil _ => simp [DWalk.weight]
  | @cons _ y _ rest =>
    by_cases htop : (DWalk.cons (u := x) (v := y) rest).weight (tripartiteWeight A B) = ⊤
    · rw [htop]; exact le_top
    · exfalso
      have hl := tripartiteWeight_dwalk_layer A B (.cons (u := x) (v := y) rest) htop
      simp [DWalk.length] at hl

/-- **Exact `MinPlusMM ≤_3 APSP` Identity:**
minimum-weight path distances from layer `0` to layer `2` in the `3n`-vertex tripartite graph equal
`minPlusMul A B` entrywise! -/
theorem minPlusMM_from_apsp_tripartite {n : ℕ} (A B : TropMat (Fin n) (Fin n)) (i k : Fin n) :
    apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k := by
  have hNNC := tripartiteWeight_noNegCycle A B
  apply le_antisymm
  · rw [le_minPlusMul_iff]
    intro j
    let p : DWalk (Fin 3 × Fin n) (0, i) (2, k) :=
      .cons (v := (1, j)) (.cons (v := (2, k)) (.nil (2, k)))
    have hp := apspDist_le_dwalk (tripartiteWeight A B) hNNC p
    simpa [p, DWalk.weight, tripartiteWeight] using hp
  · rcases exists_dwalk_eq_distAtMost (tripartiteWeight A B) (Fintype.card (Fin 3 × Fin n) - 1) (0, i) (2, k) with htop | ⟨p, _, hw⟩
    · change apspDist (tripartiteWeight A B) (0, i) (2, k) = ⊤ at htop
      rw [htop]; exact le_top
    · change p.weight (tripartiteWeight A B) = apspDist (tripartiteWeight A B) (0, i) (2, k) at hw
      rw [← hw]
      by_cases hpTop : p.weight (tripartiteWeight A B) = ⊤
      · rw [hpTop]; exact le_top
      · have hlen := tripartiteWeight_dwalk_layer A B p hpTop
        have hlen2 : p.length = 2 := by simpa using hlen
        cases p with
        | @cons _ y _ r1 =>
          cases r1 with
          | nil _ => simp [DWalk.length] at hlen2
          | @cons _ z _ r2 =>
            cases r2 with
            | nil _ =>
              have hne1 : tripartiteWeight A B (0, i) y ≠ ⊤ := fun h => hpTop (by simp [DWalk.weight, h])
              have hy1 : y.1 = 1 := by
                unfold tripartiteWeight at hne1
                split_ifs at hne1 with h1 h2
                · exact h1.2
                · exfalso; exact absurd h2.1 (by simp)
                · exact absurd rfl hne1
              have hw_eq : (DWalk.cons (u := (0, i)) (v := y) (DWalk.cons (v := (2, k)) (DWalk.nil (2, k)))).weight (tripartiteWeight A B) =
                  A i y.2 + B y.2 k := by
                simp [DWalk.weight, tripartiteWeight, hy1]
              rw [hw_eq]
              exact minPlusMul_le A B i y.2 k
            | cons r3 => simp [DWalk.length] at hlen2

/-- **Conditional Subcubic Complexity Transfer (`MinPlusMM` from `APSP`):**
for `0 ≤ ε ≤ 1` and `0 ≤ c₀`, assuming the reduction-cost hypothesis `hRed`
(`T_MM n ≤ T_APSP (3 * n) + c₀ * n^2`), an `O(N^{3 - ε})` upper bound on `T_APSP` yields an
`O(n^{3 - ε})` upper bound on `T_MM` (same exponent `3 - ε`, explicit constant `C * 3^{3 - ε} + c₀`). -/
theorem apsp_subcubic_implies_minPlusMM_subcubic
    {T_APSP T_MM : ℕ → ℝ} {C c₀ ε : ℝ}
    (_hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAPSP : ∀ N : ℕ, 1 ≤ N → T_APSP N ≤ C * (N : ℝ) ^ (3 - ε))
    (hRed : ∀ n : ℕ, 1 ≤ n → T_MM n ≤ T_APSP (3 * n) + c₀ * (n : ℝ) ^ 2) :
    ∀ n : ℕ, 1 ≤ n → T_MM n ≤ (C * (3 : ℝ) ^ (3 - ε) + c₀) * (n : ℝ) ^ (3 - ε) := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := hRed n hn
  have h2 := hAPSP (3 * n) (by omega)
  have hmul : ((3 * n : ℕ) : ℝ) ^ (3 - ε) = (3 : ℝ) ^ (3 - ε) * (n : ℝ) ^ (3 - ε) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 - ε) := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  calc T_MM n ≤ T_APSP (3 * n) + c₀ * (n : ℝ) ^ 2 := h1
    _ ≤ C * ((3 * n : ℕ) : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ 2 := by linarith
    _ = C * (3 : ℝ) ^ (3 - ε) * (n : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ 2 := by rw [hmul]; ring
    _ ≤ C * (3 : ℝ) ^ (3 - ε) * (n : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ (3 - ε) := by
        nlinarith
    _ = (C * (3 : ℝ) ^ (3 - ε) + c₀) * (n : ℝ) ^ (3 - ε) := by ring

/-! ### Section 2C — `APSP ≤_3 MinPlusMM` via BOTH Repeated Squaring AND `O(1)`-Factor `2×2` Block-Schur Recursion -/

/-- Add `0`-weight self-loops `W₀ := min(I, W)` so tropical matrix powers compute `distAtMost`. -/
def tropLoop {V : Type*} [DecidableEq V] (W : TropMat V V) : TropMat V V :=
  tropMin (tropId V) W

/-- Linear tropical matrix power `M^{\star k}`. -/
def tropicalPow {V : Type*} [Fintype V] [DecidableEq V] (M : TropMat V V) : ℕ → TropMat V V
  | 0 => tropId V
  | k + 1 => minPlusMul (tropicalPow M k) M

/-- Repeated tropical squaring `M^{\star 2^r}` (an `r`-step doubling recurrence; reusing each
intermediate matrix evaluates it with `r` tropical matrix multiplications). -/
def tropicalSqPow {V : Type*} [Fintype V] (M : TropMat V V) : ℕ → TropMat V V
  | 0 => M
  | r + 1 => minPlusMul (tropicalSqPow M r) (tropicalSqPow M r)

lemma tropicalPow_add {V : Type*} [Fintype V] [DecidableEq V] (M : TropMat V V) (a b : ℕ) :
    tropicalPow M (a + b) = minPlusMul (tropicalPow M a) (tropicalPow M b) := by
  induction b with
  | zero => simp [tropicalPow, minPlusMul_tropId]
  | succ b ih =>
    rw [← Nat.add_assoc, tropicalPow, ih, tropicalPow, minPlusMul_assoc]

lemma tropicalSqPow_eq_tropicalPow {V : Type*} [Fintype V] [DecidableEq V]
    (M : TropMat V V) (r : ℕ) :
    tropicalSqPow M r = tropicalPow M (2 ^ r) := by
  induction r with
  | zero =>
    simp [tropicalSqPow, tropicalPow, tropId_minPlusMul]
  | succ r ih =>
    rw [tropicalSqPow, ih, pow_succ, mul_two, tropicalPow_add]

lemma tropicalPow_tropLoop_eq_distAtMost {V : Type*} [Fintype V] [DecidableEq V]
    (W : TropMat V V) (k : ℕ) :
    tropicalPow (tropLoop W) k = distAtMost W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tropicalPow, ih, distAtMost]
    funext u v
    apply le_antisymm
    · change minPlusMul (distAtMost W k) (tropLoop W) u v ≤ min (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v)
      rw [le_min_iff]
      constructor
      · calc minPlusMul (distAtMost W k) (tropLoop W) u v
            ≤ distAtMost W k u v + tropLoop W v v := minPlusMul_le _ _ u v v
          _ ≤ distAtMost W k u v + 0 := add_le_add (le_refl _) (by unfold tropLoop tropMin tropId; simp)
          _ = distAtMost W k u v := add_zero _
      · exact minPlusMul_mono (fun _ _ => le_refl _) (fun _ _ => min_le_right _ _) u v
    · rw [le_minPlusMul_iff]
      intro x
      change min (distAtMost W k u v) (minPlusMul (distAtMost W k) W u v) ≤ distAtMost W k u x + min (tropId V x v) (W x v)
      rw [withTop_add_min_left, le_min_iff]
      constructor
      · by_cases h : x = v
        · subst h; simp [tropId]
        · simp [tropId, h]
      · exact le_trans (min_le_right _ _) (minPlusMul_le _ _ u x v)

/-- **Repeated-Squaring `APSP ≤_3 MinPlusMM` (`⌈log₂ n⌉` calls):**
under `NoNegCycle W`, `r` tropical squarings (`2^r ≥ |V| - 1`) compute `apspDist W` exactly! -/
theorem apsp_from_minPlusMM_repeated_squaring {V : Type*} [Fintype V] [DecidableEq V]
    (W : TropMat V V) (hNNC : NoNegCycle W) {r : ℕ} (hr : Fintype.card V - 1 ≤ 2 ^ r) :
    tropicalSqPow (tropLoop W) r = apspDist W := by
  rw [tropicalSqPow_eq_tropicalPow, tropicalPow_tropLoop_eq_distAtMost]
  exact distAtMost_stabilizes W hNNC hr

/-- **Exact `2×2` Block-Schur APSP Decomposition (`2` `apspDist` + `6` `minPlusMul` calls):**
given a `2 × 2` block-partitioned weight matrix `W` on `α ⊕ β` (allowing unequal block sizes),
expresses the block-Schur formula in terms of two sub-block `apspDist` evaluations
(`E = apspDist A`, `H = apspDist F`) and six `minPlusMul` products
(`P₁, P₂, C ⋆ P₁, X₁₂, X₂₁, X₁₂ ⋆ P₂`) — matching `apspDist W` under `NoNegCycle W`
(`block_apsp_exact_identity`). For equal halves on powers of two, `block_apsp_subcubic_from_minPlusMM`
solves `T(2^{k+1}) ≤ 2 T(2^k) + 6 C (2^k)^α + c₀ (2^{k+1})^2` (`0 ≤ C`, `0 ≤ c₀`, `2 ≤ α`,
`T 1 ≤ C₁`) without an extra `log n` factor. -/
def blockAPSP {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : TropMat (α ⊕ β) (α ⊕ β)) : TropMat (α ⊕ β) (α ⊕ β) :=
  let A : TropMat α α := fun u v => W (Sum.inl u) (Sum.inl v)
  let B : TropMat α β := fun u v => W (Sum.inl u) (Sum.inr v)
  let C : TropMat β α := fun u v => W (Sum.inr u) (Sum.inl v)
  let D : TropMat β β := fun u v => W (Sum.inr u) (Sum.inr v)
  let E : TropMat α α := apspDist A                        -- Recursive APSP #1
  let P₁ : TropMat α β := minPlusMul E B                   -- MinPlusMM #1
  let P₂ : TropMat β α := minPlusMul C E                   -- MinPlusMM #2
  let F : TropMat β β := tropMin D (minPlusMul C P₁)       -- MinPlusMM #3 (Schur complement)
  let H : TropMat β β := apspDist F                        -- Recursive APSP #2
  let X₁₂ : TropMat α β := minPlusMul P₁ H                 -- MinPlusMM #4
  let X₂₁ : TropMat β α := minPlusMul H P₂                 -- MinPlusMM #5
  let X₁₁ : TropMat α α := tropMin E (minPlusMul X₁₂ P₂)   -- MinPlusMM #6
  fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => X₁₁ u v
    | Sum.inl u, Sum.inr v => X₁₂ u v
    | Sum.inr u, Sum.inl v => X₂₁ u v
    | Sum.inr u, Sum.inr v => H u v

/-- Lift a walk inside `α` to a walk inside `α ⊕ β` of identical weight. -/
def DWalk.mapInl {α β : Type*} : ∀ {u v : α}, DWalk α u v → DWalk (α ⊕ β) (Sum.inl u) (Sum.inl v)
  | _, _, .nil u => .nil (Sum.inl u)
  | _, _, .cons rest => .cons rest.mapInl

lemma DWalk.weight_mapInl {α β : Type*} (W : TropMat (α ⊕ β) (α ⊕ β)) {u v : α} (p : DWalk α u v) :
    p.mapInl.weight W = p.weight (fun a b => W (Sum.inl a) (Sum.inl b)) := by
  induction p with
  | nil _ => rfl
  | cons rest ih => simp [DWalk.mapInl, DWalk.weight, ih]

/-- **Exact `2×2` Block-Schur Identity:** under `NoNegCycle W`, BOTH the top-left block `A`
AND the Schur complement `F = min(D, C ⋆ E ⋆ B)` have `NoNegCycle`, AND `blockAPSP W = apspDist W`
identically on all `(α ⊕ β) × (α ⊕ β)` pairs! -/
theorem block_apsp_exact_identity {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W : TropMat (α ⊕ β) (α ⊕ β)) (hNNC : NoNegCycle W) :
    blockAPSP W = apspDist W := by
  let A : TropMat α α := fun u v => W (Sum.inl u) (Sum.inl v)
  let B : TropMat α β := fun u v => W (Sum.inl u) (Sum.inr v)
  let C : TropMat β α := fun u v => W (Sum.inr u) (Sum.inl v)
  let D : TropMat β β := fun u v => W (Sum.inr u) (Sum.inr v)
  let E : TropMat α α := apspDist A
  let P₁ : TropMat α β := minPlusMul E B
  let P₂ : TropMat β α := minPlusMul C E
  let F : TropMat β β := tropMin D (minPlusMul C P₁)
  let H : TropMat β β := apspDist F
  let X₁₂ : TropMat α β := minPlusMul P₁ H
  let X₂₁ : TropMat β α := minPlusMul H P₂
  let X₁₁ : TropMat α α := tropMin E (minPlusMul X₁₂ P₂)
  -- Step 1: NoNegCycle for A and F
  have hNNC_A : NoNegCycle A := by
    intro a c
    rw [← DWalk.weight_mapInl W c]
    exact hNNC (Sum.inl a) c.mapInl
  have hW_le_E : ∀ u v : α, apspDist W (Sum.inl u) (Sum.inl v) ≤ E u v := by
    intro u v
    rcases exists_dwalk_eq_distAtMost A (Fintype.card α - 1) u v with htop | ⟨p, _, hw⟩
    · change E u v = ⊤ at htop; rw [htop]; exact le_top
    · change p.weight A = E u v at hw
      rw [← hw, ← DWalk.weight_mapInl W p]
      exact apspDist_le_dwalk W hNNC p.mapInl
  have hW_le_P1 : ∀ u v, apspDist W (Sum.inl u) (Sum.inr v) ≤ P₁ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro a
    exact le_trans (apspDist_triangle W hNNC (Sum.inl u) (Sum.inl a) (Sum.inr v))
      (add_le_add (hW_le_E u a) (apspDist_le_edge W hNNC (Sum.inl a) (Sum.inr v)))
  have hW_le_P2 : ∀ u v, apspDist W (Sum.inr u) (Sum.inl v) ≤ P₂ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro a
    exact le_trans (apspDist_triangle W hNNC (Sum.inr u) (Sum.inl a) (Sum.inl v))
      (add_le_add (apspDist_le_edge W hNNC (Sum.inr u) (Sum.inl a)) (hW_le_E a v))
  have hW_le_F : ∀ u v, apspDist W (Sum.inr u) (Sum.inr v) ≤ F u v := by
    intro u v
    dsimp only [F, tropMin]
    rw [le_min_iff]
    constructor
    · exact apspDist_le_edge W hNNC (Sum.inr u) (Sum.inr v)
    · rw [le_minPlusMul_iff]
      intro a
      exact le_trans (apspDist_triangle W hNNC (Sum.inr u) (Sum.inl a) (Sum.inr v))
        (add_le_add (apspDist_le_edge W hNNC (Sum.inr u) (Sum.inl a)) (hW_le_P1 a v))
  have hW_le_Fwalk : ∀ {b₁ b₂ : β} (q : DWalk β b₁ b₂),
      apspDist W (Sum.inr b₁) (Sum.inr b₂) ≤ q.weight F := by
    intro b₁ b₂ q
    induction q with
    | nil b =>
      simp only [DWalk.weight]
      rw [apspDist_self_eq_zero W hNNC]
    | @cons x y z rest ih =>
      simp only [DWalk.weight]
      exact le_trans (apspDist_triangle W hNNC (Sum.inr x) (Sum.inr y) (Sum.inr z))
        (add_le_add (hW_le_F x y) ih)
  have hNNC_F : NoNegCycle F := by
    intro b c
    have h1 := hW_le_Fwalk c
    rwa [apspDist_self_eq_zero W hNNC] at h1
  -- Step 2: Upper bound `apspDist W ≤ blockAPSP W` (via triangle inequality!)
  have hW_le_H : ∀ u v, apspDist W (Sum.inr u) (Sum.inr v) ≤ H u v := by
    intro u v
    rcases exists_dwalk_eq_distAtMost F (Fintype.card β - 1) u v with htop | ⟨q, _, hw⟩
    · change H u v = ⊤ at htop; rw [htop]; exact le_top
    · change q.weight F = H u v at hw
      rw [← hw]; exact hW_le_Fwalk q
  have hW_le_X12 : ∀ u v, apspDist W (Sum.inl u) (Sum.inr v) ≤ X₁₂ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro b
    exact le_trans (apspDist_triangle W hNNC (Sum.inl u) (Sum.inr b) (Sum.inr v))
      (add_le_add (hW_le_P1 u b) (hW_le_H b v))
  have hW_le_X21 : ∀ u v, apspDist W (Sum.inr u) (Sum.inl v) ≤ X₂₁ u v := by
    intro u v
    rw [le_minPlusMul_iff]
    intro b
    exact le_trans (apspDist_triangle W hNNC (Sum.inr u) (Sum.inr b) (Sum.inl v))
      (add_le_add (hW_le_H u b) (hW_le_P2 b v))
  have hW_le_X11 : ∀ u v, apspDist W (Sum.inl u) (Sum.inl v) ≤ X₁₁ u v := by
    intro u v
    dsimp only [X₁₁, tropMin]
    rw [le_min_iff]
    constructor
    · exact hW_le_E u v
    · rw [le_minPlusMul_iff]
      intro b
      exact le_trans (apspDist_triangle W hNNC (Sum.inl u) (Sum.inr b) (Sum.inl v))
        (add_le_add (hW_le_X12 u b) (hW_le_P2 b v))
  -- Step 3: Lower bound `blockAPSP W ≤ p.weight W` for EVERY walk `p : DWalk (α ⊕ β) x y`
  -- via left-step closure (`blockAPSP W x x ≤ 0` and `blockAPSP W x z ≤ W x y + blockAPSP W y z`).
  have hblock_self : ∀ x : α ⊕ β, blockAPSP W x x ≤ 0 := by
    intro x
    cases x with
    | inl u =>
      exact le_trans (min_le_left _ _) (by rw [apspDist_self_eq_zero A hNNC_A u])
    | inr b =>
      exact le_of_eq (apspDist_self_eq_zero F hNNC_F b)
  have hE_left : ∀ a₁ a₂ a₃, E a₁ a₃ ≤ A a₁ a₂ + E a₂ a₃ := fun a₁ a₂ a₃ =>
    le_trans (apspDist_triangle A hNNC_A a₁ a₂ a₃) (add_le_add (apspDist_le_edge A hNNC_A a₁ a₂) (le_refl _))
  have hP1_left : ∀ a₁ a₂ b, P₁ a₁ b ≤ A a₁ a₂ + P₁ a₂ b := by
    intro a₁ a₂ b
    change P₁ a₁ b ≤ A a₁ a₂ + Finset.univ.inf (fun a₃ => E a₂ a₃ + B a₃ b)
    rw [withTop_add_inf, Finset.le_inf_iff]
    intro a₃ _
    calc P₁ a₁ b ≤ E a₁ a₃ + B a₃ b := minPlusMul_le E B a₁ a₃ b
      _ ≤ (A a₁ a₂ + E a₂ a₃) + B a₃ b := add_le_add (hE_left a₁ a₂ a₃) (le_refl _)
      _ = A a₁ a₂ + (E a₂ a₃ + B a₃ b) := add_assoc _ _ _
  have hP1_edge : ∀ a b, P₁ a b ≤ B a b := fun a b => by
    calc P₁ a b ≤ E a a + B a b := minPlusMul_le E B a a b
      _ = B a b := by dsimp only [E]; rw [apspDist_self_eq_zero A hNNC_A a, zero_add]
  have hF_step : ∀ b₁ a b₂, F b₁ b₂ ≤ C b₁ a + P₁ a b₂ := fun b₁ a b₂ =>
    le_trans (min_le_right _ _) (minPlusMul_le C P₁ b₁ a b₂)
  have hH_left : ∀ b₁ b₂ b₃, H b₁ b₃ ≤ F b₁ b₂ + H b₂ b₃ := fun b₁ b₂ b₃ =>
    le_trans (apspDist_triangle F hNNC_F b₁ b₂ b₃) (add_le_add (apspDist_le_edge F hNNC_F b₁ b₂) (le_refl _))
  have hblock_step : ∀ x y z : α ⊕ β, blockAPSP W x z ≤ W x y + blockAPSP W y z := by
    intro x y z
    cases x with
    | inl u =>
      cases y with
      | inl a =>
        cases z with
        | inl v =>
          -- X₁₁ u v ≤ A u a + X₁₁ a v
          change X₁₁ u v ≤ A u a + min (E a v) (minPlusMul X₁₂ P₂ a v)
          rw [withTop_add_min_left, le_min_iff]
          constructor
          · exact le_trans (min_le_left _ _) (hE_left u a v)
          · unfold minPlusMul
            rw [withTop_add_inf, Finset.le_inf_iff]
            intro b _
            change X₁₁ u v ≤ A u a + (Finset.univ.inf (fun b' => P₁ a b' + H b' b) + P₂ b v)
            rw [withTop_inf_add, withTop_add_inf, Finset.le_inf_iff]
            intro b' _
            calc X₁₁ u v ≤ X₁₂ u b + P₂ b v := le_trans (min_le_right _ _) (minPlusMul_le X₁₂ P₂ u b v)
              _ ≤ (P₁ u b' + H b' b) + P₂ b v := add_le_add (minPlusMul_le P₁ H u b' b) (le_refl _)
              _ ≤ ((A u a + P₁ a b') + H b' b) + P₂ b v :=
                  add_le_add (add_le_add (hP1_left u a b') (le_refl _)) (le_refl _)
              _ = A u a + ((P₁ a b' + H b' b) + P₂ b v) := by simp [add_assoc]
        | inr b =>
          -- X₁₂ u b ≤ A u a + X₁₂ a b
          change X₁₂ u b ≤ A u a + Finset.univ.inf (fun b' => P₁ a b' + H b' b)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b' _
          calc X₁₂ u b ≤ P₁ u b' + H b' b := minPlusMul_le P₁ H u b' b
            _ ≤ (A u a + P₁ a b') + H b' b := add_le_add (hP1_left u a b') (le_refl _)
            _ = A u a + (P₁ a b' + H b' b) := add_assoc _ _ _
      | inr b =>
        cases z with
        | inl v =>
          -- X₁₁ u v ≤ B u b + X₂₁ b v
          change X₁₁ u v ≤ B u b + Finset.univ.inf (fun b' => H b b' + P₂ b' v)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b' _
          calc X₁₁ u v ≤ X₁₂ u b' + P₂ b' v := le_trans (min_le_right _ _) (minPlusMul_le X₁₂ P₂ u b' v)
            _ ≤ (P₁ u b + H b b') + P₂ b' v := add_le_add (minPlusMul_le P₁ H u b b') (le_refl _)
            _ ≤ (B u b + H b b') + P₂ b' v := add_le_add (add_le_add (hP1_edge u b) (le_refl _)) (le_refl _)
            _ = B u b + (H b b' + P₂ b' v) := add_assoc _ _ _
        | inr b₂ =>
          -- X₁₂ u b₂ ≤ B u b + H b b₂
          change X₁₂ u b₂ ≤ B u b + H b b₂
          calc X₁₂ u b₂ ≤ P₁ u b + H b b₂ := minPlusMul_le P₁ H u b b₂
            _ ≤ B u b + H b b₂ := add_le_add (hP1_edge u b) (le_refl _)
    | inr b =>
      cases y with
      | inl a =>
        cases z with
        | inl v =>
          -- X₂₁ b v ≤ C b a + X₁₁ a v
          change X₂₁ b v ≤ C b a + min (E a v) (minPlusMul X₁₂ P₂ a v)
          rw [withTop_add_min_left, le_min_iff]
          constructor
          · calc X₂₁ b v ≤ H b b + P₂ b v := minPlusMul_le H P₂ b b v
              _ = P₂ b v := by dsimp only [H]; rw [apspDist_self_eq_zero F hNNC_F b, zero_add]
              _ ≤ C b a + E a v := minPlusMul_le C E b a v
          · unfold minPlusMul
            rw [withTop_add_inf, Finset.le_inf_iff]
            intro b' _
            change X₂₁ b v ≤ C b a + (Finset.univ.inf (fun b'' => P₁ a b'' + H b'' b') + P₂ b' v)
            rw [withTop_inf_add, withTop_add_inf, Finset.le_inf_iff]
            intro b'' _
            calc X₂₁ b v ≤ H b b' + P₂ b' v := minPlusMul_le H P₂ b b' v
              _ ≤ (F b b'' + H b'' b') + P₂ b' v := add_le_add (hH_left b b'' b') (le_refl _)
              _ ≤ ((C b a + P₁ a b'') + H b'' b') + P₂ b' v :=
                  add_le_add (add_le_add (hF_step b a b'') (le_refl _)) (le_refl _)
              _ = C b a + ((P₁ a b'' + H b'' b') + P₂ b' v) := by simp [add_assoc]
        | inr b₂ =>
          -- H b b₂ ≤ C b a + X₁₂ a b₂
          change H b b₂ ≤ C b a + Finset.univ.inf (fun b' => P₁ a b' + H b' b₂)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b' _
          calc H b b₂ ≤ F b b' + H b' b₂ := hH_left b b' b₂
            _ ≤ (C b a + P₁ a b') + H b' b₂ := add_le_add (hF_step b a b') (le_refl _)
            _ = C b a + (P₁ a b' + H b' b₂) := add_assoc _ _ _
      | inr b' =>
        cases z with
        | inl v =>
          -- X₂₁ b v ≤ D b b' + X₂₁ b' v
          change X₂₁ b v ≤ D b b' + Finset.univ.inf (fun b'' => H b' b'' + P₂ b'' v)
          rw [withTop_add_inf, Finset.le_inf_iff]
          intro b'' _
          calc X₂₁ b v ≤ H b b'' + P₂ b'' v := minPlusMul_le H P₂ b b'' v
            _ ≤ (F b b' + H b' b'') + P₂ b'' v := add_le_add (hH_left b b' b'') (le_refl _)
            _ ≤ (D b b' + H b' b'') + P₂ b'' v := add_le_add (add_le_add (min_le_left _ _) (le_refl _)) (le_refl _)
            _ = D b b' + (H b' b'' + P₂ b'' v) := add_assoc _ _ _
        | inr b₂ =>
          -- H b b₂ ≤ D b b' + H b' b₂
          change H b b₂ ≤ D b b' + H b' b₂
          exact le_trans (hH_left b b' b₂) (add_le_add (min_le_left _ _) (le_refl _))
  have hblock_le_dwalk : ∀ {x y : α ⊕ β} (p : DWalk (α ⊕ β) x y), blockAPSP W x y ≤ p.weight W := by
    intro x y p
    induction p with
    | nil u => exact hblock_self u
    | @cons u v w rest ih =>
      simp only [DWalk.weight]
      exact le_trans (hblock_step u v w) (add_le_add (le_refl (W u v)) ih)
  -- Combine both directions!
  funext x y
  apply le_antisymm
  · rcases exists_dwalk_eq_distAtMost W (Fintype.card (α ⊕ β) - 1) x y with htop | ⟨p, _, hw⟩
    · change apspDist W x y = ⊤ at htop; rw [htop]; exact le_top
    · change p.weight W = apspDist W x y at hw
      rw [← hw]; exact hblock_le_dwalk p
  · cases x with
    | inl u => cases y with
      | inl v => exact hW_le_X11 u v
      | inr v => exact hW_le_X12 u v
    | inr u => cases y with
      | inl v => exact hW_le_X21 u v
      | inr v => exact hW_le_H u v

/-- **Exact `O(1)`-Factor Master Theorem for `2×2` Block-Schur `APSP ≤_3 MinPlusMM` (ZERO `log n` loss!):**
from base bound `T 1 ≤ C₁` and recurrence `T(2^{k+1}) ≤ 2 T(2^k) + 6 C (2^k)^α + c₀ (2^{k+1})^2`
with `α ≥ 2` and `0 ≤ c₀`, we obtain `T(2^k) ≤ K · (2^k)^α` for ALL `k : ℕ` with
`K = max C₁ ((6 C + 4 c₀) / (2^α - 2))`! -/
theorem block_apsp_subcubic_from_minPlusMM
    {T : ℕ → ℝ} {C C₁ c₀ α : ℝ}
    (_hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hα : 2 ≤ α)
    (hBase : T 1 ≤ C₁)
    (hRec : ∀ k : ℕ, T (2 ^ (k + 1)) ≤
      2 * T (2 ^ k) + 6 * C * ((2 ^ k : ℕ) : ℝ) ^ α + c₀ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) :
    let K := max C₁ ((6 * C + 4 * c₀) / ((2 : ℝ) ^ α - 2))
    ∀ k : ℕ, T (2 ^ k) ≤ K * ((2 ^ k : ℕ) : ℝ) ^ α := by
  intro K k
  have h2α_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ α := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ α - 2 := by linarith
  have hK_ge : (6 * C + 4 * c₀) / ((2 : ℝ) ^ α - 2) ≤ K := le_max_right _ _
  have hK_mul : 6 * C + 4 * c₀ ≤ K * ((2 : ℝ) ^ α - 2) := (div_le_iff₀ hden_pos).mp hK_ge
  induction k with
  | zero =>
    have hK1 : C₁ ≤ K := le_max_left _ _
    simpa using le_trans hBase hK1
  | succ k ih =>
    have hpow_pos : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α := by positivity
    have h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hpow_step : ((2 ^ (k + 1) : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ α := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    have hsq_le : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 ^ k : ℕ) : ℝ) ^ α := by
      have h1 : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [show ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2 by norm_cast]
        push_cast; ring
      have h2 : ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le h2k_ge1 hα
      linarith
    calc T (2 ^ (k + 1))
        ≤ 2 * T (2 ^ k) + 6 * C * ((2 ^ k : ℕ) : ℝ) ^ α + c₀ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2 := hRec k
      _ ≤ 2 * (K * ((2 ^ k : ℕ) : ℝ) ^ α) + 6 * C * ((2 ^ k : ℕ) : ℝ) ^ α +
          c₀ * (4 * ((2 ^ k : ℕ) : ℝ) ^ α) := by
            have := mul_le_mul_of_nonneg_left hsq_le hc₀
            linarith
      _ = (2 * K + (6 * C + 4 * c₀)) * ((2 ^ k : ℕ) : ℝ) ^ α := by ring
      _ ≤ (2 * K + K * ((2 : ℝ) ^ α - 2)) * ((2 ^ k : ℕ) : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) hpow_pos
      _ = K * ((2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ α) := by ring
      _ = K * ((2 ^ (k + 1) : ℕ) : ℝ) ^ α := by rw [← hpow_step]

/-! ### Section 2D — `NegativeTriangle ↔ MinPlusMM` (Vassilevska Williams–Williams FOCS 2010, Theorem 1.1) -/

/-- Exact tripartite Negative Triangle predicate on integer `n × n` matrices `A, B, C`. -/
def HasNegTriangle {n : ℕ} (A B C : Fin n → Fin n → ℤ) : Prop :=
  ∃ i j k : Fin n, A i j + B j k + C k i < 0

/-- **Easy Direction (`NegativeTriangle ≤_3 MinPlusMM`):**
`HasNegTriangle A B C` holds iff some entry `(i, k)` satisfies `(A ⋆ B)_{ik} + C_{ki} < 0`. -/
theorem negTriangle_iff_minPlusMM {n : ℕ} (hn : 0 < n) (A B C : Fin n → Fin n → ℤ) :
    HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0 := by
  constructor
  · rintro ⟨i, j, k, hlt⟩
    refine ⟨i, k, ?_⟩
    have hle : minPlusMulInt hn A B i k ≤ A i j + B j k := minPlusMulInt_le hn A B i j k
    omega
  · rintro ⟨i, k, hlt⟩
    have hex : ∃ j : Fin n, minPlusMulInt hn A B i k = A i j + B j k := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      rcases Finset.exists_mem_eq_inf' hne (fun j : Fin n => A i j + B j k) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    rcases hex with ⟨j, hj⟩
    exact ⟨i, j, k, by omega⟩

theorem minPlusMM_subcubic_implies_negTriangle_subcubic
    {T_MM T_NT : ℕ → ℝ} {C c₀ ε : ℝ}
    (_hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hε1 : ε ≤ 1)
    (hMM : ∀ n : ℕ, 1 ≤ n → T_MM n ≤ C * (n : ℝ) ^ (3 - ε))
    (hRed : ∀ n : ℕ, 1 ≤ n → T_NT n ≤ T_MM n + c₀ * (n : ℝ) ^ 2) :
    ∀ n : ℕ, 1 ≤ n → T_NT n ≤ (C + c₀) * (n : ℝ) ^ (3 - ε) := by
  intro n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 - ε) := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  calc T_NT n ≤ T_MM n + c₀ * (n : ℝ) ^ 2 := hRed n hn
    _ ≤ C * (n : ℝ) ^ (3 - ε) + c₀ * (n : ℝ) ^ (3 - ε) := by nlinarith [hMM n hn]
    _ = (C + c₀) * (n : ℝ) ^ (3 - ε) := by ring

/-- **VWW10 Hard Direction (`MinPlusMM ≤_3 NegativeTriangle`) — Step 1: Block-Partition & Midpoint Test.**
Given block-indexed `b·s × b·s` matrices `A, B, T` over `Fin b × Fin s`, the `s × s` negative-triangle
instance `(A^{(p,ℓ)}, B^{(ℓ,q)}, -(T^{(p,q)})^T)` has a negative triangle iff some cell `(u, w)` in
block `(p, q)` has a witness `v` in block `ℓ` with `A_{(p,u),(ℓ,v)} + B_{(ℓ,v),(q,w)} < T_{(p,u),(q,w)}`. -/
def vwwBlockA {b s : ℕ} (A : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ : Fin b) :
    Fin s → Fin s → ℤ :=
  fun u v => A (p, u) (ℓ, v)

def vwwBlockB {b s : ℕ} (B : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (ℓ q : Fin b) :
    Fin s → Fin s → ℤ :=
  fun v w => B (ℓ, v) (q, w)

def vwwBlockNegT {b s : ℕ} (T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p q : Fin b) :
    Fin s → Fin s → ℤ :=
  fun w u => - T (p, u) (q, w)

theorem vww10_block_negTriangle_iff {b s : ℕ}
    (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b) :
    HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
      ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w) := by
  unfold HasNegTriangle vwwBlockA vwwBlockB vwwBlockNegT
  constructor <;> (rintro ⟨u, v, w, h⟩; exact ⟨u, v, w, by omega⟩)

/-- **VWW10 Step 2: Exact Witness-Peeling Mask.**
When output cell `(u₀, w₀)` is discovered to satisfy `(A ⋆ B)_{(p,u₀),(q,w₀)} < T_{(p,u₀),(q,w₀)}`,
raising `C_{w₀, u₀}` to a sentinel `M_mask ≥ 2 * M + 1` (for `|A|, |B| ≤ M`) eliminates EVERY
negative triangle with endpoints `(u₀, w₀)` while leaving ALL other cells `(u, w) ≠ (u₀, w₀)`
completely untouched! -/
def vwwMaskCell {s : ℕ} (C : Fin s → Fin s → ℤ) (u₀ w₀ : Fin s) (M_mask : ℤ) :
    Fin s → Fin s → ℤ :=
  fun w u => if w = w₀ ∧ u = u₀ then M_mask else C w u

theorem vww10_mask_peels_witness {s : ℕ} (A B C : Fin s → Fin s → ℤ)
    {M : ℤ} (hA : ∀ i j, -M ≤ A i j) (hB : ∀ j k, -M ≤ B j k)
    (u₀ w₀ : Fin s) :
    ∀ u v w : Fin s,
      (A u v + B v w + vwwMaskCell C u₀ w₀ (2 * M + 1) w u < 0) ↔
      ((u, w) ≠ (u₀, w₀) ∧ A u v + B v w + C w u < 0) := by
  intro u v w
  unfold vwwMaskCell
  by_cases h : w = w₀ ∧ u = u₀
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    have h1 := hA u v
    have h2 := hB v w
    omega
  · have hpair : (u, w) ≠ (u₀, w₀) := fun heq => h ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
    simp only [h, ↓reduceIte]
    exact ⟨fun hlt => ⟨hpair, hlt⟩, fun ⟨_, hlt⟩ => hlt⟩

/-- **Exact Binary-Search Interval-Halving Step:**
One binary-search step on `[L, U]` (`L ≤ val ≤ U`) compares the supplied integer `val` directly
against midpoint `vwwMid L U = L + (U - L + 1) / 2`, preserving `L' ≤ val ≤ U'` and halving width
`2 * (U' - L') ≤ U - L`. -/
def vwwMid (L U : ℤ) : ℤ := L + (U - L + 1) / 2

def vwwStepL (val L U : ℤ) : ℤ := if val < vwwMid L U then L else vwwMid L U
def vwwStepU (val L U : ℤ) : ℤ := if val < vwwMid L U then vwwMid L U - 1 else U

theorem vww10_binary_search_round_correct (val L U : ℤ)
    (hL : L ≤ val) (hU : val ≤ U) :
    vwwStepL val L U ≤ val ∧ val ≤ vwwStepU val L U ∧
    2 * (vwwStepU val L U - vwwStepL val L U) ≤ U - L := by
  unfold vwwStepL vwwStepU vwwMid
  split_ifs with h <;> omega

/-- Iterate `R` rounds of exact binary search on `[L₀, U₀]`. -/
def vwwIter (val : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | R + 1, p => vwwIter val R (vwwStepL val p.1 p.2, vwwStepU val p.1 p.2)

theorem vww10_binary_search_width_bound (val : ℤ) :
    ∀ (R : ℕ) (L U : ℤ), L ≤ val → val ≤ U →
      (vwwIter val R (L, U)).1 ≤ val ∧
      val ≤ (vwwIter val R (L, U)).2 ∧
      (2 : ℤ) ^ R * ((vwwIter val R (L, U)).2 - (vwwIter val R (L, U)).1) ≤ U - L := by
  intro R
  induction R with
  | zero =>
    intro L U hL hU
    simp [vwwIter, hL, hU]
  | succ R ih =>
    intro L U hL hU
    rcases vww10_binary_search_round_correct val L U hL hU with ⟨hL1, hU1, hw1⟩
    rcases ih (vwwStepL val L U) (vwwStepU val L U) hL1 hU1 with ⟨hL2, hU2, hw2⟩
    refine ⟨hL2, hU2, ?_⟩
    simp only [vwwIter]
    calc (2 : ℤ) ^ (R + 1) * ((vwwIter val R (vwwStepL val L U, vwwStepU val L U)).2 -
          (vwwIter val R (vwwStepL val L U, vwwStepU val L U)).1)
        = 2 * ((2 : ℤ) ^ R * ((vwwIter val R (vwwStepL val L U, vwwStepU val L U)).2 -
          (vwwIter val R (vwwStepL val L U, vwwStepU val L U)).1)) := by rw [pow_succ']; ring
      _ ≤ 2 * (vwwStepU val L U - vwwStepL val L U) := by linarith
      _ ≤ U - L := hw1

/-- **Exact Convergence Theorem:** for bounded integer entries `|A_{ij}|, |B_{jk}| ≤ M`
(`-2M ≤ (A ⋆ B)_{ik} ≤ 2M`) and `R` rounds with `4 * M < 2^R`, both interval endpoints of
`vwwIter val R (-2 * M, 2 * M)` converge to the supplied value `val := minPlusMulInt hn A B i k`. -/
theorem vww10_binary_search_exact_convergence {n : ℕ} (hn : 0 < n)
    (A B : Fin n → Fin n → ℤ) {M : ℤ} (_hM : 0 ≤ M)
    (hA : ∀ i j, -M ≤ A i j ∧ A i j ≤ M)
    (hB : ∀ j k, -M ≤ B j k ∧ B j k ≤ M)
    {R : ℕ} (hR : 4 * M < (2 : ℤ) ^ R) (i k : Fin n) :
    let val := minPlusMulInt hn A B i k
    (vwwIter val R (-2 * M, 2 * M)).1 = val ∧ (vwwIter val R (-2 * M, 2 * M)).2 = val := by
  intro val
  have hL : -2 * M ≤ val := by
    rw [le_minPlusMulInt_iff]
    intro j; have := (hA i j).1; have := (hB j k).1; omega
  have hU : val ≤ 2 * M := by
    let j₀ : Fin n := ⟨0, hn⟩
    have h1 := minPlusMulInt_le hn A B i j₀ k
    have := (hA i j₀).2; have := (hB j₀ k).2; omega
  rcases vww10_binary_search_width_bound val R (-2 * M) (2 * M) hL hU with ⟨hL', hU', hw⟩
  have hdiff0 : (vwwIter val R (-2 * M, 2 * M)).2 - (vwwIter val R (-2 * M, 2 * M)).1 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (vwwIter val R (-2 * M, 2 * M)).2 - (vwwIter val R (-2 * M, 2 * M)).1 := by omega
    have hmul : (2 : ℤ) ^ R * 1 ≤ (2 : ℤ) ^ R *
        ((vwwIter val R (-2 * M, 2 * M)).2 - (vwwIter val R (-2 * M, 2 * M)).1) :=
      mul_le_mul_of_nonneg_left hge1 (by positivity)
    omega
  omega

/-- **VWW10 Step 4: Exact 8-Octant Witness Self-Reduction Recurrence.**
Given a `NegativeTriangle` decision bound `T_dec(m) ≤ C · m^{3 - δ}` (`0 ≤ δ ≤ 1`),
splitting `(i, j, k)` into `2 × 2 × 2 = 8` octants of size `m/2` solves the recurrence
`T_find(2^{r+1}) ≤ 8 T_dec(2^r) + T_find(2^r) + c₁ (2^{r+1})^2` with the same exponent `3 - δ`. -/
theorem vww10_witness_self_reduction_work
    {T_dec T_find : ℕ → ℝ} {C C₁ c₁ δ : ℝ}
    (_hC : 0 ≤ C) (hc₁ : 0 ≤ c₁) (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hDec : ∀ m : ℕ, 1 ≤ m → T_dec m ≤ C * (m : ℝ) ^ (3 - δ))
    (hBase : T_find 1 ≤ C₁)
    (hRec : ∀ r : ℕ, T_find (2 ^ (r + 1)) ≤
      8 * T_dec (2 ^ r) + T_find (2 ^ r) + c₁ * ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2) :
    let K := max C₁ ((8 * C + 4 * c₁) / ((2 : ℝ) ^ (3 - δ) - 1))
    ∀ r : ℕ, T_find (2 ^ r) ≤ K * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by
  intro K r
  have h2α_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 - δ) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 - δ) - 1 := by linarith
  have hK_mul : 8 * C + 4 * c₁ ≤ K * ((2 : ℝ) ^ (3 - δ) - 1) :=
    (div_le_iff₀ hden_pos).mp (le_max_right _ _)
  induction r with
  | zero =>
    have hK1 : C₁ ≤ K := le_max_left _ _
    simpa using le_trans hBase hK1
  | succ r ih =>
    have hpow_pos : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by positivity
    have h2r_ge1 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow_step : ((2 ^ (r + 1) : ℕ) : ℝ) ^ (3 - δ) =
        (2 : ℝ) ^ (3 - δ) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    have hsq_le : ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by
      have h1 : ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [show ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) = ((2 ^ r : ℕ) : ℝ) ^ 2 by norm_cast]
        push_cast; ring
      have h2 : ((2 ^ r : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) :=
        Real.rpow_le_rpow_of_exponent_le h2r_ge1 (by linarith)
      linarith
    have hdec_r := hDec (2 ^ r) Nat.one_le_two_pow
    calc T_find (2 ^ (r + 1))
        ≤ 8 * T_dec (2 ^ r) + T_find (2 ^ r) + c₁ * ((2 ^ (r + 1) : ℕ) : ℝ) ^ 2 := hRec r
      _ ≤ 8 * (C * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ)) + K * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) +
          c₁ * (4 * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ)) := by
            have := mul_le_mul_of_nonneg_left hsq_le hc₁
            linarith
      _ = (K + (8 * C + 4 * c₁)) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) := by ring
      _ ≤ (K + K * ((2 : ℝ) ^ (3 - δ) - 1)) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ) :=
            mul_le_mul_of_nonneg_right (by linarith) hpow_pos
      _ = K * ((2 : ℝ) ^ (3 - δ) * ((2 ^ r : ℕ) : ℝ) ^ (3 - δ)) := by ring
      _ = K * ((2 ^ (r + 1) : ℕ) : ℝ) ^ (3 - δ) := by rw [← hpow_step]

/-- **Algebraic Exponent-Transfer Inequality (`negTriangle_subcubic_implies_minPlusMM_subcubic`):**
For real parameters `n ≥ 1`, `s > 0`, `R ≥ 0`, `K ≥ 0`, `0 < δ < 3`, `0 ≤ c_b`, `0 < c_s`,
`b^3 ≤ c_b n^2`, and `s ≤ c_s n^{1/3}`, proves the algebraic bound
`R * ((b^3 + n^2) * (K * s^{3 - δ})) ≤ (K * (c_b + 1) * c_s^{3 - δ}) * R * n^{3 - δ/3}`
(leaving the round-count factor `R` explicit; any `R = O(n^{δ/3 - η})` for fixed `η > 0`,
in particular `R = n^{o(1)}`, suffices for truly subcubic total work). -/
theorem negTriangle_subcubic_implies_minPlusMM_subcubic
    {n s b R : ℝ} {K δ c_b c_s : ℝ}
    (hn : 1 ≤ n) (hs : 0 < s) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (_hδ0 : 0 < δ) (hδ3 : δ < 3) (hcb : 0 ≤ c_b) (hcs : 0 < c_s)
    (hb_cube : b ^ 3 ≤ c_b * n ^ 2)
    (hs_ub : s ≤ c_s * n ^ ((1 : ℝ) / 3)) :
    R * ((b ^ 3 + n ^ 2) * (K * s ^ (3 - δ))) ≤
      (K * (c_b + 1) * c_s ^ (3 - δ)) * R * n ^ (3 - δ / 3) := by
  have h3δ_pos : (0 : ℝ) < 3 - δ := by linarith
  have hs_pow : s ^ (3 - δ) ≤ c_s ^ (3 - δ) * n ^ (1 - δ / 3) := by
    calc s ^ (3 - δ)
        ≤ (c_s * n ^ ((1 : ℝ) / 3)) ^ (3 - δ) :=
          Real.rpow_le_rpow (le_of_lt hs) hs_ub (le_of_lt h3δ_pos)
      _ = c_s ^ (3 - δ) * (n ^ ((1 : ℝ) / 3)) ^ (3 - δ) :=
          Real.mul_rpow (le_of_lt hcs) (by positivity)
      _ = c_s ^ (3 - δ) * n ^ (((1 : ℝ) / 3) * (3 - δ)) := by
          rw [← Real.rpow_mul (by linarith)]
      _ = c_s ^ (3 - δ) * n ^ (1 - δ / 3) := by ring_nf
  have hmul_pow : n ^ 2 * n ^ (1 - δ / 3) = n ^ (3 - δ / 3) := by
    rw [show n ^ 2 = n ^ (2 : ℝ) by norm_cast, ← Real.rpow_add (by linarith)]
    ring_nf
  have hterm : (b ^ 3 + n ^ 2) * (K * s ^ (3 - δ)) ≤
      (K * (c_b + 1) * c_s ^ (3 - δ)) * n ^ (3 - δ / 3) := by
    have h1 : b ^ 3 + n ^ 2 ≤ (c_b + 1) * n ^ 2 := by linarith
    have h2 : K * s ^ (3 - δ) ≤ K * (c_s ^ (3 - δ) * n ^ (1 - δ / 3)) :=
      mul_le_mul_of_nonneg_left hs_pow hK
    have h3 : (b ^ 3 + n ^ 2) * (K * s ^ (3 - δ)) ≤
        ((c_b + 1) * n ^ 2) * (K * (c_s ^ (3 - δ) * n ^ (1 - δ / 3))) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (b ^ 3 + n ^ 2) * (K * s ^ (3 - δ))
        ≤ ((c_b + 1) * n ^ 2) * (K * (c_s ^ (3 - δ) * n ^ (1 - δ / 3))) := h3
      _ = (K * (c_b + 1) * c_s ^ (3 - δ)) * (n ^ 2 * n ^ (1 - δ / 3)) := by ring
      _ = (K * (c_b + 1) * c_s ^ (3 - δ)) * n ^ (3 - δ / 3) := by rw [hmul_pow]
  calc R * ((b ^ 3 + n ^ 2) * (K * s ^ (3 - δ)))
      ≤ R * ((K * (c_b + 1) * c_s ^ (3 - δ)) * n ^ (3 - δ / 3)) :=
        mul_le_mul_of_nonneg_left hterm hR
    _ = (K * (c_b + 1) * c_s ^ (3 - δ)) * R * n ^ (3 - δ / 3) := by ring

/-- **Unified VWW10 Algebraic Reduction Web (`APSP ↔ MinPlusMM ↔ NegativeTriangle`):**
bundles three exact identities over `WithTop ℤ` (`MinPlusMM → APSP` tripartite, `APSP → MinPlusMM`
repeated squaring, and `2×2` block-Schur `blockAPSP`) and two exact equivalences over `ℤ`
(`HasNegTriangle ↔ minPlusMulInt` and the VWW10 block threshold equivalence). -/
theorem apsp_minPlusMM_negTriangle_subcubic_web :
    (∀ (n : ℕ) (A B : TropMat (Fin n) (Fin n)) (i k : Fin n),
      NoNegCycle (tripartiteWeight A B) ∧
      apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k) ∧
    (∀ (n r : ℕ) (W : TropMat (Fin n) (Fin n)),
      NoNegCycle W → n - 1 ≤ 2 ^ r → tropicalSqPow (tropLoop W) r = apspDist W) ∧
    (∀ (m k : ℕ) (W : TropMat (Fin m ⊕ Fin k) (Fin m ⊕ Fin k)),
      NoNegCycle W → blockAPSP W = apspDist W) ∧
    (∀ (n : ℕ) (hn : 0 < n) (A B C : Fin n → Fin n → ℤ),
      HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0) ∧
    (∀ (b s : ℕ) (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b),
      HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
        ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A B i k
    exact ⟨tripartiteWeight_noNegCycle A B, minPlusMM_from_apsp_tripartite A B i k⟩
  · intro n r W hNNC hr
    exact apsp_from_minPlusMM_repeated_squaring W hNNC (by simpa using hr)
  · intro m k W hNNC
    exact block_apsp_exact_identity W hNNC
  · intro n hn A B C
    exact negTriangle_iff_minPlusMM hn A B C
  · intro b s A B T p ℓ q
    exact vww10_block_negTriangle_iff A B T p ℓ q

end Section2ApspSubcubicEquivalenceWeb

end ApspSethTropical
