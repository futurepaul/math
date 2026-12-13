module

public import ApspSethTropical.ApspReductions

@[expose] public section

namespace ApspSethTropical

open scoped BigOperators Classical

/-! ## Section 3 — Williams (2005) `SETH → OV` & Roditty–Vassilevska Williams (STOC 2013) `OV → Unweighted Graph Diameter (2 vs 3)` -/

section Section3SethOvAndDiameter

/-! ### Section 3A — Williams (2005) Exact Split-and-List `SETH → OV` Equivalence & Exponent Transfer -/

/-- A Boolean literal over `n` variables: `(i, true)` represents `x_i`, `(i, false)` represents `¬x_i`. -/
abbrev Literal (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive clause is a finite set of literals. -/
abbrev Clause (n : ℕ) : Type := Finset (Literal n)

/-- A CNF formula on `n` variables and `m` clauses. -/
abbrev CNF (n m : ℕ) : Type := Fin m → Clause n

/-- Truth value of a literal under assignment `α : Fin n → Bool`. -/
def evalLit {n : ℕ} (α : Fin n → Bool) (l : Literal n) : Bool :=
  (α l.1 == l.2)

/-- A clause is satisfied iff at least one of its literals evaluates to `true`. -/
def evalClause {n : ℕ} (C : Clause n) (α : Fin n → Bool) : Prop :=
  ∃ l ∈ C, evalLit α l = true

/-- A CNF formula is satisfied by `α` iff every clause is satisfied. -/
def evalCNF {n m : ℕ} (Φ : CNF n m) (α : Fin n → Bool) : Prop :=
  ∀ c : Fin m, evalClause (Φ c) α

/-- A CNF formula is satisfiable. -/
def IsSatisfiable {n m : ℕ} (Φ : CNF n m) : Prop :=
  ∃ α : Fin n → Bool, evalCNF Φ α

/-- **Orthogonal Vectors (OV) predicate** on two families `U : ι₁ → Fin m → Bool`,
`V : ι₂ → Fin m → Bool`: there exists a pair `(a, b)` with no common `true` coordinate. -/
def HasOrthogonalPair {ι₁ ι₂ : Type*} {m : ℕ}
    (U : ι₁ → Fin m → Bool) (V : ι₂ → Fin m → Bool) : Prop :=
  ∃ (a : ι₁) (b : ι₂), ∀ c : Fin m, (U a c && V b c) = false

/-- Combine a left assignment `α : Fin n₁ → Bool` and right assignment `β : Fin n₂ → Bool`
into a joint assignment on `Fin (n₁ + n₂)`. -/
def combineAssign {n₁ n₂ : ℕ} (α : Fin n₁ → Bool) (β : Fin n₂ → Bool) : Fin (n₁ + n₂) → Bool :=
  fun i => if h : i.val < n₁ then α ⟨i.val, h⟩ else β ⟨i.val - n₁, by omega⟩

lemma combineAssign_decomp {n₁ n₂ : ℕ} (γ : Fin (n₁ + n₂) → Bool) :
    combineAssign (fun i : Fin n₁ => γ ⟨i.val, by omega⟩)
                  (fun j : Fin n₂ => γ ⟨n₁ + j.val, by omega⟩) = γ := by
  funext i
  unfold combineAssign
  split_ifs with h
  · rfl
  · refine congrArg γ (Fin.ext ?_)
    simp only
    omega

/-- Does left half-assignment `α` alone satisfy clause `C`? -/
def leftSat {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂)) (α : Fin n₁ → Bool) : Prop :=
  ∃ l ∈ C, ∃ h : l.1.val < n₁, (α ⟨l.1.val, h⟩ == l.2) = true

/-- Does right half-assignment `β` alone satisfy clause `C`? -/
def rightSat {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂)) (β : Fin n₂ → Bool) : Prop :=
  ∃ l ∈ C, ∃ h : ¬(l.1.val < n₁),
    (β ⟨l.1.val - n₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_gt h) l.1.isLt⟩ == l.2) = true

lemma evalClause_combineAssign_iff {n₁ n₂ : ℕ} (C : Clause (n₁ + n₂))
    (α : Fin n₁ → Bool) (β : Fin n₂ → Bool) :
    evalClause C (combineAssign α β) ↔ leftSat C α ∨ rightSat C β := by
  unfold evalClause leftSat rightSat evalLit combineAssign
  constructor
  · rintro ⟨l, hlC, hev⟩
    by_cases hlt : l.1.val < n₁
    · left
      refine ⟨l, hlC, hlt, ?_⟩
      simpa [hlt] using hev
    · right
      refine ⟨l, hlC, hlt, ?_⟩
      simpa [hlt] using hev
  · rintro (⟨l, hlC, hlt, hev⟩ | ⟨l, hlC, hlt, hev⟩)
    · exact ⟨l, hlC, by simpa [hlt] using hev⟩
    · exact ⟨l, hlC, by simpa [hlt] using hev⟩

/-- Williams (2005) split-and-list OV vector maps: bit `c` is `true` iff the half-assignment
FAILS to satisfy clause `c`. Thus `(α, β)` satisfies clause `c` iff NOT BOTH bits are `true`,
i.e., `(U α c && V β c) = false`! -/
noncomputable def leftOVVec {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    (Fin n₁ → Bool) → Fin m → Bool :=
  fun α c => !decide (leftSat (Φ c) α)

noncomputable def rightOVVec {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    (Fin n₂ → Bool) → Fin m → Bool :=
  fun β c => !decide (rightSat (Φ c) β)

/-- **Williams (2005) Exact Split-and-List `SETH → OV` Equivalence:**
`Φ` on `n₁ + n₂` variables and `m` clauses is satisfiable iff the `2^{n₁}` left vectors and
`2^{n₂}` right vectors contain an orthogonal pair! -/
theorem seth_to_ov_exact_equivalence {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    IsSatisfiable Φ ↔ HasOrthogonalPair (leftOVVec Φ) (rightOVVec Φ) := by
  constructor
  · rintro ⟨γ, hγ⟩
    let α : Fin n₁ → Bool := fun i => γ ⟨i.val, by omega⟩
    let β : Fin n₂ → Bool := fun j => γ ⟨n₁ + j.val, by omega⟩
    refine ⟨α, β, fun c => ?_⟩
    have hc : evalClause (Φ c) (combineAssign α β) := by
      rw [combineAssign_decomp γ]; exact hγ c
    rw [evalClause_combineAssign_iff] at hc
    unfold leftOVVec rightOVVec
    rcases hc with hl | hr
    · simp [hl]
    · simp [hr]
  · rintro ⟨α, β, horth⟩
    refine ⟨combineAssign α β, fun c => ?_⟩
    rw [evalClause_combineAssign_iff]
    have hc := horth c
    unfold leftOVVec rightOVVec at hc
    by_contra hneither
    push Not at hneither
    simp [hneither.1, hneither.2] at hc

/-- Canonical equal-size `N = 2^{n₂}` indexing of the split-and-list OV instance when `n₁ ≤ n₂`
(e.g., `n₁ = n / 2`, `n₂ = n - n / 2`), padding the left table by duplicating its `0`-th vector
so BOTH `U` and `V` have exact type `Fin (2 ^ n₂) → Fin m → Bool`. -/
noncomputable def assignEquivFin (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Fintype.equivFin (Fin k → Bool)).trans
    (finCongr (by simp [Fintype.card_pi, Fintype.card_bool]))

noncomputable def padIndex {n₁ n₂ : ℕ} (_h : n₁ ≤ n₂) (i : Fin (2 ^ n₂)) : Fin (2 ^ n₁) :=
  if hi : i.val < 2 ^ n₁ then ⟨i.val, hi⟩ else ⟨0, Nat.two_pow_pos n₁⟩

lemma padIndex_surjective {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Function.Surjective (padIndex h) := by
  intro a
  have hpow : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by omega) h
  refine ⟨⟨a.val, lt_of_lt_of_le a.isLt hpow⟩, ?_⟩
  unfold padIndex
  simp [a.isLt]

noncomputable def sethToOV_U {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    Fin (2 ^ n₂) → Fin m → Bool :=
  fun i c => leftOVVec Φ ((assignEquivFin n₁).symm (padIndex h i)) c

noncomputable def sethToOV_V {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    Fin (2 ^ n₂) → Fin m → Bool :=
  fun j c => rightOVVec Φ ((assignEquivFin n₂).symm j) c

/-- **Equal-Size `N = 2^{n₂}` Split-and-List `SETH → OV` Equivalence:**
directly feeds `Fin N → Fin m → Bool` into the `OV → Diameter(2 vs 3)` reduction with ZERO padding
artifacts! -/
theorem seth_to_ov_balanced_exact {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    IsSatisfiable Φ ↔ HasOrthogonalPair (sethToOV_U h Φ) (sethToOV_V Φ) := by
  rw [seth_to_ov_exact_equivalence]
  constructor
  · rintro ⟨α, β, horth⟩
    rcases padIndex_surjective h (assignEquivFin n₁ α) with ⟨i, hi⟩
    refine ⟨i, assignEquivFin n₂ β, fun c => ?_⟩
    unfold sethToOV_U sethToOV_V
    rw [hi, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact horth c
  · rintro ⟨i, j, horth⟩
    exact ⟨(assignEquivFin n₁).symm (padIndex h i), (assignEquivFin n₂).symm j, horth⟩

/-- **Conditional Williams (2005) `OV` → `SETH` Complexity Transfer:**
assuming the reduction-cost inequality `hRed` (`T_SAT n m ≤ T_OV (2 ^ (n - n / 2)) m`), an
`O(N^{2 - ε} · m^d)` upper bound on `T_OV` (`0 < ε ≤ 1`) immediately yields an
`O(2^{(1 - ε/2) n} · m^d)` upper bound on `T_SAT`! -/
theorem ov_subquadratic_refutes_seth
    {T_OV T_SAT : ℕ → ℕ → ℝ} {C ε d : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOV : ∀ (N m : ℕ), 1 ≤ N → 1 ≤ m →
      T_OV N m ≤ C * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ d)
    (hRed : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ T_OV (2 ^ (n - n / 2)) m) :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ (2 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ d := by
  intro n m hn hm
  let n₂ : ℕ := n - n / 2
  have h2n2 : 2 * n₂ ≤ n + 1 := by omega
  have hN_ge1 : 1 ≤ 2 ^ n₂ := Nat.one_le_two_pow
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
  have hexp_le : (n₂ : ℝ) * (2 - ε) ≤ (1 - ε / 2) * (n : ℝ) + 1 := by
    have h2n2R : 2 * (n₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2n2
    nlinarith
  have hpow_eq : ((2 ^ n₂ : ℕ) : ℝ) ^ (2 - ε) = (2 : ℝ) ^ ((n₂ : ℝ) * (2 - ε)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n₂,
        ← Real.rpow_mul (by norm_num)]
  have hpow_le : ((2 ^ n₂ : ℕ) : ℝ) ^ (2 - ε) ≤ 2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by
    rw [hpow_eq]
    calc (2 : ℝ) ^ ((n₂ : ℝ) * (2 - ε))
        ≤ (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by norm_num; ring
  calc T_SAT n m
      ≤ T_OV (2 ^ n₂) m := hRed n m hn hm
    _ ≤ C * ((2 ^ n₂ : ℕ) : ℝ) ^ (2 - ε) * (m : ℝ) ^ d := hOV (2 ^ n₂) m hN_ge1 hm
    _ ≤ C * (2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ))) * (m : ℝ) ^ d := by
          have h1 := mul_le_mul_of_nonneg_left hpow_le hC
          exact mul_le_mul_of_nonneg_right h1 hm_nonneg
    _ = (2 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ d := by ring

/-! ### Section 3B — Roditty–Vassilevska Williams (STOC 2013) `OV ↔ Unweighted Graph Diameter (2 vs 3)` -/

/-- Vertices of the Roditty–Vassilevska Williams (STOC 2013) `2N + m + 2` diameter-gadget graph:
`vA a` (left vectors), `vB b` (right vectors), `vC c` (coordinate vertices), plus two universal
side hubs `hubA` (adjacent to `vA`, `vC`, `hubB`) and `hubB` (adjacent to `vB`, `vC`, `hubA`). -/
inductive OVVert (N m : ℕ) : Type
  | vA : Fin N → OVVert N m
  | vB : Fin N → OVVert N m
  | vC : Fin m → OVVert N m
  | hubA : OVVert N m
  | hubB : OVVert N m
  deriving DecidableEq

/-- Explicit bijection `OVVert N m ≃ Fin N ⊕ Fin N ⊕ Fin m ⊕ Bool`. -/
def ovVertEquiv (N m : ℕ) : OVVert N m ≃ Fin N ⊕ Fin N ⊕ Fin m ⊕ Bool where
  toFun
    | .vA a => Sum.inl a
    | .vB b => Sum.inr (Sum.inl b)
    | .vC c => Sum.inr (Sum.inr (Sum.inl c))
    | .hubA => Sum.inr (Sum.inr (Sum.inr false))
    | .hubB => Sum.inr (Sum.inr (Sum.inr true))
  invFun
    | Sum.inl a => .vA a
    | Sum.inr (Sum.inl b) => .vB b
    | Sum.inr (Sum.inr (Sum.inl c)) => .vC c
    | Sum.inr (Sum.inr (Sum.inr false)) => .hubA
    | Sum.inr (Sum.inr (Sum.inr true)) => .hubB
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | b | c | d
    · rfl
    · rfl
    · rfl
    · cases d <;> rfl

instance (N m : ℕ) : Fintype (OVVert N m) :=
  Fintype.ofEquiv _ (ovVertEquiv N m).symm

instance (N m : ℕ) : Nonempty (OVVert N m) := ⟨.hubA⟩

/-- Exact vertex count `|V(ovGraph)| = 2 N + m + 2`. -/
theorem ovVert_card (N m : ℕ) : Fintype.card (OVVert N m) = 2 * N + m + 2 := by
  rw [Fintype.card_congr (ovVertEquiv N m)]
  simp [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Undirected adjacency relation of the Roditty–Vassilevska Williams `OV → Diameter(2 vs 3)` graph. -/
def ovAdj {N m : ℕ} (U V : Fin N → Fin m → Bool) : OVVert N m → OVVert N m → Prop
  | .hubA, .vA _ | .vA _, .hubA => True
  | .hubA, .vC _ | .vC _, .hubA => True
  | .hubA, .hubB | .hubB, .hubA => True
  | .hubB, .vB _ | .vB _, .hubB => True
  | .hubB, .vC _ | .vC _, .hubB => True
  | .vA a, .vC c | .vC c, .vA a => U a c = true
  | .vB b, .vC c | .vC c, .vB b => V b c = true
  | _, _ => False

/-- Adapted Roditty–Vassilevska Williams unweighted `SimpleGraph` on `2N + m + 2` vertices
(omitting edges between distinct coordinate vertices `vC c`, unlike Theorem 9's clique on `vC` and hubs). -/
def ovGraph {N m : ℕ} (U V : Fin N → Fin m → Bool) : SimpleGraph (OVVert N m) where
  Adj := ovAdj U V
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- Exact edge-count bound: `ovGraph U V` has at most `2 N m + 2 N + 2 m + 1` undirected edges! -/
theorem ovGraph_edgeFinset_card_le {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    (ovGraph U V).edgeFinset.card ≤ 2 * N * m + 2 * N + 2 * m + 1 := by
  let S₁ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun a : Fin N => s(.hubA, .vA a))
  let S₂ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun b : Fin N => s(.hubB, .vB b))
  let S₃ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun c : Fin m => s(.hubA, .vC c))
  let S₄ : Finset (Sym2 (OVVert N m)) := Finset.univ.image (fun c : Fin m => s(.hubB, .vC c))
  let S₅ : Finset (Sym2 (OVVert N m)) := {s(.hubA, .hubB)}
  let S₆ : Finset (Sym2 (OVVert N m)) :=
    (Finset.univ : Finset (Fin N × Fin m)).image (fun p => s(.vA p.1, .vC p.2))
  let S₇ : Finset (Sym2 (OVVert N m)) :=
    (Finset.univ : Finset (Fin N × Fin m)).image (fun p => s(.vB p.1, .vC p.2))
  let Uall := S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆ ∪ S₇
  have hsub : (ovGraph U V).edgeFinset ⊆ Uall := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : ovAdj U V x y := he
      simp only [Uall, Finset.mem_union]
      cases x <;> cases y <;> simp only [ovAdj] at hadj
      · -- vA a, vC c
        left; right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, rfl⟩
      · -- vA a, hubA
        left; left; left; left; left; left
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vB b, vC c
        right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, rfl⟩
      · -- vB b, hubB
        left; left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, vA a
        left; right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, vB b
        right
        exact Finset.mem_image.mpr ⟨(‹_›, ‹_›), Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, hubA
        left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- vC c, hubB
        left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, Sym2.eq_swap⟩
      · -- hubA, vA a
        left; left; left; left; left; left
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubA, vC c
        left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubA, hubB
        left; left; right
        exact Finset.mem_singleton_self _
      · -- hubB, vB b
        left; left; left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubB, vC c
        left; left; left; right
        exact Finset.mem_image.mpr ⟨‹_›, Finset.mem_univ _, rfl⟩
      · -- hubB, hubA
        left; left; right
        exact Finset.mem_singleton.mpr Sym2.eq_swap
  have h1 : S₁.card ≤ N := (Finset.card_image_le).trans (by simp)
  have h2 : S₂.card ≤ N := (Finset.card_image_le).trans (by simp)
  have h3 : S₃.card ≤ m := (Finset.card_image_le).trans (by simp)
  have h4 : S₄.card ≤ m := (Finset.card_image_le).trans (by simp)
  have h5 : S₅.card ≤ 1 := by simp [S₅]
  have h6 : S₆.card ≤ N * m := (Finset.card_image_le).trans (by simp)
  have h7 : S₇.card ≤ N * m := (Finset.card_image_le).trans (by simp)
  have hu : Uall.card ≤ S₁.card + S₂.card + S₃.card + S₄.card + S₅.card + S₆.card + S₇.card := by
    have a1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆) S₇
    have a2 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅) S₆
    have a3 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅
    have a4 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have a5 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have a6 := Finset.card_union_le S₁ S₂
    dsimp only [Uall]
    omega
  have hle := Finset.card_le_card hsub
  have h2Nm : 2 * N * m = N * m + N * m := by ring
  omega

lemma ovGraph_edist_le_one {N m : ℕ} {U V : Fin N → Fin m → Bool} {x y : OVVert N m}
    (h : (ovGraph U V).Adj x y) : (ovGraph U V).edist x y ≤ 1 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h .nil)

lemma ovGraph_edist_le_two {N m : ℕ} {U V : Fin N → Fin m → Bool} {x z y : OVVert N m}
    (h₁ : (ovGraph U V).Adj x z) (h₂ : (ovGraph U V).Adj z y) :
    (ovGraph U V).edist x y ≤ 2 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ .nil))

lemma ovGraph_edist_le_three_walk {N m : ℕ} {U V : Fin N → Fin m → Bool} {x z₁ z₂ y : OVVert N m}
    (h₁ : (ovGraph U V).Adj x z₁) (h₂ : (ovGraph U V).Adj z₁ z₂) (h₃ : (ovGraph U V).Adj z₂ y) :
    (ovGraph U V).edist x y ≤ 3 :=
  SimpleGraph.edist_le
    (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ .nil)))

/-- **Every pair of vertices in `ovGraph U V` has distance at most `3`** (and `≤ 2` unless one
endpoint is in `A` and the other is in `B`). -/
theorem ovGraph_edist_le_three {N m : ℕ} (U V : Fin N → Fin m → Bool) (x y : OVVert N m) :
    (ovGraph U V).edist x y ≤ 3 := by
  cases x with
  | vA a =>
    cases y with
    | vA a' => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | vB b => exact ovGraph_edist_le_three_walk (z₁ := .hubA) (z₂ := .hubB) trivial trivial trivial
    | vC c => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
  | vB b =>
    cases y with
    | vA a => exact ovGraph_edist_le_three_walk (z₁ := .hubB) (z₂ := .hubA) trivial trivial trivial
    | vB b' => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | vC c =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | vB b => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | vC c' => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubA =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vB b => exact le_trans (ovGraph_edist_le_two (z := .hubB) trivial trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => simp
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubB =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_two (z := .hubA) trivial trivial) (by decide)
    | vB b => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => simp

lemma ovGraph_ediam_le_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    (ovGraph U V).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (ovGraph_edist_le_three U V)

lemma ovGraph_non_AB_edist_le_two {N m : ℕ} (U V : Fin N → Fin m → Bool) (x y : OVVert N m)
    (hnotAB : ¬∃ a b, (x = .vA a ∧ y = .vB b) ∨ (x = .vB b ∧ y = .vA a)) :
    (ovGraph U V).edist x y ≤ 2 := by
  cases x with
  | vA a =>
    cases y with
    | vA a' => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | vB b => exact absurd ⟨a, b, Or.inl ⟨rfl, rfl⟩⟩ hnotAB
    | vC c => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
  | vB b =>
    cases y with
    | vA a => exact absurd ⟨a, b, Or.inr ⟨rfl, rfl⟩⟩ hnotAB
    | vB b' => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | vC c => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | hubA => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | vC c =>
    cases y with
    | vA a => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | vB b => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | vC c' => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubA =>
    cases y with
    | vA a => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vB b => exact ovGraph_edist_le_two (z := .hubB) trivial trivial
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => simp
    | hubB => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
  | hubB =>
    cases y with
    | vA a => exact ovGraph_edist_le_two (z := .hubA) trivial trivial
    | vB b => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | vC c => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubA => exact le_trans (ovGraph_edist_le_one trivial) (by decide)
    | hubB => simp

/-- **Exact Length-2 Witness Lemma:** `vA a` and `vB b` are at distance `≤ 2` in `ovGraph U V`
iff vectors `U a` and `V b` share a common `true` coordinate `c`! -/
theorem ovGraph_AB_edist_le_two_iff {N m : ℕ} (U V : Fin N → Fin m → Bool)
    (a b : Fin N) :
    (ovGraph U V).edist (.vA a) (.vB b) ≤ 2 ↔ ∃ c : Fin m, U a c = true ∧ V b c = true := by
  constructor
  · intro hle
    have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) hle
    rcases SimpleGraph.exists_walk_of_edist_ne_top hneTop with ⟨p, hp⟩
    have hplen : p.length ≤ 2 := by
      have : (p.length : ℕ∞) ≤ (2 : ℕ) := by rw [hp]; exact hle
      exact_mod_cast this
    cases p with
    | @cons _ z _ h1 rest =>
      cases rest with
      | nil => exact False.elim h1
      | @cons _ w _ h2 rest2 =>
        cases rest2 with
        | nil =>
          cases z with
          | vA _ => exact False.elim h1
          | vB _ => exact False.elim h1
          | hubA => exact False.elim h2
          | hubB => exact False.elim h1
          | vC c => exact ⟨c, h1, h2⟩
        | cons _ _ =>
          simp [SimpleGraph.Walk.length] at hplen
  · rintro ⟨c, hu, hv⟩
    exact ovGraph_edist_le_two (z := .vC c) hu hv

/-- `edist(vA a, vB b) = 3` iff `U a` and `V b` are orthogonal! -/
lemma ovGraph_AB_edist_eq_three_iff {N m : ℕ} (U V : Fin N → Fin m → Bool)
    (a b : Fin N) :
    (ovGraph U V).edist (.vA a) (.vB b) = 3 ↔ ∀ c : Fin m, (U a c && V b c) = false := by
  have hle3 : (ovGraph U V).edist (.vA a) (.vB b) ≤ 3 := ovGraph_edist_le_three U V (.vA a) (.vB b)
  have hnot2 : (ovGraph U V).edist (.vA a) (.vB b) = 3 ↔ ¬((ovGraph U V).edist (.vA a) (.vB b) ≤ 2) := by
    have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) hle3
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop
    change (ovGraph U V).edist (.vA a) (.vB b) = (k : ℕ∞) at hk
    rw [hk]
    have hk3 : k ≤ 3 := by
      have : (k : ℕ∞) ≤ (3 : ℕ) := by rw [← hk]; exact hle3
      exact_mod_cast this
    constructor
    · intro heq hle2
      have hk_eq : k = 3 := Nat.cast_injective heq
      have hk2 : k ≤ 2 := by exact_mod_cast hle2
      omega
    · intro hnot
      have hk_gt : ¬(k ≤ 2) := fun hk2 => hnot (by exact_mod_cast hk2)
      have hk_eq : k = 3 := by omega
      exact congrArg (Nat.cast (R := ℕ∞)) hk_eq
  rw [hnot2, ovGraph_AB_edist_le_two_iff]
  constructor
  · intro hno c
    cases hu : U a c <;> cases hv : V b c
    · rfl
    · rfl
    · rfl
    · exact False.elim (hno ⟨c, hu, hv⟩)
  · rintro hall ⟨c, hu, hv⟩
    have hc := hall c
    simp [hu, hv] at hc

/-- **Roditty–Vassilevska Williams (STOC 2013) Exact `OV ↔ Diameter(2 vs 3)` Theorem (Extended Diameter):**
`(ovGraph U V).ediam = 3 ↔ HasOrthogonalPair U V`! -/
theorem ov_iff_ediam_eq_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    HasOrthogonalPair U V ↔ (ovGraph U V).ediam = 3 := by
  constructor
  · rintro ⟨a, b, horth⟩
    apply le_antisymm (ovGraph_ediam_le_three U V)
    have h3 : (ovGraph U V).edist (.vA a) (.vB b) = 3 :=
      (ovGraph_AB_edist_eq_three_iff U V a b).mpr horth
    rw [← h3]
    exact SimpleGraph.edist_le_ediam
  · intro hdiam
    by_contra hnoOV
    have hall2 : ∀ x y : OVVert N m, (ovGraph U V).edist x y ≤ 2 := by
      intro x y
      by_cases hAB : ∃ a b, (x = .vA a ∧ y = .vB b) ∨ (x = .vB b ∧ y = .vA a)
      · rcases hAB with ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hnotOrth : ¬∀ c, (U a c && V b c) = false := fun h => hnoOV ⟨a, b, h⟩
          have hne3 : (ovGraph U V).edist (.vA a) (.vB b) ≠ 3 :=
            mt (ovGraph_AB_edist_eq_three_iff U V a b).mp hnotOrth
          by_contra hgt2
          exact hne3 (le_antisymm (ovGraph_edist_le_three U V (.vA a) (.vB b))
            (by
              have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
                ne_top_of_le_ne_top (by decide) (ovGraph_edist_le_three U V (.vA a) (.vB b))
              obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop
              change (ovGraph U V).edist (.vA a) (.vB b) = (k : ℕ∞) at hk
              rw [hk] at hgt2 ⊢
              have : ¬(k ≤ 2) := fun hk2 => hgt2 (by exact_mod_cast hk2)
              have hk3 : 3 ≤ k := by omega
              exact_mod_cast hk3))
        · rw [SimpleGraph.edist_comm]
          have hnotOrth : ¬∀ c, (U a c && V b c) = false := fun h => hnoOV ⟨a, b, h⟩
          have hne3 : (ovGraph U V).edist (.vA a) (.vB b) ≠ 3 :=
            mt (ovGraph_AB_edist_eq_three_iff U V a b).mp hnotOrth
          by_contra hgt2
          exact hne3 (le_antisymm (ovGraph_edist_le_three U V (.vA a) (.vB b))
            (by
              have hneTop : (ovGraph U V).edist (.vA a) (.vB b) ≠ ⊤ :=
                ne_top_of_le_ne_top (by decide) (ovGraph_edist_le_three U V (.vA a) (.vB b))
              obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop
              change (ovGraph U V).edist (.vA a) (.vB b) = (k : ℕ∞) at hk
              rw [hk] at hgt2 ⊢
              have : ¬(k ≤ 2) := fun hk2 => hgt2 (by exact_mod_cast hk2)
              have hk3 : 3 ≤ k := by omega
              exact_mod_cast hk3))
      · exact ovGraph_non_AB_edist_le_two U V x y hAB
    have hle2 : (ovGraph U V).ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hall2
    rw [hdiam] at hle2
    exact absurd hle2 (by decide)

/-- **Roditty–Vassilevska Williams (STOC 2013) Exact `OV ↔ Diameter = 3` Theorem (Natural `SimpleGraph.diam`):**
`(ovGraph U V).diam = 3 ↔ HasOrthogonalPair U V`! -/
theorem ov_iff_diameter_eq_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    HasOrthogonalPair U V ↔ (ovGraph U V).diam = 3 := by
  have hneTop : (ovGraph U V).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) (ovGraph_ediam_le_three U V)
  rw [ov_iff_ediam_eq_three]
  constructor
  · intro h; simp [SimpleGraph.diam, h]
  · intro h
    have hcast : ((ovGraph U V).diam : ℕ∞) = (ovGraph U V).ediam :=
      SimpleGraph.natCast_diam_eq_ediam_iff.mpr hneTop
    rw [← hcast, h]
    rfl

/-- **Exact Diameter-2 Characterization for Non-Orthogonal Instances (`1 ≤ N`):**
whenever `N ≥ 1`, `ovGraph U V` has diameter ALWAYS in `{2, 3}` (`edist(hubA, vB 0) = 2`), so
`¬HasOrthogonalPair U V ↔ (ovGraph U V).diam = 2`! -/
theorem not_ov_iff_diameter_eq_two {N m : ℕ} (hN : 0 < N) (U V : Fin N → Fin m → Bool) :
    ¬HasOrthogonalPair U V ↔ (ovGraph U V).diam = 2 := by
  have hneTop : (ovGraph U V).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) (ovGraph_ediam_le_three U V)
  have hcast : ((ovGraph U V).diam : ℕ∞) = (ovGraph U V).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hneTop
  have hle3 : (ovGraph U V).diam ≤ 3 := by
    have : ((ovGraph U V).diam : ℕ∞) ≤ (3 : ℕ) := by rw [hcast]; exact ovGraph_ediam_le_three U V
    exact_mod_cast this
  have hge2 : 2 ≤ (ovGraph U V).diam := by
    let b₀ : Fin N := ⟨0, hN⟩
    have hnot1 : ¬((ovGraph U V).edist .hubA (.vB b₀) ≤ 1) := by
      intro h1
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq] at h1
      rcases h1 with hadj | heq
      · exact False.elim hadj
      · cases heq
    have hneTop0 : (ovGraph U V).edist .hubA (.vB b₀) ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) (ovGraph_edist_le_three U V .hubA (.vB b₀))
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hneTop0
    change (ovGraph U V).edist .hubA (.vB b₀) = (k : ℕ∞) at hk
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      exact hnot1 (by rw [hk]; exact_mod_cast (show k ≤ 1 by omega))
    have hk_le_diam : (k : ℕ∞) ≤ ((ovGraph U V).diam : ℕ∞) := by
      rw [hcast, ← hk]; exact SimpleGraph.edist_le_ediam
    have : k ≤ (ovGraph U V).diam := by exact_mod_cast hk_le_diam
    omega
  rw [ov_iff_diameter_eq_three]
  omega

/-- **End-to-End `SAT ↔ Unweighted Graph Diameter (2 vs 3)` Reduction:**
composing Williams (2005) `SETH → OV` with Roditty–Vassilevska Williams (STOC 2013) `OV → Diameter`:
an `n`-variable, `m`-clause CNF `Φ` (split into `n₁ + n₂ = n`, `n₁ ≤ n₂`) is satisfiable iff
the explicit unweighted graph on `2^{n₂ + 1} + m + 2` vertices has diameter `3`, and unsatisfiable
iff its diameter is `2`! -/
theorem sat_iff_ovGraph_diameter_eq_three {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    (IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 3) ∧
    (¬IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 2) := by
  constructor
  · rw [seth_to_ov_balanced_exact h Φ, ov_iff_diameter_eq_three]
  · rw [seth_to_ov_balanced_exact h Φ, not_ov_iff_diameter_eq_two (by positivity)]

/-- **Conditional Cost Transfer from Subquadratic Diameter (`2` vs. `3`) to CNF-SAT:**
for `0 ≤ C` and `0 < ε ≤ 1`, assuming a diameter cost bound `hDiam : T_Diam M M ≤ C * M^(2 - ε)`
and a reduction hypothesis `hRed` giving both the balanced split-and-list size bound
`M ≤ 2 * 2^⌈n/2⌉ * m + ...` and the cost inequality `T_SAT n m ≤ T_Diam M M`, proves the
transferred bound `T_SAT n m ≤ (98 * C) * 2^((1 - ε/2) * n) * m^2`. -/
theorem diameter_2_vs_3_subquadratic_refutes_seth
    {T_Diam T_SAT : ℕ → ℕ → ℝ} {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hDiam : ∀ (M : ℕ), 1 ≤ M → T_Diam M M ≤ C * (M : ℝ) ^ (2 - ε))
    (hRed : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2 * (2 ^ (n - n / 2)) * m + 2 * (2 ^ (n - n / 2)) + 2 * m + 1 ∧
        T_SAT n m ≤ T_Diam M M) :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ (98 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ (2 : ℝ) := by
  let T_OV : ℕ → ℕ → ℝ := fun N m => (49 * C) * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ)
  have hOV : ∀ (N m : ℕ), 1 ≤ N → 1 ≤ m →
      T_OV N m ≤ (49 * C) * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ) := fun _ _ _ _ => le_refl _
  have hRedOV : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → T_SAT n m ≤ T_OV (2 ^ (n - n / 2)) m := by
    intro n m hn hm
    rcases hRed n m hn hm with ⟨M, hM1, hMub, hTle⟩
    let N : ℕ := 2 ^ (n - n / 2)
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    have hM7 : (M : ℝ) ≤ 7 * (N : ℝ) * (m : ℝ) := by
      have hNat : M ≤ 7 * N * m := by
        have hMub' : M ≤ 2 * (N * m) + 2 * N + 2 * m + 1 := by
          change M ≤ 2 * N * m + 2 * N + 2 * m + 1 at hMub
          have h2 : 2 * N * m = 2 * (N * m) := by ring
          omega
        have h1 : N ≤ N * m := Nat.le_mul_of_pos_right N (by omega)
        have h2 : m ≤ N * m := Nat.le_mul_of_pos_left m (by omega)
        have h3 : 1 ≤ N * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h7 : 7 * N * m = 7 * (N * m) := by ring
        omega
      exact_mod_cast hNat
    have h2ε_nonneg : (0 : ℝ) ≤ 2 - ε := by linarith
    have h2ε_le2 : 2 - ε ≤ (2 : ℝ) := by linarith
    have h7pow : (7 : ℝ) ^ (2 - ε) ≤ 49 := by
      calc (7 : ℝ) ^ (2 - ε)
          ≤ (7 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2ε_le2
        _ = 49 := by norm_num
    have hmpow : (m : ℝ) ^ (2 - ε) ≤ (m : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) h2ε_le2
    have hMpow : (M : ℝ) ^ (2 - ε) ≤ 49 * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ) := by
      calc (M : ℝ) ^ (2 - ε)
          ≤ (7 * (N : ℝ) * (m : ℝ)) ^ (2 - ε) :=
            Real.rpow_le_rpow (by positivity) hM7 h2ε_nonneg
        _ = (7 * (N : ℝ)) ^ (2 - ε) * (m : ℝ) ^ (2 - ε) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (7 : ℝ) ^ (2 - ε) * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 - ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ 49 * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ) := by
            have h1 : (7 : ℝ) ^ (2 - ε) * (N : ℝ) ^ (2 - ε) ≤ 49 * (N : ℝ) ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right h7pow (by positivity)
            exact mul_le_mul h1 hmpow (by positivity) (by positivity)
    calc T_SAT n m
        ≤ T_Diam M M := hTle
      _ ≤ C * (M : ℝ) ^ (2 - ε) := hDiam M hM1
      _ ≤ C * (49 * (N : ℝ) ^ (2 - ε) * (m : ℝ) ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hMpow hC
      _ = T_OV N m := by simp only [T_OV]; ring
  have hmain := ov_subquadratic_refutes_seth (by positivity : 0 ≤ 49 * C) hε0 hε1 hOV hRedOV
  intro n m hn hm
  have h := hmain n m hn hm
  linarith

end Section3SethOvAndDiameter

end ApspSethTropical
