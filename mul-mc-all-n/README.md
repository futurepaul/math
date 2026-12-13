# `mul-mc-all-n`: All-$n$ Unrestricted, Constant-Depth, and Matrix Multiplicative Complexity Floors over $\mathbb{F}_2$

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, locally verified Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 29 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass local `Audit.lean`, `lake comparator` (`nanoda_bin` + Lean default kernel), and local v0.4 schema / Palomar metadata-loader checks (note: Palomar registry submission requires a public commit pin and runs a separate pinned `con-ron` revision).
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel (`Audit.lean` + `lake comparator` / Nanoda). Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 package establishes unconditional lower bounds on the **unrestricted non-bilinear Boolean multiplicative complexity** $\mathrm{MC}(F)$ (the minimum number of `AND` gates in an arbitrary-depth `AND`/`XOR`/`1` circuit, equivalently the minimum number of nonlinear gates in a full-16-gate $B_2$ circuit) for two foundational algebraic maps over $\mathbb{F}_2$: **binary polynomial multiplication** $\mathrm{Mul}_n : \mathbb{F}_2^{2n} \to \mathbb{F}_2^{2n-1}$ and **binary matrix multiplication** $\mathrm{F2MM}_n : \mathbb{F}_2^{2n^2} \to \mathbb{F}_2^{n^2}$, together with sharp finite-field rank-subspace theorems for rectangular Hankel, Toeplitz, and general binary matrices.

In plain mathematical terms, the package proves four interconnected families of results:
1. **Unrestricted All-$n$ Super-$2n$ Polynomial Multiplication Floors ($\Omega(\sqrt{n})$ Slack):**
   - Zero-gap unconditional floors **$\mathrm{MC}(\mathrm{Mul}_n) \ge 2n + 1$ for every $n \ge 4$** and **$\mathrm{MC}(\mathrm{Mul}_n) \ge 2n + 2$ for every $n \ge 69$** (and identically for nonlinear gate count in full $B_2$), plus unbounded slack $\mathrm{MC}(\mathrm{Mul}_n) - 2n \to \infty$ and an explicit 22-gate CRT witness $\mathrm{MC}(\mathrm{Mul}_7) \le 22$.
   - Collapsing the exponential low-rank Hankel span tower ($D(r) = 2^{r+1} + r - 2$) via additive ideal-shift Drop-by-1 induction yields the unconditional square-root floor
     $$3m^2 + 17m + 8 \le n \;\implies\; \mathrm{MC}(\mathrm{Mul}_n) \ge 2n + 2m + 1,$$
     asymptotically **$\mathrm{MC}(\mathrm{Mul}_n) \ge 2n + \frac{2}{\sqrt{3}}\sqrt{n} - O(1)$** at arbitrary depth and algebraic degree. *(Context: combining Yuki Obuchi's additive-bound argument in `ObuchiYuki/math` with Boyar–Find Corollary 2 (`arXiv:1407.6169`) appears to imply a weaker $2n + \Omega(\log n)$ bound; the emphasis here is the unconditional $\Omega(\sqrt{n})$ improvement proved directly in Lean 4.)*
2. **Sharp Rectangular Hankel, Toeplitz, and Matrix Rank-Subspace Theorems over $\mathbb{F}_2$ (and Every $\mathbb{F}_p$):**
   - Flanders' (1962) classical matrix-subspace proof assumes $|\mathbb{F}| > r$, and its kernel-block vanishing step (`B_{22} = 0`) genuinely fails over $\mathbb{F}_2$—certified here by an explicit $5 \times 5$ rank-2 binary Hankel pencil (`flanders_f2_b22_counterexample`) with $U e_1 = 0$ and $e_1^\top V e_1 = 1$ (even though the dimension upper bound itself still holds over $\mathbb{F}_2$). For square Hankel matrices over finite fields, the sharp dimension upper bound and its underlying field-extension construction have substantial precedent in **Meshulam (1995)** (*Spaces of Hankel matrices over finite fields*, *Linear Algebra Appl.* 218, 73–76).
   - Bypassing that step via explicit simple-extension maximum rank-distance codes **within the ambient Hankel subspace** (note: distinct from ordinary $n \times n$ matrix MRD codes, which the separate Gabidulin construction attains) proves exact sharp maxima: over every prime field $\mathbb{F}_p = \mathrm{ZMod}\,p$ and $1 \le p_{\mathrm{rows}}, q_{\mathrm{cols}}$ with **$r < \min(p_{\mathrm{rows}}, q_{\mathrm{cols}})$**, $\max\{\dim V : V \le \mathcal{H}_{p_{\mathrm{rows}}, q_{\mathrm{cols}}}(\le r)\} = r$ and $\max\{\dim V : V \le \mathcal{T}_{p_{\mathrm{rows}}, q_{\mathrm{cols}}}(\le r)\} = r$ (attained over any field; the strict hypothesis $r < \min(p_{\mathrm{rows}}, q_{\mathrm{cols}})$ is essential—at $2 \times 2, r = 2$ the full Hankel space has dimension $3$), while over $\mathbb{F}_2$ for all $1 \le n$ and **$r \le n$**, $\max\{\dim V : V \le M_n(\mathbb{F}_2)(\le r)\} = nr$. Daykin's exact binary Hankel rank spectrum (`daykin_exact_spectrum`) likewise gives the cumulative count $|\mathcal{H}_n(\le r)| = 4^r$ for **$r < n$** (strictly below full rank; at $n = 2, r = 2$ there are $8$ binary $2 \times 2$ Hankel matrices, not $4^2 = 16$).
3. **Arbitrary-Depth $\deg \le 2$ Coding Floor (Slope $2 / (3 - \log_2 5) \approx 2.94954$), Depth-$\le d$ Linear $(2 + c_d)n$, & Unrestricted Size–Depth Tradeoff:**
   - Extracting a binary linear code from any arbitrary-depth non-bilinear `deg ≤ 2` circuit (where `IsDeg2Program` tests semantic degree $\le 2$ on every wire) and applying the MacWilliams weight-enumerator identity proves the exact integer inequality $5^m \cdot 2^{2n+1} \le (3n + 3) \cdot 8^m$, yielding $m \ge (2n + 1 - \log_2(3n + 3)) / (3 - \log_2 5)$ (asymptotic slope $2 / (3 - \log_2 5) \approx 2.94953969$, `deg2_mc_macwilliams_moment_floor`) and the integer-cleared rational corollary `174n ≤ 59m + 87(⌈log₂(n+1)⌉ + 1)` (slope $174/59 \approx 2.94915254$, `deg2_mc_macwilliams_linear`). (For comparison, Boyar–Find [BF14/18] prove an eventual $> 3.52n$ lower bound for single-`AND`-layer quadratic circuits computing binary extension-field multiplication; reducing a full polynomial product modulo an irreducible polynomial costs only `XOR`s, while the exposed theorem `circuit_to_hankel_weight_code_deg2` here proves the dimension and Daykin weight-count estimate for `polyMulF2 n` directly.)
   - For circuits of **multiplicative depth at most $d \ge 1$**, iterative layer-1 peeling proves the master inequality $8^d(m + \Delta) \le 33^d \Delta$ (with $\Delta = m - (2n - 1) + \lceil\log_2(n+1)\rceil$), delivering an explicit **depth-$\le d$** linear lower bound with slope $2 + \frac{2}{(33/8)^d - 2}$ (with $O(\log n)$ additive loss, `polyMulF2_const_multDepth_mc_linear_floor`) and eventual slope $2 + \frac{1}{(33/8)^d - 2}$ without logarithmic loss (`polyMulF2_const_multDepth_mc_linear_floor_asymptotic`), together with the unrestricted size–depth tradeoff **$(2n)^{10} \le 2^{21d}\Delta^{10}$** (`polyMulF2_unrestricted_size_multDepth_tradeoff`, so circuits approaching $2n + O(\sqrt{n})$ gates must have multiplicative depth $d = \Omega(\log n)$).
4. **Unrestricted Non-Bilinear Boolean Matrix Multiplication ($\mathrm{MC}(\mathrm{F2MM}_n) \ge 2n^2 - n$) & Exact $\mathrm{MC}_{\deg \le 2}(\mathrm{F2MM}_2) = 7$:**
   - Polar-rank compression establishes the unrestricted non-bilinear Boolean floor **$\mathrm{MC}(\mathrm{F2MM}_{p,k,q}) \ge pq + (k - 1)\min(p, q)$** for $k \ge 2$, specializing to **$\mathrm{MC}(\mathrm{F2MM}_n) \ge 2n^2 - n$** for all $n \ge 1$. *(Priority note: Yuki Obuchi (December 2026, `ObuchiYuki/f2-matmul-and-complexity`) independently derives the identical unrestricted $2n^2 - n$ bound for all $n \ge 1$ as his baseline and proves the stronger unrestricted XOR–AND lower bound $L(\mathrm{MM}_n) \ge 2n^2 + \lfloor n/100 \rfloor + 1$ for $n \ge 400$ in Lean 4, plus $> (2 + 1/128)n^2$ for $n \ge 10^6$ via exact-arithmetic certificate. Our square $2n^2 - n$ bound is therefore **not** a record or new for square $\mathrm{F2MM}_n$; it is retained alongside our rectangular bound $\mathrm{MC}(\mathrm{F2MM}_{p,k,q}) \ge pq + (k-1)\min(p,q)$ and polar-rank compression proof.)*
   - For arbitrary-depth `deg ≤ 2` circuits, a Plotkin subcode argument yields `deg2_mc_f2mm_plotkin_sqrt_log` ($2n^2 - O(n\sqrt{\log n})$; weaker numerically than the unrestricted $2n^2 - n$ bound for every $n \ge 1$, included for its self-contained coding-theoretic proof method), and for $2 \times 2$ binary matrix multiplication the package proves exact **$\mathrm{MC}_{\deg \le 2}(\mathrm{F2MM}_2) = 7$**, matching Strassen's 7-gate depth-1 circuit (`mc_f2mm2_deg2_ge_7` and `mc_f2mm2_le_7`).

---

## Challenge Provenance & Prior Literature Attribution

The circuit definitions (`B2Op`, `B2Circuit`, `MCCircuit`, `polyMulF2`) follow the standard Boolean multiplicative-complexity model.

| Prior Work | Contribution Credited | Relationship to `mul-mc-all-n` |
|---|---|---|
| Daykin (1960) | Distribution of ranks of binary Hankel matrices | Formalized directly (`daykin_exact_spectrum`) to drive the `deg ≤ 2` MacWilliams coding floor |
| Flanders (1962) | Dimension of spaces of bounded-rank matrices over fields with $\lvert\mathbb{F}\rvert > r$ | We prove an explicit $\mathbb{F}_2$ counterexample to the $B_{22} = 0$ proof step (`flanders_f2_b22_counterexample`) and bypass it via MRD Hankel / Gabidulin codes |
| Strassen (1969) | 7-multiplication $2 \times 2$ matrix multiplication | Formalized as `mc_f2mm2_le_7`, shown sharp for arbitrary-depth non-bilinear `deg ≤ 2` (`mc_f2mm2_deg2_ge_7`) |
| Winograd (1977) | Bilinear $2n - 1$ lower bound for polynomial multiplication | Elementary $2n - 1$ baseline (also follows directly from output-form linear independence), surpassed unconditionally here for all $n \ge 4$ (`2n + 1`, `2n + (2/√3)√n - O(1)`, and depth-$\le d$ linear `(2 + c_d)n`) |
| Schnorr (1989, *The multiplicative complexity of Boolean functions*, `doi:10.1007/3-540-51083-4_47`) | Foundations of Boolean multiplicative complexity & nonlinear gate lower bounds | Conceptual foundation for the unrestricted non-bilinear Boolean multiplicative-complexity model |
| Gabidulin (1985) | Maximum rank-distance (MRD) codes via linearized polynomials | Formalized over `GaloisField 2 n` (`gabidulin_mrd_matrix_code`) to prove `matrix_rank_le_subspace_finrank_le` |
| Roy Meshulam (1995, *Spaces of Hankel matrices over finite fields*, *Linear Algebra Appl.* 218, 73–76, `doi:10.1016/0024-3795(93)00158-V`) | Sharp dimension bound for bounded-rank Hankel matrix subspaces over finite fields | Precedent for the square Hankel dimension bound and construction; formalized and extended here to rectangular $p \times q$ Hankel and Toeplitz subspaces over every prime field $\mathbb{F}_p$ |
| Bläser (1999) | Bilinear tensor-rank lower bound $\frac{5}{2}n^2 - 3n$ for matrix multiplication | *Distinct model:* Bläser's $\frac{5}{2}n^2 - 3n$ applies to **bilinear** rank; our `2n² - n` holds for **unrestricted non-bilinear Boolean `AND`/`XOR`/`1` circuits** (with $x^2 = x$ and arbitrary nonlinear reuse) |
| Boyar & Find (`arXiv:1407.6169`, 2014 / extended 2018) | Eventual $> 3.52n$ multiplicative complexity lower bound for single-`AND`-layer quadratic circuits computing binary extension-field multiplication (and Corollary 2 on multiplicative complexity) | Related quadratic-circuit coding lineage (single `AND` layer vs. our semantic all-wire `IsDeg2Program`); combining Corollary 2 with Obuchi's additive-bound argument also appears to imply a weaker $2n + \Omega(\log n)$ bound, whereas our unrestricted alternating-shift theorem proves $2n + \frac{2}{\sqrt{3}}\sqrt{n} - O(1)$ |
| Gregory Morse (`arXiv:2608.30238`, 2026) | Exact unrestricted $\mathrm{MC}(\mathrm{Mul}_4) = 9$ (and $\mathrm{MC}(\mathrm{Mul}_3) = 6$) over $\mathbb{F}_2$ | Direct inspiration for extending unrestricted non-bilinear $\mathrm{MC}(\mathrm{Mul}_n)$ beyond $2n$ to all $n \ge 4$ |
| Yuki Obuchi (`ObuchiYuki/f2-matmul-and-complexity`, Dec. 2026) | Unrestricted XOR–AND lower bound $2n^2 - n$ baseline for all $n \ge 1$, upgraded to $L(\mathrm{MM}_n) \ge 2n^2 + \lfloor n/100 \rfloor + 1$ ($n \ge 400$, Lean 4) and $> (2 + 1/128)n^2$ ($n \ge 10^6$, exact-arithmetic verifier) | **Matches our $2n^2 - n$ square baseline for all $n \ge 1$ and strictly exceeds it for $n \ge 400$**; we explicitly do not claim `2n² - n` as new or state of the art for square binary matrix multiplication |

### Scope Disclosure (Page 1)

* **Bilinear & quadratic vs. unrestricted non-bilinear distinction:** For polynomial multiplication over $\mathbb{F}_2$, stronger *bilinear* rank bounds and *quadratic-circuit* extension-field bounds (e.g., Boyar–Find's eventual $> 3.52n$ for single-`AND`-layer circuits) exist in the literature. For matrix multiplication, Bläser's $\frac{5}{2}n^2 - 3n$ applies to bilinear rank, while Yuki Obuchi (Dec. 2026) already proved a stronger unrestricted XOR–AND lower bound exceeding $2n^2$ for square $\mathrm{F2MM}_n$ ($n \ge 400$). In this package, every circuit lower bound holds for **non-bilinear** Boolean `AND`/`XOR`/`1` circuits (allowing $x^2 = x$ and arbitrary intermediate nonlinear reuse), with arbitrary depth unless a `IsDeg2Program` or `mcCircuit_multDepth C ≤ d` hypothesis is explicitly present in the theorem signature.
* **Scope of the alternating ideal-shift schedule:** The alternating ideal-shift schedule (`3m² + 17m + 8 ≤ n ⇒ MC(Mul_n) ≥ 2n + 2m + 1`) accumulates quadratic shift constraints across $m$ alternating pairs ($2m$ shift steps) and achieves $2n + \frac{2}{\sqrt{3}}\sqrt{n} - O(1)$; proving a linear $(2 + c)n$ lower bound at unrestricted depth and degree remains open here.

For the mathematical exposition and full theorem table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Compact (`296`-line) pure-Mathlib4 statement interface (62 audited entries: 48 explicit declarations, 13 projections, 1 derived instance, plus 29 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root proving all 29 headline theorems with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` type, body, inductive-constructor, and foundation audit |
| [`MulMCAllN/CircuitModel.lean`](./MulMCAllN/CircuitModel.lean) | Shared circuit, matrix, Hankel/Toeplitz, degree, and depth definitions matching `Challenge.lean` |
| [`MulMCAllN/PolynomialStructure.lean`](./MulMCAllN/PolynomialStructure.lean) & [`PolynomialBounds.lean`](./MulMCAllN/PolynomialBounds.lean) | Full-$B_2$ simulation, universal `2n + 1` ($n \ge 4$), `2n + 2` ($n \ge 69$), unbounded slack, `Mul₇ ≤ 22`, and `hankel_span_dim_le_D` |
| [`MulMCAllN/HankelBounds.lean`](./MulMCAllN/HankelBounds.lean) | Unconditional `2n + (2/√3)√n − O(1)`, sharp $\mathbb{F}_p$ rectangular Hankel/Toeplitz subspace theorems, Flanders $\mathbb{F}_2$ counterexample, and Daykin spectrum |
| [`MulMCAllN/DepthBounds.lean`](./MulMCAllN/DepthBounds.lean) | MacWilliams `deg ≤ 2` (slope $2/(3-\log_2 5) \approx 2.94954$), constant-depth linear `(2 + c_d)n`, and unrestricted size–depth tradeoff |
| [`MulMCAllN/MatrixBounds.lean`](./MulMCAllN/MatrixBounds.lean) | Unrestricted `MC(F2MM_n) ≥ 2n² - n`, `deg ≤ 2` Plotkin `2n² - O(n√log n)`, exact `MC_{deg ≤ 2}(F2MM₂) = 7`, and Gabidulin MRD matrix rank-space bounds |
| [`MulMCAllN/PolynomialBridge.lean`](./MulMCAllN/PolynomialBridge.lean) & [`HankelBridge.lean`](./MulMCAllN/HankelBridge.lean) | Exact evaluation/count/degree/depth preservation bridges to the shared `Challenge.lean` model |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` (`enable_nanoda: true`) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, Solution (with --wfail), and Audit
lake build Challenge && lake build --wfail MulMCAllN Solution Audit

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
