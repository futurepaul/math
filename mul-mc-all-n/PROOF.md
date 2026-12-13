# Multiplicative complexity of binary multiplication

## Circuit models

`B2Circuit` is a straight-line program of binary Boolean operations. Its nonlinear-gate count counts exactly the eight truth tables with a nonzero quadratic term. In `MCCircuit`, a gate multiplies two affine forms in the inputs and previous gate values. Outputs are affine forms in the available wires. `mcSize` counts the multiplication gates. Third discrete derivatives characterize the degree restriction in `IsDeg2Program`. The multiplicative depth is the maximum wire depth, with an input at depth zero and each multiplication adding one to the maximum depth among the wires used by its operand forms.

`polyMulF2 n` takes two length-`n` vectors of polynomial coefficients and returns their full coefficient convolution over 𝔽₂. `f2MMRect p k q` multiplies a `p × k` and a `k × q` matrix given in row-major order. `f2MM n` is the square case.

## 1. Polynomial multiplication and full B₂

[PolynomialStructure.lean](MulMCAllN/PolynomialStructure.lean) constructs the exact B₂-to-MC simulation. Writing a truth table as an affine term plus a multiple of the product of its inputs gives one multiplication for each nonlinear B₂ gate. The same module develops the Boolean function algebra, polar rank, quadratic-product rigidity, and the restriction argument. An affine pullback reduces the excess dimension of the wire space over the output-plus-affine space by at least one (without shrinking the gate index set; a single restriction may make multiple products vanish). The Hankel matrices encode the polar ranks of output combinations. A universal annihilating polynomial bounds the dimension of the span of bounded-rank Hankel matrices, which supplies the dimension estimate used in the unbounded-slack induction.

[PolynomialBounds.lean](MulMCAllN/PolynomialBounds.lean) continues at the polynomial automorphisms. It proves the universal `2n + 1` floor from `n = 4` onward and the rational-place argument for the `2n + 2` floor from `n = 69` onward. It also verifies a size-22 CRT circuit for length-seven convolution. The latter compares the circuit's bilinear tensor with the convolution tensor on all 637 input-pair and output triples.

| Declaration in `MulMCAllN` | Statement |
| --- | --- |
| `polyMulF2_mc_ge_two_n_plus_one` | `2n + 1` multiplication gates for `n ≥ 4` |
| `polyMulF2_b2Circuit_ge_two_n_plus_one` | `2n + 1` nonlinear B₂ gates for `n ≥ 4` |
| `polyMulF2_mc_ge_two_n_plus_two` | `2n + 2` multiplication gates for `n ≥ 69` |
| `polyMulF2_b2Circuit_ge_two_n_plus_two` | `2n + 2` nonlinear B₂ gates for `n ≥ 69` |
| `polyMulF2_mc_unbounded_slack` | For each `k`, a multiplication-gate floor of `2n + k` for all sufficiently large `n` |
| `polyMulF2_b2Circuit_unbounded_slack` | The same eventual floor for nonlinear B₂ gates |
| `polyMulF2_7_mc_le_22` | A size-22 multiplication circuit for `Mul₇` |
| `hankel_span_dim_le_D` | The span of binary Hankel matrices of rank at most `r < min(p,q)` has dimension at most `2^(r+1) + r - 2` |

## 2. Square-root improvement and Hankel rank

[HankelBounds.lean](MulMCAllN/HankelBounds.lean) gives a schedule of restrictions using shifts of the polynomial ideal and the codimension bound on low-rank forms. The alternating schedule of length `2m` fits when `3m² + 17m + 8 ≤ n`. Taking the largest such `m` gives the asymptotic square-root improvement `(2/√3)√n - O(1)` above `2n` (distinguished from the weaker `2n + Ω(log n)` bound that appears to follow from combining Obuchi's additive-bound argument with Boyar–Find Corollary 2).

For `r < min(p, q)` and a simple field extension of degree `p + q - 1 - r` (supplied over every prime field `ZMod p_char`), a field-extension construction—extending the finite-field square Hankel rank-subspace construction of Meshulam (1995, *Linear Algebra Appl.* 218, 73–76)—gives a subspace complementary to the low-rank constraint in the dimension argument. In a `p × q` Hankel space it has dimension `p + q - 1 - r`, and each nonzero element has rank above `r`. A subspace of Hankel matrices of rank at most `r` intersects it only at zero, giving the dimension bound `r`. Supporting the first `r` anti-diagonals attains the bound over any field. Reversing the row order transports both statements to Toeplitz matrices. The explicit binary example exhibits a low-rank pencil for which a vector in the kernel of one matrix has a nonzero quadratic evaluation under another.

The Daykin proof extends a symmetric Hankel matrix by two coefficients. Its recurrence tracks rank and whether the last basis vector belongs to the column space. Summing the two types gives `4^r` masks of rank at most `r` below full rank.

| Declaration in `MulMCAllN` | Statement |
| --- | --- |
| `mc_polyMulF2Sym_alternating_sqrt` | `2n + 2m + 1` gates when `3m² + 17m + 8 ≤ n` |
| `hankel_rank_le_subspace_finrank_le` | Rectangular `p × q` rank-at-most-`r` Hankel subspaces over `ZMod p_char` (`p_char` prime, `r < min(p, q)`) have dimension at most `r` |
| `hankel_rank_le_subspace_sharp` | An attaining Hankel space exists over any field (`r < min(p, q)`) |
| `toeplitz_rank_le_subspace_finrank_le` | The same upper bound for rectangular `p × q` Toeplitz subspaces over `ZMod p_char` (`p_char` prime, `r < min(p, q)`) |
| `toeplitz_rank_le_subspace_sharp` | An attaining Toeplitz space exists over any field (`r < min(p, q)`) |
| `flanders_f2_b22_counterexample` | An explicit binary Hankel counterexample to the kernel-block vanishing step |
| `daykin_exact_spectrum` | Rank and type counts for square binary Hankel matrices |

## 3. Degree and multiplicative depth

[DepthBounds.lean](MulMCAllN/DepthBounds.lean) associates a linear code to an arbitrary-depth circuit whose wires have degree at most two. The weight of the word associated to an output combination controls its Hankel rank. The Daykin count bounds the low-weight part of the code. Applying the MacWilliams weight-enumerator identity gives the exact integer inequality `5^m · 2^(2n+1) ≤ (3n+3) · 8^m` for `m` multiplication gates. Its asymptotic coefficient is `2/(3 − log₂ 5)`, about 2.94954. The package also proves the integer-cleared linear inequality with coefficient `174/59`.

For unrestricted circuits, affine restrictions remove a first-layer set of gates. A restricted version of the Hankel coding argument bounds the number of first-layer gates relative to the output slack and the accumulated codimension. Iterating the estimate gives `8^d(m + Δ) ≤ 33^d Δ`, where `m` is the gate count, `d` is multiplicative depth, and `Δ = (m − (2n − 1)) + ⌈log₂(n+1)⌉`. The fixed-depth corollary has linear coefficient `2 + 2/((33/8)^d − 2)` with a logarithmic additive term. The unrestricted tradeoff bounds `(2n)^10` by `2^(21d) Δ^10`.

| Declaration in `MulMCAllN` | Statement |
| --- | --- |
| `deg2_mc_macwilliams_moment_floor` | The exact integer MacWilliams inequality |
| `deg2_mc_macwilliams_linear` | `174n ≤ 59m + 87(⌈log₂(n+1)⌉ + 1)` |
| `polyMulF2_master_size_multDepth_ineq` | The master size-depth inequality |
| `polyMulF2_const_multDepth_mc_linear_floor` | An explicit linear lower bound at every fixed positive depth |
| `polyMulF2_const_multDepth_mc_linear_floor_asymptotic` | An eventual lower bound of `(2 + c_d)n` with `c_d > 0` at each fixed positive depth |
| `polyMulF2_unrestricted_size_multDepth_tradeoff` | The power inequality for unrestricted size and depth |

## 4. Binary matrix multiplication and matrix rank

[MatrixBounds.lean](MulMCAllN/MatrixBounds.lean) expresses the polar matrix of an output combination as a block matrix whose off-diagonal part consists of copies of the output coefficient matrix. A coefficient matrix of rank `r` has polar rank `2kr` for inner dimension `k`. The min-rank compression argument then gives an unrestricted lower bound for rectangular multiplication and the `2n² − n` floor for the square case.

For degree at most two, a code argument uses the counts of bounded-rank matrices and the Plotkin bound on a suitable subcode. This yields the explicit square-root logarithmic correction. For the `2 × 2` case, the degree-restricted lower bound uses the rank and linear structure of the output combinations to rule out a six-gate circuit. An explicit Strassen circuit attains seven gates at multiplicative depth one.

For the rank-space results, the Gabidulin construction evaluates linearized polynomials as endomorphisms of the degree-`n` extension of 𝔽₂. A nonzero polynomial in the family has a kernel of dimension at most `n − r − 1`, giving rank at least `r + 1`. The resulting `n(n − r)`-dimensional matrix space has trivial intersection with a space whose elements all have rank at most `r`. Taking dimensions gives the upper bound `nr`, attained by matrices supported on the first `r` rows.

| Declaration in `MulMCAllN` | Statement |
| --- | --- |
| `mc_f2mmRect_ge` | Unrestricted `pq + (k − 1) min(p,q)` gate lower bound for positive `p,q` and `k ≥ 2` |
| `mc_f2mm_ge_two_n2_sub_n` | Unrestricted `2n² − n` floor for `n ≥ 1` |
| `deg2_mc_f2mm_plotkin_sqrt_log` | Degree-two `2n² − O(n√log n)` floor in explicit integer form |
| `mc_f2mm2_deg2_ge_7` | Seven-gate lower bound for degree-two `F2MM₂` circuits |
| `mc_f2mm2_le_7` | A seven-gate, degree-two and depth-one witness |
| `gabidulin_mrd_matrix_code` | Existence of an `n(n − r)`-dimensional matrix code of minimum rank distance `r + 1` (for `r < n`) |
| `matrix_rank_le_subspace_finrank_le` | An `nr` upper bound on subspace dimension over 𝔽₂ at rank at most `r` (`1 ≤ n`) |
| `matrix_rank_le_subspace_sharp` | An attaining space for every `r ≤ n` |

## Source alignment and verification

The proof port comes from the author's private, non-public local research workspace `rhofloor` at revision `3a60e21ca1b4b3941b200b95472573f25c231af4` (unavailable for independent external inspection and recorded here purely as provenance). It retains the four source developments in `PolynomialStructure` and `PolynomialBounds` (`MulAllNMCFloor`), `HankelBounds` (`MulMCSuperLogStarFloor`), `DepthBounds` (`MulMCBoundedDepthLinearFloor`), and `MatrixBounds` (`MatrixMulMCFloor`). The polynomial split exposes helpers used across the module boundary. [PolynomialBridge.lean](MulMCAllN/PolynomialBridge.lean) and [HankelBridge.lean](MulMCAllN/HankelBridge.lean) connect the source circuit representations to the shared statement model. They prove preservation of evaluation and count, and of degree and depth where the results use those quantities.

[Challenge.lean](Challenge.lean) states the public interface. [Solution.lean](Solution.lean) proves its headline statements through the ported modules. [Audit.lean](Audit.lean) imports the challenge into a separate Lean environment, compares kernel types and definition bodies, checks inductive constructors, and enforces the permitted axiom set. [comparator.json](comparator.json) registers the statements for independent comparison.

```sh
LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit
```
