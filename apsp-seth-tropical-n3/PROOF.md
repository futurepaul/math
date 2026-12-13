# Tropical circuit lower bounds and fine-grained reductions

The package proves gate-count lower bounds for tropical, monotone arithmetic, and monotone Boolean matrix products (with matching exact schoolbook upper bounds for tropical circuits). It formalizes Strassen's recursive multiplication count and gives exact reductions among min-plus matrix multiplication, all-pairs distances, and negative-triangle detection. It also formalizes the split-and-list reduction from SAT to Orthogonal Vectors and the subsequent reduction to distinguishing graph diameter two from three. [Statements](Challenge.lean)

## Matrix multiplication circuits

A tropical circuit has arbitrary depth and fan-out. Its inputs are finite integer matrices, and it has free constants and unary shifts. Each gate denotes a minimum of finitely many affine forms with nonnegative integer exponent vectors. By choosing integer inputs that separate exponent vectors, the proof recovers each of the $n$ target slopes for each output pair $(i,k)$. The first addition gate combining the corresponding input variables can be charged to at most one triple $(i,j,k)$. This gives $n^3$ paid additions. A separate connectivity argument on the $n$ target slopes per output gives $n^2(n-1)$ min gates. The explicit schoolbook circuit reaches both counts.

For monotone arithmetic over the natural numbers, support propagates by union at addition and exponent-vector addition at multiplication. Equality on all natural-number inputs forces the required target monomials. The analogous gate attribution gives $n^3$ multiplications, including when nonnegative constants and scalar multiplications are free.

For arbitrary monotone Boolean circuits, the vector–matrix restriction gives $pq$ AND gates for the $1×p×q$ case and $n^2$ AND gates for square matrix products. The cubic Boolean claim assumes that replacing OR by addition and AND by multiplication computes the exact natural-number matrix product. This hypothesis lets the arithmetic bound apply directly to the same AND gates. Over arbitrary commutative coefficient rings, `strassenRec_correct` proves the algebraic correctness of the 7-call recursive Strassen block function `strassenRec`; separately, `strassenRecMulCount` defines the $7^k$ recurrence (without an instrumented execution-count theorem linking it to `strassenRec`), and for $k ≥ 1$ `strassen_recursive_beats_monotone_cube` shows $7^k$ is strictly below both $8^k$ monotone floors. [Circuit proofs](ApspSethTropical/CircuitBounds.lean), [Jerrum and Snir, JACM 1982](https://snir.cs.illinois.edu/listed/J7.pdf), [Strassen, Numerische Mathematik 1969](https://doi.org/10.1007/BF02165411)

## APSP, min-plus products, and negative triangles

Tropical matrices use `WithTop ℤ` with `⊤` for absent edges, so negative integer weights are allowed. Under `NoNegCycle`, removing repetitions from a walk can only improve its weight. Bellman–Ford therefore stabilizes after at most `|V| - 1` edges. Repeated squaring with zero-weight self-loops computes the same matrix once the represented walk length reaches this bound.

For the reverse reduction, place the two min-plus operands on arcs from layer zero to layer one and from layer one to layer two. A distance from layer zero to layer two is exactly an entry of the product. For the block reduction from APSP to min-plus multiplication, first close one diagonal block, form the effective other diagonal block by admitting paths through the first, and close that block too. Six min-plus calls assemble this computation and the final off-diagonal and diagonal blocks. Splitting and joining walks proves the block identity.

A negative triangle exists precisely when some min-plus entry plus the closing edge has negative weight. In the reverse direction a block threshold test asks for a negative triangle using the negated transposed threshold block as the third operand. Companion lemmas in `ApspReductions.lean` separately establish witness masking, interval-width convergence for a binary-search iterator supplied with the target entry `val`, and conditional exponent-transfer recurrences (rather than an end-to-end oracle algorithm). The headline web theorem bundles the three `WithTop ℤ` path/product identities and two `ℤ` triangle/block-threshold equivalences. [Reduction proofs](ApspSethTropical/ApspReductions.lean), [Vassilevska Williams and Williams](https://www.khoury.northeastern.edu/~viola/classes/papers/VassilevskaWilliamsSubcubic.pdf)

## SAT, Orthogonal Vectors, and graph diameter

Split the variables in two and enumerate assignments to each half. One vector coordinate records whether its half-assignment leaves a given clause unsatisfied. Two vectors are orthogonal exactly when the combined assignment satisfies every clause. Padding by repeating a vector gives two tables of the same size.

The diameter reduction has one vertex per vector and one per coordinate plus two hubs. Vector vertices attach to their own hub and to the coordinates with bit 1. The hubs are adjacent and both attach to every coordinate vertex. Thus a cross-side pair is at distance two exactly when the vectors share a true coordinate, and at distance three otherwise. All pairs have distance at most three. For nonempty vector tables a cross-side pair also guarantees distance at least two. The resulting graph has $2N + m + 2$ vertices and at most $2Nm + 2N + 2m + 1$ edges.

With balanced halves and $n, m \ge 1$, the input size $M$ to the assumed diameter algorithm is bounded above by $O(2^{\lceil n/2\rceil}m)$ under the reduction hypothesis. Under the theorem's runtime and reduction hypotheses, a diameter exponent $2-ε$ yields a SAT bound of $98 C · 2^{(1-ε/2)n}m^2$. The theorem is an implication between cost bounds. [SAT and diameter proofs](ApspSethTropical/SethDiameter.lean), [Williams, TCS 2005](https://people.csail.mit.edu/rrw/2-csp-final.pdf), [Roditty and Vassilevska Williams, STOC 2013](https://doi.org/10.1145/2488608.2488673)

## Theorem index

| Lean declaration in `ApspSethTropical` | Result | Proof module |
|---|---|---|
| `minPlusMM_tropical_add_ge_cube` | Exact $n^3$ tropical addition floor | [CircuitBounds](ApspSethTropical/CircuitBounds.lean) |
| `minPlusMM_tropical_total_ge` | Exact $2n^3-n^2$ tropical total floor | [CircuitBounds](ApspSethTropical/CircuitBounds.lean) |
| `mm_monotone_arith_mul_ge_cube` | Exact $n^3$ monotone multiplication floor | [CircuitBounds](ApspSethTropical/CircuitBounds.lean) |
| `bmm_monotone_and_ge_sq` | Arbitrary monotone Boolean circuits: $n^2$ AND bound | [CircuitBounds](ApspSethTropical/CircuitBounds.lean) |
| `bmm_formal_monomial_and_ge_cube` | $n^3$ AND bound for circuits faithful to the arithmetic product | [CircuitBounds](ApspSethTropical/CircuitBounds.lean) |
| `strassen_recursive_beats_monotone_cube` | For $k \ge 1$, $7^k$ beats both monotone floors at dimension $2^k$ | [CircuitBounds](ApspSethTropical/CircuitBounds.lean) |
| `apsp_minPlusMM_negTriangle_subcubic_web` | Exact path, product, and triangle reduction identities | [ApspReductions](ApspSethTropical/ApspReductions.lean) |
| `seth_to_ov_exact_equivalence` | SAT iff the split-and-list instance has an orthogonal pair | [SethDiameter](ApspSethTropical/SethDiameter.lean) |
| `ov_iff_diameter_eq_three` | An orthogonal pair exists iff the graph has diameter three | [SethDiameter](ApspSethTropical/SethDiameter.lean) |
| `not_ov_iff_diameter_eq_two` | For nonempty tables, absence of an orthogonal pair iff diameter two | [SethDiameter](ApspSethTropical/SethDiameter.lean) |
| `sat_iff_ovGraph_diameter_eq_three` | End-to-end diameter distinction for satisfiability | [SethDiameter](ApspSethTropical/SethDiameter.lean) |
| `diameter_2_vs_3_subquadratic_refutes_seth` | Conditional transfer from a subquadratic diameter bound to a SAT exponent | [SethDiameter](ApspSethTropical/SethDiameter.lean) |

## Provenance and verification

The Lean proofs and exposition were developed by Paul Miller with AI assistance (covering mathematical exploration, Lean proof engineering, and documentation) and ported from `RhoFloor/FineGrainedApspSethAndTropicalFloor.lean` and sketch 72 in the author's private, non-public local workspace `rhofloor` (`3a60e21ca1b4b3941b200b95472573f25c231af4`, not hosted publicly and recorded here for provenance only). Run `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit` on Linux. The audit compares both compiled interfaces and checks each headline proof's transitive axioms against `propext`, `Classical.choice`, and `Quot.sound`.
