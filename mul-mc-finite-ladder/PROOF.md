# Multiplicative Complexity of Five Binary Polynomial Products

## 1. Statements

For positive input lengths $a,b$, let `Mul_{a,b}` send the coefficient vectors of
two polynomials of degrees below $a$ and $b$ to the $a+b-1$ coefficients of
their product over `𝔽₂`. Write `Mul_n` for `Mul_{n,n}`. Output coordinate $r$
is the sum of $x_i y_j$ over $i+j=r$.

An `MCCircuit` uses free affine Boolean functions of inputs and earlier gates.
Each counted gate multiplies two such functions. Its depth is unrestricted.
A `B2Circuit` permits all 16 binary truth tables and charges for the eight whose
algebraic normal form has a quadratic term. For a truth table with polynomial
$c+su+tv+wuv$, the translation evaluates the affine part for free and adds
one multiplication exactly when $w=1$.
`MulMCFiniteLadder.b2Circuit_to_mcCircuit_eval` and
`MulMCFiniteLadder.b2Circuit_to_mcCircuit_mcSize` prove preservation of evaluation
and exact preservation of the counted gates. The definitions are in
[Spec.lean](MulMCFiniteLadder/Spec.lean) and the translation is in
[B2Bridge.lean](MulMCFiniteLadder/Foundation/B2Bridge.lean).

| Product | Inputs | Outputs | Unrestricted MC interval | Nonlinear gates in B₂ |
|---|---:|---:|---:|---:|
| `Mul_{4,5}` | 9 | 8 | 11–12 | ≥ 11 |
| `Mul_5` | 10 | 9 | 12–13 | ≥ 12 |
| `Mul_{5,6}` | 11 | 10 | 13–16 | ≥ 13 |
| `Mul_6` | 12 | 11 | 14–17 | ≥ 14 |
| `Mul_7` | 14 | 13 | 16–22 | ≥ 16 |

Each lower bound quantifies over every circuit that computes the indicated map on
all Boolean inputs. Each upper bound supplies an `MCCircuit` witness. The intervals
leave the exact values undetermined.

## 2. Multiplicative closure and affine restriction

### 2.1 Output space and rank-two closure

Work in the vector space of functions from `𝔽₂ᵈ` to `𝔽₂` with pointwise
multiplication. The ambient space $A$ is the sum of the affine functions and
the span of the target's output coordinates. For polynomial multiplication the
quadratic supports of the output coordinates are the disjoint, nonempty
anti-diagonals of the input coefficient grid. The outputs are therefore
independent modulo affine functions. With $r=a+b-1$ and $d=a+b$, the
dimension of $A$ is $d+1+r$.

Adding one gate to the span of the wires increases its dimension by at most one.
The final wire space contains $A$, so a circuit with at most $r+2$ gates has
room for at most two dimensions outside $A$. Write $V$ for `rk2Closure A`, the
span of the affine functions and the elements of $A$ whose alternating
quadratic matrix has rank at most two. The quadratic-product rigidity theorem
implies that $V$ is closed under products that lie in $A$. The certificates
and rank-two descriptions used below show that $V$ is a proper subspace of
$A$. The first gate outside $V$ must consequently be a product $uv$ of
two members of $V$ with $uv\notin A$.
See [QuadRigidity.lean](MulMCFiniteLadder/Foundation/QuadRigidity.lean) and
[ClosureEngine.lean](MulMCFiniteLadder/Foundation/ClosureEngine.lean).

### 2.2 One-slack sealing

A quadratic output space is one-slack sealed if it contains the affine
functions, properly contains its rank-two closure, and has the following
property. For every product $g=uv\notin A$ with $u,v\in V$, there is a space $W$
containing $V$ and $g$ that is closed under products lying in
$A+\langle g\rangle$, with $A\nsubseteq W$. With only one extra wire-space dimension,
a first exit $g$ from $V$ forces every subsequent gate into $W$.
The output span then gives a contradiction. The two implementations of this
condition are `Mul6.Core.OneSlackSealed` and `Mul5.Core.IsOneSlackSealed`.

### 2.3 Dropping the first extra dimension

Suppose a circuit has at most $r+2$ gates. Once $g=uv$ is selected, its
wire space lies in $A+\langle g,h\rangle$ for some function $h$. For each possible
exit product the proof constructs an affine map $\phi$ for which the pulled-back
product $g\circ\phi$ belongs to the rank-two closure of the restricted ambient space
$A_\phi$. The restricted wire space, enlarged by the affine functions on the
new domain, then lies in $A_\phi+\langle h\circ\phi\rangle$. The restricted gate sequence still
produces the restricted outputs. Its first exit from the restricted rank-two
closure would contradict one-slack sealing by the same argument as above.
The original circuit therefore needs at least $r+3$ gates.

The generic arguments are `mc_ge_of_homomorphism_drop_by_one` in
[Mul6/CoreBase.lean](MulMCFiniteLadder/Mul6/CoreBase.lean) and
[Mul5/Core.lean](MulMCFiniteLadder/Mul5/Core.lean). The matching
`b2_nonlinear_ge_of_homomorphism_drop_by_one` theorems transport the
lower bound through the circuit translation.

## 3. Checking the restrictions

For each full-size product the rank-two closure is generated over the affine
functions by the three products from evaluation at $0,1,\infty$. Each factor of
the first exit product can consequently be written as an affine term plus a
three-bit combination of those quadratics. The dispatch uses both combinations
and may replace a factor with $u+v$, using Boolean idempotence to absorb the
resulting additive term into the closure. It chooses a hyperplane or an
embedded lower-dimensional slice on which the exit product is absorbed.
Symmetries of polynomial multiplication transport the needed sealing proofs
from orbit representatives to both cosets of the relevant hyperplanes.

The shard files supply concrete data for the sealing arguments. Boolean
checkers verify rank and span data, high-degree cancellation constraints, and
linear-system witnesses over `𝔽₂`. For example, the first certificate engine
checks rank-two generators, the witnesses for degree-four and degree-three
conditions, and annihilating linear forms. The checkers' soundness theorems
turn those facts into `OneSlackSealed` or `IsOneSlackSealed`, and the
finite coverage tests and certificate instances use `decide +kernel`.
See [Mul6/CoreBase.lean](MulMCFiniteLadder/Mul6/CoreBase.lean),
[Mul6/CoreSoundness.lean](MulMCFiniteLadder/Mul6/CoreSoundness.lean), and
[Mul7/Core.lean](MulMCFiniteLadder/Mul7/Core.lean) for the certificate checkers.

| Rung | Nonzero hyperplane masks covered | Additional restrictions used in the dispatch |
|---|---:|---|
| `Mul_{4,5}` | 511 | `Mul_4`, `Mul_{3,5}`, and the cross-mixed symplectic slices |
| `Mul_5` | 1,023 | `Mul_{4,5}` and `Mul_4` embeddings |
| `Mul_{5,6}` | 2,047 | `Mul_5` and `Mul_{4,5}` embeddings |
| `Mul_6` | 4,095 | `Mul_{5,6}` and `Mul_5` embeddings |
| `Mul_7` | 16,383 | `Mul_{6,7}` and `Mul_6` embeddings |

For `Mul_{4,5}`, the cross-mixed case uses three Lagrangian slices and checks
that no eligible pair of factors survives the tests on $u$, $v$, and
$u+v$. For `Mul_5`, the 20 shard files contain 123 clean certificates and 38
general certificates (`123 + 38 = 161` shard declarations), and the assembly
file [Mul5/Floor.lean](MulMCFiniteLadder/Mul5/Floor.lean) adds one further
clean certificate (`cert_m5_21` for mask `0x21`, giving 124 clean and 38 general
certificate declarations across the complete source) and reuses the `Mul_{4,5}`
self-certificate (`sealed_self_m45`) for mask `0x1`.
For `Mul_{5,6}`, the hyperplane with mask `0x4` has its own per-profile
certificate. These parts are in [Mul45/Floor.lean](MulMCFiniteLadder/Mul45/Floor.lean),
[CleanTier1Engine.lean](MulMCFiniteLadder/Mul5/CleanTier1Engine.lean),
[GenZeroSATEngine.lean](MulMCFiniteLadder/Mul5/GenZeroSATEngine.lean), and
[Cert0x4.lean](MulMCFiniteLadder/Mul56/Cert0x4.lean).

## 4. Bilinear witnesses

For a witness of size $m$, gate $g$ multiplies
$(\sum_i U_{gi}x_i)(\sum_j V_{gj}y_j)$, and output $r$ adds the gates in
a list $L_r$. The proof checks that each list has distinct indices and
that for every $r,i,j$, the coefficient
$\sum_{g\in L_r}U_{gi}V_{gj}$ equals $1$ if $i+j=r$ and $0$ otherwise.
These checks imply equality on every input by bilinear expansion. The size
13 witness uses the symmetric Montgomery formula, and the size 22 witness
uses a Chinese remainder construction. The generic circuit builder and
soundness theorem are in [Mul6/Core.lean](MulMCFiniteLadder/Mul6/Core.lean),
and the symmetric size 13 circuit and its proof are in
[Mul5/Floor.lean](MulMCFiniteLadder/Mul5/Floor.lean).

## 5. Theorem-to-Lean concordance

All declaration names in the table are in namespace `MulMCFiniteLadder`
and are exported by [Solution.lean](Solution.lean).

| Product | Lower bound for `MCCircuit` | Lower bound for `B2Circuit` | Upper bound for `MCCircuit` | Proof assembly |
|---|---|---|---|---|
| `Mul_{4,5}` | `mul_4_5_mc_ge_11` | `mul_4_5_b2_nl_ge_11` | `mul_4_5_mc_le_12` | [Mul45/Floor.lean](MulMCFiniteLadder/Mul45/Floor.lean) |
| `Mul_5` | `mul_5_mc_ge_12` | `mul_5_b2_nl_ge_12` | `mul_5_mc_le_13` | [Mul5/Floor.lean](MulMCFiniteLadder/Mul5/Floor.lean) |
| `Mul_{5,6}` | `mul_5_6_mc_ge_13` | `mul_5_6_b2_nl_ge_13` | `mul_5_6_mc_le_16` | [Mul56/Floor.lean](MulMCFiniteLadder/Mul56/Floor.lean) |
| `Mul_6` | `mul_6_mc_ge_14` | `mul_6_b2_nl_ge_14` | `mul_6_mc_le_17` | [Mul6/Floor.lean](MulMCFiniteLadder/Mul6/Floor.lean) |
| `Mul_7` | `mul_7_mc_ge_16` | `mul_7_b2_nl_ge_16` | `mul_7_mc_le_22` | [Mul7/Floor.lean](MulMCFiniteLadder/Mul7/Floor.lean) |

`MulMCFiniteLadder.mul_mc_finite_ladder_master` bundles the 15
statements in [MulMCFiniteLadder.lean](MulMCFiniteLadder.lean).
[Audit.lean](Audit.lean) compares the separately loaded interface and
solution environments and checks the transitive foundations of these results.
[comparator.json](comparator.json) lists all 15 interface theorems and
enables Nanoda for Comparator runs.

## 6. Reproducing the audit

With the Lean toolchain and Mathlib revision pinned by this project, run

```sh
lake build Challenge && lake build --wfail MulMCFiniteLadder Solution Audit && lake env lean Audit.lean
```

The challenge contains one intentional proof placeholder per statement. The
audit checks all 30 shared definitions, including their inductive constructor
signatures, and all 15 theorem statements. It also checks the solution's
transitive dependencies against `propext`, `Classical.choice`, and
`Quot.sound`.

## 7. Reference

P. L. Montgomery, *Five, Six, and Seven-Term Karatsuba-Like Formulae*,
IEEE Transactions on Computers **54**(3), 362–369 (2005),
`doi:10.1109/TC.2005.49`.
