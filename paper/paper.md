# Lower Bounds for the Unrestricted Multiplicative Complexity of Binary Polynomial Multiplication

**Paul Miller**

## Abstract

For two binary polynomials with $n$ coefficients each, how many AND gates are needed to compute all $2n-1$ coefficients of their product? Allow free affine operations, arbitrary depth and unrestricted reuse of nonlinear intermediate values. We prove that $3m^2+17m+8\le n$ implies a lower bound of $2n+2m+1$ gates. Thus the excess above $2n$ is at least $(2/\sqrt3)\sqrt n-O(1)$. We track dimensions of spaces of Boolean functions through restrictions. Multiplication by $X^2+X$ removes the low-rank quadratic part of an entire space on a smaller product of subspaces. Keeping consecutive shifts of each earlier equation makes the cost of repeated restrictions quadratic in their number. A separate argument using the distribution of binary Hankel ranks gives a linear improvement in the leading coefficient at every fixed positive AND-depth. For five coefficients the unrestricted minimum is either 12 or 13. We give finite verification procedures for this and four neighboring products, and all five upper-bound tensors.

## 1. Introduction

Write $P_a=\mathbb F_2[X]_{<a}$. For positive $a,b$ let $\mathrm{Mul}_{a,b}$ take $(A,B)\in P_a\times P_b$ to the coefficient vector of $AB$ in $P_{a+b-1}$. Put $\mathrm{Mul}_n=\mathrm{Mul}_{n,n}$. The product is full, without reduction or carries. Throughout, “quadratic” means of Boolean degree at most two. We write $\mathbb F_2$ for the two-element field. We count multiplications of bits. Already the $2n-1$ independent output quadratics cost that many gates. The difficulty is to charge for additional computations when gates of high degree can cancel in the final answers.

**Theorem A (unrestricted).** For integers $m\ge0$ and $n\ge 3m^2+17m+8$,
$$
\mathrm{MC}(\mathrm{Mul}_n)\ \ge\ 2n+2m+1.
$$
In particular the lower bound is $2n+(2/\sqrt3)\sqrt n-O(1)$. There is a floor of $2n+1$ for $n\ge4$ and one of $2n+2$ for $n\ge69$ even by the separate small-slack argument. Sections 4 and 8 give stronger ranges for the second assertion.

**Theorem B (degree and depth).** Suppose a circuit for $\mathrm{Mul}_n$ uses $m$ ANDs, where $n\ge1$. Put $L=\lceil\log_2(n+1)\rceil$, $\Delta=m-(2n-1)+L$. If every wire has Boolean degree at most two, then
$$
 5^m 2^{2n+1}\le (3n+3)8^m.
$$
Without this degree hypothesis, at multiplicative depth $d$,
$$
 8^d(m+\Delta)\le 33^d\Delta,\qquad
 (2n)^{10}\le 2^{21d}\Delta^{10}.
$$
Here and below $m$ in a circuit-size statement counts gates. The parameter in Theorem A counts pairs of restrictions.

**Theorem C (finite products).** Both endpoints in each row are inclusive bounds. The lower endpoints also bound the number of nonlinear gates over the full binary Boolean basis.

| Lengths | Outputs | Lower | Upper |
|:---|---:|---:|---:|
| $4,5$ | 8 | 11 | 12 |
| $5,5$ | 9 | 12 | 13 |
| $5,6$ | 10 | 13 | 16 |
| $6,6$ | 11 | 14 | 17 |
| $7,7$ | 13 | 16 | 22 |

### Relation to earlier work

Winograd [Wi] studied field dependence in the arithmetic problem. Schnorr [Sc] developed the Boolean multiplicative-complexity model. Polynomial multiplication formulae and interpolation methods include the work of Montgomery [Mo], Cenk and Özbudak [CÖ], and Cenk and Hasan [CH]. We use Montgomery's 13-product formula at length five. An upper bound by products of linear forms is valid in our model. Proving optimality in that class alone would leave open the possibility of nonlinear feedback through later gates.

Gregory Morse [GM] established the unrestricted value nine at length four. His earlier five-coefficient interface gives 11 through 13. His repair note [GR] withdraws a step of a proposed exact lower bound of 13. We use no such step. Yuki Obuchi's length-five development [OM] records 11 through 13 unrestricted and 13 in the quadratic model. Slop Dealer [SD] gives 11 for the carryless five-coefficient problem. The nearby integer-product bound concerns a different function. Obuchi [OG] also gives a separation between unrestricted and quadratic circuits for a family of quadratic outputs. This makes the restriction on intermediate degrees substantive.

There is a qualification about the scale of Theorem A. Combining Obuchi's written additive-bound argument [OA] with Boyar and Find [BF, Corollary 2] appears to give $2n+\Omega(\log n)$ already. Indeed, let $s$ be the size and $r$ the dimension of the gate images modulo all quadratics. Then $r\le s-(2n-1)$. Obuchi proposes a simultaneous affine-product simulation of size at most $s-r+f(r)$ with
$$
 K=2r+3,\qquad D_r=(2K+1)(55^{2r}-1)/2,\qquad f(r)=\binom{D_r}{2}.
$$
Reduction modulo a degree-$n$ irreducible is linear and gives extension-field multiplication. For each nonzero output functional the scalar pairing is nondegenerate, since multiplication by any nonzero element is bijective. Its quadratic Boolean function is bent, as also follows from the bias computation in Section 2 applied after adding any linear form. Boyar and Find's bound on a quadratic circuit for this map exceeds $3.52n$ eventually. If $s<3n$, this forces $f(r)>0.52n$ and hence $r=\Omega(\log n)$ since $f(r)\le 2^{O(r+1)}$. For $s\ge3n$ the conclusion is immediate. This comparison is conditional on the written simulation argument. The unconditional square-root improvement below uses neither that simulation nor the coding bound of [BF].

**Authorship and verification.** Paul Miller developed these results with AI assistance in mathematical exploration, proof engineering and exposition. The companion Lean 4 developments mechanically verify the exact statements identified in Appendix B. The text gives independent derivations of several intermediate steps, notably a short proof of quadratic rigidity, a homogeneous recurrence argument and a smaller finite verification at length four. Computer-assisted finite calculations are identified explicitly. Kernel checking of the formal statements does not constitute independent human review of this manuscript.

## 2. Boolean functions, products and restrictions

### 2.1. Circuit conventions

An `MCCircuit` on $N$ bits is an ordered list of gates
$$
 z_i=L_i(x,z_1,\ldots,z_{i-1})R_i(x,z_1,\ldots,z_{i-1}),
$$
with arbitrary affine forms over $\mathbb F_2$ and affine readouts of all wires. Constants, XOR and fan-out are free. The length is `mcSize` and its minimum for a function $F$ is $\mathrm{MC}(F)$. We allow a gate to use the same input twice. We work in the algebra of functions on the Boolean cube, so $f^2=f$ pointwise. For example, $x_1x_2$ may feed a multiplication by $x_3+x_1$, producing a cubic plus $x_1x_2$. All later uses and cancellations are permitted. A bilinear algorithm restricts each product to a linear form in the first block times one in the second. Even a layer of arbitrary affine products can mix both blocks. The semantic condition `IsDeg2Program` requires every input and gate function to have degree at most two and allows many layers.

An input has depth zero. The depth of an affine form is the maximum depth in its mask, with empty maximum zero. A multiplication adds one to the larger operand depth. The value `mcCircuit_multDepth` is the maximum over **all** wires, including unused gates.

**Lemma 2.1 (full binary basis).** A circuit on the 16 binary truth tables with $s$ nonlinear tables has an equivalent multiplicative program of length exactly $s$.

*Proof.* For a table $T$, set $c=T(0,0)$, $a=T(1,0)+c$, $b=T(0,1)+c$, and $e=\sum_{u,v}T(u,v)$. Interpolation on four points gives $c+au+bv+euv$. Exactly eight choices have $e=1$. They depend on both inputs. Among the affine choices only XOR and its complement depend on both, which explains the essential-input and linearity tests in `B2Circuit`. Maintain each old wire as an affine form in primary inputs and translated products. Substitute the two stored forms into the affine part and append their product precisely if $e=1$, extending old masks by zero. Store the resulting form. Induction proves simultaneous agreement of all wires even when the two inputs coincide. Read out the selected forms. This preserves the nonlinear count exactly. $\square$

### 2.2. Quadratic algebra

Every Boolean function has a unique squarefree expansion $f(x)=\sum_S c_S\prod_{i\in S}x_i$. In fact $c_S=\sum_{T\subseteq S}f(1_T)$, since a proper subset contributes an even number of times on substitution. A directional difference $D_a f(x)=f(x+a)+f(x)$ lowers degree by at least one. A coordinate difference removes its variable from monomials containing it and kills the rest. Thus all third differences vanish exactly for degree at most two, the test in the formal interface.

For such an $f$, write
$$
 B_f(x,y)=f(x+y)+f(x)+f(y)+f(0),\qquad \rho(f)=\operatorname{rank} B_f.
$$
Expansion on monomials gives a bilinear alternating form, with upper triangular entries equal to the quadratic coefficients. Its kernel as a function of $f$ consists of affine functions. The polar of a product of linear forms $u,v$ is $uv^t+vu^t$ in column notation. Polar rank is subadditive. On an affine subspace of codimension $t$ it decreases by at most $2t$, since translation leaves it unchanged and in adapted coordinates restriction deletes $t$ rows and columns.

**Lemma 2.2 (normal form and bias).** Every quadratic has even polar rank $2r$ and, in suitable linear coordinates, equals $\sum_{i=1}^r x_i y_i$ plus an affine form. Its absolute bias $|\mathbb E(-1)^f|$ is zero or $2^{-r}$. A quadratic of rank $2r$ can be made constant on a linear subspace of codimension at most $r+1$.

*Proof.* For a nonzero form select vectors paired to one. Their span is nonsingular and splits off by subtracting the two pairings in the opposite basis positions. Iterate on the orthogonal complement. The remaining radical contributes no quadratic part. If a radical coordinate occurs linearly the bias cancels. Otherwise translate each pair to remove its two linear coefficients, leaving a possible constant. Each pair has absolute bias $1/2$, and independent pairs multiply biases. Finally set every $x_i$ to zero and kill the remaining linear form. $\square$

**Lemma 2.3 (quadratic-product rigidity).** If $u,v,uv$ are quadratic, one of $uv,uv+u,uv+v$ has polar rank at most two.

*Proof.* The four joint cells of $(u,v)$ have indicators
$$
 uv,\quad u+uv,\quad v+uv,\quad 1+u+v+uv.
$$
All are quadratic. If one of the first three vanishes we are done. Otherwise if all three had rank at least four, each would have density at least $(1-1/4)/2=3/8$ by Lemma 2.2. They are disjoint and $9/8>1$. $\square$

In particular a quadratic of rank at most two is an affine function plus a single product of linear forms. Lemma 2.3 shows that a quadratic-wire circuit can be flattened with at most one new affine product per gate. Induct on the gate list, retaining the old affine representations and adding the product for the corrected gate. This argument requires the three quadratic hypotheses at each use.

### 2.3. Measuring extra dimensions

Let $E$ be the input space, $\mathcal L$ its affine functions, $A=\mathcal L+\langle F_i\rangle$ and $W=\mathcal L+\langle z_i\rangle$. A gate sequence starts with $\mathcal L$ and appends products of members of the current span. It computes $F$ by affine readout exactly when $A\subseteq W$. If $r=\dim A-\dim\mathcal L$, a sequence of length $m$ then has
$$
 0\le\dim W-\dim A\le m-r.
$$
Conversely, omit a gate whenever its value is in the preceding span. Substitution into all later forms is affine and does not change their values. The resulting length is $\dim W-\dim\mathcal L$. We say $A$ is *closed at slack $s$*, written $\mathcal C_s(A)$, when no such generating sequence has $\dim W-\dim A\le s$. Thus $\mathcal C_s(A)$ proves a floor of $r+s+1$ gates.

For a quadratic space $A\supseteq\mathcal L$ put
$$
 V_R(A)=\langle f\in A:\rho(f)\le R\rangle,\qquad V=V_2(A).
$$
Every intermediate space $V\subseteq T\subseteq A$ is closed under products that land in $A$. Indeed, Lemma 2.3 corrects such a product by zero or one operand to an element of $V$. If $V\ne A$, induction prevents generation with zero slack. In any successful sequence the first gate outside $V$ is $g=uv\notin A$ with $u,v\in V$.

**Lemma 2.4 (drop by one).** Suppose $V\ne A$ and for each possible first exit there is an affine map $\phi:E'\to E$ with
$$
 A'=\mathcal L'+\phi^*A,\qquad \phi^*g\in A',\qquad \mathcal C_s(A').
$$
Then $\mathcal C_{s+1}(A)$ holds. For any affine map the implication $\mathcal C_s(A')\Rightarrow\mathcal C_s(A)$ holds independently of the first-exit hypotheses.

*Proof.* Pullback preserves products. The restricted sequence generates $W'=\mathcal L'+\phi^*W$ and covers $A'$. The induced map $W/A\to W'/A'$ is onto, proving the last assertion. In the first assertion the nonzero class of $g$ belongs to its kernel. Rank-nullity gives $\dim W'-\dim A'\le\dim W-\dim A-1$, a contradiction at slack at most $s+1$. No requirement that a particular gate index disappear is involved. $\square$

It suffices to make one of $u,v,u+v$ constant. In the third case $v=u+c$ implies $uv=(1+c)u$. The restricted values of the factors and of their product belong to $V_2(A')$ because pullback cannot raise polar rank.

## 3. Hankel masks and two annihilators

An output mask $h=(h_0,\ldots,h_{a+b-2})$ defines $q_h(A,B)=\langle h,AB\rangle$. Its polar matrix has off-diagonal blocks $H_h=(h_{i+j})_{0\le i<a,\,0\le j<b}$ and $H_h^t$, with zero diagonal blocks. Hence $\rho(q_h)=2\operatorname{rank} H_h$. Each anti-diagonal is nonempty and the supports are disjoint, so $\dim A-\dim\mathcal L=a+b-1$. On a product $U\times V$ the same formula uses the restricted pairing. We use $A,B$ for input polynomials inside a pairing. When discussing gate spans, $A$ instead denotes the space of outputs and affines from Section 2.3.

**Lemma 3.1 (span bound).** For $0\le r<\min(a,b)$ the binary span of masks of Hankel rank at most $r$ has dimension at most
$$
 D(r)=2^{r+1}+r-2.
$$

*Proof.* Let $N=a+b-2$ and $S_j$ be the homogeneous binary forms of degree $j$ in $X,Y$ over $\mathbb F_2$. Regard $h$ as a functional on $S_N$ by $h(X^iY^{N-i})=h_i$. Let $I_j$ be the left kernel of $(f,g)\mapsto h(fg)$ on $S_j\times S_{N-j}$ and $b_j=j+1-\dim I_j$. Transposition gives $b_j=b_{N-j}$. If $I_j\ne0$ and $j<N$, then $XI_j+YI_j\subseteq I_{j+1}$ has dimension at least $\dim I_j+1$. Choose a basis with distinct leading $X$-exponents. The $Y$ multiples retain these exponents and the $X$ multiple of the largest adds one new exponent. Thus once the first kernel appears the ranks are nonincreasing.

Here $b_{a-1}\le r$. If $I_r=0$, then $b_r=b_{N-r}=r+1$. Since $r\le a-1\le N-r$, a decrease to $r$ would force a nonzero kernel and preclude recovery. So $I_r$ contains some nonzero $f$. Its dehomogenization $f(X,1)$ has degree at most $r$ and divides
$$
 P_r(X)=\prod_{j=1}^r (X^{2^j}+X).
$$
Indeed an irreducible of degree $e$ divides every factor with $e\mid j$, by Frobenius in its residue field, supplying at least $\lfloor r/e\rfloor$ copies. The degree of $P_r$ is $2^{r+1}-2$. Homogenize it to its own degree and multiply by $Y^r$. The resulting fixed form $G$ of degree $D(r)$ is divisible by every such $f$, including its possible factors $Y$. If $D(r)\le N$, all the masks annihilate $G S_{N-D(r)}$, of dimension $N-D(r)+1$ since multiplication by $G$ is injective. Taking the annihilator proves the assertion. For $D(r)>N$ the ambient dimension suffices. This includes $r=0$ with the empty product. $\square$

The distinction between the span in Lemma 3.1 and a subspace *all* of whose members have small rank will matter in Section 5.

For $U\subseteq P_a$ a linear space write
$$
 U^{(s)}=\{A:\deg A<a-s,\ X^i A\in U\ (0\le i\le s)\}.
$$
Include zero throughout. These are genuine polynomial shifts. No leading coefficient may be truncated. Set
$$
 J=X^2+X,\qquad \Lambda=J(X^4+X)=X^6+X^5+X^3+X^2.
$$

**Lemma 3.2 (local annihilators).** For the pairing $(A,B)\mapsto h(PAB)$ on $U\times V$, where $P$ is fixed and products fit the coefficient range, the following implications hold.

* Rank at most one implies $h(PJAB)=0$ on $U^{(2)}\times V^{(1)}$.
* Rank at most two implies $h(P\Lambda AB)=0$ on $U^{(6)}\times V^{(2)}$.

Both statements allow interchanging the sides.

*Proof.* Take $(r,s)=(1,2)$ or $(2,6)$. For fixed $A\in U^{(s)}$, $B\in V^{(r)}$ the matrix $[h(PX^{i+j}AB)]_{0\le i\le s,\,0\le j\le r}$ has rank at most $r$ by restriction. A column dependence gives a nonzero $f$ of degree at most $r$ with $h(PX^i fAB)=0$ for all $0\le i\le s$. As above, $f\mid P_r$, with $P_1=J$, $P_2=\Lambda$. Take the linear combination given by $P_r/f$, of degree at most $s$. This is the desired identity. $\square$

For perspective, if a general input subspace $K$ has codimension $t$, its two coordinate sections $U,V$ have codimensions $s_a,s_b\le t$. The masks that become affine on $K$ annihilate $UV$. For nonzero spaces the span of products has dimension at least $\dim U+\dim V-1$. In degree-echelon bases take the products of the first vector on the left with every vector on the right, then the remaining left vectors with the last right vector. Their leading degrees strictly increase. This bounds the kernel dimension by $s_a+s_b$. Similarly $U^{(i)}$ has codimension at most $i+(i+1)s_a$ by counting equations. Lemma 3.2 makes every mask of restricted polar rank at most two annihilate $JU^{(2)}V^{(1)}$. When $3s_a+2<a$ and $2s_b+1<b$, their span therefore has dimension at most $3s_a+2s_b+3\le5t+3$. We next keep the actual equations in this argument.

## 4. The alternating ideal shifts

We give the induction in full, including the terminal restriction. It is essential to distinguish the two costs of an ordinary step from the cost of terminating.

### 4.1. The state of the induction

The input domain at a node is $U\times V$. The original inputs there are $J^\alpha A,J^\beta B$, so the output quadratics are $h(J^{\alpha+\beta}AB)$. On the first side store a degree loss $d\ge2\alpha$ and a list $(\ell_i,e_i)$ of linear functionals on $P_a$ and nonnegative integers. They specify
$$
 \deg A<a-d,\qquad \ell_i(X^j A)=0\quad(0\le j\le e_i).
$$
Initially $d=0$ and the list is empty. Always $e_i\le d$. Use separate data for the second side with $b,\beta$. If the list length is $l$ and $c=\sum_i(e_i+1)$, then $\dim U\ge a-d-c$. A shift allowance $s$ increases $d$ and every $e_i$ by $s$, increasing $c$ by $sl$. The new domain lies in $U^{(s)}$ since a further shift of at most $s$ satisfies each original equation. Multiple allowances add. In particular one old equation with shifts through $i$, followed by shifts through $j$, needs only $i+j+1$ distinct shifts.

An ordinary step specifies $(s_A,s_B)=(2,1)$ or $(1,2)$. Apply these allowances and multiply the side with allowance two by $J$ in the map back to the current domain. The corresponding exponent increases by one. Lemma 3.2 and polar rank doubling make every member of $V_2(A_{\rm cur})$ affine on this new box. For a first exit $uv$, write the restricted $u$ as $\ell_A(A)+\ell_B(B)+c_0$. Extend each functional from its current side to the full coefficient space by extending a basis. Append $(\ell_A,0)$ and $(\ell_B,0)$ on their respective sides. Now $u$ is constant and $v$ affine. The restricted product is affine. On each side the exact stored update with allowance $s$ is
$$
 (d,l,c)\ \longmapsto\ (d+s,\ l+1,\ c+sl+1).
$$
Even a zero equation is charged. Every product still fits the original degree range because the side carrying the new factor $J$ reserved two degrees.

### 4.2. Termination and nondegeneracy

**Lemma 4.1 (terminal box).** Suppose the remaining allowances $(2,1)$ followed by $(2,6)$, with no new equations, leave positive dimension on each side by the bound $d+c$. Then the current space satisfies $\mathcal C_1$.

*Proof.* Take the first box with allowances $(2,1)$ and pull back by $(JA,B)$ as above. On it $V_2$ is affine. Take nonzero $A_*,B_*$ in the further spaces with allowances $(2,6)$. Define the functional on masks
$$
 \psi(h)=h(J^{\alpha+\beta+1}\Lambda A_*B_*).
$$
The polynomial is nonzero since the polynomial ring is a domain. It fits because the second allowance reserves six degrees on the right. More explicitly, $J^\alpha JA_*$ has degree less than $a$ and $J^\beta\Lambda B_*$ has degree less than $b$. Some coefficient mask $h_*$ therefore gives $\psi(h_*)=1$. Every mask of polar rank at most four on the first box gives zero by Lemma 3.2 with sides exchanged. In particular the original $V_2$ is proper, for otherwise $q_{h_*}$ would be affine on the first box.

After any first exit, impose just the single linear equation killing the linear part of $u$ on the first box. This last space need not be a product. The exit becomes affine. A mask of polar rank at most two there had rank at most four on the box, by interlacing. Thus $\psi$ kills all such masks, including every mask representing an affine function there. Consequently $q_{h_*}$ cannot be in their span modulo affine functions. This proves $\mathcal C_0$ there. Apply Lemma 2.4. $\square$

**Lemma 4.2 (schedule).** Start with any state. Run the numerical update of Section 4.1 for a list of $j$ ordinary steps, then charge an additional $4(l+1)$ on the left and $7(l+1)$ on the right to the respective final $d+c$. If both totals are strictly below their input lengths, the starting space satisfies $\mathcal C_{j+1}$.

*Proof.* The final costs are the allowances in Lemma 4.1, proving the empty-list case. For a nonempty list the first shifted box has positive dimensions, since costs never decrease. The old $V_2$ becomes affine on it, while the product of any two nonzero side vectors times the accumulated power of $J$ has a nonzero coefficient. That coefficient defines a nonzero bilinear pairing and hence a nonaffine output on the box. This proves properness before choosing a first exit. Append the two equations dictated by that exit. The remaining schedule fits by the numerical recurrence, regardless of their coefficients. Induction gives $\mathcal C_j$ for the new space and Lemma 2.4 gives $\mathcal C_{j+1}$ at the parent. $\square$

### 4.3. Exact arithmetic and proof of Theorem A

From the empty lists, ordinary step $i$, numbered from one, charges $1+i s_i$ per side. The terminal charges are $4(j+1)$ and $7(j+1)$. Thus $j$ steps give a floor of $a+b+j+1$ whenever the costs fit. For $j=2m$, repeat $(1,2),(2,1)$ in that order. The charges at $2i-1,2i$ sum to $6i+1$ on the left and $6i$ on the right. Including the terminal charges gives
$$
 C_A=3m^2+12m+4,\qquad C_B=3m^2+17m+7.
$$
Hence $n\ge C_B+1$ suffices. For example one pair spends $2+5$ on the left and $3+3$ on the right before the terminal cost. The terminal charges are 12 and 21, making the totals 19 and 27. At $n=28$ the resulting floor is 59. This proves the exact assertion. For $n\ge8$ choose $m=\lfloor(\sqrt{12n+193}-17)/6\rfloor$. Indeed $12(3m^2+17m+8)+193=(6m+17)^2$. Rounding down decreases $2m$ by less than two. Consequently the proved bound is greater than $2n+(2/\sqrt3)\sqrt n-20/3$. For each fixed $k$ take $m=\lceil\max(0,k-1)/2\rceil$ to obtain the eventual $2n+k$ floor. Lemma 2.1 transfers each unrestricted assertion.

For comparison, $j$ repetitions of $(2,1)$ cost $j^2+6j+4$ and $(j^2+17j)/2+7$. At $j=1$ the strict inequalities hold for $n\ge17$. The improvement in the leading square-root coefficient comes from balancing the two weighted shift sums. The change from iterated exponential costs to quadratic costs comes earlier, from preserving consecutive families of equations.

## 5. Rank-bounded matrix spaces

**Theorem D (Hankel and Toeplitz subspaces).** For positive $p,q$ and $0\le r<\min(p,q)$ the maximum dimension of a subspace of $p\times q$ Hankel matrices of rank at most $r$ over any prime field is $r$. The same holds for Toeplitz matrices. The attaining examples work over every field. The square Hankel theorem and finite-field construction are due to Roy Meshulam [Me, 1995, pp. 73–76]. We give the rectangular version.

*Proof.* Write $F$ for the base field and $e=p+q-1-r\ge\max(p,q)$. Take a degree-$e$ extension $K=F(\theta)$ and any nonzero linear functional $\lambda:K\to F$. For a prime field of order $l$, the roots of $Z^{l^e}-Z$ in a splitting field form a field with $l^e$ elements by Frobenius and separability. An element of degree $e$ exists since elements of smaller degree belong to the union of the root sets of $Z^{l^j}-Z$ for $1\le j<e$, of total size at most $\sum_{j=1}^{e-1}l^j<l^e$. This also supplies the extensions used elsewhere below.

Use the masks $h_i=\lambda(\gamma\theta^i)$ for $\gamma\in K$. For $\gamma\ne0$ the pairing $\lambda(\gamma xy)$ is nonsingular on $K\times K$. For $x\ne0$ one can choose $y$ to make $\gamma xy$ any prescribed element. Restrict the two sides to spans of the first $p$ and $q$ powers, starting at one. The right orthogonal complement of the left span has dimension $e-p$, so restricted rank is at least $q-(e-p)=r+1$. Its matrix is Hankel. This proves injectivity in $\gamma$ and produces an $e$-space disjoint except at zero from every space in the theorem. The ambient dimension $p+q-1$ gives the bound. Masks supported on indices $0,\ldots,r-1$ have only their first $r$ rows possibly nonzero and attain it. Row reversal gives entries $h_{p-1-i+j}$ and preserves dimension and rank. $\square$

**Example 5.1 (the kernel block over the binary field).** Let $E_{ii}$ be a matrix unit with indices starting at zero, and let $J_5$ be all ones. The two Hankel masks $100000001$ and $111111110$ in increasing index order give
$$
 U=\begin{pmatrix}1&0&0&0&0\\0&0&0&0&0\\0&0&0&0&0\\0&0&0&0&0\\0&0&0&0&1\end{pmatrix},
 \qquad
 V=\begin{pmatrix}1&1&1&1&1\\1&1&1&1&1\\1&1&1&1&1\\1&1&1&1&1\\1&1&1&1&0\end{pmatrix}.
$$
Here $U=E_{00}+E_{44}$, $V=J_5+E_{44}$ and $U+V=J_5+E_{00}$. All have rank at most two by subadditivity, and $U$ has rank two. Yet $Ue_1=0$ and $e_1^tVe_1=1$. In coordinates splitting off the nonsingular part of $U$, the block $B_{22}$ of the second matrix need not vanish. This is a counterexample to extending the block step in Flanders [Fl] beyond its field-size hypothesis, leaving the dimension theorem intact.

## 6. Small slack and arbitrary affine restrictions

We give the independent argument behind the threshold 69 and the older recurrence for eventual slack. Section 8 deals with the endpoint four.

### 6.1. A one-slack criterion

**Lemma 6.1.** Let $R\ge4$ and $T=V_R(A)\ne A$. Suppose that for each $u,v\in V$ one of $u,v,u+v+1$ has rank at most $R-4$. Then $\mathcal C_1(A)$ holds.

*Proof.* If a sequence existed, its first exit $g=uv$ would force $W=A+\langle g\rangle$. We show $T+\langle g\rangle$ is closed under products landing in $W$, which contradicts generation since it meets $A$ in $T$.

If $g$ is quadratic, write $g=g_0+\delta$ by Lemma 2.3 with $\rho(g_0)\le2$ and $\delta\in V$. Any rank-at-most-two element of $W$ lies in $V$ or differs from $g_0$ by a rank-at-most-four element of $A$. Thus $V_2(W)\subseteq T+\langle g\rangle$ and closure follows from rigidity.

Suppose $g$ has degree above two. For $x,y\in T$ and $f\in A$ it suffices to verify both implications below.
$$
 \begin{array}{lll}
 \mathrm{F}:&(x+g)y=f&\Longrightarrow f\in T,\\
 \mathrm{L}:&g+xy=f&\Longrightarrow f\in T .
 \end{array}
$$
Indeed $xy\in A$ is covered by rigidity. Two operands containing $g$ reduce to one by $(x+g)(y+g)=(x+g)(x+y+1)$. If $(x+g)y=f+g$, replacing $y$ by $y+1$ yields $f+x$.

For F, $f(1+y)=0$. If $\rho(f)\ge6$, any quadratic $z$ with $fz=0$ equals zero or $1+f$. To see this, use normal coordinates for $f$. A coefficient of the quadratic part of $z$ on two variables that are not a matched pair is zero. Multiply those two variables by a disjoint matched pair and inspect that quartic coefficient of $fz$. There is always such a pair and it is the only matched pair in the four-set. The coefficient on the union of two matched pairs says their two coefficients in $z$ are equal. Hence $z$ differs from a multiple of $f$ by an affine form. Since $f(1+f)=0$, subtract that multiple of $1+f$ instead. A remaining affine annihilator must vanish, by inspecting the cubic made from each variable and a disjoint pair, then the constant multiplier. Applying this to $1+y$ gives $y=1$ or $y=f$. The first would make $g$ quadratic and the second gives $f\in T$. Smaller ranks are already covered.

For L choose the indicated low-rank $w$. On a subspace of codimension at most $(R-4)/2+1$ it becomes constant by Lemma 2.2. There $g$ is zero or one of the restricted operands $u,v$, by idempotence. Thus $xy=f+g$ restricts to a quadratic. Lemma 2.3 on that subspace gives a correction by zero, $x$ or $y$ of restricted rank at most two. Lift it, using the chosen representative of the restricted $g$ in $V$. The corrected $f$ belongs to $A$ and has rank at most $2+2((R-4)/2+1)=R$. Undo both corrections inside $T$. $\square$

### 6.2. Why the direct recurrence grows rapidly

After a codimension-$t$ affine restriction the masks becoming affine have dimension at most $D(t)$. Modulo new affines the rank-at-most-$2j$ span has dimension at most $D(t+j)$, whenever $t+j<n$. Both follow by interlacing and Lemma 3.1. In particular every member of the new $V$ has polar rank at most $2D(1+t)$ by taking a basis from the low-rank generators. Making a factor constant now costs at most $D(1+t)+1$ equations. This gives the stored recurrence
$$
 t_0=0,\qquad t_{i+1}=t_i+D(1+t_i)+1 .
$$
For a target $2n+k$ take $t=t_k$, $b=D(1+t)+2+t$ and
$$
 n\ge\max\left\{b+1,\left\lfloor\frac{D(t)+D(b)+3}{2}\right\rfloor\right\}.
$$
Indeed $2n-1-D(t)>D(b)$, so throughout this range of codimensions the rank span with cutoff $2D(1+t)+4$ is proper. At level $k$ apply Lemma 6.1 with this cutoff. Proceed backwards, applying Lemma 2.4 at each earlier level with the factor just made constant. This yields $\mathcal C_{k+1}$ at the root and hence $2n+k$. The first costs $t_1=4$, $t_2=72$ illustrate what Section 4 avoids.

### 6.3. A uniform hyperplane argument

**Lemma 6.2.** For $a,b\ge8$, $a+b\ge135$, the full product and each of its affine hyperplane restrictions satisfy $\mathcal C_1$.

*Proof.* Use on each input the following eight coordinates. Take the value and first coefficient in a local expansion at each of $0,1,\infty$, and the two binary coordinates of the residue modulo $X^2+X+1$. At infinity take the first two coefficients of $X^{a-1}A(1/X)$ or its length-$b$ counterpart. They can be prescribed independently. After fixing the two leading coefficients, the remaining terms can realize arbitrary residues modulo $X^2,(X+1)^2,X^2+X+1$ by the Chinese remainder theorem, since at least six coefficients remain.

The same eight functionals on the product produce three independent two-bit blocks and one field block. With coefficients $c,d$ a rational block has pairing matrix $\left(\begin{smallmatrix}c&d\\d&0\end{smallmatrix}\right)$ by the product rule modulo the square of the local parameter. The field block is $(x,y)\mapsto\lambda(xy)$ over $\mathbb F_4$ and has binary rank two when $\lambda\ne0$. The eight masks are independent and each has Hankel rank at most two. Since $D(2)=8$, they span every such mask. In this description the pairing ranks of disjoint blocks add.

Let the hyperplane have normal $h$. A loss of polar rank requires $h$ in the image of the original polar form. Otherwise its radical contains a vector outside the hyperplane direction, and each vector can be moved into that direction without changing pairings. Thus an original rank-two polar can vanish only if $h$ lies in its support. The only such nonzero masks before restriction are the three rational value masks. Their supports are disjoint, so at most one independent mask becomes affine.

Each generator of the restricted $V$ lifts to pairing rank at most two. A rank-two pairing is either two rational values, one derivative block possibly with its value, or one field block. For the last two kinds to enter $V$, $h$ must be supported on that single block. Thus at most one block can supply anything beyond value masks. If it is rational, the polar rank in that block on the hyperplane is at most two, since its four variables are subject to a nontrivial equation. The two other values contribute at most four more. If it is the field block, its restricted polar contributes at most two. Among $u,v,u+v+1$ choose a representative with at most two rational values, possible since the only three-bit vector of weight three cancels with itself. The same bound holds without an extra block or without a hyperplane. Hence the low-rank choice in Lemma 6.1 costs at most six.

Finally $V_{10}$ modulo affines has dimension at most $D(6)=132$, while the restricted output dimension is at least $a+b-2\ge133$. Apply Lemma 6.1 with $R=10$. $\square$

**Proof of the floor at 69.** For the original full square problem the rank-one Hankel masks are spanned by the three rational evaluations, by independence and $D(1)=3$. Among the three factor choices select one using at most two places. Simultaneous reversal interchanges zero and infinity, and substitution $X\mapsto X+1$ interchanges zero and one. Both act invertibly on inputs and outputs, so we may use the places zero and infinity. For one place fix $A_0$, for two fix $A_0$ and $B_{n-1}$. The chosen function is now affine. Impose the kernel of its linear part if needed. Before that last equation the variable product is, up to a coefficient shift and affine functions, a product of lengths $(n-1,n)$ or $(n-1,n-1)$. With no places use the original lengths. The smallest sum is $2n-2\ge136$ at $n\ge69$. Lemma 6.2 supplies $\mathcal C_1$ after restriction, and Lemma 2.4 gives $\mathcal C_2$ initially. The floor is $(2n-1)+3=2n+2$. $\square$

## 7. Hankel rank distribution, codes and depth

### 7.1. A two-type count

**Lemma 7.1 (Daykin [Da]).** For an $n\times n$ binary Hankel matrix, call the mask type II if the last unit vector belongs to its column space, and type I otherwise. For $n\ge1$ the counts are

| Rank | Type I | Type II |
|:---|---:|---:|
| $0$ | $1$ | $0$ |
| $1\le k<n$ | $2\cdot4^{k-1}$ | $4^{k-1}$ |
| $n$ | $0$ | $4^{n-1}$ |

All higher counts vanish. In particular there are $4^r$ masks of rank at most $r<n$.

*Proof.* Border a symmetric matrix $H$ by a column $c$, its transpose and a corner bit $y$. For $c=Hu$, subtract the corresponding combination of old columns and rows. The remaining corner is $y+u^tc$. If zero the rank stays and the new last unit vector is outside the image, since $(u,1)$ is in the kernel. If one the rank rises by one and the vector is in the image. When $c$ is outside the image, some $z\in\ker H$ pairs to one with $c$ by symmetry. The new matrix sends $(z,0)$ to the last unit vector. Its kernel consists of $(w,0)$ for $w\in\ker H\cap c^\perp$, giving a rank increase of two.

For a Hankel extension, $c_i=h_{n+i}$ with only $c_{n-1}$ free. If $w\in\ker H$ has last coordinate zero, shifting $w$ down one position produces $Sw$ with
$$
 HSw=(c^tw)e_{\rm last}.
$$
For type I this forces $c^tw=0$. The kernel contains a vector with last coordinate one, and choosing the free bit to pair to zero with that vector gives exactly one $c$ in the image. For singular type II every kernel vector has last coordinate zero. If either $c$ were in the image, the shift identity would make the nonzero kernel invariant under $S$. Shifting any nonzero member until its first nonzero bit reaches the last position contradicts the zero last coordinate. For full rank both columns are possible.

Write $I_k,J_k$ for old counts at size $n$ and $I'_k,J'_k$ for the new counts. Set missing subscripts to zero and $F=J_n$. The transitions just proved yield
$$
 \begin{aligned}
 I'_k&=I_k+2F\, [k=n],\\
 J'_k&= I_{k-1}+2I_{k-2}+4J_{k-2}+2F\, [k=n+1]
 \quad(0\le k\le n+1).
 \end{aligned}
$$
The Lean interface indexes a square of size $n$ by $n-1$. The index $k-2$ in this range never includes the old full rank. Start with $I_0=J_1=1$ at size one. The first line supplies the type-I row immediately. For $k=1$ the second gives one when $n\ge1$ and $k<n+1$. For $2\le k\le n$ it gives $2\cdot4^{k-2}+2\cdot4^{k-2}=4^{k-1}$, using $2I_0+4J_0=2$ at $k=2$. At $k=n+1$ it gives $2\cdot4^{n-1}+2F=4^n$, including $n=1$. Summing the geometric progression proves the cumulative formula. $\square$

### 7.2. A weight enumerator

**Lemma 7.2 (MacWilliams moment [Ma]).** For any linear map $T:D\to\mathbb F_2^m$ from a finite binary vector space,
$$
 \sum_{h\in D}4^{-\mathrm{wt}(Th)}\ \ge\ |D|(5/8)^m.
$$

*Proof.* For one bit $b$, $4^{-b}=(5+3(-1)^b)/8$. Multiply these expressions and sum over $h$. Each character sums to $|D|$ or zero, the latter by pairing terms under translation by an element with character $-1$. All coefficients are nonnegative. Keeping the empty character gives the result. This proof includes the multiplicity of every fiber, even for noninjective maps. $\square$

Apply the flattening of Lemma 2.3 to a quadratic-wire circuit. For each output choose one affine-plus-product expression in the common list of at most $m$ products, padding by zeros. The mask $h$ combines the product coefficients linearly into $Th$. Each selected product has polar rank at most two, so $\operatorname{rank}H_h\le\mathrm{wt}(Th)$. This implies injectivity as well. By Lemma 7.1,
$$
 \sum_h4^{-\operatorname{rank}H_h}
 =1+\frac34(n-1)+\frac14=\frac{3n+2}{4}\le\frac{3n+3}{4}.
$$
Thus $2^{2n-1}(5/8)^m\le(3n+3)/4$, proving the stated integer inequality. The direct sum saves one in the numerator compared with the audited estimate obtained by cumulative summation. Taking logarithms gives
$$
 m\ge\frac{2n+1-\log_2(3n+3)}{3-\log_2 5},
 \qquad \frac{2}{3-\log_2 5}=2.94953969\ldots .
$$
For the integer linear version use $5^m2^{2n-1}\le 2^L8^m$, raise to power 87 and use $2^{202}\le5^{87}$, which gives $174n\le59m+87(L+1)$.

### 7.3. Removing a layer without assuming quadratic wires

**Lemma 7.3 (restricted layer).** Suppose wires of depth through $j$ have become affine on a linear subspace of codimension $t$. Write $S$ for the number of gates through that depth, $b$ for the next layer size, and $h'=m-S-b$ for the number above it. Then
$$
 5^b2^{2n+1}\le(3n+3)4^b4^t2^{m-S}.
$$

*Proof.* In the given output expressions set the $h'$ higher gate coefficients of the output combination equal to zero. These are homogeneous equations on the output masks. The resulting space $D$ has dimension at least $2n-1-h'$. They cancel the actual higher gates, of whatever degree. On the restricted subspace every operand in the next layer is affine. Let $Th$ denote the next-layer coefficients. Polar interlacing gives
$$
 2\operatorname{rank}H_h\le 2\mathrm{wt}(Th)+2t\qquad(h\in D).
$$
Apply Lemma 7.2 on $D$ and bound its sum by $4^t$ times the full rank sum. This gives $2^{2n-1-h'}(5/8)^b\le4^t(3n+3)/4$. Use $8^b2^{h'}=4^b2^{m-S}$. This derivation handles a kernel of $T$ by summing over masks. The formal cumulative estimate is used for $t<n$. $\square$

**Proof of Theorem B.** Write $S_j$ for the cumulative number through layer $j$. Starting at $S_0=0$, make wires affine through successive layers. On the current subspace impose the vanishing of the linear part of the left operand of each next-layer gate. The left operand becomes constant, so the gate becomes affine, at cost at most one equation per gate. The codimension at step $j$ is at most $S_j$.

With $b=S_{j+1}-S_j$ and $t\le S_j$, Lemma 7.3 yields
$$
 (5/4)^b\le 2^{\Delta+S_j}
$$
by $3(n+1)\le 4\cdot2^L$ and $2t-S_j\le S_j$. Since $2^8 4^{25}\le5^{25}$, we have $8b\le25(\Delta+S_j)$, or
$$
 8(S_{j+1}+\Delta)\le33(S_j+\Delta).
$$
Iteration to $S_d=m$ proves the master inequality.

For completeness, the condition $t<n$ in the formal path causes no gap. We have $m\ge2n-1$ and $d\ge1$. If $m\ge3n$, already $8m\le25\Delta$. Otherwise, under failure of the master inequality, put $R=33/8$. Then $R^{d-1}\Delta<(m+\Delta)/R<n+\Delta$. At each $j<d$ the induction gives $S_j+\Delta\le R^j\Delta<n+\Delta$, so the next application has $t<n$.

For a depth cap $d\ge1$ put $U=33^d$, $V=8^d$. Monotonicity in the cap and substitution of $\Delta$ give
$$
 2(U-V)n\le (U-2V)m+(U-V)(L+1).
$$
The leading coefficient for $m$ is $2+2/(R^d-2)$. Since $(L+1)/n\to0$, eventually $(U-V)(L+1)\le Vn$, giving $m\ge(2+c_d)n$ with $c_d=1/(R^d-2)>0$. Finally $2n\le m+\Delta$, and $33^{10}=1531578985264449<2^{51}$, so $R^{10}<2^{21}$. Raise the master bound to power ten to get the last assertion of Theorem B. If $m\le2n+O(\sqrt n)$, then $\Delta=O(\sqrt n)$ and logarithms give $d\ge(5/21)\log_2 n-O(1)$. $\square$

## 8. Finite products

The remaining lower bounds are computer-assisted. We specify the finite calculations in terms of ordinary binary linear algebra. The following sections give the predicates, input sets and coverage counts. Appendix A supplies all auxiliary normal lists and upper-bound tensors. The direct algorithms specify the calculations independently of the representation of the formal certificates. Their exhaustive versions can be much slower than the certified checks.

### 8.1. A test for one extra dimension

Identify a quadratic modulo affines with its alternating matrix, or equivalently its mask of unordered pairs of distinct input indices. Let $Q=A/\mathcal L$ under this identification. Write $Q_*$ for the span of the elements of $Q$ of rank at most two. In calculations, lift a mask by taking its squarefree homogeneous quadratic. On restriction use substitution and discard constant and linear terms **only after** multiplication or substitution has been performed. For an arbitrary Boolean function $f$, let $[f]_j$ denote its degree-$j$ term.

**Lemma 8.1 (one-slack test).** Suppose $Q_*\ne Q$. For each first exit $g=uv\notin A$, $u,v\in V$, it suffices to find a subspace $W_g$ containing $V$ and $g$, missing at least one element of $A$, and closed under products landing in $A+\langle g\rangle$. Then $\mathcal C_1(A)$ holds.

*Proof.* At slack one the final space must be $A+\langle g\rangle$. All gates through the exit lie in $W_g$, and closure puts every later gate there, contradicting readout. $\square$

Call this sufficient condition *one-slack sealing*. Here is a complete finite specification. Represent a function in $d$ variables by its $2^d$ values in lexicographic bit order. Multiplication is bitwise AND, addition is bitwise XOR. Spans, membership and intersection are over $\mathbb F_2$. Use Gaussian elimination to discard dependent vectors when forming a basis.

```
Seal(A):
    V = span(affines, lifts of all rank <= 2 masks in Q)
    if V == A: return false
    for each 2-plane of V modulo constants:
        choose basis lifts u,v and put g = u*v
        if g belongs to A: continue
        B = span(A,g)
        W = span(V,g)
        repeat:
            D = W
            for each nonzero x of W modulo constants (one lift):
                K = kernel of (y in W -> x*y modulo B)
                D = span(D, x*y for y in a basis of K)
            if A is contained in D: return false
            if D == W: break
            W = D
    return true
```

Here $D=W$ in an assignment means a copy. To form the kernel, row-reduce a basis for $B$, reduce the products of $x$ with each basis vector of $W$ modulo those rows and find all linear dependencies of the reduced columns. Use the corresponding combinations of the basis of $W$ as the kernel basis. Enumerate planes by taking $0<u<v<u\mathbin{\mathrm{xor}}v$ in binary basis coordinates, or by row reduction. Changing basis or adding constants changes $uv$ by an element of $V$ since $u^2=u$ and $v^2=v$. Dependent operands modulo constants cannot exit. Replacing $x$ by $x+1$ adds $y$ in $W$, and zero or one as $x$ needs no test. The map defining $K$ is linear, so its basis suffices. Each strict iteration increases dimension. The terminal space is the least eligible closed space by induction on the iterations. Thus the test is equivalent to the condition of Lemma 8.1. In particular a proved certificate of that condition also determines the answer of this direct algorithm.

### 8.2. An independently enumerable base case at four

Use the seven masks in increasing coefficient order, with $Q_*$ generated by the evaluations at $0,1,\infty$. Put $T/\mathcal L=\{h:h_2=h_4\}$ inside $Q$. It contains $Q_*$ and misses the unit mask at index two. The following finite calculation proves $\mathcal C_1$ and gives a small example of how to replace the general closure loop.

For a quadratic exit, Lemma 2.3 lets us replace it by an outside rank-two matrix $z$ modulo $V$. Write $\mathcal R$ for all nonzero alternating matrices $ab^t+ba^t$ on eight bits with $0<a<b<a\mathbin{\mathrm{xor}}b<256$. These are exactly the rank-two matrices, once each, because the matrix determines its image plane. For $z\in\mathcal R\setminus Q$ compute
$$
 d_z=\dim\langle M\in Q:M\in\mathcal R\ \text{or}\ M+z\in\mathcal R\rangle.
$$
The dimensions $3,4,5$ occur respectively $10678,84,30$ times, exhausting $10795-3$ possibilities. Hence the rank-two span in $Q+\langle z\rangle$ is proper, since its dimension is at most $1+d_z<8$. Closure under products follows from Lemma 2.3 and the span contains the exit.

For nonquadratic $g$ use $T+\langle g\rangle$. It remains to check F and L of Lemma 6.1. In F, if $y$ is affine then $y=0$ gives zero, $y=1$ is impossible and a nonconstant $y$ forces $f$ to vanish on a hyperplane. In coordinates with $y=x_1$, such a quadratic is $x_1$ times an affine form, and is in $V$. Otherwise $f(1+y)=0$ forces the quartic part of $[f]_2[y]_2$ to vanish. For the 63 nonzero masks of $T/\mathcal L$ paired with the 64 outside masks of $Q$, the count of zero quartics is zero.

For L take the remainder modulo $T$ by binary elimination in truth-table coordinates. Let $D$ be the remainder of output two and $S$ the set of remainders of nonquadratic products of elements of $V$. Since $A/T$ has dimension one, a failure is exactly a product of two members of $T$ with remainder in $D+S$. The counts are $|S|=671644$ and zero hits. Here is pseudocode for all three computations. In this code $Q$ as a matrix space uses the off-diagonal polar blocks, and $T_0$ is its mask hyperplane.

```
for z in R outside Q:
    tally rank of the list of M in Q with M in R or M+z in R
for a in T0 except 0, b in Q outside T0:
    for i<j and k<l in 0,...,3:
        bit = a[i+k]*b[j+l] + a[i+l]*b[j+k]
            + b[i+k]*a[j+l] + b[i+l]*a[j+k]
    tally pairs for which every bit is zero

Products(U):
    choose a basis of U modulo constants, with zero constant
    for j = 1,...,dimension(U modulo constants)-1:
        for c = 2^j,...,2^(j+1)-1:
            for b = 1,...,2^j-1:
                yield remainder_T(lift(c)*lift(b))
S = distinct elements of Products(V) with degree > 2
tally elements p of Products(T) with p+D in S
```

The three nonzero vectors of a plane have one with lower highest bit and two with the same higher bit. Thus the last loop visits each plane twice, which preserves the set and the zero-hit test. Alternatively take just the smaller of the two high vectors. The dimensions modulo constants are 11 and 14. The degree test can be done by membership in the span of the constant, variables and pair monomials. Subtraction of a member of $T$ cannot affect the terms above degree two. These computations prove sealing at four and hence a floor of nine. This recovers the lower endpoint of Morse's result [GM].

**Corollary 8.2 (inheritance by padding).** Restricting both inputs of $\mathrm{Mul}_n$ to their first $a,b$ coefficients, for $n\ge\max(a,b)$, gives precisely $\mathrm{Mul}_{a,b}$ with zero outputs appended. By Lemma 2.4 any slack obstruction for that smaller map holds for the larger one. Thus the preceding calculation gives $2n+1$ for every $n\ge4$. Theorem C similarly gives $2n+2$ for every $n\ge5$, since $12-9=3$. The latter is a deduction across the two packages. It has no separate headline declaration. The all-length formal proof of $2n+1$ uses a separate eight-mask argument for $n\ge5$.

### 8.3. How the larger certificates prove sealing

The Boolean function calculation in Section 8.1 is a reference procedure. We describe the reductions that allow the finite formal proofs to avoid its largest loops.

**Quadratic exits.** In any dimension use $z$ as in Section 8.2. It suffices to find a nonzero linear functional on $Q$ killing $Q_*$ and all $M$ with $M+z$ of rank at most two. Indeed its extension killing $z$ annihilates the entire new rank-two span. Such $M$ have rank at most four. For example one can obtain the functional by reducing those $M$ and $Q_*$ to echelon form and assigning value one to an unused pivot direction, then solving backwards. If their ranks are four, the column space of $z$ is contained in that of $M$, since equality holds in the rank bound for $M=z+(M+z)$. Thus a single functional killing every rank-at-most-four mask suffices, or one can enumerate the planes in the column spaces of the exceptional rank-four matrices and supply a functional for each plane separately. This is the two-way test in the case-one certificates.

For a claimed exclusion from ranks two or four one may give a nonsingular principal minor of order four or six. Over the binary field the determinant of an alternating matrix is the square of the sum, over perfect matchings, of the products of their entries. In the determinant expansion terms with fixed points vanish and cycles of length at least three cancel in reversed pairs. The surviving transpositions prove the formula. Thus one nonzero Pfaffian suffices. Rank-two inclusion is witnessed by the two factors of a wedge. Exhaustion of the coefficient masks by these alternatives verifies $Q_*$.

**Higher-degree exits.** Choose a proper quadratic subspace $T$ between $V$ and $A$, potentially depending on the exit. Lemma 6.1 reduced verification of $T+\langle g\rangle$ to F and L without using its numerical rank hypotheses. The following checks suffice and permit independent reconstruction. All masks in this discussion are coordinates in a basis after elimination. Restrictions can make different output combinations equal modulo affines.

1. For F, the equation $f(1+y)=0$ first gives $[f]_2\wedge[y]_2=0$, where the wedge means the degree-four part of the product. For fixed $[y]_2$ these are linear equations on the output mask. A dual row combination proving each defining equation of $T$ proves inclusion. When this loses information, keep $g$ and the lower terms. For fixed $y$ solve $(x+g)y=f$ linearly in $x\in T,f\in A$. Every solution must have $f$ in $T$. In particular when the quadratic part of $y$ factors as $ab$, restricting to a level of $a$ or $b$ makes $y$ affine. Substitution into the same identity gives additional necessary high-degree equations. Small exceptional slices use the full truth-table test.
2. For L, write the four operands as $U_i+\ell_i$ with homogeneous quadratic parts $U_1,U_2\in Q_*$ and $U_3,U_4\in T/\mathcal L$. Constants may be omitted because the change lies in $T$. Compare the quartics $U_1\wedge U_2=U_3\wedge U_4$. For each independent pair its three nonzero linear combinations give the same quartic under all choices of basis. Rebase the linear tails at the same time. Dependent pairs reduce to a pair with a zero quadratic part. The next equation is
$$
 [U_1U_2+U_3U_4]_3+
 [U_1\ell_2+U_2\ell_1+U_3\ell_4+U_4\ell_3]_3=0.
$$
This equation is affine linear in the remaining tail bits. For each solution form the pair mask of $(U_1+\ell_1)(U_2+\ell_2)+(U_3+\ell_3)(U_4+\ell_4)$. If it belongs to $Q$, require it to be in $T/\mathcal L$. No higher equation remains. This test includes repeated-variable contributions since monomial indices multiply by set union.
3. A binary elimination certificate can verify inconsistency by a sum of rows giving $0=1$, or give a particular solution and a spanning kernel by pivot equations and free columns. A useful shortcut in the last residue test is to express the unknown remainder as $r_0+a\wedge x+b\wedge y$ in pair coordinates. For an alternating test matrix $D$, the pairing on strict upper triangles with $a\wedge x$ equals $a^tDx$. If $Da=Db=0$ and the pairing with $r_0$ vanishes, the induced row on $Q$ kills the candidate mask. Enough such rows to span the defining checks of $T$ prove membership for all the remaining free tails at once.

The clean five-coefficient certificates use three factored basis elements $a_i b_i$ and additional directions including $a_i b'_i+a'_i b_i$. They check a common proper space, quartic signatures of planes and cubic linear dependencies. The general checker allows different bases, a choice of subspace for each quadratic plane or cubic case, and further refinement by a fixed linear tail. The 20 shards contain 123 clean and 38 general certificates. The latter split into 23 common-space, 13 profile-dependent and two further refined cases. Assembly adds a clean certificate for normal `0x21` and uses the already included unrestricted-domain $(4,5)$ sealing certificate for normal `0x1`. Thus the declaration tally is $123+1$ clean and 38 general. This tally includes auxiliary spaces and is distinct from the number of full-size normal orbits.

The other branches use the common closure and rigidity library, a packed checker through dimension 12 and a version through 16 for the last rung. The $(5,6)$ normal `0x4` has a separate profile certificate. The $(4,5)$ branch also has refined and exact small-domain checks. The mathematical content of every successful test is Lemma 8.1. In particular the tests never impose a degree restriction on later gates.

### 8.4. The finite input sets and the restriction dispatch

Bits of an input mask are numbered from zero in the order $A_0,\ldots,A_{a-1},B_0,\ldots,B_{b-1}$. Denote the three evaluation products by $q_0,q_\infty,q_1$. For each of the five full products their classes generate $Q_*$ by Lemma 3.1 and $D(1)=3$. Their masks are the two endpoints and the all-ones mask, so the span is proper. A first exit has operands $u,v$ which are sums of these three products and affine functions.

**Lemma 8.3 (finite sealing calculation).** The following input spaces are one-slack sealed.

* Every hyperplane of every full product in Theorem C.
* For each auxiliary row below, the indicated product itself and the hyperplanes in the orbits of the normals listed in Appendix A. The symbol after the two lengths identifies the row.
* The first seven-dimensional slice specified below and the indicated six-dimensional restrictions of the three slices.

| Row | Product | Representatives | Nonzero normals covered |
|:---|:---|---:|---:|
| 44a | $4,4$ | 21 | 204 |
| 35a | $3,5$ | 5 | 21 |
| 45b | $4,5$ | 39 | 202 |
| 44b | $4,4$ | 10 | 108 |
| 55c | $5,5$ | 82 | 810 |
| 45c | $4,5$ | 19 | 111 |
| 56d | $5,6$ | 128 | 720 |
| 55d | $5,5$ | 26 | 270 |
| 67e | $6,7$ | 452 | 2598 |

*Finite verification.* For a hyperplane $h\cdot x=c$, choose the least set bit $p$ of $h$, delete variable $p$ and substitute $x_p=c+\sum_{i\ne p}h_i x_i$. Translations change a quadratic only by an affine function. The two cosets therefore give identical spaces after adjoining affines. The symmetry generators are simultaneous reversal $R$, simultaneous substitution $P:X\mapsto X+1$, and, for equal lengths, block exchange. All are invertible and preserve the output space by the product identity. On normals use their transposes. In a block the $j$th bit of $P^th$ is $\sum_{i\le j}\binom ji h_i\bmod2$. Reversal exchanges $0,\infty$ and fixes $1$. Substitution by $X+1$ exchanges $0,1$ and fixes $\infty$. Thus they generate every permutation of the three places. An invertible change of variables transports rank, products, affine functions and the entire sealing condition.

For the exceptional $(4,5)$ slices abbreviate $B_0=s,B_4=t$. Keep the seven coordinates $(A_1,A_2,s,B_1,B_2,B_3,t)$. The following table specifies $(A_0,A_3)$ with arbitrary constants $c,d\in\mathbb F_2$ and **decimal** normals in the seven coordinates.

| Slice | Substitution | Permitted normals |
|:---|:---|:---|
| 12 | $(t+d,s+c)$ | 0, 12, 15, 16, 17, 18, 23, 24, 25, 26, 27, 39, 44, 46, 48, 49, 50, 51, 57, 58, 60, 63, 71, 96, 105 |
| 13 | $(s+t+d,s+c)$ | 37, 47, 102 |
| 14 | $(t+d,s+t+c+d)$ | 74, 77 |

Here and in the auxiliary rows zero denotes the entire smaller domain. Use no orbit expansion for the three slice lists. The following are precise loops for the calculation. They require no external search data.

```
Space(a,b,substitution):
    on each free bit string evaluate the substituted input bits
    for r = 0,...,a+b-2 form the column XOR_{i+j=r} A_i B_j
    return span(these columns, constant 1, all free variables)

Orbit(h):
    start a set and queue with h
    until the queue is empty take its next entry
        apply each transpose generator
        insert and enqueue each previously unseen image
    return the set

for each full length pair:
    for h = 1,...,2^(a+b)-1:
        if h == min(Orbit(h)): check Seal(Space(a,b,h=0))
for each auxiliary row:
    check Seal(Space(a,b,identity))
    for each listed h: check Seal(Space(a,b,h=0))
for each slice and its permitted normals h:
    use the indicated seven coordinates with c=d=0
    compose with the hyperplane substitution if h != 0
    check Seal(Space(4,5,composed substitution))
```

In these loops $h=0$ in a substitution means the equation with normal $h$ and right side zero. The numbers of full representatives, in table order of Theorem C, are $103,112,375,381,1483$. The numbers failing sealing are zero for each of the five full lists, each auxiliary list and each slice list. These zero counts are certified by the closure witnesses of Section 8.3 and the orbit covers. The least-space argument of Section 8.1 proves equivalence with the direct loops above, so one may use either calculation. Repeated occurrences of the same space need only be checked once. $\square$

**Proof of the lower bounds in Theorem C.** If one of $u,v,u+v$ has zero quadratic part, kill its linear part by the corresponding full hyperplane. If it is already constant, $uv\in A$, contrary to the exit. Otherwise the three quadratic masks form the three nonzero elements of a binary plane. If one has weight one in the evaluation basis, permute it to $q_0$. If none does, all three have weight two, for adding the weight-three vector to one of weight two gives weight one.

For a weight-one choice write $w=q_0+\ell+\text{constant}$. Fix $A_0$ or $B_0$ to zero or one. This makes $q_0$ affine. Drop the fixed coordinate, and when needed exchange the remaining blocks to put the shorter first. The variable part of the product is the smaller product shifted by one power of $X$ with the other summand affine. Compute the normal of the remaining linear part of $w$. Accept if the normal is zero or in the indicated auxiliary orbit union. For weight two normalize to $q_0+q_\infty$. For all products except $(4,5)$ fix $(A_0,B_{b-1})$ or $(B_0,A_{a-1})$ to two bits, trying all four values. Both evaluation terms become affine. The remaining product has lengths $(a-1,b-1)$ and is again shifted by one modulo affine terms. Use the same normal test.

| Lengths | Full normals | Weight-one rows | Tails covered | Weight-two rows | Tails covered |
|:---|---:|:---|---:|:---|---:|
| $4,5$ | 511 | 44a, 35a | 512 | slices | 480 |
| $5,5$ | 1023 | 45b | 1024 | 44b | 1024 |
| $5,6$ | 2047 | 55c | 2048 | 45c | 2048 |
| $6,6$ | 4095 | 56d | 4096 | 55d | 4096 |
| $7,7$ | 16383 | 67e | 16384 | all $(6,6)$ | 16384 |

For $(5,6)$ at weight one use only $B_0$. For $(7,7)$ at weight two fixing $A_0=B_6=0$ suffices. To verify any tail count, range $\ell$ over all $2^{a+b}$ masks. For each allowed substitution $\phi$ compute the bit at index $i$ by $w(\phi(e_i))+w(\phi(0))$. Count the tail once if any substitution passes. For example at $(5,5)$ fixing $A_0=c$ deletes bit zero of $\ell$ and toggles the old bit five by $c$. Fixing $B_0=c$ deletes bit five, toggles bit zero by $c$ and exchanges the blocks.

For the first row each of the three slice substitutions cancels $st+ts$, leaving an affine function since $s^2=s,t^2=t$. The two-dimensional direction in the four endpoint coordinates is therefore totally isotropic for the nonsingular polar form of $q_0+q_\infty$, hence Lagrangian. Let $Z$ be the set of tails passing the three lists on at least one choice of $c,d$. It has size 480. For instance in slice 12, writing $\ell$ in the original order, the tail in the seven free coordinates has coefficients
$$
 (\ell_1,\ell_2,\ell_3+\ell_4+d,\ell_5,\ell_6,\ell_7,\ell_0+\ell_8+c).
$$
Indeed $q_0+q_\infty=(t+d)s+(s+c)t=ds+ct$. The other two substitutions add $s^2$ or $t^2$ respectively, with the corresponding change to the linear tail. Order the quadratic parts of $u,v,u+v$ as $q_0+q_\infty,q_1+q_\infty,q_0+q_1$ by permuting places and operands. Put $P_*=P^t,R_*=R^t$. The final check is
$$
 \sum_{l\notin Z}\ \sum_{k=0}^{511}
 [P_*k\notin Z]\,[P_*R_*(l+k)\notin Z]=0,
$$
where $l+k$ is bitwise XOR. This costs $32\cdot512$ tests after the first filter. Indeed $P$ exchanges zero and one, and reversal followed on the normal by $P_*$ puts the third pair into the same normalized position. Consequently at least one of the three factors becomes constant even here.

Each accepted restriction thus absorbs the first exit, and Lemma 8.3 supplies $\mathcal C_1$ on the restricted domain. Lemma 2.4 gives $\mathcal C_2$ and a floor of $(a+b-1)+3$. Lemma 2.1 gives the binary-basis bounds. $\square$

### 8.5. Upper endpoints and verification architecture

For each triple $(u,v,w)$ in Appendix A compute $(u\cdot A)(v\cdot B)$ and add it to exactly the outputs selected by $w$. Expansion shows that the following output-mask calculation is necessary and sufficient, because monomials $A_iB_j$ are independent.

```
for i = 0,...,a-1 and j = 0,...,b-1:
    M = 0
    for (u,v,w) in the table:
        if bit(u,i) and bit(v,j): M = M XOR w
    check M == 2^(i+j)
```

In table order the five loops check 20, 25, 30, 36 and 49 masks. All 160, 225, 300, 396 and 637 scalar identities hold. For example for $(5,5)$ at $(i,j)=(0,0)$ the output masks in hexadecimal are $0028,001b,0024,0036,0018,0038$. Their XOR is $0001$. The table lengths give the upper endpoints, including Montgomery's symmetric formula at five and the Chinese remainder construction at seven. This finishes Theorem C.

The formal implementation uses two related versions of the closure engine. The five-coefficient branch imports the binary compiler and has its own core, followed by the elementary mask engine, the clean and general checkers, shards and assembly. The other branches share `Foundation/QuadRigidity` and `Foundation/ClosureEngine`. The six-coefficient core separates the executable certificate predicate from its proof of soundness. The seven-coefficient core extends its dimension limits. The asymmetric branches reuse smaller certificates and add profile refinements. Each finite result combines a proof that a Boolean predicate implies the mathematical property with a proof by kernel reduction of that predicate on concrete data. The `decide +kernel` checks cover data and dispatch. The structural lemmas quantify over arbitrary programs. No finite gate list search is assumed exhaustive.

## 9. A matrix multiplication comparison

For binary matrices of shapes $p\times k$ and $k\times q$, let $M$ be the $p\times q$ mask of an output combination. Its off-diagonal polar block is a direct sum of $k$ copies of $M$ after reordering by the shared index. Hence $\rho(q_M)=2k\operatorname{rank}M$. Bläser [Bl] studies the bilinear rank problem. For the unrestricted square Boolean problem, Yuki Obuchi [OB, December 2026] proves at least $2n^2+\lfloor n/100\rfloor+1$ for $n\ge400$. The square specialization below is a weaker baseline.

**Proposition 9.1.** For $p,q\ge1$ and $k\ge2$ the unrestricted floor is $pq+(k-1)\min(p,q)$.

*Proof.* On a linear input subspace $K$ of codimension $t$ prove $\mathcal C_s$ whenever $s+t+1\le(k-1)\min(p,q)$, by induction in lexicographic order on $(s,p+q)$. If a nonzero mask of rank $r$ restricts to polar rank at most two, let $H$ be its polar radical. The effective codimension in the nonsingular quotient is $c=\operatorname{codim}(K+H)$. Interlacing gives $c\ge kr-1\ge(k-1)r$. The radical requires each column of the first input to be orthogonal to the column space of $M$ and each row of the second to be orthogonal to its row space. Choose bases of these orthogonal complements. On $H$ the two inputs are $P X,Y Q^t$ with $P,Q$ of full column rank and widths $p-r,q-r$. The outputs $PXYQ^t$ have exactly the span of $XY$, by left inverses. Inside $H$ the codimension of $K\cap H$ is $t-c$ by the dimension formula. Thus the budget holds for $p-r,q-r$ with the same $s$. These lengths remain positive because the budget is positive. Apply induction and the monotonicity in Lemma 2.4.

Otherwise every nonzero mask still has polar rank at least four. The rank-two span is exactly the affines and is proper. This proves the base $s=0$. For $s>0$ the first exit has affine factors. One more linear equation makes one constant, so apply induction at $s-1$ and Lemma 2.4. At $t=0$ take $s=(k-1)\min(p,q)-1$ and use independence of the $pq$ outputs by the rank formula. $\square$

In the square case this gives $2n^2-n$, with $n=1$ immediate. It also implies the weaker recorded quadratic-wire inequality $2n^2\le m+2n(\lfloor\sqrt{\lceil\log_2(4n^2)\rceil+3}\rfloor+1)$, for which the formal development gives a separate Plotkin proof.

**Proposition 9.2.** The quadratic-wire minimum for binary $2\times2$ matrix multiplication is seven.

*Proof.* Flatten a hypothetical six-gate program, padding with zeros. The coefficient map gives a binary linear code of length six and dimension four in which a mask $M$ has weight at least $2\operatorname{rank}M$. In a two-row parity check matrix no column is zero. If the three possible nonzero columns occur twice each, there are three weight-two words and eight weight-three words. All must come from distinct rank-one masks, of which there are only $3\cdot3=9$ by the outer product description. Otherwise some column occurs at least three times. The three pairs on those positions give rank-one masks $M,N,M+N$. In particular $M$ and $N$ have a common left or right factor, since independence on both sides would give a sum of rank two.

Let $G$ be the polar of the product shared by the first two pairs. Each rank-four output polar is a sum of two forms of rank at most two. Equality forces both ranks two and both images contained in the output image. The intersection of the two output images is the two-dimensional space on the common side, one copy of the common factor for each shared index. The other side intersects trivially. Thus $G$ is supported wholly on that side, by symmetry. Subtracting $G$ from the first output polar leaves its off-diagonal pairing of rank two unchanged with the opposite diagonal block zero. This matrix still has rank at least four, since a nonsingular two-by-two pairing minor yields a nonsingular four-by-four principal block by exchanging block columns. It cannot be the other single product.

For the converse take row-major inputs $(a,b,c,d)$ and $(e,f,g,h)$. Strassen's products [St] over the binary field are
$$
 ((a+d)(e+h),\ (c+d)e,\ a(f+h),\ d(e+g),\
 (a+b)h,\ (a+c)(e+f),\ (b+d)(g+h)).
$$
Number them $1$ to $7$. XOR the index sets $\{1,4,5,7\},\{3,5\},\{2,4\},\{1,2,3,6\}$. Cancelling duplicate terms gives $ae+bg,af+bh,ce+dg,cf+dh$. All wires have degree at most two and depth at most one. $\square$

**Proposition 9.3 (Gabidulin [Ga]).** For $0\le r<n$ there is an $n(n-r)$-dimensional binary matrix space in which every nonzero matrix has rank at least $r+1$. Thus an $n\times n$ binary matrix space of ranks at most $r$ has dimension at most $nr$.

*Proof.* On the degree-$n$ extension take the binary linear maps $x\mapsto\sum_{i=0}^{n-r-1}a_i x^{2^i}$ with coefficients in the extension. Nonzero coefficients give a nonzero polynomial of degree at most $2^{n-r-1}$, so its kernel has dimension at most $n-r-1$. This proves the rank and injectivity assertions. Intersect with the bounded-rank space and take dimensions. The first $r$ rows give sharpness up to $r=n$. For $r\ge n$ the inequality is immediate from the ambient dimension. $\square$

## 10. Verification record and remaining question

Both projects pin Lean 4.36.0 and Mathlib v4.36.0. Each has an independent statement module and a solution module. The former has intentional proof holes. The latter uses the proved results. The audit loads the statement environment separately, compares types, shared definition bodies and inductive constructor signatures, then checks the transitive axioms of the exported theorems against `propext`, `Classical.choice` and `Quot.sound`. It compares 62 definitions and 29 statements in the all-length package and 30 definitions and 15 statements in the finite package. The bridges preserve evaluations and counted size, as well as degree and depth where used. The Comparator lists specify the exported declarations. The finite package records an earlier Comparator and NanoDa pass before final cleanup, followed by a build and direct audit of the final sources. A fresh independent replay of that revision is a separate check.

The accompanying Python program `check_paper.py` reads Appendix A and the slice table in this manuscript. With Python 3.10 or later it verifies the length-four calculation, tensor identities, orbit sizes and restriction dispatch. It does not run the larger sealing tests. For those tests Section 8 supplies an exhaustive mathematical algorithm and the Lean files provide a certificate-based implementation.

The main unresolved finite question is whether the five-coefficient product can be computed with twelve AND gates. The present lower proof excludes histories with at most two dimensions outside the affine-plus-output space. A twelve-gate history has room for three. None of the one-slack certificates alone excludes that case.

## Appendix A. Reproduction data

### A.1. Upper circuits

Each line continues the same table until the next length label. The three hexadecimal masks select first-input bits, second-input bits and outputs respectively, least significant bit first.

```
4 x 5    (12 gates)
0a/13/0030  03/02/001e  05/0d/0018  0b/19/000c  08/1f/00bc
0e/06/0014  01/01/0009  07/1f/001c  04/18/005c  02/03/0022
0c/08/0078  08/0f/0088

5 x 5    (13 gates)
1b/1b/0028  01/01/001b  06/06/006c  12/12/0048  07/07/0024
18/18/0090  03/03/0036  08/08/00d8  0d/0d/0018  16/16/0078
10/10/01b0  1f/1f/0038  02/02/005a

5 x 6    (16 gates)
0d/2d/00c0  18/18/01b0  06/06/00b4  02/02/0082  07/07/00fc
01/01/001b  16/36/0078  09/25/00d8  1b/1b/0028  1f/3f/0038
10/10/02d0  12/12/0048  03/03/00ee  05/0c/00d8  18/38/0120
10/30/0360

6 x 6    (17 gates)
2d/2d/00c0  18/18/01b0  06/06/00b4  20/20/0618  02/02/0082
07/07/00fc  01/01/001b  36/36/0078  29/25/00d8  1b/1b/0028
3f/3f/0038  10/10/02d0  12/12/0048  03/03/00ee  25/0c/00d8
38/38/0120  30/30/0360

7 x 7    (22 gates)
01/01/0387  7f/7f/02fa  6d/6d/0306  36/36/0102  5b/5b/0204
69/69/03e2  3a/3a/00ca  74/74/0194  53/53/0328  1d/1d/015e
4e/4e/02bc  39/39/0298  72/72/023e  5c/5c/0372  4b/4b/03d4
65/65/00a6  2e/2e/014c  40/40/1b36  20/20/0e1c  60/60/0912
10/40/070e  40/10/070e
```


### A.2. Auxiliary hyperplane normals

The following hexadecimal lists use the row labels of Lemma 8.3. Each representative is replaced by the smallest integer in its orbit. Append zero separately for the unsliced product. Full-product representatives are generated directly by the minimum test in Section 8.4.

```
44a
01 12 14 16 17 18 19 1a 1b 23 25 26 27 29 2a
2b 2d 2e 67 79 7b
35a
09 0a 0b 0d 6c
45b
011 012 014 016 018 019 01b 021 022 024 027 028 029 02a 02b
030 032 034 036 039 043 045 046 047 04b 051 052 057 059 05b
05d 05e 05f 09b 09d 0e0 0e7 0f6 0fb
44b
14 18 19 1a 25 26 29 2b 2e 79
55c
001 002 005 00d 00f 023 024 028 029 02c 02d 02e 02f 030 031
032 033 034 035 036 037 043 045 049 04d 04e 04f 051 052 053
054 055 056 057 064 065 069 06c 06e 071 072 073 074 075 076
077 085 087 089 08b 08d 08e 08f 091 093 097 09b 0a7 0a9 0ad
0ae 0af 0b1 0b3 0b4 0b6 0ba 0bb 0bd 0be 12b 12d 12f 131 132
136 137 13b 13e 1ae 1b6 1cf
45c
011 012 014 018 028 02a 039 03b 041 043 045 050 059 05a 097
098 09a 09c 0e2
56d
002 003 00d 021 024 025 028 029 02c 02e 02f 030 031 032 033
034 035 036 037 041 042 043 044 045 046 048 049 04a 04c 04d
04e 04f 051 052 053 054 055 056 057 082 084 085 089 08c 08d
08f 091 092 093 094 095 096 097 0a3 0a5 0a9 0ae 0b2 0b3 0b6
0b7 0c3 0c5 0c6 0c7 0c9 0cb 0cc 0cd 0ce 0cf 0d1 0d2 0d3 0d4
0d6 0d7 0d9 0db 0dc 0dd 0de 129 12d 12e 139 13a 13d 13e 145
147 14b 14d 14e 151 152 154 157 158 159 15b 15d 15e 169 16e
171 17b 17d 249 24d 251 26b 26f 277 278 27b 36d 375 377 3c5
3cf 3f6 471 472 473 475 477 4ed
55d
00f 028 029 02c 031 032 036 037 052 053 056 064 06c 071 073
077 089 08b 093 097 0af 0b3 0bd 132 1ae 1b6
67e
0001 0002 0004 0005 0006 0009 000a 000b 0012 0013 0023 0041 0048 0049 004a
004b 0051 0052 0058 005b 005c 005e 005f 0061 0062 0063 0064 0065 0066 0067
0068 0069 006a 006b 006c 006d 006e 006f 0082 0086 0088 0089 008a 008b 0090
0091 0092 0093 0098 009a 009b 009c 009e 00a1 00a2 00a3 00a4 00a5 00a6 00a7
00a8 00a9 00aa 00ab 00ac 00ad 00ae 00af 00c1 00c2 00c4 00c5 00c9 00ca 00cb
00d0 00d1 00d2 00d3 00d8 00da 00dc 00de 00e0 00e2 00e3 00e4 00e5 00e6 00e7
00e8 00e9 00eb 00ec 00ed 00ef 0101 0102 0103 0105 0106 0107 0108 0109 010a
010b 010c 010d 010e 010f 0111 0112 0113 0114 0115 0116 0117 0118 011a 011b
011c 011d 011e 011f 0121 0122 0123 0124 0125 0126 0127 0128 0129 012b 012c
012d 012e 012f 0130 0131 0132 0133 0134 0135 0136 0137 0139 013a 013b 013c
013d 013e 0141 0142 0145 0147 0149 014a 014b 014d 014e 014f 0151 0152 0156
0157 0158 0159 015a 015b 015c 015d 015e 015f 0162 0164 0166 016c 016d 016e
0173 0174 0176 0178 017b 017c 0202 0204 0205 0206 0209 020a 020b 0213 0223
0249 024b 0251 0252 025a 025b 025e 025f 0261 0262 0263 0267 0268 026b 026c
026d 026f 0285 0289 028a 028b 0291 0292 0293 029a 029b 029c 029e 029f 02a1
02a2 02a3 02a5 02a7 02a9 02ab 02ac 02ad 02ae 02af 02cb 02d1 02d2 02d3 02dc
02e3 02e5 02e7 02e9 02eb 02ec 02ef 0306 0307 0309 030a 030c 030d 030e 0312
0314 032e 0338 033b 0345 0349 034a 034b 034d 0351 0352 0353 0354 0356 0357
035a 035b 035c 035d 035e 035f 0361 0362 0363 0364 0365 0367 0369 036b 036c
036d 036f 0371 0372 0374 0375 0376 0377 0379 037a 037b 037c 037d 037e 048a
048b 048d 048f 0491 0492 0493 0494 0496 0497 049a 049b 049c 049e 049f 04a1
04a2 04a3 04a4 04a5 04a7 04a9 04ab 04ad 04af 04b1 04b2 04b4 04b5 04b6 04b9
04ba 04bd 04be 04c1 04c9 04ce 04d1 04d3 04df 0505 050a 050f 0511 0512 0513
0517 051e 051f 0521 0523 0525 0527 052b 052d 052f 0547 054e 0550 0553 055c
055f 0561 056d 056e 057e 058a 058b 058e 0593 0596 0597 059b 059c 059f 05a3
05a4 05a7 05ab 05af 05b2 05b6 05be 05d7 05de 05e6 05e9 05f6 0853 0863 0867
0872 087d 087e 08d7 08df 08e1 08e3 08e9 08f5 0993 099f 09a3 09a4 09a7 09a8
09a9 09ab 09af 09b1 09b2 09b5 09b9 09ba 09bd 09be 09d7 0d4a 0d8a 0d9b 0d9f
0da3 0dd3 0de9 0dee 0f63 0f9f 0fa3 0fc1 0fe2 0fe9 0fea 0fee 1145 1153 1157
1161 1163 1165 1167 1168 1169 116b 116d 116f 1175 1179 117a 117d 117e 14d7
14e3 14f1
```


## Appendix B. Theorem-to-Lean concordance

All locations are one-based in the companion repository `https://github.com/futurepaul/math` (where the Lean sources match the audited snapshot `f386329`). The two package directories are `mul-mc-all-n/` and `mul-mc-finite-ladder/`. In the first two tables the location columns are line numbers in `Challenge.lean` and `Solution.lean` respectively in the stated package. Append each identifier to the indicated namespace with a dot. All 44 public results are included. The supplementary CSV expands all paths and names.


### mul-mc-all-n in namespace `MulMCAllN`

| Paper | Declaration | Stmt. | Proof |
|:---|:---|:---|:---|
| A, 8.2 | `polyMulF2_mc_ge_two_n_plus_one` | 177 | 16 |
| A, 2.1 | `polyMulF2_b2Circuit_ge_two_n_plus_one` | 180 | 21 |
| A, 6.3 | `polyMulF2_mc_ge_two_n_plus_two` | 183 | 27 |
| A, 2.1 | `polyMulF2_b2Circuit_ge_two_n_plus_two` | 186 | 32 |
| A, 4.3 | `polyMulF2_mc_unbounded_slack` | 189 | 38 |
| A, 2.1 | `polyMulF2_b2Circuit_unbounded_slack` | 193 | 45 |
| C, 8.5 | `polyMulF2_7_mc_le_22` | 197 | 53 |
| 3.1 | `hankel_span_dim_le_D` | 199 | 58 |
| A, 4.3 | `mc_polyMulF2Sym_alternating_sqrt` | 202 | 64 |
| D | `hankel_rank_le_subspace_finrank_le` | 206 | 70 |
| D | `hankel_rank_le_subspace_sharp` | 211 | 77 |
| D | `toeplitz_rank_le_subspace_finrank_le` | 215 | 83 |
| D | `toeplitz_rank_le_subspace_sharp` | 220 | 90 |
| 5.1 | `flanders_f2_b22_counterexample` | 224 | 98 |
| 7.1 | `daykin_exact_spectrum` | 233 | 109 |
| B, 7.2 | `deg2_mc_macwilliams_moment_floor` | 239 | 118 |
| B, 7.2 | `deg2_mc_macwilliams_linear` | 243 | 125 |
| B, 7.3 | `polyMulF2_master_size_multDepth_ineq` | 247 | 132 |
| B, 7.3 | `polyMulF2_const_multDepth_mc_linear_floor` | 253 | 141 |
| B, 7.3 | `polyMulF2_const_multDepth_mc_linear_floor_asymptotic` | 258 | 149 |
| B, 7.3 | `polyMulF2_unrestricted_size_multDepth_tradeoff` | 262 | 157 |
| 9.1 | `mc_f2mmRect_ge` | 267 | 166 |
| 9.1 | `mc_f2mm_ge_two_n2_sub_n` | 270 | 171 |
| 9.1 | `deg2_mc_f2mm_plotkin_sqrt_log` | 273 | 176 |
| 9.2 | `mc_f2mm2_deg2_ge_7` | 277 | 183 |
| 9.2 | `mc_f2mm2_le_7` | 281 | 189 |
| 9.3 | `gabidulin_mrd_matrix_code` | 284 | 197 |
| 9.3 | `matrix_rank_le_subspace_finrank_le` | 288 | 203 |
| 9.3 | `matrix_rank_le_subspace_sharp` | 292 | 209 |

### mul-mc-finite-ladder in namespace `MulMCFiniteLadder`

| Paper | Declaration | Stmt. | Proof |
|:---|:---|:---|:---|
| C, 8.4 | `mul_4_5_mc_ge_11` | 180 | 23 |
| C, 2.1 | `mul_4_5_b2_nl_ge_11` | 184 | 28 |
| C, 8.5 | `mul_4_5_mc_le_12` | 188 | 33 |
| C, 8.4 | `mul_5_mc_ge_12` | 192 | 38 |
| C, 2.1 | `mul_5_b2_nl_ge_12` | 196 | 43 |
| C, 8.5 | `mul_5_mc_le_13` | 200 | 48 |
| C, 8.4 | `mul_5_6_mc_ge_13` | 204 | 53 |
| C, 2.1 | `mul_5_6_b2_nl_ge_13` | 208 | 58 |
| C, 8.5 | `mul_5_6_mc_le_16` | 212 | 63 |
| C, 8.4 | `mul_6_mc_ge_14` | 216 | 68 |
| C, 2.1 | `mul_6_b2_nl_ge_14` | 220 | 73 |
| C, 8.5 | `mul_6_mc_le_17` | 224 | 78 |
| C, 8.4 | `mul_7_mc_ge_16` | 228 | 83 |
| C, 2.1 | `mul_7_b2_nl_ge_16` | 232 | 88 |
| C, 8.5 | `mul_7_mc_le_22` | 236 | 93 |

### Supporting results and proof locations

Each group gives a package-relative path and its namespace. An asterisk on a line number denotes a file-private source name. The names are written as in source before Lean's internal private-name mangling. The rigidity, annihilator, moment and finite enumeration arguments in the text can use different proofs of the indicated result. The bias calculation, the direct finite loops and their diagnostic counts, the asymptotic rounding, the comparison with [OA] and the cross-package deduction in Corollary 8.2 are paper arguments. The rows for those passages identify their formal ingredients.

**`mul-mc-all-n/MulMCAllN/CircuitModel.lean`**  
`MulMCAllN`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.1 | `B2Op` | 21 |
| 2.1 | `isEssentialB2Op` | 22 |
| 2.1 | `isLinearB2Op` | 25 |
| 2.1 | `isAndTypeB2Op` | 29 |
| 2.1 | `B2Circuit` | 47 |
| 2.1 | `B2Circuit.nonlinearGateCount` | 71 |
| 2.1 | `MCAffine` | 74 |
| 2.1 | `MCGate` | 80 |
| 2.1 | `MCProgram` | 83 |
| 2.1 | `MCCircuit` | 86 |
| 2.1 | `MCProgram.allWires` | 90 |
| 2.1 | `MCCircuit.eval` | 95 |
| 2.1 | `polyMulF2` | 99 |
| 2.1 | `polyMulF2Asym` | 102 |
| 2.1/7 | `f2Deriv` | 130 |
| 2.1/7 | `IsQuad` | 132 |
| 2.1/7 | `IsDeg2Program` | 135 |
| 2.1/7 | `affDepth` | 140 |
| 2.1/7 | `progWireDepth` | 142 |
| 2.1/7 | `progMultDepth` | 148 |
| 2.1/7 | `mcCircuit_multDepth` | 149 |
| 3/5 | `hankelMat` | 152 |
| 3/5 | `toeplitzMat` | 154 |
| 3/5 | `hankelLowRankSpan` | 160 |
| 3/5 | `D_hankel` | 162 |
| 7.1 | `hankelSq` | 163 |
| 7.1 | `IsTypeII` | 166 |
| 7.1 | `daykinCntI` | 168 |
| 7.1 | `daykinCntII` | 172 |
| 9 | `f2MMRect` | 111 |
| 9 | `f2MM` | 127 |

**`mul-mc-all-n/MulMCAllN/PolynomialStructure.lean`**  
`MulMCAllN.PolynomialBounds`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.1 | `b2Circuit_to_mcCircuit_eval` | 537 |
| 2.1 | `b2Circuit_to_mcCircuit_mcSize` | 542 |
| 2.2 | `anf_expansion` | 674 |
| 2.2 | `polarRank_le_polarRank_comp_add_two_mul_codim` | 1348 |
| 2.2 | `exists_quadratic_normal_form` | 1812 |
| 2.2 | `exists_lagrangian_affine_zero` | 1871 |
| 2.3 | `sharp_quad_prod_rigidity` | 3278 |
| 2.3 | `mc_ge_of_slackClosed` | 3907 |
| 2.3 | `Vstar_isMulClosedIn` | 3963 |
| 2.3 | `exists_first_escape_gate` | 4023 |
| 2.4 | `slackClosed_succ_of_homomorphism_drop` | 4450 |
| 3 | `polarRank_mulQuadMask` | 5613 |
| 3 | `finrank_ambientSubspace_polyMulZ2Asym` | 5778 |
| 3.1 | `universalHankelAnnihilator_natDegree` | 4647 |
| 3.1 | `dvd_universalHankelAnnihilator` | 4693 |
| 3.1 | `hankel_annihilated_by_P` | 5375∗ |
| 3.1 | `hankel_span_dim_le_D` | 5397 |
| 6.1 | `lemma_E1_rank_ge_six` | 2509 |
| 6.1 | `slackClosed1_of_rankBounded_qtrap` | 4071 |
| 6.2 | `polyMulPullback_bounds` | 6065 |
| 6.2 | `codimTower` | 6210 |
| 6.2 | `unboundedSlackN0` | 6215 |
| 6.2 | `polyMulPullback_slackClosed_tower` | 6227∗ |
| 6.2/6.3 | `mem_Vstar_polyMulZ2Asym_iff` | 6497 |
| 6.2/6.3 | `polyMulZ2Asym_Vstar_Rmin_le_four` | 6577 |
| 6.2/6.3 | `polarRank_Q16Mask` | 7526 |
| 6.2/6.3 | `polyMulAsym_codim1_slackClosed1` | 8314 |

**`mul-mc-all-n/MulMCAllN/PolynomialBounds.lean`**  
`MulMCAllN.PolynomialBounds`

| Paper | Declaration | Line |
|:---|:---|:---|
| 6.3 | `exists_drop_C0` | 510∗ |
| 6.3 | `exists_drop_C0_add_CInf` | 878∗ |
| 6.3 | `polyMulZ2Asym_slackClosed2` | 1144 |
| 8.2 | `polyMulZ2Asym_4_case1` | 4583∗ |
| 8.2 | `polyMulZ2Asym_4_typeF` | 4952∗ |
| 8.2 | `polyMulZ2Asym_4_typeL` | 7583∗ |
| 8.2 | `polyMulZ2Asym_4_slackClosed1` | 7626 |
| 8.2 | `polyMulZ2Asym_slackClosed1_of_ge_5` | 3773 |
| 8.2 | `polyMulZ2Asym_slackClosed1` | 7693 |
| 8.5 | `polyMulF2_7_mc_le_22` | 7870 |

**`mul-mc-all-n/MulMCAllN/HankelBounds.lean`**  
`MulMCAllN.HankelBounds`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.3 | `sharp_quad_prod_rigidity` | 2193 |
| 2.3 | `rk2Span_isMulClosedIn` | 2578 |
| 2.4 | `slackClosed_succ_of_restrict` | 637 |
| 2.4 | `slackClosed_zero_of_not_le_rk2Span` | 2599 |
| 3.2 | `poly_mul_span_finrank_ge` | 3228 |
| 3.2 | `finrank_shiftSub_ge` | 3473 |
| 3.2 | `rank1_hankel_annihilates_xx1_left` | 3564 |
| 3.2 | `rank1_hankel_annihilates_xx1_right` | 3649 |
| 3.2 | `rank2_hankel_annihilates_lambda_left` | 3880 |
| 3.2 | `rank2_hankel_annihilates_lambda_right` | 4292 |
| 3.2 | `mul_codim_t_linear_bounds` | 3680 |
| 4.1 | `finrank_constraintSub_ge` | 4574 |
| 4.1 | `constraintSub_shift_le` | 4631 |
| 4.1 | `remCostA` | 4658 |
| 4.1 | `remCostB` | 4667 |
| 4.1/4.2 | `slackClosed1_of_annihilator_box` | 2618 |
| 4.1/4.2 | `polyMulF2_slackClosed_aux` | 4731 |
| 4.1/4.2 | `polyMulF2_slackClosed_of_schedule` | 5301 |
| 4.1/4.2 | `mc_polyMulF2_ge_of_schedule` | 5377 |
| 4.3 | `altSched` | 5436 |
| 4.3 | `remCostA_altSched` | 5445 |
| 4.3 | `remCostB_altSched` | 5455 |
| 4.3 | `mc_polyMulF2Sym_alternating_sqrt` | 5468 |
| 4.3 | `mc_polyMulF2Sym_balanced_sqrt` | 5416 |
| 4.3 | `mc_polyMulF2Sym_ge_2n_add_2` | 5486 |
| D | `mrd_hankel_code_of_simple_extension` | 5593 |
| D | `galoisField_simple_extension` | 5783 |
| D | `toeplitzMat_rank_eq_hankelMat_rank` | 5533 |
| 7.1 | `symBorder_rank_and_last` | 6247 |
| 7.1 | `hankel_colExt_trichotomy` | 6548 |
| 7.1 | `daykin_exact_spectrum` | 7039 |
| 7.1 | `card_hankel_rank_le` | 7267 |
| 7.2 | `mcProgram_rk2_deg3_decomposition` | 7422 |
| 7.2 | `circuit_to_hankel_weight_code` | 7648 |

**`mul-mc-all-n/MulMCAllN/DepthBounds.lean`**  
`MulMCAllN.DepthBounds`

| Paper | Declaration | Line |
|:---|:---|:---|
| 7.2 | `circuit_to_hankel_weight_code_deg2` | 551 |
| 7.2 | `macwilliams_moment_integer_floor` | 1692 |
| 7.2 | `abel_sum_daykin_weight_bound` | 1741 |
| 7.2 | `macwilliams_daykin_code_floor` | 1911 |
| 7.3 | `greedy_affine_layer1_kill` | 2322 |
| 7.3 | `altRank_interlacing_subspace` | 2405 |
| 7.3 | `restricted_layer_hankel_code` | 2517 |
| 7.3 | `restricted_layer_macwilliams_floor` | 3036 |
| 7.3 | `polyMulF2_sqrt_slack_log_depth` | 3522 |

**`mul-mc-all-n/MulMCAllN/MatrixBounds.lean`**  
`MulMCAllN.MatrixBounds`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.4/8.2 | `slackClosed_of_pullAff` | 717 |
| 9.1 | `mmQuad_quadRank_eq` | 437 |
| 9.1 | `altRank_pullBilin_sup_ker` | 779 |
| 9.1 | `mm_minRank_compression_slackClosed` | 1190 |
| 9.1 | `deg2_mc_f2mm_plotkin_sqrt_log` | 2515 |
| 9.2 | `f2mm2_no_three_rk2_span_two_rank1` | 2966 |
| 9.2 | `strassenCircuit` | 2611 |
| 9.3 | `gabidulin_mrd_matrix_code` | 3818 |

**`mul-mc-all-n/MulMCAllN/PolynomialBridge.lean`**  
`MulMCAllN`

| Paper | Declaration | Line |
|:---|:---|:---|
| 10 | `toPolynomial_computes` | 40 |
| 10 | `toPolynomialB2_nonlinearGateCount` | 123 |

**`mul-mc-all-n/MulMCAllN/HankelBridge.lean`**  
`MulMCAllN`

| Paper | Declaration | Line |
|:---|:---|:---|
| 10 | `toHankelSquare_computes` | 165 |
| 10 | `toHankelSquare_deg2` | 176 |
| 10 | `toHankelSquare_depth` | 183 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Spec.lean`**  
`MulMCFiniteLadder`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.1/8 | `B2Circuit` | 76 |
| 2.1/8 | `B2Circuit.nonlinearGateCount` | 115 |
| 2.1/8 | `MCAffine` | 118 |
| 2.1/8 | `MCGate` | 130 |
| 2.1/8 | `MCProgram` | 135 |
| 2.1/8 | `MCCircuit` | 140 |
| 2.1/8 | `MCProgram.allWires` | 146 |
| 2.1/8 | `MCCircuit.eval` | 153 |
| 2.1/8 | `polyMulF2` | 157 |
| 2.1/8 | `polyMulF2Sym` | 164 |
| 2.1/8 | `polyMulF2Asym` | 167 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Foundation/B2Bridge.lean`**  
`MulMCFiniteLadder`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.1 | `b2Circuit_to_mcCircuit_eval` | 415 |
| 2.1 | `b2Circuit_to_mcCircuit_mcSize` | 420 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Foundation/QuadRigidity.lean`**  
`MulMCFiniteLadder.Foundation`

| Paper | Declaration | Line |
|:---|:---|:---|
| 2.3 | `quad_prod_rigidity` | 1004 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Foundation/ClosureEngine.lean`**  
`MulMCFiniteLadder.Foundation`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.1 | `mulCloseStep` | 48 |
| 8.1 | `mulClosure` | 52 |
| 8.1 | `rk2Closure_isMulClosedIn` | 329 |
| 8.1 | `mc_ge_of_oneSlack_closure` | 229 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/Core.lean`**  
`MulMCFiniteLadder.Mul5.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.1 | `IsOneSlackSealed` | 2992 |
| 8.1 | `mc_ge_of_oneSlackSealed` | 3002 |
| 8.1 | `mc_ge_of_homomorphism_drop_by_one` | 3029 |
| 8.1 | `isOneSlackSealed_hyperplane_orbit` | 3545 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/ZeroSATBase.lean`**  
`MulMCFiniteLadder.Mul5.ZeroSATBase`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `rk2Closure_eq_certVstar` | 2124 |
| 8.3 | `case1_sealed_of_cert` | 2227 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/CleanTier1Engine.lean`**  
`MulMCFiniteLadder.Mul5.CleanTier1Engine`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `checkCleanSig4_sound` | 777 |
| 8.3 | `isOneSlackSealed_of_cleanTier1Cert` | 3096 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/GenZeroSATEngine.lean`**  
`MulMCFiniteLadder.Mul5.GenZeroSATEngine`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `oneSlack_step_of_trap` | 2686 |
| 8.3 | `isOneSlackSealed_of_genZeroSATCert` | 5904 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul6/CoreBase.lean`**  
`MulMCFiniteLadder.Mul6.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.1 | `OneSlackSealed` | 272 |
| 8.1 | `mc_ge_of_homomorphism_drop_by_one` | 489 |
| 8.1 | `checkTier1Cert` | 2396 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul6/CoreSoundness.lean`**  
`MulMCFiniteLadder.Mul6.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `oneSlackSealed_of_tier1Cert` | 5017 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul6/Core.lean`**  
`MulMCFiniteLadder.Mul6.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.4 | `oneSlackSealed_mul_hypEmbed_of_orbitMask` | 1772 |
| 8.5 | `polyMulF2Asym_mc_upper_of_bilinear` | 2606 |
| 8.5 | `mul6GateU` | 2666 |
| 8.5 | `mul6GateV` | 2672 |
| 8.5 | `mul6OutGates` | 2678 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul7/Core.lean`**  
`MulMCFiniteLadder.Mul7.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `checkTier1Cert16` | 39 |
| 8.3 | `oneSlackSealed_of_tier1Cert16` | 3262 |
| 8.5 | `mul7GateU` | 4395 |
| 8.5 | `mul7GateV` | 4402 |
| 8.5 | `mul7OutGates` | 4409 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul56/Core.lean`**  
`MulMCFiniteLadder.Mul56.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `oneSlackSealed_of_tier2ProfileCert` | 6405 |
| 8.5 | `mul56GateU` | 726 |
| 8.5 | `mul56GateV` | 731 |
| 8.5 | `mul56OutGates` | 736 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul56/Cert0x4.lean`**  
`MulMCFiniteLadder.Mul56.Cert0x4`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `cert_m56_5_6_4_t2_sealed` | 1282 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul45/Core.lean`**  
`MulMCFiniteLadder.Mul45.Core`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `oneSlackSealed_of_genProfileCert` | 8995 |
| 8.4 | `embedMul45Lag` | 502 |
| 8.4 | `projMul45Lag` | 605 |
| 8.5 | `mul45GateU` | 1103 |
| 8.5 | `mul45GateV` | 1108 |
| 8.5 | `mul45OutGates` | 1113 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/Shard2.lean`**  
`MulMCFiniteLadder.Mul5.Shard2`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `sealed_self_m45` | 1182 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/Shard6.lean`**  
`MulMCFiniteLadder.Mul5.Shard6`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `sealed_self_m44` | 1157 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul5/Floor.lean`**  
`MulMCFiniteLadder.Mul5.Floor`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.3 | `cert_m5_21` | 568∗ |
| 8.3 | `sealed_m5_21` | 649 |
| 8.3 | `sealed_m5_1` | 829∗ |
| 8.4 | `m5Reps_sealed` | 1547∗ |
| 8.4 | `m45Reps_sealed` | 1664∗ |
| 8.4 | `m44Reps_sealed` | 1708∗ |
| 8.4 | `check_mul5CovTable` | 2088∗ |
| 8.4 | `mul5_all_hyp_sealed` | 2113∗ |
| 8.4 | `mul45_q12_cover` | 2121∗ |
| 8.4 | `mul44_q3_cover` | 2132∗ |
| 8.4 | `mul5_homomorphism_drop` | 2583∗ |
| 8.5 | `mont5U` | 2791 |
| 8.5 | `mont5OutGates` | 2797 |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul45/Floor.lean`**  
`MulMCFiniteLadder.Mul45.Floor`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.4 | `allM45Reps_45_sealed` | 117∗ |
| 8.4 | `allM4Reps_45_sealed` | 138∗ |
| 8.4 | `allM35Reps_45_sealed` | 147∗ |
| 8.4 | `allLag12Reps_sealed` | 155∗ |
| 8.4 | `allLag13Reps_sealed` | 165∗ |
| 8.4 | `allLag14Reps_sealed` | 169∗ |
| 8.4 | `mul45_all_planes_covered` | 173∗ |
| 8.4 | `mul45_q12_covered` | 177∗ |
| 8.4 | `mul45_q3_covered` | 202∗ |
| 8.4 | `mul45_hDrop` | 727∗ |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul56/Floor.lean`**  
`MulMCFiniteLadder.Mul56.Floor`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.4 | `allM56Reps_56_sealed` | 114∗ |
| 8.4 | `allM5Reps_56_sealed` | 145∗ |
| 8.4 | `allM45Reps_56_sealed` | 175∗ |
| 8.4 | `mul56_all_planes_covered` | 189∗ |
| 8.4 | `mul56_q12_covered` | 193∗ |
| 8.4 | `mul56_q3_covered` | 199∗ |
| 8.4 | `mul56_hDrop` | 591∗ |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul6/Floor.lean`**  
`MulMCFiniteLadder.Mul6.Floor`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.4 | `allM6Reps_sealed` | 86∗ |
| 8.4 | `allM56Reps_sealed` | 108∗ |
| 8.4 | `allM5Reps_sealed` | 130∗ |
| 8.4 | `mul6_all_planes_covered` | 152∗ |
| 8.4 | `mul6_q12_covered` | 156∗ |
| 8.4 | `mul6_q3_covered` | 163∗ |
| 8.4 | `mul6_hDrop` | 563∗ |

**`mul-mc-finite-ladder/MulMCFiniteLadder/Mul7/Floor.lean`**  
`MulMCFiniteLadder.Mul7.Floor`

| Paper | Declaration | Line |
|:---|:---|:---|
| 8.4 | `allM7Reps_sealed` | 206∗ |
| 8.4 | `allM67Reps_sealed` | 220∗ |
| 8.4 | `allM6Reps_sealed` | 234∗ |
| 8.4 | `mul7_all_planes_covered` | 256∗ |
| 8.4 | `mul7_q12_covered` | 260∗ |
| 8.4 | `mul6_all_planes_covered` | 267∗ |
| 8.4 | `mul7_hDrop` | 637∗ |


## References

[BF] J. Boyar and M. G. Find. [Multiplicative complexity of vector valued Boolean functions](https://arxiv.org/abs/1407.6169). arXiv:1407.6169, extended version, 2018, Corollary 2.

[Bl] M. Bläser. A $5n^2/2$ lower bound for the rank of $n\times n$ matrix multiplication over arbitrary fields. FOCS, 1999, 45–50.

[CH] M. Cenk and M. A. Hasan. [Some new results on binary polynomial multiplication](https://doi.org/10.1007/s13389-015-0101-6). 2015, 5(4), 289–303.

[CÖ] M. Cenk and F. Özbudak. [On multiplication in finite fields](https://doi.org/10.1016/j.jco.2009.11.002). Journal of Complexity 26 (2010), 172–186.

[Da] D. E. Daykin. Distribution of bordered persymmetric matrices in a finite field. Journal für die reine und angewandte Mathematik 203 (1960), 47–54.

[Fl] H. Flanders. On spaces of linear transformations with bounded rank. Journal of the London Mathematical Society 37 (1962), 10–16.

[Ga] E. M. Gabidulin. [Theory of codes with maximum rank distance](https://www.mathnet.ru/eng/ppi967). Problems of Information Transmission 21(1) (1985), 1–12.

[GM] G. Morse. [Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication](https://arxiv.org/abs/2608.30238). arXiv:2608.30238, 2026. See also the [earlier five-coefficient statement](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/d05b9aad05eb15151f4f104c4d60f8b9a115135e/UnrestrictedBooleanMul/N5/TightCircuit.lean#L113-L118).

[GR] G. Morse. [PROOF_REPAIR.md](https://github.com/GregoryMorse/unrestricted-boolean-mul/blob/main/n5/PROOF_REPAIR.md), section “Withdrawn step”, in the five-coefficient development.

[Ma] F. J. MacWilliams. [A theorem on the distribution of weights in a systematic code](https://doi.org/10.1002/j.1538-7305.1963.tb04003.x). Bell System Technical Journal 42 (1963), 79–94.

[Me] R. Meshulam. [Spaces of Hankel matrices over finite fields](https://doi.org/10.1016/0024-3795(93)00158-V). Linear Algebra and its Applications 218 (1995), 73–76.

[Mo] P. L. Montgomery. [Five, six, and seven-term Karatsuba-like formulae](https://doi.org/10.1109/TC.2005.49). IEEE Transactions on Computers 54(3) (2005), 362–369.

[OA] Y. Obuchi. [An additive bound in the dimension of the high parts](https://github.com/ObuchiYuki/math/blob/main/research/mul5/small-budget/ADDITIVE.md), research note.

[OB] Y. Obuchi. [Multiplicative Complexity of Matrix Multiplication over the Binary Field Exceeds $2n^2$](https://github.com/ObuchiYuki/f2-matmul-and-complexity). December 2026, Theorem 2 and Lean development.

[OG] Y. Obuchi. [Quadratic circuit separation and verification](https://github.com/ObuchiYuki/quadratic-mc-gap), 2026.

[OM] Y. Obuchi. [Five-term binary multiplication research record](https://github.com/ObuchiYuki/math/tree/main/research/mul5), 2026.

[Sc] C. P. Schnorr. [The multiplicative complexity of Boolean functions](https://doi.org/10.1007/3-540-51083-4_47). LNCS 357 (1989), 45–58.

[SD] Slop Dealer Research. [Solver-Free Multiplicative Complexity Lower Bounds from Degree and Walsh Floors](https://slopdealer.com/research/papers/mf-153/), MF-153, carryless multiplication entry.

[St] V. Strassen. [Gaussian elimination is not optimal](https://doi.org/10.1007/BF02165411). Numerische Mathematik 13 (1969), 354–356.

[Wi] S. Winograd. Some bilinear forms whose multiplicative complexity depends on the field of constants. Mathematical Systems Theory 10 (1977), 169–180.

