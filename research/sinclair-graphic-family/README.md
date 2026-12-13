# Strict log-concavity and unimodal radial defect for every G_t

**Scope.** We prove both revised Sinclair properties for the full Chahal–Gupta graphic family $G_t$, for every integer $t\ge 3$. In [§8 of Chahal–Gupta, v1](https://arxiv.org/html/2611.40575v1#S8), strict log-concavity was checked for $4\le t\le300$, defect unimodality for $4\le t\le16$, and the all-parameter unimodality question was left open. These proofs do **not** solve either [Sinclair conjecture](https://arxiv.org/html/2608.18519v2) on arbitrary simple matroids or restore the already refuted front-loading statement.

## 1. Classical Hilbert series under attachment of two-spoke leaves

For a polynomial $f$, write $H^0_f(z)$ for the graded dimension of its constant-coefficient derivative spaces, indexed by differential degree. An invertible linear change of variables induces an isomorphism of derivative spaces in each degree. For a graph, use its spanning-tree polynomial as $f$; this agrees with the classical apolar Hilbert series of its cycle matroid.

Let $H$ be a connected loopless core graph with marked edge $p=ab$, and $H^{(s)}$ be obtained by adding $s\ge1$ vertices each adjacent just to $a,b$ by new edges with variables $x_i,y_i$. Then
$$
H^0_{H^{(s)}}(z)=$1+z$^s H^0_H(z)+s z$1+z$^{s-1}H^0_{H/p}(z).
$$
Here edge contraction retains parallel edges and discards loops.

Set $f=B_H$ and $g=\partial_p f=B_{H/p}$. A spanning tree uses at least one spoke for each added vertex, and at most one vertex can use both (two such vertices make a cycle). If one uses both, the remaining core forest is exactly a spanning tree after identifying $a,b$. Thus the new basis polynomial is
$$
f\prod_i(x_i+y_i)+g\sum_i x_i y_i\prod_{j\ne i}(x_j+y_j).
$$
Set $u_i=x_i+y_i$, $v_i=x_i-y_i$, and use the new marked-edge variable $p'=p+\sum_i u_i/4$. Since $f$ is affine in $p$ and $g$ is independent of $p$, renaming $p'$ gives the polynomial
$$
F=f\prod_i u_i-\frac{g}{4}\sum_i v_i^2\prod_{j\ne i}u_j.
$$
Distinct $v_i,v_j$ derivatives kill $F$, and no third derivative in a $v_i$ survives. A twice-$v_i$ derivative is exactly $-\tfrac12\partial_p\partial_{u_i}F$, so use either no $v$-derivative or one. For no $v$-derivative, fix the subset $T$ of differentiated $u_i$'s; all higher derivatives in a single $u_i$ vanish. The $v$-free part for a core differential operator $D$ is $Df\prod_{j\notin T}u_j$. The rest is uniquely determined by this part, because $Dg=\partial_p(Df)$, and a correction indexed by $i\in T$ vanishes. For different $T$ the $v$-free monomials in $u$ are different, so projection onto the $v$-free part is injective on the entire space with no $v$-derivative. Its image is the derivative module of $f\prod_i u_i$, with series $$1+z$^sH^0_f(z)$. A single $v_i$-derivative gives $-\tfrac12 v_i g\prod_{j\ne i}u_j$; further derivatives not involving $v$ produce an independent odd-at-$i$ sector of series $z$1+z$^{s-1}H^0_g(z)$. The sectors are independent by their $v$-parities. This proves the identity in every degree.

## 2. Application to G_t and proof of defect unimodality

In $G_t$, the core is $K_4$, $p$ is its hub edge, and $s=t-2$. The classical core series are $1+6z+6z^2+z^3$ and $1+3z+z^2$, respectively. For the first, the first derivative rank is six: summing a relation among the edge derivatives over the four triangle flats forces the sum of its six coefficients to vanish. The three opposite-pair flats then force edge coefficients to be negative in opposite pairs; the individual three triangle equations for $abu,abv,auv$ force the remaining three coefficients $x,y,w$ to satisfy $x+y-w=x+w-y=y+w-x=0$. Apolar symmetry gives the second derivative rank. For the second, $K_4/p$ is a triangle with parallel classes; replacing each class by the sum of its variables reduces the classical module to that of the triangle, without changing its dimensions. The three first derivatives of its elementary quadratic are independent.

Write $r=s+3$, $B_j=\binom{s-1}{j}$ with zero padding, and $I_j=\min(B_j,B_{j-1})$. The identity above gives
$$
h^0_d=\binom{s}{r-d}+6\binom{s}{r-d-1}+6\binom{s}{r-d-2}+\binom{s}{r-d-3}
+s(B_{d-1}+3B_{d-2}+B_{d-3}).
$$
Subtract this from [Chahal–Gupta Theorem 2](https://arxiv.org/html/2611.40575v1#S4):
$$
\boxed{\delta_d=\binom{s}{d-1}+s(I_{d-1}+2I_{d-2}).}
$$
If $s=2a$, the first two summands peak at $d=a+1$, and the last peaks at $d=a+2$. Consequently the sum is nondecreasing up to the former and nonincreasing from the latter, and its one intervening difference selects a mode. If $s=2a+1$, each summand has $d=a+2$ as a mode (the padded $I$ sequence has its central two coefficients equal). These monotonicities follow from adjacent binomial ratios. They include $s=1$, when $I$ is zero. This proves revised C for every $G_t$.

## 3. Strict log-concavity of the weighted series

After Pascal expansion, [the same weighted formula](https://arxiv.org/html/2611.40575v1#S4) is
$$
h^\beta_d=B_d+(s+8)B_{d-1}+(3s+13)B_{d-2}+(s+7)B_{d-3}+B_{d-4}
+s\min(B_{d-1},B_{d-2})+2s\min(B_{d-2},B_{d-3}).
$$
The two minima choose independently. Thus $h^\beta$ is the pointwise minimum of four convolutions with the binomial row $B$, whose respective kernels, in degree order, are
$$
(1,2s+8,5s+13,s+7,1),\quad(1,2s+8,3s+13,3s+7,1),
$$
$$
(1,s+8,6s+13,s+7,1),\quad(1,s+8,4s+13,3s+7,1).
$$
Every kernel has strictly positive log-concavity gaps for $s\ge1$, by expansion. Multiplication by $1+z$ preserves strict log-concavity of a nonnegative sequence without internal zeros: its adjacent gap is the sum of the two neighboring original gaps and $a_i a_{i-1}-a_{i-2}a_{i+1}\ge0$, with at least one strict original gap at each positive output index (use zero padding). Repeat $s-1$ times to convolve with $B$. Finally, the pointwise minimum of positive strictly log-concave sequences on a common interval remains strictly log-concave there: use the minimizer at the center index and bound both neighbors by that same sequence. This proves the strict form of revised B for every $G_t$.

## 4. Stronger conclusion: strict log-concavity of the defect itself

The defect is also strictly log-concave on its positive support. After removing its initial factor $z$, expand $\binom{s}{d-1}$ by Pascal and distribute the two separate minima in the boxed formula. The shifted defect is the pointwise minimum of four convolutions with $B$, this time with kernels
$$
(s+1,2s+1),\quad (1,3s+1),\quad (1,s+1,2s),\quad (s+1,1,2s).
$$
The first three are strictly log-concave on their support; for the third the interior gap is $(s+1)^2-2s=s^2+1$. The fourth is not generally log-concave by itself. For $s\ge3$, absorb two factors of $1+z$ from $B$ into it; its new coefficients are $(s+1,2s+3,3s+3,4s+1,2s)$ with three positive gaps $s^2+6s+6$, $s^2+4s+6$, and $10s^2+2s+1$. Repeated binomial smoothing by the remaining $s-3$ factors preserves strict log-concavity. For $s=2$, the sole factor $1+z$ yields $(3,4,5,4)$; for $s=1$, the actual defect is $z+z^2$. Pointwise minimum preserves strict log-concavity at every positive index by the same minimizer argument as above, also when the supports have different lengths and are zero-padded. Thus this entire family satisfies a stronger inequality than Sinclair's unimodality question requires; this is not a claim about arbitrary matroids' defects.

## Verification

- `DefectUnimodality.lean`: kernel-checked Pascal/binomial argument for the closed defect formula, all $s\ge1$.
- `StrictMinConvolution.lean`: kernel-checked weighted closed-form identification and strict log-concavity from the four kernels, all parameters.
- `DefectLogConcavity.lean`: kernel-checks the four-branch identification and strict log-concavity of the shifted defect for every $s\ge1$.
- `verify_finite_ranks.py`: independent exact-rational construction of the graphic flat lattice and cyclic-space ranks for $t=3,4,5,6$; run `python3 verify_finite_ranks.py`. These checks are diagnostics; the proof is not based on a finite parameter cutoff.

Lean 4.35.0, using only Std: run `lean DefectUnimodality.lean` and `lean StrictMinConvolution.lean`. The focal Lean theorems use only standard Lean axioms (propext, Classical.choice, Quot.sound). The attachment identity and the application of Chahal–Gupta's weighted-series theorem are written mathematical arguments, not an end-to-end Lean formalization of matroid theory.

To check the last file, first compile the local dependency with `lean -o StrictMinConvolution.olean StrictMinConvolution.lean`, then run `LEAN_PATH=. lean DefectLogConcavity.lean`.
