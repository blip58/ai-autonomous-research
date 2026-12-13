# A two-port theorem for weighted tree Narayana sums

**Theorem.** Let \(T\) be a finite tree with positive integer edge lengths \(m_e\) and translation coordinates \(a_v\). Call an edge heavy when \(m_e\ge2\), and suppose the heavy edges form a matching. For every heavy edge \(uv\), suppose
\[
(a_u-1)+(a_v-1)+d_1(u)+d_1(v)\le2,
\]
where \(d_1(w)\) counts unit edges incident to \(w\). There is no condition at vertices not incident to a heavy edge. Then the Narayana sum of [Defant, Question 9.4](https://arxiv.org/html/2611.13479v2#S9.SS3) is real-rooted, hence log-concave. This includes paths with arbitrarily large weights separated by unit edges and some branching trees. It does not give log-concavity for arbitrary weighted trees.

## Reduction to stable blocks

Put \(b_v=a_v-1\). The signed Appell transform of the lattice sum is
\[
H(t)=\sum_{\text{splits}}\prod_v \eta_{b_v+k_v}(t),
\qquad
\eta_j(t)=\sum_h(-1)^h C_h\binom{j}{2h}t^{j-2h},
\]
where \(k_v\) is the total mass received and \(C_h\) is the Catalan number. Integral splits correspond bijectively to the lattice points by peeling leaves. We use the signed-to-Narayana transformation and the stability-preserving operator \(z^j\mapsto\eta_j(z)\) from [Defant, §6](https://arxiv.org/html/2611.13479v2#S6); the transform about to be proved stable is not the indexing polynomial.

Write \(f(u)=\sum_{j\ge0}\eta_j(t)u^j\). The Catalan generating function, or its recurrence, gives \(f=1+tuf-u^2f^2\); thus
\[
\sum_{j\ge0}(\eta_{j+1}-t\eta_j)u^j=-uf^2,\qquad
\sum_{j\ge0}(\eta_{j+2}-2t\eta_{j+1}+t^2\eta_j)u^j=-f+u^2f^3.
\]
A potential port \(x\) at an endpoint means multiplying by \(z+x\) before transforming that endpoint. For the heavy edge of length \(m\), introduce two ports total; the budget in the theorem lets us distribute them at the endpoints. If they are opposite, the transformed block is
\[
\sum_{j=0}^m[\eta_{j+1}+x\eta_j][\eta_{m-j+1}+y\eta_{m-j}].
\]
If both are at the first endpoint, it is
\[
\sum_{j=0}^m[\eta_{j+2}+(x+y)\eta_{j+1}+xy\eta_j]\eta_{m-j}.
\]
By symmetry this covers both ways to place both at one endpoint. In either case, with \(w=t+x,\ v=t+y\), the block is
\[
F=A wv+D(w+v)+E-\delta A,\qquad
A=[u^m]f^2,\ D=-[u^{m-1}]f^3,\ E=[u^{m-2}]f^4,
\]
and \(\delta=0\) for opposite ports, \(1\) for same-side ports. This follows by multiplying the two centered series above.

## Jacobi expressions and positivity

Lagrange inversion with \(u f\) gives
\[
[u^n]f^r=\frac{r}{n+r}[s^n](1+ts-s^2)^{n+r}
 =\frac{r}{n+r}d^nP_n^{(r,r)}(z),\qquad
d=\sqrt{t^2+4},\quad z=t/d \quad(t\in\mathbb R).
\]
For the second equality use the [Jacobi Rodrigues formula](https://dlmf.nist.gov/18.5) in coefficient form
\(2^{-n}(z^2-1)^{-r}[h^n]((z+h)^2-1)^{n+r}\), and substitute \(h=-2s/d\). Set \(P=P_m^{(2,2)}\) and \(\beta=2d^m/(m+2)\). The standard [Jacobi derivative identity](https://dlmf.nist.gov/18.9.E15) gives
\[
A=\beta P,\qquad D=-\frac{3\beta P'}{(m+5)d},\qquad
E=\frac{8\beta P''}{(m+5)(m+6)d^2}.
\]
The primes differentiate in \(z\). Since \(P\) has \(m\) distinct zeros in \((-1,1)\) and \(dz/dt=4/d^3\), \(A\) has simple real zeros exhausting its degree \(m\). At every zero \(a\), \(\operatorname{Res}_a(D/A)=-3d(a)^2/[4(m+5)]<0\). The degrees of \(D\) and \(E\) are at most \(m-1\) and \(m-2\). Because \(P\) has real zeros, \(P'^2-PP''\ge0\) on the real line (differentiate its logarithmic derivative off the zeros and take continuity). As \(9(m+6)>8(m+5)\), the displayed formulas show \(D^2-AE\ge0\). Therefore \(\Delta=D^2-AE+\delta A^2\) is a nonnegative real polynomial of degree at most \(2m\).

## A Hermitian stability proof for a block

Every nonnegative univariate real polynomial is a sum of two real squares: take half of each real even-multiplicity zero and one root from each nonreal conjugate pair, and split that factor into real and imaginary parts. Thus \(\Delta=L^2+M^2\) for real polynomials of degree at most \(m\). Consider
\[
K=\frac1A
\begin{pmatrix}D&L+iM\\ L-iM&D\end{pmatrix}.
\]
The polynomial part is a constant Hermitian matrix. At each real pole \(a\), the residue has two equal negative diagonal entries \(\operatorname{Res}_a(D/A)\) and determinant zero, since \(\Delta(a)=D(a)^2\). These residues are negative semidefinite. For \(\operatorname{Im}t>0\), every \(1/(t-a)\) has negative imaginary part; the Hermitian imaginary part of \(K(t)\) is therefore positive semidefinite. If also \(x,y\) are in the upper half-plane then \(\operatorname{diag}(w,v)+K(t)\) has strictly positive definite imaginary part, so has zero kernel. As its determinant is \(F/A\), the two-port block is stable. No choice of analytic square-root branch in the upper half-plane is required.

## Assembly

On each heavy edge, use its two ports for the required unit-edge ends and for \(b_v\) fixed shift units at its two vertices. For each fixed shift unit set its port variable to zero; delete any spare port by differentiating with respect to it, which selects exactly the term in which that port supplied no mass. At each ordinary vertex use the transformed polynomial \(\mathcal A_{z_v}(z_v^{b_v}\prod_h(z_v+x_h))\), with one port per incident unit edge. This is stable by Defant's Proposition 6.2 applied in the \(z_v\) variable (or by its algebraic-symbol proof with identity on the port variables). Multiply the blocks. For each unit edge identify its endpoint ports \(x,y\) with a common \(s\), then differentiate in \(s\) and specialize \(s=0\). Before applying the Appell transform this extracts the coefficient \(z_u+z_v\) of \(s\) in \((z_u+s)(z_v+s)\), so it represents precisely the two possible unit splits. The operations commute with transformation in the vertex variables, and preserve stability or give zero. Identify all surviving vertex variables with \(t\). The output is exactly \(H(t)\) and is not identically zero: its leading coefficient is the positive number of allocations since the Appell polynomials are monic. Thus \(H\) is real-rooted, and Defant's signed-gamma transformation yields real-rootedness of the original Narayana sum. Newton's inequalities imply log-concavity.

## Verification scope

The Lean file checks algebraic identities and conditional inequalities of the local block as stated in its header. The written proof covers the Jacobi inputs, the stability argument, and the lattice reduction; those steps are not formalized end to end. The exact Python checker independently compares direct Narayana allocation and block gluing and checks real roots of example families, as validation rather than a bound on the theorem.

Reproduce with Lean 4.35.0 (Std) and Python 3 with SymPy:

1. Run Lean on TwoPort.lean and HermitianBridge.lean. The checked declarations include the opposite/same-side-port expansion, glue, discriminant nonnegativity conditional on the scalar Laguerre inequality, determinant, and real residue negative semidefiniteness. Default and paranoid Lean export checkers accepted the selected declarations.
2. Run python CheckTwoPort.py for five direct examples with weights, shifts, and unit connections; run python CheckJacobi.py for polynomial identity and residue checks at lengths 2 through 18.

中文：重边可以有任意正整数长度、但必须互不共端点；每条重边两端合计最多两个单位边接口或平移增量时，证明了实根性，进而得到对数凹性。一般加权树不在结论范围；Lean 核验局部代数，不是端到端形式化。
