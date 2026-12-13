# All paths with edge lengths one or two

For every path with each edge of length 1 or 2, and every translation coordinate equal to 1, the Narayana sum of [Defant, Question 9.4](https://arxiv.org/html/2611.13479v2#S9.SS3) is real-rooted. In particular its coefficients are log-concave. This is a special case of the question about arbitrary weighted trees.

## Signed transform and blocks

Use the gamma expansion and unique integral edge splits described in [the doubled-path proof](PROOF.md). Let \(D\) be the sum of edge lengths and \(\Gamma(x)\) the univariate gamma sum. Define
\[
H(X)=X^D\Gamma(-1/X^2),\qquad
p_j(X)=X^jg_j(-1/X^2).
\]
Thus \(H\) is the sum of products of the \(p_j\), in which \(j\) is the total mass received at each vertex. In the transfer at a doubled edge only \(0\le j\le4\) is needed, and the five \(p_j\) are \(1,X,X^2-1,X^3-3X,X^4-6X^2+2\). Set \(T_{ij}=p_{i+2-j}(X)\) for \(0\le i,j\le2\). Split the path at every unit edge into nonempty doubled cores, including single vertices. For a core of \(k\ge1\) vertices, let
\[
p=(T^k)_{02},\quad q=(T^k)_{12}=(T^k)_{01},\quad r=(T^k)_{11},\qquad
M_k=\begin{pmatrix}p&q\\q&r\end{pmatrix}.
\]
The equality of the two expressions for \(q\) follows because \(T\) is invariant under transposition followed by reversal of both indices.

Let \(h=0,1\) be the amount a separating unit edge sends to its right endpoint. For the core on its left, the endpoint receives \(1-h\), so its right sentinel state is \(j=1+h\); for the next core its left state is \(i=h\). With \(J\) the two-by-two swap matrix and \(e_0=(1,0)^\top\), summing over these choices gives
\[
H=e_0^\top M_{k_1}J M_{k_2}J\cdots J M_{k_b}e_0.
\]
At the path endpoints there is no incoming mass on the left (\(i=0\)) and no extra mass on the right (\(j=2\)). This also covers consecutive unit edges, for which some cores have one vertex.

## Each core sends upper-half-plane ratios to upper-half-plane ratios

Write \(\mathbb H=\{X:\operatorname{Im}X>0\}\). We prove that for fixed \(X\in\mathbb H\), \(p\ne0\), \(q/p\in\mathbb H\) and
\[
t\longmapsto(qt+r)/(pt+q)
\]
maps \(\mathbb H\) into itself.

First let \(m=k-1\) and use \(H_m(y)\) for the coefficient of \(t^m\) in the reciprocal cubic from the real-rooted pencil [proved here](PROOF.md). This is a different polynomial from the signed-transform \(H(X)\) above. From the no-tail and one-tail numerators \(1-t\) and \(2+t\), the numerator for the single added boundary state \(q\) is their difference \(1+2t\). Equivalently \(T_{\rm signed}=X^2\operatorname{diag}(X^i)T_{\gamma}(-1/X^2)\operatorname{diag}(X^{-i})\), so
\[
 A(y)=H_m(y)-H_{m-1}(y),\quad
 p=(-1)^m A(-X^2),\quad
 \frac qp=X\frac{H_m(y)+2H_{m-1}(y)}{H_m(y)-H_{m-1}(y)}
 \bigg|_{y=-X^2}.
\]
Here \(A\) has distinct negative real zeros, so \(p\) has distinct real nonzero zeros. The case \(m=0\) gives \(p=1\) and \(q/p=X\).

For \(m\ge1\), strict interlacing and positive leading coefficients imply the residues of \(f(y)=H_m(y)/H_{m-1}(y)\) at its real poles are negative. For clarity, if \(\beta_j\) is the \(j\)-th root of \(H_{m-1}\) increasing, it lies between the \(j\)-th and \((j+1)\)-st roots of \(H_m\), so \(H_m(\beta_j)\) has sign \((-1)^{m-j}\) and \(H_{m-1}'(\beta_j)\) has sign \((-1)^{m-1-j}\). The polynomial part of \(f\) is linear with positive slope. Thus \(f'(y)>0\) wherever it is finite on the real line. Since the ratio in the previous display is \(1+3/(f(y)-1)\), the residue of \(q/p\) at a real pole \(a\ne0\) is \(-3/(2f'(-a^2))<0\). Its polynomial part is exactly \(X\), by parity and leading coefficients. It follows that \(\operatorname{Im}(q/p)>0\) on \(\mathbb H\).

Next set \(\Delta_k=q^2-pr\). Since \(\det T=1\), \(\Delta_k\) is entry \((0,2)\) of \((\operatorname{adj}T)^k\). The characteristic coefficients of \(\operatorname{adj}T\) give
\[
\begin{split}
&\Delta_0=0,\quad \Delta_1=1,\quad \Delta_2=6X^2+2,\\
&\Delta_k-\Delta_{k-1}
=3X^2(2\Delta_{k-1}-\Delta_{k-2})+3\Delta_{k-2}+\Delta_{k-3}\quad(k\ge3).
\end{split}
\]
For example \(\operatorname{tr}T=3(X^2-1)\), \(\operatorname{tr}\operatorname{adj}T=1+6X^2\), and the determinant is 1, so the difference formula is Cayley–Hamilton. It implies by induction \(\Delta_k>0\) on the real axis for all \(k\ge1\), and \(\deg\Delta_k\le2(k-1)\). As a positive real polynomial in one variable it is a sum of two real squares \(A_1^2+A_2^2\): factor into complex conjugate pairs and take real and imaginary parts of one factor from each pair with the leading scalar's positive square root. Thus both degrees are at most \(k-1\).

Consider the rational matrix
\[
K=\frac1p\begin{pmatrix}q&A_1+iA_2\\A_1-iA_2&q\end{pmatrix}.
\]
The polynomial part is \(XI\) plus at most a constant Hermitian matrix, by the degree bound (a constant is possible when \(k=1\)). At a real pole \(a\) its residue is Hermitian, with equal diagonal entries equal to the negative residue of \(q/p\). The determinant of the residue vanishes because \(\Delta_k=q^2\) at \(p=0\). Thus every residue is negative semidefinite. Since \(\operatorname{Im}(1/(X-a))<0\) on \(\mathbb H\), the Hermitian imaginary part \((K-K^*)/(2i)\) is positive definite there, including the strictly positive contribution of \(XI\). For all complex \(s,t\) with nonnegative imaginary parts, \(\operatorname{diag}(s,t)+K\) therefore has zero kernel. Its determinant is
\[
st+(q/p)(s+t)+r/p\ne0.
\]
Indeed the determinant of \(K\) is \((q^2-\Delta_k)/p^2=r/p\). If \(t\in\mathbb H\) then \(pt+q\ne0\), and substituting \(s=-(qt+r)/(pt+q)\) in the determinant shows that this \(s\) has negative imaginary part. Hence the asserted ratio lies in \(\mathbb H\).

## Gluing and conclusion

Starting at the right, \(M_{k_b}e_0=(p,q)^\top\) has nonzero first entry and upper-half-plane ratio of second to first. If a vector has the form \(v_0(1,t)^\top\) with \(v_0\ne0\) and \(t\in\mathbb H\), multiplying by the next \(M_kJ\) on the left yields \(v_0(pt+q,qt+r)^\top\). The core result preserves both properties. Therefore \(H(X)\ne0\) on \(\mathbb H\). It has real coefficients, so it has only real roots. As \(\Gamma(0)>0\), every gamma root is nonzero; if \(\Gamma(u)=0\), a square root of \(-1/u\) is an \(H\)-root, so \(u\) must be real and negative. The factorization in [the doubled-path proof](PROOF.md) then gives real roots of the Narayana sum and Newton's inequalities give log-concavity.

In fact the nonzero roots of the final Narayana sum are simple. At every real argument each block has determinant \(-\Delta_k<0\), so the two coordinates of the final vector cannot vanish together. The ratio of its second to first coordinates is rational and maps the upper half-plane to itself. Such a ratio can have only simple real poles: the leading term of a pole of order at least two would make its imaginary part take both signs on a sufficiently small upper semicircle. Thus the first coordinate has simple real zeros, including zero when \(D\) is odd; parity forces \(\deg\Gamma=\lfloor D/2\rfloor\) and simplicity of each gamma root. The quadratic factors in the final transformation have distinct negative roots and share none with each other or with the extra \(-1\) for odd \(D\).

This is a written mathematical proof. The companion Lean certificates cover the algebraic local ingredients, including the all-core minor positivity, actual transfer-to-numerator formulas, determinant identity and complementary-state gluing in BinaryPath.lean. They do not cover the complex function theory, the lattice-point model, or end-to-end real-rootedness. No conclusion is claimed for paths with an edge longer than two or for arbitrary branching.

Run check_mixed.py with SymPy to compare direct gamma dynamic programming to the signed block factorization and exact negative-root counts for all 1,086 edge words up to reflection of length at most ten. These tests are independent of the proof and not a bound on its scope.
