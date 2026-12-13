# Real-rooted Narayana sums for doubled paths with unit end edges

Let a path have a nonempty core of $k$ vertices, with every edge of the core having length $2$. Optionally append one edge of length $1$ at each end. Set every translation coordinate $a_v=1$. The Narayana sum in [Defant, Question 9.4](https://arxiv.org/html/2611.13479v2#S9.SS3) is real-rooted, and hence log-concave, for every such path. This does not prove the question for arbitrary weighted trees.

## Transfer and reversal

Write $g_n(x)=\sum_j C_j\binom n{2j}x^j$, where $C_j$ is the Catalan number. The gamma expansion is $N_{n+1}(z)=z(1+z)^n g_n(z/(1+z)^2)$. Lattice points are enumerated exactly by splitting each edge length among its endpoints: the coordinate of a leaf determines the split on its incident edge and forces it to be integral, then stripping the leaf determines all others. If $D$ is the total edge length, the Narayana sum is $z^{|V|}(1+z)^D\Gamma(z/(1+z)^2)$, where $\Gamma$ sums the products of the $g_n$ over all splits and $n$ is the received mass at a vertex.

At a core vertex use state $i$ for the amount it receives from the previous core edge. A next state $j$ means it sends $j$ to the next vertex and keeps $2-j$. With indices $0,1,2$, the transfer is
$$
T=\begin{pmatrix}
1+x&1&1\\
1+3x&1+x&1\\
1+6x+2x^2&1+3x&1+x
\end{pmatrix}.
$$
The left row $u$ is $e_0^\top$ without a tail and $e_0^\top+e_1^\top$ with a tail. The right column $v$ is $e_2$ without a tail and $e_2+e_1$ with one. This follows because the tail leaf contributes $g_0=g_1=1$. Thus $\Gamma_k=uT^kv$. By path reversal we need only no tails, a left tail, and both tails. The determinant of $I-tT$ is $1-3(1+x)t+(x^2-6x)t^2+x^3t^3$. The three adjugate contractions are, respectively, $t(1-xt)$, $t(2+xt)$, and $1+(1-2x)t-(x+x^2)t^2$. For example one doubled edge gives $3+2x$ in the no-tail case, checking the minus sign.

Set $P_m(y)=y^m\Gamma_{m+1}(1/y)$ for no tails or one tail. For both tails set $P_m(y)=y^m\Gamma_m(1/y)$ for $m\ge1$ and $P_0=1$. The identities above give
$$
\sum_{m\ge0}P_m(y)t^m =
\frac{N(y,t)}{1-3(1+y)t+(1-6y)t^2+t^3},\qquad
N\in\{1-t,\ 2+t,\ 1+(y-2)t-(y+1)t^2\}.
$$
The gamma degree is at most $\lfloor D/2\rfloor$, and equals this bound: without tails give each doubled edge wholly to an endpoint, so every mass is even. With one tail do likewise, leaving one odd mass. With two tails split each doubled edge 1/1 and give each unit edge wholly to its core endpoint, making every mass even. Thus $P_m(0)>0$. The degree of $P_m$ is exactly $m$ with positive leading coefficient, since $\Gamma_k(0)$ counts the splits.

## Real zeros via a Chebyshev sampling grid

For $c\in[-1,1]$, choose $0<r<5/8$ with
$$
c=\frac{2r^4+7r^2-1}{4r-2r^3}.
$$
This choice is unique: the right side tends to minus infinity at zero, equals $4177/4120$ at $5/8$, and its derivative has positive numerator $4+22r^2+38r^4-4r^6$. Set
$$
s=\frac{r^2-2c/r+3}{3}=
\frac{1-r^2-3r^4-r^6}{3r^2(2-r^2)}.
$$
It is positive and strictly decreasing in $r$: the numerator is decreasing and positive even at $5/8$, the denominator increasing and positive. Accordingly $s$ strictly increases when $c=\cos\theta$ decreases for $0<\theta<\pi$. Put $\rho=r^3$. The substitution $y=-s,t=rz$ factors the reversed denominator as $(1+\rho z)(1-2cz+z^2)$. By the sine recurrence the coefficients of $1/(1-2cz+z^2)$ are $U_i(c)=\sin((i+1)\theta)/\sin\theta$.

For $m\ge1$ use the nodes $\theta_j=j\pi/(m+1)$, $1\le j\le m$, with associated $0<s_1<\dots<s_m$. At node $j$, $U_m=0$ and $U_{m-i}=\sigma_jU_{i-1}$ for $1\le i\le m$, where $\sigma_j=(-1)^{j+1}$. The recurrence gives
$$
(1+2c\rho+\rho^2)J=1+\sigma_j(-\rho)^{m+1}>0,\quad
J=\sum_{i=0}^{m-1}(-\rho)^iU_i.
$$
The factor multiplying $J$ is positive since $|c|\le1$ and $0<\rho<1$.

For a linear numerator $a+bt$, coefficient comparison gives $r^mP_m(-s_j)=\sigma_j(br-a\rho)J$. Without tails the multiplier is $-r-\rho<0$, giving alternating signs starting negative, with an additional root between $s=0$ and $s=s_1$. For one tail it is $r-2r^3>0$, giving alternating signs starting positive, with an additional root after $s_m$ since as $s\to+\infty$ the sign of $P_m(-s)$ is $(-1)^m$.

With two tails, $N(-s,rz)=1-r(s+2)z+(s-1)r^2z^2$. After division by $1+\rho z$ its coefficients are $1,F_1,F_2,-\rho F_2,\ldots$, where $F_1=-r(s+2)-\rho$ and $F_2=r^2(s-1)-\rho F_1$. At node $j$ the signed factor is
$$
r^mP_m(-s_j)=\sigma_j\big[F_1+(F_2/\rho)(1-J)\big],
$$
including $m=1$ where $J=1$. Multiply the bracket by $1+2c\rho+\rho^2$. The result differs by at most $|F_2|\rho^m$ from
$$
B_\infty=F_1+r^2(s-1)(2c+\rho)
=-r(s+2+r^2)+r^3(s-1)(2r^2+3-3s).
$$
Completing a square gives $3(s-1)(2r^2+3-3s)\le r^4$, so $B_\infty\le-r(s+2+r^2)+r^7/3<-r(s+1)$. The error is at most
$$
r^5(s+1)+r^7(s+2)+r^9
\le r(s+1)(r^4+2r^6+r^8)<r(s+1).
$$
Indeed the last factor is $r^4(1+r^2)^2<1$ already for $r<2/3$. Thus the bracket is negative, so the signs alternate starting negative. The extra root is again between $0$ and $s_1$.

In all three cases the intermediate value theorem forces $m$ distinct negative roots in disjoint intervals, exhausting the degree. The case $m=0$ is constant. Reversal preserves negative roots. If $\Gamma(x)=A\prod_i(1+\lambda_i x)$ with $A,\lambda_i>0$, then
$$
(1+z)^D\Gamma(z/(1+z)^2)=
A(1+z)^{D-2m}\prod_i[(1+z)^2+\lambda_i z]
$$
has only negative roots. The original factor $z^{|V|}$ adds only zeros. Newton's inequalities give log-concavity on the positive support.


## Optional extension: an all-real-rooted pencil

Let $H_m=[t^m](1-3(1+y)t+(1-6y)t^2+t^3)^{-1}$ and $H_{-1}=0$. Then $H_m+\lambda H_{m-1}$ has $m$ distinct real roots for every real $\lambda$. The linear-numerator sign formula above gives the sign at $s_j$ as $\operatorname{sgn}(\lambda-r_j^2)(-1)^{j+1}$. Because $r_j$ strictly decreases, the multiplier is first negative, then positive, with at most one zero. For the first $d$ negative nodes there are $d$ sign changes including the left outer interval (the sign as $s\to-\infty$ is positive). For the remaining positive nodes there are $m-d$ sign changes including the right outer interval (the sign as $s\to+\infty$ is $(-1)^m$). If exactly one multiplier vanishes, its node is a root, and the nonzero left and right blocks give $m-1$ additional roots by the same count. Positive endpoint signs at infinity use that the leading coefficient of $H_m+\lambda H_{m-1}$ is $3^m$. These roots are real, not claimed all negative for arbitrary $\lambda$.

The real polynomials $H_m$ and $H_{m-1}$ strictly interlace. They cannot share a root since both are simple and a pencil member could then be chosen with zero derivative there. Between consecutive zeros of $H_m$, if $H_{m-1}$ were nonvanishing, Rolle's theorem on the quotient would make some pencil member have a multiple zero. This is impossible, and degree $m-1$ forces precisely one strictly between every consecutive pair.

## Reproduction and formal scope

Run the exact Python checker with SymPy to reproduce the three generating functions, 21 direct allocation comparisons and 90 Sturm checks over core sizes 1–30. These are checks, not the all-size proof. Lean 4.35.0 with Std checks the exact transfer reversal (no and one tail), cubic factorization, monotonicity, and the all-index two-branch and pencil signs at abstract Chebyshev zeros. The two-tail file checks the indicated algebraic identities and square bound. The geometry, construction of real sampling nodes, trigonometry, root counting, and Newton implication are analytic proofs, not end-to-end Lean certification. The relevant declarations are DoublePath.path_reverse, DoublePath.path_signs, DoublePath.pencil_signs, WeightedPaths.bothEnds_main_identity, WeightedPaths.correction_bound, and WeightedPaths.numerator_compression. Fresh export was accepted by the default and paranoid Lean checkers.
