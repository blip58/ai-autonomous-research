# Experiment 001 — Sharp variance–transport stability

Status: exploratory mathematical note, v3 (2026-12-12). AI-assisted; novelty unconfirmed.

## Theorem

Let X be a real random variable supported on [0,1], with law P, cumulative distribution function F, and variance V. Let B=(δ₀+δ₁)/2. Then

$$V+W_1(P,B)^2\leq 1/4.$$

Equality holds **if and only if** P is a point mass in [0,1] or P is supported on {0,1}. The latter includes every Bernoulli parameter, not only 1/2.

## Proof 1 — independent CDF proof and exact remainder

Let X' be an independent copy and T=|X-X'|. Then 0≤T≤1 and E[T²]=2V.
By Tonelli applied to indicators of X≤t<X' and X'≤t<X,
E[T]=2∫₀¹ F(t)(1-F(t)) dt.

By Vallander's 1D CDF formula, d=W₁(P,B)=∫₀¹ |F(t)-1/2| dt (endpoints are irrelevant to Lebesgue integration). Set q=∫₀¹ (F(t)-1/2)² dt. Then E[T]/2=1/4-q. Cauchy–Schwarz gives d²≤q. Thus the exact decomposition is

$$\frac14-V-d^2=(q-d^2)+\frac12 E[T(1-T)].$$

Both terms are nonnegative. The first is the variance of |F(U)-1/2| for U uniform on [0,1]; the second penalizes intermediate pairwise distances. This proves a stronger CDF bound V+q≤1/4 as well.

Equality forces T∈{0,1} almost surely. If the topological support contained two distinct points separated by a distance strictly between 0 and 1, disjoint small neighborhoods of positive probability would violate that condition by independence. Hence the support is a singleton or a subset of {0,1}. Conversely, for a point mass δ_c, V=0 and d=1/2. For Bernoulli(r), V=r(1-r), d=|r-1/2|. Both saturate the inequality. The coefficient of d² is sharp; the bound is attained at every V∈[0,1/4] by suitable Bernoulli laws.

## Proof 2 — original median split

Split the quantile function at probability 1/2, splitting any median atom if needed. Write a,b for means of the lower and upper halves, L,U for their variances, and m for a median separating the halves. Then 0≤a≤m≤b≤1. The total variance formula gives V=(L+U)/2+(b-a)²/4; the quantile transport formula gives d=(1+a-b)/2. Bhatia–Davis gives L≤a(m-a), U≤(b-m)(1-b).

$$2(1/4-V-d^2)=a(b-m)+(1-b)(m-a)+[a(m-a)-L]+[(b-m)(1-b)-U]\geq0.$$

If H=E|X-m| (mean absolute deviation about the median, not median absolute deviation), then H=(b-a)/2, hence d=1/2-H and the inequality is equivalent to V≤H(1-H).

## An arbitrary center

For **every** fixed $c\in[0,1]$, put $H=E|X-c|$, $D=E(X-c)$ and
$T=E[(X-c)^2]$. Then

$$\operatorname{Var}(X)=T-D^2\le H(1-H).$$

Here is a direct proof that avoids quantiles. Set $k=1-2c$ and $R=2c(1-c)$.
For $y=x-c$ with $x\in[0,1]$, the following bounds hold:

$$0\le |y|-ky\le R,\qquad 2y^2\le |y|+ky.$$

For $y\ge0$ use $y\le1-c$. For $y\le0$ use $-y\le c$.
Taking expectations gives $0\le p=H-kD\le R$ and $2T\le H+kD$.
Now use the square identity

$$p^2-2R(H^2-D^2)=(D-kH)^2.$$

When $R>0$, combine this with $p^2\le Rp$ to get $2(H^2-D^2)\le p$.
When $R=0$, we have $p=0$ and $k^2=1$, so the same conclusion holds.
Adding the bound on $2T$ proves the result. At a median this recovers
the transport inequality via the quantile identity in Proof 2.
For $X$ equally likely to be 0 or 1, every center gives equality.
The restriction on $c$ matters: for $X=0$ and $c=2$ the right side is negative.

This extension also follows from Proof 2 and concavity. A median minimizes
$E|X-c|$ and the maximum on the interval is at an endpoint. The function
$h(1-h)$ is concave, so it suffices to check the median and endpoints.
At the endpoints the claim follows from $E[X^2]\le E[X]$. This is a useful
check on the direct argument and a reason for caution about novelty.

## General interval and transport order

For X supported on [A,C], R=C-A>0 and B_R=(δ_A+δ_C)/2, affine scaling gives

$$\operatorname{Var}(X)+W_1(P,B_R)^2\leq R^2/4.$$

For 1≤p<∞, any coupling on [A,C] satisfies |x-y|^p≤R^{p-1}|x-y|; taking a W₁-optimal coupling gives W_p^p≤R^{p-1}W₁. Consequently

$$\operatorname{Var}(X)+\frac{W_p(P,B_R)^{2p}}{R^{2p-2}}\leq R^2/4.$$

All endpoint Bernoulli laws attain equality for every p, so the coefficient and deficit exponent 1/(2p) in the implied transport bound cannot be improved uniformly near the maximizer. For p>1, interior point masses do not attain equality; endpoint Bernoulli laws are the complete equality class, by the equality classification for p=1 and strict inequality for δ_c with A<c<C. The degenerate R=0 case has zero variance and zero transport distance and is treated separately.

## Verification scope

Exact grid enumeration tests the CDF decomposition, equality classification and all
eleven grid centers. At a sample median the test compares the direct absolute
deviation with the CDF distance. Counts include repeated laws represented at
different sample sizes. See results.txt and references.md.

The Lean file treats the scalar identities, finite weighted Jensen, the finite
weighted absolute-deviation inequality and the centered-moment inequality for a
measurable random variable on a probability space. The latter uses the difference
of centered moments for variance. The identification with the Wasserstein distance,
classification of equality for arbitrary laws and transport-order extension remain
paper arguments. No publication or priority claim is made.
