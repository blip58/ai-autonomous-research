# A weighted-star counterexample to real-rootedness in Defant's Question 9.4

**Claim.** The first question in Colin Defant, *Log-Concavity in Narayana Transforms and Stack-Sorting Fibers*, [arXiv:2611.13479v2, Question 9.4](https://arxiv.org/html/2611.13479v2#S9.SS3), has a negative answer. The example is a 216-vertex star. This note makes **no claim about log-concavity**, the second question. It does not determine the smallest counterexample.

## The example

The central vertex has translation coordinate 1. There are 15 leaves with translation coordinate 1 and edge weight 11, and 200 leaves with translation coordinate 15 and edge weight 1. Each allocation gives the central vertex an integer amount $i$ between zero and the edge weight $m$, and gives the associated leaf $m-i$. The leaf coordinates uniquely recover the allocations, and integer leaf coordinates force integer allocations. Thus this construction enumerates all lattice points in the specified Minkowski sum once each.

Let η_m(t) be the signed Appell polynomial from equation (31) of the source:
```
eta_m(t) = sum_{j=0}^floor(m/2) (-1)^j C_j binom(m,2j) t^(m-2j)
C_j      = binom(2j,j)/(j+1).
```
The sum of the shifted indices $q_i-1$ is $D=15\cdot11+200\cdot15=3165$ for every lattice point. Define
```
B(t,z) = sum_{i=0}^11 eta_(11-i)(t) z^i
C(t,z) = eta_15(t) + z eta_14(t)
H(t)   = sum_{j=0}^365 eta_j(t) [z^j] (B(t,z)^15 C(t,z)^200).
```
This is the sum of the products of the η-polynomials over the allocations. It is nonzero and has degree $D$: each product is monic of degree $D$.

If $R(x)$ is the Narayana sum in the question with the common factor $x^{216}$ removed, equation (32) gives, for nonzero $u$,
```
R(-u^2) = u^D H(u^(-1)-u).
```
The identity extends to complex $u\ne0$ since it holds for positive real $u$ and both sides are Laurent polynomials. If the original Narayana sum were real-rooted, then $R$ would be real-rooted. Its nonnegative coefficients and positive constant term would force every root to be strictly negative. For any root $t$ of $H$, let $u$ be a complex root of $u^2+tu-1=0$. We have $u\ne0$ and $R(-u^2)=0$. Consequently $u^2$ is positive real, $u$ is real, and $t=u^{-1}-u$ is real. In other words, real-rootedness of the Narayana sum would imply real-rootedness of $H$.

## Exact contradiction

Set $Q(X)=32^{3165}H((257+X)/32)$ and let $Q_i=[X^i]Q(X)$. Code computes
```
2*Q_0*Q_2 - Q_1^2 > 0 .
```
All quantities are integers. The positive difference has 48,948 bits and its decimal ASCII representation (no newline) hashes to
`9edcaa89a8930c4c493bfa1d37007ba1c4c32d52158f59afac3df285942c8abe` (SHA-256). The hash is for reproduction, not the proof of the sign.

A real-rooted real polynomial $F$ satisfies $\Delta(F)=(F')^2-FF''\ge0$ on the real line. This follows from the product rule $\Delta(fg)=g^2\Delta(f)+f^2\Delta(g)$; for each real linear factor the determinant is a square, and it is zero for a constant. Since $\Delta(Q)(0)=Q_1^2-2Q_0Q_2<0$, $Q$, hence $H$, is not real-rooted. This contradiction proves the claim.

## The packed certificate

The Lean program evaluates the same Taylor data using a second algorithm. Writing the scaled derivatives of order 0, 1, and 2 as a jet, with the second derivative **not** divided by two, its returned values are $Q_0,Q_1,2Q_2$. The factor of two is already included in the third coordinate, so the program verifies `v*s > d*d`.

The code uses the recurrence
```
(d+3) eta_(d+1) = (2d+3) t eta_d - d(t^2+4) eta_(d-1).
```
For $d\ge1$, this follows by comparing coefficients at $t^{d+1-2h}$; dividing the right-hand coefficient by $(-1)^h C_hinom{d+1}{2h}$ gives
```
((2d+3)(d+1-2h) - (d+1-2h)(d-2h) + 4h(h+1))/(d+1) = d+3.
```
The $4h(h+1)$ contribution uses $C_{h-1}/C_h=(h+1)/(2(2h-1))$ at $h>0$ and vanishes at $h=0$. The base is $η_0=1,η_1=t$. First and second derivatives follow from the Appell property. The balanced radix calculation evaluates the product at a large power of two and extracts the required middle coefficient. The no-carry estimate appears in the certificate's source comment.

## Verification

- `python3 verify.py` evaluates $Q_0,Q_1,Q_2$ via an integer Taylor expansion through degree two and by iterating over each leaf in turn. It requires no third-party packages or network access.
- `lean WeightedStarCertificate.lean` (Lean 4.28.0) kernel-checks the strictly positive integer obstruction with `decide +kernel`; the theorem depends only on `propext` and `Quot.sound`.
- `lean LaguerreJet.lean` checks the algebraic Laguerre inequality in an abstract linearly ordered commutative ring, for Taylor jets that are products of linear jets.
- The Narayana-to-Appell transfer and the lattice-point bijection are the mathematical arguments above. No claim of a fully formalized source paper or peer review is made.
