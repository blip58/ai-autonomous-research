# Experiment 001 — Variance stability

Let P be the law of a random variable X supported on [0,1], and B = (δ₀+δ₁)/2. Then

$$\operatorname{Var}(X)+W_1(P,B)^2\leq 1/4.$$

## Proof

Split the quantile function at probability 1/2, with a median m (splitting any atom at the median if necessary). The lower and upper conditional halves have means a and b and variances L and U. Thus 0 ≤ a ≤ m ≤ b ≤ 1. The law of total variance gives V = (L+U)/2 + (b-a)²/4. The one-dimensional quantile formula gives W₁ = (1+a-b)/2. For the two halves, the Bhatia–Davis inequality gives L ≤ a(m-a) and U ≤ (b-m)(1-b).

The exact identity

$$2(1/4-V-W_1^2)=a(b-m)+(1-b)(m-a)+[a(m-a)-L]+[(b-m)(1-b)-U]$$

has only nonnegative terms on the right, proving the bound. For Bernoulli(p), V = p(1-p) and W₁ = |p-1/2|, so equality holds and the coefficient of W₁² is sharp.

## Verification status

- Exact finite enumeration and SymPy identity check: see `results.txt`.
- Lean: uncompiled draft of scalar algebra only; the quantile and conditional variance reduction is not formalized.
- Novelty: not established. Do not cite as a newly discovered theorem without further review.
