# Sharp fixed-moment bounds for rounding to fair cube vertices

Let X have law P on [0,1]^d, with coordinate means m_i and variances v_i. Let E consist of laws on {0,1}^d with each coordinate marginal Bernoulli(1/2). No independence is assumed. Write M_i = max(m_i, 1-m_i), D_1 = inf_{Q in E} W_{1,l1}(P,Q), and D_2^2 = inf_{Q in E} W_{2,l2}(P,Q)^2.

Then

    D_1 <= sum_i (1/2 - v_i/M_i),
    D_2^2 = D_1 - sum_i (m_i(1-m_i) - v_i).

For every feasible collection of coordinate means and variances, the right-hand side of the first inequality is attained by at least one joint law. The equality for D_2^2 implies sharpness of its resulting upper bound too.

## Proof

For each coordinate, given X_i = x, sample a bit Y_i with success probability

    r_i(x) = 1/2 + (x-m_i)/(2 M_i).

The definition M_i >= max(m_i,1-m_i) makes r_i(x) a probability; its expectation is 1/2. Conditioned on X, one can sample the bits independently from these kernels. Thus the resulting joint law of Y belongs to E. The conditional linear cost for a coordinate is x + r_i(x)(1-2x); averaging gives 1/2 - v_i/M_i. Sum over coordinates.

In any coupling with a vertex target, |x-y|-(x-y)^2=x(1-x) for y in {0,1}. Consequently the difference of the total expected linear and squared costs is independent of the coupling, and taking infima proves the second identity. One also has D_1 = sum_i W_1(P_i,B) for a fair endpoint coin B: every coupling projects coordinatewise, giving one inequality; gluing optimal marginal couplings conditionally on the common source X gives the other. Compactness gives existence of optimal marginal couplings.

To prove sharpness at prescribed scalar m<=1/2, v<=m(1-m), let b=m-v/(1-m), put the source on {b,1}, and give 1 probability p=(m-b)/(1-b). Then the mean and variance are m and (m-b)(1-m)=v, while p<=1/2. Any fair target must send at least 1/2-p of mass from b to 1. Sending all the source mass at 1 to target 1 minimizes cost, since replacing mass (1->0,b->1) by (1->1,b->0) reduces cost by 2(1-b) per unit. The displayed kernel uses exactly this rule (r(1)=1). The case m>=1/2 is its reflection. Coupling the prescribed two-point marginals, for example independently, yields joint sharpness by the exact marginal-distance formula.

For comparison, each improved bound 1/2-v/M is nonnegative and at most sqrt(1/4-v), since v<=M(1-M). The fixed-moment estimate need not equal the true distance for every law with those moments; it is the worst-case distance.

## Scope

These are elementary constructive bounds. Originality is unconfirmed. The project must separately state which algebraic or finite-law lemmas are checked in Lean, and which measure-theoretic and optimal-transport assertions are proved only in this note. The target is the entire fair-marginal class E, not the uniform law on the vertices.

[Lean proof](Proof.lean) · [Verification record](VERIFICATION.md) · [Reproduction instructions](../009-011-research-pipeline-pilot/README.md).

## The other end of the fixed-moment range

For a scalar law with prescribed (m,v), the minimum possible W₁ to the fair endpoint coin over all laws with those moments is

    max(|m−1/2|, 1/2−sqrt(v)).

For any fair bit Y, its cost is 1/2−E[(X−m)(2Y−1)]≥1/2−sqrt(v) by Cauchy–Schwarz; comparing the means gives the other bound. When sqrt(v)≤min(m,1−m), take equally likely atoms m±sqrt(v) and send them to 0 and 1 in order. Otherwise reflect to m≤1/2, and use the law on {0,b} with b=m+v/m and mass m/b at b. This mass is at most 1/2; send it all to 1 and fill the difference from 0. Its cost is 1/2−m. The m=0 or 1 cases are already covered by the first construction. Lean checks both lower bounds in the expectation model and the two-atom attainments.

Mixtures of the two extremal laws keep the prescribed moments. Their W₁ distances to the target vary continuously: two mixture parameters s,t give laws at W₁ distance at most |s−t|, by coupling their common mass identically. Consequently every value between the displayed lower endpoint and the upper endpoint is achieved. This mixture-continuity argument, and the identification with the measure-theoretic W₁, are paper arguments, not Lean theorems in this file.
