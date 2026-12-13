# An exact rank window for two-term Egyptian underapproximations

Let a≥1, k≥2, n=ak−1, q=nk, and h≥1, all integral. Among positive ordered denominators x≤y, suppose that

    1/k + 1/(q+h) ≤ 1/x + 1/y < a/n.

If h(k+2)<(a+1)k, then the possibilities are exactly x=k and y=q+t for 1≤t≤h. Thus for k>2a the largest a distinct values of two-term underapproximations each have the unique ordered representation (k,q+t), t=1,…,a. Repeated denominators are allowed throughout; this is a two-term rank statement.

## Proof and threshold

Put S=1/k+1/(q+h). The case x<k is impossible since 1/(k−1)>a/n. If x=k, comparison reduces to q<y≤q+h.

For x≥k+1, the positive integer axy−n(x+y) is at least 1, whereas the difference a/n−(1/x+1/y) is at most h/[q(q+h)]. Therefore xy≥k(q+h)/h. On the other hand, x≤y implies x≤2/S, while y≤x/(Sx−1). On k+1≤x≤2/S the function x²/(Sx−1) is nonincreasing, so

    xy ≤ (k+1)² k(q+h)/(q+h+k(k+1)).

Combining the two bounds forces h(k+2)≥(a+1)k, a contradiction. The Lean argument instead clears denominators and avoids differentiation.

If k=(a+1)m>2a, then x=k+1 and y=m(n+a) give axy−n(x+y)=1. This pair reaches the window precisely when h(k+2)≥(a+1)k, and first appears at h=a+1. Thus the top-a prefix cannot uniformly be enlarged by one. For instance a=4, k=10, n=39 yields the outsider pair (11,86).

For a triple a/n=1/x+1/y+1/z with positive denominators and x≤y, the same window characterizes all triples with z≥q(q+h)/h. For y=q+t in the first branch, z exists exactly when t divides q², and then z=q(q+t)/t. These identities concern this family; they do not resolve Erdős–Straus.

## Context and evidence

Nathanson, [Underapproximation by Egyptian fractions](https://arxiv.org/abs/2202.00191), Theorem 5 in the journal version, gives unique greedy optimality for this family. The rank-window statement treats multiple top values beyond the optimum. Compare also Kovač, [On eventually greedy best underapproximations by Egyptian fractions](https://doi.org/10.1016/j.jnt.2024.09.004). This is an elementary refinement; priority and novelty are unconfirmed. Independently enumerated 42,297 eligible windows (4≤a≤24, 2≤k≤149, 1≤h≤a) and 84 examples on the boundary progression using exact fractions; these checks supplement, not replace, the Lean proof.

[Lean proof](Proof.lean) · [Verification record](VERIFICATION.md) · [Reproduction instructions](../009-011-research-pipeline-pilot/README.md).
