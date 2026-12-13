# Sharp finite-law transport stability for Cantelli's inequality

Let X have mean 0 and variance at = a t with a>0 and t≥0. Put Z=(X+t)/(a+t) and q=t/(a+t). The event X≥a becomes Z≥1, E Z²=E Z=q, and the equality-law target becomes Bernoulli(q) on {0,1}. Set p=P[Z≥1], d=q−p, and u=E[(Z−1)₊].

Since Z²≥1 on the tail, p≤q. If p<1, define r=d/(1−p); otherwise take r=0. Send all tail points to 1, and send an r fraction of the mass at each other point to 1. The target has mass p+r(1−p)=q at 1. As E[ZY]=r q+(1−r)(p+u), this coupling has cost

    E[(Z−Y)²] = 2(1−r)(d−u) ≤ 2d.

Undoing the affine change gives W₂²(Law(X), (1−q)δ_(−t)+qδ_a) ≤ 2(a+t)² d. This argument also works for square-integrable real random variables; the Lean file uses rational finite laws with nonnegative, possibly unnormalized weights. Normalizing divides both mass deficits and costs by the same total. Any coupling to a two-point target is represented by its conditional fraction sent to the upper point, after pooling repeated locations.

## Sharpness

For rational 0<e<1/2, use weights (1+e)(2−3e), 2, e(1−e) at 1,e,−1 respectively, without normalization. Then twice the first moment equals the total mass, and the first and second moments coincide. The unnormalized deficit is e(1+e). The cost-minimizing coupling sends all source mass at 1 to 1, then enough mass from e to 1, and no mass from −1 to 1. This follows because at fixed target mass minimizing the cost is equivalent to maximizing the first moment sent to 1. Its cost-to-deficit ratio is 2(1−e), approaching 2. The Lean lower bound quantifies over all split functions, not just the split used for the upper bound.

## Scope and source

The classical starting point is Cantelli’s inequality and its two-point equality law, e.g. Ion, Klaassen and van den Heuvel, [Sharp Inequalities of Bienaymé–Chebyshev and Gauß Type for Possibly Asymmetric Intervals](https://doi.org/10.1007/s11749-022-00844-9), Theorem 2.1. We do not claim that the stability bound is new, nor that a general measure-theoretic Wasserstein API is formalized. The exact Lean statements in this experiment are the finite rational coupling construction, cost bound and sharpness.

## Exact worst-case profile when both q and p are prescribed

For 0≤p<q<1, the preceding coupling also gives the stronger bound

    sup_{law with these q,p} inf_{coupling} E[(Z−Y)²]
      = 2(1−q)(q−p)/(1−p).

Indeed r=(q−p)/(1−p) is fixed and u≥0, proving ≤. For sharpness take 0<e<1−r, put y=r+e, z=−r(1−y)/e, L=r(1−r)+e², and give the locations 1,y,z respective unnormalized weights pL,(1−p)r(1−r),(1−p)e². The first and second moments are both qL, the tail is pL, and total mass is L. All mass at 1 can go to target 1, with enough mass at y to fill the remaining deficit (q−p)L. This is optimal by the same priority-by-location rule. Its normalized cost is 2(1−r−e)(q−p); rational e→0 gives the asserted supremum. The supremum statement does not assert attainment. The finite rational Lean formulation uses a lower witness for every proposed smaller rational coefficient, avoiding any appeal to limits in the formal file.

[Lean proof](Proof.lean) · [Verification record](VERIFICATION.md) · [Reproduction instructions](../009-011-research-pipeline-pilot/README.md).
