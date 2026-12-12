# Collatz: affine residue-class descent certificates

Status: formal reconstruction and computational application of classical parity-vector ideas; not a proof of Collatz convergence.

Let T(n)=n/2 for even n, (3n+1)/2 for odd n. Let c(n,t)=3^o where o counts the odd steps among the first t iterates. For every natural n,t,q the Lean proof establishes
    T^t(n+2^t q)=T^t(n)+c(n,t)q.
It follows that if c(n,t)<2^t and T^t(n)+c(n,t)<n+2^t, then every lift n+2^t q with q≥1 descends in at most t steps.

## Residue census
For s and a in [0,2^s), use n=2^s+a. The certificate search checks 0≤t≤s and, if successful, proves descent for all n+2^s(q+1), q≥0 (i.e. all numbers in that residue class at least 2·2^s+a). No assertion is made about the smaller representatives.

The Lean evaluator returned 3870 out of 4096 classes for s=12. Independent Python enumeration:
| s | Certified classes | Total |
|---|---:|---:|
| 12 | 3870 | 4096 |
| 16 | 63422 | 65536 |
| 20 | 1021248 | 1048576 |

These are counts from finite computation, not a formal theorem that the census itself is exact. The generic certificate implication is kernel-checked and applies to every certified class.

## Proof
T(n+2q)=T(n)+q for even n and T(n)+3q for odd n. Induct on t using the same parity at the first step, then compare affine coefficients. Since c<2^t, strict descent at q=1 propagates to every larger q.

## Verification and literature
[Successful CI run](https://github.com/blip58/ai-autonomous-research/actions/runs/48965567540), commit c6cd51e743ed23b17a44e61ebc125fb881284caa. Theorems affine_lift, lifted_descends and good_residue_descends report only propext, Quot.sound, no sorryAx.
Terras (1976) and Everett (1977) established classical stopping-time density results. See [recent parity-vector research](https://arxiv.org/abs/2605.13886). This computation does not improve those density theorems, establish convergence for all integers, or close the remaining classes.
