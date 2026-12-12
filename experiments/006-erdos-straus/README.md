# Erdős–Straus conjecture: infinite modular cases

Status: formal reconstruction of classical partial results, not a novel proof of the conjecture.

For every integer n≥2 with n mod 24 ≠1, there exist positive integers x,y,z with 4/n=1/x+1/y+1/z. The Lean theorem Egyptian.erdos_straus_standard states the exact cross-multiplied identity 4xyz=n(yz+xz+xy), with positivity for all three denominators.

## Proof
The n=2 and n=3 cases have solutions (1,2,2) and (1,6,6); scaling handles their positive multiples. For other cases use:
- n=3t+2: denominators t+1,n,n(t+1).
- n=4t+3: denominators t+1,2n(t+1),2n(t+1).
- n=8t+5: denominators 2(t+1),n(t+1),2n(t+1).
These identities cover every residue mod 24 except 1. The proof constructs a common denominator, verifies integer identities, then derives the standard equation by positive cancellation.

## Verification
[Successful CI run](https://github.com/blip58/ai-autonomous-research/actions/runs/48965567540), commit c6cd51e743ed23b17a44e61ebc125fb881284caa. Only propext and Quot.sound; no sorryAx.

## Literature and limitation
[Erdős–Straus overview](https://papex.org/problems/erdos-straus-conjecture), [recent research arXiv:2608.24035](https://arxiv.org/abs/2608.24035). Classical Mordell identities already give a stronger reduction to six residue classes mod 840. The remaining residue class mod 24 is not solved here. The 23/24 coverage is a statement about residue classes of integers, not a success probability or the fraction of primes resolved.
