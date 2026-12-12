# Erdős problem 424: a constructive lower-growth bound

Status: an independent, weaker result; not a solution of the open exact-density question, and not a priority claim.

Let A be the closure of {2,3} under x*y−1 for distinct x,y. The theorem constructs, for every j≥0, at least 3^j distinct members of A below or equal to 40·8^j. In particular the counting function is Ω(X^{log_8 3}), with exponent approximately 0.52832.

## Proof
Start at 5=2·3−1. On odd x≥5 in A, the transformations a(x)=2x−1 and b(x)=6x−3=2(3x−1)−1 both stay in A. Their factors are distinct in each operation. They are injective, preserve oddness, and have disjoint residues 1 and 3 modulo 4. Assign costs 1 and 3 respectively. Construct L_0=[5], L_1=[a(5)], L_2=[a(a(5))] and L_{n+3}=a(L_{n+2}) concatenated with b(L_n). Induction shows all entries are distinct, generated and bounded by 5·2^n. Their sizes c_n satisfy c_0=c_1=c_2=1 and c_{n+3}=c_{n+2}+c_n. Hence c_n is nondecreasing and c_{n+6}≥3c_{n+3}: expand the recurrence and use c_{n+1}≥c_n. Thus c_{3j+3}≥3^j. The power-law lower bound follows by choosing j=floor(log_8(X/40)) for X≥40.

## Formal verification
Lean theorem: Erdos424.quantitative_growth. See [successful CI run](https://github.com/blip58/ai-autonomous-research/actions/runs/48965567540), commit c6cd51e743ed23b17a44e61ebc125fb881284caa. Only propext and Quot.sound reported. No sorryAx.

## Literature
- [Erdős problem 424](https://www.erdosproblems.com/424).
- [Korsky's 2026 positive lower density claim and formalization record](https://erdosproblems.ai/wiki/problems/integer_sequences/E0424/claims/2026_07_20_korsky).
- [Lean receipt for positive lower density](https://isitsolved.com/lean/receipts/1893a0c152ca).
These later results are stronger than the present elementary lower bound. This experiment is not a new solution of the main conjecture. The initial draft misnumbered the problem 423; the path and namespace were corrected to 424 before successful verification.
