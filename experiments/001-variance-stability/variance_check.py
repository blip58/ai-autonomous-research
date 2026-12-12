from itertools import combinations_with_replacement
import sympy as s
from fractions import Fraction
import math
# Exact integer arithmetic for empirical probability distributions on {0,.1,...,1}.
total=0; eq=0
for n in (2,4,6,8):
    count=equal=0
    for xs in combinations_with_replacement(range(11),n):
        D=n*10
        v=n*sum(x*x for x in xs)-sum(xs)**2
        w=sum(xs[:n//2])+sum(10-x for x in xs[n//2:])
        gap=D*D//4-v-w*w
        assert gap>=0, (xs,gap)
        count+=1; equal+=gap==0
    print(f'n={n}: {count} distributions, {equal} equality cases, 0 counterexamples')
    total+=count; eq+=equal
print(f'Total: {total}; equality: {eq}; counterexamples: 0')
# Verify exact polynomial decomposition of the universal proof's scalar core.
a,m,b,L,U=s.symbols('a m b L U',real=True)
var=(L+U)/2+(b-a)**2/4
w=(1+a-b)/2
rhs=(a*(b-m)+(1-b)*(m-a)+(a*(m-a)-L)+((b-m)*(1-b)-U))/2
assert s.expand(s.Rational(1,4)-var-w**2-rhs)==0
print('Symbolic identity: PASS')
# Exact sharpness for all rational Bernoulli weights in this grid.
for k in range(101):
    p=Fraction(k,100)
    assert p*(1-p)+(p-Fraction(1,2))**2==Fraction(1,4)
print('Sharpness: PASS (101 rational Bernoulli weights)')
