from itertools import combinations_with_replacement
from fractions import Fraction as Q
from collections import Counter
import sympy as s

if not __debug__:
    raise RuntimeError("Exact checks require Python assertions. Disable optimization.")

# Exact integer arithmetic for empirical CDFs on {0,1/k,...,1}.
def check(n, k):
    count = equal = 0
    for xs in combinations_with_replacement(range(k+1), n):
        freq = Counter(xs)
        c = 0
        z = []
        for j in range(k):
            c += freq[j]
            z.append(abs(2*c-n))
        v_num = n*sum(x*x for x in xs)-sum(xs)**2
        # denominator 4*n^2*k^2 for the deficit
        w_num = sum(z)
        gap = n*n*k*k-4*v_num-w_num*w_num
        assert gap >= 0, (n,k,xs)
        jensen = k*sum(t*t for t in z)-w_num*w_num
        pair = n*n*k*k-k*sum(t*t for t in z)-4*v_num
        assert jensen >= 0 and pair >= 0 and gap == jensen+pair
        equality = xs[0]==xs[-1] or all(x in (0,k) for x in xs)
        assert (gap==0)==equality
        # Direct sample calculation, independent of the CDF. Duplicates give
        # rational weights. Both sides below have denominator (n*k)^2.
        for center in range(k + 1):
            h = sum(abs(x - center) for x in xs)
            slack = h * (n*k - h) - v_num
            assert slack >= 0, (n, k, xs, center)
            if center == xs[n//2]:
                assert 2*h + w_num == n*k and 4*slack == gap
        count += 1
        equal += gap==0
    return count,equal

if __name__ == '__main__':
    total = eq = 0
    for n in range(1,9):
        c,e=check(n,10)
        print(f'n={n}, grid=10: {c} distributions, {e} equality cases')
        total+=c;eq+=e
    print(f'Total: {total}; equality: {eq}; counterexamples: 0')
    print(f'All centers: {11*total} cases; median/CDF cross-checks: {total}')
    a,m,b,L,U=s.symbols('a m b L U',real=True)
    var=(L+U)/2+(b-a)**2/4
    w=(1+a-b)/2
    rhs=(a*(b-m)+(1-b)*(m-a)+(a*(m-a)-L)+((b-m)*(1-b)-U))/2
    assert s.expand(s.Rational(1,4)-var-w**2-rhs)==0
    print('Original scalar identity: PASS')
    for k in range(101):
        p=Q(k,100)
        assert p*(1-p)+(p-Q(1,2))**2==Q(1,4)
    print('Sharpness: PASS (101 rational Bernoulli weights)')
