"""Exact independent checks for the f-series/Jacobi coefficient bridge."""
from math import comb
import sympy as S
t,z=S.symbols('t z')
N=18
eta=[S.Poly(sum((-1)**j*comb(n,2*j)*comb(2*j,j)//(j+1)*t**(n-2*j) for j in range(n//2+1)),t) for n in range(N+1)]
def conv(a,b):
    return [sum((a[j]*b[n-j] for j in range(n+1)),S.Poly(0,t)) for n in range(N+1)]
F2=conv(eta,eta);F3=conv(F2,eta);F4=conv(F3,eta)
def scaled(p,k):
    v=0
    for (j,),a in S.Poly(p,z).terms():
        assert k>=j and (k-j)%2==0
        v+=a*t**j*(t*t+4)**((k-j)//2)
    return S.Poly(S.expand(v),t)
for m in range(2,N+1):
    P=S.jacobi(m,2,2,z)
    beta=S.Rational(2,m+2)
    A=F2[m];D=-F3[m-1];E=F4[m-2]
    assert S.expand(A.as_expr()-(beta*scaled(P,m)).as_expr())==0
    assert S.expand(D.as_expr()-(-3*beta/(m+5)*scaled(S.diff(P,z),m-1)).as_expr())==0
    assert S.expand(E.as_expr()-(8*beta/((m+5)*(m+6))*scaled(S.diff(P,z,2),m-2)).as_expr())==0
    assert A.count_roots(-S.oo,S.oo)==m and S.gcd(A,A.diff()).degree()==0
    # Exact sign of residue through a polynomial identity: at A=0 this says
    # 4(m+5)D/A' = -3(t^2+4).
    _,rem=S.div((4*(m+5))*D+3*S.Poly(t*t+4,t)*A.diff(),A)
    assert rem.is_zero
    assert (D*D-A*E).eval(0)>0
print('Verified all three Jacobi coefficients, simple real poles, exact residue formula and sign test for m=2..18.')
