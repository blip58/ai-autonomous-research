"""Independent gamma DP vs signed-Appell block gluing for general 1/2 weighted paths."""
from itertools import product
from math import comb
import sympy as S
x,X=S.symbols("x X")
def gamma(n):
    return S.Poly(sum(comb(n,2*j)*(comb(2*j,j)//(j+1))*x**j for j in range(n//2+1)),x)
G=[gamma(n) for n in range(5)]
p=[S.Poly(sum((-1)**j*comb(n,2*j)*(comb(2*j,j)//(j+1))*X**(n-2*j) for j in range(n//2+1)),X) for n in range(5)]
T=S.Matrix([[p[i+2-j].as_expr() for j in range(3)] for i in range(3)])
assert S.expand(T.det())==1
J=S.Matrix([[0,1],[1,0]])
Ms=[]
for k in range(1,12):
  A=(T**k).applyfunc(S.expand)
  assert A[0,1]==A[1,2]
  M=S.Matrix([[A[0,2],A[0,1]],[A[1,2],A[1,1]]])
  Ms.append(M)
def direct(weights):
  a=[S.Poly(1,x)]
  for w in (*weights,0):
    b=[sum((v*G[i+w-j] for i,v in enumerate(a)),S.Poly(0,x)) for j in range(w+1)]
    a=b
  return a[0]
checked=0
for n in range(0,11):
  for w in product((1,2),repeat=n):
    if w>w[::-1]:continue
    core=[1]
    for e in w:
      if e==2:core[-1]+=1
      else:core.append(1)
    v=S.Matrix([[1,0]])
    for i,k in enumerate(core):
      v=(v*Ms[k-1]*(J if i+1<len(core) else S.eye(2))).applyfunc(S.expand)
    d=sum(w)
    ga=direct(w)
    expected=S.Poly(sum(int(ga.nth(i))*(-1)**i*X**(d-2*i) for i in range(ga.degree()+1)),X)
    assert S.Poly(v[0,0],X)==expected,(w,expected,v)
    assert ga.count_roots(-S.oo,0)==ga.degree(),w
    checked+=1
print(checked,'mixed patterns up to reversal, all matched and real-rooted')
