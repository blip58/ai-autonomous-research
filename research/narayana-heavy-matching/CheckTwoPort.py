from itertools import product
from functools import cache
from math import comb, prod, factorial
from sympy import symbols, Poly, oo
x=symbols('x')
def add(a,b):
 return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
 h=[0]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):h[i+j]+=v*w
 return h
def mult(a):
 p=[1]
 for b in a:p=mul(p,b)
 return p
def nar(n):
 return [comb(n+1,k)*comb(n+1,k+1)//(n+1) for k in range(n+1)]
def ap(n,r):
 # [u^n]f^r from Jacobi Rodrigues; no allocation enumeration
 h=[0]*(n+1)
 for j in range(n//2+1):
  h[n-2*j]=(-1)**j*r*factorial(n+r-1)//(factorial(j)*factorial(r+j)*factorial(n-2*j))
 return h
def block(m,a,b):
 assert a+b<=2
 A=ap(m,2)
 D=[-i for i in ap(m-1,3)]
 E=ap(m-2,4)
 if a+b==0:return A
 if a+b==1:return add([0]+A,D)
 f=add(add([0,0]+A,[0]+[2*i for i in D]),E)
 return f if a==b else add(f,[-i for i in A])
def orient(b,E,vals):
 n=list(b)
 for (u,v,m),k in zip(E,vals):
  n[u]+=k
  n[v]+=m-k
 return n
def splits(E):return product(*(range(m+1) for u,v,m in E))
def check(b,E):
 H=[e for e in E if e[2]>1]; L=[e for e in E if e[2]==1]
 V=[w for u,v,m in H for w in (u,v)]
 assert len(set(V))==len(V)
 d=[b[i]+sum(i in (u,v) for u,v,m in L) for i in range(len(b))]
 assert all(d[u]+d[v]<=2 for u,v,m in H)
 D=sum(b)+sum(m for u,v,m in E)
 ans=[0]
 for vals in splits(E):
  n=orient(b,E,vals)
  ans=add(ans,mult([nar(a) for a in n]))
 signed=[0]
 for vals in splits(L):
  n=orient(b,L,vals)
  signed=add(signed,mult([block(m,n[u],n[v]) for u,v,m in H]+[ap(a,1) for v,a in enumerate(n) if v not in V]))
 converted=[0]*(D+1)
 for j in range(D//2+1):
  for k in range(D-2*j+1):
   converted[k+j]+=(-1)**j*signed[D-2*j]*comb(D-2*j,k)
 assert converted==ans
 P=Poly.from_list(ans[::-1],x)
 roots=sum(e*q.count_roots(-oo,0) for q,e in P.sqf_list()[1])
 assert roots==D
 gap=min(ans[i]**2-ans[i-1]*ans[i+1] for i in range(1,D))
 assert gap>0
 print('D',D,'splits',ans[0],'neg_roots_with_multiplicity',roots,'minimum_gap',gap,'coeffs',ans)
check([1,0,0,1],[(0,1,3),(1,2,1),(2,3,5)])
check([0,0,2,3],[(0,1,6),(0,2,1),(0,3,1)])
check([1,0,0,1,3,1,2],[(0,1,4),(2,3,3),(1,4,1),(2,4,1),(4,5,1),(4,6,1)])
check([2,0],[(0,1,5)])
check([0,1,0,0,2,1,2],[(0,1,7),(1,2,1),(2,3,2),(3,4,1),(4,5,1),(4,6,1)])
