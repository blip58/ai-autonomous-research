import sys
from math import comb
from hashlib import sha256

if hasattr(sys, "set_int_max_str_digits"):
    # The digest below is computed on decimal ASCII for this one known-size integer.
    sys.set_int_max_str_digits(20000)

# For star: every edge contributes i units to center, m-i units
# to its leaf; every tuple is a distinct integer lattice point.
# Q(X)=H((257+X)/32)*32^3165. Compute terms modulo X^3.
M=365
q=257
r=32
pq=[q**k for k in range(M+1)]
rq=[r**k for k in range(M+1)]
C=[comb(2*j,j)//(j+1) for j in range(M//2+1)]
def eta(n):
    h=[0,0,0]
    for j in range(n//2+1):
        t=n-2*j
        c=(-1 if j%2 else 1)*C[j]*comb(n, 2*j)*rq[2*j]
        for k in range(min(t,2)+1): h[k]+=c*comb(t,k)*pq[t-k]
    return tuple(h)
etas=list(map(eta,range(M+1)))
def addprod(out,x,y):
    a,b,c=x; d,e,f=y
    out[0]+=a*d
    out[1]+=a*e+b*d
    out[2]+=a*f+b*e+c*d
# Iterate the leaf allocations directly rather than exponentiate.
v=[(1,0,0)]
for leaf_shift, w in [(0,11)]*15+[(14,1)]*200:
    new=[[0,0,0] for _ in range(len(v)+w)]
    for center_prev,h in enumerate(v):
        for a in range(w+1): addprod(new[center_prev+a],h,etas[leaf_shift+w-a])
    v=new
ans=[0,0,0]
for a,coefficient in enumerate(v): addprod(ans,coefficient,etas[a])
c,b,a=ans
gap=2*a*c-b*b
if gap <= 0:
    raise SystemExit("Verification failed: no Laguerre violation")
print(f"degree={15*11+200*15}, center_allocation_range=[0,{len(v)-1}], scaled_gap_bits={gap.bit_length()}")
for name,k in zip(("Q0","Q1","Q2","gap"),ans+[gap]):
    print(name, "sign", (k>0)-(k<0), "sha256(str)", sha256(str(k).encode()).hexdigest())
