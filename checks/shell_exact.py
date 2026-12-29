"""Fresh computation over Q. Read only the prescribed initial modes, then compare residues.
Use ordinary derivatives in integer units U^j. Use convection in divergence form, ordered pairs.
The symbol c stands for i on the initial modes, leaving the central phase derivatives real.
Even projection at c=0,1,2,3 suffices since the phase-derivative degree at order 4 is at most 5.
"""
from pathlib import Path
from math import lcm,comb
import json,sys,time
import sympy as sp
from itertools import product
infile=Path(sys.argv[1]) if len(sys.argv)>1 else Path('signproof.json')
data=json.loads(infile.read_text())
n=4;K=7;N=8
S=[(x,y)for x,y in product(range(-N,N+1),repeat=2)if x or y]
L={k:k[0]**2+k[1]**2 for k in S}
U=lcm(*L.values())
neg=lambda k:(-k[0],-k[1])
Q=sp.Rational
nu=sp.Symbol('nu')
def jet(rows,v,c):
 a={}
 for x,y,t,b in rows:
  for sig in (-1,1):
   k=sig*x,sig*y
   assert k not in a and max(map(abs,k))==N and abs(b)==1
   a[k]=[b*c*sig if t else b]+[-b*(t==j) for j in range(1,9)]
 assert len(a)==40
 W=[a]; out=[]
 for j in range(4):
  new={}
  targets=(*a,(0,n),(0,-n)) if j==3 else S
  for k in targets:
   x,y=k
   z=[-v*L[k]*U*t for t in W[j].get(k,[0]*9)]
   if j==0 and x==0 and abs(y)==n:z[0]-=n*U//2
   for l in range(j+1):
    A=W[l];B=W[j-l];b=comb(j,l)
    for (px,py),u in A.items():
     other=B.get((x-px,y-py))
     if other is None:continue
     area=py*x-px*y
     if not area:continue
     fac=(U//L[px,py])*area*b
     left=fac*u[0];right=fac*other[0]
     z[0]+=left*other[0]
     for g in range(1,9):z[g]+=left*other[g]+right*u[g]
   if any(z):new[k]=z
  W.append(new)
  iv=[Q(-x-y,2*n*U**(j+1)) for x,y in zip(new.get((0,n),[0]*9)[1:],new.get((0,-n),[0]*9)[1:])]
  def moment(power):
   ans=[0]*8
   for l in range(j+2):
    b=comb(j+1,l)
    for k,u in W[l].items():
     m=W[j+1-l].get(neg(k))
     if m is None: continue
     val=b*m[0]*[U//L[k],1,L[k]][power+1]
     for g in range(8): ans[g]+=val*u[g+1]
   return [Q(t,U**(j+1)*(U if power<0 else 1)) for t in ans]
  out += [iv,moment(1),moment(-1),moment(0)]
 return sp.Matrix(out)
def realjet(rows,v):
 # Conjugate pairing suppresses odd powers. Reconstruct from c²=0,1,4, check at 9.
 X,Y,Z,T=(jet(rows,v,c) for c in range(4))
 assert T==10*X-15*Y+6*Z
 return (15*X-10*Y+Z)/6
def solve(row,id):
 J=[]
 for v in range(5):
  A=realjet(row['modes'],v)
  # direct E,Z moment gradients verify sign, factor two and powers of viscosity
  for j in range(4):
   for t in range(8):
    I,P,Z=(A[4*j-4+i,t]for i in [0,1,3]) if j else (0,0,0)
    assert A[4*j+2,t]==I-2*v*Z and A[4*j+3,t]==n*n*I-2*v*P
  J.append(A)
  print('sign chart',id,'nu',v,'direct balances passed',flush=True)
 M=sp.zeros(8)
 for i in range(8):
  j=i%4; r=j*4+i//4
  for k in range(8):
   poly=sp.Poly(sp.interpolate([(v,A[r,k]) for v,A in enumerate(J)],nu),nu,domain=sp.QQ)
   assert poly.degree()<=j
   M[i,k]=poly.as_expr()
 P=[]
 for s in range(1,5):
  indices=list(range(s))+list(range(4,4+s))
  D=sp.Poly(M.extract(indices,indices).det(method='domain-ge'),nu,domain=sp.QQ)
  assert D.degree()==[0,2,6,11][s-1]
  assert [int(x.p)*pow(int(x.q),-1,10009)%10009 for x in D.all_coeffs()[::-1]]==row['polys'][s-1]
  print('r',s+2,'degree',D.degree(),'positive roots',D.count_roots(0,sp.oo),'zero',D.eval(0)==0,flush=True)
  P.append(D)
 return P
assert [r[:3]for r in data[0]['modes']]==[r[:3]for r in data[1]['modes']]
PP=[solve(row,i)for i,row in enumerate(data)]
res=[]
for j,(a,b)in enumerate(zip(*PP)):
 g=sp.gcd(a,b)
 assert g.degree()==0
 print('r',j+3,'gcd over Q =',g.as_expr())
 res.append({'r':j+3,'gcd':str(g.as_expr()),'coeffAsc':[[str(f)for f in c.all_coeffs()[::-1]]for c in [a,b]],'positiveRoots':[int(c.count_roots(0,sp.oo))for c in [a,b]]})
Path('shell_exact.json').write_text(json.dumps(res,indent=2))
