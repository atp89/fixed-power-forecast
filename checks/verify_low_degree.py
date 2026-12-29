"""Independent rational audit of isolated versus mixed leading columns.
Use ordered Fourier convolution of Taylor coefficients over the Gaussian rationals.
Track the degree of the initial datum as a separate integer on each wave.
No angular automatic differentiation. Extract the linear angular term by replacing
the marked amplitude with +1 and -1, then differencing.
"""
from fractions import Fraction as F
from collections import defaultdict
from math import factorial
from pathlib import Path
import json
from itertools import product
import sympy as sp

# Use an exact extension with i = sqrt(-1), via two fractions.
def mul(z,w):
 a,b=z;c,d=w
 return a*c-b*d,a*d+b*c
def add(H,k,z,t):
 a,b=H[k]
 H[k]=(a+t*z[0],b+t*z[1])
def sq(k):return k[0]*k[0]+k[1]*k[1]
def paths(scales,kinds,focus,sign,s,n,R,N):
 T=[defaultdict(lambda:(F(0),F(0)))]
 for idx,(m,d) in enumerate(zip(scales,kinds)):
  row=[(m,m),(-m,n-m)]if d==2 else [(m,0),(2*m,m),(3*m,m)]
  for i,(x,y) in enumerate(row):
   for g in (1,-1):
    if i+1<d:z=(1,0)
    elif idx!=focus:z=(0,g)
    else:z=(sign,0)
    T[0][x*g,y*g,1]=tuple(map(F,z))
 d=kinds[focus]
 I=[];M=[]
 for j in range(1,s+1):
  H=defaultdict(lambda:(F(0),F(0)))
  if j==1:
   for g in (-1,1):H[0,n*g,0]=(-F(n,2),F(0))
  for k,z in T[-1].items():add(H,k,z,-F(sq(k),R*j))
  for b in range(j):
   for k,z in T[b].items():
    for l,w in T[j-1-b].items():
     tot=k[2]+l[2]
     if tot>d:continue
     x,y=k[0]+l[0],k[1]+l[1]
     if (N and max(abs(x),abs(y))>N) or (tot==d and x):continue
     cross=k[1]*l[0]-k[0]*l[1]
     if cross:add(H,(x,y,tot),mul(z,w),F(cross,j*sq(k)))
  T.append({k:z for k,z in H.items()if z!=(0,0)})
  I.append(-factorial(j)*T[-1].get((0,n,d),(F(0),0))[0]/n)
  v=F(0)
  for b in range(j+1):
   for (x,y,t),z in T[b].items():
    w=T[j-b].get((-x,-y,d-t))
    if w:v+=sq((x,y))*mul(z,w)[0]
  M.append(factorial(j)*v/2)
 return I+M

def col(scale,kind,g,s,n,R,N):
 # Horizontal closure with two or three high leaves can involve the
 # designated angular factor at most once in the surviving terms.
 a,b=(paths(scale,kind,g,sign,s,n,R,N)for sign in (-1,1))
 # At theta=pi/2 both exp(i theta) and exp(-i theta) have derivative -1.
 # The subtraction order is therefore value(-1) minus value(+1).
 return [(x-y)/2 for x,y in zip(a,b)]
def independent(s,n,K,R):
 m=[];W={}
 for j in range(2*s):
  for t in range(K+1,10000):
   L=[t]if j<s else [t,2*t,3*t]
   if any(x in W for x in L):continue
   U=dict(W)
   U.update({x:j for x in L})
   if all(x+y not in U or U[x]==U[y]==U[x+y]for x in U for y in U):
    m.append(t);W=U;break
 assert len(m)==2*s
 kind=[2]*s+[3]*s;N=3*max(m)+(s+1)*n
 B=[]
 for g in range(2*s):
  u=col([m[g]],[kind[g]],0,s,n,R,None)
  v=col(m,kind,g,s,n,R,N)
  assert u==v
  # Anchor the actual derivative sign and normalization, not just rank.
  if kind[g]==2:
   t=m[g]
   assert u[0]==F(t*(2*t*n-n*n),2*t*t*(t*t+(n-t)**2))
  else:
   assert u[s]==F(36*m[g]**2,5)
  B.append(u)
 mat=sp.Matrix(B).T
 det=mat.det()
 assert det
 print('s n K R',s,n,K,R,'m',m,'N',N,'determinant digits',len(str(det)),flush=True)
 return dict(s=s,n=n,K=K,R=R,scales=m,N=N,columns=[list(map(str,row)) for row in B],determinant=str(det))
if __name__=='__main__':
 tests=[(1,1,1,1),(2,2,2,31),(3,4,7,37),(3,7,7,23)]
 Path('rational_checks.json').write_text(json.dumps([independent(*a)for a in tests],indent=2)+'\n')
