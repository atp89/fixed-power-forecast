"""Small-amplitude projection through degree 3 in eps, unordered interactions.
Test full matrix against the independently isolated group columns, with and without cutoff.
Intermediates at degree 3 can be restricted to x=0, since no other high leaves can follow.
"""
from functools import lru_cache
from itertools import combinations
from math import comb
from collections import defaultdict
import sympy as sp
p=998244353
i=pow(3,(p-1)//4,p)
assert i*i%p==p-1
@lru_cache(None)
def inv(x):return pow(x,-1,p)
sq=lambda k:k[0]*k[0]+k[1]*k[1]
def shapes(t,m):return [m] if t==2 else [m,2*m,3*m]
def choose(s,K):
 A={};G=156*s*s+20*s+2
 for j in range(2*s):
  for m in range(K+1,K+G+2):
   B=shapes(2 if j<s else 3,m)
   if A.keys()&set(B):continue
   C={**A,**{v:j for v in B}}
   if all(a+b not in C or C[a]==C[b]==C[a+b] for a in C for b in C):
    A=C;break
  else:raise AssertionError
  yield m
def modes(m,t,n):
 return [(m,m),(-m,n-m)] if t==2 else [(m,0),(2*m,m),(3*m,m)]
def run(s,n,R,groups,N=None):
 cols=len(groups);W={}
 def push(H,k,val,u):
  if not val:return
  row=H.setdefault(k,[0]*(cols+1))
  for j,b in enumerate(u):row[j]=(row[j]+val*b)%p
 for j,(m,t) in enumerate(groups):
  for a,(x,y) in enumerate(modes(m,t,n)):
   for sign in (-1,1):
    key=(sign*x,sign*y,1)
    assert key not in W
    W[key]=[(i*sign)%p if a+1==t else 1]+[-int(g==j and a+1==t) for g in range(cols)]
 T=[W];I=[];M=[]
 for j in range(s):
  H={}
  if not j:
   for sign in (-1,1):H[0,sign*n,0]=[-n*inv(2)%p]+[0]*cols
  for k,u in T[j].items():push(H,k,-sq(k)*inv(R)%p,u)
  for t in range(j//2+1):
   A=T[t];B=T[j-t]
   by=[[]for _ in range(4)]
   for l,b in B.items():by[l[2]].append((l,b))
   for k,a in A.items():
    x,y,d=k
    for v in range(4-d):
     for l,b in by[v]:
      if j==2*t and k>=l:continue
      X=x+l[0];Y=y+l[1]
      if (v+d==3 and X) or (N and max(abs(X),abs(Y))>N):continue
      area=y*l[0]-x*l[1]
      if not area:continue
      f=area*(inv(sq(k))-inv(sq(l)))*comb(j,t)%p
      if not f:continue
      u=[a[0]*b[0]]+[g*b[0]+h*a[0]for g,h in zip(a[1:],b[1:])]
      push(H,(X,Y,v+d),f,u)
  T.append(H);P=defaultdict(lambda:[0]*cols)
  for t in range(j+2):
   for k,a in T[t].items():
    x,y,d=k
    for v in range(4-d):
     b=T[j+1-t].get((-x,-y,v))
     if b:
      f=sq(k)*b[0]*comb(j+1,t)%p
      for g,c in enumerate(a[1:]):P[d+v][g]=(P[d+v][g]+f*c)%p
  def inj(t,g):
   return -sum(H.get((0,sg*n,t),[0]*(cols+1))[g+1]for sg in (-1,1))*inv(2*n)%p
  for g,(m,q) in enumerate(groups):
   for t in range(q):assert not inj(t,g) and not P[t][g]
  I.append([inj(q,g)for g,(m,q)in enumerate(groups)])
  M.append([P[q][g]for g,(m,q)in enumerate(groups)])
 return sp.Matrix(I+M)
for s,n,K,R in [(1,4,7,32),(2,3,7,17),(3,2,2,19),(4,4,7,32),(5,5,7,40)]:
 ms=list(choose(s,K));groups=[(m,2 if j<s else 3)for j,m in enumerate(ms)]
 N=3*max(ms)+(s+1)*n
 B=sp.Matrix.hstack(*(run(s,n,R,[g])for g in groups))
 A=run(s,n,R,groups)
 assert A==B and A==run(s,n,R,groups,N)
 D=A.det()%p
 assert D
 print('r',s+2,'n',n,'K',K,'nu 1/'+str(R),'scales',ms,'N',N,'worst sufficient',3*(K+156*s*s+20*s+3)+(s+1)*n,'det mod',p,D,flush=True)
