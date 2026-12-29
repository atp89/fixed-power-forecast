"""An exact positive orthant cover for the single chart. No symbolic algebra package required."""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
src=json.loads(Path('shell_exact.json').read_text())
P=list(map(Q,src[-1]['coeffAsc'][0]))
assert len(P)==12
def move(P,a,b):
 # (1+x)^d P((a+b*x)/(1+x)) for a finite interval, P(a+x) for the tail
 d=len(P)-1;out=[Q(0)]*len(P)
 for j,c in enumerate(P):
  for k in range(j+1):
   v=c*comb(j,k)*a**(j-k)
   if b is None:out[k]+=v
   else:
    for l in range(d-j+1):
     out[k+l]+=v*b**k*comb(d-j,l)
 return out
out=[]
def save(a,b,z):
 assert all(t>0 for t in z);out.append((str(a),str(b),[str(t)for t in z]))
 print(a,b,'strictly positive',len(z),'smallest coeff',float(min(z)))
def visit(a,b,n=0):
 assert n<80
 z=move(P,a,b)
 if min(z)>0:save(a,b,z);return
 c=(a+b)/2
 visit(a,c,n+1);visit(c,b,n+1)
t=Q(1)
while min(move(P,t,None))<0:t*=2
while min(move(P,t/2,None))>0:t/=2
visit(Q(0),t)
save(t,None,move(P,t,None))
Path('positive.json').write_text(json.dumps(out,indent=2))
