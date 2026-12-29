"""A geometric control and two boundary tests for the sampling argument."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Two pairs and two triples, with no numerical collision of distinct labels.
K, n = 7, 4
a, b, c, d = 8, 15, 11, 18
labels = (a,b,c,2*c,3*c,d,2*d,3*d)
assert min(labels)>K and len(set(labels))==8
# The positive-x conjugate of the second pair's last mode, a horizontal
# triple input and the first triple's marked mode have an extra relation.
p, q, z = (b,b-n), (d,0), (3*c,c)
assert tuple(x+y for x,y in zip(p,q)) == z
def norm2(x):
    return sum(a*a for a in x)
def coeff(x,y):
    return (x[1]*y[0]-x[0]*y[1])*(Q(1,norm2(x))-Q(1,norm2(y)))
def neg(x):
    return tuple(-a for a in x)
terms = [coeff(z,neg(q)),coeff(z,neg(p)),coeff(p,q)]
ll = list(map(norm2,(p,q,z)))
assert sum(terms)==0 and sum(t/l for t,l in zip(terms,ll))==0
P = 2*sum(t*l for t,l in zip(terms,ll))
assert P!=0
print("Distinct labels admit an extra closing triad",p,q,z)
print("Its palinstrophy cosine coefficient is",P)
# This term can vanish after differentiation at a special phase center.
# The diagnostic concerns isolation as a symbolic statement only.

# A rank-one matrix [x] and a single constraint x-1 on {0,1}.
# The strict inequality |grid| > degree + incident count is necessary
# in general, even though a feasible real point exists.
ok=lambda x:x!=0 and x-1!=0
assert ok(2) and not any(map(ok,(0,1))) and any(map(ok,(0,1,2)))
print("Equality in the sparseGrid cardinality condition fails as expected")

# Exact maximum number of tests meeting three labels, with repetitions.
for s in range(1,11):
    q=4*s
    count=sum(any(j<3 for j in case) for arity in (2,3) for case in product(range(q),repeat=arity))
    assert count==144*s*s-84*s+18
    assert count+6*s*(2*s+1)+2*s+2<=156*s*s+20*s+2
print("Ordered incidence enumeration passed for s=1 through s=10")
