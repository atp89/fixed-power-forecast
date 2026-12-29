"""Check the row normalizations against rationally computed isolated columns."""
from verify_low_degree import col
from fractions import Fraction as Q

def trial(L,s,n,R,b):
    # A single isolated group at each scale. Each matrix block uses the
    # corresponding group alone. Keep the true constant forcing.
    m=L*b
    I,P=col([m],[2],0,s,n,R,None),col([m],[3],0,s,n,R,None)
    errors=[]
    for j in range(1,s+1):
        heat=Q(-1,R)**(j-1)
        inj=Q(n,2)*4**(j-1)*heat*Q(b)**(2*j-4)
        C=-2*sum(16**(j-1-t)*2**t*(-Q(1,10)+Q(9,2)*5**t-8*10**t) for t in range(j))
        pal=C*heat*b**(2*j)
        assert C>0 and inj and pal
        # Order of the four normalized errors is II, IP, PI, PP
        errors.append((abs(I[j-1]*Q(L)**(4-2*j)/inj-1),
                       abs(P[j-1]*Q(L)**(4-2*j)/inj),
                       abs(I[s+j-1]/(L**(2*j)*pal)),
                       abs(P[s+j-1]/(L**(2*j)*pal)-1)))
    return [max(row[i] for row in errors) for i in range(4)]

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for s,n,R,b in [(4,4,31,2),(5,7,23,3)]:
        results=[]
        for L in (100,1000,10000):
            err=trial(L,s,n,R,b)
            results.append(err)
            print("s n R b L",s,n,R,b,L,"max normalized errors",*(format(float(e),".5e") for e in err),flush=True)
        for k in range(4):
            assert results[2][k]<=results[1][k]<=results[0][k]
            assert results[2][k]<Q(1,1000)
