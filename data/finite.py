"""Direct checks of scan counts, spectra and periodic fibers. Python 3, standard library."""
from collections import Counter
from itertools import permutations
from fractions import Fraction
import json

families={'S':[15,240],'L':[60,90,105,150,165,195],
          'A':[45,75,180,210],'B':[30,120,135,225]}
# numerator and denominator, ascending
gf={'S':([1,2],[1]),'L':([1],[1,-2]),'A':([1,1],[1,-1,-2,2]),
    'B':([1,0,1],[1,-2,1,-2,2])}
expected={'A':[[1,0,-3,0,2],[1,0,-3,0,3,0,-1],[1]],
          'B':[[1,-2,1,-2,2],[1,0,0,-2,0,0,1],[1]]}

def scan(R,F):
    # Derive inverse directly from the eight truth table entries
    def inv(y,i):
        l,=[l for l in (0,1) if (R>>(4*l+i))&1==y]
        return 2*l+i//2
    v=Counter({frozenset(range(4)):1})
    a=[]
    P,D=gf[F]
    for k in range(22):
        a.append(sum(v.values()))
        assert sum(a[k-j]*d for j,d in enumerate(D) if j<=k)==(P[k] if k<len(P) else 0)
        w=Counter()
        for s,m in v.items():
            for y in (0,1):
                t=frozenset(inv(y,i) for i in s)
                if len(t)>1: w[t]+=m
        v=w
    val=lambda p:sum(Fraction(x,2**i) for i,x in enumerate(p))
    if F!='L': assert val(P)/val(D)==dict(S=2,A=6,B=10)[F]
    return a,inv

def spectrum(inv,k,F):
    states=list(permutations(range(4),k))
    d=len(states)
    adj=[[states.index(t) for y in (0,1)
          if (t:=tuple(inv(y,i) for i in s)) in states] for s in states]
    M=[[int(i==j) for j in range(d)] for i in range(d)]
    traces=[d]
    c=[1]
    for n in range(1,d+1):
        M=[[sum(M[l][j] for l in row) for j in range(d)] for row in adj]
        traces.append(sum(M[j][j] for j in range(d)))
        q,r=divmod(-sum(c[n-i]*traces[i] for i in range(1,n+1)),n)
        assert r==0
        c.append(q)
    p=expected[F][k-2]
    assert c==p+[0]*(d+1-len(p))
    return dict(descending=c,traces=traces[1:])

def histogram(R,F,n,spec):
    size=2**n
    def image(x):
        b=lambda j:(x>>(j%n))&1
        return sum(((R>>(4*b(i-1)+2*b(i)+b(i+1)))&1)<<i for i in range(n))
    counts=Counter(map(image,range(size)))
    N=Counter(counts.values())
    N[0]=size-len(counts)
    if F in 'AB':
        if F=='A':
            q=2**(n//2)
            target=[0,size,0,0,0] if n%2 else [q,(q-1)**2,q-2,1,0]
        else:
            s=[3,1,1]
            while len(s)<=n:s.append(s[-1]+2*s[-3])
            e=int(n%3==0)
            u,r=divmod(1+s[n],2)
            assert r==0
            target=[u-e,size-2*u+3*e,u-3*e,e,0]
        assert N==Counter(dict(enumerate(target)))
        for k in range(2,5):
            import math
            assert sum(math.perm(x,k) for x in counts.values())==spec[k]['traces'][n-1]
    else:
        h=0 if F=='S' else 1 if R in [60,195] else 2-n%2 if R in [90,165] else 2*int(n%3==0)
        assert N==Counter({0:size-(size>>h),2**h:size>>h})
    return [N[j] for j in range(5)]

results={}
for F,rules in families.items():
    for R in rules:
        a,inv=scan(R,F)
        spec={k:spectrum(inv,k,F) for k in range(2,5)} if F in 'AB' else {}
        results[R]=dict(family=F,scan=a,spectra=spec,
                        histograms=[histogram(R,F,n,spec) for n in range(1,13)])
assert sorted(results)==sorted(240-15*g for g in range(16))
print(json.dumps(results,indent=2))
