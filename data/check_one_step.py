#!/usr/bin/env python3
"""Inverse scans and periodic collisions: exact small automata and finite checks.
No external network, inputs or dependencies except installed SymPy for exact polynomials.
"""
from itertools import product, permutations
from collections import Counter
import json,sys
import sympy as s
z,t=s.symbols("z t")
FAMILIES={
    'shift':(15,240), 'A':(45,75,180,210),
    'B':(30,120,135,225), 'affine':(60,90,105,150,165,195)}
expected={'shift':1+2*z,'A':(1+z)/((1-z)*(1-2*z**2)),
          'B':(1+z**2)/((1-z)*(1-z-2*z**3)),'affine':1/(1-2*z)}
def family(r):return next(f for f,rr in FAMILIES.items() if r in rr)
def T(g,y,a):return 2*(y^((g>>a)&1))+(a//2)
def more(g,y,S):return tuple(sorted({T(g,y,a) for a in S}))
def scan(g):
    states=[tuple(range(4))]
    for a in states:
        for y in (0,1):
            b=more(g,y,a)
            if len(b)>1 and b not in states:states.append(b)
    M=s.zeros(len(states)); edges=[]
    for i,a in enumerate(states):
        ee=[]
        for y in (0,1):
            b=more(g,y,a);ee.append(b)
            if b in states:M[i,states.index(b)]+=1
        edges.append(ee)
    G=[s.cancel(x) for x in (s.eye(len(states))-z*M).inv()*s.ones(len(states),1)]
    # Verify polynomial/rational equations (unique power-series solution, constant matrix I).
    for i in range(len(states)):
        assert s.cancel(G[i]-1-z*sum(M[i,j]*G[j] for j in range(len(states))))==0
    return states,edges,G
def mat(g,k):
    states=list(permutations(range(4),k));idx={v:i for i,v in enumerate(states)}
    M=s.zeros(len(states))
    for i,a in enumerate(states):
        for y in (0,1):
            b=tuple(T(g,y,j) for j in a)
            if b in idx:M[i,idx[b]]+=1
    return states,M
def comps(M):
    n=M.rows
    reached=[]
    for i in range(n):
        seen={i};todo=[i]
        for j in todo:
            for k in range(n):
                if M[j,k] and k not in seen:seen.add(k);todo.append(k)
        reached.append(seen)
    rest=set(range(n));out=[]
    while rest:
        a=min(rest);c=sorted(b for b in reached[a] if a in reached[b]);rest-=set(c)
        B=M.extract(c,c)
        out.append((c,B))
    assert sum(len(c) for c,B in out)==n
    return out
def h_expect(r,n):
    if r in FAMILIES['shift']:return [0,2**n,0,0,0]
    if r in FAMILIES['affine']:
        deg=1 if r in (60,195) else (2 if n%2==0 else 1) if r in (90,165) else (2 if n%3==0 else 0)
        h=[0]*5;h[2**deg]=2**(n-deg);h[0]=2**n-h[2**deg];return h
    if family(r)=='A':
        if n%2:return [0,2**n,0,0,0]
        q=2**(n//2);return [q,(q-1)**2,q-2,1,0]
    a=[3,1,1]
    while len(a)<=n:a.append(a[-1]+2*a[-3])
    e=int(n%3==0);u=(1+a[n])//2
    return [u-e,2**n-2*u+3*e,u-3*e,e,0]
def brute(r,n):
    # Direct Wolfram truth-table lookup; independent of inverse graph formula.
    N=2**n;H=Counter()
    for x in range(N):
        v=0
        for j in range(n):
            code=4*((x>>((j-1)%n))&1)+2*((x>>j)&1)+((x>>((j+1)%n))&1)
            v|=((r>>code)&1)<<j
        H[v]+=1
    cnt=Counter(H.values());cnt[0]=N-len(H)
    assert max(cnt)<=4
    return [cnt[k] for k in range(5)]
def pexp(f,k):
    if k==2:return t**8*(t-1)*(t+1)*(t*t-2) if f=='A' else t**8*(t-1)*(t**3-t*t-2)
    if k==3:return t**18*(t*t-1)**3 if f=='A' else t**18*(t**3-1)**2
    return t**24
out={}
for g in range(16):
    r=g+16*(15-g);f=family(r);states,edges,G=scan(g)
    assert s.cancel(G[0]-expected[f])==0
    d={'g':g,'family':f,'scan_states':[
        {'state':a,'dest':ee,'series':str(q)}
        for a,ee,q in zip(states,edges,G)]}
    # Verify word enumeration against generating function on short lengths.
    expansions=s.series(G[0],z,0,9).removeO().expand()
    for n in range(9):
        count=0
        for w in product((0,1),repeat=n):
            S=tuple(range(4))
            for y in w:S=more(g,y,S)
            count+=len(S)>1
        assert count==expansions.coeff(z,n)
    if f in ('A','B'):
        d['tuple_blocks']={}
        for k in (2,3,4):
            p,M=mat(g,k);pol=s.factor(M.charpoly(t).as_expr());assert s.expand(pol-pexp(f,k))==0
            block=[];pp=1
            for c,B in comps(M):
                bpol=s.factor(B.charpoly(t).as_expr());pp*=bpol
                if len(c)>1 or B[0,0]:
                    block.append({'states':[p[x] for x in c],'matrix':B.tolist(),'polynomial':str(bpol)})
            assert s.expand(pp-pol)==0
            d['tuple_blocks'][str(k)]={'polynomial':str(pol),'cyclic_sccs':block}
    for n in range(1,11):
        assert brute(r,n)==h_expect(r,n),(r,n,brute(r,n),h_expect(r,n))
    out[str(r)]=d
    print(f'Rule {r:3d}: {f}, scan GF {G[0]}, ring histogram n=1..10 PASS',flush=True)
json.dump(out,open(sys.argv[1],'w'),indent=2,default=int)
print('PASS: all 16 word counts k=0..8, all 16 exact rational systems, 24 nonlinear tuple characteristic polynomials and SCC factorizations, 160 exhaustive ring histograms (n=1..10).')
print('SymPy',s.__version__,'Python',sys.version)
