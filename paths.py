"""Check the three-edge argument in small groups, then the interval model."""
from collections import Counter
from itertools import product
from random import Random
from fractions import Fraction
from examples import ap

def paths(A,T,p):
    n = len(A)
    assert len(T) <= n
    nbr = {y:{x for x in A if (x+y)%p in T} for y in A}
    e = sum(map(len,nbr.values()))
    if not e:
        return None
    H = (n*n+e-1)//e
    D = Counter((u-v)%p for u in T for v in T)
    Q = {z for z in D if n <= 128*H**3*D[z]}
    heavy = {x for x in A if 4*H*len(nbr[x]) >= n}
    assert 4*H*sum(len(nbr[x]) for x in heavy) >= 3*n*n
    holes = {y:sum((x-z)%p not in Q for x in nbr[y] for z in nbr[y]) for y in A}
    assert 128*H**3*sum(holes.values()) <= n**3
    y = next(y for y in sorted(A) if n*n+64*H**3*holes[y] <= 2*H*n*len(heavy&nbr[y]))
    B = nbr[y]&heavy
    b = len(B)
    C = {x for x in B if 8*H*sum((x-z)%p not in Q for z in B) <= b}
    assert n <= 2*H*b and b <= 2*len(C)
    r = Counter((q+t)%p for q in Q for t in T)
    w = {y:max(0,len(B&nbr[y])-b//(8*H)) for y in A}
    assert all(r[(x+y)%p] >= w[y] for x in C for y in A)
    assert 8*H*sum(w.values()) >= n*b
    layers = [{y for y in A if w[y] > i} for i in range(max(w.values()))]
    sums = [{(x+y)%p for y in Y for x in C} for Y in layers]
    assert sum(map(len,layers)) == sum(w.values())
    assert sum(map(len,sums)) <= len(T)*len(Q)
    K,Y = min(((Fraction(len(Z),len(Y)),Y) for Y,Z in zip(layers,sums)),key=lambda it:it[0])
    assert K <= 2048 * H**5
    pair = {(u+v)%p for u in C for v in C}
    span = {(u-v)%p for u in pair for v in pair}
    assert len(span) <= K**4*len(Y)
    return C,span,K,H

def model(A,k,p):
    assert p>4*len(A)**4 and p>2*max(A)
    assert not ap(A,k)
    C,span,K,H = paths(A,{2*x for x in A},p)
    w = p//(4*len(span)) + 1
    u = next(u for i in range(1,p) for u in [i*618033989%p] if all((x*u)%p>=2*w for x in span if x))
    f = {x:((x*u)%p)//w for x in C}
    assert len(set(f.values()))==len(C)
    assert max(f.values())<4*len(span)
    vals = {}
    for x,y in product(C,repeat=2):
        assert vals.setdefault(f[x]+f[y],x+y)==x+y
    assert not ap(set(f.values()),k)
    n = len(A)
    bins = Counter(v//n for v in f.values())
    i,m = bins.most_common(1)[0]
    W = {v%n for v in f.values() if v//n == i}
    assert len(W)==m and not ap(W,k)
    assert n <= (16*(2048*H**5)**4*H+4*H)*m
    return len(C),len(span),K,m

if __name__=="__main__":
    rng = Random(179)
    n = 0
    for p in [7,11,31,61,127,257]:
        for _ in range(35):
            r = rng.randint(1,min(p,37))
            A = set(rng.sample(range(p),r))
            T = set(rng.sample(range(p),r))
            if paths(A,T,p):
                n+=1
    print("graphs with edges",n)
    prime = 1000000007
    j = 0
    for k in [4,5,6,7,8]:
        for _ in range(16):
            A={0}
            for x in rng.sample(range(1,104),34):
                if not ap(A|{x},k):
                    A.add(x)
            rows = model(A,k,prime)
            if not j%16:
                print("k, n, core size, span, ratio, interval size",k,len(A),*rows)
            j+=1
    print("intervals",j)
