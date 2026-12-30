"""Independent finite checks for the moment construction and its intervals."""
from itertools import product,combinations
from collections import Counter
from math import comb
def ap(A,k):
    return {(a,b-a) for a,b in combinations(sorted(A),2)
            if all(a+j*(b-a) in A for j in range(2,k))}
def dot(x,y):
    return sum(i*j for i,j in zip(x,y,strict=True))
def test(s,m,d):
    pts=list(product(range(d),repeat=m))
    histogram=Counter((dot(x,x),dot(x,y),dot(y,y)) for x in pts for y in pts)
    top=max(histogram,key=histogram.get)
    a,b,c=top
    r=s*d
    base=2*r
    def code(v):
        return sum(i*base**j for j,i in enumerate(v))
    pairs=[(x,y) for x in pts for y in pts if (dot(x,x),dot(x,y),dot(y,y))==top]
    sub={(base*code(x),1+base*code(y)) for x,y in pairs}
    assert len(sub)==len(pairs)==histogram[top]
    assert len(sub)*(m*(d-1)**2+1)**3>=d**(2*m)
    def radii(j):
        return a+2*j*b+j*j*c
    A={j+base*code(v) for j in range(s) for v in product(range(r),repeat=m)
       if dot(v,v)==radii(j)}
    assert len(A)<=s*r**m
    actual=ap(A,s)
    assert sub<=actual
    assert not ap(A,s+1)
    assert len(ap(A,2))==comb(len(A),2)
    Ap=set(A)
    for _ in range(6):
        Ap.add(2*max(Ap,default=0)+1)
    assert not ap(Ap,s+1) and sub<=ap(Ap,s)
    return len(A),len(actual),len(sub),top
if __name__=='__main__':
    print('s m d |A| count pairBound coefficients')
    for case in [(3,1,5),(3,2,8),(3,3,4),(3,4,4),(3,5,3),(4,4,3),(5,4,3),
                 (6,3,3),(7,3,4),(8,3,4),(10,2,5),(15,2,4)]:
        print(*case,*test(*case),flush=True)
