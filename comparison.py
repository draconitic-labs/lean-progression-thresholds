"""Exact finite checks for the interval comparison. Python 3.10 or later."""

from collections import Counter, defaultdict
from itertools import combinations, product

from examples import ap, dot


def largest(n, k):
    for r in range(n, -1, -1):
        for S in combinations(range(n), r):
            if not ap(set(S), k):
                return set(S)


def enlarge(B, n, m, k):
    r = len(B)
    d = 1
    while r*d**m < (m+3)*n:
        d += 1
    assert r*d**m <= 2**m*(m+3)*n
    base = 2*d
    vectors = list(product(range(d), repeat=m+2))
    radii = Counter(dot(x, x) for x in vectors)
    radius = max(radii, key=radii.get)
    P = {sum(a*base**j for j, a in enumerate(x))
         for x in vectors if dot(x, x) == radius}
    assert d**m <= (m+3)*len(P)
    assert not ap(P, 3)
    A = {j+2*n*x for j in B for x in P}
    M = 2*n*base**(m+2)
    assert max(A) < M and len(A) == r*len(P) >= n
    assert not ap(A, k)
    cost = (2*2**(m+2))**m * (2**m * (m+3))**(m+2)
    assert M**m*r**(m+2) <= cost*n**m*n**(m+2)
    return A, M


def shifts(M, s, S):
    """Exhaust the inputs to the counting argument for a small set S."""
    lines = defaultdict(set)
    for x, y in product(range(M), repeat=2):
        for row in product(S, repeat=s):
            u = tuple(M+x+j*y-z for j, z in enumerate(row))
            assert all(0 <= a < (s+1)*M for a in u)
            key = (2*s*(M+x), 1+2*s*y)
            assert key not in lines[u]
            lines[u].add(key)
    assert sum(map(len, lines.values())) == M*M*len(S)**s
    best = max(map(len, lines.values()))
    assert len(S)**s <= (s+1)**s * M**(s-2) * best
    for u, keys in lines.items():
        A = {j+2*s*(z+t) for j, t in enumerate(u) for z in S}
        assert len(A) == s*len(S)
        assert keys <= ap(A, s)
        assert not ap(A, s+1)
    return len(lines), best


if __name__ == "__main__":
    count = 0
    for k in (3, 4, 5, 6):
        for n in range(2, 13):
            B = largest(n, k)
            for m in (2, 3, 4):
                A, M = enlarge(B, n, m, k)
                count += 1
    print("inflations", count)
    total = 0
    for s, M, S in [(2, 5, {0, 1, 3}), (3, 5, {0, 2, 3, 4}),
                    (4, 6, {0, 1, 2, 4}), (5, 5, {0, 1, 3})]:
        assert not ap(S, s+1)
        number, best = shifts(M, s, S)
        print("length", s, "translations", number, "max lines", best)
        total += number
    print("translation vectors", total)
