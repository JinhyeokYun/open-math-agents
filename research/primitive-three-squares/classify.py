"""Classify all positive integers with 1, 2 or 3 primitive positive three-square partitions."""
from collections import Counter
from math import gcd, isqrt, prod


def factors(n):
    answer = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            answer[p] = answer.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        answer[n] = 1
    return answer


def fundamental(d):
    """Is -d a negative fundamental discriminant?"""
    if d % 4 == 3:
        m = d
    elif d % 4 == 0 and (d // 4) % 4 in (1, 2):
        m = d // 4
    else:
        return False
    return all(e == 1 for e in factors(m).values())


def field_classes(bound):
    counts = Counter()
    for a in range(1, isqrt(bound // 3) + 1):
        for b in range(-a, a + 1):
            if b == -a:
                continue
            for c in range(a + int(b < 0), (bound + b*b) // (4*a) + 1):
                if gcd(gcd(a, b), c) == 1:
                    counts[4*a*c - b*b] += 1
    return {d: h for d, h in counts.items() if h <= 16 and fundamental(d)}


def candidates():
    # Watkins, last table. h=15 gives the largest discriminant magnitude here.
    fields = field_classes(34483)
    inventory = Counter(fields.values())
    assert [inventory[h] for h in range(1, 17)] == [
        9, 18, 16, 54, 25, 51, 31, 131, 34, 87, 41, 206, 37, 95, 68, 322]
    conductors = []
    for f in range(1, 48**2 + 1, 2):
        fac = factors(f)
        phi = prod(p**(e-1)*(p-1) for p, e in fac.items())
        if phi <= 48:
            conductors.append((f, fac))
    eligible = set(range(1, 14))
    for d, h0 in fields.items():
        for f, fac in conductors:
            h = h0
            for p, e in fac.items():
                legendre = pow(-d, (p-1)//2, p)
                if legendre == p-1:
                    legendre = -1
                h *= p**(e-1) * (p-legendre)
            units = (3 if d == 3 else 2 if d == 4 else 1) if f > 1 else 1
            assert h % units == 0
            h //= units
            disc = d*f*f
            if disc % 8 == 3 and h <= 6:
                eligible.add(disc)
            if disc % 4 == 0 and (disc//4) % 4 in (1, 2) and h <= 16:
                eligible.add(disc//4)
    return eligible


def partitions(n):
    triples = []
    for x in range(1, isqrt(n//3) + 1):
        for y in range(x, isqrt((n-x*x)//2) + 1):
            square = n - x*x - y*y
            z = isqrt(square)
            if z*z == square and gcd(x, gcd(y, z)) == 1:
                triples.append((x, y, z))
    return triples


if __name__ == "__main__":
    eligible = candidates()
    print(f"candidate integers {len(eligible)}; maximum {max(eligible)}")
    by_count = {k: [] for k in (1, 2, 3)}
    for n in sorted(eligible):
        count = len(partitions(n))
        if count in by_count:
            by_count[count].append(n)
    for k, maximum in [(1, 793), (2, 1885), (3, 4075)]:
        rows = by_count[k]
        print(f"k={k} count={len(rows)} maximum={rows[-1]} witnesses={partitions(maximum)}")
        assert rows[-1] == maximum
    assert len(by_count[2]) == 147 and len(by_count[3]) == 185
