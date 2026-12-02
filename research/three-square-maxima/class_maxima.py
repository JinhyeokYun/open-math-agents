"""Bound every candidate by class number and conductor, then compare official maxima."""
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import argparse
import lzma
import re


BASE = Path(__file__).resolve().parent
KIMURA_SHA = "075a201c8e7cce6c0b6013423a5d96c6308452afab2fa79882388fc46d8b0c45"
WATKINS_SHA = "7f39d9cf1123124c0d04cfdd2806420667a6fe389c407c9735ee4d2ff8cb6116"


def primes_to(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = b"\0" * len(prime[p*p::p])
    return [p for p in range(2, limit + 1) if prime[p]]


PRIMES = primes_to(16000)


def factor(n):
    result = {}
    for p in PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
    if n > 1:
        result[n] = 1
    return result


def lists():
    raw = (BASE / "CLASSNO.out").read_bytes()
    assert sha256(raw).hexdigest() == WATKINS_SHA
    watkins = {}
    for group, fields in re.findall(rb"// Abelian invariants \[([^\]]*)\]\s*\[([^\]]*)\]", raw):
        h = prod(map(int, re.findall(rb"\d+", group)))
        for d in map(int, re.findall(rb"\d+", fields)):
            assert d not in watkins
            watkins[d] = h
    assert len(watkins) == 42272
    retained = {}
    digest = sha256()
    rows = 0
    previous = 0
    with lzma.open(BASE / "imq_h1000.txt.xz", "rb") as source:
        for line in source:
            digest.update(line)
            d, h = map(int, line.split())
            assert previous < d <= 227932027 and 1 <= h <= 1000
            rows += 1
            previous = d
            if h <= 256:
                retained[d] = h
    assert rows == 4115897 and digest.hexdigest() == KIMURA_SHA
    assert watkins == {d: h for d, h in retained.items() if h <= 100}
    return retained


def official(statements, sequence):
    official_hash = {"095812": "b94f91f2032ca03e0c1bef8460cad7a8d69018f047a7ab2d524f1e93ecb80421",
                     "096021": "04dd87143ef3228c5ff5665e18f800bc1787256056290f7ceba0aef49577b2ca"}
    raw = (statements / f"oeis-a{sequence}.lean").read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == official_hash[sequence]
    text = raw.decode("utf-8")
    return list(map(int, re.search(r"def vals : List ℕ :=\s*\[([\d,\s]+)\]", text)[1].split(",")))


def counts(q, r3, z, u, conductor):
    """z and u are the signed binary representation counts of q."""
    for p, e in conductor.items():
        residue = pow(-q % p, (p-1)//2, p)
        chi = -1 if residue == p-1 else residue
        power = p**e
        r3 *= power + (1-chi)*((power-1)//(p-1))
        growth = e+1 if q % p == 0 else 2*e+1
        if p % 4 == 1:
            z *= growth
        if p % 8 in (1, 3):
            u *= growth
    corrections = (q == 1, q == 2, q == 3)
    i1, i2, i3 = corrections
    positive = r3 - 3*z + 6*u - 6*i1 - 12*i2 + 16*i3
    distinct = r3 - 3*z - 6*u + 18*i1 + 12*i2 + 16*i3
    assert min(positive, distinct) >= 0 and positive % 48 == distinct % 48 == 0
    return positive//48, distinct//48


def direct_counts(n):
    """Independent witness counts at the published endpoint, without class numbers."""
    positive = distinct = 0
    for x in range(1, isqrt(n//3)+1):
        for y in range(x, isqrt((n-x*x)//2)+1):
            z2 = n-x*x-y*y
            z = isqrt(z2)
            if z*z == z2:
                positive += 1
                distinct += x < y < z
    return positive, distinct


def main(statements):
    data = lists()
    supplied = [official(statements, "095812"), official(statements, "096021")]
    assert list(map(len, supplied)) == [34, 30]
    maxima = [[0]*len(a) for a in supplied]
    watkins = [[0]*len(a) for a in supplied]
    odd_branch = [[0]*len(a) for a in supplied]
    conductors = [(f, factor(f)) for f in range(1, 576, 2)]
    hits = 0
    for disc, h in data.items():
        q = disc//4 if disc % 4 == 0 else disc
        if q % 8 == 7:
            continue
        q_factors = factor(q)
        assert all(e == 1 for e in q_factors.values())
        odd = set(q_factors) - {2}
        z = 4*2**len(odd) if all(p % 4 == 1 for p in odd) else 0
        u = 2*2**len(odd) if all(p % 8 in (1, 3) for p in odd) else 0
        r3 = {1: 6, 2: 12, 3: 8}.get(q, (24 if q%8 == 3 else 12)*h)
        for f, powers in conductors:
            if q > 3:
                if f >= 100:
                    break
                tau = prod(2*e + 1 for e in powers.values())
                if f*r3 > 48*34 + tau*(3*z + 6*u):
                    continue
            pos, dist = counts(q, r3, z, u, powers)
            n = q*f*f
            for j, k in enumerate((pos, dist)):
                if 1 <= k <= len(maxima[j]):
                    hits += 1
                    maxima[j][k-1] = max(maxima[j][k-1], n)
                    if h <= 100:
                        watkins[j][k-1] = max(watkins[j][k-1], n)
                    if q % 8 == 3:
                        odd_branch[j][k-1] = max(odd_branch[j][k-1], n)
    print(f"Watkins fields: 42272; Kimura fields checked: 4115897; h<=256: {len(data)}; successful (n,kind): {hits}.")
    for j, sequence in enumerate(("A095812", "A096021")):
        for k, n in enumerate(supplied[j], 1):
            assert direct_counts(n)[j] == k
        print(sequence, "computed:", maxima[j])
        print(sequence, "complete q=3 mod 8 branch:", odd_branch[j])
        print(sequence, "where listed endpoint already attained in Watkins:", [k for k,n in enumerate(supplied[j], 1) if watkins[j][k-1] == n])
        print(sequence, "Watkins-only proved k:", [k for k in range(1,len(maxima[j])+1) if 4*k+(j+1)*(4*k & -(4*k)) <= 100])
        diffs = [(k,a,b) for k,(a,b) in enumerate(zip(supplied[j],maxima[j]), 1) if a != b]
        print(sequence, "differences (k,official,computed):", diffs)
        assert not diffs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--statements", type=Path, default=BASE / "statements")
    main(parser.parse_args().statements)
