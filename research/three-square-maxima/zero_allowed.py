"""Audit the 30 zero-allowed maxima and four companion uniqueness lists."""

import argparse
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import re

from class_maxima import BASE, WATKINS_SHA, counts, factor, lists


def numbers(source, pattern):
    match = re.search(pattern, source, re.S)
    assert match
    return [int(value) for value in match[1].split(",")]


def unique_lists(statements):
    files = {name: (statements / f"oeis-a{name}.lean").read_text(encoding="utf-8-sig")
             for name in ("094739", "094740", "096017", "287164")}
    return {
        "094739": numbers(files["094739"], r"def known : Finset ℕ :=\s*\{([\d,\s]+)\}"),
        "094740": numbers(files["094740"], r"theorem main : terms = \{([\d,\s]+)\}"),
        "096017": numbers(files["096017"], r"theorem main : terms = \{([\d,\s]+)\}"),
        "287164": numbers(files["287164"], r"\.card = 1\} =\s*\{([\d,\s]+)\}"),
    }


def direct(n):
    """Use precisely the inequalities in the three OEIS counting conventions."""
    total = positive = distinct = 0
    for a in range(isqrt(n // 3) + 1):
        for b in range(a, isqrt((n - a*a) // 2) + 1):
            c_squared = n - a*a - b*b
            c = isqrt(c_squared)
            if c*c == c_squared:
                total += 1
                positive += a > 0
                distinct += 0 < a < b < c
    return total, positive, distinct


def published_fields():
    raw = (BASE / "CLASSNO.out").read_bytes()
    assert sha256(raw).hexdigest() == WATKINS_SHA
    fields = {}
    for group, values in re.findall(rb"// Abelian invariants \[([^\]]*)\]\s*\[([^\]]*)\]", raw):
        order = prod(map(int, re.findall(rb"\d+", group)))
        for disc in map(int, re.findall(rb"\d+", values)):
            assert disc not in fields
            fields[disc] = order
    assert len(fields) == 42272
    return fields


def run(statements, watkins_only=False):
    official = (statements / "oeis-a095811.lean").read_text(encoding="utf-8-sig")
    expected = numbers(official, r"def vals : List ℕ :=\s*\[([\d,\s]+)\]")
    assert len(expected) == 30
    if watkins_only:
        expected = expected[:25]
    fields = published_fields() if watkins_only else lists()
    limit = len(expected)
    conductors = [(f, factor(f)) for f in range(1, 241, 2)]
    maxima = [0] * limit
    watkins_maxima = [0] * limit
    candidates = hits = 0
    for disc, h in fields.items():
        q = disc // 4 if disc % 4 == 0 else disc
        if q % 8 == 7 or h > (2 if q % 8 == 3 else 4)*limit:
            continue
        odd = set(factor(q)) - {2}
        z0 = 4*2**len(odd) if all(p % 4 == 1 for p in odd) else 0
        u0 = 2*2**len(odd) if all(p % 8 in (1, 3) for p in odd) else 0
        r0 = {1: 6, 2: 12, 3: 8}.get(q, (24 if q % 8 == 3 else 12)*h)
        for f, fac in conductors:
            if f*r0 > 48*limit:
                break
            candidates += 1
            pos, _ = counts(q, r0, z0, u0, fac)
            z = z0
            for p, e in fac.items():
                if p % 4 == 1:
                    z *= e+1 if q % p == 0 else 2*e+1
            binary = z + 4*int(q in (1, 2))
            assert binary % 8 == 0
            k = pos + binary // 8
            if 1 <= k <= limit:
                n = q*f*f
                hits += 1
                maxima[k-1] = max(maxima[k-1], n)
                if h <= 100:
                    watkins_maxima[k-1] = max(watkins_maxima[k-1], n)
    assert maxima == expected
    assert all(direct(n)[0] == k for k, n in enumerate(maxima, 1))
    assert watkins_maxima[:25] == expected[:25]
    print(f"A095811: {candidates} class/conductor pairs, {hits} hits, {limit} exact maxima")
    print(maxima)
    print("Watkins alone proves k=1..25; the other five bounds use Kimura.")
    proposed = unique_lists(statements)
    # The preceding classification and Maxima.md prove these cutoffs globally.
    bounds = {"094739": maxima[0], "094740": 793, "096017": 1507, "287164": maxima[0]}
    kinds = {"094739": 0, "094740": 1, "096017": 2, "287164": 0}
    for name, bound in bounds.items():
        found = [n for n in range(1, bound+1) if n % 4 and direct(n)[kinds[name]] == 1
                 and (name != "287164" or factor(n) == {n: 1})]
        assert found == proposed[name]
        print(f"A{name}: all {len(found)} terms, largest {max(found)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("statements", type=Path)
    parser.add_argument("--watkins-only", action="store_true",
                        help="certify the first 25 maxima without opening the Kimura table")
    args = parser.parse_args()
    run(args.statements, args.watkins_only)
