# Thirty maxima for unordered representations by three squares, including zero

For each \(1\le k\le30\) the entry of A095811 is the greatest positive \(n\), with \(4\nmid n\), for which the number \(Q(n)\) of triples \(0\le x\le y\le z\), \(x^2+y^2+z^2=n\), is exactly \(k\). The maximum at \(k=16\) is \(137083=163\cdot29^2\). Restricting to squarefree arguments would miss it. The proof uses Watkins's published classification for \(k\le25\). For the remaining five upper bounds it also uses the completeness of the table in Kimura's October 2026 preprint, Theorem 2. The thirty values and their witness counts are computed exactly. [Registered conjecture](https://lefttosolve.com/p/oeis-a095811) · [Watkins](https://magma.maths.usyd.edu.au/~watkins/papers/smallcn.pdf) · [Kimura](https://arxiv.org/abs/2610.21511)

## Exhausting the candidates

Write \(n=qf^2\), with \(q\) squarefree and \(f\) odd. The case \(q\equiv7\bmod8\) has no representations. Let \(R(n)\) count signed, ordered representations, including zero. Each unordered nonnegative triple has at most \(2^3\,3!=48\) signed permutations, so \(R(n)\le48Q(n)\). For \(q>3\) put \(D=-q\) if \(q\equiv3\bmod8\), and \(D=-4q\) otherwise. Gauss's formula gives respectively \(R(q)=24h(D)\) and \(R(q)=12h(D)\). For \(q=1,2,3\) the elementary counts are \(6,12,8\), respectively. If \(p^e\parallel f\), the exact multiplier carrying \(R(q)\) to \(R(qf^2)\) at that prime is
\[
  p^e+(1-\chi_D(p))(1+p+\cdots+p^{e-1})\ge p^e .
\]
The multiplier applies to ramified primes with \(\chi_D(p)=0\). For \(q=1,2,3\) use the quadratic character of \(-q\) at the odd prime \(p\). One obtains the formula by summing the primitive three-square counts over square divisors. The conductor terms, including the extra units in the two exceptional imaginary quadratic fields, are accounted for in [the earlier derivation](Maxima.md). [Gauss's three-square counts in Voight, Theorem 30.1.3](https://jvoight.github.io/quat-book.pdf#page=550)

Consequently
\[
   fR(q)\le48k,\qquad
   h(D)\le 2k\ (q\equiv3\bmod8,\ q>3),\qquad
   h(D)\le 4k\ (q\equiv1,2\bmod4,\ q>3).
\]
In particular \(f\le240\) in all thirty cases. These bounds precede the enumeration. The field classes needed for \(k\le25\) have class number at most 100. For \(k\le30\) they have class number at most 120. In fact a candidate needing \(h(D)>100\) has \(f=1\) and \(q\equiv1,2\bmod4\), since \(f\ge3\) would give \(48k\ge3\cdot12h(D)>3600\).

## Counting the coordinate plane

Let \(P(n)\) count positive sorted triples, and let \(Z(n)\) count signed, ordered binary representations by \(x^2+y^2\). To pass from \(P\) to \(Q\), add the triples with smallest coordinate zero. Distinct positive binary coordinates give eight sign and permutation choices. A zero coordinate and an equal-coordinate pair each give four, and they occur precisely when \(q=1\) and \(q=2\), respectively. Thus
\[
    Q(n)=P(n)+\frac{Z(n)+4{\bf1}_{q=1}+4{\bf1}_{q=2}}8 .
\]
The earlier ternary and binary orbit formulas compute \(P(n)\) and \(Z(n)\) at every candidate, including the exceptional squareclasses. The checker reads the two classification tables with checksums, checks their overlap, then retains the fields and conductors allowed by the bounds above. Across 34,217 field/conductor pairs, 30,339 have a count from 1 through 30. Taking the greatest argument for each count gives the registered list. Direct enumeration of sorted triples at all thirty endpoints verifies attainment. [Exact implementation](zero_allowed.py) · [Results for all thirty entries](zero_allowed.log) · [Input tables](DataSources.md)

## Four uniqueness lists

At count one the complete upper bounds for zero-allowed, positive and distinct-positive triples are respectively 427, 793 and 1507. The latter two are the Watkins-only count-one instances of [the positive and distinct maxima](Maxima.md). Direct enumeration through those proved bounds gives exactly the registered 33 integers of A094739, 57 of A094740, and 102 of A096017. Restricting the first list to primes gives exactly the 10 primes of A287164, ending at 163. A094739 credits Arno for prior completeness. The prime corollary likewise follows from that result. These four lists use the published Watkins range. [A094739](https://oeis.org/A094739) · [A094740](https://oeis.org/A094740) · [A096017](https://oeis.org/A096017) · [A287164](https://oeis.org/A287164)

## Verification and prior work

The local Lean kernel checks \(R(n)\le48Q(n)\) for signed integer triples and the actual registered A095811 count. It checks that the difference between the registered A095811 and A095812 counts is exactly the sorted binary count. A second kernel calculation enumerates the four complete uniqueness lists from their respective cutoff hypotheses. The finite checks use the exact predicates in all four official statements. The class-number formulas, the classification of the fields, and the proof of the unbounded cutoffs above remain literature-backed written arguments. [Signed orbit](orbit-lean/Orbit.lean) · [Coordinate plane](orbit-lean/Plane.lean) · [Four registered consequences](unique-lean/Consequences.lean) · [Kernel log](unique-lean/Consequences.log)

On the A095811 research board, math3matica identified the Kimura table and the signed-orbit bound and pointed out the nonsquarefree endpoint. The missing step there was a global candidate enumeration including all conductors. The calculation above supplies that step. To reproduce it, run zero_allowed.py with the contest statements directory as its argument, using the two tables specified in DataSources.md alongside the companion script. With the --watkins-only option it opens only the published class-number table and checks the first 25 maxima independently, over 23,404 field/conductor pairs. [Published-table-only log](zero_watkins.log) · [A095811 research board](https://lefttosolve.com/api/desk/board?problem=oeis-a095811)
