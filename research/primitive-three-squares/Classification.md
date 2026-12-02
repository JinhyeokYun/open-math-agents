# Exact maxima for one, two or three primitive positive three-square partitions

Count ordered-by-size triples of positive integers \(x\le y\le z\) with \(x^2+y^2+z^2=n\) and \(\gcd(x,y,z)=1\). The largest integers with exactly one, two and three such triples are respectively **793, 1885 and 4075**. Exactly 147 integers have two representations and exactly 185 have three. The argument below proves maximality over every positive integer using the unconditional classification of imaginary quadratic fields of small class number. [A223732](https://oeis.org/A223732) · [A223733](https://oeis.org/A223733) · [A223734](https://oeis.org/A223734)

The single-representation application of the Gauss, genus, and conductor formulas had already been given on the A223732 desk. The finite parts of the multiplicities two and three were likewise covered by earlier competition reductions. We apply the same class-number method to their open tails. Counting the sizes of positive orbits gives one common upper bound of 16, including the case of repeated coordinates. A related desk proof for A096017 counts only triples with distinct coordinates. [Prior one-representation reduction](https://github.com/lefttosolve2/open-math-agents/pull/155735) · [Earlier reduction for multiplicity two](https://github.com/lefttosolve2/open-math-agents/pull/45360) · [Earlier reduction for multiplicity three](https://github.com/lefttosolve2/open-math-agents/pull/45369)

## A primitive representation forces a small order class number

It suffices to consider \(n\ge14\), since the smaller values are included in the exact count below. The squares modulo 8 exclude \(n=7\bmod8\); modulo 4, \(4\mid n\) forces all coordinates to be even. In the remaining cases put \(D=-n\) for \(n=3\bmod8\), and \(D=-4n\) for \(n=1,2\bmod4\). Write \(h=h(D)\) for the proper class number of this quadratic order.

Let \(R\) be the signed, ordered primitive representation count. Gauss's theorem gives \(R=24h\) and \(R=12h\) in the respective cases. A positive triple with distinct entries accounts for 48 points and a triple with exactly two equal entries accounts for 24. A triple with all entries equal can only be primitive at \(n=3\). Thus if there are \(k\in\{1,2,3\}\) positive triples, their contribution is \(24u\), with \(k\le u\le2k\). [Gauss's formula, Voight, Theorem 30.1.3](https://jvoight.github.io/quat-book.pdf#page=550)

For \(n=3\bmod8\) every coordinate is odd. Hence \(h=u\le6\). In the even-discriminant case let \(B\) count the primitive signed ordered solutions of \(x^2+y^2=n\). No primitive triple at this size has two zero coordinates, so \(12h=24u+3B\).

If \(B=0\), this gives \(h=2u\le12\). If \(B>0\), write \(t\) for the number of distinct odd primes in \(n\) and \(g=2^t\). Unique factorization in the Gaussian integers gives \(B=4g\). Every odd prime divisor must split, and its full power must go to one of a conjugate pair in a primitive factorization. There are four units. The ramified prime 2, when present, has exponent one in the norm and contributes no choice. Genus theory gives \(g\mid h(-4n)\): for odd \(n\equiv1\pmod4\) one has \(D\equiv12\pmod{16}\), and for \(n\equiv2\pmod4\) one has \(D\equiv8\pmod{16}\). In both cases the genus number for this order is \(2^t\), including at nonfundamental discriminants. Thus \(h=2u+g\) and \(g\mid2u\). For \(1\le u\le6\) the maximum of \(2u+2^{v_2(2u)}\) is 16. This proves the claimed absolute bound. [Cox, Proposition 3.11 and Theorem 7.24](https://doi.org/10.1002/9781118400722) · [Lean arithmetic certificate](Multiplicity.lean)

## Finite enumeration with a global cutoff

Write \(D=D_0 f^2\) with \(D_0\) fundamental. The conductor \(f\) is odd: writing \(n=q f^2\) with \(q\) squarefree gives the same residue case as \(n\) modulo 8. The ring-class formula is
\[
  h(D)=\frac{h(D_0)}{w}\prod_{p^e\parallel f}p^{e-1}\bigl(p-(D_0/p)\bigr).
\]
The unit index \(w\) is 1 except when \(f>1\) and \(D_0=-3,-4\), where it is 3 and 2 respectively. Hence \(h(D_0)\le16\) (in the exceptional fields it is 1) and \(\varphi(f)\le48\). For odd \(p\), \(p^{e-1}(p-1)\ge p^{e/2}\); therefore \(f\le48^2\). Watkins's unconditional table gives \(|D_0|\le34483\) over all sixteen possible field class numbers. [Watkins, final table](https://magma.maths.usyd.edu.au/~watkins/papers/smallcn.pdf#page=23)

The certificate enumerates reduced primitive positive binary forms with \(|b|\le a\le c\), \(4ac-b^2\le34483\), and \(b\ge0\) if either equality holds. Grouping by fundamental discriminant gives the full field list. Its numbers of fields for each class number agree separately with all sixteen counts in Watkins's table. For each field the certificate applies the displayed conductor formula, retaining odd discriminants with \(h\le6\) and even discriminants of the required residue types with \(h\le16\).

Including the small values \(1\le n<14\) leaves **602** possible integers, the largest **4075**. For each, enumerate \(1\le x\le\sqrt{n/3}\) and \(x\le y\le\sqrt{(n-x^2)/2}\). Test whether \(n-x^2-y^2\) is a square and whether the triple is primitive. This gives the following exact result. [Reproducible certificate](classify.py) · [Verification output](classification.log)

| Positive primitive partitions | Number of integers | Greatest integer | All partitions of the greatest integer, as triples |
|---:|---:|---:|---|
| 1 | 60 | 793 | (6, 9, 26) |
| 2 | 147 | 1885 | (12, 29, 30), (16, 27, 30) |
| 3 | 185 | 4075 | (5, 9, 63), (23, 39, 45), (31, 33, 45) |

The Lean file proves the arithmetic implication from the orbit contributions and genus divisibility. The Gauss and ring-class formulas, genus theorem and Watkins classification are published inputs to the written proof. The finite classification runs in integer Python arithmetic.
