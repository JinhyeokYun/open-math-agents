# Greatest integers with a prescribed number of representations by three positive squares

The four input URLs and their hashes are listed in the [reproduction instructions](DataSources.md).

For every one of the 34 data terms of A095812 and the 30 data terms of A096021, the integer in the contest statement is the greatest \(n\) with \(4\nmid n\) and the prescribed positive representation count. The proof below uses Theorem 2 of Kimura's October 2026 preprint for the completeness of its list of imaginary quadratic fields. The theorem is stated without GRH. It uses a recent zero-free estimate for real Dirichlet characters. Our local computation checks the entire input checksum, checks its overlap with Watkins independently, and enumerates every conductor allowed by the proof. The whole result is a written proof with exact integer computation. [Kimura, Theorem 2](https://arxiv.org/abs/2610.21511) · [A095812](https://oeis.org/A095812) · [A096021](https://oeis.org/A096021) · [Reproduction log](class_maxima.log)

With Watkins's 2004 theorem alone the same proof gives global maxima for A095812 at \(k=1,\ldots,15,17,\ldots,23\), and for A096021 at \(k=1,\ldots,15,17,18,19,21,23\). It settles the entire \(n\equiv3\bmod8\) branch for all 64 terms. In that branch the maxima already equal the listed global values except at A095812's first two indices, where the branch maxima are 427 and 1555. [Watkins's paper](https://magma.maths.usyd.edu.au/~watkins/papers/smallcn.pdf) · [Watkins's original data](https://magma.maths.usyd.edu.au/~watkins/papers/CLASSNO.out)

## Signed counts and exceptional stabilizers

Let \(n=qf^2>0\) with \(q\) squarefree and \(f\) odd. Such a decomposition exists for every \(n\) under consideration; \(q\equiv7\bmod8\) has no representations. Let \(R(n)\) count all ordered signed triples, \(Z(n)\) count integer pairs for \(x^2+y^2=n\), and \(U(n)\) count those for \(x^2+2y^2=n\). Let \(A(n)\) count \(0<x<y<z\) and \(P(n)\) count \(0<x\le y\le z\). Put \(I_j=1\) if \(q=j\), and zero otherwise. Then
\[
\begin{aligned}
48 A(n)&=R(n)-3Z(n)-6U(n)+18I_1+12I_2+16I_3,\\
48 P(n)&=R(n)-3Z(n)+6U(n)-6I_1-12I_2+16I_3.
\end{aligned}
\]
To see the first identity, delete from the signed points the three coordinate planes and the six planes \(x_i=\pm x_j\). Each off-wall orbit has size 48. For \(q=1\) the six points of type \((a,0,0)\) each lie on four planes. For \(q=2\) the twelve points of type \((a,a,0)\) each lie on two; for \(q=3\) the eight points of type \((a,a,a)\) each lie on three. These exhaust multiple intersections up to signs and permutations. For the second identity add the positive repeated-coordinate orbits. Each orbit with precisely two equal and all nonzero gives 24 diagonal-plane incidences. The exceptional three types respectively give 12, 12 and 24 diagonal incidences; the last contributes one additional positive orbit. These identities also justify the exceptional-kernel counts in the program.

For \(q>3,\ q\not\equiv7\bmod8\), set \(D=-q\) for \(q\equiv3\bmod8\), and \(D=-4q\) otherwise. Gauss's primitive three-square formula gives \(R(q)=24h(D)\) in the first case and \(12h(D)\) in the second. Here \(\gcd(x,y,z)=1\) for every representation of a squarefree \(q\). At \(q=1,2,3\) use \(R(q)=6,12,8\). For an odd prime power \(p^e\parallel f\) let \(\chi_p=(-q/p)\); its value is zero if \(p\mid q\). The Hirschhorn–Sellers squareclass formula gives
\[
 R(qf^2)=R(q)M,\quad M=\prod_{p^e\parallel f}
 \left[p^e+(1-\chi_p)\frac{p^e-1}{p-1}\right]\ge f.
\]
Removing the other square factors in the Legendre symbols preserves \(\chi_p\). [Gauss's formula, Voight, Theorem 30.1.3](https://jvoight.github.io/quat-book.pdf) · [Hirschhorn and Sellers, squareclass formula](https://www.d.umn.edu/~jsellers/p8.pdf#page=3)

The binary forms are norms in \(\mathbb Z[i]\) and \(\mathbb Z[\sqrt{-2}]\), two norm-Euclidean rings with four and two units, respectively. Thus \(Z(q)=4\cdot2^s\) if every odd prime of \(q\) is \(1\bmod4\), and is zero otherwise. Likewise \(U(q)=2\cdot2^s\) when every odd prime of \(q\) is \(1\) or \(3\bmod8\), and is zero otherwise. Here \(s\) is the number of odd primes of \(q\); the prime 2 is ramified in both rings. A split prime with valuation \(v\) has \(v+1\) choices of norm factorization. An inert prime must have even valuation, with a unique choice in that case. Consequently \(Z(n)=Z(q)M_Z,\ U(n)=U(q)M_U\) for positive integer multipliers that can be chosen as follows. Each split \(p^e\parallel f\) contributes \(2e+1\) when \(p\nmid q\), or \(e+1\) when \(p\mid q\). Each inert \(p\) contributes 1. These choices work even when the original binary count is zero. In particular \(M_Z,M_U\le\tau(f^2)\le f\); for odd \(p\) the latter inequality follows from \(2e+1\le p^e\).

## Global bounds for the squarefree kernel and conductor

Write \(g=2^{\omega(|D|)-1}\). Genus theory for a negative fundamental discriminant gives \(g\mid h(D)\). This divisibility, together with \(k>0\), controls how many ramified primes could contribute to the wall corrections. [Gauss genus theory, Cox, *Primes of the Form \(x^2+ny^2\)*, §§3 and 6](https://doi.org/10.1002/9781118400722)

For \(q>3,\ q\equiv3\bmod8\), there is no coordinate-wall point. There are \(g\) diagonal-wall orbits at \(q\) when \(U(q)>0\), or zero otherwise. Let \(u\) indicate this choice. The exact formulas above yield
\[
 h(D)M=2k-u g M_U\quad(P),\qquad h(D)M=2k+u g M_U\quad(A).
\]
Thus \(g\mid 2k\) in both cases, so \(g\) is no larger than the largest power of 2 dividing \(2k\). In the positive case \(h\le2k\le68\), and in the distinct case \(h\le2k+g\le60+32=92\).

For \(q>3,\ q\equiv1,2\bmod4\), the two indicators \(z,u\) express whether the coordinate or diagonal walls have any points. Each nonempty type contributes \(g/2\) orbits at \(q\), since \(g=2^s\). Here \(g\ge2\). Consequently
\[
 h(D)M=4k+g(zM_Z-uM_U)\quad(P),\qquad
 h(D)M=4k+g(zM_Z+uM_U)\quad(A).
\]
In particular \(g\mid4k\). Write \(\ell(k)=2^{v_2(4k)}\). Uniformly over all \(f\) we have
\[
h(D)\le4k+\ell(k)\quad(P),\qquad h(D)\le4k+2\ell(k)\quad(A).
\]
For the 34 and 30 specified indices these bounds are at most 256 and 192 respectively, by checking the possible \(v_2(k)\). The indices for which the respective right hand side is at most 100 give exactly the Watkins-only sets stated above by this criterion.

For \(q>3\), the number of wall incidences at \(q\) is \(3Z(q)+6U(q)\le R(q)\), since every point lies on at most one wall. Also \(R(q)\ge24\), since a represented point with no multiple wall has signed permutation orbit of size at least 24. Thus in either problem
\[
 fR(q)\le48k+\tau(f^2)R(q),\qquad f\le2k+\tau(f^2).
\]
For \(q=1,2,3\) a point lies on at most four walls, \(R(q)\ge6\), and the same argument applied to the actual union of walls gives \(f\le8k+4\tau(f^2)\). The complement of all walls has \(48A(n)\le48k\) points even in the positive convention. For odd \(f\), \(\tau(f^2)\le3\sqrt f\): the maximum of \((2e+1)/p^{e/2}\) over \(e\ge0\) is \(3/\sqrt p\) for \(p=3,5,7\) and 1 for \(p\ge11\). This follows by comparing successive terms; the product of the three excess factors is \(27/\sqrt{105}<3\). Since \(k\le34\), all candidates have \(f<100\) at \(q>3\) and \(f<576\) in the three exceptional squareclasses. These bounds do not depend on any search range for \(n\).

## Exact computation and provenance

[class_maxima.py](class_maxima.py) reads the two official Lean lists, Watkins's table, and [Kimura's CC0 field table](https://github.com/iwaokimura/cln-imq-2k/tree/main/lists). Its SHA-256 for the decompressed input with 4,115,897 entries is \( \texttt{075a201c8e7cce6c0b6013423a5d96c6308452afab2fa79882388fc46d8b0c45}\), the author's published checksum. It verifies that all 42,272 fields of class number at most 100 agree with Watkins, including their class numbers. It then retains all 273,440 fields of class number at most 256, checks every mathematically eligible \(f\), and evaluates the two integer formulas. It records 71,918 qualifying pairs of an integer and a choice of convention. It also counts sorted positive triples directly at each of the 64 proposed maxima. Every proposed value agrees with the computed global maximum. Run with Python 3 and optionally pass the upstream statement directory via \(\texttt{--statements}\). [Author's checksums](https://raw.githubusercontent.com/iwaokimura/cln-imq-2k/main/lists/SHA256SUMS) · [Complete output](class_maxima.log)

Kimura's paper separates its analytic cutoff, the finite sieve above the Mosunov–Jacobson tables, and the extraction of the list from those tables. The paper's Lean declarations prove the zero gap and the high-discriminant cutoff; its mapping explicitly says that the final list theorem, Theorem 2, is not formalized. Here the checks on the downloaded table and the representation computation are local. The zero-free proof and the upstream finite sieve have not been rerun as part of this verification. The full-list conclusion beyond the stated Watkins-only indices therefore uses Kimura's unrefereed completeness theorem. An independent route using GRH and the Cremona–Sutherland enumeration gives the same reduction. [Kimura's formalization map](https://raw.githubusercontent.com/iwaokimura/cln-imq-2k/main/lean/PAPER-MAP.md) · [Cremona and Sutherland, §5](https://lucant.org/papers/2023/230123-Cremona.pdf#page=18)
