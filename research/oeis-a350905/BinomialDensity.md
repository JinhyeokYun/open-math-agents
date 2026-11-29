# Both binomial sequences in Gerasimov's conjecture have natural density zero

Let $A$ consist of the integers $n\ge3$ for which $\binom n3$ divides
$\binom{3^n-3}{2}$, and let $B$ use $\binom{3^n-2}{3}$ in the second position.
Then $A\cup B$ has natural density zero. Gerasimov also asked whether every member
of $A\cap B$ is prime. The counterexample supplied by @minilozio in PR 117967
passed an independent Lean kernel check on 30 November 2026. The proof below
concerns the frequency of members. [OEIS A350905](https://oeis.org/A350905) · [OEIS A350176](https://oeis.org/A350176) · [Counterexample](https://github.com/lefttosolve2/open-math-agents/pull/117967)

## The local obstruction

Fix an odd prime $\ell$. Take a prime $q>3$ such that none of $2,3,4$ is
an $\ell$-th power modulo $q$. If $\ell\mid n$, then $3^n$ is such a
power. Consequently $q$ divides none of $3^n-2,3^n-3,3^n-4$.

Suppose now that $n\in A\cup B$. If $q\mid n(n-1)(n-2)$, then
$q\mid\binom n3$, since $q>3$. Membership in $A$ would force $q$
to divide $(3^n-3)(3^n-4)$. Membership in $B$ would force $q$ to divide
$(3^n-2)(3^n-3)(3^n-4)$. Both are impossible. Thus every member of
$A\cup B$ divisible by $\ell$ avoids the three distinct classes $0,1,2\pmod q$.

## Positive density of obstructing primes for each fixed odd prime

Put $F=\mathbb Q(\zeta_\ell)$ and
$L=F(2^{1/\ell},3^{1/\ell})$. The classes of 2 and 3 in
$F^\times/(F^\times)^\ell$ are independent. Indeed, if
$2^a3^b=x^\ell$ in $F$, the field norm gives
$2^{a(\ell-1)}3^{b(\ell-1)}=N(x)^\ell$.
Taking the rational valuations at 2 and 3 gives $\ell\mid a$ and $\ell\mid b$.
Kummer theory therefore identifies $\operatorname{Gal}(L/F)$ with
$(\mathbb Z/\ell)^2$ by the two exponents with which an automorphism multiplies
the chosen radicals by powers of $\zeta_\ell$. The extension $L/\mathbb Q$
is Galois and has degree $\ell^2(\ell-1)$. [Milne, *Fields and Galois Theory*, Kummer theory](https://www.jmilne.org/math/CourseNotes/FT.pdf)

Within this kernel, take the elements with both coordinates nonzero. This
set is invariant under conjugation in the full Galois group. Equivalently,
its elements fix $F$ and fix no root of either $X^\ell-2$ or $X^\ell-3$.
Chebotarev gives rational primes with Frobenius in this set density
$(\ell-1)^2/[L:\mathbb Q]=(\ell-1)/\ell^2$ among primes. After omitting
the finitely many primes dividing $6\ell$, these primes split in $F$,
have $q\equiv1\pmod\ell$, and neither polynomial has a root modulo $q$.
Moreover, 4 can be an $\ell$-th power only if 2 is one, since 4 is the square
of 2 and squaring is invertible on the quotient by $\ell$-th powers for odd
$\ell$. This gives a set $S_\ell$ of obstructing primes with divergent
reciprocal sum, by partial summation and the prime number theorem. [Milne, *Class Field Theory*, Theorem V.3.23](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## The two finite sieves

For any finite $T\subset S_\ell$, the Chinese remainder theorem gives
natural density $\prod_{q\in T}(1-3/q)$ to integers avoiding $0,1,2$
modulo every $q\in T$. This bounds the upper natural density of
$(A\cup B)\cap\ell\mathbb N$. The product tends to zero as $T$ exhausts
$S_\ell$. Thus this upper density is zero for each fixed odd prime $\ell$.

For any finite set $E$ of odd primes the portion of $A\cup B$ divisible by
some $\ell\in E$ still has upper density zero by finite subadditivity.
The remaining integers avoid $0\pmod\ell$ for every $\ell\in E$, so their
upper density is at most $\prod_{\ell\in E}(1-1/\ell)$. The reciprocal
sum over the odd primes diverges. Letting $E$ increase proves the claim.

The local obstruction has a separate Lean proof in
[BinomialPowerObstruction.lean](BinomialCofactorResearch.lean).
The Kummer, Chebotarev and density arguments above are a written proof.
