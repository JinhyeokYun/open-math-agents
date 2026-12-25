import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1
import Mathlib

/-!
# Prefixes shared by many boundary rows

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), unit weight.
In the preceding reduction the ternary expansion of k starts with s ones,
a two and d more digits. Thus 3k+1 has the same initial run with d+1 more
digits. Retain r of those d+1 digits to get the prefix n and omit b digits.

The same prefix tests every odd exponent j at precision q up to 2r+2
using only row n. The resulting class modulo 3^(q-1) is exact. If
s+b ≤ r+1, even the candidate exponent is unique for the whole block.
If b ≤ 2r+2, two candidate exponents are equal or their difference
exceeds the index difference.

The additional prime test records the first nonzero digit of the numerator
at every odd prime p for which p-1 divides l-1. The remaining H2 still
requires ruling out equality in these families.
-/

open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1

def H1 : Prop := ∀ l k s u d : ℕ, 7 ≤ l → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    k+1 < 2*l^2 → 3*l < 5*(k+1) →
    (3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l) →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l) →
    (∀ p e : ℕ, p.Prime → 2 < p → p-1 ∣ l-1 → p^e ∣ ((3*k+1).choose (k+1))^l →
      (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) ≡
        ((3*k+1).choose (k+1))^l [MOD p^(e+1)]) ∧
    (∀ r b n : ℕ, r+b=d+1 →
      (3*u+2)*3^r ≤ n → n < (3*u+3)*3^r →
      n*3^b ≤ 3*k+1 → 3*k+1 < (n+1)*3^b →
      (∀ q j : ℕ, 2 ≤ q → q ≤ 2*r+2 → q ≤ l → 3 ≤ j → Odd j → q ≤ j →
        ((3^q ∣ ∑ i ∈ range (n/3+1), n.choose i ^ j) ↔ 3^(q-1) ∣ Nat.dist j l)) ∧
      (∀ m j : ℕ, n*3^b ≤ 3*m+1 → 3*m+1 < (n+1)*3^b →
        7 ≤ j → Odd j → m+1 < 2*j^2 → 3*j < 5*(m+1) →
        (3^j ∣ ∑ i ∈ range (m+1), ((3*m+1).choose i)^j) →
        3^(2*r+1) ∣ Nat.dist j l ∧
        (b ≤ 2*r+2 → j=l ∨ Nat.dist m k < Nat.dist j l) ∧
        (s+b ≤ r+1 → j=l)))

def H2 : Prop := ∀ l k s u d : ℕ, 7 ≤ l → 2 ≤ k → Even k → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    k+1 < 2*l^2 → 3*l < 5*(k+1) →
    (3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l) →
    (∀ j : ℕ, 7 ≤ j → Odd j → k+1 < 2*j^2 → 3*j < 5*(k+1) →
      (3^j ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^j) → j=l) →
    (∀ v : ℕ, 1 ≤ v → 3^v ∣ l → 3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l) →
    (∀ p e : ℕ, p.Prime → 2 < p → p-1 ∣ l-1 → p^e ∣ ((3*k+1).choose (k+1))^l →
      (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) ≡
        ((3*k+1).choose (k+1))^l [MOD p^(e+1)]) →
    (∀ r b n : ℕ, r+b=d+1 →
      (3*u+2)*3^r ≤ n → n < (3*u+3)*3^r →
      n*3^b ≤ 3*k+1 → 3*k+1 < (n+1)*3^b →
      (∀ q j : ℕ, 2 ≤ q → q ≤ 2*r+2 → q ≤ l → 3 ≤ j → Odd j → q ≤ j →
        ((3^q ∣ ∑ i ∈ range (n/3+1), n.choose i ^ j) ↔ 3^(q-1) ∣ Nat.dist j l)) ∧
      (∀ m j : ℕ, n*3^b ≤ 3*m+1 → 3*m+1 < (n+1)*3^b →
        7 ≤ j → Odd j → m+1 < 2*j^2 → 3*j < 5*(m+1) →
        (3^j ∣ ∑ i ∈ range (m+1), ((3*m+1).choose i)^j) →
        3^(2*r+1) ∣ Nat.dist j l ∧
        (b ≤ 2*r+2 → j=l ∨ Nat.dist m k < Nat.dist j l) ∧
        (s+b ≤ r+1 → j=l))) →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 l k s u d hl hk he ho hs hr hu ha hb hlo hhi hp huniq hv ht
  obtain ⟨hpr,hblock⟩ := h1 l k s u d hl ho hs hr hu ha hb hlo hhi hp ht
  exact h2 l k s u d hl hk he ho hs hr hu ha hb hlo hhi hp huniq hv hpr hblock ht

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1

