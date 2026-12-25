import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Simultaneous restrictions in bases 7, 11 and 19

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), unit weight.
Write 3k+1=a p^d+t and k=b p^d+v. If t ≤ v and v+1 < p^d,
an entire block of columns contributes its full low-digit sum and the
next binomial coefficient is divisible by p. This works at every scale
and is unconditional in p. The resulting obstruction uses modulus p^l.

In the last two conclusions a is the leading digit. Bases 7 and 19
exclude a third of the digit classes and half the width of another third
for the indicated exponent classes. Base 11 covers every odd exponent
with the listed exceptions. The last disjunct restricts the first digit
of k from the right distinct from ten, and requires agreement of the
two complete power sums modulo 11^l. H2 still has to exclude equality.
-/

open Finset

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop := ∀ l k : ℕ, Even k → Odd l →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l) →
    (∀ p d a t b v : ℕ, p.Prime → t ≤ v → v+1 < p^d →
      3*k+1=a*p^d+t → k=b*p^d+v →
      (p ∣ ∑ i ∈ range (b+1), a.choose i ^ l) ∨
      (p ∣ ∑ i ∈ range (t+1), t.choose i ^ l) ∨
      (∑ i ∈ range (k+2), (k+1).choose i ^ l) ≡
        (∑ i ∈ range (k+1), k.choose i ^ l) [MOD p^l]) ∧
    (∀ p d a t : ℕ,
      ((p=7 ∧ l%6=1) ∨ (p=19 ∧ (l%18=1 ∨ l%18=3 ∨ l%18=15))) →
      1 ≤ d → a < p → t < p^d → 3*k+1=a*p^d+t →
      a%3=0 ∨ (a%3=1 ∧ p^d ≤ 2*t)) ∧
    (∀ d a t : ℕ, 1 ≤ d → a < 11 → t < 11^d → 3*k+1=a*11^d+t →
      a%3=0 ∨ (a%3=1 ∧ 11^d ≤ 2*t) ∨ a=10 ∨ (a=8 ∧ l%10=7) ∨
      (a=2 ∧ l%10=3 ∧ k+1=11^d) ∨
      ((∑ i ∈ range (k+2), (k+1).choose i ^ l) ≡
        (∑ i ∈ range (k+1), k.choose i ^ l) [MOD 11^l] ∧
       ∃ e q x : ℕ, k+1=(11*q+x+1)*11^e ∧
         ((l%10=7 ∧ (x=2 ∨ x=3)) ∨ (l%10=9 ∧ (x=3 ∨ x=6)))))

def H2 : Prop := ∀ l k s u d : ℕ,
    let S (n i j : ℕ) := ∑ a ∈ range (i+1), n.choose a ^ j
    7 ≤ l → 2 ≤ k → Even k → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    k+1 < 2*l^2 → 3*l < 5*(k+1) →
    (3^l ∣ S (3*k+1) k l) →
    (∀ j : ℕ, 7 ≤ j → Odd j → k+1 < 2*j^2 → 3*j < 5*(k+1) →
      (3^j ∣ S (3*k+1) k j) → j=l) →
    (∀ v : ℕ, 1 ≤ v → 3^v ∣ l → 3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l) →
    (∀ p e : ℕ, p.Prime → 2 < p → p-1 ∣ l-1 → p^e ∣ ((3*k+1).choose (k+1))^l →
      (S (3*k+1) k l) ≡ ((3*k+1).choose (k+1))^l [MOD p^(e+1)]) →
    (∀ r b n : ℕ, r+b=d+1 →
      (3*u+2)*3^r ≤ n → n < (3*u+3)*3^r →
      n*3^b ≤ 3*k+1 → 3*k+1 < (n+1)*3^b →
      (∀ q j : ℕ, 2 ≤ q → q ≤ 2*r+2 → q ≤ l → 3 ≤ j → Odd j → q ≤ j →
        ((3^q ∣ S n (n/3) j) ↔ 3^(q-1) ∣ Nat.dist j l)) ∧
      (∀ m j : ℕ, n*3^b ≤ 3*m+1 → 3*m+1 < (n+1)*3^b →
        7 ≤ j → Odd j → m+1 < 2*j^2 → 3*j < 5*(m+1) →
        (3^j ∣ S (3*m+1) m j) →
        3^(2*r+1) ∣ Nat.dist j l ∧
        (b ≤ 2*r+2 → j=l ∨ Nat.dist m k < Nat.dist j l) ∧
        (s+b ≤ r+1 → j=l))) →
    (∀ p d a t b v : ℕ, p.Prime → t ≤ v → v+1 < p^d →
      3*k+1=a*p^d+t → k=b*p^d+v →
      (p ∣ S a b l) ∨
      (p ∣ S t t l) ∨
      (S (k+1) (k+1) l) ≡ (S k k l) [MOD p^l]) →
    (∀ p d a t : ℕ,
      ((p=7 ∧ l%6=1) ∨ (p=19 ∧ (l%18=1 ∨ l%18=3 ∨ l%18=15))) →
      1 ≤ d → a < p → t < p^d → 3*k+1=a*p^d+t →
      a%3=0 ∨ (a%3=1 ∧ p^d ≤ 2*t)) →
    (∀ d a t : ℕ, 1 ≤ d → a < 11 → t < 11^d → 3*k+1=a*11^d+t →
      a%3=0 ∨ (a%3=1 ∧ 11^d ≤ 2*t) ∨ a=10 ∨ (a=8 ∧ l%10=7) ∨
      (a=2 ∧ l%10=3 ∧ k+1=11^d) ∨
      ((S (k+1) (k+1) l) ≡ (S k k l) [MOD 11^l] ∧
       ∃ e q x : ℕ, k+1=(11*q+x+1)*11^e ∧
         ((l%10=7 ∧ (x=2 ∨ x=3)) ∨ (l%10=9 ∧ (x=3 ∨ x=6))))) →
    (S (3*k+1) k l) * (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (S (3*k+1) (k+1) l) * (∑ i ∈ range (k+1), (k.choose i)^l)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 l k s u d hl hk he ho hs hr hu ha hb hlo hhi hp huniq hv hpr hblock ht
  obtain ⟨hg,h719,h11⟩ := h1 l k he ho ht
  exact h2 l k s u d hl hk he ho hs hr hu ha hb hlo hhi hp huniq hv hpr hblock hg h719 h11 ht

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1

