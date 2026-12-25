import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Simultaneous prime divisibility throughout the prefix

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), unit weight.
A single tie must force a set of distinct primes with product at least
2^(k/19). When k ≥ 18000, the primes larger than k+1 alone must have
product at least 2^(k/38). For every prime p in the set put Q equal to
the greatest power of p at most 3k+1. The remainder t modulo Q is at most k.

The complete row t has power sum divisible by p. Moreover at every
cutoff u ≤ k, the product of all the primes whose t is at most u, raised
to the common exponent floor(l/20)+1, divides that one truncated sum.
The same set of primes must work at every cutoff. H2 retains the earlier
conditions and asks for the final incompatibility.
-/

open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ l k : ℕ,
  let n := 3*k+1
  let S (i a j : ℕ) := ∑ b ∈ range (a+1), i.choose b ^ j
  let D (i : ℕ) := S i i l
  41 ≤ k → 1 ≤ l →
  S n k l * D (k+1) = S n (k+1) l * D k →
  (∃ F : Finset ℕ,
    let Q (p : ℕ) := p^(p.log n)
    let t (p : ℕ) := n%Q p
    2^k ≤ (∏ p ∈ F,p)^19 ∧
    (18000 ≤ k → 2^k ≤ (∏ p ∈ F with k+1 < p,p)^38) ∧
    (∀ p ∈ F, p.Prime ∧ k+1 < Q p ∧ Q p ≤ n ∧ t p ≤ k ∧
      (k+1 < p → Q p=p) ∧ p ∣ D (t p)) ∧
    (∀ u ≤ k, (∏ p ∈ F with t p ≤ u,p)^(l/20+1) ∣ S n u l))

def H2 : Prop := ∀ l k s u d : ℕ,
  let n := 3*k+1
  let S (i a j : ℕ) := ∑ b ∈ range (a+1), i.choose b ^ j
  let D (i : ℕ) := S i i l
  let P (i j : ℕ) := S (3*i+1) i j
  let B := (n.choose (k+1))^l
  7 ≤ l → 2 ≤ k → Even k → Odd l → 3 ≤ s → s%6+l%6=4 → 2*u+1=3^s →
  (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d → k+1 < 2*l^2 → 3*l < 5*(k+1) →
  3^l ∣ P k l →
  (∀ j : ℕ, 7 ≤ j → Odd j → k+1 < 2*j^2 → 3*j < 5*(k+1) → 3^j ∣ P k j → j=l) →
  (∀ v : ℕ, 1 ≤ v → 3^v ∣ l → 3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l) →
  (∀ p e : ℕ, p.Prime → 2 < p → p-1 ∣ l-1 → p^e ∣ B → P k l ≡ B [MOD p^(e+1)]) →
  (∀ r b a : ℕ, r+b=d+1 → (3*u+2)*3^r ≤ a → a < (3*u+3)*3^r →
    a*3^b ≤ n → n < (a+1)*3^b →
    (∀ q j : ℕ, 2 ≤ q → q ≤ 2*r+2 → q ≤ l → 3 ≤ j → Odd j → q ≤ j →
      (3^q ∣ S a (a/3) j ↔ 3^(q-1) ∣ j.dist l)) ∧
    (∀ m j : ℕ, a*3^b ≤ 3*m+1 → 3*m+1 < (a+1)*3^b →
      7 ≤ j → Odd j → m+1 < 2*j^2 → 3*j < 5*(m+1) → 3^j ∣ P m j →
      3^(2*r+1) ∣ j.dist l ∧
      (b ≤ 2*r+2 → j=l ∨ m.dist k < j.dist l) ∧ (s+b ≤ r+1 → j=l))) →
  (∀ p d a t b v : ℕ, p.Prime → t ≤ v → v+1 < p^d → n=a*p^d+t → k=b*p^d+v →
    p ∣ S a b l ∨ p ∣ D t ∨ D (k+1) ≡ D k [MOD p^l]) →
  (∀ p d a t : ℕ, ((p=7 ∧ l%6=1) ∨ (p=19 ∧ (l%18=1 ∨ l%18=3 ∨ l%18=15))) →
    1 ≤ d → a < p → t < p^d → n=a*p^d+t → a%3=0 ∨ (a%3=1 ∧ p^d ≤ 2*t)) →
  (∀ d a t : ℕ, 1 ≤ d → a < 11 → t < 11^d → n=a*11^d+t →
    a%3=0 ∨ (a%3=1 ∧ 11^d ≤ 2*t) ∨ a=10 ∨ (a=8 ∧ l%10=7) ∨
    (a=2 ∧ l%10=3 ∧ k+1=11^d) ∨ (D (k+1) ≡ D k [MOD 11^l] ∧
      ∃ e q x : ℕ, k+1=(11*q+x+1)*11^e ∧
        ((l%10=7 ∧ (x=2 ∨ x=3)) ∨ (l%10=9 ∧ (x=3 ∨ x=6))))) →
  (∃ F : Finset ℕ,
    let Q (p : ℕ) := p^(p.log n)
    let t (p : ℕ) := n%Q p
    2^k ≤ (∏ p ∈ F,p)^19 ∧
    (18000 ≤ k → 2^k ≤ (∏ p ∈ F with k+1 < p,p)^38) ∧
    (∀ p ∈ F, p.Prime ∧ k+1 < Q p ∧ Q p ≤ n ∧ t p ≤ k ∧
      (k+1 < p → Q p=p) ∧ p ∣ D (t p)) ∧
    (∀ u ≤ k, (∏ p ∈ F with t p ≤ u,p)^(l/20+1) ∣ S n u l)) →
  P k l * D (k+1) ≠ S n (k+1) l * D k

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 l k s u d _S hl hk he ho hs hr hu ha hb hlo hhi hp huniq hv hpr hblock hg h719 h11 ht
  have hk' : 41 ≤ k := by
    have h₀ := Nat.pow_le_pow_right (show 0 < 3 by decide) hs
    norm_num at h₀
    have h₁ := Nat.le_mul_of_pos_right (3*u+2) (show 0 < 3^d by positivity)
    omega
  exact h2 l k s u d hl hk he ho hs hr hu ha hb hlo hhi hp huniq hv hpr hblock hg h719 h11
    (h1 l k hk' (by omega) ht) ht

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

