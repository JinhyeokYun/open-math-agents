import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Prime divisors of the weight in a remaining tie

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
In every remaining tie at least one prime divisor p of the weight
has p ∤ 2r+1 and gcd(l,p−1) ≥ 3. This rules out, among others,
all powers of three and the entire case where every prime gives
order two in the first-digit congruence.

In the exceptional equality 2l(am−(2a+1)r)=(l+1)(a+1), every prime
factor must have these properties. The weight divides a fixed nonzero
integer depending only on l. For each divisor d≥3 of l some prime
factor must also fail to be 1 modulo d. In particular, a prime-power
weight cannot realize this equality.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m r : ℕ, 4 ≤ l → 5 ≤ a → Odd a →
  (r+1 ≤ 8*l^3*(a+1)^2 ∨ 2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1)) →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
      (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
      (∀ d : ℕ, 3 ≤ d → d ∣ l → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1))

def H2 : Prop := ∀ l a m r : ℕ, 4 ≤ l → 5 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  l*((2*a+1)*r)+a < l*(a*m) →
  (l < 12*a ∧ (r+1 ≤ 8*l^3*(a+1)^2 ∨
      (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) ∧
       2*l ∣ a+1 ∧ r+1 ≤ 8*l^3*(a+1)^(l+1)))) →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (3 ∣ a → padicValNat 3 (2*r+1)+padicValNat 3 l = l*padicValNat 3 a) →
  x m l (a:ℝ) (r-1) ≤ x m l (a:ℝ) r →
  ((∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
      (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
      (∀ d : ℕ, 3 ≤ d → d ∣ l → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1))) →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 l a m r hl ha hoa hm hb hw hr hmr hloc hc hg hf hs hp h3 hprev
  have ht := h1 l a m r hl ha hoa (hg.2.imp_right (fun he => he.1)) hf hs hp
  exact h2 l a m r hl ha hoa hm hb hw hr hmr hloc hc hg hf hs hp h3 hprev ht

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
