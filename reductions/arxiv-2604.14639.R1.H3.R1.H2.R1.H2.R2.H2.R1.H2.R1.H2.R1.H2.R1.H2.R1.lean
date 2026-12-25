import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Excluding exponent five on the remaining right boundary

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
H1 rules out the quintic tie for all remaining odd weights, using
the first digit in R1.H3.R1 and pRizz's prime test in R1.H3.R1.H2.R1.
The proof obtains the third digit from the tie, uses it to bound
the row from below by a positive auxiliary polynomial, and combines
the result with a quintic growth estimate and exact arithmetic.
H2 keeps the previous hypotheses for exponents at least six.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ a m r : ℕ, 5 ≤ a → Odd a → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  5*((2*a+1)*r)+a < 5*(a*m) →
  (a : ℤ)^5 ∣ ((r:ℤ)+1)^5-(r:ℤ)^5 →
  (∀ p : ℕ, p.Prime → Odd p → p ∣ a → 2 ≤ Nat.gcd 5 (p-1)) →
  x m 5 (a:ℝ) r ≠ x m 5 (a:ℝ) (r+1)

def H2 : Prop := ∀ l a m r : ℕ, 6 ≤ l → 5 ≤ a → Odd a → 2 ≤ m →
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

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 l a m r hl ha hoa hm hb hw hr hmr hloc hc hg hf hs hp h3 hprev ht
  rcases eq_or_lt_of_le hl with he | he
  · subst l
    apply h1 a m r ha hoa hr hmr hloc hc hf
    intro p hprime hodd hd
    exact (hp p 1 hprime hodd (by decide) (by simpa only [pow_one] using hd)).1
  exact h2 l a m r he ha hoa hm hb hw hr hmr hloc hc hg hf hs hp h3 hprev ht

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
