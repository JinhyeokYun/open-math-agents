import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2
import Mathlib

/-!
# The cubic power in the right boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
The first two digit tests in pRizz's reduction on this branch force
r+1 > a³/8 when l=3. The first test also creates a gap around the
point where the leading order terms of the adjacent comparison cancel.
H1 excludes every remaining cube by an estimate using three moments
of a weighted Pascal row. H2 keeps the previous constraints for l≥4.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ a m r : ℕ, 5 ≤ a → Odd a → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1)=r → 3*((2*a+1)*r)+a < 3*(a*m) →
  (a : ℤ)^3 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3 →
  (((a:ℤ)^3)^2 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3 +
    (a:ℤ)^3*(((r+1).choose 2:ℤ)^3-(r.choose 2:ℤ)^3)) →
  x m 3 (a:ℝ) r ≠ x m 3 (a:ℝ) (r+1)

def H2 : Prop := ∀ l a m r : ℕ, 4 ≤ l → 5 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  l*((2*a+1)*r)+a < l*(a*m) →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (3 ∣ a → padicValNat 3 (2*r+1)+padicValNat 3 l = l*padicValNat 3 a) →
  x m l (a:ℝ) (r-1) ≤ x m l (a:ℝ) r →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 l a m r hl ha hoa hm hb hw hr hmr hloc hc hf hs hp h3 hprev
  rcases eq_or_lt_of_le hl with he | he
  · subst l
    exact h1 a m r ha hoa hmr hloc hc hf hs
  exact h2 l a m r he ha hoa hm hb hw hr hmr hloc hc hf hs hp h3 hprev

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1
