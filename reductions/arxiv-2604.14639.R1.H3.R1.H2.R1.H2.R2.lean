import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1
import Mathlib

/-!
# A uniform decreasing region for the right boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
With u = am − (2a+1)r, H1 rules out every tie with l*u ≤ a
and every tie at weight three. It also covers l ≤ 2, a range already
treated in the sibling reduction R1 by DoyeonKim3604, PR #263547.
Only a ≥ 5, l ≥ 3 and l*u ≥ a+1 can survive. H2 keeps all the
arithmetic tests in pRizz's parent reduction on that remaining interval.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m r : ℕ, 0 < l → 3 ≤ a → Odd a → 1 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (a = 3 ∨ l ≤ 2 ∨ l*(a*m) ≤ l*((2*a+1)*r)+a) →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

def H2 : Prop := ∀ l a m r : ℕ, 3 ≤ l → 5 ≤ a → Odd a → 2 ≤ m →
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

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 l a m r hl ha hoa hm hb hw hr hmr hloc hf hs hp h3 hprev
  by_cases h : a = 3 ∨ l ≤ 2 ∨ l*(a*m) ≤ l*((2*a+1)*r)+a
  · exact h1 l a m r hl ha hoa (by omega) hmr hloc hf h
  push Not at h
  have ha5 : 5 ≤ a := by
    obtain ⟨k,hk⟩ := hoa
    omega
  exact h2 l a m r (by omega) ha5 hoa hm hb hw hr hmr hloc h.2.2 hf hs hp h3 hprev

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2
