import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A necessary exponent and row window on the right boundary

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
H1 controls the exceptional centered case. H2 combines a sharper
growth estimate with prime power divisibility. In particular any
surviving prime power weight p^e has exponent dividing p−1, and
for composite weights the exponent is bounded by four times the
successor of the integer square root. H3 retains this smaller range
and the earlier divisibility constraints.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ n a m r : ℕ, 7 ≤ n → 5 ≤ a → 2*r+2 ≤ m →
  2*n ≤ a+1 → 2*n*(a*m)=2*n*((2*a+1)*r)+(n+1)*(a+1) →
  1000000*n^2*(a+1) ≤ r+1 → x m n (a:ℝ) r ≠ x m n (a:ℝ) (r+1)

def H2 : Prop := ∀ l a m r : ℕ, 7 ≤ l → 5 ≤ a → Odd a → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1)=r → l*((2*a+1)*r)+a < l*(a*m) → l < 12*a →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) →
  (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
    (∀ p : ℕ, p.Prime → p ∣ a → 3 ≤ Nat.gcd l (p-1)) ∧
    (∀ d : ℕ, 3 ≤ d → d ∣ l → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1) ∧
    (2*l ≤ a+1 → r+1 < 1000000*l^2*(a+1))) →
  x m l (a:ℝ) r = x m l (a:ℝ) (r+1) →
  37 ≤ a ∧ l ≤ a-1 ∧ (¬a.Prime → l < 4*(Nat.sqrt a+1)) ∧
  (∀ p e : ℕ, p.Prime → 0 < e → a=p^e → l ∣ p-1) ∧
  (7*(r+1) ≤ 4*l^2*(a+1)^2 ∨
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) ∧
     2*l ∣ a+1 ∧ r+1 < 1000000*l^2*(a+1)))

def H3 : Prop := ∀ l a m r : ℕ, 7 ≤ l → 37 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  l*((2*a+1)*r)+a < l*(a*m) →
  l ≤ a-1 → (¬a.Prime → l < 4*(Nat.sqrt a+1)) →
  (∀ p e : ℕ, p.Prime → 0 < e → a=p^e → l ∣ p-1) →
  (7*(r+1) ≤ 4*l^2*(a+1)^2 ∨
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) ∧
     2*l ∣ a+1 ∧ r+1 < 1000000*l^2*(a+1))) →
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

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 l a m r hl ha hoa hm hb hw hr hmr hloc hc hg hf hs hp ht3 hprev ht he
  have hn := h2 l a m r hl ha hoa hmr hloc hc hg.1 hp ht.1 (by
    intro hd
    obtain ⟨_,hP,hD⟩ := ht.2 hd
    refine ⟨fun p hpr hdv => (hP p hpr hdv).2,hD,?_⟩
    intro hn
    exact lt_of_not_ge fun h => h1 l a m r hl ha hmr hn hd h he) he
  obtain ⟨ha',hl',hco,hpp,hrow⟩ := hn
  exact h3 l a m r hl ha' hoa hm hb hw hr hmr hloc hc hl' hco hpp hrow hf hs hp ht3 hprev ht he

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
