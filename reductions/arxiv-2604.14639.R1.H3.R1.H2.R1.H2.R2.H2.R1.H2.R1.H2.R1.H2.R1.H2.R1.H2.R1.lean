import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Excluding exponent six on the remaining right boundary

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
At exponent six a surviving weight has a prime divisor with
gcd(6,p−1)≥3, so it is at least seven. At the exceptional center
all its prime divisors would satisfy the same constraint and hence
would be one modulo three, contradicting the previous reduction.

H1 excludes any other sextic tie, uniformly in the odd weight.
Its proof uses the three-digit denominator congruence, an auxiliary
polynomial, a uniform growth estimate, and a finite divisor test with
a lift valid even when three divides the weight. H2 retains the
previous hypotheses for all larger exponents.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ a m r : ℕ, 7 ≤ a → Odd a → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  6*((2*a+1)*r)+a < 6*(a*m) →
  (a : ℤ)^6 ∣ ((r:ℤ)+1)^6-(r:ℤ)^6 →
  12*(a*m) ≠ 12*((2*a+1)*r)+7*(a+1) →
  x m 6 (a:ℝ) r ≠ x m 6 (a:ℝ) (r+1)

def H2 : Prop := ∀ l a m r : ℕ, 7 ≤ l → 5 ≤ a → Odd a → 2 ≤ m →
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

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 l a m r hl ha hoa hm hb hw hr hmr hloc hc hg hf hs hp h3 hprev ht
  rcases eq_or_lt_of_le hl with he | he
  · subst l
    have ha' : 7 ≤ a := by
      obtain ⟨p,hp',hd,_,hg'⟩ := ht.1
      by_contra! h
      have ho := Nat.odd_iff.mp hoa
      have ha5 : a=5 := by omega
      rw [ha5] at hd
      have h5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left hp'.ne_one
      rw [h5] at hg'
      exact (by decide : ¬3 ≤ Nat.gcd 6 (5-1)) hg'
    apply h1 a m r ha' hoa hr hmr hloc hc hf
    intro hc'
    obtain ⟨_,hP,hD⟩ := ht.2 hc'
    obtain ⟨p,hp',hd,hnd⟩ := hD 3 le_rfl (by decide)
    have hg' := (hP p hp' hd).2
    apply hnd
    apply dvd_trans _ (Nat.gcd_dvd_right 6 (p-1))
    have hd' := Nat.gcd_dvd_left 6 (p-1)
    have hu := Nat.le_of_dvd (show 0 < 6 by decide) hd'
    have hcheck : ∀ d : Fin 7, 3 ≤ d.val → d.val ∣ 6 → 3 ∣ d.val := by decide
    exact hcheck ⟨Nat.gcd 6 (p-1),by omega⟩ hg' hd'
  exact h2 l a m r he ha hoa hm hb hw hr hmr hloc hc hg hf hs hp h3 hprev ht

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
