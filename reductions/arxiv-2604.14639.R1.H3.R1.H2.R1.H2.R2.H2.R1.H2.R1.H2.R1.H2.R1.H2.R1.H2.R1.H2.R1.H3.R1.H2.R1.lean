import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Linear dependence of the right-boundary row bound on the exponent

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).

For noncentral ties, H1 replaces 7s ≤ 4ℓ²(a+1)² by 2s ≤ ℓ(a+1)²,
where s=r+1. The sum w of the distinct cyclotomic degrees now satisfies
ℓ < 3w in place of ℓ < 4w. At every prime power weight a=p^e,
the actual order d must satisfy eℓ < (2e+1)φ(d). This excludes all
multiples of six, including at prime weights where the preceding
criterion still allowed them. It also removes the ℓ=3d alternative
and requires each odd prime divisor of even ℓ to exceed 2e+1.
H2 retains the remaining adjacent comparisons.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m r : ℕ, 7 ≤ l → 37 ≤ a → Odd a → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  l*((2*a+1)*r)+a < l*(a*m) →
  l ≤ a-1 → (¬a.Prime → l < 4*(Nat.sqrt a+1)) →
  (∀ p e : ℕ, p.Prime → 0 < e → a=p^e → l ∣ p-1) →
  (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1) →
  (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ l ∣ p-1) →
  (let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
    let w := (a.primeFactors.image f).sum Nat.totient
    a^l ≤ Nat.gcd l (a^l)*(2*r+1)^w ∧
    l < 4*w ∧ w ≤ a.primeFactors.card*l.totient ∧
    (∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ a →
      let d := f p
      let k := e*l-padicValNat p l
      2 ≤ d ∧ d ∣ Nat.gcd l (p-1) ∧ p^k ∣ (r+1)^d-r^d ∧
      p^k ≤ (2*r+1)^d.totient ∧
      (¬ p ∣ 2*r+1 → 3 ≤ d ∧ (p^k)^2 ≤ (3*(r+1)^2)^d.totient)) ∧
    (∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
      let d := f p
      3 ≤ d ∧ d ∣ l ∧ e*l < 2*(e+1)*d.totient ∧ e*l < 2*(e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d) ∨ (Odd d ∧ e=1 ∧ l=3*d)) ∧
      ¬210 ∣ l ∧ (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → e+1<q))) →
  x m l (a:ℝ) r = x m l (a:ℝ) (r+1) →
  (let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
    let w := (a.primeFactors.image f).sum Nat.totient
    ((2*(r+1) ≤ l*(a+1)^2 ∧ l < 3*w) ∨
      2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1)) ∧
    (∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
      let d := f p
      2*(r+1) ≤ l*(a+1)^2 ∧
      e*l < (2*e+1)*d.totient ∧ e*l < (2*e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d)) ∧ ¬6 ∣ l ∧
      (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → 2*e+1<q)))

def H2 : Prop := ∀ l a m r:ℕ, 7 ≤ l → 37 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  l*((2*a+1)*r)+a < l*(a*m) →
  l ≤ a-1 → (¬a.Prime → l < 4*(Nat.sqrt a+1)) →
  (∀ p e:ℕ, p.Prime → 0<e → a=p^e → l ∣ p-1) →
  (7*(r+1) ≤ 4*l^2*(a+1)^2 ∨
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) ∧
     2*l ∣ a+1 ∧ r+1 < 1000000*l^2*(a+1))) →
  (a:ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e:ℕ, p.Prime → Odd p → 0<e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (3 ∣ a → padicValNat 3 (2*r+1)+padicValNat 3 l = l*padicValNat 3 a) →
  x m l (a:ℝ) (r-1) ≤ x m l (a:ℝ) r →
  ((∃ p:ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
      (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l ∧
      (∀ p:ℕ, p.Prime → p ∣ a → ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
      (∀ d:ℕ, 3 ≤ d → d ∣ l → ∃ p:ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1))) →
  (let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
    let w := (a.primeFactors.image f).sum Nat.totient
    a^l ≤ Nat.gcd l (a^l)*(2*r+1)^w ∧
    l < 4*w ∧ w ≤ a.primeFactors.card*l.totient ∧
    (∀ p e:ℕ, p.Prime → 0<e → p^e ∣ a →
      let d := f p
      let k := e*l-padicValNat p l
      2 ≤ d ∧ d ∣ Nat.gcd l (p-1) ∧ p^k ∣ (r+1)^d-r^d ∧
      p^k ≤ (2*r+1)^d.totient ∧
      (¬ p ∣ 2*r+1 → 3 ≤ d ∧ (p^k)^2 ≤ (3*(r+1)^2)^d.totient))) →
  (let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
    let w := (a.primeFactors.image f).sum Nat.totient
    ((2*(r+1) ≤ l*(a+1)^2 ∧ l < 3*w) ∨
      2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1)) ∧
    (∀ p e:ℕ, p.Prime → 0<e → a=p^e →
      let d := f p
      2*(r+1) ≤ l*(a+1)^2 ∧
      e*l < (2*e+1)*d.totient ∧ e*l < (2*e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d)) ∧ ¬6 ∣ l ∧
      (2 ∣ l → ∀ q:ℕ, q.Prime → Odd q → q ∣ l → 2*e+1<q))) →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 l a m r hl ha ho hm hb hw hr hmr hloc hc hla hco hpp hrow hf hs hv h3 hprev ht hy he
  refine h2 l a m r hl ha ho hm hb hw hr hmr hloc hc hla hco hpp hrow hf hs hv h3 hprev ht
    ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1⟩ ?_ he
  refine h1 l a m r hl ha ho hmr hloc hc hla hco hpp ?_ ?_ hy he
  · obtain ⟨p,hp,hpa,hnd,_⟩ := ht.1
    exact ⟨p,hp,hpa,hnd⟩
  · intro hj
    exact (ht.2 hj).2.2 l (by omega) (dvd_refl _)

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
