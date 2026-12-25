import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1
import Mathlib

/-!
# At most one remaining exponent on each row

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
The preceding reduction fixes a ternary prefix of the even index k.
Write P_j for the sum up to k in row 3k+1 at power j.

The test in the residual problem H2 singles out at most one odd exponent
by the divisibility of P_j alone, without consulting the complete row sums.
There is a further obstruction at every power of three dividing l.
For instance, among the multiples of 3^v with v positive, no exponent
through 3^(3^v) remains.

The two real inequalities sharpen the exterior regions in the independent
approach of josephabickel in PR #332275. The arithmetic test works
inside its remaining range. No proof file is imported.
-/

open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1

def H1 : Prop := ∀ l k s u d : ℕ, 4 ≤ l → 2 ≤ k → Even k → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l) →
    7 ≤ l ∧ k+1 < 2*l^2 ∧ 3*l < 5*(k+1) ∧
    (3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l) ∧
    (∀ j : ℕ, 7 ≤ j → Odd j → k+1 < 2*j^2 → 3*j < 5*(k+1) →
      (3^j ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^j) → j=l) ∧
    (∀ v : ℕ, 1 ≤ v → 3^v ∣ l → 3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l)

def H2 : Prop := ∀ l k s u d : ℕ, 7 ≤ l → 2 ≤ k → Even k → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    k+1 < 2*l^2 → 3*l < 5*(k+1) →
    (3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l) →
    (∀ j : ℕ, 7 ≤ j → Odd j → k+1 < 2*j^2 → 3*j < 5*(k+1) →
      (3^j ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^j) → j=l) →
    (∀ v : ℕ, 1 ≤ v → 3^v ∣ l → 3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l) →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 l k s u d hl hk he ho hs hr hu ha hb ht
  obtain ⟨h7,hlo,hhi,hp,huniq,hpow⟩ := h1 l k s u d hl hk he ho hs hr hu ha hb ht
  exact h2 l k s u d h7 hk he ho hs hr hu ha hb hlo hhi hp huniq hpow ht

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1

