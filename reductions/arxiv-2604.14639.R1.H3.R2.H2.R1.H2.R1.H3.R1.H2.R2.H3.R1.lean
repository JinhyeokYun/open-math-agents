import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib

/-!
# Restricting the exceptional rows for the unit-weight boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Among even indices and odd powers not already excluded in the preceding
reduction, a tie forces the base-three index to begin with s ones and
then a two. The initial run has length at least three and its residue is
determined by the exponent. The even powers are a separate question.
-/

open Finset
namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1

def H1 : Prop := ∀ l k : ℕ, 4 ≤ l → 2 ≤ k → Even k → Odd l → l%6 ≠ 5 →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l) →
    ∃ s u d : ℕ, 3 ≤ s ∧ s%6 + l%6 = 4 ∧ 2*u+1 = 3^s ∧
      (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

def H2 : Prop := ∀ l k : ℕ, 4 ≤ l → 2 ≤ k → Even k → Even l →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)

def H3 : Prop := ∀ l k s u d : ℕ, 4 ≤ l → 2 ≤ k → Even k → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.H3 := by
  intro h1 h2 h3 l k hl hk he h5
  rcases Nat.even_or_odd l with h | h
  · exact h2 l k hl hk he h
  intro ht
  obtain ⟨s,u,d,hs,hr,hu,ha,hb⟩ := h1 l k hl hk he h h5 ht
  exact h3 l k s u d hl hk he h hs hr hu ha hb ht

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1
