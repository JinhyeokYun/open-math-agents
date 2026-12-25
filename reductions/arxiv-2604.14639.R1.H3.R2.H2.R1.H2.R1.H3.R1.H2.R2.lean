import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Boundary rows of the unit-weight Glasby–Paseman problem

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
We work in the existing reduction to m = 3k+1, k ≥ 1 and integer l ≥ 4.
The other proposed reduction in PR #332275 handles the outside of a diagonal
strip. This approach also applies inside that strip.

The arithmetic input H1 only concerns fifth powers modulo nine. The reduction
lifts it to every l = 6j+5, taking care of the unique exceptional index k=2
by a separate argument modulo sixteen. H2 is a strict comparison at odd k.
The remaining H3 concerns even indices in the other exponent classes.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2

open Finset

private lemma pow_reduce (l : ℕ) (hl : l%6 = 5) (x : ZMod 9) : x^l = x^5 := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = 6*j+5 := ⟨l/6, by omega⟩
  clear hl
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 6*(j+1)+5 = 6*j+5+6 by omega,pow_add,ih,←pow_add]
    exact (show ∀ y : ZMod 9, y^(5+6) = y^5 from by decide) x

private lemma pow_reduce16 (l j : ℕ) (hj : 5 ≤ j) (h : j ≤ l) (hh : l%4=j%4)
    (x : ZMod 16) : x^l = x^j := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, l = j+4*r := ⟨(l-j)/4, by omega⟩
  have v : x^(j+4)=x^j := by
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, j=b+5 := ⟨j-5,by omega⟩
    rw [add_assoc,pow_add,pow_add x b 5]
    rw [(show ∀ y : ZMod 16, y^(5+4)=y^5 from by decide) x]
  clear h hh
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show j+4*(r+1)=j+4*r+4 by omega,pow_add,ih,←pow_add,v]

private lemma k_two (l : ℕ) (hl : l%6=5) :
    (∑ i ∈ range (2+1), ((3*2+1).choose i)^l) *
        (∑ i ∈ range (2+2), ((2+1).choose i)^l) ≠
      (∑ i ∈ range (2+2), ((3*2+1).choose i)^l) *
        (∑ i ∈ range (2+1), ((2:ℕ).choose i)^l) := by
  intro h
  have g := congrArg (fun n : ℕ => (n:ZMod 16)) h
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow] at g
  rcases (show l%4=1 ∨ l%4=3 by omega) with h1 | h3
  · simp only [pow_reduce16 l 5 (by decide) (by omega) (by omega)] at g
    exact (by decide : ¬ ((∑ i ∈ range 3, (((7:ℕ).choose i:ℕ):ZMod 16)^5) *
      (∑ i ∈ range 4, (((3:ℕ).choose i:ℕ):ZMod 16)^5) =
      (∑ i ∈ range 4, (((7:ℕ).choose i:ℕ):ZMod 16)^5) *
      (∑ i ∈ range 3, (((2:ℕ).choose i:ℕ):ZMod 16)^5))) g
  · simp only [pow_reduce16 l 7 (by decide) (by omega) (by omega)] at g
    exact (by decide : ¬ ((∑ i ∈ range 3, (((7:ℕ).choose i:ℕ):ZMod 16)^7) *
      (∑ i ∈ range 4, (((3:ℕ).choose i:ℕ):ZMod 16)^7) =
      (∑ i ∈ range 4, (((7:ℕ).choose i:ℕ):ZMod 16)^7) *
      (∑ i ∈ range 3, (((2:ℕ).choose i:ℕ):ZMod 16)^7))) g


def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 2 →
  (∑ i ∈ range (k+1), (((3*k+1).choose i : ℕ) : ZMod 9)^5) *
      (∑ i ∈ range (k+2), (((k+1).choose i : ℕ) : ZMod 9)^5) ≠
    (∑ i ∈ range (k+2), (((3*k+1).choose i : ℕ) : ZMod 9)^5) *
      (∑ i ∈ range (k+1), ((k.choose i : ℕ) : ZMod 9)^5)

def H2 : Prop := ∀ l k : ℕ, 4 ≤ l → 1 ≤ k → Odd k →
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
      (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l)

def H3 : Prop := ∀ l k : ℕ, 4 ≤ l → 2 ≤ k → Even k → l%6 ≠ 5 →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 l k hl hk
  by_cases hc : l%6=5
  · by_cases ht : k=2
    · subst k; exact k_two l hc
    intro h
    have g := congrArg (fun n : ℕ => (n:ZMod 9)) h
    simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,pow_reduce l hc] at g
    exact h1 k hk ht g
  rcases Nat.even_or_odd k with he | ho
  · exact h3 l k hl (by obtain ⟨b,hb⟩ := he; omega) he hc
  · exact ne_of_gt (h2 l k hl hk ho)

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2
