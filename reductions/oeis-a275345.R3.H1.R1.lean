import OMAReductions.R_oeis_a275345_R3
import Mathlib

/-!
# Prime powers cannot collide with other signatures

Source https://oeis.org/A275345 (Mats Granvik). The registered
statement is due to @rgoldman73-dev. We use the ordered-factorization
reduction on the third branch.

H1 removes a whole class of crossing pairs. It does not assume a
lower bound on the common radius or any ordering of the divisor counts.
For instance, for r at least 50 the signatures (2r+1) and (r,r)
cross. At two slots the counts are 2r+2 and (r+1)^2. At sufficiently
many slots the former wins by degree. The prime power already has
radius above ten since (9/10)^101 < (1/10)^2.

H2 concerns only two signatures with at least two distinct primes
each, ordered by total multiplicity. It asks for spectral separation
directly. No fresh-prime extension condition is needed.
-/

namespace OMA.R_oeis_a275345_R3_H1_R1
open OMA.S_oeis_a275345 ArithmeticFunction
open scoped zeta

def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n →
    IsPrimePow m → ¬ IsPrimePow n → b m ≠ b n

def H2 : Prop := ∀ m n : ℕ, 1 < m → 1 < n →
    2 ≤ m.primeFactors.card → 2 ≤ n.primeFactors.card →
    (signature m).sum ≤ (signature n).sum → 10 < b m →
    (∃ i : ℕ, (ζ^(i+1)) m < (ζ^(i+1)) n) →
    (∃ j : ℕ, (ζ^(j+1)) n < (ζ^(j+1)) m) → b m ≠ b n

theorem main : H1 → H2 → OMA.R_oeis_a275345_R3.H1 := by
  intro pure mixed m n hm hn big np ij ji eq
  have one : b 1 = 1 := by
    have h : B 1 = 1 := by ext i j; fin_cases i; fin_cases j; norm_num [B, Matrix.one_apply]
    simp [b,h,spectrum.spectralRadius_one]
  have big' : 10 < b n := eq ▸ big
  have mm : 1 < m := by
    by_contra! h
    rw [show m=1 by omega, one] at big
    norm_num at big
  have nn : 1 < n := by
    by_contra! h
    rw [show n=1 by omega, one] at big'
    norm_num at big'
  by_cases pm : IsPrimePow m
  · exact (pure m n hm hn pm (fun pn => np ⟨pm,pn⟩) eq).elim
  by_cases pn : IsPrimePow n
  · exact (pure n m hn hm pn pm eq.symm).elim
  have cm := Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le mm).mp pm)
  have cn := Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le nn).mp pn)
  rcases le_total (signature m).sum (signature n).sum with h|h
  · exact (mixed m n mm nn cm cn h big ij ji eq).elim
  · exact (mixed n m nn mm cn cm h big' ji ij eq.symm).elim

end OMA.R_oeis_a275345_R3_H1_R1
