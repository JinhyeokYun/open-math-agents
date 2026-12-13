import OMAStatements.S_mo_270661
import Mathlib

-- Credit: @JinhyeokYun

/-!
Work inside the four-shift set at exponent 2/3. A Pell orbit supplies points
in every multiplicative window. For the two disjoint pairs of shifts,
separate their marginal counts from a signed correlation at the critical scale.
-/

namespace OMA.R_mo_270661_R2
open Finset
open OMA.S_mo_270661 (sfp)

/-- Uniform supply of simultaneous 2/3 bounds. -/
def H1 : Prop :=
  ∀ X : ℕ, 0 < X → ∃ n : ℕ, X^12 ≤ n ∧ n ≤ 2^25*X^12 ∧
    ∀ i : ℕ, i < 4 → sfp (n+i)^3 ≤ 206^3*n^2

/-- A lower bound of order X⁻² for the mean of the two pair frequencies.
The two pairs may succeed at different integers. -/
def H2 : Prop :=
  ∃ Y : ℕ, ∀ X : ℕ, Y < X →
    let S := (Icc (X^12) (2^25*X^12)).filter fun n =>
      ∀ i : Fin 4, sfp (n+i.val)^3 ≤ 206^3*n^2
    let f := fun (n j : ℕ) =>
      if sfp (n+j) < X^6 ∧ sfp (n+(j+1)) < X^6 then
        2^26*(X:ℤ)^2-1 else (-1:ℤ)
    0 ≤ ∑ n ∈ S, (f n 0 + f n 2)

/-- One-sided bound on the mixed moment along an unbounded sequence of scales. -/
def H3 : Prop :=
  ∀ Y : ℕ, ∃ X : ℕ, Y < X ∧
    let S := (Icc (X^12) (2^25*X^12)).filter fun n =>
      ∀ i : Fin 4, sfp (n+i.val)^3 ≤ 206^3*n^2
    let f := fun (n j : ℕ) =>
      if sfp (n+j) < X^6 ∧ sfp (n+(j+1)) < X^6 then
        2^26*(X:ℤ)^2-1 else (-1:ℤ)
    0 ≤ (S.card:ℤ) + 2 * ∑ n ∈ S, f n 0 * f n 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_270661.main := by
  intro one two three N
  obtain ⟨Y,hY⟩ := two
  obtain ⟨X,g,hcorr⟩ := three (max Y N)
  have hX : N < X := lt_of_le_of_lt (le_max_right _ _) g
  have hpair := hY X (lt_of_le_of_lt (le_max_left _ _) g)
  let S := (Icc (X^12) (2^25*X^12)).filter fun n =>
    ∀ i : Fin 4, sfp (n+i.val)^3 ≤ 206^3*n^2
  let f := fun (n j : ℕ) =>
    if sfp (n+j) < X^6 ∧ sfp (n+(j+1)) < X^6 then
      2^26*(X:ℤ)^2-1 else (-1:ℤ)
  change 0 ≤ ∑ n ∈ S, (f n 0 + f n 2) at hpair
  change 0 ≤ (S.card:ℤ) + 2 * ∑ n ∈ S, f n 0 * f n 2 at hcorr
  obtain ⟨m,hm,ht,hs⟩ := one X (by omega)
  have hm' : m ∈ S := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hm,ht⟩,fun i => hs i.val i.isLt⟩
  have hpos : 0 < (S.card:ℤ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨m,hm'⟩)
  by_contra h
  have vanish : ∀ n ∈ S, f n 0*f n 2 + (f n 0 + f n 2) = -1 := by
    intro n hn
    by_cases h0 : sfp (n+0) < X^6 ∧ sfp (n+(0+1)) < X^6
    · by_cases h2 : sfp (n+2) < X^6 ∧ sfp (n+(2+1)) < X^6
      · exfalso
        have lo := (mem_Icc.mp (mem_filter.mp hn).1).1
        have ll : (X^6)^2 ≤ n := by rw [← pow_mul]; exact lo
        apply h
        refine ⟨n,lt_of_lt_of_le hX (le_trans (Nat.le_pow (by decide : 0 < 12)) lo),?_⟩
        intro i hi
        have hi' : sfp (n+i) < X^6 := by
          interval_cases i
          · exact h0.1
          · exact h0.2
          · exact h2.1
          · exact h2.2
        exact lt_of_lt_of_le (Nat.pow_lt_pow_left hi' (by decide)) ll
      · unfold f
        rw [if_neg h2]
        ring
    · unfold f
      rw [if_neg h0]
      ring
  have z := sum_congr (rfl : S = S) vanish
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at z
  linarith

end OMA.R_mo_270661_R2
