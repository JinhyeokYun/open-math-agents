import OMAStatements.S_oeis_a354420
import Mathlib

/-!
# Two recurrence tests for Scott R. Shannon's A354420

https://oeis.org/A354420, formal statement by Sudharsan Rajendiran.

H1 proves both characterizations. H2 asks for **one** recurring odd
divisor at odd entries and H3 asks for **one** recurring nonzero bit
at even entries. In both tests the next entry must simultaneously
avoid the small odd divisors and have the prescribed low bits.
The two tests refer only to consecutive terms. They do not require
the next term to be prime or a power of two.

The parity, extension and individual bit observations in @csjune's
2026-12-06 note, and @perturbedmuffin's suggestion to look at the
Yellowstone permutation, are relevant background. The two recurrence
conditions remain open.
-/

namespace OMA.R_oeis_a354420_R1
open OMA.S_oeis_a354420

def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s →
    ((∀ m : ℕ, Odd m → ∃ i, s i = m) ↔
      ∃ q : ℕ, 1 < q ∧ Odd q ∧ ∀ K : ℕ, ∃ i ≥ K, Odd (s i) ∧ q ∣ s i ∧
        s (i+1) % 2^(K+2) = 0 ∧ ∀ d ≤ K, Odd d → d.Coprime (s (i+1))) ∧
    ((∀ m : ℕ, 0 < m → 2 ∣ m → ∃ i, s i = m) ↔
      ∃ j : ℕ, 0 < j ∧ ∀ K : ℕ, ∃ i ≥ K, 2 ∣ s i ∧ (s i).testBit j = true ∧
        s (i+1) % 2^(K+2) = 1 ∧ ∀ d ≤ K, Odd d → d.Coprime (s (i+1)))

def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s →
    ∃ q : ℕ, 1 < q ∧ Odd q ∧ ∀ K : ℕ, ∃ i ≥ K, Odd (s i) ∧ q ∣ s i ∧
      s (i+1) % 2^(K+2) = 0 ∧ ∀ d ≤ K, Odd d → d.Coprime (s (i+1))

def H3 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s →
    ∃ j : ℕ, 0 < j ∧ ∀ K : ℕ, ∃ i ≥ K, 2 ∣ s i ∧ (s i).testBit j = true ∧
      s (i+1) % 2^(K+2) = 1 ∧ ∀ d ≤ K, Odd d → d.Coprime (s (i+1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354420.main := by
  intro bridge oddSeq evenSeq s hs m hm
  obtain ⟨a,b⟩ := bridge s hs
  by_cases he : 2 ∣ m
  · exact b.mpr (evenSeq s hs) m hm he
  · exact a.mpr (oddSeq s hs) m (Nat.odd_iff.mpr (by omega))

end OMA.R_oeis_a354420_R1
