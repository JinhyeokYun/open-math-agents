import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1

-- Credit: @JinhyeokYun
/-!
The cost of a divisor of half the eleven exponent.

The disjoint primitive order layers of 11^b+1 each cost at least one dyad.
For a layer whose index h has one or two distinct prime factors, the
cost is at least the bit length of the largest prime factor of h.
This uses congruences at all cutoffs in the eleven forest. In particular,
a two-prime index charges the large prime again, independently of its
prime-power indices. For r distinct primes in m = b/2, multiplication
of the one- and two-prime estimates gives m^(r+1) ≤ 2^(2*(a-i-6)),
where a is the binary exponent and i the binary forest cost.
H2 asks for a uniform bound on a subject to this simultaneous restriction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4
open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    padicValNat 2 n % 4 = 2 → n.factorization 11 % 4 = 2 →
    ∃ F : ℕ →* ℕ, F 2 = 2 ∧ F 11 = 11 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) ∧
      ∀ w : ℕ → ℕ, (∀ h ∈ (n.factorization 11 / 2).divisors.erase 1,
      w h = 1 ∨ ∃ p i : ℕ, p.Prime ∧ w h = p.log2 + 1 ∧
        (h = p^(i+1) ∨ ∃ q j : ℕ, q.Prime ∧ q < p ∧ h = p^(i+1)*q^(j+1))) →
      (F (2^padicValNat 2 n + 1)).factorization 2 + 6 +
        ∑ h ∈ (n.factorization 11 / 2).divisors.erase 1, w h ≤ padicValNat 2 n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬ 13 ∣ n →
    ∀ F : ℕ →* ℕ, F 2 = 2 → F 11 = 11 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) →
    (∀ w : ℕ → ℕ, (∀ h ∈ (n.factorization 11 / 2).divisors.erase 1,
      w h = 1 ∨ ∃ p i : ℕ, p.Prime ∧ w h = p.log2 + 1 ∧
        (h = p^(i+1) ∨ ∃ q j : ℕ, q.Prime ∧ q < p ∧ h = p^(i+1)*q^(j+1))) →
      (F (2^padicValNat 2 n + 1)).factorization 2 + 6 +
        ∑ h ∈ (n.factorization 11 / 2).divisors.erase 1, w h ≤ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu h6 hb ha ht hs h7 h13
  obtain ⟨F,f2,f11,step,cost⟩ := estimate n hn hu ha hb
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 step cost

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4
