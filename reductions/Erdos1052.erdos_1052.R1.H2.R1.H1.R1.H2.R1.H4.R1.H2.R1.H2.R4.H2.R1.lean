import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4

-- Credit: @JinhyeokYun
/-
A simultaneous charge for order indices with arbitrarily many prime factors.

The previous restriction charges prime powers and products of two prime powers.
For h=e*p with p prime and 2e dividing p-1, the same bit cost applies to h,
without any bound on the number of primes in e. For example if m=b/2 is
squarefree and each prime dividing m is 1 modulo the product of its smaller
prime factors, every divisor of m above 1 receives this charge. With r primes
the resulting product inequality is m^(2^r-1) ≤ 2^(r*(a-i-6)).

The proof uses a polynomial coefficient bound and an adjustable cutoff.
H2 is the remaining binary-exponent bound for the restricted class.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    padicValNat 2 n % 4 = 2 → n.factorization 11 % 4 = 2 →
    ∀ F : ℕ →* ℕ, F 2 = 2 → F 11 = 11 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) →
    ∀ w : ℕ → ℕ, (∀ h ∈ (n.factorization 11 / 2).divisors.erase 1,
      w h = 1 ∨ ∃ p : ℕ, p.Prime ∧ w h = p.log2 + 1 ∧
        ((∃ i : ℕ, h = p^(i+1) ∨ ∃ q j : ℕ, q.Prime ∧ q < p ∧ h = p^(i+1)*q^(j+1)) ∨
         ∃ e : ℕ, 1 < e ∧ h = e*p ∧ 2*e ∣ p-1)) →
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
      w h = 1 ∨ ∃ p : ℕ, p.Prime ∧ w h = p.log2 + 1 ∧
        ((∃ i : ℕ, h = p^(i+1) ∨ ∃ q j : ℕ, q.Prime ∧ q < p ∧ h = p^(i+1)*q^(j+1)) ∨
         ∃ e : ℕ, 1 < e ∧ h = e*p ∧ 2*e ∣ p-1)) →
      (F (2^padicValNat 2 n + 1)).factorization 2 + 6 +
        ∑ h ∈ (n.factorization 11 / 2).divisors.erase 1, w h ≤ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule _
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule (estimate n hn hu ha hb F f2 f11 rule)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1
