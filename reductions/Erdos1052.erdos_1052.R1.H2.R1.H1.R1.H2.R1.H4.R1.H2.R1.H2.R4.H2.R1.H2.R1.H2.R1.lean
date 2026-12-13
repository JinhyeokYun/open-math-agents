import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A cost for repeated prime factors of the physical half exponent m.

Each order layer h can now spend w dyads if h is divisible by p^(k+1)
and 3^w + 1 <= 20*p^k. The previous prices all remain available in
the same sum. For m=p^u the new sum grows quadratically in u, where
the previous estimate only gave linear growth. Together with the
two-prime price this gives 2(a-i-6) > (Omega(m)-1) log_3 m when m>1,
where Omega counts primes with multiplicity.

The key estimate uses signed base-eleven digits. After stripping
repeated primes from an order layer, its first nonconstant digit has
position d >= 2*p^k. Division by two forces an odd carry for the next
d places. Each such place consumes at least ten units of digit weight
plus the change in magnitude of the carry.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    padicValNat 2 n % 4 = 2 → n.factorization 11 % 4 = 2 →
    ∀ F : ℕ →* ℕ, F 2 = 2 → F 11 = 11 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) →
    ∀ w : ℕ → ℕ, (∀ h ∈ (n.factorization 11 / 2).divisors.erase 1,
      (∃ p k : ℕ, p.Prime ∧ p^(k+1) ∣ h ∧ 3^(w h)+1 ≤ 20*p^k) ∨
      w h = 1 ∨ ∃ q : ℕ, w h = q.log2 + 1 ∧
        ((q.Prime ∧
          ((∃ i : ℕ, h = q^(i+1) ∨ ∃ p j : ℕ, p.Prime ∧ p < q ∧ h = q^(i+1)*p^(j+1)) ∨
           (∃ e : ℕ, 1 < e ∧ h = e*q ∧ 2*e ∣ q-1) ∨
           (∀ p : ℕ, p.Prime → p ∣ h → q ≤ p))) ∨
         ∃ p e k : ℕ, p.Prime ∧ ¬p ∣ e ∧ h = e*p^(k+1) ∧ q = p / e.totient)) →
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
      (∃ p k : ℕ, p.Prime ∧ p^(k+1) ∣ h ∧ 3^(w h)+1 ≤ 20*p^k) ∨
      w h = 1 ∨ ∃ q : ℕ, w h = q.log2 + 1 ∧
        ((q.Prime ∧
          ((∃ i : ℕ, h = q^(i+1) ∨ ∃ p j : ℕ, p.Prime ∧ p < q ∧ h = q^(i+1)*p^(j+1)) ∨
           (∃ e : ℕ, 1 < e ∧ h = e*q ∧ 2*e ∣ q-1) ∨
           (∀ p : ℕ, p.Prime → p ∣ h → q ≤ p))) ∨
         ∃ p e k : ℕ, p.Prime ∧ ¬p ∣ e ∧ h = e*p^(k+1) ∧ q = p / e.totient)) →
      (F (2^padicValNat 2 n + 1)).factorization 2 + 6 +
        ∑ h ∈ (n.factorization 11 / 2).divisors.erase 1, w h ≤ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule _
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule (estimate n hn hu ha hb F f2 f11 rule)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1
