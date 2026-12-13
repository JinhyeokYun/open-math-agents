import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A simultaneous digit test on any factorization of the two physical seeds.

Each entry x can use its first k balanced base-eleven digits. In addition
an odd factor prime to 11 can use both half-neighbours, and an ordinary
prime can use its shift with one dyadic unit removed. The integer tolls
are added before comparing with the physical exponent. The unpriced
cofactor keeps its exact contribution.

For the binary seed take x₁,x₂ = 2^(2t+1) ± 2^(t+1) + 1 when a=4t+2.
Their product is 2^a+1. Separate choices of k and tolls on the two
factors give a test even for prime half exponents. Take r=1+11^b to
add these tolls to the previous bounds on the other seed. One can also
price any number of factors from both seeds together without evaluating
the terminal function when r=1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    ∀ F : ℕ →* ℕ, F 2 = 2 → F 11 = 11 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) →
    (let digits : ℕ → ℤ → ℕ := Nat.rec (motive := fun _ => ℤ → ℕ)
        (fun _ => 0) (fun _ prev x => ((x+5)%11-5).natAbs + prev ((x+5)/11))
     let test (k x c : ℕ) : Prop :=
       c = 0 ∨ 3^(c-1) < digits k x ∨
       (Odd x ∧ ¬ 11 ∣ x ∧ 3^(c-1) < 1 + 2 *
         min (digits k (((x:ℤ)-1)/2)) (digits k (((x:ℤ)+1)/2))) ∨
       (x.Prime ∧ x ≠ 2 ∧ x ≠ 11 ∧ 3^(c-1) < 3 * digits k (((x:ℤ)+1)/2))
     ∀ (s : Finset ℕ) (x k c : ℕ → ℕ) (r : ℕ),
      r * ∏ u ∈ s, x u = (2^padicValNat 2 n + 1)*(1 + 11^n.factorization 11) →
      (∀ u ∈ s, test (k u) (x u) (c u)) →
      (F r).factorization 2 + ∑ u ∈ s, c u ≤ padicValNat 2 n + 1)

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
    (let digits : ℕ → ℤ → ℕ := Nat.rec (motive := fun _ => ℤ → ℕ)
        (fun _ => 0) (fun _ prev x => ((x+5)%11-5).natAbs + prev ((x+5)/11))
     let test (k x c : ℕ) : Prop :=
       c = 0 ∨ 3^(c-1) < digits k x ∨
       (Odd x ∧ ¬ 11 ∣ x ∧ 3^(c-1) < 1 + 2 *
         min (digits k (((x:ℤ)-1)/2)) (digits k (((x:ℤ)+1)/2))) ∨
       (x.Prime ∧ x ≠ 2 ∧ x ≠ 11 ∧ 3^(c-1) < 3 * digits k (((x:ℤ)+1)/2))
     ∀ (s : Finset ℕ) (x k c : ℕ → ℕ) (r : ℕ),
      r * ∏ u ∈ s, x u = (2^padicValNat 2 n + 1)*(1 + 11^n.factorization 11) →
      (∀ u ∈ s, test (k u) (x u) (c u)) →
      (F r).factorization 2 + ∑ u ∈ s, c u ≤ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices
    (estimate n hn hu F f2 f11 rule)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
