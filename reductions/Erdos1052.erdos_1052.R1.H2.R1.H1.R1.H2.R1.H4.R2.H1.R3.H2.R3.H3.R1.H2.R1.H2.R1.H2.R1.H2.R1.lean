import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A restriction on the seven shifted numbers from the nearby split
argument of @ryouiki. Starting with F = (2^(8*l)+1)/257, the i-th
candidate is r = 1+(F-1)/2^i. The shifts are 129, 193, 225, 241,
249, 253 and 255. For each, a product of two short signed binary
sums cannot split divisibility by r. This also applies to the
descents starting at l-2 and l-4, without a primality condition.
H2 retains the previous unshifted test and the path question.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Classical

def H1 : Prop :=
  ∀ l i k B g : ℕ, 0 < l → 1 ≤ i → i ≤ 7 →
    let t := 8*l-i
    let a : ℕ := 257-2^(8-i)
    0 < g → 2*(8^(k+k)*g) ≤ t → (k*k+2)*((k*k+1)*((257*B)^2*a)*a) < 2^g →
    let S := fun x : ℤ => ∃ (c : Fin k → ℤ) (u : Fin k → ℕ),
      (∀ j, |c j| ≤ (B:ℤ)) ∧ (∀ j, u j < t) ∧ x = ∑ j, c j * 2^(u j)
    ∀ r x y : ℤ, 257*r = 2^t+(a:ℕ) → S x → S y → r ∣ x*y → r ∣ x ∨ r ∣ y

def H2 : Prop :=
  (∀ l i k B g : ℕ, 0 < l → 1 ≤ i → i ≤ 7 →
    let t := 8*l-i
    let a : ℕ := 257-2^(8-i)
    0 < g → 2*(8^(k+k)*g) ≤ t → (k*k+2)*((k*k+1)*((257*B)^2*a)*a) < 2^g →
    let S := fun x : ℤ => ∃ (c : Fin k → ℤ) (u : Fin k → ℕ),
      (∀ j, |c j| ≤ (B:ℤ)) ∧ (∀ j, u j < t) ∧ x = ∑ j, c j * 2^(u j)
    ∀ r x y : ℤ, 257*r = 2^t+(a:ℕ) → S x → S y → r ∣ x*y → r ∣ x ∨ r ∣ y) →
  ∀ E : ℕ, ∃ K W : ℕ, ∀ X : ℕ, ∃ L : ℕ, ∀ n l : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → l.Prime → l ∣ padicValNat 2 n / 8 → L < l →
    (∀ k B : ℕ, 2 * (8^(k+k) * ((k*k+2)*((k*k+1)*(B*B))+1)) ≤ l →
    let m := (2:ℤ)^(8*l)+1
    let short := fun x : ℤ => ∃ (c : Fin k → ℤ) (u : Fin k → ℕ),
      (∀ i, |c i| ≤ (B:ℤ)) ∧ x = ∑ i, c i * 2^(u i)
    ∀ x y : ℤ, short x → short y → m ∣ x*y → m ∣ x ∨ m ∣ y) →
    let P := (n.primeFactors.erase 2).erase 257
    let F := (2^(8*l)+1)/257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
    let U := T.filter fun q => q ≤ X ∧ ∃ v : ℕ, 5 ≤ v ∧
      (q+1 = 2^v ∨ ∃ p ∈ T, q+1 = 2^v*p ∧ (p+1).factorization 2 < v)
    let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
    let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
      (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
    ∃ J ⊆ T, (∀ M Y : ℕ, let Q := J.filter fun q => M < q ∧ q ≤ Y
      Q = ∅ ∨ ∃ (N : ℕ) (p v : ℕ → ℕ), Q = (range (N+1)).image p ∧ StrictMono p ∧
        ∀ i < N, p (i+1)+1 = 2^(v i)*p i ∧ 1 ≤ v i) ∧
    ∃ (c : ℕ → Fin K) (f : Fin K → Fin K) (A B : Fin K → ℕ),
    let R := U \ J
    ((R.filter fun q => ¬ ∃ p ∈ R, p < q ∧ c q = f (c p) ∧
      q + B (c p) = 2^(A (c p))*p ∧ 2^(A (c p)) ≤ q) ∩ G).card ≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro shift bound
  exact bound shift

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
