import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A restriction on any splitting of the seed at prime index l.
Suppose two integers have short signed binary expansions, with
arbitrary exponents and coefficients of bounded magnitude. If the
whole seed divides their product, it divides one of the two integers.
For instance, complementary proper factors cannot both have such
multiples short of a multiple of the whole seed. The estimate is
uniform over the labels and gives an explicit threshold.

The remaining path problem can therefore be restricted to seeds
obeying this test for every permitted pair of sizes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
open Finset Classical

def H1 : Prop :=
  ∀ l : ℕ, l.Prime → ∀ k B : ℕ, 2 * (8^(k+k) * ((k*k+2)*((k*k+1)*(B*B))+1)) ≤ l →
    let m := (2:ℤ)^(8*l)+1
    let short := fun x : ℤ => ∃ (c : Fin k → ℤ) (u : Fin k → ℕ),
      (∀ i, |c i| ≤ (B:ℤ)) ∧ x = ∑ i, c i * 2^(u i)
    ∀ x y : ℤ, short x → short y → m ∣ x*y → m ∣ x ∨ m ∣ y

def H2 : Prop :=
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

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro sparse bound E
  obtain ⟨K,W,h⟩ := bound E
  refine ⟨K,W,fun X => ?_⟩
  obtain ⟨L,p⟩ := h X
  exact ⟨L,fun n l hn hs ha he le hl hd lt =>
    p n l hn hs ha he le hl hd lt (sparse l hl)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
