import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2

-- Credit: @JinhyeokYun
/-!
For each nontrivial divisor d of a/8 take the entire ordinary forest
seeded by 2^(8d)+1. Its cumulative 257 valuation, including the one
seed copy, is K. Two closed intervals of the binary significand of
257^K are forbidden independent of d and the total repeat exponent.
In particular the ordinary forest must supply at least eight copies.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3
open Finset Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 →
    ∀ d : ℕ, d ∣ padicValNat 2 n / 8 → 1 < d →
    let P := (n.primeFactors.erase 2).erase 257
    let T := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r q
    let K := 1 + ∑ q ∈ T, (q+1).factorization 257
    9 ≤ K ∧ K ≤ n.factorization 257 ∧ K < d ∧
      ∀ j : ℕ, 2^j ≤ 257^K → 257^K < 2^(j+1) →
        let R := (257:ℚ)^K/2^j
        ¬ ((257/256 ≤ R ∧ R ≤ (257/256)^2) ∨ ((257/256)^3 ≤ R ∧ R ≤ (257/256)^8))

def H2 : Prop :=
  ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 8 → 1 < d →
      let P := (n.primeFactors.erase 2).erase 257
      let T := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
        Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r q
      let K := 1 + ∑ q ∈ T, (q+1).factorization 257
      9 ≤ K ∧ K ≤ n.factorization 257 ∧ K < d ∧
        ∀ j : ℕ, 2^j ≤ 257^K → 257^K < 2^(j+1) →
          let R := (257:ℚ)^K/2^j
          ¬ ((257/256 ≤ R ∧ R ≤ (257/256)^2) ∨ ((257/256)^3 ≤ R ∧ R ≤ (257/256)^8))) →
    ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 8 → p ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2.H2 := by
  intro h₁ h₂ E
  obtain ⟨L,hL⟩ := h₂ E
  refine ⟨L, ?_⟩
  intro n hn hs ha he hE
  exact hL n hn hs ha he hE (h₁ n hn hs ha)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3
