import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1

-- Credit: @JinhyeokYun
/-!
A quantitative obstruction at every binary scale. In the forest of
ordinary prime factors seeded by 2^(8*d)+1, compress every unmarked row
of the form y=2x-1. The remaining rows form B. The set T consists of the
roots together with the ordinary inputs of B. Thus T indexes the ends
of all compressed tracks, including ones of length zero. Every cutoff N
needs a supply of smaller valuations from these ends and from the high
shifts in B. In particular the bound on d is singly exponential in the
number of high shifts when the repeat exponent is bounded.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1
open Finset Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 →
    ∀ d : ℕ, d ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    let S := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r q
    let R := P.filter fun q => q ∣ 2^(8*d)+1
    let I := fun y : ℕ => P.filter fun x => x ∣ y+1
    let v := fun y : ℕ => (y+1).factorization 2
    let b := fun y : ℕ => (y+1).factorization 257
    let u := fun y : ℕ => (y-1).factorization 2
    let B := S.filter fun y => ¬(v y=1 ∧ b y=0 ∧ (I y).card=1)
    let H := B.filter fun y => 2 ≤ v y
    let T := R ∪ B.biUnion I
    let K := ∑ y ∈ B,b y
    let C := 10+4*B.card+9*K
    K+1 ≤ n.factorization 257 ∧ B.card ≤ 2*(H.card+K) ∧
    (∀ N ≤ 8*d, N ≤ C + (∑ x ∈ T, if u x < N then u x else 0) +
      ∑ y ∈ H, if v y < N then v y else 0) ∧
    8*d ≤ C*2^(B.card+H.card)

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
    (∀ d : ℕ, d ∣ padicValNat 2 n / 8 →
      let P := (n.primeFactors.erase 2).erase 257
      let S := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
        Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r q
      let R := P.filter fun q => q ∣ 2^(8*d)+1
      let I := fun y : ℕ => P.filter fun x => x ∣ y+1
      let v := fun y : ℕ => (y+1).factorization 2
      let b := fun y : ℕ => (y+1).factorization 257
      let u := fun y : ℕ => (y-1).factorization 2
      let B := S.filter fun y => ¬(v y=1 ∧ b y=0 ∧ (I y).card=1)
      let H := B.filter fun y => 2 ≤ v y
      let T := R ∪ B.biUnion I
      let K := ∑ y ∈ B,b y
      let C := 10+4*B.card+9*K
      K+1 ≤ n.factorization 257 ∧ B.card ≤ 2*(H.card+K) ∧
      (∀ N ≤ 8*d, N ≤ C + (∑ x ∈ T, if u x < N then u x else 0) +
        ∑ y ∈ H, if v y < N then v y else 0) ∧
      8*d ≤ C*2^(B.card+H.card)) →
    ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    (∀ q ∈ P, ∀ r ∈ P, q ≠ r → ∀ c : ℕ,
      257*q*r*c = 256^l+1 → c%2^51=1 →
      ∃ z ∈ ({q,r} : Finset ℕ), ∃ y ∈ P, ∃ x : ℕ,
        Relation.ReflTransGen (fun p t : ℕ => p ∈ P ∧ t ∈ P ∧ t ∣ p+1) z y ∧
        Odd x ∧ (∃ v : ℕ, y+1 = 2^v*x) ∧ 257 < x ∧ z ≤ 2^51*x ∧ ¬x.Prime) →
    l ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1.H2 := by
  intro f g E
  obtain ⟨L,hL⟩ := g E
  refine ⟨L,?_⟩
  intro n hn hs ha he hE hw
  exact hL n hn hs ha he hE hw (f n hn hs ha)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1
