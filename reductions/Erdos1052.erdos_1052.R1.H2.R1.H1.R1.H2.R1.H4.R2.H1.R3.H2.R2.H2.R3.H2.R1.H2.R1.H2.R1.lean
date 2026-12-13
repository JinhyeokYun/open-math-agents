import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Compress arbitrary periodic stretches of actual unmarked unary rows.
For y+1=2^v(y) x the list v(y)::L(y) records the current jump and
a proposed period, in reverse chronological order. At an input x
with the matching rotation, this jump costs zero. A new period of
length k costs 3k regardless of the magnitudes of the k jumps and
how many times it is used. Only periods whose sum is not a multiple
of 16 participate, to keep 2^sum-1 coprime to 257. Other rows cost
one. For instance taking every list L empty charges each maximal
run of an allowed constant jump just once. The estimate holds
simultaneously for every possible choice of the lists.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
open Finset Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 →
    ∀ d : ℕ, d ∣ padicValNat 2 n / 8 → ∀ L : ℕ → List ℕ,
    let P := (n.primeFactors.erase 2).erase 257
    let S := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r q
    let I := fun y : ℕ => P.filter fun x => x ∣ y+1
    let v := fun y : ℕ => (y+1).factorization 2
    let A := fun y : ℕ => (y+1).factorization 257 = 0 ∧ (I y).card = 1 ∧
      ¬16 ∣ v y + (L y).sum
    let M := ∑ y ∈ S, if A y then
      if ∃ x ∈ I y, A x ∧ v x :: L x = L y ++ [v y] then 0
      else 3+3*(L y).length
      else 1
    8*d ≤ (M+9*n.factorization 257)*2^M

def H2 : Prop :=
  ∀ E : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → n.factorization 257 ≤ E →
    let P := (n.primeFactors.erase 2).erase 257
    let path := Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1)
    let I := fun y : ℕ => P.filter fun x => x ∣ y+1
    let v := fun y : ℕ => (y+1).factorization 2
    let b := fun y : ℕ => (y+1).factorization 257
    let u := fun y : ℕ => (y-1).factorization 2
    (∀ d : ℕ, d ∣ padicValNat 2 n / 8 →
      let S := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧ path r q
      let B := S.filter fun y => ¬(v y=1 ∧ b y=0 ∧ (I y).card=1)
      let H := B.filter fun y => 2 ≤ v y
      let T := (P.filter fun q => q ∣ 2^(8*d)+1) ∪ B.biUnion I
      let K := ∑ y ∈ B,b y
      let C := 10+4*B.card+9*K
      (1 < d →
        let J := 1 + ∑ q ∈ S,b q
        9 ≤ J ∧ J ≤ n.factorization 257 ∧ J < d ∧
        ∀ j : ℕ, 2^j ≤ 257^J → 257^J < 2^(j+1) →
          let R := (257:ℚ)^J/2^j
          ¬ ((257/256 ≤ R ∧ R ≤ (257/256)^2) ∨ ((257/256)^3 ≤ R ∧ R ≤ (257/256)^8))) ∧
      (K+1 ≤ n.factorization 257 ∧ B.card ≤ 2*(H.card+K) ∧
      (∀ N ≤ 8*d, N ≤ C + (∑ x ∈ T, if u x < N then u x else 0) +
        ∑ y ∈ H, if v y < N then v y else 0) ∧ 8*d ≤ C*2^(B.card+H.card)) ∧
      ∀ L : ℕ → List ℕ,
        let A := fun y => b y=0 ∧ (I y).card=1 ∧ ¬16 ∣ v y + (L y).sum
        let M := ∑ y ∈ S, if A y then
          if ∃ x ∈ I y, A x ∧ v x :: L x = L y ++ [v y] then 0 else 3+3*(L y).length
          else 1
        8*d ≤ (M+9*n.factorization 257)*2^M) →
    ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n / 8 →
    (∀ q ∈ P, ∀ r ∈ P, q ≠ r → ∀ c : ℕ,
      257*q*r*c = 256^l+1 → c%2^51=1 →
      ∃ z ∈ ({q,r} : Finset ℕ), ∃ y ∈ P, ∃ x : ℕ,
        path z y ∧ Odd x ∧ (∃ v : ℕ, y+1 = 2^v*x) ∧
        257 < x ∧ z ≤ 2^51*x ∧ ¬x.Prime) →
    l ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro f g E
  obtain ⟨L,hL⟩ := g E
  refine ⟨L,?_⟩
  intro n hn hs ha he hE hw hc
  exact hL n hn hs ha he hE (fun d hd => ⟨hw d hd,hc d hd,f n hn hs ha d hd⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1
