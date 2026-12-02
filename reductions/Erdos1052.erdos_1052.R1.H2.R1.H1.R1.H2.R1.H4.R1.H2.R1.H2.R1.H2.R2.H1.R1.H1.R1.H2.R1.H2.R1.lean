import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-! A quadratic dyadic budget for the eleven roots and cumulative valuations of both descendant forests. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2
-- Credit: @JinhyeokYun
-- Each root is an ordinary prime dividing one of the two seeds. An edge follows an ordinary
-- prime divisor of a successor. Every finite selection of reached vertices must fit the two
-- exceptional valuation budgets and may consume any other prime only once. The criterion
-- involves only the candidate exponents, so it can discard pairs before constructing n.
-- For example, when 1109 divides the eleven half-exponent, 13309 is a direct root and
-- 5 divides both its successor and the binary seed.
-- The second bound charges k distinct odd Mersenne exponents to the uncharged direct
-- eleven roots and reserves the rest of the same dyadic budget for the charged roots.
-- This quadratic term still applies when the roots have unbounded depth.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    padicValNat 2 n % 4 = 2 →
    (let a := padicValNat 2 n
     let b := n.factorization 11
     let source := fun r : ℕ => r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ (r ∣ 2^a+1 ∨ r ∣ 11^b+1)
     let edge := fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
     ∀ T : Finset ℕ, (∀ t ∈ T, ∃ r : ℕ, source r ∧ Relation.ReflTransGen edge r t) →
     ∀ p : ℕ, p.Prime →
       ((2^a+1)*(11^b+1)*∏ t ∈ T,(t+1)).factorization p ≤
         (if p=2 then a+1 else if p=11 then b else 1)) ∧
    (∃ F : ℕ →* ℕ, F 2=2 ∧ F 11=11 ∧
     (∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=F (p+1)) ∧
     let Q := (11^(n.factorization 11)+1).primeFactors.erase 2
     let k := (Q.filter (fun q => ¬11 ∣ F q)).card
     k*(k+2)+(∑ q ∈ Q.filter (fun q => 11 ∣ F q),(F q).factorization 2)
       ≤ (11^(F (2^(padicValNat 2 n)+1)).factorization 11).log2)

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    padicValNat 2 n / 2 % 8 = 1 →
    (∀ k ∈ ([29, 37, 41, 43, 73, 107, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179, 181, 199, 229, 251, 269, 293, 307, 313, 337, 353, 373, 383] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (n.factorization 11 / 2).Prime →
    (∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 1000 ≤ p) →
    1000 ^ 2 ≤ n.factorization 11 / 2 →
    ((let a := padicValNat 2 n
     let b := n.factorization 11
     let source := fun r : ℕ => r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ (r ∣ 2^a+1 ∨ r ∣ 11^b+1)
     let edge := fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
     ∀ T : Finset ℕ, (∀ t ∈ T, ∃ r : ℕ, source r ∧ Relation.ReflTransGen edge r t) →
     ∀ p : ℕ, p.Prime →
       ((2^a+1)*(11^b+1)*∏ t ∈ T,(t+1)).factorization p ≤
         (if p=2 then a+1 else if p=11 then b else 1)) ∧
    (∃ F : ℕ →* ℕ, F 2=2 ∧ F 11=11 ∧
     (∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=F (p+1)) ∧
     let Q := (11^(n.factorization 11)+1).primeFactors.erase 2
     let k := (Q.filter (fun q => ¬11 ∣ F q)).card
     k*(k+2)+(∑ q ∈ Q.filter (fun q => 11 ∣ F q),(F q).factorization 2)
       ≤ (11^(F (2^(padicValNat 2 n)+1)).factorization 11).log2)) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro permit residual
  obtain ⟨B,bounded⟩ := residual
  refine ⟨B,?_⟩
  intro n hn hu hb6 hb ha h20 h28 seven no13 small prime lower cls medium comp rough large
  exact bounded n hn hu hb6 hb ha h20 h28 seven no13 small prime lower cls medium comp rough large
    (permit n hn hu ha)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
