import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1

/-! Among three paths of exact prime powers with x dividing the next vertex plus one,
the set of terminal prime bases cannot equal 2, 5, 17. Remove this entire family
from the outstanding finiteness statement. -/
namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ (∃ ps : List (List ℕ), ps.length = 3 ∧
    ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
    (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
    (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,5,17} : Finset ℕ))

def H2 : Prop :=
  {n : ℕ | ((Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 3 ∣ n ∧
    6 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ¬ (∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1))) ∧
    ¬ ((∃ ps : List (List ℕ), ps.length = 3 ∧
      ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
      (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,3,5} : Finset ℕ)) ∨ (∃ ps : List (List ℕ), ps.length = 3 ∧
      ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
      (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,11,13} : Finset ℕ)))) ∧ ¬ (∃ ps : List (List ℕ), ps.length = 3 ∧
    ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
    (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
    (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,5,17} : Finset ℕ))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1.H2 := by
  intro excluded residual
  apply residual.subset
  intro n hn
  exact ⟨hn, excluded n hn.1.1⟩

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1
