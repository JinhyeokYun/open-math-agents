import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1

/-!
The vertices are the full prime powers of n. An edge from x to y means x
divides y+1. Two disjoint paths may have arbitrary orders and arbitrary
lengths, including length zero. Their complete unitary-perfect class is
6, 60, 90 and 87360. In the parent branch only 87360 survives.

The increasing single-path precursor is desk note 1026690. The ancestor
R7.H1 concerns the number of distinct primes (Subbarao–Warren and Wall).
TheBarLab supplied the parent R7.H2.R1 and its unitary Euler product.
-/
namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ (∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1))) ↔
    n ∈ ({6,60,90,87360} : Finset ℕ)

def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 3 ∣ n ∧
    6 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 ∧
    ¬ (∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1.H2 := by
  intro classify residual
  apply (residual.insert 87360).subset
  intro n hn
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hn
  obtain ⟨perfect,count,three,lower,seed,balance⟩ := hn
  by_cases cover : ∃ u v : List ℕ, ((n.primeFactors.image (fun p => p^n.factorization p)).sort).Perm (u++v) ∧
      u.IsChain (fun x y : ℕ => x ∣ y+1) ∧ v.IsChain (fun x y : ℕ => x ∣ y+1)
  · have whole := (classify n).mp ⟨perfect,cover⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at whole
    rcases whole with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide +kernel : ¬ 5 ≤ (6:ℕ).primeFactors.card) count)
    · exact False.elim ((by decide +kernel : ¬ 5 ≤ (60:ℕ).primeFactors.card) count)
    · exact False.elim ((by decide +kernel : ¬ 5 ≤ (90:ℕ).primeFactors.card) count)
    · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨perfect,count,three,lower,seed,balance,cover⟩

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2
