import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2

/-!
An exact prime power of n is a vertex. An edge x to y means x divides y+1.
The three disjoint paths can have any order and length. Their terminal
prime bases are the prime divisors of the product of their last vertices,
where an empty path contributes one. The two terminal sets have complete
classifications. This step refines the remaining no-two-path branch.
The unitary Euler identity is from TheBarLab's R7.H2.R1.
-/
namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ (∃ ps : List (List ℕ), ps.length = 3 ∧
      ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
      (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,3,5} : Finset ℕ))) ↔
    n ∈ ({60,90,87360} : Finset ℕ)) ∧
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ (∃ ps : List (List ℕ), ps.length = 3 ∧
      ((n.primeFactors.image (fun p => p ^ n.factorization p)).sort).Perm ps.flatten ∧
      (∀ q ∈ ps, q.IsChain (fun x y : ℕ => x ∣ y+1)) ∧
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,11,13} : Finset ℕ)))

def H2 : Prop :=
  {n : ℕ | (Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card ∧ 3 ∣ n ∧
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
      (ps.map (fun q : List ℕ => q.foldl (fun _ x => x) 1)).prod.primeFactors = ({2,11,13} : Finset ℕ)))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2.H2 := by
  rintro ⟨threeFive,elevenThirteen⟩ residual
  apply residual.subset
  intro n hn
  refine ⟨hn,?_⟩
  obtain ⟨perfect,count,_,_,_,_,noTwo⟩ := hn
  rintro (cover|cover)
  · have listed := (threeFive n).mp ⟨perfect,cover⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at listed
    rcases listed with rfl|rfl|rfl
    · exact (by decide +kernel : ¬ 5 ≤ (60:ℕ).primeFactors.card) count
    · exact (by decide +kernel : ¬ 5 ≤ (90:ℕ).primeFactors.card) count
    · apply noTwo
      refine ⟨[3,5],[7,13,64],?_,by decide,by decide⟩
      have form (m : ℕ) : (m.primeFactors.image (fun p => p^m.factorization p)).sort =
          (m.primeFactorsList.toFinset.image (fun p => p^m.primeFactorsList.count p)).sort := by simp
      have same : (87360:ℕ).primeFactorsList.toFinset.image
          (fun p => p ^ (87360:ℕ).primeFactorsList.count p) = ([3,5,7,13,64]:List ℕ).toFinset := by
        decide +kernel
      rw [form,same, (List.toFinset_sort (· ≤ ·) (by decide : [3,5,7,13,64].Nodup)).mpr
        (by decide : [3,5,7,13,64].Pairwise (· ≤ ·))]
      exact List.Perm.refl _
  · exact elevenThirteen n perfect cover

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1
