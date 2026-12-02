import Census
import OMAStatements.S_oeis_a095811
import OMAStatements.S_oeis_a095812
import OMAStatements.S_oeis_a096021

namespace ThreeSquareCensus

theorem official_zero (n : ℕ) : OMA.S_oeis_a095811.r n = (box .nonnegative (n+1) n).card := by
  apply congrArg Finset.card
  ext ⟨a,b,c⟩
  simp [box,ordered,and_assoc]

theorem official_positive (n : ℕ) : OMA.S_oeis_a095812.r n = (box .positive (n+1) n).card := by
  apply congrArg Finset.card
  ext ⟨a,b,c⟩
  simp [box,ordered,Finset.mem_Icc,Finset.mem_product,Finset.mem_range]
  omega

theorem official_distinct (n : ℕ) : OMA.S_oeis_a096021.r n = (box .distinct (n+1) n).card := by
  apply congrArg Finset.card
  ext ⟨a,b,c⟩
  simp [box,ordered,Finset.mem_Icc,Finset.mem_product,Finset.mem_range]
  omega

theorem extend {f : ℕ → ℕ} {s : Finset ℕ} {m : ℕ}
    (global : ∀ n, ¬ 4 ∣ n → f n = 1 → n ≤ m)
    (bounded : ∀ n ≤ m, (¬ 4 ∣ n ∧ f n = 1) ↔ n ∈ s) (cut : ∀ n ∈ s, n ≤ m) (n : ℕ) :
    (¬4∣n ∧ f n=1) ↔ n∈s := by
  constructor
  · intro h
    exact (bounded n (global n h.1 h.2)).mp h
  · intro h
    exact (bounded n (cut n h)).mpr h

end ThreeSquareCensus
