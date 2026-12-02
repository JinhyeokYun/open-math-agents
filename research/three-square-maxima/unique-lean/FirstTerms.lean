import Consequences

set_option maxRecDepth 10000

namespace ThreeSquareConsequences

open ThreeSquareCensus

private theorem greatest_iff_upper {r : ℕ → ℕ} {b : ℕ}
    (witness : ¬ 4 ∣ b ∧ r b = 1) :
    IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ r m = 1} b ↔
      ∀ n, ¬ 4 ∣ n → r n = 1 → n ≤ b :=
  ⟨fun h n hn hr => h.2 (show n ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = 1} from ⟨hn, hr⟩),
    fun h => ⟨witness, fun _ hm => h _ hm.1 hm.2⟩⟩

theorem zero_first :
    IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ OMA.S_oeis_a095811.r m = 1}
      (OMA.S_oeis_a095811.vals.getD 0 0) ↔
    ∀ n, ¬ 4 ∣ n → OMA.S_oeis_a095811.r n = 1 → n ≤ 427 := by
  apply greatest_iff_upper
  change ¬ 4 ∣ 427 ∧ OMA.S_oeis_a095811.r 427 = 1
  rw [official_zero]
  exact (ZeroTable.bounded (n := 427) (by decide)).mpr (by decide)

theorem positive_first :
    IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ OMA.S_oeis_a095812.r m = 1}
      (OMA.S_oeis_a095812.vals.getD 0 0) ↔
    ∀ n, ¬ 4 ∣ n → OMA.S_oeis_a095812.r n = 1 → n ≤ 793 := by
  apply greatest_iff_upper
  change ¬ 4 ∣ 793 ∧ OMA.S_oeis_a095812.r 793 = 1
  rw [official_positive]
  exact (PositiveTable.bounded (n := 793) (by decide)).mpr (by decide)

theorem distinct_first :
    IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ OMA.S_oeis_a096021.r m = 1}
      (OMA.S_oeis_a096021.vals.getD 0 0) ↔
    ∀ n, ¬ 4 ∣ n → OMA.S_oeis_a096021.r n = 1 → n ≤ 1507 := by
  apply greatest_iff_upper
  change ¬ 4 ∣ 1507 ∧ OMA.S_oeis_a096021.r 1507 = 1
  rw [official_distinct]
  exact (DistinctTable.bounded (n := 1507) (by decide)).mpr (by decide)

#print axioms zero_first
#print axioms positive_first
#print axioms distinct_first

end ThreeSquareConsequences

