import OfficialCounts
import ZeroTable
import PositiveTable
import DistinctTable
import OMAStatements.S_oeis_a094739
import OMAStatements.S_oeis_a094740
import OMAStatements.S_oeis_a096017
import OMAStatements.S_oeis_a287164

open ThreeSquareCensus

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace ThreeSquareConsequences

theorem zero_finite (upper : ∀ n, ¬4∣n → OMA.S_oeis_a095811.r n=1 → n≤427) (n : ℕ) :
    (¬4∣n ∧ OMA.S_oeis_a095811.r n=1) ↔ n∈ZeroTable.expected := by
  apply ThreeSquareCensus.extend upper _ (fun _ h => ZeroTable.cutoff h)
  intro m hm
  simpa only [official_zero] using ZeroTable.bounded hm

theorem positive_finite (upper : ∀ n, ¬4∣n → OMA.S_oeis_a095812.r n=1 → n≤793) (n : ℕ) :
    (¬4∣n ∧ OMA.S_oeis_a095812.r n=1) ↔ n∈PositiveTable.expected := by
  apply ThreeSquareCensus.extend upper _ (fun _ h => PositiveTable.cutoff h)
  intro m hm
  simpa only [official_positive] using PositiveTable.bounded hm

theorem distinct_finite (upper : ∀ n, ¬4∣n → OMA.S_oeis_a096021.r n=1 → n≤1507) (n : ℕ) :
    (¬4∣n ∧ OMA.S_oeis_a096021.r n=1) ↔ n∈DistinctTable.expected := by
  apply ThreeSquareCensus.extend upper _ (fun _ h => DistinctTable.cutoff h)
  intro m hm
  simpa only [official_distinct] using DistinctTable.bounded hm

end ThreeSquareConsequences

open ThreeSquareConsequences

namespace OMA.S_oeis_a094739

theorem from_upper_bound (upper : ∀ n, ¬4∣n → OMA.S_oeis_a095811.r n=1 → n≤427) :
    ∀ m : ℕ, (0 < m ∧ ¬ 4 ∣ m ∧ reps m = 1) ↔ m ∈ known := by
  intro m
  change (0 < m ∧ ¬4∣m ∧ OMA.S_oeis_a095811.r m=1) ↔ m∈ZeroTable.expected
  constructor
  · intro h
    exact (zero_finite upper m).mp h.2
  · intro h
    obtain ⟨d,r⟩ := (zero_finite upper m).mpr h
    have ne : m ≠ 0 := fun eq => d (by simp [eq])
    exact ⟨Nat.pos_of_ne_zero ne, d, r⟩

#print axioms from_upper_bound

end OMA.S_oeis_a094739

namespace OMA.S_oeis_a094740

theorem from_upper_bound (upper : ∀ n, ¬4∣n → OMA.S_oeis_a095812.r n=1 → n≤793) :
    terms = {3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46,
    49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169,
    190, 193, 202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793} := by
  ext m
  change (¬4∣m ∧ OMA.S_oeis_a095812.r m=1) ↔ _
  rw [positive_finite upper]
  simp only [PositiveTable.expected,Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]

#print axioms from_upper_bound

end OMA.S_oeis_a094740

namespace OMA.S_oeis_a096017

theorem from_upper_bound (upper : ∀ n, ¬4∣n → OMA.S_oeis_a096021.r n=1 → n≤1507) :
    terms = {14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} := by
  ext m
  change (¬4∣m ∧ OMA.S_oeis_a096021.r m=1) ↔ _
  rw [distinct_finite upper]
  simp only [DistinctTable.expected,Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]

#print axioms from_upper_bound

end OMA.S_oeis_a096017

namespace OMA.S_oeis_a287164

theorem from_upper_bound (upper : ∀ n, ¬4∣n → OMA.S_oeis_a095811.r n=1 → n≤427) :
    {p : ℕ | p.Prime ∧ (threeSquareReps p).card = 1} =
      {2, 3, 5, 11, 13, 19, 37, 43, 67, 163} := by
  have list : ZeroTable.expected.filter Nat.Prime = ({2, 3, 5, 11, 13, 19, 37, 43, 67, 163} : Finset ℕ) := by
    unfold ZeroTable.expected
    decide
  ext p
  change (p.Prime ∧ OMA.S_oeis_a095811.r p=1) ↔ _
  have notfour (hp : p.Prime) : ¬4∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with wrong|four
    · omega
    · rw [← four] at hp
      exact (by decide : ¬Nat.Prime 4) hp
  have pre : (p.Prime ∧ OMA.S_oeis_a095811.r p=1) ↔ p ∈ ZeroTable.expected.filter Nat.Prime := by
    rw [Finset.mem_filter,← zero_finite upper p]
    exact ⟨fun ⟨hp,hr⟩ => ⟨⟨notfour hp,hr⟩,hp⟩,fun ⟨⟨_,hr⟩,hp⟩ => ⟨hp,hr⟩⟩
  rw [pre,list]
  simp only [Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]

#print axioms from_upper_bound

end OMA.S_oeis_a287164
