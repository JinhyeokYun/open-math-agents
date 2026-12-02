import Census

namespace ThreeSquareCensus.ZeroTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000

def expected : Finset ℕ := {1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93,
    115, 133, 142, 163, 190, 235, 253, 403, 427}
private def bits : ℕ := 0x100000000020000000014000000022800000105400002022a001004105200202b2a04034547502824083d24567846216b28502032012145785628270b5118031139036804304025001903026010030911190024104101000810014004100000000800000800010010100100010001010100000100100120000901000100014101110900105021010800012911504905115d2941797d7f

private theorem computed : uniqueMask .nonnegative 21 = bits := by decide

private theorem entries : ∀ i : Fin 428,
    (¬4∣i.val ∧ bits.testBit i.val = true) ↔ i.val ∈ expected := by
  unfold bits expected
  decide

theorem bounded {n : ℕ} (bound : n≤427) :
    (¬4∣n ∧ (box .nonnegative (n+1) n).card=1) ↔ n∈expected := by
  have w : n < 21^2 := by omega
  rw [boxes_eq .nonnegative w, ← unique_bit, computed]
  exact entries ⟨n,by omega⟩

theorem cutoff {n : ℕ} (h : n∈expected) : n≤427 := by
  have check : ∀ i ∈ expected, i ≤ 427 := by unfold expected; decide
  exact check n h

#print axioms bounded
#print axioms cutoff

end ThreeSquareCensus.ZeroTable
