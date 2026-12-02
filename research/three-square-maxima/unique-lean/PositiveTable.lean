import Census

namespace ThreeSquareCensus.PositiveTable

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000

def expected : Finset ℕ := {3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46,
    49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169,
    190, 193, 202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793}
private def bits : ℕ := 0x10000000000000200000000000014000000000002280000000001054000000002022a00000010041050000200202a2a0100040145474002002830082c001604547455280226282b6a0651002c0727021d022e6816540267145e71480b0500096e651442171f4208280a014c20742008402d49492142192d0831140808211204011008001815200058120100310a0920104001000101000800130900011031000100000101104000100100000100000100000020000001000000000001000000100101020100110100000100010001000100110000100000100000000000110101000100100000020000010001100024100901000820110010100100010100010104110121121020100801001025134111130820035120011825032914535a21277c1c656e5a48

private theorem computed : uniqueMask .positive 29 = bits := by decide

private theorem entries : ∀ i : Fin 794,
    (¬4∣i.val ∧ bits.testBit i.val = true) ↔ i.val ∈ expected := by
  unfold bits expected
  decide

theorem bounded {n : ℕ} (bound : n≤793) :
    (¬4∣n ∧ (box .positive (n+1) n).card=1) ↔ n∈expected := by
  have w : n < 29^2 := by omega
  rw [boxes_eq .positive w, ← unique_bit, computed]
  exact entries ⟨n,by omega⟩

theorem cutoff {n : ℕ} (h : n∈expected) : n≤793 := by
  have check : ∀ i ∈ expected, i ≤ 793 := by unfold expected; decide
  exact check n h

#print axioms bounded
#print axioms cutoff

end ThreeSquareCensus.PositiveTable
