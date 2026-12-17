import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1_H3_R1

open Finset

private theorem gram_row_entry (x t r D : ℕ) (hx : r * x ≤ D) :
    r * x ^ 2 + D * t ≤ (D + r * t) * x + D * (t - x) := by
  rcases le_total t x with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.mul_le_mul_right e hx, congrArg (fun z => D * z) he,
      congrArg (fun z => r * z * x) he]
  · linarith only [congrArg (fun z => D * z) (Nat.sub_add_cancel h),
      Nat.mul_le_mul_left (r * x) h]

private theorem gram_row_price (X Y a b t M : ℕ) (ht : t ≤ M)
    (h : X + 50 * (b * t) ≤ 50 * (Y + a * t)) :
    X ≤ 50 * (Y + (a - b) * M) := by
  have he : a ≤ b + (a - b) := by omega
  linarith only [h, Nat.mul_le_mul_right t he, Nat.mul_le_mul_left (a - b) ht]

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro V A u L k t M r D ht hd h
  have hl := sum_le_sum (s := A) (fun y hy => gram_row_entry (u y) t r D (hd y hy))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hl
  apply gram_row_price _ _ _ _ _ _ ht
  linarith only [hl, Nat.mul_le_mul_left D h]
