import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Every cyclic translation preserves the uniform row law. Expand the positive product as a sum of squares before applying the finite square-mean inequality. -/
namespace Noise396
open Finset
open scoped Classical

set_option maxHeartbeats 900000 in
theorem expansion (A I : Finset ℕ) (f : ℕ → ℕ → ℝ) (t : ℝ) :
    (∑ n ∈ A, ∑ m ∈ A, ∏ i ∈ I, (1+t*f n i*f m i)) =
    ∑ S ∈ I.powerset, t^S.card * (∑ n ∈ A, ∏ i ∈ S, f n i)^2 := by
  have each (n m : ℕ) : (∏ i ∈ I, (1+t*f n i*f m i)) =
      ∑ S ∈ I.powerset, t^S.card * (∏ i ∈ S, f n i) * (∏ i ∈ S, f m i) := by
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add]
    simp [prod_mul_distrib]
  simp_rw [each]
  conv_lhs =>
    arg 2
    ext m
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [← mul_sum, ← sum_mul]
  ring

theorem rotate (X a : ℕ) (xp : 0 < X) (F : ℕ → ℝ) :
    (∑ n ∈ range X, F ((n+a)%X)) = ∑ n ∈ range X, F n := by
  let b := a%X
  have hb : b < X := Nat.mod_lt _ xp
  have norm (n : ℕ) : (n+a)%X = (n+b)%X := (Nat.add_mod_mod _ _ _).symm
  simp_rw [norm]
  apply sum_bij' (fun n _ => (n+b)%X) (fun k _ => (k+(X-b))%X)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ xp)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ xp)
  · intro n hn
    simp only [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hb.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp hn)]
  · intro n hn
    simp only [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hb.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp hn)]
  · exact fun _ _ => rfl

theorem average_square (X : ℕ) (A : Finset ℕ) (xp : 0 < X) (F : ℕ → ℝ) :
    (A.card:ℝ)^2*(∑ n ∈ range X, F n)^2 ≤
      (X:ℝ)*∑ n ∈ range X, (∑ a ∈ A, F ((n+a)%X))^2 := by
  have id : (∑ n ∈ range X, ∑ a ∈ A, F ((n+a)%X)) = A.card * (∑ n ∈ range X, F n) := by
    rw [sum_comm]
    simp_rw [rotate X _ xp F]
    rw [sum_const, nsmul_eq_mul]
  have h : (∑ n ∈ range X, ∑ a ∈ A, F ((n+a)%X))^2 ≤ ((range X).card:ℝ) *
       ∑ n ∈ range X, (∑ a ∈ A, F ((n+a)%X))^2 := sq_sum_le_card_mul_sum_sq
  rwa [card_range, id, mul_pow] at h

set_option maxHeartbeats 1000000 in
theorem sparse (X H : ℕ) (A : Finset ℕ) (xp : 0 < X) (f : ℕ → ℕ → ℝ) :
    (A.card:ℝ)^2 * (∑ n ∈ range X, ∑ m ∈ range X,
        ∏ j ∈ range H, (1+f n j*f m j)) ≤
    (X:ℝ) * ∑ n ∈ range X, ∑ a ∈ A, ∑ b ∈ A, ∏ j ∈ range H,
      (1+f ((n+a)%X) j*f ((n+b)%X) j) := by
  have ex (A : Finset ℕ) (g : ℕ → ℕ → ℝ) :
      (∑ i ∈ A, ∑ j ∈ A, ∏ a ∈ range H, (1+g i a*g j a)) =
        ∑ S ∈ (range H).powerset, (∑ i ∈ A, ∏ a ∈ S, g i a)^2 := by
    simpa using expansion A (range H) g 1
  rw [ex]
  have loc (n : ℕ) := ex A (fun a => f ((n+a)%X))
  simp_rw [loc]
  rw [sum_comm (s := range X),mul_sum,mul_sum]
  exact sum_le_sum fun S _ => average_square X A xp (fun n => ∏ j ∈ S, f n j)

end Noise396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := Noise396.sparse
