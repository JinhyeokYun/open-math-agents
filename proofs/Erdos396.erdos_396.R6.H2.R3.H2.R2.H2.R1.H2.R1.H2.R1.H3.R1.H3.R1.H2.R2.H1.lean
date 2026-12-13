import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @JinhyeokYun
/- Separate the mixed moment of an arbitrary remainder from the individual
moments of a finite collection of small terms. No sign or independence
assumption is made on any of the off-diagonal sums. -/
namespace Variance396
open Finset
noncomputable section

def cross (X : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ s ∈ S, ∑ t ∈ S.erase s, ∑ n ∈ range X, F s n * F t n

def moment (X : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ range X, (∑ s ∈ S, F s n)^2

theorem split_diag (X : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    moment X S F = cross X S F + ∑ s ∈ S, ∑ n ∈ range X, (F s n)^2 := by
  unfold moment cross
  simp_rw [sq, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (sum_erase_add _ (fun t => ∑ n ∈ range X, F s n * F t n) hs).symm


theorem split_weights (X : ℕ) (S A : Finset ℕ) (F R W : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℝ)
    (eq : ∀ s n, F s n = R s n + ∑ a ∈ A, g a s n) :
    cross X S F ≤
      4 * moment X S (fun s n => R s n - W s n) +
      4 * moment X S W + 2 * (A.card:ℝ) * ∑ a ∈ A, moment X S (g a) := by
  have le1 : cross X S F ≤ moment X S F := by
    rw [split_diag]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have le2 : moment X S F ≤ 2 * moment X S R +
      2 * (A.card:ℝ) * ∑ a ∈ A, moment X S (g a) := by
    unfold moment
    rw [sum_comm (s := A), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    simp_rw [eq, sum_add_distrib]
    rw [sum_comm (s := S) (t := A)]
    have h : (∑ a ∈ A, ∑ s ∈ S, g a s n)^2 ≤
        (A.card:ℝ) * ∑ a ∈ A, (∑ s ∈ S, g a s n)^2 := sq_sum_le_card_mul_sum_sq
    nlinarith only [h, sq_nonneg ((∑ s ∈ S, R s n) - (∑ a ∈ A, ∑ s ∈ S, g a s n))]
  have cut : moment X S R ≤ 2 * moment X S (fun s n => R s n - W s n) +
      2 * moment X S W := by
    unfold moment
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rw [sum_sub_distrib]
    nlinarith only [sq_nonneg ((∑ s ∈ S, R s n) - 2*(∑ s ∈ S, W s n))]
  linarith only [le1,le2,cut]

end
end Variance396

open Finset
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro u q T A S b c W good f r g
  have dit (n : ℕ) : f n = r n + ∑ a ∈ A, g a n := by
    let C := A.filter fun a => ¬good (n+q*(1+a))
    have sum : (∑ a ∈ A, g a n) = (A.card:ℝ)*(1-c) - C.card := by
      have test (a : ℕ) :
          g a n = (1-c) - (if ¬good (n+q*(1+a)) then (1:ℝ) else 0) := by
        unfold g
        by_cases h : good (n+q*(1+a)) <;> simp [h]
      simp_rw [test]
      rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    rw [sum]
    have rem : r n = max ((C.card:ℝ)-1) 0 + 1 + (A.card:ℝ)*(c-1)-b := rfl
    rw [rem]
    unfold f
    by_cases h : ∀ a ∈ A, good (n+q*(1+a))
    · have hC : C = ∅ := by
        exact filter_eq_empty_iff.mpr fun a ha hn => hn (h a ha)
      rw [if_pos h,hC,card_empty,Nat.cast_zero,max_eq_right (by norm_num : (0:ℝ)-1 ≤ 0)]
      ring
    · rw [if_neg h]
      push Not at h
      obtain ⟨a,ha,bad⟩ := h
      have pos : C.Nonempty := ⟨a,mem_filter.mpr ⟨ha,bad⟩⟩
      have one : (1:ℝ) ≤ C.card := by exact_mod_cast card_pos.mpr pos
      rw [max_eq_left (sub_nonneg.mpr one)]
      ring
  exact Variance396.split_weights (q*T) S A
    (fun s n => f (n+q*s)) (fun s n => r (n+q*s))
    (fun s n => W (n+q*s)) (fun a s n => g a (n+q*s))
    (fun s n => dit (n+q*s))
