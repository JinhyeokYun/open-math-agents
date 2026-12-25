import OMAReductions.R_mo_85863_R3

/-!
# A shifted Gaussian decomposition for Zudilin's positivity problem

The user question is due to Wadim Zudilin, https://mathoverflow.net/questions/85863.
Sudharsan Rajendiran supplied the formal statement. The parent reduction is
by bigdegenenergy. The coefficient lemmas below are from masmt555's R1
as reused in the R2 reduction by JinhyeokYun.

H1 splits the middle Gaussian by selecting d of the first n-j-r labels
and rewrites the remaining signed correction in a second form. The new
correction only needs indices through min(p,k), uniformly in the length
of the original row. This is a different split from grouping by j+r.

H2 keeps the k=1 blocks separate. For k at least two it keeps the
sum over d inside the coefficient. This matters because an individual
block can be negative. For example, at m=120, k=2 and d=698 the
coefficient at degree m*(m+2*k+d)-684 is negative. The direct
transformation in H1 is valid without a sign assumption.
-/

namespace OMA.R_mo_85863_R3_H2_R2
open Finset Polynomial OMA.S_mo_85863

/-- A Gaussian split of the original row and an exact truncation of its correction. -/
def H1 : Prop :=
    (∀ n k : ℕ, U n k k =
      ∑ d ∈ range (n+1), X^(2*k*(n-d)) * qbinom (k+d) k *
        ∑ p ∈ range ((n-d)/2+1), X^((n-d-p)^2+p^2) * qbinom (k+d+p) p *
          qbinom (n-d+2*k+d) (n-d-2*p) *
          ∑ r ∈ range (p+1), X^((p-r)*(p-r+d)) * qbinom p r * qbinom (p+k+d) r * qPoch r) ∧
    (∀ p d k : ℕ,
      (∑ r ∈ range (p+1), X^((p-r)*(p-r+d)) * qbinom p r * qbinom (p+k+d) r * qPoch r) =
      ∑ a ∈ range (min p k+1), X^(a*(a+d)) * qbinom p a * qbinom k a * qPoch a)

/-- At k=1 each shifted block is positive. Higher orders allow cancellations across d. -/
def H2 : Prop :=
    (∀ m d i : ℕ,
      0 ≤ (∑ p ∈ range (m/2+1), X^((m-p)^2+p^2) * qbinom (1+d+p) p *
        qbinom (m+2*1+d) (m-2*p) *
        ∑ a ∈ range (min p 1+1), X^(a*(a+d)) * qbinom p a * qbinom 1 a * qPoch a).coeff i) ∧
    (∀ n k i : ℕ, 3 ≤ n → 2 ≤ k →
    0 ≤ (∑ d ∈ range (n+1), X^(2*k*(n-d)) * qbinom (k+d) k *
      ∑ p ∈ range ((n-d)/2+1), X^((n-d-p)^2+p^2) * qbinom (k+d+p) p *
        qbinom (n-d+2*k+d) (n-d-2*p) *
        ∑ a ∈ range (min p k+1), X^(a*(a+d)) * qbinom p a * qbinom k a * qPoch a).coeff i)

theorem pos_zero (i : ℕ) : 0 ≤ (0 : ℤ[X]).coeff i := by simp
theorem pos_one (i : ℕ) : 0 ≤ (1 : ℤ[X]).coeff i := by
  simp [coeff_one]; split <;> positivity
theorem pos_x (n i : ℕ) : 0 ≤ (X^n : ℤ[X]).coeff i := by
  rw [coeff_X_pow]; split <;> positivity
theorem pos_add {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (i : ℕ) : 0 ≤ (p+q).coeff i := by
  rw [coeff_add]; exact add_nonneg (hp i) (hq i)
theorem pos_mul {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (i : ℕ) : 0 ≤ (p*q).coeff i := by
  rw [coeff_mul]; exact sum_nonneg fun z _ => mul_nonneg (hp _) (hq _)
theorem pos_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) (hf : ∀ j ∈ s, ∀ i, 0 ≤ (f j).coeff i)
    (i : ℕ) : 0 ≤ (∑ j ∈ s, f j).coeff i := by
  rw [finsetSum_coeff]; exact sum_nonneg fun j hj => hf j hj i
theorem pos_q (n m : ℕ) : ∀ i, 0 ≤ (qbinom n m).coeff i := by
  induction n generalizing m with
  | zero => cases m with | zero => exact pos_one | succ m => exact pos_zero
  | succ n ih => cases m with
    | zero => exact pos_one
    | succ m => exact pos_add (ih m) (pos_mul (pos_x _) (ih _))

theorem main : H1 → H2 → OMA.R_mo_85863_R3.H2 := by
  intro identities blocks n k i hn
  obtain ⟨transform,short⟩ := identities
  obtain ⟨single,higher⟩ := blocks
  rw [transform]
  simp_rw [short]
  by_cases hk : 2 ≤ k
  · exact higher n k i hn hk
  apply pos_sum
  intro d _ j
  apply pos_mul (pos_mul (pos_x _) (pos_q _ _))
  rcases show k=1 ∨ k=0 by omega with h|h
  · subst k
    exact single (n-d) d
  subst k
  apply pos_sum
  intro p _ l
  apply pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _))
  rw [show min p 0=0 by omega]
  simp only [zero_add, sum_range_one,zero_mul,pow_zero,qbinom.eq_1,one_mul]
  simpa [qPoch] using pos_one

end OMA.R_mo_85863_R3_H2_R2
