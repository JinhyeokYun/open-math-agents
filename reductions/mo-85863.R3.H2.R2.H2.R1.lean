import OMAReductions.R_mo_85863_R3_H2_R2

/-!
# Removing one signed Gaussian correction

Source: Wadim Zudilin, https://mathoverflow.net/questions/85863.
The formal statement is by Sudharsan Rajendiran. This continues the R3
split of bigdegenenergy and the shifted Gaussian transform of JinhyeokYun.

A single correction has both signs for positive p. H1 allows its exponent
to vary independently of the rectangle height. It removes the entire k=1
case of the parent block conjecture at t=A=d+1 and b=0. Larger b allows
extra Gaussian labels without changing the proof. Joint work of two
Codex researchers on the signed transform and the positive decomposition.
-/

namespace OMA.R_mo_85863_R3_H2_R2_H2_R1
open Finset Polynomial OMA.S_mo_85863

/-- One correction at any shift t from zero to A, with b extra labels. -/
def H1 : Prop := ∀ m A b t i : ℕ, 0 < A → t ≤ A →
    0 ≤ (∑ p ∈ range (m/2+1), X^((m-p)^2+p^2) * qbinom (A+p) p *
      qbinom (m+A+b+1) (m-2*p) * (1+X^t*(1-X^p))).coeff i

/-- Blocks still having at least two possible signed correction orders. -/
def H2 : Prop := ∀ m k d i : ℕ, 2 ≤ m → 2 ≤ k →
    0 ≤ (∑ p ∈ range (m/2+1), X^((m-p)^2+p^2) * qbinom (k+d+p) p *
      qbinom (m+2*k+d) (m-2*p) *
      ∑ a ∈ range (min p k+1), X^(a*(a+d)) * qbinom p a * qbinom k a * qPoch a).coeff i

theorem one_column (p : ℕ) : (1-X)*qbinom p 1 = 1-X^p := by
  induction p with
  | zero => simp [qbinom]
  | succ p ih =>
    rw [qbinom.eq_3 p 0,qbinom.eq_1,pow_one,pow_succ]
    linear_combination X*ih

theorem first (p d : ℕ) :
    (∑ a ∈ range (min p 1+1), X^(a*(a+d)) * qbinom p a * qbinom 1 a * qPoch a) =
    1 + X^(d+1)*(1-X^p) := by
  have h0 : qPoch 0 = 1 := by simp [qPoch]
  have h1 : qPoch 1 = 1-X := by simp [qPoch]
  cases p with
  | zero => simp [qbinom,h0]
  | succ p =>
    rw [min_eq_right (show 1 ≤ p+1 by omega)]
    have diag : qbinom 1 1 = 1 := by simp [qbinom]
    simp only [sum_range_succ,sum_range_zero,h1,h0,diag,qbinom.eq_1,
      zero_mul,pow_zero,mul_one,one_mul,zero_add]
    rw [show 1+d=d+1 by omega]
    linear_combination X^(d+1) * one_column (p+1)

theorem main : H1 → H2 → OMA.R_mo_85863_R3_H2_R2.H2 := by
  intro single higher m k d i hm hk
  by_cases h : 2 ≤ k
  · exact higher m k d i hm h
  have e : k = 1 := by omega
  subst k
  simp_rw [first]
  rw [show 1+d=d+1 by omega,show m+2*1+d=m+(d+1)+0+1 by omega]
  exact single m (d+1) 0 (d+1) i (by omega) le_rfl

end OMA.R_mo_85863_R3_H2_R2_H2_R1

