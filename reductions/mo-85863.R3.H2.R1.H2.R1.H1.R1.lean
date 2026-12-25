import OMAReductions.R_mo_85863_R3_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.Reverse

/-!
# A three-term recurrence for Zudilin's long-interval blocks

For Wadim Zudilin's question, https://mathoverflow.net/questions/85863,
formalized by Sudharsan Rajendiran. The original R3 split was by
bigdegenenergy. This follows the grouping of Valdemar1703 and the
long-interval criterion of treybeathard-jpg.

H1 embeds the entire family of grouped polynomials in the even columns
of one triangular array. The odd columns use Gaussian factors whose
upper indices differ by one. H2 is a comparison of entries two columns
apart in its upper half. This condition is stronger than the requested
positivity. The gap of three in the parent range allows induction using
the comparison at a gap of two. No sign assumption enters H1.
-/

namespace OMA.R_mo_85863_R3_H2_R1_H2_R1_H1_R1
open Polynomial Finset OMA.S_mo_85863

/-- The diagonal blocks admit a single recurrence after coefficient reversal. -/
def H1 : Prop := ∃ T : ℕ → ℕ → ℤ[X],
  T 0 0 = 1 ∧
  (∀ M h : ℕ, M < h → T M h = 0) ∧
  (∀ M : ℕ, T (M+1) 0 = T M 0 - X^M*(1-X)*T M 1) ∧
  (∀ M h : ℕ, h ≤ M → T (M+1) (h+1) =
    T M (h+1) + X^(M-h)*T M h - X^M*(1-X^((h+1)/2+1))*T M (h+2)) ∧
  ∀ s d : ℕ, (∑ m ∈ range (s/2+1), (X : ℤ[X])^((s-m)^2+m^2) *
    qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
    (qbinom (d+m) m * qPoch m)) =
      reflect (s*(s+2*d)) (T (s+2*d) (2*d))

/-- An upper-half comparison involving both parities and no alternating sums. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℤ[X],
  T 0 0 = 1 →
  (∀ M h : ℕ, M < h → T M h = 0) →
  (∀ M : ℕ, T (M+1) 0 = T M 0 - X^M*(1-X)*T M 1) →
  (∀ M h : ℕ, h ≤ M → T (M+1) (h+1) =
    T M (h+1) + X^(M-h)*T M h - X^M*(1-X^((h+1)/2+1))*T M (h+2)) →
  ∀ M h i : ℕ, M+2 ≤ 2*h → 0 ≤ (T M h - X^h*T M (h+2)).coeff i

theorem step_pos {a b : ℤ[X]} (n : ℕ) (ha : ∀ i, 0≤a.coeff i)
    (hb : ∀ i, 0≤b.coeff i) (i : ℕ) : 0≤(a+X^n*b).coeff i := by
  rw [coeff_add,coeff_X_pow_mul']
  apply add_nonneg (ha _)
  split_ifs
  · exact hb _
  · exact le_rfl

theorem half (T : ℕ → ℕ → ℤ[X])
    (above : ∀ M h : ℕ, M<h → T M h=0)
    (step : ∀ M h : ℕ, h≤M → T (M+1) (h+1) =
      T M (h+1)+X^(M-h)*T M h-X^M*(1-X^((h+1)/2+1))*T M (h+2))
    (comp : ∀ M h i : ℕ, M+2 ≤ 2*h → 0 ≤ (T M h - X^h*T M (h+2)).coeff i)
    (M h : ℕ) (hh : M+3 ≤ 2*h) : ∀ i, 0 ≤ (T M h).coeff i := by
  induction M generalizing h with
  | zero =>
    rw [above _ _ (by omega)]
    simp
  | succ M ih =>
    by_cases ht : M+1<h
    · rw [above _ _ ht]
      simp
    cases h with
    | zero => omega
    | succ h =>
      have f : T (M+1) (h+1) =
          T M (h+1)+X^(M-h)*(T M h-X^h*T M (h+2))+
            X^(M+(h+1)/2+1)*T M (h+2) := by
        rw [step _ _ (by omega),show M+(h+1)/2+1=M+((h+1)/2+1) by omega,pow_add]
        have e : (X:ℤ[X])^(M-h)*X^h=X^M := by
          rw [←pow_add,Nat.sub_add_cancel (by omega)]
        linear_combination T M (h+2)*e
      rw [f]
      exact step_pos _ (step_pos _ (ih _ (by omega))
        (fun i => comp M h i (by omega))) (ih _ (by omega))

theorem main : H1 → H2 → OMA.R_mo_85863_R3_H2_R1_H2_R1.H1 := by
  rintro ⟨T, initial, above, left, step, blocks⟩ compareRows N s i hs
  rw [blocks,coeff_reflect]
  exact half T above step (compareRows T initial above left step) _ _ (by omega) _

end OMA.R_mo_85863_R3_H2_R1_H2_R1_H1_R1
