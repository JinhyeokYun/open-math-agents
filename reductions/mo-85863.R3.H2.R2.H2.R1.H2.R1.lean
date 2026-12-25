import OMAReductions.R_mo_85863_R3_H2_R2_H2_R1

/-!
# Two corrections via linked transfers between Gaussian rectangles

For Wadim Zudilin's question, https://mathoverflow.net/questions/85863,
formalized by Sudharsan Rajendiran. This continues the R3 reduction of
bigdegenenergy and JinhyeokYun's shifted transform and single correction.

The first hypothesis covers the complete k=2 sum, including n below 3.
Here the sum over d is essential. Some individual signed blocks have
negative coefficients even after multiplication by their Gaussian weight.
The second hypothesis is the remaining weighted problem for k at least 3.
-/

namespace OMA.R_mo_85863_R3_H2_R2_H2_R1_H2_R1
open Finset Polynomial OMA.S_mo_85863

/-- Positivity with both corrections for every n. -/
def H1 : Prop := ∀ n i : ℕ,
    0 ≤ (∑ d ∈ range (n+1), X^(2*2*(n-d)) * qbinom (2+d) 2 *
      ∑ p ∈ range ((n-d)/2+1), X^((n-d-p)^2+p^2) * qbinom (2+d+p) p *
        qbinom (n-d+2*2+d) (n-d-2*p) *
        ∑ a ∈ range (min p 2+1), X^(a*(a+d)) * qbinom p a * qbinom 2 a * qPoch a).coeff i

/-- The remaining weighted problem. -/
def H2 : Prop := ∀ n k i : ℕ, 3 ≤ n → 3 ≤ k →
    0 ≤ (∑ d ∈ range (n+1), X^(2*k*(n-d)) * qbinom (k+d) k *
      ∑ p ∈ range ((n-d)/2+1), X^((n-d-p)^2+p^2) * qbinom (k+d+p) p *
        qbinom (n-d+2*k+d) (n-d-2*p) *
        ∑ a ∈ range (min p k+1), X^(a*(a+d)) * qbinom p a * qbinom k a * qPoch a).coeff i

theorem main : H1 → H2 → OMA.R_mo_85863_R3_H2_R2_H2_R1.H2 := by
  intro two higher n k i hn hk
  by_cases he : k=2
  · subst k
    exact two n i
  · exact higher n k i hn (by omega)

end OMA.R_mo_85863_R3_H2_R2_H2_R1_H2_R1
