import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/-
Compare the joint grid count with one empirical marginal. Taking the best
eventual lower bound for every fixed positive q recovers a common positive density without
assuming one-variable asymptotics or a value for the Dickman function.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1
open Finset Filter
open scoped Classical Topology

/-- An absolute lower mass for each fixed exponent, uniform up to T². -/
def H1 : Prop := ∀ u : ℕ, 1 ≤ u → ∃ c : ℝ, 0 < c ∧
  ∀ᶠ T : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ T →
    c*(q*T:ℕ) ≤ (((range (q*T)).filter (fun n => ∀ p : ℕ,
      p.Prime → p ∣ n+1 → p^u ≤ T)).card:ℝ)

/-- The joint frequency is bounded by the jth power of the empirical
single-site frequency, with arbitrary fixed slack inside the power.
The dilation q is fixed before T tends to infinity. -/
def H2 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ 1 ≤ u ∧
  let Smooth (T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
    ∀ᶠ X : ℕ in atTop, ∀ B ⊆ range (D*j), B.card = j →
      ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop,
        (((range X).filter fun n => ∀ b ∈ B, Smooth X (n+1+j*b)).card:ℝ) ≤
          ((((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ) + δ)^j * X

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1.H3 := by
  intro mass compare L
  obtain ⟨u,hu,up,grid⟩ := compare L
  let Smooth (T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  let C (T q : ℕ) : ℝ := ((range (q*T)).filter fun n => Smooth T (n+1)).card
  let P : Set ℝ := {c | ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop, c*(q*T:ℕ) ≤ C T q}
  obtain ⟨c,cp,hc⟩ := mass u up
  have mem : c ∈ P := by
    intro q qp
    filter_upwards [hc,eventually_ge_atTop q] with T h qt
    exact h q qp qt
  have ne : P.Nonempty := ⟨c,mem⟩
  have ub : ∀ t ∈ P, t ≤ 1 := by
    intro t ht
    change ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop, t*(q*T:ℕ) ≤ C T q at ht
    obtain ⟨T,h,tp⟩ := ((ht 1 (by decide)).and (eventually_ge_atTop 1)).exists
    have lim : C T 1 ≤ ((1*T:ℕ):ℝ) := by
      unfold C
      exact_mod_cast (card_filter_le _ _).trans_eq (card_range (1*T))
    have pos : 0 < ((1*T:ℕ):ℝ) := by exact_mod_cast (show 0 < 1*T by omega)
    exact le_of_mul_le_mul_right (h.trans (lim.trans_eq (one_mul _).symm)) pos
  have top : BddAbove P := ⟨1,ub⟩
  let d := sSup P
  have dp : 0 < d := cp.trans_le (le_csSup top mem)
  refine ⟨u,hu,d,dp,csSup_le ne ub,?_,?_⟩
  · intro D δ ep
    filter_upwards [grid D (δ/2) (by positivity)] with j gj
    filter_upwards [gj] with X gx
    intro B hb sz
    let N : ℝ := ((range X).filter fun n => ∀ a ∈ B, Smooth X (n+1+j*a)).card
    change N ≤ (d+δ)^j*X
    by_contra! fail
    have ok : d + δ/2 ∈ P := by
      intro q qp
      filter_upwards [gx B hb sz q qp,eventually_gt_atTop (0:ℕ)] with T h tp
      have pos : 0 < ((q*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos qp tp
      rw [←le_div_iff₀ pos]
      by_contra! fail'
      have upper : N ≤ (C T q / (q*T:ℕ) + δ/2)^j*X := h
      have cp' : 0 ≤ C T q := by unfold C; positivity
      exact fail.not_ge (upper.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)))
    have low : d+δ/2 ≤ d := le_csSup top ok
    linarith
  · intro q qp ε ep
    have pos : 0 < (q:ℝ) := by exact_mod_cast qp
    obtain ⟨a,ha,la⟩ := exists_lt_of_lt_csSup ne
      (show d - ε/q < sSup P from sub_lt_self d (by positivity))
    change ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop, a*(q*T:ℕ) ≤ C T q at ha
    filter_upwards [ha q qp] with T est
    have bias : (d-a)*q ≤ ε := (le_div_iff₀ pos).mp (by linarith only [la])
    have hit : (∑ n ∈ range (q*T), if ∀ i ∈ ({0} : Finset ℕ), Smooth T (n+1+i)
         then (1:ℝ) else 0) = C T q := by
      unfold C
      simp [sum_boole]
    simp only [if_true,sum_sub_distrib,sum_const,card_range,card_singleton,pow_one,
      nsmul_eq_mul]
    change -(ε*T) ≤ (∑ n ∈ range (q*T),
      if ∀ i ∈ ({0} : Finset ℕ), Smooth T (n+1+i) then (1:ℝ) else 0) -
        ((q*T : ℕ):ℝ) * d
    rw [hit]
    push_cast at est ⊢
    linarith only [est,mul_le_mul_of_nonneg_right bias (by positivity : 0 ≤ (T:ℝ))]

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1
