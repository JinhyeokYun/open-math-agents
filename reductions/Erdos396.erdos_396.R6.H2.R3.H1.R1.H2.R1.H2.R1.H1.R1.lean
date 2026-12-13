import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-! Replace the adjacent discrepancy on a sparse progression by a
one-sided spacing criterion on the whole interval. It only requires
a finite selection of translates for each precision. The translates
may vary with the cutoff. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H1_R1
open Finset Filter
open scoped Classical Topology

/-- A finite estimate for an arbitrary bounded sequence. -/
def H1 : Prop := ∀ (g : ℕ → ℝ) (q a T R K : ℕ) (S : Finset ℕ),
    (∀ n, |g n| ≤ 1) → 0 < q → a + 1 ≤ T → 0 < K →
    S.card = K → S ⊆ range R →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ n ∈ range (2*q*T), g (n+q*i) * g (n+q*j)) ≤ (T:ℝ) / K) →
    let D := ∑ t ∈ range T, g (q*(t+1)-1-a)
    ((K:ℝ) * D)^2 ≤ 2 * ((2:ℝ)*q+1) * K * T^2 + 8 * (K * ((a:ℝ)+R))^2

/-- Arbitrarily large, bounded sets of translates with small pair
upper bounds for the *changes* of an ordinary smooth-run indicator.
No marginal density, limiting value of a correlation or distribution
on residue classes occurs in this condition. -/
def H2 : Prop := ∀ q m u K : ℕ, 0 < q → 0 < u → 0 < K →
    ∃ R : ℕ, ∀ᶠ T : ℕ in atTop,
      let f := fun n : ℕ => if ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n-i → p^u ≤ T
        then (1:ℝ) else 0
      let g := fun n : ℕ => f (n-1) - f n
      ∃ S : Finset ℕ, S.card = K ∧ S ⊆ range R ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          (∑ n ∈ range (2*q*T), g (n+q*i) * g (n+q*j)) ≤ (T:ℝ) / K

private lemma small_of_square {D K T b c ε : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hε : 0 < ε) (hb : 2*b < K*ε^2) (hc : 2*c < T^2*ε^2)
    (h : (K*D)^2 ≤ b*K*T^2 + K^2*c) : |D/T| < ε := by
  have e : (D/T)^2 < ε^2 := by
    rw [div_pow,div_lt_iff₀ (show 0 < T^2 by positivity)]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ K^2)
    have b' := mul_lt_mul_of_pos_right hb (show 0 < K*T^2 by positivity)
    have c' := mul_lt_mul_of_pos_right hc (show 0 < K^2 by positivity)
    linarith only [b',c',h]
  by_contra! hh
  exact e.not_ge (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le hh 2)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro estimate spaced q m u hq hu
  let P := fun (a T : ℕ) =>
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T
  change ∀ a : ℕ, Tendsto (fun T => P (a+1) T - P a T) atTop (𝓝 0)
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := 2 * ((2:ℝ)*q+1)
  obtain ⟨K, hk⟩ := exists_nat_gt (2*b/ε^2)
  have kp : 0 < (K:ℝ) := lt_trans (by unfold b; positivity) hk
  have kpos : 0 < K := by exact_mod_cast kp
  have hb := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hk
  obtain ⟨R, hR⟩ := spaced q m u K hq hu kpos
  let c := 8 * ((a:ℝ)+R)^2
  have grow : Tendsto (fun T : ℕ => (T:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hR, eventually_ge_atTop (a+1),
    grow.eventually (eventually_gt_atTop (2*c/ε^2))] with T hS ha ht
  let f := fun n : ℕ => if ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n-i → p^u ≤ T
    then (1:ℝ) else 0
  let g := fun n : ℕ => f (n-1) - f n
  let D := ∑ t ∈ range T, g (q*(t+1)-1-a)
  have bound (n : ℕ) : |g n| ≤ 1 := by
    unfold g f
    split_ifs <;> norm_num
  obtain ⟨S,card,sub,pair⟩ := hS
  have hs := estimate g q a T R K S bound hq ha kpos card sub pair
  have tp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : 2*c < (T:ℝ)^2*ε^2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp ht
  have sm : |D/T| < ε := by
    refine small_of_square kp tp hε hb hc ?_
    unfold b c
    convert hs using 1
    ring
  have eq (j : ℕ) : P j T = (∑ t ∈ range T, f (q*(t+1)-1-j)) / T := by
    unfold P f
    rw [←sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [Real.dist_eq,sub_zero,eq,eq,←sub_div,←sum_sub_distrib]
  simpa only [D,g,Nat.sub_sub,Nat.add_assoc] using sm

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H1_R1
