import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
If (K!)² ≤ T and K^u ≤ T, the count of positive n ≤ T having
no factor prime ≤ T^(1/u) is at most 2 T / H_K. This proof uses
only the divisor sum of the totient and divergence of the harmonic series.
-/

namespace RoughCount396
open Finset Filter
open scoped Classical Topology

private theorem totient_ratio {m d : ℕ} (hd : 0 < d) (dv : d ∣ m) :
    (m^2).totient ≤ (m^2/d).totient * d := by
  have dv2 : d ∣ m^2 := by rw [sq]; exact dvd_mul_of_dvd_left dv m
  have dd : d ∣ m^2/d := (Nat.dvd_div_iff_mul_dvd dv2).mpr (by
    rw [sq]
    exact Nat.mul_dvd_mul dv dv)
  have h := Nat.totient_gcd_mul_totient_mul (m^2/d) d
  rw [Nat.div_mul_cancel dv2, Nat.gcd_eq_right dd] at h
  apply le_of_mul_le_mul_left _ (Nat.totient_pos.mpr hd)
  rw [h, mul_comm d.totient, mul_right_comm]

private theorem harmonic_bound (k : ℕ) :
    (∑ i ∈ range k, (1 / (i+1) : ℝ)) * (k.factorial^2).totient ≤ (k.factorial^2:ℕ) := by
  let M := k.factorial^2
  have hm : 0 < M := pow_pos (Nat.factorial_pos k) _
  have baseDiv (i : ℕ) (hi : i ∈ range k) : i+1 ∣ k.factorial :=
    Nat.dvd_factorial (Nat.succ_pos _) (mem_range.mp hi)
  have hdiv (i : ℕ) (hi : i ∈ range k) : i+1 ∣ M := by
    unfold M
    rw [sq]
    exact dvd_mul_of_dvd_left (baseDiv i hi) _
  have total : ∑ d ∈ M.divisors, (M/d).totient = M := by
    rw [Nat.sum_div_divisors M Nat.totient, Nat.sum_totient]
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ range k, ((M/(i+1)).totient : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < (i:ℝ)+1), mul_comm]
      exact_mod_cast totient_ratio (Nat.succ_pos i) (baseDiv i hi)
    _ = ∑ d ∈ (range k).image Nat.succ, ((M/d).totient : ℝ) := by
      rw [sum_image (by exact Set.injOn_of_injective Nat.succ_injective)]
    _ ≤ ∑ d ∈ M.divisors, ((M/d).totient : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        exact Nat.mem_divisors.mpr ⟨hdiv i hi,hm.ne'⟩
      · intro d _ _
        positivity
    _ = _ := by exact_mod_cast total

private theorem rough_bound (k u T : ℕ) (big : k.factorial^2 ≤ T) (large : k^u ≤ T) :
    (∑ i ∈ range k, (1 / (i+1) : ℝ)) * (((Icc 1 T).filter fun n =>
      ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card : ℝ) ≤ 2*T := by
  let M := k.factorial^2
  let S := (Icc 1 T).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → T < p^u
  have hm : 0 < M := pow_pos (Nat.factorial_pos k) _
  have sub : S ⊆ (Ico 1 (1+T)).filter (fun x => M.Coprime x) := by
    intro n hn
    obtain ⟨h,cond⟩ := mem_filter.mp hn
    have lo := mem_Icc.mp h
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo.1, by omega⟩, ?_⟩
    by_contra bad
    obtain ⟨p,hp,d1,d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have pl : p ≤ k := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow d1)
    exact (cond p hp d2).not_ge ((Nat.pow_le_pow_left pl u).trans large)
  have hcard := (card_le_card sub).trans (Nat.Ico_filter_coprime_le 1 T hm.ne')
  have cast : (S.card:ℝ) ≤ (M.totient:ℝ)*(((T/M:ℕ):ℝ)+1) := by exact_mod_cast hcard
  let H : ℝ := ∑ i ∈ range k, (1 / (i+1) : ℝ)
  have hH : 0 ≤ H := by unfold H; positivity
  calc
    H * S.card ≤ H * ((M.totient:ℝ)*(((T/M:ℕ):ℝ)+1)) := mul_le_mul_of_nonneg_left cast hH
    _ = H*M.totient*(((T/M:ℕ):ℝ)+1) := (mul_assoc ..).symm
    _ ≤ (M:ℝ)*(((T/M:ℕ):ℝ)+1) :=
      mul_le_mul_of_nonneg_right (harmonic_bound k) (by positivity)
    _ ≤ 2*T := by
      have dx : (M:ℝ)*((T/M:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.mul_div_le T M
      have bx : (M:ℝ) ≤ T := by exact_mod_cast big
      linarith

theorem limit : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro u _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (2/ε))).exists
  filter_upwards [eventually_ge_atTop (k.factorial^2),eventually_ge_atTop (k^u)] with T h1 h2
  have ht : 0 < (T:ℝ) := by exact_mod_cast (pow_pos (Nat.factorial_pos k) 2).trans_le h1
  have cmp := rough_bound k u T h1 h2
  let H : ℝ := ∑ i ∈ range k, (1 / (i+1) : ℝ)
  have hh : 2 < H*ε := (div_lt_iff₀ hε).mp hk
  have hp : 0 < H := (div_pos (by norm_num) hε).trans hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity), div_lt_iff₀ ht]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← mul_assoc]
  exact cmp.trans_lt (mul_lt_mul_of_pos_right hh ht)

end RoughCount396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1.H1 := RoughCount396.limit
