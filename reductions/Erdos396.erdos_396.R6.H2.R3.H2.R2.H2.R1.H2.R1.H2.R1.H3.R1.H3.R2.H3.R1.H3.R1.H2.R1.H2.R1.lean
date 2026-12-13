import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
Cap empirical frequencies of consecutive binary words by an exponentially
inflated product mass. Exceptional cells are allowed total excess t.
A product of linear tests on disjoint blocks converts this trimmed
one-sided comparison into all fixed centered correlations.
-/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1
open Finset Filter
open scoped Classical Topology

/-- Capping the word counts with total excess t gives uniform
control of all nonempty centered products inside a block. -/
def H1 : Prop := ∀ (X B r : ℕ) (Y : ℕ → Bool) (d t : ℝ),
  0 ≤ d → d ≤ 1 → 0 < t → t ≤ 1/2 → 1 ≤ (r:ℝ)*t^2 →
  2*((B*r:ℕ):ℝ) ≤ t*X →
  (∑ w : Fin r → Fin B → Bool, max
    ((((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
        w i j = Y (n+B*i.val+j.val)).card:ℝ) -
      (1+t^2)^r * ((X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d)) 0) ≤ t*X →
  ∀ S ⊆ range B, S.Nonempty →
    |∑ n ∈ range X, ∏ a ∈ S, ((if Y (n+a) then (1:ℝ) else 0)-d)| ≤ 6*t*X

/-- A positive word-count test with exponential slack and trimmed
mass. The total excess alone matters, with no pointwise word bound. -/
def H2 : Prop := ∀ L : ℕ, ∃ u : ℕ, L ≤ u ∧ 1 ≤ u ∧
  let Smooth (T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ T
  ∀ B : ℕ, 0 < B → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∃ r : ℕ, 1 ≤ (r:ℝ)*t^2 ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → ∀ᶠ T : ℕ in atTop,
      let d : ℝ := (((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ)
      let Y (n : ℕ) : Bool := if Smooth X (n+1) then true else false
      (∑ w : Fin r → Fin B → Bool, max
        ((((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
            w i j = Y (n+B*i.val+j.val)).card:ℝ) -
          (1+t^2)^r * ((X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d)) 0) ≤ t*X

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro cap test L
  obtain ⟨u,hu,up,h⟩ := test L
  refine ⟨u,hu,up,?_⟩
  intro Smooth m M mp
  let s := m.factorial * (M+1)
  have fp : 0 < m.factorial := Nat.factorial_pos _
  have sl : M+1 ≤ s := Nat.le_mul_of_pos_left _ fp
  have sp : 0 < s := by omega
  let B := s^4
  have bp : 0 < B := by unfold B; positivity
  let t : ℝ := 1/(6*2^B)
  have tp : 0 < t := by unfold t; positivity
  have powlb : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  have half : t ≤ 1/2 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨r,rp,law⟩ := h B bp t tp half
  refine ⟨s,by omega,dvd_mul_right _ _,?_⟩
  obtain ⟨N,hn⟩ := exists_nat_gt (2*((B*r:ℕ):ℝ)/t)
  filter_upwards [law,eventually_ge_atTop N] with X lawX hx
  have size : 2*((B*r:ℕ):ℝ) ≤ t*X := by
    rw [mul_comm t]
    exact (div_le_iff₀ tp).mp (hn.le.trans (by exact_mod_cast hx))
  intro q qp
  filter_upwards [lawX q qp,eventually_ge_atTop 1] with T lawT th
  let d := (((range (q*T)).filter fun n => Smooth T (n+1)).card:ℝ) / (q*T:ℕ)
  let Y (a : ℕ) : Bool := if Smooth X (a+1) then true else false
  have dp : 0 ≤ d := by unfold d; positivity
  have du : d ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ((q*T:ℕ):ℝ))).mpr
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
  have ub := cap X B r Y d t dp du tp half rp size lawT
  let C := (range B).powersetCard (2*s)
  let F (S : Finset ℕ) := ∑ n ∈ range X, ∏ a ∈ S,
      ((if Smooth X (n+1+a) then (1:ℝ) else 0)-d)
  change (∑ S ∈ C, (F S)^2) ≤ _
  have per (S : Finset ℕ) (hs : S ∈ C) : (F S)^2 ≤ (6*t*X)^2 := by
    obtain ⟨incl,sz⟩ := mem_powersetCard.mp hs
    have nempty : S.Nonempty := card_pos.mp (by omega)
    have uy : |F S| ≤ 6*t*X := by
      have key (n a : ℕ) : (if Y (n+a) then (1:ℝ) else 0) =
          if Smooth X (n+1+a) then 1 else 0 := by
        simp [Y,show n+a+1 = n+1+a by omega]
      have b := ub S incl nempty
      simp_rw [key] at b
      exact b
    rw [← sq_abs (F S)]
    exact pow_le_pow_left₀ (abs_nonneg _) uy _
  have cc : (C.card:ℝ) ≤ 2^B := by
    have incl : C ⊆ (range B).powerset := fun S hs =>
      mem_powerset.mpr (mem_powersetCard.mp hs).1
    have hcard := card_le_card incl
    rw [card_powerset, card_range] at hcard
    exact_mod_cast hcard
  calc
    _ ≤ ∑ _S ∈ C, (6*t*X)^2 := sum_le_sum per
    _ = (C.card:ℝ)*(6*t*X)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((2:ℝ)^B)^2*(6*t*X)^2 := by
      apply mul_le_mul_of_nonneg_right (cc.trans _) (sq_nonneg _)
      nlinarith only [powlb]
    _ = (X:ℝ)^2 := by
      rw [← mul_pow]
      congr 1
      unfold t
      field_simp
    _ ≤ (s:ℝ)^(s/m)*(X:ℝ)^2 := by
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast sp))

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1
