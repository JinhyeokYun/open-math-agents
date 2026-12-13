import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
The one-variable large-prime density reduces to a reciprocal sum
over squarefree products in the truncated prime simplex. The floor
errors are controlled by counting integers having no small prime
factor. The second hypothesis has no divisibility counts.
-/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1
open Finset Filter
open scoped Classical Topology

/-- Integers avoiding all primes through an increasing power cutoff
have zero density. Squarefreeness is unnecessary. -/
def H1 : Prop := ∀ u : ℕ, 0 < u →
  Tendsto (fun T : ℕ => (((Icc 1 T).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card : ℝ) / T) atTop (𝓝 0)

/-- Convergence of the reciprocal prime-product sum after the cutoff
on the product. The empty product contributes one. -/
def H2 : Prop := ∀ u : ℕ, 0 < u → ∃ b : ℝ,
  Tendsto (fun T : ℕ =>
    let P := (range (T+1)).filter fun p => p.Prime ∧ T < p^u
    ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ≤ T),
      (-1:ℝ)^S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) atTop (𝓝 b)

lemma factor_row {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ n then (-1:ℝ)^S.card else 0) =
      if ∃ p ∈ P, p ∣ n then 0 else 1 := by
  let f (p : ℕ) : ℝ := if p ∣ n then -1 else 0
  calc
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, f p := by
      refine sum_congr rfl fun S hS => ?_
      have sub := mem_powerset.mp hS
      by_cases h : (∏ p ∈ S, p) ∣ n
      · rw [if_pos h, ← prod_const]
        exact prod_congr rfl fun p hp => (if_pos ((dvd_prod_of_mem (fun t : ℕ => t) hp).trans h)).symm
      · rw [if_neg h]
        have hx : ¬ ∀ p ∈ S, p ∣ n :=
          fun hh => h (prod_primes_dvd n (fun p hp => (hP p (sub hp)).prime) hh)
        push Not at hx
        obtain ⟨p,hp,nd⟩ := hx
        exact (prod_eq_zero hp (show f p = 0 from if_neg nd)).symm
    _ = ∏ p ∈ P, (1+f p) := (prod_one_add P).symm
    _ = _ := by
      split
      · rename_i h
        obtain ⟨p,hp,d⟩ := h
        exact prod_eq_zero hp (by simp [f,d])
      · rename_i h
        apply prod_eq_one
        intro p hp
        simp [f,show ¬ p ∣ n from fun d => h ⟨p,hp,d⟩]

lemma exact_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : ℕ) :
    (∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ≤ T),
      (-1:ℝ)^S.card * ((T / (∏ p ∈ S, p) : ℕ) : ℝ)) =
      (T:ℝ) - ((range T).filter (fun t => ∃ p ∈ P, p ∣ t+1)).card := by
  calc
    _ = ∑ S ∈ P.powerset, ∑ t ∈ range T,
        if (∏ p ∈ S, p) ∣ t+1 then (-1:ℝ)^S.card else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples, mul_comm]
      split
      · rfl
      · rename_i h
        rw [Nat.div_eq_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [factor_row hP]
      rw [show (T:ℝ) = ∑ _t ∈ range T, (1:ℝ) by simp,
          show (((range T).filter (fun t => ∃ p ∈ P, p ∣ t+1)).card : ℝ) =
          ∑ t ∈ range T, if ∃ p ∈ P, p ∣ t+1 then (1:ℝ) else 0 by
            rw [← sum_filter]; simp, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      split <;> simp

lemma floor_err {d T : ℕ} (hd : 0 < d) (hT : 0 < T) (j : ℕ) :
    |(-1:ℝ)^j/d - ((-1:ℝ)^j * ((T/d:ℕ):ℝ))/T| ≤ 1/(T:ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have l : (d:ℝ) * ((T/d:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.mul_div_le T d
  have r : (T:ℝ) < (d:ℝ) * ((T/d:ℕ):ℝ) + d := by
    have hx := Nat.mod_add_div T d
    have hmod := Nat.mod_lt T hd
    exact_mod_cast (show T < d * (T/d) + d by omega)
  rw [mul_div_assoc, ← mul_one_div ((-1:ℝ)^j), ← mul_sub, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
  rw [abs_le]
  constructor <;> field_simp <;> linarith

lemma support_bound {P : Finset ℕ} {u T : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ T < p^u) :
    (P.powerset.filter (fun S => (∏ p ∈ S, p) ≤ T)).card ≤
      ((Icc 1 T).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card := by
  apply card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
  · intro S hS
    obtain ⟨s,h⟩ := mem_filter.mp hS
    have pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (hP p (mem_powerset.mp s hp)).1
    have pos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (pr p hp).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,h⟩,fun p hp hd => ?_⟩
    have hs := Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩
    rw [Nat.primeFactors_prod pr] at hs
    exact (hP p (mem_powerset.mp s hs)).2
  · intro S hS R hR h
    have pf (Z : Finset ℕ) (hz : Z ∈ P.powerset.filter (fun Z => (∏ p ∈ Z,p) ≤ T)) :
        (∏ p ∈ Z,p).primeFactors = Z :=
      Nat.primeFactors_prod (fun p hp =>
        (hP p (mem_powerset.mp (mem_filter.mp hz).1 hp)).1)
    exact (pf S hS).symm.trans ((congrArg Nat.primeFactors h).trans (pf R hR))

lemma compare (u T : ℕ) (hT : 0 < T) :
    let P := (range (T+1)).filter fun p => p.Prime ∧ T < p^u
    let D := P.powerset.filter (fun S => (∏ p ∈ S,p) ≤ T)
    let bad := (range T).filter fun t => ∃ p : ℕ, p.Prime ∧ p ∣ t+1 ∧ T < p^u
    |(∑ S ∈ D, (-1:ℝ)^S.card / ((∏ p ∈ S,p : ℕ):ℝ)) -
      (1 - (bad.card : ℝ) / T)| ≤
       (((Icc 1 T).filter fun n =>
          ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card : ℝ)/T := by
  intro P D bad
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ T < p^u := (mem_filter.mp hp).2
  have hb : bad = (range T).filter (fun t => ∃ p ∈ P, p ∣ t+1) := by
    ext t
    simp only [bad,P,mem_filter,mem_range]
    constructor
    · rintro ⟨ht,p,hp,d,l⟩
      have h := Nat.le_of_dvd (Nat.succ_pos _) d
      exact ⟨ht,p,⟨by omega,hp,l⟩,d⟩
    · rintro ⟨ht,p,⟨_,hp,l⟩,d⟩
      exact ⟨ht,p,hp,d,l⟩
  have hq : 1 - (bad.card : ℝ)/T =
      ∑ S ∈ D, ((-1:ℝ)^S.card * ((T / (∏ p ∈ S,p) : ℕ):ℝ))/T := by
    rw [hb,← sum_div,exact_sum (fun p hp => (hP p hp).1), sub_div,
      div_self (by exact_mod_cast hT.ne' : (T:ℝ) ≠ 0)]
  rw [hq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ D, (1:ℝ)/T := by
      apply sum_le_sum
      intro S hS
      have pos : 0 < ∏ p ∈ S, p :=
        prod_pos fun p hp => (hP p (mem_powerset.mp (mem_filter.mp hS).1 hp)).1.pos
      exact floor_err pos hT _
    _ = (D.card:ℝ)/T := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast support_bound hP) (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro rough reciprocal u hu
  obtain ⟨b,hb⟩ := reciprocal u hu
  let a (T : ℕ) : ℝ := (((range T).filter fun t =>
    ∃ p : ℕ, p.Prime ∧ p ∣ t+1 ∧ T < p^u).card : ℝ) / T
  let s (T : ℕ) : ℝ :=
    let P := (range (T+1)).filter fun p => p.Prime ∧ T < p^u
    ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S,p) ≤ T),
      (-1:ℝ)^S.card / ((∏ p ∈ S,p : ℕ):ℝ)
  have e : Tendsto (fun T => s T - (1 - a T)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rough u hu)
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    rw [Real.dist_eq,sub_zero]
    exact compare u T hT
  change Tendsto s atTop (𝓝 b) at hb
  refine ⟨1-b,?_⟩
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (hb.sub e)
  rw [sub_zero] at lim
  exact lim.congr' (Eventually.of_forall fun T => by
    change 1-(s T-(s T-(1-a T)))=a T
    ring)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1
