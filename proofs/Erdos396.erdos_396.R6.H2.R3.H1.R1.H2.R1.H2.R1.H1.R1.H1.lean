import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Average an arbitrary finite selection of translated samples and
bound its square by the second moment over the full interval.
The explicit boundary term allows the selection to depend on T. -/

namespace Spacing396
open Finset

private theorem translate (F : ℕ → ℝ) (hF : ∀ n, |F n| ≤ 1) (T d : ℕ) :
    |(∑ t ∈ range T, F (t+d)) - ∑ t ∈ range T, F t| ≤ 2 * (d:ℝ) := by
  have aux (b : ℕ) : |∑ t ∈ range d, F (b+t)| ≤ (d:ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s := range d) (fun t _ => hF (b+t))
  have e := sum_range_add F T d
  rw [add_comm T d, sum_range_add] at e
  have he : (∑ t ∈ range T, F (t+d)) - ∑ t ∈ range T, F t =
      (∑ t ∈ range d, F (T+t)) - ∑ t ∈ range d, F t := by
    simp_rw [add_comm _ d]
    linarith
  rw [he]
  apply (abs_sub ..).trans
  have h := aux 0
  simp only [zero_add] at h
  linarith [aux T]

private theorem energy (g : ℕ → ℝ) (q T K : ℕ) (S : Finset ℕ)
    (hg : ∀ n, |g n| ≤ 1) (hk : 0 < K) (hs : S.card = K)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ n ∈ range (2*q*T), g (n+q*i) * g (n+q*j)) ≤ (T:ℝ) / K) :
    ∑ n ∈ range (2*q*T), (∑ i ∈ S, g (n+q*i))^2 ≤ ((2:ℝ)*q+1)*K*T := by
  let u (n i : ℕ) := g (n+q*i)
  have cost (i : ℕ) (hi : i ∈ S) :
      (∑ j ∈ S, ∑ n ∈ range (2*q*T), u n i * u n j) ≤ 2*(q:ℝ)*T + T := by
    calc
      _ ≤ ∑ j ∈ S, ((if i = j then 2*(q:ℝ)*T else 0) + (T:ℝ)/K) := by
        refine sum_le_sum fun j hj => ?_
        by_cases he : i = j
        · subst j
          rw [if_pos rfl]
          refine le_add_of_le_of_nonneg ?_ (by positivity)
          calc
            _ ≤ ∑ _n ∈ range (2*q*T), (1:ℝ) := by
              refine sum_le_sum fun n _ => ?_
              have h : |u n i| ≤ 1 := hg _
              nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
            _ = _ := by simp
        · rw [if_neg he, zero_add]
          exact pairs i hi j hj he
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ hi, sum_const, nsmul_eq_mul, hs]
        have hk' : (K:ℝ) ≠ 0 := by positivity
        field_simp
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ n ∈ range (2*q*T), u n i * u n j := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _i ∈ S, (2*(q:ℝ)*T+T) := sum_le_sum cost
    _ = _ := by rw [sum_const,nsmul_eq_mul,hs]; ring

theorem spacing (g : ℕ → ℝ) (q a T R K : ℕ) (S : Finset ℕ)
    (hg : ∀ n, |g n| ≤ 1) (hq : 0 < q) (ha : a + 1 ≤ T) (hk : 0 < K)
    (hs : S.card = K) (hr : S ⊆ range R)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ n ∈ range (2*q*T), g (n+q*i) * g (n+q*j)) ≤ (T:ℝ) / K) :
    let D := ∑ t ∈ range T, g (q*(t+1)-1-a)
    ((K:ℝ) * D)^2 ≤ 2 * ((2:ℝ)*q+1) * K * T^2 + 8 * (K * ((a:ℝ)+R))^2 := by
  intro D
  let G := fun n => ∑ i ∈ S, g (n+q*i)
  let f := fun t : ℕ => q*t+(q-1)*(a+1)
  let B := ∑ t ∈ range T, G (f t)
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
  have sub : (range T).image f ⊆ range (2*q*T) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    have h := mem_range.mp ht
    apply mem_range.mpr
    unfold f
    have u := Nat.mul_le_mul (show q-1≤q by omega) ha
    nlinarith [Nat.mul_lt_mul_of_pos_left h hq]
  have bnd : B^2 ≤ ((2:ℝ)*q+1)*K*T^2 := by
    have cs : B^2 ≤ T * ∑ t ∈ range T, G (f t)^2 := by
      simpa [B] using sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ)) (fun t => G (f t))
    have sq : (∑ t ∈ range T, G (f t)^2) ≤ ((2:ℝ)*q+1)*K*T := by
      rw [← sum_image (f := fun n => G n ^ 2) (g := f) inj.injOn]
      exact le_trans (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
        (energy g q T K S hg hk hs pairs)
    exact cs.trans ((mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ T)).trans_eq (by ring))
  have diff : |B - K*D| ≤ 2 * K * ((a:ℝ)+R) := by
    have key (i : ℕ) (hi : i ∈ S) : |(∑ t ∈ range T, g (f t+q*i)) - D| ≤ 2*((a:ℝ)+R) := by
      let F := fun t : ℕ => g (q*(t+1)-1-a)
      have same (t : ℕ) : g (f t+q*i) = F (t+(a+i)) := by
        unfold f F
        congr 1
        have : q*(t+(a+i)+1) = q*t+(q-1)*(a+1)+q*i+1+a := by
          have e := Nat.sub_add_cancel hq
          nlinarith [congrArg (fun z => z*(a+1)) e]
        omega
      simp_rw [same]
      have hi' := mem_range.mp (hr hi)
      exact (translate F (fun _ => hg _) T (a+i)).trans (by
        push_cast
        gcongr)
    unfold B G
    rw [sum_comm, ← hs, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum key).trans_eq (by
      rw [sum_const,nsmul_eq_mul]
      ring))
  have e := sq_le_sq.mpr (diff.trans (le_abs_self _))
  nlinarith [sq_nonneg (2*B-K*D)]

end Spacing396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H1_R1.H1 := Spacing396.spacing
