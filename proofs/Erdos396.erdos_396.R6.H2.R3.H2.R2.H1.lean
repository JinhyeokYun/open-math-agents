import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2
import Mathlib

-- Credit: @JinhyeokYun

/- A finite signed-loss version of the Turán–Kubilius estimate.
It applies to an arbitrary exceptional subset of the same interval. -/
namespace Mult396
open Finset
noncomputable section

def hit (r n : ℕ) : ℝ := if r ∣ n+1 then 1 else 0

def counts (R : Finset ℕ) (n : ℕ) := ∑ r ∈ R, hit r n

lemma hit_sum (r : ℕ) (B : Finset ℕ) :
    (∑ n ∈ B, hit r n) = ((B.filter fun n => r ∣ n+1).card:ℝ) := by
  rw [←mul_one (((B.filter fun n => r ∣ n+1).card):ℝ), ←nsmul_eq_mul,←sum_const,sum_filter]
  rfl

lemma full_sum (r X : ℕ) :
    (∑ n ∈ range X, hit r n) = ((X/r:ℕ):ℝ) := by
  rw [hit_sum,Nat.card_multiples]

lemma first (X : ℕ) (R : Finset ℕ) (pr : ∀ r ∈ R, r.Prime) :
    (X:ℝ)*(∑ r ∈ R,(r:ℝ)⁻¹) - R.card ≤ ∑ n ∈ range X, counts R n := by
  unfold counts
  rw [sum_comm,mul_sum]
  have l : (R.card:ℝ) = ∑ _ ∈ R, (1:ℝ) := by simp
  rw [l,←sum_sub_distrib]
  apply sum_le_sum
  intro r hr
  have h := (pr r hr).pos
  have floor : X < (X/r+1)*r := by
    rw [Nat.add_mul, Nat.one_mul]
    have a := Nat.mod_add_div X r
    have b := Nat.mod_lt X h
    rw [Nat.mul_comm r] at a
    omega
  rw [full_sum,←div_eq_mul_inv,sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < (r:ℝ))]
  exact_mod_cast floor.le

lemma cross (X r s : ℕ) (hr : r.Prime) (hs : s.Prime) :
    (∑ n ∈ range X, hit r n * hit s n) ≤
      X * ((r:ℝ)⁻¹*(s:ℝ)⁻¹) + (if r=s then (X:ℝ)*(r:ℝ)⁻¹ else 0) := by
  by_cases e : r = s
  · subst s
    have one (n : ℕ) : hit r n * hit r n = hit r n := by
      unfold hit
      split <;> norm_num
    simp_rw [one,full_sum]
    rw [←div_eq_mul_inv (X:ℝ) (r:ℝ)]
    exact Nat.cast_div_le.trans (le_add_of_nonneg_left (by positivity))
  · have cop := (Nat.coprime_primes hr hs).mpr e
    have prod (n : ℕ) : hit r n * hit s n = hit (r*s) n := by
      have iff : r*s ∣ n+1 ↔ r ∣ n+1 ∧ s ∣ n+1 :=
        ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
          fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h : r ∣ n+1 <;> by_cases k : s ∣ n+1 <;> simp [hit,iff,h,k]
    simp_rw [prod,full_sum,if_neg e,add_zero]
    refine (Nat.cast_div_le (m:=X) (n:=r*s) (α:=ℝ)).trans_eq ?_
    rw [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_comm (s:ℝ)⁻¹]

lemma second (X : ℕ) (R : Finset ℕ) (pr : ∀ r ∈ R, r.Prime) :
    let W := ∑ r ∈ R, (r:ℝ)⁻¹
    (∑ n ∈ range X, (counts R n)^2) ≤ X*W^2 + X*W := by
  intro W
  have eq : (∑ n ∈ range X, (counts R n)^2) =
      ∑ r ∈ R, ∑ s ∈ R, ∑ n ∈ range X, hit r n * hit s n := by
    simp_rw [counts,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  refine (sum_le_sum (s:=R) (fun r hr => sum_le_sum (s:=R)
      (fun s hs => cross X r s (pr r hr) (pr s hs)))).trans_eq ?_
  have inner (r : ℕ) (hr : r ∈ R) : (∑ s ∈ R,
      ((X:ℝ)*((r:ℝ)⁻¹*(s:ℝ)⁻¹)+(if r=s then (X:ℝ)*(r:ℝ)⁻¹ else 0))) =
      X*((r:ℝ)⁻¹*W) + X*(r:ℝ)⁻¹ := by
    rw [sum_add_distrib,sum_ite_eq_of_mem _ _ _ hr,←mul_sum,←mul_sum]
  rw [sum_congr rfl inner,sum_add_distrib,←mul_sum,←sum_mul,←mul_sum,sq]

theorem exceptional : ∀ (X : ℕ) (R B : Finset ℕ),
    (∀ r ∈ R, r.Prime) → B ⊆ range X →
    let W := ∑ r ∈ R, (r:ℝ)⁻¹
    W^2 * B.card ≤ 2*W*(∑ r ∈ R, ((B.filter fun n => r ∣ n+1).card : ℝ)) +
      W*((X:ℝ)+2*R.card) := by
  intro X R B pr sub W
  have h1 := first X R pr
  have h2 := second X R pr
  have w0 : 0 ≤ W := by unfold W; positivity
  change (X:ℝ)*W - R.card ≤ ∑ n ∈ range X, counts R n at h1
  change (∑ n ∈ range X, (counts R n)^2) ≤ X*W^2 + X*W at h2
  have var : (∑ n ∈ range X, (counts R n-W)^2) ≤ W*(X+2*R.card) := by
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
      ←sum_mul,←mul_sum]
    linarith only [h2,mul_le_mul_of_nonneg_left h1 w0]
  have cmp : (∑ n ∈ B, (counts R n-W)^2) ≤ W*(X+2*R.card) :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans var
  have lower : (∑ n ∈ B, (W^2-2*W*counts R n)) ≤ W*(X+2*R.card) := by
    refine le_trans (sum_le_sum ?_) cmp
    intro n hn
    nlinarith [sq_nonneg (counts R n)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum] at lower
  have e : (∑ n ∈ B, counts R n) = ∑ r ∈ R, ((B.filter fun n => r ∣ n+1).card : ℝ) := by
    unfold counts
    rw [sum_comm]
    exact sum_congr rfl fun r _ => hit_sum r B
  rw [e] at lower
  linarith only [lower]

end
end Mult396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2.H1 := Mult396.exceptional
