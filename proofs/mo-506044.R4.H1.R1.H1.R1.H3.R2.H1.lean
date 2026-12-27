import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R2
import Mathlib

/-!
# Rounding two signed corrections without a common profile

For the dense part of Brendan McKay's fourth-moment problem,
https://mathoverflow.net/questions/506044.

Normalize each row using three nonnegative square roots. Each of the
two local losses has a universal lower bound and a better bound on one
side of a signed threshold. The number of rows paying below the better
bound in the first chart is an integer. If it exceeds the first cutoff,
those rows suffice in the second chart. The argument allows the two
charts to use different row norms and different local losses.
-/

namespace SliceCubic
open Finset

/-- The row parameters of one trial size, with their scalar Cauchy bound. -/
structure Trial (ι : Type*) where
  a : ι → ℝ
  j : ι → ℝ
  r : ℝ
  z : ℝ
  ha : ∀ i, 0 ≤ a i
  hr : 0 ≤ r
  hz : 0 ≤ z
  hj : ∀ i, (j i)^2 ≤ r^2 * (a i)^2

lemma lower_aux {r z n s m : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hs : 2*s ≤ n) (hm : m ≤ s) :
    0 ≤ (n-2*m)*r*z^3/2 + (2*s-n)*r^2*(3*z^2-r^2)/4 := by
  have h1 : 0 ≤ (n-2*s)*r*(r-z)^2*(r+2*z) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hr) (sq_nonneg _))
      (by positivity)
  have h2 : 0 ≤ (s-m)*r*z^3 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hr) (by positivity)
  linarith only [h1,h2]

lemma upper_aux {r z n s m : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hs : 2*s ≤ n) (hm : s ≤ m) :
    0 ≤ (2*m-n)*r*z^3/2 + (n-2*s)*z^2*(z^2+r^2)/4 := by
  have h1 : 0 ≤ (n-2*s)*z^2*(r-z)^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg _)) (sq_nonneg _)
  have h2 : 0 ≤ (m-s)*r*z^3 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hr) (by positivity)
  linarith only [h1,h2]

end SliceCubic
/-!
Sharper two-sided rounding near the intermediate densities in McKay's problem.
Here a measures the lifted row, r the common vector length, and z the
normalization. The mixed penalty keeps the first-order profile contact.
-/
namespace MidCubic

noncomputable def base (a r z : ℝ) : ℝ :=
  9*(a^2-z^2)^2/16 + 3*(r^2-z^2)^2/32 - (a^2-z^2)*(r^2-z^2)/4

noncomputable def loss (a r z j : ℝ) : ℝ :=
  base a r z + 2*(r^2*a^2-j^2) + j*(a^2-3*z^2)/4

set_option maxHeartbeats 1200000 in
private lemma endpoint (a r z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    r*z^3/2 ≤ loss a r z (-(r*a)) := by
  unfold loss base
  rcases le_total a z with h|h
  · have hp : 0 ≤ -(a^2)/6 + 7*a*z/8 + z^2/16 := by
      nlinarith only [mul_le_mul_of_nonneg_left h ha,mul_nonneg ha hz,sq_nonneg z]
    nlinarith only [sq_nonneg ((a-z)*(2*r-a-2*z)),
      sq_nonneg (3*(r^2-z^2)-8*a*(a-z)), mul_nonneg (sq_nonneg (a-z)) hp]
  · have hp : 0 ≤ a^2/16 + 3*a*z/8 - 5*z^2/48 := by
      nlinarith only [mul_le_mul_of_nonneg_right h hz,sq_nonneg a,sq_nonneg z]
    nlinarith only [sq_nonneg ((a-z)*(r-a-2*z)),
      sq_nonneg (3*(r^2-z^2)-2*(3*a+z)*(a-z)),mul_nonneg (sq_nonneg (a-z)) hp]

set_option maxHeartbeats 800000 in
theorem negative (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) : -(r*z^3/2) ≤ loss a r z j := by
  have h : -(r*a) ≤ j ∧ j ≤ r*a := by
    constructor <;> nlinarith only [hj,mul_nonneg hr ha]
  rcases le_total (a^2) (3*z^2) with h0|h0
  · have hb : 0 ≤ base a r z := by
      unfold base
      nlinarith only [sq_nonneg (3*(r^2-z^2)-4*(a^2-z^2)),sq_nonneg (a^2-z^2)]
    unfold loss
    have hs : 0 ≤ (a-z)^2*r*(a+2*z) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h0),hs,hj,hb]
  · have hh := endpoint a r z ha hz
    unfold loss at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h0),hj,hh,
      mul_nonneg hr (show 0 ≤ z^3 by positivity)]

private noncomputable def moat (r z : ℝ) : ℝ :=
  13*r^4/144 - r^3*z/384 + 63*r^2*z^2/2048 - 131*r*z^3/256 + 13*z^4/32

private lemma moat_nn (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) : 0 ≤ moat r z := by
  unfold moat
  have h : 0 ≤ (r-z)^2*(13*r^2/144+205*r*z/1152) := by positivity
  nlinarith only [h,sq_nonneg (85*r*z-99*z^2),sq_nonneg (r*z),sq_nonneg (z^2)]

set_option maxHeartbeats 1200000 in
private lemma moat_low (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h : 2*r^2 ≤ z^2) : 49*(2*r^2-z^2)^2/144 ≤ moat r z := by
  unfold moat
  rcases le_total (4*r) z with h1|h1
  · have hy := sub_nonneg.mpr h1
    nlinarith only [sq_nonneg ((z-4*r)^2),sq_nonneg ((4*r)*(z-4*r)),sq_nonneg (r^2),
      show 0 ≤ r*(z-4*r)^3 by positivity, show 0 ≤ r^3*(z-4*r) by positivity]
  · have h2 : 4*r ≤ 3*z := by nlinarith only [h,hz]
    have hx := sub_nonneg.mpr h1
    have hy := sub_nonneg.mpr h2
    nlinarith only [sq_nonneg ((3*z-4*r)^2),sq_nonneg ((4*r-z)*(3*z-4*r)),
      sq_nonneg ((4*r-z)^2),show 0 ≤ (4*r-z)*(3*z-4*r)^3 by positivity,
      show 0 ≤ (4*r-z)^3*(3*z-4*r) by positivity]

set_option maxHeartbeats 1400000 in
private lemma nonnegative_side (a r z j : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h : 0 ≤ j) (hc : j ≤ r*(r/24+z/64)) :
    r*z^3/2 ≤ loss a r z j := by
  have hx : j^2 ≤ (r*(r/24+z/64))^2 := pow_le_pow_left₀ h hc 2
  have hb : 0 ≤ 9*a^4/16 + 7*(2*r^2-z^2)*a^2/8 + moat r z := by
    rcases le_total (2*r^2) (z^2) with h1|h1
    · nlinarith only [moat_low r z hr hz h1,sq_nonneg (9*a^2+7*(2*r^2-z^2))]
    · nlinarith only [moat_nn r z hr hz,mul_le_mul_of_nonneg_right h1 (sq_nonneg a),
        sq_nonneg (a^2)]
  unfold moat at hb
  unfold loss base
  nlinarith only [hb,hx,mul_nonneg h (sq_nonneg a),mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

theorem wide (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) (hc : j ≤ r*(r/24+z/64)) :
    r*z^3/2 ≤ loss a r z j := by
  rcases le_total 0 j with h|h
  · exact nonnegative_side a r z j hr hz h hc
  have h1 : -(r*a) ≤ j := by nlinarith only [hj, mul_nonneg hr ha]
  have he := endpoint a r z ha hz
  have he0 := nonnegative_side a r z 0 hr hz le_rfl (by positivity)
  rcases lt_or_eq_of_le (mul_nonneg hr ha) with h0|h0
  · apply le_of_mul_le_mul_left _ h0
    have h2 := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr h)
    have h3 := mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr h1)
    have h4 : 0 ≤ (-j)*(r*a+j)*(r*a) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr h) (by linarith)) h0.le
    unfold loss at *
    linarith only [h2,h3,h4]
  · have hj0 : j = 0 := by linarith
    exact hj0.symm ▸ he0

end MidCubic

/-!
A homogeneous signed cubic with quartic penalties.
The letter a is the norm of the lifted matrix row, r the common
norm of the centered vector, and z the normalization.
-/
namespace ThinCubic

noncomputable def loss (a r z j : ℝ) : ℝ :=
  (a^2-z^2)^2 + 3*(r^2*a^2-j^2) + (r^2-z^2)^2/40 + j*(a^2-3*z^2)/4

set_option maxHeartbeats 700000 in
private lemma floor_zero (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r^2*z^2/64 + 35*r*z^3/64 ≤ z^4 + (r^2-z^2)^2/40 := by
  have h1 : 0 ≤ 4*(r-2*z)^2*(r^2+4*r*z) := by positivity
  have h2 := sq_nonneg (74*(r-2*z)*z-21*z^2)
  nlinarith only [h1,h2,sq_nonneg (z^2)]

noncomputable def cut (r z : ℝ) : ℝ := if 4*r ≤ z then r*z/32 else r*z/16

set_option maxHeartbeats 1200000 in
private lemma floor_all (a r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    3 * (cut r z)^2 + 3*(cut r z)*z^2/4 + r*z^3/2 ≤
    (a^2-z^2)^2 + 3*r^2*a^2 + (r^2-z^2)^2/40 := by
  have hp : 0 ≤ r*z^3 := by positivity
  have ht := sq_nonneg (2*a^2-2*z^2+3*r^2)
  unfold cut
  split_ifs with h
  · have h1 : 16*r^2 ≤ z^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z+4*r by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg r), ht, hp,
      sq_nonneg (105*r*z-10*z^2),sq_nonneg (r*z)]
  · by_cases h1 : 2*z^2 ≤ 3*r^2
    · nlinarith only [floor_zero r z hr hz, mul_le_mul_of_nonneg_right h1 (sq_nonneg a),
        hp, sq_nonneg (r*z), sq_nonneg (a^2)]
    rcases le_total (2*r) z with h2|h2
    · have h3 : 4*r^2 ≤ z^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ z+2*r by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg r), ht,
        mul_le_mul_of_nonneg_right (le_of_not_ge h) (show 0 ≤ r*z^2 by positivity),
        sq_nonneg (r*z),sq_nonneg (z^2)]
    · nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h1) (sq_nonneg r), ht,
        mul_le_mul_of_nonneg_right h2 (show 0 ≤ r*z^2 by positivity),
        sq_nonneg (r*z),sq_nonneg (z^2)]

set_option maxHeartbeats 800000 in
private lemma endpoint (a r z : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r*z^3/2 ≤ loss a r z (-(r*a)) := by
  unfold loss
  suffices (a-z)^2 * (r*(a+2*z)/4 - (a+z)^2) ≤ (r^2-z^2)^2/40 by
    linarith only [this]
  rcases le_total a z with h|h
  · have h1 : r*(a+2*z)/4 - (a+z)^2 ≤ (a+2*z)*(r-2*z)/4 := by
      nlinarith only [sq_nonneg a,mul_nonneg ha hz]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (a-z))
    by_cases h0 : r ≤ 2*z
    · have hh : r*(a+2*z)/4 - (a+z)^2 ≤ 0 := by
        nlinarith only [h1, mul_nonneg (show 0 ≤ a+2*z by positivity) (sub_nonneg.mpr h0)]
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh).trans (by positivity)
    have h3 : (a-z)^2*(a+2*z) ≤ 2*z^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) ha,
        mul_nonneg ha (sq_nonneg z)]
    nlinarith only [h2,mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr (le_of_not_ge h0)),
      floor_zero r z hr hz, sq_nonneg (r*z), mul_nonneg hr (show 0 ≤ z^3 by positivity)]
  · have h1 : r*(a+2*z)/4 - (a+z)^2 ≤ 9*(r^2-z^2)/128-(a-z)^2/2 := by
      nlinarith only [sq_nonneg (8*(a+z)-3*r), mul_le_mul_of_nonneg_left h hr,
        mul_le_mul_of_nonneg_right h hz, sq_nonneg z]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (a-z)),
      sq_nonneg (128*(a-z)^2-9*(r^2-z^2)), sq_nonneg (r^2-z^2)]

theorem negative (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) : -(r*z^3/2) ≤ loss a r z j := by
  have h : -(r*a) ≤ j ∧ j ≤ r*a := by
    constructor <;> nlinarith only [hj,mul_nonneg hr ha]
  have hi : 0 ≤ 3*(r^2*a^2-j^2) := by linarith
  rcases le_total (a^2) (3*z^2) with h0|h0
  · unfold loss
    have hs : 0 ≤ (a-z)^2*r*(a+2*z) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h0), hs, hi,
      sq_nonneg (a^2-z^2),sq_nonneg (r^2-z^2)]
  · have hh := endpoint a r z ha hr hz
    unfold loss at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h0), hi, hh,
      mul_nonneg hr (show 0 ≤ z^3 by positivity)]

theorem positive (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) (hc : j ≤ cut r z) : r*z^3/2 ≤ loss a r z j := by
  rcases le_total 0 j with h|h
  · have hq : j^2 ≤ (cut r z)^2 := pow_le_pow_left₀ h hc 2
    unfold loss
    nlinarith only [floor_all a r z hr hz, hq, mul_nonneg h (sq_nonneg a),
      mul_le_mul_of_nonneg_right hc (sq_nonneg z)]
  have h1 : -(r*a) ≤ j := by nlinarith only [hj, mul_nonneg hr ha]
  have he := endpoint a r z ha hr hz
  have he0 : r*z^3/2 ≤ loss a r z 0 := by
    unfold loss
    have hc0 : 0 ≤ cut r z := by unfold cut; split_ifs <;> positivity
    nlinarith only [floor_all a r z hr hz,sq_nonneg (cut r z), mul_nonneg hc0 (sq_nonneg z),
      mul_nonneg hr (show 0 ≤ z^3 by positivity)]
  rcases lt_or_eq_of_le (mul_nonneg hr ha) with h0|h0
  · apply le_of_mul_le_mul_left _ h0
    have h2 := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr h)
    have h3 := mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr h1)
    have h4 : 0 ≤ (-j)*(r*a+j)*(r*a) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr h) (by linarith)) h0.le
    unfold loss at *
    linarith only [h2,h3,h4]
  · have hj0 : j = 0 := by linarith
    exact hj0.symm ▸ he0

private lemma middle (r z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    r*z^3/2 + 2*z^2*(r/24+z/64)^2 + 3*r*(r/24+z/64)*z^2/4 ≤
      z^4 + (r^2-z^2)^2/40 := by
  have h : 0 ≤ (r-13*z/6)^2*(r^2+13*r*z/3) := by positivity
  nlinarith only [h, sq_nonneg (9000*(r-13*z/6)*z+47*z^2), sq_nonneg (z^2)]

set_option maxHeartbeats 1000000 in
theorem wide (a r z j : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hj : j^2 ≤ r^2*a^2) (hc : j ≤ r*(r/24+z/64)) :
    r*z^3/2 ≤ loss a r z j := by
  by_cases hs : r ≤ z
  · apply positive a r z j ha hr hz hj
    unfold cut
    split_ifs with hp
    · nlinarith only [hc,mul_le_mul_of_nonneg_left hp hr,mul_nonneg hr hz]
    · nlinarith only [hc,mul_le_mul_of_nonneg_left hs hr,mul_nonneg hr hz]
  by_cases hn : j ≤ 0
  · exact positive a r z j ha hr hz hj (hn.trans (by unfold cut; split_ifs <;> positivity))
  have hp := lt_of_not_ge hs
  have ht : j^2 ≤ (r*(r/24+z/64))^2 := pow_le_pow_left₀ (le_of_not_ge hn) hc 2
  have hD : 0 ≤ 3*r^2-2*z^2 := by nlinarith
  have hb : 2*z^2*a^2 ≤ 3*(r^2*a^2-j^2)+2*z^2*(r/24+z/64)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < r^2 by exact sq_pos_of_pos (hz.trans_lt hp))
    nlinarith only [mul_le_mul_of_nonneg_left hj hD,
      mul_le_mul_of_nonneg_left ht (sq_nonneg z)]
  unfold loss
  nlinarith only [hb,middle r z hr hz, mul_le_mul_of_nonneg_right hc (sq_nonneg z),
    mul_nonneg (le_of_not_ge hn) (sq_nonneg a),sq_nonneg (a^2)]

end ThinCubic

/-! Signed costs at two real, rather than integer, class parameters.
Only the number of adverse rows must be an integer. Either cost may
use any validated scalar penalty independently of the other. -/
namespace SliceCubic
namespace Interior
open Finset
noncomputable section

structure Law where
  f : ℝ → ℝ → ℝ → ℝ → ℝ
  negative : ∀ a r z j, 0 ≤ a → 0 ≤ r → 0 ≤ z → j^2 ≤ r^2*a^2 → -(r*z^3/2) ≤ f a r z j
  wide : ∀ a r z j, 0 ≤ a → 0 ≤ r → 0 ≤ z → j^2 ≤ r^2*a^2 →
    j ≤ r*(r/24+z/64) → r*z^3/2 ≤ f a r z j

def thin : Law := ⟨ThinCubic.loss,ThinCubic.negative,ThinCubic.wide⟩
def mid : Law := ⟨MidCubic.loss,MidCubic.negative,MidCubic.wide⟩

variable {ι : Type*}

def lower (F : Law) (D : Trial ι) (I : Finset ι) (s : ℝ) : ℝ :=
  (∑ i ∈ I, F.f (D.a i) D.r D.z (D.j i)) +
    (2*s-I.card)*D.r^2*(3*D.z^2-D.r^2)/4

def upper (F : Law) (D : Trial ι) (I : Finset ι) (s : ℝ) : ℝ :=
  (∑ i ∈ I, F.f (D.a i) D.r D.z (-(D.j i))) +
    ((I.card:ℝ)-2*s)*D.z^2*(D.z^2+D.r^2)/4

private lemma sum_lower (I : Finset ι) (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) (V W : ℝ) (h : ∀ i ∈ I, p i → V ≤ f i)
    (h' : ∀ i ∈ I, ¬ p i → W ≤ f i) :
    ((I.filter p).card:ℝ)*V + ((I.card:ℝ)-(I.filter p).card)*W ≤
      ∑ i ∈ I, f i := by
  have ht : ((I.filter (fun i => ¬ p i)).card:ℝ) = I.card - ((I.filter p).card:ℝ) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact_mod_cast card_filter_add_card_filter_not p
  rw [← ht, ← sum_filter_add_sum_filter_not I p]
  simp_rw [← nsmul_eq_mul, ← sum_const]
  exact add_le_add (sum_le_sum fun i hi => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    (sum_le_sum fun i hi => h' i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

/-- For every possible integer count m either m ≤ a or b ≤ m.
We need no ordering between a and b. -/
theorem round (F G : Law) (D E : Trial ι) (I : Finset ι) (a b : ℝ)
    (ha : 2*a ≤ I.card) (hb : 2*b ≤ I.card)
    (hgap : ∀ m : ℕ, (m:ℝ) ≤ a ∨ b ≤ m)
    (hsplit : ∀ i ∈ I, D.j i ≤ D.r*(D.r/24+D.z/64) ∨
      -(E.j i) ≤ E.r*(E.r/24+E.z/64)) :
    0 ≤ lower F D I a ∨ 0 ≤ upper G E I b := by
  classical
  let p := fun i => D.r*D.z^3/2 > F.f (D.a i) D.r D.z (D.j i)
  rcases hgap (I.filter p).card with hm|hm
  · left
    have hsum := sum_lower I p (fun i => F.f (D.a i) D.r D.z (D.j i))
      (-(D.r*D.z^3/2)) (D.r*D.z^3/2)
      (fun i _ _ => F.negative _ _ _ _ (D.ha i) D.hr D.hz (D.hj i))
      (fun _ _ hi => le_of_not_gt hi)
    unfold lower
    linarith only [hsum, lower_aux D.hr D.hz ha hm]
  · right
    have hq (i : ι) : (-(E.j i))^2 ≤ E.r^2 * E.a i ^ 2 := by
      simpa using E.hj i
    have hpay : ∀ i ∈ I, p i → E.r*E.z^3/2 ≤ G.f (E.a i) E.r E.z (-(E.j i)) := by
      intro i hi hpi
      rcases hsplit i hi with hp|hp
      · exact ((F.wide _ _ _ _ (D.ha i) D.hr D.hz (D.hj i) hp).not_gt hpi).elim
      · exact G.wide _ _ _ _ (E.ha i) E.hr E.hz (hq i) hp
    have hsum := sum_lower I p (fun i => G.f (E.a i) E.r E.z (-(E.j i)))
      (E.r*E.z^3/2) (-(E.r*E.z^3/2)) hpay
      (fun i _ _ => G.negative _ _ _ _ (E.ha i) E.hr E.hz (hq i))
    unfold upper
    linarith only [hsum, upper_aux E.hr E.hz hb hm]

theorem bridge (s : ℕ) {a b : ℝ} (hl : (s:ℝ) ≤ a) (hr : b ≤ (s:ℝ)+1)
    (m : ℕ) : (m:ℝ) ≤ a ∨ b ≤ m := by
  by_cases h : m ≤ s
  · exact Or.inl ((Nat.cast_le.mpr h).trans hl)
  have hh : ((s+1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.lt_of_not_ge h
  push_cast at hh
  exact Or.inr (hr.trans hh)


end
end Interior
end SliceCubic

namespace SliceCubic
open Interior Finset
noncomputable section

private def cost (m : Bool) (A R Z j : ℝ) : ℝ :=
  (if m then 9*(A-Z)^2/16+3*(R-Z)^2/32-(A-Z)*(R-Z)/4+2*(R*A-j^2)
   else (A-Z)^2+3*(R*A-j^2)+(R-Z)^2/40) + j*(A-3*Z)/4

private def choice (m : Bool) : Law := if m then mid else thin

private lemma evaluate (m : Bool) (A R Z j : ℝ) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) :
    (choice m).f (Real.sqrt A) (Real.sqrt R) (Real.sqrt Z) j = cost m A R Z j := by
  cases m
  · simp only [choice, Bool.false_eq_true, if_false,thin,ThinCubic.loss,cost,
      Real.sq_sqrt hA,Real.sq_sqrt hR,Real.sq_sqrt hZ]
  · simp only [choice,if_true,mid,MidCubic.loss,MidCubic.base,cost,
      Real.sq_sqrt hA,Real.sq_sqrt hR,Real.sq_sqrt hZ]

private lemma threshold {R Z : ℝ} (hR : 0 ≤ R) :
    Real.sqrt R*(Real.sqrt R/24 + Real.sqrt Z/64) = R/24 + Real.sqrt (R*Z)/64 := by
  rw [Real.sqrt_mul hR]
  linear_combination Real.sq_sqrt hR / 24

private def liftTrial {n : ℕ} (A J : Fin n → ℝ) (R Z : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hR : 0 ≤ R) (hJ : ∀ i, (J i)^2 ≤ R*A i) :
    Trial (Fin n) where
  a := fun i => Real.sqrt (A i)
  j := J
  r := Real.sqrt R
  z := Real.sqrt Z
  ha _ := Real.sqrt_nonneg _
  hr := Real.sqrt_nonneg _
  hz := Real.sqrt_nonneg _
  hj i := by simpa only [Real.sq_sqrt hR,Real.sq_sqrt (hA i)] using hJ i

end
end SliceCubic

open SliceCubic SliceCubic.Interior Finset

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R2.H1 := by
  unfold OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R2.H1
  dsimp only
  intro n s a b R Z T U m p A B J K ha hb hs ht hR hZ hT hU ok
  have hA (i) := (ok i).1
  have hB (i) := (ok i).2.1
  let D := liftTrial A J R Z hA hR (fun i => (ok i).2.2.1)
  let E := liftTrial B K T U hB hT (fun i => (ok i).2.2.2.1)
  have split (i : Fin n) (_ : i ∈ univ) :
      D.j i ≤ D.r*(D.r/24+D.z/64) ∨ -(E.j i) ≤ E.r*(E.r/24+E.z/64) := by
    simpa only [D,E,liftTrial,threshold hR,threshold hT] using (ok i).2.2.2.2
  have eA (i : Fin n) := evaluate m _ _ _ (J i) (hA i) hR hZ
  have eB (i : Fin n) := evaluate p _ _ _ (-K i) (hB i) hT hU
  rcases Interior.round (choice m) (choice p) D E univ a b (by simpa using ha)
      (by simpa using hb) (bridge s hs ht) split with hl|hr
  · left
    simpa only [lower,D,liftTrial,eA,
      Real.sq_sqrt hR,Real.sq_sqrt hZ,card_univ,Fintype.card_fin,cost] using hl
  · right
    simpa only [upper,E,liftTrial,eB,
      Real.sq_sqrt hT,Real.sq_sqrt hU,card_univ,Fintype.card_fin,cost] using hr
