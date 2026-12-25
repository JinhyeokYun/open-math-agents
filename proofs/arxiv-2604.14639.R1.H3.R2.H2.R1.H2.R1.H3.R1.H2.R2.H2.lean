import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib

/-!
# Strict descent at odd candidate indices

The analytic input is a positive semidefinite Toeplitz matrix of cosine moments.
It compares the integer and half-integer samples of the continuous interpolation
of the central binomial row. The comparison holds for every positive integral
power. A separate finite variance estimate supplies the strict margin needed
by the peak comparison.

This proof was developed for Byun and Poznanović, arXiv:2604.14639, conjecture
1.1(c), after studying Scott Schubr's edition 7 of 22 December 2026,
https://doi.org/10.5281/zenodo.25515287, on the location and entropy questions.
The moment argument and the finite estimates below are proved here from
Mathlib. There is no assumption about the behavior of Rényi entropy.
-/

namespace OddGP
open Finset Real intervalIntegral
noncomputable section

/-- Cosine moments on half of the nonnegative central period. -/
def K (n s : ℕ) : ℝ := ∫ x in (0 : ℝ)..π / 2, cos x ^ n * cos ((s : ℝ) * x)

lemma cos_ge {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩

lemma Kpos (n : ℕ) : 0 < K n 0 := by
  unfold K
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one]
  exact intervalIntegral_pos_of_pos_on ((continuous_cos.pow n).intervalIntegrable _ _)
    (fun x hx => pow_pos (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩) n)
    (by positivity)

lemma Krec (n s : ℕ) :
    ((n : ℝ) + s + 2) * K n (s + 2) = ((n : ℝ) - s) * K n s := by
  let F (x : ℝ) := 2 * (cos x ^ (n+1) * sin (((s : ℝ) + 1) * x))
  let G (x : ℝ) := ((n : ℝ) + s + 2) * (cos x ^ n * cos (((s : ℝ) + 2) * x))
    - ((n : ℝ) - s) * (cos x ^ n * cos ((s : ℝ) * x))
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 (π/2)) : HasDerivAt F (G x) x := by
    have dh := ((((hasDerivAt_cos x).pow (n+1)).mul
       (((hasDerivAt_id' x).const_mul ((s:ℝ) + 1)).sin))).const_mul (2:ℝ)
    apply dh.congr_deriv
    simp only [G, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ]
    rw [show ((s:ℝ)+2)*x = ((s:ℝ)+1)*x + x by ring, cos_add,
      show (s:ℝ)*x = ((s:ℝ)+1)*x - x by ring, cos_sub]
    ring
  have hG : Continuous G := by unfold G; fun_prop
  have h := integral_eq_sub_of_hasDerivAt hd (hG.intervalIntegrable _ _)
  simp only [F, cos_pi_div_two, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
    sin_zero, sub_zero] at h
  unfold G at h
  rw [integral_sub, integral_const_mul, integral_const_mul] at h
  · unfold K
    push_cast
    exact sub_eq_zero.mp h
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma Kbase (n : ℕ) :
    ((n:ℝ) + 1) * (K n 0 - K n 1) ≤ (1/2:ℝ) * K n 0 := by
  let F (x : ℝ) := cos x ^ (n+1) * (sin x / (1 + cos x))
  let G (x : ℝ) := cos x ^ n * (cos x / (1 + cos x))
  let H (x : ℝ) := ((n : ℝ) + 1) * (cos x ^ n - cos x ^ n * cos x)
  have hpi : 0 ≤ π / 2 := by positivity
  have hcos (x : ℝ) (hx : x ∈ Set.uIcc 0 (π/2)) : 0 < 1 + cos x := by
    rw [Set.uIcc_of_le hpi] at hx
    linarith [cos_ge hx]
  have hd (x : ℝ) (hx : x ∈ Set.uIcc 0 (π/2)) :
      HasDerivAt F (G x - H x) x := by
    have hden := (hcos x hx).ne'
    have dh := ((hasDerivAt_cos x).pow (n+1)).mul
      ((hasDerivAt_sin x).div ((hasDerivAt_cos x).const_add 1) hden)
    apply dh.congr_deriv
    simp only [Pi.div_apply, G, H, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ]
    field_simp
    rw [show sin x ^ 2 = 1 - cos x ^ 2 by linarith [sin_sq_add_cos_sq x]]
    ring
  have hG : IntervalIntegrable G MeasureTheory.volume 0 (π/2) := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_cos.pow n).continuousOn.mul (continuous_cos.continuousOn.div
      ((continuous_const.add continuous_cos).continuousOn) (fun x hx => (hcos x hx).ne'))
  have hH : IntervalIntegrable H MeasureTheory.volume 0 (π/2) :=
    Continuous.intervalIntegrable (by unfold H; fun_prop) _ _
  have h := integral_eq_sub_of_hasDerivAt hd (hG.sub hH)
  rw [integral_sub hG hH] at h
  simp only [F, cos_pi_div_two, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
    sin_zero, zero_div, sub_zero] at h
  have hu : (∫ x in (0:ℝ)..π/2, G x) ≤ ∫ x in (0:ℝ)..π/2, (1/2:ℝ)*cos x^n := by
    refine integral_mono_on hpi hG (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x hx
    have hx0 := cos_ge hx
    unfold G
    rw [mul_comm (1/2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 n)
    exact (div_le_iff₀ (by linarith : 0 < 1+cos x)).2 (by linarith [cos_le_one x])
  rw [sub_eq_zero.mp h, integral_const_mul] at hu
  rw [integral_const_mul, integral_sub] at hu
  · simpa only [K, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, cos_zero, mul_one] using hu
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma cosdist (i j : ℕ) (x : ℝ) :
    cos ((Nat.dist i j : ℝ) * x) = cos ((i:ℝ)*x) * cos ((j:ℝ)*x) +
      sin ((i:ℝ)*x) * sin ((j:ℝ)*x) := by
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_mul, cos_sub]; ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_mul, cos_sub]

/-- Schur powers via the sine and cosine components of each new layer. -/
lemma Kpsd (n l B : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range B, ∑ j ∈ range B, v i * v j * K n (Nat.dist i j) ^ l := by
  induction l generalizing v with
  | zero =>
    simp only [pow_zero, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  | succ l ih =>
    let F (i j : ℕ) (x : ℝ) := v i * v j * K n (Nat.dist i j) ^ l *
      (cos x ^ n * cos ((Nat.dist i j : ℝ) * x))
    have hswap : (∫ x in (0:ℝ)..π/2, ∑ i ∈ range B, ∑ j ∈ range B, F i j x)
        = ∑ i ∈ range B, ∑ j ∈ range B, v i * v j * K n (Nat.dist i j) ^ (l + 1) := by
      have hF (i j : ℕ) : Continuous (F i j) := by unfold F; fun_prop
      rw [intervalIntegral.integral_finsetSum (f := fun i x => ∑ j ∈ range B, F i j x)
        (fun i _ => (continuous_finsetSum _ (fun j _ => hF i j)).intervalIntegrable _ _)]
      refine sum_congr rfl (fun i hi => ?_)
      rw [intervalIntegral.integral_finsetSum (f := F i)
        (fun j _ => (hF i j).intervalIntegrable _ _)]
      refine sum_congr rfl (fun j hj => ?_)
      unfold F
      rw [integral_const_mul, pow_succ, ← mul_assoc]
      rfl
    rw [← hswap]
    apply integral_nonneg (by positivity)
    intro x hx
    let a (i : ℕ) := v i * cos ((i:ℝ)*x)
    let b (i : ℕ) := v i * sin ((i:ℝ)*x)
    refine (mul_nonneg (pow_nonneg (cos_ge hx) n) (add_nonneg (ih a) (ih b))).trans_eq ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    unfold F a b
    rw [cosdist]
    ring

def form (w : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑ i ∈ range B, ∑ j ∈ range B, w (Nat.dist i j)

def edge (w : ℕ → ℝ) (B : ℕ) : ℝ := w 0 + 2 * ∑ j ∈ range B, w (j + 1)

lemma form_succ (w : ℕ → ℝ) (B : ℕ) : form w (B+1) = form w B + edge w B := by
  have h : (∑ j ∈ range B, w (Nat.dist j B)) = ∑ j ∈ range B, w (j+1) := by
    rw [← sum_range_reflect (fun j => w (j + 1)) B]
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [Nat.dist_eq_sub_of_le hj.le, show B - 1 - j + 1 = B - j by omega]
  have h' : (∑ j ∈ range B, w (Nat.dist B j)) = ∑ j ∈ range B, w (j+1) := by
    simpa only [Nat.dist_comm B] using h
  unfold form edge
  rw [sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib, h, h', Nat.dist_self]
  ring

lemma edge_succ (w : ℕ → ℝ) (B : ℕ) :
    edge w (B+1) = edge w B + 2*w (B+1) := by
  unfold edge
  rw [sum_range_succ]
  ring

/-- Four consecutive rows absorb the alternating tail of the moment sequence. -/
lemma edge_nonneg (w : ℕ → ℝ) (n : ℕ) (hp : ∀ B, 0 ≤ form w B)
    (htail : ∀ j : ℕ, let B := n+4*j
      w (B+1) ≤ 0 ∧ w (B+2) = 0 ∧ w (B+1) + w (B+3) ≤ 0 ∧ w (B+4) = 0) :
    0 ≤ edge w n := by
  have h (j : ℕ) : edge w (n+4*j) ≤ edge w n ∧
      form w (n+4*j) ≤ form w n + j*(4*edge w n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let B := n + 4*j
      obtain ⟨h₁,h₂,h₃,h₄⟩ := htail j
      rw [show n + 4*(j+1) = B + 4 by unfold B; omega]
      change w (B+1) ≤ 0 at h₁
      change w (B+2) = 0 at h₂
      change w (B+1) + w (B+3) ≤ 0 at h₃
      change w (B+4) = 0 at h₄
      change edge w B ≤ edge w n ∧ form w B ≤ _ at ih
      push_cast
      simp only [form_succ, edge_succ]
      constructor <;> linarith [ih.1, ih.2]
  by_contra! hneg
  obtain ⟨j,hj⟩ := exists_nat_gt (form w n / (-(4*edge w n)))
  rw [div_lt_iff₀ (by linarith : 0 < -(4*edge w n))] at hj
  linarith [(h j).2, hp (n+4*j)]


lemma Kzero (n j : ℕ) : K n (n + 2 + 2*j) = 0 := by
  induction j with
  | zero =>
    have hf := Krec n n
    simp only [sub_self, zero_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left (by positivity)
  | succ j ih =>
    rw [show n + 2 + 2 * (j+1) = n + 2 + 2*j + 2 by omega]
    have hf := Krec n (n+2+2*j)
    rw [ih, mul_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left (by positivity)

lemma Kbefore (n j : ℕ) (hj : 2*j ≤ n) : 0 ≤ K n (2*j+1) := by
  induction j with
  | zero =>
    change 0 ≤ K n 1
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    nlinarith [Kbase n, Kpos n, Nat.cast_nonneg (α := ℝ) n]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+(↑(2*j+1):ℝ)+2)
    rw [mul_zero, Krec]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 2*j+1 ≤ n by omega)))
      (ih (by omega))

lemma Kafter (n s : ℕ) (hs : n ≤ s) (hp : 0 ≤ K n s) :
    K n (s+2) ≤ 0 ∧ -K n s ≤ K n (s+2) := by
  have hs' : (n:ℝ) ≤ s := by exact_mod_cast hs
  have hz : (0:ℝ) < n + (s:ℝ) + 2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hz
    rw [Krec, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs') hp
  · apply le_of_mul_le_mul_left _ hz
    rw [Krec]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp]

lemma Ktail (h j : ℕ) : 0 ≤ K (2*h) (2*h+4*j+1) := by
  induction j with
  | zero =>
    rw [mul_zero, add_zero]
    exact Kbefore (2*h) h le_rfl
  | succ j ih =>
    let s := 2*h+4*j+1
    have h₁ : K (2*h) (s+2) ≤ 0 := (Kafter _ _ (by omega) ih).1
    rw [show 2*h+4*(j+1)+1 = s+2+2 by unfold s; omega]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(2*h):ℝ) + (↑(s+2):ℝ) + 2)
    rw [mul_zero, Krec]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (by exact_mod_cast (show 2*h ≤ s+2 by unfold s; omega))) h₁

def alt (n l s : ℕ) := (-1:ℝ)^s * K n s ^ l

lemma alt_even (n l s : ℕ) : alt n l (2*s) = K n (2*s) ^ l := by
  simp [alt, pow_mul]

lemma alt_odd (n l s : ℕ) : alt n l (2*s+1) = -K n (2*s+1) ^ l := by
  simp [alt, pow_succ, pow_mul]

lemma alt_form (n l B : ℕ) : 0 ≤ form (alt n l) B := by
  refine (Kpsd n l B (fun i => (-1:ℝ)^i)).trans_eq ?_
  unfold form alt
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  rw [← pow_add, neg_one_pow_eq_pow_mod_two (i+j),
    neg_one_pow_eq_pow_mod_two (Nat.dist i j)]
  have ha : (i+j)%2 = Nat.dist i j % 2 := by
    rcases le_total i j with h|h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega
  rw [ha]

lemma alt_edge (h l : ℕ) (hl : 0 < l) : 0 ≤ edge (alt (2*h) l) (2*h) := by
  apply edge_nonneg _ _ (alt_form _ _)
  intro j
  let B := 2*h + 4*j
  have hev (k : ℕ) : alt (2*h) l (B + 2 + 2*k) = 0 := by
    unfold alt
    rw [show B + 2 + 2*k = 2*h + 2 + 2*(2*j+k) by unfold B; omega, Kzero,
      zero_pow hl.ne', mul_zero]
  have ho (k : ℕ) : alt (2*h) l (B+2*k+1) = -K (2*h) (B+2*k+1)^l := by
    rw [show B + 2*k = 2*(h+2*j+k) by unfold B; omega, alt_odd]
  have hp : 0 ≤ K (2*h) (B+1) := Ktail h j
  have hs := Kafter (2*h) (B+1) (by unfold B; omega) hp
  have hs' := pow_le_pow_left₀ (abs_nonneg (K (2*h) (B+3)))
    (show |K (2*h) (B+3)| ≤ K (2*h) (B+1) from abs_le.mpr ⟨hs.2, hs.1.trans hp⟩) l
  rw [← abs_pow] at hs'
  refine ⟨?_, hev 0, ?_, hev 1⟩
  · change alt (2*h) l (B+2*0+1) ≤ 0
    rw [ho 0]
    exact neg_nonpos.mpr (pow_nonneg hp l)
  · change alt (2*h) l (B+2*0+1) + alt (2*h) l (B+2*1+1) ≤ 0
    rw [ho 0, ho 1]
    change -K (2*h) (B+1)^l + -K (2*h) (B+3)^l ≤ 0
    linarith [(abs_le.mp hs').1]

lemma edge_pairs (n l h : ℕ) :
    edge (alt n l) (2*h) =
      K n 0 ^ l + 2 * (∑ j ∈ range h, K n (2*(j+1)) ^ l) -
        2 * (∑ j ∈ range h, K n (2*j+1) ^ l) := by
  induction h with
  | zero => simp [edge, alt]
  | succ h ih =>
    rw [show 2*(h+1) = 2*h+1+1 by omega, edge_succ, edge_succ, ih,
      show 2*h+1+1 = 2*(h+1) by omega, alt_even, alt_odd, sum_range_succ,
      sum_range_succ]
    ring

lemma Fourier (h l : ℕ) (hl : 0 < l) :
    2 * (∑ j ∈ range h, K (2*h) (2*j+1) ^ l) ≤
      K (2*h) 0 ^ l + 2 * (∑ j ∈ range h, K (2*h) (2*(j+1)) ^ l) := by
  have h' := alt_edge h l hl
  rw [edge_pairs] at h'
  exact sub_nonneg.mp h'

def C (n k : ℕ) : ℝ := n.choose k

lemma Cpos {n k : ℕ} (hk : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos hk

lemma Cnonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

lemma Crec {n k : ℕ} (hk : k ≤ n) :
    ((k:ℝ) + 1) * C n (k+1) = ((n:ℝ) - k) * C n k := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  unfold C
  rw [mul_comm, h, mul_comm]

lemma Csymm {n k : ℕ} (hk : k ≤ n) : C n (n-k) = C n k := by
  unfold C
  rw [Nat.choose_symm hk]

lemma Ccenter {h : ℕ} (hh : 0 < h) :
    C (2*h) h = 2*C (2*h-1) h := by
  have ha := Nat.choose_succ_left (2*h-1) h hh
  rw [Nat.sub_add_cancel (by omega)] at ha
  have hb : (2*h-1).choose (h-1) = (2*h-1).choose h := by
    rw [show h-1 = 2*h-1-h by omega]
    exact Nat.choose_symm (by omega)
  unfold C
  rw [ha, hb, Nat.cast_add]
  ring

def scale (h : ℕ) : ℝ := C (2*h) h / K (2*h) 0
def L (h s : ℕ) : ℝ := scale h * K (2*h) s

lemma scale_pos (h : ℕ) : 0 < scale h := div_pos (Cpos (by omega)) (Kpos _)

lemma Lzero (h : ℕ) : L h 0 = C (2*h) h :=
  div_mul_cancel₀ _ (Kpos _).ne'

lemma Lrec (h s : ℕ) :
    (2*(h:ℝ) + s + 2) * L h (s+2) = (2*(h:ℝ) - s) * L h s := by
  have hr := Krec (2*h) s
  push_cast at hr
  unfold L
  rw [mul_left_comm, hr, mul_left_comm]

lemma Lbase (h : ℕ) : (2*(h:ℝ)+1)*(L h 0 - L h 1) ≤ (1/2:ℝ)*L h 0 := by
  have h₀ := Kbase (2*h)
  push_cast at h₀
  unfold L
  rw [← mul_sub, mul_left_comm, mul_left_comm (1/2:ℝ)]
  exact mul_le_mul_of_nonneg_left h₀ (scale_pos h).le

lemma LFourier (h l : ℕ) (hl : 0 < l) :
    2 * (∑ j ∈ range h, L h (2*j+1) ^ l) ≤
      L h 0 ^ l + 2 * (∑ j ∈ range h, L h (2*(j+1)) ^ l) := by
  have hp := pow_nonneg (scale_pos h).le l
  have hu := mul_le_mul_of_nonneg_left (Fourier h l hl) hp
  simp only [L, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm, mul_left_comm (2:ℝ), ← mul_add]
  exact hu

def B (h j : ℕ) := C (2*h-1) (h+j)

lemma Brec {h j : ℕ} (hj : j < h) :
    ((h:ℝ)+j+1)*B h (j+1) = ((h:ℝ)-j-1)*B h j := by
  have hc := Crec (n:=2*h-1) (k:=h+j) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 2*h)] at hc
  push_cast at hc
  unfold B
  rw [← Nat.add_assoc, hc]
  ring

lemma Leven (h j : ℕ) (hj : j ≤ h) :
    L h (2*j) = C (2*h) (h+j) := by
  induction j with
  | zero => simpa using Lzero h
  | succ j ih =>
    have hf := Lrec h (2*j)
    have hc := Crec (n:=2*h) (k:=h+j) (by omega)
    push_cast at hf hc
    rw [ih (by omega)] at hf
    rw [show 2*(j+1) = 2*j + 2 by omega, ← Nat.add_assoc]
    apply mul_left_cancel₀ (by positivity : (2*(h:ℝ)+2*j+2) ≠ 0)
    linarith

def F (n s : ℝ) := (2*n-1)/n * (1+s^2/(2*n*(n+1)))

lemma Fbase (n : ℝ) (hn : 0 < n) :
    (n+1)*F n 1 ≤ 2*n+1 := by
  unfold F
  field_simp
  nlinarith

/-- Sharp cancellation in the comparison of successive half-integer samples. -/
lemma Fstep (n s : ℝ) (hn : 1 ≤ n) (hs : 0 ≤ s) :
    (n+s+2) * (n-s-1) * F n (s+2) ≤ (n-s) * (n+s+1) * F n s := by
  have hpos : 0 < n := by linarith
  have hx : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hpos.le
  have hcmp : (n+s+2) * (n-s-1) * (1 + (s+2)^2/(2*n*(n+1))) ≤
      (n-s) * (n+s+1) * (1 + s^2/(2*n*(n+1))) := by
    field_simp
    nlinarith [show 0 ≤ (2*s+2)*(s^2+2*(s+1)*(s+2)) by positivity]
  unfold F
  rw [mul_left_comm, mul_left_comm ((n-s)*(n+s+1))]
  exact mul_le_mul_of_nonneg_left hcmp hx

lemma Fnext {n s u v u' v' : ℝ} (hn : 1 ≤ n) (hs : 0 ≤ s) (he : s ≤ n) (hv : 0 ≤ v)
    (hu : (n+s+2)*u' = (n-s)*u) (hw : (n+s+1)*v' = (n-s-1)*v)
    (h : F n s * v ≤ u) : F n (s+2) * v' ≤ u' := by
  have hp : 0 < n := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+s+2)*(n+s+1))
  calc
    _ = (n+s+2)*F n (s+2) * ((n+s+1)*v') := by ring
    _ = (n+s+2)*(n-s-1)*F n (s+2) * v := by rw [hw]; ring
    _ ≤ (n-s)*(n+s+1)*F n s * v := mul_le_mul_of_nonneg_right (Fstep n s hn hs) hv
    _ = (n-s)*(n+s+1)*(F n s * v) := by ring
    _ ≤ (n-s)*(n+s+1)*u := mul_le_mul_of_nonneg_left h
      (mul_nonneg (sub_nonneg.mpr he) (by positivity))
    _ = (n+s+2)*(n+s+1)*u' := by rw [mul_comm (n-s), mul_assoc, ← hu]; ring

lemma Lodd {h j : ℕ} (hj : j < h) :
    F (2*(h:ℝ)) (2*j+1) * B h j ≤ L h (2*j+1) := by
  have hh : 0 < h := by omega
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have h₀ := Lbase h
    rw [Lzero, Ccenter hh] at h₀
    unfold B
    rw [Nat.add_zero]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(h:ℝ)+1)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (Fbase (2*(h:ℝ)) (by positivity)) (Cnonneg _ _)).trans ?_
    linarith
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    push_cast
    rw [show 2*((j:ℝ)+1)+1 = 2*j+1+2 by ring]
    have hs : (j:ℝ)+1 ≤ h := by exact_mod_cast (show j+1 ≤ h by omega)
    have hr := Lrec h (2*j+1)
    push_cast at hr
    exact Fnext (by linarith) (by positivity) (by linarith)
      (show 0 ≤ B h j from Cnonneg _ _) hr (by linarith [Brec (show j<h by omega)])
      (ih (by omega))


lemma pair_power {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hv : 0 ≤ v)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a * (x^l - y^l) ≤ (l:ℝ)*v*(x^l + y^l) := by
  have hxy : y ≤ x := sub_nonneg.mp (by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_zero, h]
    positivity)
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (x+y)*(x^l+y^l) ≤ 2*(x^(l+1)+y^(l+1)) := by
      have h' := mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy l))
      rw [pow_succ, pow_succ]
      linarith only [h']
    have hi := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have he := congrArg (fun t : ℝ => t*(x^l+y^l)) h
    have hj := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    push_cast
    rw [pow_succ, pow_succ] at hj ⊢
    linarith only [hi,he,hj]

lemma sum_shift_zero (w f : ℕ → ℝ) (h : ℕ) (wh : w h = 0) (f0 : f 0 = 0) :
    (∑ j ∈ range h, f (j+1)*w (j+1)) = ∑ j ∈ range h, f j*w j := by
  have ha := sum_range_succ (fun j => f j*w j) h
  rw [sum_range_succ', f0, wh, mul_zero, zero_mul, add_zero, add_zero] at ha
  exact ha

/-- Summation by parts on the positive half of the odd row. -/
lemma variance (h l : ℕ) (hh : 0 < h) (hl : 0 < l) :
    max (l:ℝ) (2*(h:ℝ)-l) * (∑ j ∈ range h, B h j ^ l) ≤
      ∑ j ∈ range h, ((l:ℝ)*(2*j+1)^2) * B h j ^ l := by
  let w (j : ℕ) := B h j ^ l
  have hw (j : ℕ) : 0 ≤ w j := pow_nonneg (Cnonneg _ _) _
  have wh : w h = 0 := by
    simp only [w, B, C, Nat.choose_eq_zero_of_lt (by omega : 2*h-1 < h+h), Nat.cast_zero,
      zero_pow hl.ne']
  have h₁ := sum_shift_zero w (fun j => (j:ℝ)) h wh (by simp)
  have h₂ := sum_shift_zero w (fun j => (j:ℝ)^2) h wh (by simp)
  push_cast at h₁ h₂
  have hlocal (j : ℕ) (hj : j ∈ range h) :
      2*(h:ℝ)*w j - (l:ℝ)*w j - (l:ℝ)*(2*j+1)^2*w j ≤
        2*(h:ℝ)*(((j:ℝ)+1)*w (j+1) - (j:ℝ)*w j) +
        2*(l:ℝ)*(((j:ℝ)+1)^2*w (j+1) - (j:ℝ)^2*w j) := by
    rw [mem_range] at hj
    have hi := pair_power (show 0 ≤ B h j from Cnonneg _ _)
      (show 0 ≤ B h (j+1) from Cnonneg _ _) (show 0 < (h:ℝ) by positivity)
      (show 0 ≤ (j:ℝ)+1 by positivity) (by linarith [Brec hj]) l
    have hj' := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*((j:ℝ)+1) by positivity)
    unfold w
    linarith only [hj']
  have hs := Finset.sum_le_sum hlocal
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, h₁, h₂, sub_self, mul_zero,
    add_zero] at hs
  change max (l:ℝ) (2*(h:ℝ)-l) * (∑ j ∈ range h, w j) ≤
    ∑ j ∈ range h, ((l:ℝ)*(2*j+1)^2)*w j
  rcases le_total (2*(h:ℝ) - l) l with he | he
  · rw [max_eq_left he, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right ?_ (hw j))
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [(Nat.cast_nonneg (α:=ℝ) j)])
  · rw [max_eq_right he]
    linarith only [hs]

def D (n l : ℕ) : ℝ := ∑ i ∈ range (n+1), C n i ^ l

lemma Dodd (h l : ℕ) (hh : 0 < h) :
    D (2*h-1) l = 2 * (∑ j ∈ range h, B h j ^ l) := by
  unfold D B
  rw [show 2*h-1+1 = h+h by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i => C (2*h-1) i ^ l) h, two_mul (∑ j ∈ range h, C (2*h-1) (h+j) ^ l)]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  rw [mem_range] at hj
  rw [show h-1-j = 2*h-1-(h+j) by omega, Csymm (by omega : h+j ≤ 2*h-1)]

lemma Deven (h l : ℕ) :
    D (2*h) l = L h 0 ^ l + 2 * (∑ j ∈ range h, L h (2*(j+1)) ^ l) := by
  unfold D
  rw [show 2*h+1 = h+(h+1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ' (fun j => C (2*h) (h+j) ^ l) h,
    ← Finset.sum_range_reflect (fun i => C (2*h) i ^ l) h]
  have hf : (∑ j ∈ range h, C (2*h) (h-1-j) ^ l) =
      ∑ j ∈ range h, C (2*h) (h+(j+1)) ^ l := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [show h-1-j = 2*h-(h+(j+1)) by omega, Csymm (by omega : h+(j+1) ≤ 2*h)]
  have he : (∑ j ∈ range h, C (2*h) (h+(j+1)) ^ l) =
      ∑ j ∈ range h, L h (2*(j+1)) ^ l := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [Leven _ _ (by omega)]
  rw [hf, he, Nat.add_zero, Lzero]
  ring

lemma lift_one {n s b u : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hu : F n s * b ≤ u) (l : ℕ) :
    ((2*n-1)/n)^l * (b^l + ((l:ℝ)*s^2*b^l) / (2*n*(n+1))) ≤ u^l := by
  have hn' : 0 < n := by linarith
  have hα : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hn'.le
  have hβ : 0 ≤ s^2/(2*n*(n+1)) := by positivity
  have hf : 0 ≤ F n s := mul_nonneg hα (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hf hb) hu l)
  unfold F
  rw [mul_pow, mul_pow, mul_assoc (((2*n-1)/n)^l)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hα l)
  have hx := one_add_mul_le_pow (show -2 ≤ s^2/(2*n*(n+1)) by linarith) l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (pow_nonneg hb l))
  exact le_of_eq (by ring)

lemma lift_all (h l : ℕ) (hh : 0 < h) (hl : 0 < l) :
    let n := 2*(h:ℝ)
    ((2*n-1)/n)^l * (1 + max (l:ℝ) (n-l) / (2*n*(n+1))) *
      D (2*h-1) l ≤ D (2*h) l := by
  let n := 2*(h:ℝ)
  have hp : 1 ≤ n := by
    have : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    unfold n
    linarith
  have hn : 0 < n := by linarith
  have ha : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hn.le
  have hd : 0 < 2*n*(n+1) := by positivity
  dsimp only
  rw [Deven, Dodd _ _ hh]
  refine le_trans ?_ (LFourier h l hl)
  have hs := Finset.sum_le_sum (s:=range h) (fun j hj =>
    lift_one hp (show 0 ≤ B h j from Cnonneg _ _) (Lodd (Finset.mem_range.mp hj)) l)
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_div] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  have hvar := variance h l hh hl
  have hg := div_le_div_of_nonneg_right hvar hd.le
  have hi := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 2*((2*n-1)/n)^l by positivity)
  unfold n at hi ⊢
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

theorem lower (r l : ℕ) (ho : Odd r) (hl : 0 < l) :
    ((2*(r:ℝ)+1)/((r:ℝ)+1))^l * (1 + max (l:ℝ) ((r:ℝ)+1-l) / (2*((r:ℝ)+1)*((r:ℝ)+2))) *
      (∑ i ∈ range (r+1), (r.choose i : ℝ)^l) ≤
      ∑ i ∈ range (r+2), ((r+1).choose i : ℝ)^l := by
  obtain ⟨j, rfl⟩ := ho
  have hu := lift_all (j+1) l (by omega) hl
  change _ * D (2*j+1) l ≤ D (2*j+1+1) l
  dsimp only at hu
  rw [show 2*(j+1)-1 = 2*j+1 by omega, show 2*(j+1) = 2*j+1+1 by omega] at hu
  push_cast at hu ⊢
  convert hu using 1
  ring_nf

/-- Exact partial sums for the two finite families, by descending factorials. -/
def tsum (m l : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tsum m l k + (m.descFactorial k / k.factorial) ^ l

lemma tsum_cast (m l k : ℕ) :
    (tsum m l k : ℝ) = ∑ i ∈ range k, (m.choose i : ℝ)^l := by
  induction k with
  | zero => simp [tsum]
  | succ k ih =>
    rw [tsum, Nat.cast_add, Nat.cast_pow, ih, Finset.sum_range_succ,
      ← Nat.choose_eq_descFactorial_div_factorial]

def finiteTest (r l : ℕ) :=
  tsum (3*r+1) l (r+2) * tsum r l (r+1) < tsum (3*r+1) l (r+1) * tsum (r+1) l (r+2)

set_option maxHeartbeats 600000 in
lemma small4 (r : ℕ) (ho : Odd r) (hr : r < 39) : finiteTest r 4 := by
  obtain ⟨j, rfl⟩ := ho
  have hj : j ≤ 18 := by omega
  interval_cases j <;> unfold finiteTest <;> decide +kernel

set_option maxHeartbeats 300000 in
lemma small5 (r : ℕ) (ho : Odd r) (hr : r < 15) : finiteTest r 5 := by
  obtain ⟨j, rfl⟩ := ho
  have hj : j ≤ 6 := by omega
  interval_cases j <;> unfold finiteTest <;> decide +kernel

def ratio (r : ℕ) : ℝ := (2*(r:ℝ)+1)/((r:ℝ)+1)

lemma ratio_ge (r : ℕ) : 1 ≤ ratio r := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α:=ℝ) r)]

lemma ratio_pos (r : ℕ) : 0 < ratio r := lt_of_lt_of_le zero_lt_one (ratio_ge _)

lemma exp_growth {l : ℕ} (hl : 6 ≤ l) {t : ℝ} (ht : 15/8 ≤ t) :
    7*(l:ℝ) ≤ t ^ l := by
  induction l, hl using Nat.le_induction with
  | base =>
    have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/8) ht 6
    norm_num at hg ⊢
    exact le_trans (by norm_num) hg
  | succ l hl ih =>
    have hl' : (6:ℝ) ≤ l := by exact_mod_cast hl
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact le_trans (by linarith)
      (mul_le_mul ih ht (by norm_num : (0:ℝ) ≤ 15/8) (by positivity))

lemma coeff6 {r l : ℕ} (hr : 1 ≤ r) (hl : 6 ≤ l) :
    3*(l:ℝ)*((r:ℝ)+2) <
      ratio r ^ l * (1-(1/2:ℝ)^l) * max (l:ℝ) ((r:ℝ)+1-l) := by
  have ha : 0 < (l:ℝ) := by positivity
  have hp : 0 ≤ ratio r := (ratio_pos r).le
  have hq : 63/64 ≤ 1-(1/2:ℝ)^l := by
    have hc := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
    linarith
  by_cases hb : 7 ≤ r
  · have hr' : (7:ℝ) ≤ r := by exact_mod_cast hb
    have ht : (15:ℝ)/8 ≤ ratio r := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hk : ((r:ℝ)+1)/2 ≤ max (l:ℝ) ((r:ℝ)+1-l) := by
      linarith [le_max_left (l:ℝ) ((r:ℝ)+1-l), le_max_right (l:ℝ) ((r:ℝ)+1-l)]
    have hw := mul_le_mul (exp_growth hl ht) hq (by norm_num : (0:ℝ) ≤ 63/64)
      (pow_nonneg hp l)
    refine lt_of_lt_of_le ?_ (mul_le_mul hw hk (by positivity)
      (mul_nonneg (pow_nonneg hp _) (by linarith)))
    nlinarith [mul_pos ha (show (0:ℝ) < r - 6 by linarith)]
  · have hb' : r ≤ 6 := by omega
    have ht : 3*((r:ℝ)+2) < ratio r ^ 6 * (63/64) := by
      interval_cases r <;> norm_num [ratio]
    have hw := mul_le_mul (pow_le_pow_right₀ (ratio_ge r) hl) hq
      (by norm_num : (0:ℝ) ≤ 63/64) (pow_nonneg hp l)
    refine lt_of_lt_of_le ?_ (mul_le_mul hw (le_max_left (l:ℝ) ((r:ℝ)+1-l))
      ha.le (mul_nonneg (pow_nonneg hp _) (by linarith)))
    linarith only [mul_lt_mul_of_pos_right ht ha]

lemma coeff {r l : ℕ} (hr : 1 ≤ r)
    (he : (l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l) :
    3*(l:ℝ)*((r:ℝ)+2) <
      ratio r ^ l * (1-(1/2:ℝ)^l) * max (l:ℝ) ((r:ℝ)+1-l) := by
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · have hh : (39:ℝ) ≤ r := by exact_mod_cast h
    have ht : (79:ℝ)/40 ≤ ratio r := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 4)
      (by norm_num : (0:ℝ) ≤ 1-(1/2:ℝ)^4)
    norm_num only [Nat.cast_ofNat] at hq ⊢
    refine lt_of_lt_of_le ?_ (mul_le_mul hq (le_max_right (4:ℝ) ((r:ℝ)+1-4))
      (by linarith) (by linarith only [hq]))
    linarith
  · have hh : (15:ℝ) ≤ r := by exact_mod_cast h
    have ht : (31:ℝ)/16 ≤ ratio r := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 5)
      (by norm_num : (0:ℝ) ≤ 1-(1/2:ℝ)^5)
    norm_num only [Nat.cast_ofNat] at hq ⊢
    refine lt_of_lt_of_le ?_ (mul_le_mul hq (le_max_right (5:ℝ) ((r:ℝ)+1-5))
      (by linarith) (by linarith only [hq]))
    linarith
  · exact coeff6 hr h

/-- Ratio of the preceding binomial entry to the current one, with zero at index zero. -/
def back (r i : ℕ) : ℝ := (i:ℝ)/(3*(r:ℝ)+2-i)
def weight (r l i : ℕ) : ℝ := C (3*r+1) i ^ l
def prev (r l i : ℕ) : ℝ := back r i ^ l * weight r l i
def gap (r i : ℕ) : ℝ := (r:ℝ)+1-i

lemma weight_nonneg (r l i : ℕ) : 0 ≤ weight r l i := pow_nonneg (Cnonneg _ _) _

lemma gap_nonneg {r i : ℕ} (hi : i ≤ r) : 0 ≤ gap r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold gap
  linarith

lemma back_bounds {r i : ℕ} (hi : i ≤ r) : 0 ≤ back r i ∧ back r i ≤ 1/2 := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  unfold back
  exact ⟨by positivity, (div_le_iff₀ hd).2 (by linarith)⟩

lemma prev_succ {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    prev r l (i+1) = weight r l i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-(i+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hc := Crec (n:=3*r+1) (k:=i) (by omega)
  push_cast at hc
  unfold prev weight back
  rw [← mul_pow]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  linarith only [hc]

lemma next_weight (r l : ℕ) : weight r l (r+1) = ratio r ^ l * weight r l r := by
  have hc := Crec (n:=3*r+1) (k:=r) (by omega)
  push_cast at hc
  unfold weight ratio
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [hc]

lemma loss {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    2*((r:ℝ)+1)*(1 - (ratio r * back r i)^l) ≤ 3*(l:ℝ)*gap r i := by
  have hx : 0 ≤ ratio r * back r i := mul_nonneg (ratio_pos _).le (back_bounds hi).1
  have hp := one_add_mul_le_pow (show -2 ≤ ratio r * back r i - 1 by linarith) l
  rw [show 1 + (ratio r * back r i - 1) = ratio r * back r i by ring] at hp
  have hy : 2*((r:ℝ)+1)*(1-ratio r * back r i) ≤ 3*gap r i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hd' : 0 < (r:ℝ)*3+2-i := by linarith
    unfold ratio back gap
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1-i by linarith)
      (show 0 ≤ 3*((r:ℝ)-i)+2 by linarith)]
  have hi₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  have hi₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [hi₁,hi₂]

def total (r l : ℕ) := ∑ i ∈ range (r+1), weight r l i
def spread (r l : ℕ) := ∑ i ∈ range (r+1), gap r i * weight r l i

lemma total_pos (r l : ℕ) : 0 < total r l := by
  refine Finset.sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨0, mem_range.mpr (by omega), ?_⟩
  simp [weight, C]

lemma shift_prev (r l : ℕ) (hl : 0 < l) (f : ℕ → ℝ) :
    (∑ i ∈ range (r+1), f i * prev r l i) =
    ∑ i ∈ range r, f (i+1) * weight r l i := by
  rw [sum_range_succ']
  have hz : prev r l 0 = 0 := by simp [prev, back, zero_pow hl.ne']
  rw [hz, mul_zero, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [prev_succ (Finset.mem_range.mp hi).le]

lemma total_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), prev r l i) = total r l - weight r l r := by
  have ha := shift_prev r l hl (fun _ => 1)
  simp only [one_mul] at ha
  unfold total
  rw [ha, sum_range_succ, add_sub_cancel_right]

lemma spread_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), gap r i * prev r l i) = spread r l - total r l := by
  unfold total spread
  rw [shift_prev r l hl, ← sum_sub_distrib, sum_range_succ]
  have hz : gap r r = 1 := by unfold gap; ring
  rw [hz, one_mul, sub_self, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  unfold gap
  push_cast
  ring

/-- The weighted first moment is bounded by the exact geometric majorant. -/
lemma spread_le (r l : ℕ) (hl : 0 < l) :
    (1-(1/2:ℝ)^l) * spread r l ≤ total r l := by
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      gap r i * prev r l i ≤ (1/2:ℝ)^l * (gap r i * weight r l i) := by
    have hi' : i ≤ r := by simpa using hi
    have hp := pow_le_pow_left₀ (back_bounds hi').1 (back_bounds hi').2 l
    unfold prev
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (gap_nonneg hi') (weight_nonneg _ _ _))
  have hs := Finset.sum_le_sum he
  rw [spread_prev r l hl, ← Finset.mul_sum] at hs
  change spread r l - total r l ≤ (1/2:ℝ)^l * spread r l at hs
  linarith

lemma loss_sum (r l : ℕ) (hl : 0 < l) :
    2*((r:ℝ)+1)*(total r l + weight r l (r+1) - ratio r ^ l * total r l) ≤
      3*(l:ℝ)*spread r l := by
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) :
      2*((r:ℝ)+1)*(weight r l i - ratio r ^ l * prev r l i) ≤
        3*(l:ℝ)*(gap r i * weight r l i) := by
    have hx := mul_le_mul_of_nonneg_right (loss (show i ≤ r by simpa using hi) l)
      (weight_nonneg r l i)
    rw [mul_pow] at hx
    unfold prev
    linarith only [hx]
  have hs := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, total_prev r l hl,
    ← Finset.mul_sum] at hs
  rw [next_weight]
  change 2*((r:ℝ)+1)*(total r l - ratio r ^ l * (total r l - weight r l r)) ≤
    3*(l:ℝ)*spread r l at hs
  linarith only [hs]

lemma gain {a b t q k m s d w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hk : 0 ≤ k) (hs : 0 < s)
    (hc : k*b < t*q*m) (hw : q*w ≤ s)
    (hd : 2*a*(d - t*s) ≤ k*w) :
    d < t*(1+m/(2*a*b))*s := by
  have hx : 2*a*b*q*(d-t*s) < t*q*m*s := by
    calc
      _ = b*q*(2*a*(d-t*s)) := by ring
      _ ≤ b*q*(k*w) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = k*b*(q*w) := by ring
      _ ≤ k*b*s := mul_le_mul_of_nonneg_left hw (by positivity)
      _ < _ := mul_lt_mul_of_pos_right hc hs
  have hy : 2*a*b*(d-t*s) < t*m*s := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [hx]
  have hz := (lt_div_iff₀ (by positivity : 0 < 2*a*b)).mpr
    (show (d-t*s)*(2*a*b) < t*m*s by linarith only [hy])
  calc
    d = (d-t*s) + t*s := by ring
    _ < (t*m*s)/(2*a*b) + t*s := by linarith only [hz]
    _ = t*(1+m/(2*a*b))*s := by ring

lemma upper_all (r l : ℕ) (hr : 1 ≤ r)
    (he : (l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l) :
    total r l + weight r l (r+1) <
      ratio r ^ l * (1 + max (l:ℝ) ((r:ℝ)+1-l) / (2*((r:ℝ)+1)*((r:ℝ)+2))) *
      total r l := by
  have hl : 0 < l := by omega
  have hq : 0 < 1-(1/2:ℝ)^l := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hl.ne')
  exact gain (by positivity) (by positivity) hq (by positivity) (total_pos _ _)
    (coeff hr he) (spread_le r l hl) (loss_sum r l hl)

lemma upper (r l : ℕ) (hr : 1 ≤ r)
    (he : (l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l) :
    (∑ i ∈ range (r+2), ((3*r+1).choose i : ℝ)^l) <
      ((2*(r:ℝ)+1)/((r:ℝ)+1))^l * (1 + max (l:ℝ) ((r:ℝ)+1-l) / (2*((r:ℝ)+1)*((r:ℝ)+2))) *
      (∑ i ∈ range (r+1), ((3*r+1).choose i : ℝ)^l) := by
  rw [sum_range_succ]
  exact upper_all r l hr he

lemma cmp {a b c d t : ℝ} (h₁ : b < t*a) (h₂ : t*c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    b*c < a*d := by
  calc
    _ < t*a*c := mul_lt_mul_of_pos_right h₁ hc
    _ = a*(t*c) := by ring
    _ ≤ a*d := mul_le_mul_of_nonneg_left h₂ ha

/-- The next sequence value is strictly smaller whenever the index is odd. -/
theorem odd_strict (l r : ℕ) (hl : 4 ≤ l) (hr : 1 ≤ r) (ho : Odd r) :
    (∑ i ∈ range (r+2), (3*r+1).choose i ^ l) * (∑ i ∈ range (r+1), r.choose i ^ l) <
      (∑ i ∈ range (r+1), (3*r+1).choose i ^ l) * (∑ i ∈ range (r+2), (r+1).choose i ^ l) := by
  suffices h : (∑ i ∈ range (r+2), ((3*r+1).choose i : ℝ)^l) *
      (∑ i ∈ range (r+1), (r.choose i : ℝ)^l) <
      (∑ i ∈ range (r+1), ((3*r+1).choose i : ℝ)^l) *
      (∑ i ∈ range (r+2), ((r+1).choose i : ℝ)^l) by exact_mod_cast h
  by_cases he : ((l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l)
  · refine cmp (upper r l hr he) (lower r l ho (by omega)) ?_ ?_
    · exact sum_nonneg (fun i _ => by positivity)
    · exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  · have htest : finiteTest r l := by
      rcases (show l = 4 ∨ l = 5 by omega) with rfl | rfl
      · exact small4 r ho (by omega)
      · exact small5 r ho (by omega)
    unfold finiteTest at htest
    have ht := (Nat.cast_lt (α := ℝ)).mpr htest
    simpa only [Nat.cast_mul, tsum_cast] using ht

end
end OddGP

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.H2 := OddGP.odd_strict
