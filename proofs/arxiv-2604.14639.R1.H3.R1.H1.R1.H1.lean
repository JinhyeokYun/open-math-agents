import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H1_R1
import Mathlib

/-!
A weighted adjacent-row estimate for Byun and Poznanović's Conjecture 1.1(c).
The coefficient is clipped so that the far tails and the central region
can be bounded separately before a single telescoping sum.
-/

namespace ModeArithmetic

private lemma raised (l k : ℕ) (hk : 0 < k) (hkl : k ≤ l) (t : ℝ) (ht : 0 ≤ t) :
    (1 + (l : ℝ) * t / k) ^ k ≤ (1 + t) ^ l := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (1 : ℝ) ≤ l / (k : ℝ) := by
    rw [one_le_div hp]
    exact_mod_cast hkl
  have hl := one_add_mul_self_le_rpow_one_add (show -1 ≤ t by linarith) hc
  rw [div_mul_eq_mul_div] at hl
  have h := pow_le_pow_left₀ (by positivity) hl k
  rwa [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hp.ne', Real.rpow_natCast] at h

private lemma neg_exp (l : ℕ) (hl : 4 ≤ l) (t : ℝ) (ht : 0 ≤ t) :
    1 + (l : ℝ)*t + 3/8*((l : ℝ)*t)^2 ≤ (1+t)^l := by
  apply le_trans _ (raised l 4 (by decide) hl t ht)
  norm_num
  have h : 0 ≤ (l : ℝ)*t := by positivity
  nlinarith only [pow_nonneg h 3, pow_nonneg h 4]

private lemma pos_exp (l : ℕ) (hl : 2 ≤ l) (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hx : l*t ≤ 2) :
    1 - (l : ℝ)*t + 1/6*((l : ℝ)*t)^2 ≤ (1-t)^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num; nlinarith [sq_nonneg t]
  | succ l hl ih =>
    push_cast at hx
    have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have h' : l*t ≤ 2 := by linarith
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih h') (sub_nonneg.mpr hs))
    push_cast
    have hc : 0 ≤ 4*(l : ℝ) - 1 - l^2*t := by
      nlinarith [mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ l)]
    nlinarith only [mul_nonneg hc (sq_nonneg t)]

private lemma tail_exp (l : ℕ) (hl : 4 ≤ l) (t : ℝ) (ht : 0 ≤ t)
    (hx : 5 ≤ l*t ∨ 6 ≤ l ∧ 4 ≤ l*t) :
    4*(1+(l : ℝ)*t) ≤ (1+t)^l := by
  rcases hx with hx | ⟨hl', hx⟩
  · apply le_trans _ (raised l 4 (by decide) hl t ht)
    norm_num
    have hz : 0 ≤ (l:ℝ)*t - 5 := sub_nonneg.mpr hx
    nlinarith only [hz, sq_nonneg ((l:ℝ)*t - 5), pow_nonneg hz 3, pow_nonneg hz 4]
  · apply le_trans _ (raised l 6 (by decide) hl' t ht)
    norm_num
    have hz : 0 ≤ (l:ℝ)*t - 4 := sub_nonneg.mpr hx
    nlinarith only [hz, sq_nonneg ((l:ℝ)*t - 4), pow_nonneg hz 3, pow_nonneg hz 4,
      pow_nonneg hz 5, pow_nonneg hz 6]

/-- The clipped fraction of the flux assigned to the unshifted term. -/
noncomputable def flux (h z : ℝ) : ℝ :=
  max (h+1/4) (min 3 (1+z))

private lemma flux_upper (h z : ℝ) (hh : h ≤ 1/2) : flux h z ≤ 3 :=
  max_le (by linarith) (min_le_left _ _)

private lemma flux_floor (h z : ℝ) : 1/4 ≤ flux h (z+h) - h := by
  have : h+1/4 ≤ flux h (z+h) := le_max_left _ _
  linarith

private lemma flux_line (h z : ℝ) (_hh : h ≤ 1/2)
    (hz : h+1/4 ≤ 1+z) (hw : z ≤ 1) :
    flux h z = 1+z := by
  unfold flux
  rw [min_eq_right (by linarith), max_eq_right hz]

private lemma flux_line' (h z : ℝ) (hh : h ≤ 1/2) (hw : z ≤ 1) :
    1+z ≤ flux h (z+h) - h := by
  unfold flux
  rw [min_eq_right (by linarith)]
  linarith [le_max_right (h+1/4) (1+(z+h))]

/-- Room to keep the coefficient affine throughout the central region. -/
def Margin (a h : ℝ) (l : ℕ) : Prop :=
  h ≤ 1/2 ∧
  (40 ≤ (3-4*h)*(a+1) ∨ 6 ≤ l ∧ 32 ≤ (3-4*h)*(a+1))

private lemma central_left (a x : ℝ) (ha : 15 ≤ a) (_hx : 0 ≤ x) (h5 : x ≤ 5) :
    a+1 ≤ (1-2*x/(a+1))*(1+x+3/8*x^2)+(a+2*x/(a+1))*(1-x/a) := by
  have p : 0 < a := by linarith
  have c : 0 ≤ 3/8*(1-2*x/(a+1)) - 2/a := by
    have u : 2*x/(a+1) ≤ 5/8 := by rw [div_le_iff₀ (by linarith : 0 < a+1)]; linarith
    have v : 2/a ≤ 2/15 := by rw [div_le_iff₀ p]; linarith
    linarith
  have e : (1-2*x/(a+1))*(1+x+3/8*x^2)+(a+2*x/(a+1))*(1-x/a) =
      a+1 + (3/8*(1-2*x/(a+1)) - 2/a)*x^2 := by
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg c (sq_nonneg x))


private lemma point_left (a h t : ℝ) (l : ℕ) (ha : 15 ≤ a) (hl : 4 ≤ l)
    (hm : Margin a h l) (ht : 0 ≤ t) (ht' : t ≤ a) :
    let z := -2*((l:ℝ)*t)/(a+1)
    a+1 ≤ (flux h (z+h)-h)*(1+t)^l+(a+1-flux h z)*(1-t/a)^l := by
  intro z
  let x := (l:ℝ)*t
  have p : 0 < a := by linarith
  have bp : 0 < a+1 := by linarith
  have ht0 : 0 ≤ 1-t/a := sub_nonneg.mpr ((div_le_one p).mpr ht')
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : z = - (2*x/(a+1)) := by unfold z x; ring
  have hz : z ≤ 0 := by rw [hn]; exact neg_nonpos.mpr (by positivity)
  have hlb : 1-x/a ≤ (1-t/a)^l := by
    have h1 := one_add_mul_le_pow (show -2 ≤ -(t/a) by linarith) l
    change 1 + (l:ℝ) * (-(t/a)) ≤ (1-t/a)^l at h1
    convert h1 using 1
    unfold x
    ring
  have hh := hm.1
  by_cases hc : h+1/4 ≤ 1+z ∧ x ≤ 5
  · rw [flux_line _ _ hh hc.1 (by linarith)]
    have H := flux_line' h z hh (by linarith)
    have H' : 1-2*x/(a+1) ≤ flux h (z+h)-h := by linarith
    rw [show a+1-(1+z)=a+2*x/(a+1) by linarith]
    refine le_trans (central_left _ _ ha hx hc.2) (add_le_add ?_ ?_)
    · have u : 2*x/(a+1) ≤ 5/8 := by rw [div_le_iff₀ bp]; linarith [hc.2]
      have w : 1+x+3/8*x^2 ≤ (1+t)^l := neg_exp l hl t ht
      exact (mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 1-2*x/(a+1))).trans
        (mul_le_mul_of_nonneg_right H' (by positivity))
    · exact mul_le_mul_of_nonneg_left hlb (by positivity)
  · have htail : 4*(1+x) ≤ (1+t)^l := by
      apply tail_exp l hl t ht
      by_cases h5 : 5 ≤ x
      · exact Or.inl h5
      have hh' : (3-4*h)*(a+1) < 8*x := by
        have hne : ¬ h+1/4 ≤ 1+z := fun hw => hc ⟨hw, by linarith⟩
        have : 1-h-1/4 < 2*x/(a+1) := by linarith
        linarith [(lt_div_iff₀ bp).mp this]
      rcases hm.2 with hw | ⟨hl', hw⟩
      · exact Or.inl (by change 5 ≤ x; linarith)
      · exact Or.inr ⟨hl', by change 4 ≤ x; linarith⟩
    have hu : flux h z ≤ 1 := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    have hlhs := mul_le_mul_of_nonneg_right (flux_floor h z) (show 0 ≤ (1+t)^l by positivity)
    have hrhs := mul_le_mul_of_nonneg_right (show a ≤ a+1-flux h z by linarith)
      (pow_nonneg ht0 l)
    have hsum : a*(1-x/a) = a-x := by field_simp
    linarith only [htail, hlhs, hrhs, hsum, mul_le_mul_of_nonneg_left hlb p.le]

private lemma pos_one (l : ℕ) (hl : 3 ≤ l) (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hx : l*t ≤ 1) :
    1 - (l : ℝ)*t + 2/7*((l : ℝ)*t)^2 ≤ (1-t)^l := by
  induction l, hl using Nat.le_induction with
    | base =>
      norm_num at hx ⊢
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-3*t by linarith)]
    | succ l hl ih =>
      push_cast at hx
      have h : (3 : ℝ) ≤ l := by exact_mod_cast hl
      have h' : l*t ≤ 1 := by linarith
      rw [pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih h') (sub_nonneg.mpr hs))
      push_cast
      have hc : 0 ≤ 3*(l : ℝ) - 2 - 2*l^2*t := by
        nlinarith [mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ l)]
      nlinarith only [mul_nonneg hc (sq_nonneg t)]

private lemma pos_two (l : ℕ) (hl : 2 ≤ l) (t : ℝ) (_ht : 0 ≤ t) (hs : t ≤ 1)
    (hx : l*t ≤ 2) :
    1 - (l : ℝ)*t + 1/4*((l : ℝ)*t)^2 ≤ (1-t)^l := by
  have h2 : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hh := one_add_mul_self_le_rpow_one_add (show -1 ≤ -t by linarith)
    (show (1:ℝ) ≤ l/2 by linarith)
  have h := pow_le_pow_left₀ (show 0 ≤ 1 + (l:ℝ)/2*(-t) by linarith) hh 2
  rw [← Real.rpow_mul_natCast (by linarith)] at h
  norm_num at h
  rw [sub_eq_add_neg (1:ℝ) t]
  apply le_trans _ h
  exact le_of_eq (by ring)

private lemma neg_six (l : ℕ) (hl : 6 ≤ l) (t : ℝ) (ht : 0 ≤ t) :
    1 + (l : ℝ)*t + (5/12+5/54*((l:ℝ)*t))*((l : ℝ)*t)^2 ≤ (1+t)^l := by
  apply le_trans _ (raised l 6 (by decide) hl t ht)
  norm_num
  have h : 0 ≤ (l : ℝ)*t := by positivity
  nlinarith only [pow_nonneg h 4, pow_nonneg h 5, pow_nonneg h 6]

private lemma tail_six (l : ℕ) (hl : 6 ≤ l) (t : ℝ) (ht : 0 ≤ t)
    (hx : 2 ≤ (l:ℝ)*t) : 28/5+4*((l:ℝ)*t-2) ≤ (1+t)^l := by
  apply le_trans _ (raised l 6 (by decide) hl t ht)
  norm_num
  have h : 0 ≤ (l : ℝ)*t-2 := sub_nonneg.mpr hx
  nlinarith only [h, pow_nonneg h 2, pow_nonneg h 3, pow_nonneg h 4,
    pow_nonneg h 5, pow_nonneg h 6]

private lemma right_coef (a x : ℝ) (ha : 7 ≤ a) (hx : 0 ≤ x) (_hz : x ≤ 2) :
    a+1 ≤ (1+2*x/(a+1))*(1-x+(if x≤1 then 2/7 else 1/4)*x^2)
      +(a-2*x/(a+1))*(1+x/a) := by
  have p : 0 < a := by linarith
  let c : ℝ := if x≤1 then 2/7 else 1/4
  have h2 : 0 ≤ c*(1+2*x/(a+1))-2/a := by
    unfold c
    split
    · have : 2/a ≤ 2/7 := by rw [div_le_iff₀ p]; linarith
      linarith [show 0 ≤ 2*x/(a+1) by positivity]
    · field_simp
      nlinarith
  have e : (1+2*x/(a+1))*(1-x+c*x^2)+(a-2*x/(a+1))*(1+x/a) =
      a+1 + (c*(1+2*x/(a+1)) - 2/a)*x^2 := by field_simp; ring
  change a+1 ≤ (1+2*x/(a+1))*(1-x+c*x^2)+(a-2*x/(a+1))*(1+x/a)
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg h2 (sq_nonneg x))

private lemma left_coef (a x : ℝ) (ha : 7 ≤ a) (hx : 0 ≤ x) (hz : x ≤ 2) :
    a+1 ≤ (1-2*x/(a+1))*(1+x+(5/12+5/54*x)*x^2)
      +(a+2*x/(a+1))*(1-x/a) := by
  have p : 0 < a := by linarith
  have c : 0 ≤ (5/12+5/54*x)*(1-2*x/(a+1))-2/a := by
    have hu : 2*x/(a+1) ≤ x/4 := by rw [div_le_iff₀ (show 0<a+1 by linarith)]; nlinarith
    have hw : 2/a ≤ 2/7 := by rw [div_le_iff₀ p]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 5/12+5/54*x),
      mul_nonneg hx (show 0 ≤ 2-x by linarith)]
  have e : (1-2*x/(a+1))*(1+x+(5/12+5/54*x)*x^2)+(a+2*x/(a+1))*(1-x/a) =
      a+1 + ((5/12+5/54*x)*(1-2*x/(a+1)) - 2/a)*x^2 := by field_simp; ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg c (sq_nonneg x))

private lemma tail_coef (a x : ℝ) (ha : 7 ≤ a) (hx : 2 ≤ x) :
    a+1 ≤ (39/40-4/(a+1))*(28/5+4*(x-2))+(a+4/(a+1))*(1-x/a) := by
  have p : 0 < a := by linarith
  field_simp
  let u := a-7
  have hu : 0 ≤ u := by unfold u; linarith
  let v := x-2
  have hv : 0 ≤ v := by unfold v; linarith
  rw [show a=u+7 by unfold u; ring, show x=v+2 by unfold v; ring]
  nlinarith only [hu,hv,mul_nonneg hu hv,pow_nonneg hu 2,mul_nonneg (pow_nonneg hu 2) hv]

private lemma positive_general (a h t v : ℝ) (l : ℕ) (ha : 7 ≤ a) (hl : 4 ≤ l)
    (hh : h ≤ 1/2) (hv : v ≤ 1/2) (hv' : h ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let z := 2*((l:ℝ)*t)/(a+1)
    a+1 ≤ (flux v (z+h)-h)*(1-t)^l+(a+1-flux v z)*(1+t/a)^l := by
  intro z
  let x := (l:ℝ)*t
  have p : 0 < a := by linarith
  have bp : 0 < a+1 := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have he : z = 2*x/(a+1) := rfl
  have hz : 0 ≤ z := by rw [he]; positivity
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hlb : 1+x/a ≤ (1+t/a)^l := by
    have h1 := one_add_mul_le_pow (show -2 ≤ t/a by linarith [show 0 ≤ t/a by positivity]) l
    rw [← mul_div_assoc] at h1
    exact h1
  have hu := flux_upper v z hv
  by_cases hc : x ≤ 2
  · have hz1 : z ≤ 1 := by rw [he, div_le_iff₀ bp]; linarith
    have heq := flux_line v z hv (by linarith) hz1
    have hh' : 1+2*x/(a+1) ≤ flux v (z+h)-h := by
      unfold flux
      rw [min_eq_right (by linarith)]
      linarith [le_max_right (v+1/4) (1+(z+h))]
    rw [show a+1-flux v z=a-2*x/(a+1) by linarith]
    refine le_trans (right_coef _ _ ha hx hc) (add_le_add ?_ ?_)
    · have w : 1-x+(if x≤1 then 2/7 else 1/4)*x^2 ≤ (1-t)^l := by
        split
        · exact pos_one l (by omega) t ht ht' (by assumption)
        · exact pos_two l (by omega) t ht ht' hc
      exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1+2*x/(a+1))).trans
        (mul_le_mul_of_nonneg_right hh' (pow_nonneg ht0 l))
    · exact mul_le_mul_of_nonneg_left hlb (by linarith)
  · have first := mul_nonneg (show 0 ≤ flux v (z+h)-h by
        have : v+1/4 ≤ flux v (z+h) := le_max_left _ _
        linarith) (pow_nonneg ht0 l)
    apply le_add_of_nonneg_of_le first
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlb (by linarith))
    by_cases h3 : x ≤ 3
    · have hz1 : z ≤ 3/4 := by rw [he, div_le_iff₀ bp]; linarith
      have heq := flux_line v z hv (by linarith) (by linarith)
      have hc' : a+1 ≤ (a-3/4)*(1+x/a) := by
        field_simp
        nlinarith [mul_nonneg (show 0 ≤ a-3/4 by linarith) (show 0 ≤ x-2 by linarith)]
      exact hc'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    by_cases h5 : x ≤ 5
    · have hz1 : z ≤ 5/4 := by rw [he, div_le_iff₀ bp]; linarith
      have heu : flux v z ≤ 1+5/4 := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      have hc' : a+1 ≤ (a-5/4)*(1+x/a) := by
        field_simp
        nlinarith [mul_nonneg (show 0 ≤ a-5/4 by linarith) (show 0 ≤ x-3 by linarith)]
      exact hc'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hc' : a+1 ≤ (a-2)*(1+x/a) := by
        field_simp
        nlinarith [mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ x-5 by linarith)]
      exact hc'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma negative_general (a h t : ℝ) (l : ℕ) (ha : 7 ≤ a) (hl : 6 ≤ l)
    (hh : h ≤ 1/40) (ht : 0 ≤ t) (ht' : t ≤ a) :
    let v := h+29/40-4/(a+1)
    let z := -2*((l:ℝ)*t)/(a+1)
    a+1 ≤ (flux v (z+h)-h)*(1+t)^l+(a+1-flux v z)*(1-t/a)^l := by
  intro v z
  let x := (l:ℝ)*t
  have p : 0 < a := by linarith
  have bp : 0 < a+1 := by linarith
  have ht0 : 0 ≤ 1-t/a := sub_nonneg.mpr ((div_le_one p).mpr ht')
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : z = - (2*x/(a+1)) := by unfold z x; ring
  have hz : z ≤ 0 := by rw [hn]; exact neg_nonpos.mpr (by positivity)
  have hlb : 1-x/a ≤ (1-t/a)^l := by
    have h1 := one_add_mul_le_pow (show -2 ≤ -(t/a) by linarith) l
    change 1 + (l:ℝ) * (-(t/a)) ≤ (1-t/a)^l at h1
    convert h1 using 1
    unfold x
    ring
  have hv : v+1/4 ≤ 1-4/(a+1) := by unfold v; linarith
  have hp : 4/(a+1) ≤ 1/2 := by rw [div_le_iff₀ bp]; linarith
  by_cases hc : x ≤ 2
  · have hh' : 2*x/(a+1) ≤ 4/(a+1) := div_le_div_of_nonneg_right (by linarith) bp.le
    have hf : flux v z = 1+z := by unfold flux; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    have H' : 1-2*x/(a+1) ≤ flux v (z+h)-h := by
      unfold flux
      rw [min_eq_right (by linarith)]
      linarith [le_max_right (v+1/4) (1+(z+h))]
    rw [show a+1-flux v z=a+2*x/(a+1) by linarith]
    refine le_trans (left_coef _ _ ha hx hc) (add_le_add ?_ ?_)
    · have w : 1+x+(5/12+5/54*x)*x^2 ≤ (1+t)^l := neg_six l hl t ht
      exact (mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 1-2*x/(a+1))).trans
        (mul_le_mul_of_nonneg_right H' (by positivity))
    · exact mul_le_mul_of_nonneg_left hlb (by positivity)
  · have hu : flux v z ≤ 1-4/(a+1) := by
      have hh' : 4/(a+1) ≤ 2*x/(a+1) := div_le_div_of_nonneg_right (by linarith) bp.le
      exact max_le hv ((min_le_right _ _).trans (by linarith))
    have hlhs : 39/40-4/(a+1) ≤ flux v (z+h)-h := by
      have w : v+1/4 ≤ flux v (z+h) := le_max_left _ _
      unfold v at *
      linarith
    have hrhs : a+4/(a+1) ≤ a+1-flux v z := by linarith
    refine le_trans (tail_coef a x ha (by linarith)) (add_le_add ?_ ?_)
    · have w : 28/5+4*(x-2) ≤ (1+t)^l := tail_six l hl t ht (by change 2 ≤ x; linarith)
      exact (mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 39/40-4/(a+1))).trans
        (mul_le_mul_of_nonneg_right hlhs (by positivity))
    · exact (mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ a+4/(a+1))).trans
        (mul_le_mul_of_nonneg_right hrhs (pow_nonneg ht0 l))

def Room (a h : ℝ) (l : ℕ) : Prop :=
  (15 ≤ a ∧ Margin a h l) ∨ (a < 15 ∧ 6 ≤ l ∧ h ≤ 1/40)

noncomputable def shift (a h : ℝ) : ℝ :=
  if 15 ≤ a then h else h+29/40-4/(a+1)

theorem pointwise (a h t : ℝ) (l : ℕ) (ha : 7 ≤ a) (hl : 4 ≤ l)
    (hm : Room a h l) (ht : -a ≤ t) (ht' : t ≤ 1) :
    let z := 2*((l:ℝ)*t)/(a+1)
    a+1 ≤ (flux (shift a h) (z+h)-h)*(1-t)^l+(a+1-flux (shift a h) z)*(1+t/a)^l := by
  rcases hm with ⟨ha', hm⟩ | ⟨ha', hl6, hh⟩
  · rw [shift,if_pos ha']
    rcases le_total 0 t with H | H
    · exact positive_general a h t h l ha hl hm.1 hm.1 le_rfl H ht'
    · have hw := point_left a h (-t) l ha' hl hm (by linarith) (by linarith)
      simpa only [mul_neg, neg_mul, neg_neg, neg_div, sub_eq_add_neg] using hw
  · rw [shift,if_neg ha'.not_ge]
    rcases le_total 0 t with H | H
    · have bp : 0 < a+1 := by linarith
      have le : 4/(a+1) ≤ 1/2 := by rw [div_le_iff₀ bp]; linarith
      have ge : 1/4 ≤ 4/(a+1) := by rw [le_div_iff₀ bp]; linarith
      exact positive_general a h t _ l ha hl (by linarith) (by linarith) (by linarith) H ht'
    · have hw := negative_general a h (-t) l ha hl6 hh (by linarith) (by linarith)
      simpa only [mul_neg, neg_mul, neg_neg, neg_div, sub_eq_add_neg] using hw

private lemma scaled (l k : ℕ) (hk : 0 < k) (hkl : k ≤ l) (t : ℝ)
    (ht : -1 ≤ t) (hz : -(k:ℝ) ≤ (l:ℝ)*t) :
    (1 + (l : ℝ) * t / k) ^ k ≤ (1 + t) ^ l := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (1 : ℝ) ≤ l / (k : ℝ) := by
    rw [one_le_div hp]
    exact_mod_cast hkl
  have hl := one_add_mul_self_le_rpow_one_add ht hc
  rw [div_mul_eq_mul_div] at hl
  have hw : 0 ≤ 1 + (l:ℝ)*t/k := by
    have : -1 ≤ (l:ℝ)*t/k := by rw [le_div_iff₀ hp]; linarith
    linarith
  have h := pow_le_pow_left₀ hw hl k
  rwa [← Real.rpow_mul_natCast (by linarith), div_mul_cancel₀ _ hp.ne', Real.rpow_natCast] at h

private lemma central_five (x : ℝ) (hlo : -1/4 ≤ x) (hhi : x ≤ 2) :
    6 ≤ (1+x/3)*(1-x/4)^4+(5-x/3)*(1+x/20)^4 := by
  have hz : 0 ≤ x+1/4 := by linarith
  have hv : 0 ≤ 2-x := by linarith
  have h : 0 ≤ 1/20 + 3/50*x - 273/16000*x^2 + 13/10000*x^3 := by
    nlinarith only [hz, pow_nonneg hz 3, mul_nonneg hz hv]
  nlinarith only [mul_nonneg (sq_nonneg x) h]

private lemma central_seven (x : ℝ) (hlo : -1/4 ≤ x) (hhi : x ≤ 2) :
    8 ≤ (1+x/4)*(1-x/3)^3+(7-x/4)*(1+x/21)^3 := by
  have hz : 0 ≤ x+1/4 := by linarith
  have hv : 0 ≤ 2-x := by linarith
  have h : 0 ≤ 2/21+20/441*x-86/9261*x^2 := by
    nlinarith only [hz, mul_nonneg hz hv]
  nlinarith only [mul_nonneg (sq_nonneg x) h]

private lemma tail_five (x : ℝ) (hx : x ≤ -1/4) :
    6 ≤ (1-1/12-1/1000)*(1-x/4)^4+(5+1/12)*(1+x/20)^4 := by
  have hz : 0 ≤ -x-1/4 := by linarith
  nlinarith only [hz, pow_nonneg hz 2, pow_nonneg hz 3, pow_nonneg hz 4]

private lemma tail_seven (x : ℝ) (hx : x ≤ -1/4) :
    8 ≤ (1-1/16-1/1000)*(1-x/3)^3+(7+1/16)*(1+x/21)^3 := by
  have hz : 0 ≤ -x-1/4 := by linarith
  nlinarith only [hz, pow_nonneg hz 2, pow_nonneg hz 3]

private lemma special_right (a h t v : ℝ) (l : ℕ)
    (ha : 5 ≤ a) (hv : 0 ≤ v) (hv' : v ≤ 3/4)
    (hh : h ≤ 1/1000) (ht : -a ≤ t) (ht' : t ≤ 1) (hx : 2 ≤ (l:ℝ)*t) :
    let z := 2*((l:ℝ)*t)/(a+1)
    a+1 ≤ (flux v (z+h)-h)*(1-t)^l+(a+1-flux v z)*(1+t/a)^l := by
  intro z
  let x := (l:ℝ)*t
  have x2 : 2 ≤ x := hx
  have p : 0 < a := by linarith
  have b : 0 < a+1 := by linarith
  have ht0 : -1 ≤ t/a := by rw [le_div_iff₀ p]; linarith
  have hlb : 1+x/a ≤ (1+t/a)^l := by
    have h1 := one_add_mul_le_pow (show -2 ≤ t/a by linarith) l
    rw [← mul_div_assoc] at h1
    exact h1
  have he : z = 2*x/(a+1) := rfl
  have xpos : 0 ≤ x := by linarith
  have nz : 0 ≤ z := by rw [he]; positivity
  have hu : flux v z ≤ 3 := max_le (by linarith) (min_le_left _ _)
  have first := mul_nonneg (show 0 ≤ flux v (z+h)-h by
    have : v+1/4 ≤ flux v (z+h) := le_max_left _ _
    linarith) (pow_nonneg (sub_nonneg.mpr ht') l)
  apply le_add_of_nonneg_of_le first
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlb (by linarith))
  have hpos : 0 ≤ 1+x/a := by positivity
  by_cases he' : x ≤ a+1
  · have h1 : flux v z ≤ 1+2*x/(a+1) := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    have hx' : a+1 ≤ (a-2*x/(a+1))*(1+x/a) := by
      field_simp
      have hs : 0 ≤ (x-2)*(a+1-x) := mul_nonneg (by linarith) (by linarith)
      have coeff : 0 ≤ a^2-3*a-6 := by nlinarith
      nlinarith only [mul_nonneg coeff (show 0 ≤ x-2 by linarith),hs,
        show 0 ≤ a^2-3*a-8 by nlinarith]
    exact hx'.trans (mul_le_mul_of_nonneg_right (by linarith) hpos)
  · have hx' : a+1 ≤ (a-2)*(1+x/a) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 2≤a by linarith))
        (show 0 ≤ x-(a+1) by linarith)]
    exact hx'.trans (mul_le_mul_of_nonneg_right (by linarith) hpos)

private lemma special_five (h t : ℝ) (l : ℕ) (hl : 4 ≤ l)
    (hh : h ≤ 1/1000) (ht : -5 ≤ t) (ht' : t ≤ 1) :
    let v := 3/4-1/(2*(5+1 : ℝ))
    let z := 2*((l:ℝ)*t)/(5+1)
    (5+1:ℝ) ≤ (flux v (z+h)-h)*(1-t)^l+(5+1-flux v z)*(1+t/5)^l := by
  intro v z
  let x := (l:ℝ)*t
  have he : z = x/3 := by unfold z x; ring
  have ev : v+1/4=1-1/12 := by unfold v; norm_num
  by_cases hx : 2 ≤ x
  · exact special_right 5 h t v l (by norm_num) (by unfold v; norm_num)
      (by unfold v; norm_num) hh ht ht' hx
  have h1 : (1-x/4)^4 ≤ (1-t)^l := by
    have hw := scaled l 4 (by decide) hl (-t) (by linarith) (by
      norm_num; change x ≤ 4; linarith)
    rw [sub_eq_add_neg (1:ℝ) t]
    apply le_trans _ hw
    unfold x
    push_cast
    exact le_of_eq (by ring)
  have h1p : 0 ≤ (1-t)^l := pow_nonneg (by linarith) l
  have h2p : 0 ≤ (1+t/5)^l := pow_nonneg (by linarith) l
  have hfl : 1-1/12-1/1000 ≤ flux v (z+h)-h := by
    have : v+1/4 ≤ flux v (z+h) := le_max_left _ _
    linarith
  by_cases hlo : -20 ≤ x
  · have h2 : (1+x/20)^4 ≤ (1+t/5)^l := by
      have hw := scaled l 4 (by decide) hl (t/5) (by linarith) (by
        norm_num; rw [← mul_div_assoc]; change -4 ≤ x/5; linarith)
      convert hw using 1
      simp only [x]
      push_cast
      ring
    by_cases hhx : -1/4 ≤ x
    · have hc : flux v z = 1+z := by unfold flux; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      have hc' : 1+x/3 ≤ flux v (z+h)-h := by
        unfold flux
        rw [min_eq_right (by linarith)]
        linarith [le_max_right (v+1/4) (1+(z+h))]
      rw [show (5+1:ℝ)=6 by norm_num]
      rw [show 6-flux v z=5-x/3 by rw [hc,he]; ring]
      exact (central_five x hhx (by linarith)).trans (add_le_add
        ((mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+x/3)).trans
          (mul_le_mul_of_nonneg_right hc' h1p))
        (mul_le_mul_of_nonneg_left h2 (by linarith)))
    · have hc : flux v z = v+1/4 := by unfold flux; rw [min_eq_right (by linarith),max_eq_left (by linarith)]
      rw [show (5+1:ℝ)=6 by norm_num, show 6-flux v z=5+1/12 by linarith]
      exact (tail_five x (by linarith)).trans (add_le_add
        ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1-1/12-1/1000)).trans
          (mul_le_mul_of_nonneg_right hfl h1p))
        (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  · have hu : flux v z ≤ 3 := max_le (by linarith) (min_le_left _ _)
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by linarith) h2p)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hfl h1p)
    have h6 : (6:ℝ)^4 ≤ (1-x/4)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith

private lemma special_seven (h t : ℝ)
    (hh : h ≤ 1/1000) (ht : -7 ≤ t) (ht' : t ≤ 1) :
    let v := 3/4-1/(2*(7+1 : ℝ))
    let z := 2*((3:ℝ)*t)/(7+1)
    (7+1:ℝ) ≤ (flux v (z+h)-h)*(1-t)^3+(7+1-flux v z)*(1+t/7)^3 := by
  intro v z
  let x := 3*t
  have he : z = x/4 := by unfold z x; ring
  have ev : v+1/4=1-1/16 := by unfold v; norm_num
  by_cases hx : 2 ≤ x
  · simpa only [Nat.cast_ofNat] using special_right 7 h t v 3 (by norm_num)
      (by unfold v; norm_num) (by unfold v; norm_num) hh ht ht' (by push_cast; exact hx)
  have h1 : 1-t=1-x/3 := by unfold x; ring
  have h2 : 1+t/7=1+x/21 := by unfold x; ring
  rw [h1,h2,show (7+1:ℝ)=8 by norm_num]
  have h1p : 0 ≤ (1-x/3)^3 := pow_nonneg (by linarith) _
  by_cases hhx : -1/4 ≤ x
  · have hc : flux v z = 1+z := by unfold flux; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    have hc' : 1+x/4 ≤ flux v (z+h)-h := by
      unfold flux
      rw [min_eq_right (by linarith)]
      linarith [le_max_right (v+1/4) (1+(z+h))]
    rw [show 8-flux v z=7-x/4 by rw [hc,he]; ring]
    exact (central_seven x hhx (by linarith)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hc' h1p) le_rfl)
  · have hc : flux v z = v+1/4 := by unfold flux; rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    have hfl : 1-1/16-1/1000 ≤ flux v (z+h)-h := by
      have : v+1/4 ≤ flux v (z+h) := le_max_left _ _
      linarith
    rw [show 8-flux v z=7+1/16 by linarith]
    exact (tail_seven x (by linarith)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hfl h1p) le_rfl)

def Valid (a h : ℝ) (l : ℕ) : Prop :=
  (7 ≤ a ∧ 4 ≤ l ∧ Room a h l) ∨
  ((a = 5 ∧ 4 ≤ l ∨ a = 7 ∧ l = 3) ∧ h ≤ 1/1000)

noncomputable def amp (a h : ℝ) (l : ℕ) : ℝ :=
  if a = 5 ∨ l = 3 then 3/4-1/(2*(a+1)) else shift a h

private theorem pointwise_all (a h t : ℝ) (l : ℕ)
    (hm : Valid a h l) (ht : -a ≤ t) (ht' : t ≤ 1) :
    let z := 2*((l:ℝ)*t)/(a+1)
    a+1 ≤ (flux (amp a h l) (z+h)-h)*(1-t)^l+(a+1-flux (amp a h l) z)*(1+t/a)^l := by
  rcases hm with ⟨ha,hl,hm⟩ | ⟨cases,hh⟩
  · have hne : ¬(a=5 ∨ l=3) := by
      rintro (h|h)
      · linarith
      · omega
    rw [amp,if_neg hne]
    exact pointwise a h t l ha hl hm ht ht'
  · rcases cases with ⟨rfl,hl⟩ | ⟨rfl,rfl⟩
    · rw [amp,if_pos (Or.inl rfl)]
      exact special_five h t l hl hh ht ht'
    · rw [amp,if_pos (Or.inr rfl)]
      simpa only [Nat.cast_ofNat] using special_seven h t hh ht ht'

noncomputable def row (a : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * a^i

noncomputable def prev (a : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => row a r i

noncomputable def angle (a : ℝ) (r i : ℕ) : ℝ :=
  (a+1)*i/((r : ℝ)+1)-a

private lemma pascal (a : ℝ) (r i : ℕ) :
    row a (r+1) i = row a r i + a*prev a r i := by
  cases i with
  | zero => simp [row, prev]
  | succ i =>
    simp only [row, prev, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

private lemma row_x (a : ℝ) (r i : ℕ) (ha : 0 < a) (hi : i ≤ r+1) :
    (1-angle a r i) * (row a (r+1) i/(a+1)) = row a r i := by
  have hb : 0 < a+1 := by linarith
  have hs : (0:ℝ) < r+1 := by positivity
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq r i)
  simp only [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one] at h
  have ht : 1-angle a r i = (a+1)*((r:ℝ)+1-i)/(r+1) := by
    unfold angle
    field_simp
    ring
  rw [ht]
  unfold row
  field_simp
  first | linear_combination -(a^i)*h | linear_combination -h

private lemma row_y (a : ℝ) (r i : ℕ) (ha : 0 < a) (hi : i ≤ r+1) :
    (1+angle a r i/a) * (row a (r+1) i/(a+1)) = prev a r i := by
  have hx := row_x a r i ha hi
  have hy := pascal a r i
  have hb : 0 < a+1 := by linarith
  have hx' : (1-angle a r i)*row a (r+1) i = (a+1)*row a r i := by
    rw [← mul_div_assoc, div_eq_iff hb.ne'] at hx
    simpa [mul_comm] using hx
  field_simp
  linear_combination (a+1)*hy - hx'

private lemma flux_sum (a h : ℝ) (l r : ℕ) (hl : 0 < l) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range (r+2), ((g (i+1)-h)*(row a r i)^l +
      (a+1-g i)*(prev a r i)^l)) =
      (a+1-h) * (∑ i ∈ Finset.range (r+1), (row a r i)^l) := by
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun i => (g (i+1)-h)*(row a r i)^l),
      Finset.sum_range_succ' (fun i => (a+1-g i)*(prev a r i)^l)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [hz, prev, zero_pow hl.ne', mul_zero, add_zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma row_bound (a h : ℝ) (l r i : ℕ) (ha : 5 ≤ a) (_hl : 3 ≤ l)
    (hm : Valid a h l) (hh : h=2*l/((r:ℝ)+1)) (hi : i ≤ r+1) :
    let g := fun i => flux (amp a h l) (2*((l:ℝ)*angle a r i)/(a+1))
    (a+1)*(row a (r+1) i/(a+1))^l ≤
      (g (i+1)-h)*(row a r i)^l + (a+1-g i)*(prev a r i)^l := by
  intro g
  have p : 0 < a := by linarith
  have hb : 0 < a+1 := by linarith
  have hs : (0:ℝ) < r+1 := by positivity
  have ht : -a ≤ angle a r i := by
    unfold angle
    linarith [show 0 ≤ (a+1)*(i:ℝ)/(r+1) by positivity]
  have ht' : angle a r i ≤ 1 := by
    unfold angle
    rw [sub_le_iff_le_add, div_le_iff₀ hs]
    have hii : (i:ℝ) ≤ r+1 := by exact_mod_cast hi
    nlinarith
  have hg : g (i+1) = flux (amp a h l) (2*((l:ℝ)*angle a r i)/(a+1)+h) := by
    unfold g angle
    congr 1
    rw [hh]
    push_cast
    field_simp
    ring
  have bound := pointwise_all a h (angle a r i) l hm ht ht'
  have pos : 0 ≤ (row a (r+1) i/(a+1))^l := by unfold row; positivity
  have main := mul_le_mul_of_nonneg_right bound pos
  rw [add_mul (_ * _) (_ * _), mul_assoc, mul_assoc, ← mul_pow, ← mul_pow,
    row_x a r i p hi, row_y a r i p hi] at main
  rw [hg]
  exact main

/-- In the stated range the denominator grows no faster than the l-th
power of a+1-2/(r+1). No integrality of a is needed. -/
theorem denominator_bound (a : ℝ) (l r : ℕ) (ha : 5 ≤ a) (hl : 3 ≤ l)
    (hm : Valid a (2*l/((r:ℝ)+1)) l) :
    (∑ i ∈ Finset.range (r+2), (row a (r+1) i)^l) ≤
    (a+1-2/((r:ℝ)+1))^l * ∑ i ∈ Finset.range (r+1), (row a r i)^l := by
  let h := 2*(l:ℝ)/((r:ℝ)+1)
  let g := fun i => flux (amp a h l) (2*((l:ℝ)*angle a r i)/(a+1))
  have p : 0 < a := by linarith
  have hb : 0 < a+1 := by linarith
  have hs : (0:ℝ) < r+1 := by positivity
  have H : (∑ i ∈ Finset.range (r+2), (a+1)*(row a (r+1) i/(a+1))^l) ≤
      ∑ i ∈ Finset.range (r+2), ((g (i+1)-h)*(row a r i)^l +
        (a+1-g i)*(prev a r i)^l) := by
    apply Finset.sum_le_sum
    intro i hi
    exact row_bound a h l r i ha hl hm rfl (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [flux_sum a h l r (by omega) g, ← Finset.mul_sum] at H
  simp only [div_pow, ← Finset.sum_div] at H
  let b := a+1
  let s := (r:ℝ)+1
  let X := ∑ i ∈ Finset.range (r+2), (row a (r+1) i)^l
  let Y := ∑ i ∈ Finset.range (r+1), (row a r i)^l
  have hy : 0 ≤ Y := by
    unfold Y row
    apply Finset.sum_nonneg
    intro i _
    positivity
  change b*(X/b^l) ≤ (b-h)*Y at H
  have H' : X/b^l ≤ ((b-h)/b)*Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm _ b]
    exact H
  have z : -2 ≤ -(2/(s*b)) := by
    have hsb : 1 ≤ s*b := by unfold s b; nlinarith [(Nat.cast_nonneg (α := ℝ) r)]
    have pos : 0 < s*b := by linarith
    have : 2/(s*b) ≤ 2 := by rw [div_le_iff₀ pos]; linarith
    linarith
  have bern : (b-h)/b ≤ ((b-2/s)/b)^l := by
    have hb' : 0 < b := hb
    have hs' : 0 < s := hs
    have eh : (b-h)/b = 1+(l:ℝ)*(-(2/(s*b))) := by
      change (b-2*(l:ℝ)/s)/b = _
      field_simp
      ring
    have eb : (b-2/s)/b = 1+ -(2/(s*b)) := by
      field_simp
      ring
    rw [eh, eb]
    exact one_add_mul_le_pow z l
  have H'' := H'.trans (mul_le_mul_of_nonneg_right bern hy)
  rw [div_pow, div_mul_eq_mul_div] at H''
  exact (div_le_div_iff_of_pos_right (pow_pos hb l)).mp H''

private lemma numerator_rise (a u : ℝ) (m r l : ℕ) (ha : 0 < a)
    (hu : 0 ≤ u) (hr : r < m) (hb : u*((r:ℝ)+1) ≤ a*((m:ℝ)-r)) :
    u^l*(∑ i ∈ Finset.range (r+1), (row a m i)^l) <
    ∑ i ∈ Finset.range (r+2), (row a m i)^l := by
  rw [Finset.sum_range_succ' (fun i => (row a m i)^l) (r+1), Finset.mul_sum]
  have h0 : row a m 0=1 := by simp [row]
  rw [h0, one_pow]
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (lt_add_one _)
  intro i hi
  have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have him : i ≤ m := hir.trans hr.le
  have hir' : (i:ℝ) ≤ r := by exact_mod_cast hir
  have hbi : u*((i:ℝ)+1) ≤ a*((m:ℝ)-i) := by nlinarith
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m i)
  simp only [Nat.cast_mul, Nat.cast_sub him, Nat.cast_add, Nat.cast_one] at h
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by unfold row; positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  calc
    u * row a m i * (i+1) = u * (i+1) * row a m i := by ring
    _ ≤ a*((m:ℝ)-i) * row a m i := mul_le_mul_of_nonneg_right hbi (by unfold row; positivity)
    _ = row a m (i+1) * (i+1) := by
      unfold row
      rw [pow_succ]
      linear_combination -(a*a^i)*h

private lemma denominator_pos (a : ℝ) (l r : ℕ) (ha : 0 < a) :
    0 < ∑ i ∈ Finset.range (r+1), (row a r i)^l := by
  apply Finset.sum_pos
  · intro i hi
    have hh := Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    unfold row
    positivity
  · exact Finset.nonempty_range_add_one

/-- Strict ascent at every row before and including the left d=2 boundary. -/
theorem ascent (a m r l : ℕ) (ha : 5 ≤ a) (hl : 3 ≤ l) (hr : r < m)
    (hm : Valid a (2*l/((r:ℝ)+1)) l)
    (hw : (a+1)*(r+1) ≤ a*(m-r)+2) :
    OMA.S_arxiv_2604_14639.x m l a r < OMA.S_arxiv_2604_14639.x m l a (r+1) := by
  have hA : (5:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  have hs : (0:ℝ) < r+1 := by positivity
  let u : ℝ := (a:ℝ)+1-2/((r:ℝ)+1)
  have hu : 0 ≤ u := by
    unfold u
    rw [sub_nonneg, div_le_iff₀ hs]
    nlinarith [(Nat.cast_nonneg (α := ℝ) r)]
  have hb : u*((r:ℝ)+1) ≤ (a:ℝ)*((m:ℝ)-r) := by
    have w' : ((a:ℝ)+1)*((r:ℝ)+1) ≤ (a:ℝ)*((m-r:ℕ):ℝ)+2 := by exact_mod_cast hw
    rw [Nat.cast_sub hr.le] at w'
    unfold u
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
    linarith
  have nu := numerator_rise a u m r l hp hu hr hb
  have dn := denominator_bound a l r hA hl hm
  let X := ∑ i ∈ Finset.range (r+1), (row a m i)^l
  let Y := ∑ i ∈ Finset.range (r+2), (row a m i)^l
  let D := ∑ i ∈ Finset.range (r+1), (row a r i)^l
  let E := ∑ i ∈ Finset.range (r+2), (row a (r+1) i)^l
  change X/D < Y/E
  have hx : 0 ≤ X := by
    unfold X row
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hd : 0 < D := denominator_pos a l r hp
  have he : 0 < E := denominator_pos a l (r+1) hp
  rw [div_lt_div_iff₀ hd he]
  calc X*E ≤ X*(u^l*D) := mul_le_mul_of_nonneg_left dn hx
    _ = u^l*X*D := by ring
    _ < Y*D := mul_lt_mul_of_pos_right nu hd


/- Adapted from @pRizz's GlasbyTieDigits.first_digit_gcd,
arxiv-2604.14639.R1.H3.R1.H2.R1 (https://lefttosolve.com/r/26631), preserving the multiplicative factor k. -/
private theorem rank_div {l r p : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hl : 0 < l) (hev : p^l ∣ (r+1)^l - r^l) :
    ∃ d k : ℕ, 2 ≤ d ∧ d ∣ p-1 ∧ l = d*k ∧ p^l ∣ ((r+1)^d-r^d)*k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := Nat.gcd l (p-1)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hl
  have hpD : p ∣ (r+1)^l-r^l := (dvd_pow_self _ hl.ne').trans hev
  have hlt := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hpD
  rw [Nat.cast_sub hlt.le] at hz
  push_cast at hz
  have hlEq := sub_eq_zero.mp hz
  have hrU : (r : ZMod p) ≠ 0 := by
    intro hh
    rw [hh,zero_pow hl.ne'] at hlEq
    exact (pow_ne_zero l (by simp)) hlEq
  have hsU : (r : ZMod p)+1 ≠ 0 := by
    intro hs
    rw [hs,zero_pow hl.ne'] at hlEq
    exact (pow_ne_zero l hrU) hlEq.symm
  let z : ZMod p := ((r : ZMod p)+1) / (r : ZMod p)
  have hzU : z ≠ 0 := div_ne_zero hsU hrU
  have hzpow : z^l = 1 := by
    dsimp [z]
    rw [div_pow,hlEq,div_self (pow_ne_zero _ hrU)]
  have hpord := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hzU)
  have hlord := orderOf_dvd_iff_pow_eq_one.mpr hzpow
  have hzd : z^d = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hlord hpord)
  have heqd : ((r:ZMod p)+1)^d = (r:ZMod p)^d := by
    have hh : ((r:ZMod p)+1)^d / (r:ZMod p)^d = 1 := by simpa [z,div_pow] using hzd
    exact (div_eq_iff (pow_ne_zero _ hrU)).mp hh |>.trans (one_mul _)
  have hlt' := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hdpos.ne'
  have hpBase : p ∣ (r+1)^d-r^d := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub hlt'.le]
    push_cast
    exact sub_eq_zero.mpr heqd
  have hd2 : 2 ≤ d := by
    by_contra! hbad
    have hOne : d = 1 := by omega
    rw [hOne,pow_one,pow_one,Nat.add_sub_cancel_left] at hpBase
    exact hp.not_dvd_one hpBase
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left l (p-1)
  change l = d*k at hk
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  refine ⟨d,k,hd2,Nat.gcd_dvd_right _ _,hk,?_⟩
  have hsN : ¬ p ∣ (r+1)^d := by
    intro hpDiv
    apply hsU
    exact_mod_cast (ZMod.natCast_eq_zero_iff (r+1) p).2 (hp.dvd_of_dvd_pow hpDiv)
  have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.sub_ne_zero_of_lt hlt)).mp hev
  rw [hk, pow_mul, pow_mul, padicValNat.pow_sub_pow hpo hlt' hpBase hsN hk0] at hval
  have nz := Nat.sub_ne_zero_of_lt hlt'
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (mul_ne_zero nz hk0)).mpr
  rw [padicValNat.mul nz hk0, hk]
  exact hval

private lemma diff_mul (x y n : ℕ) (hy : y ≤ x) :
    x*(x^n-y^n) ≤ n*(x-y)*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih
    have hr : x^(n+1) - y^(n+1) = (x^n-y^n)*x + (x-y)*y^n := by
      rw [pow_succ, pow_succ, Nat.sub_mul, Nat.sub_mul]
      have e1 : y^n * x ≤ x^n * x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy n)
      have e2 : y^n * y ≤ y^n * x := Nat.mul_le_mul_left _ hy
      rw [mul_comm y (y^n), mul_comm x (y^n)]
      omega
    rw [hr, pow_succ, mul_add]
    have hxy := Nat.mul_le_mul_left (x*(x-y)) (Nat.pow_le_pow_left hy n)
    nlinarith [Nat.mul_le_mul_right x h]

private theorem power_cut {p s l d k c : ℕ} (hs : 1 < s) (hd : 2 ≤ d)
    (hl : 0 < l) (he : l = d*k) (hz : p^l ∣ (s^d-(s-1)^d)*k) (hst : s ≤ c*l) :
    p^k ≤ c*d*k := by
  have hk : 0 < k := by by_contra! h; simp [show k=0 by omega] at he; omega
  have dpos : 0 < d := by omega
  have hy : (s-1)^d < s^d := Nat.pow_lt_pow_left (by omega) dpos.ne'
  have peak := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hy) hk) hz
  have hh := diff_mul s (s-1) d (by omega)
  rw [show s-(s-1)=1 by omega, mul_one] at hh
  have rough : s*p^l ≤ l*s^d := by
    calc s*p^l ≤ s*((s^d-(s-1)^d)*k) := Nat.mul_le_mul_left _ peak
      _ = (s*(s^d-(s-1)^d))*k := by ring
      _ ≤ d*s^d*k := Nat.mul_le_mul_right _ hh
      _ = l*s^d := by rw [he]; ring
  have sm : s*p^l ≤ s*(c*l)^d := by
    obtain ⟨e,e1⟩ := Nat.exists_eq_succ_of_ne_zero dpos.ne'
    rw [e1, pow_succ] at rough ⊢
    nlinarith [Nat.mul_le_mul_left (s*l) (Nat.pow_le_pow_left hst e),
      Nat.mul_le_mul_left (s*(c*l)^e) (show l ≤ c*l by
        have : 0 < c := by by_contra! h; simp [show c=0 by omega] at hst; omega
        exact Nat.le_mul_of_pos_left l this)]
  have pf := Nat.le_of_mul_le_mul_left sm (show 0 < s by omega)
  rw [show l=d*k from he, mul_comm d k, pow_mul] at pf
  by_contra! hh'
  have hi : c*(k*d) < p^k := by nlinarith
  exact (Nat.pow_lt_pow_left hi dpos.ne').not_ge pf

private lemma high_k {p d k : ℕ} (hd : 2 ≤ d) (hdp : d < p)
    (hk : 3 ≤ k) : 4*d*k < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 4*d*3 < (d+1)^3 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.zero_le (t^3)]
    exact h.trans_le (Nat.pow_le_pow_left hdp 3)
  | succ k hk ih =>
    rw [pow_succ]
    have h : 4*d*(k+1) ≤ 4*d*k*p := by
      nlinarith [Nat.mul_le_mul_left (4*d*k) (show 2 ≤ p by omega)]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by omega))

private lemma medium_k {p d k : ℕ} (hd : 2 ≤ d) (hdp : d < p)
    (hk : 5 ≤ k) : 16*d*k < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 16*d*5 < (d+1)^5 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.zero_le (t^5), Nat.zero_le (t^3)]
    exact h.trans_le (Nat.pow_le_pow_left hdp 5)
  | succ k hk ih =>
    rw [pow_succ]
    have h : 16*d*(k+1) ≤ 16*d*k*p := by
      nlinarith [Nat.mul_le_mul_left (16*d*k) (show 2 ≤ p by omega)]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by omega))

private lemma large_d {p d k : ℕ} (hd : 6 ≤ d) (hdp : d < p)
    (hk : 3 ≤ k) : 16*d*k < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 16*d*3 < (d+1)^3 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.zero_le (t^3)]
    exact h.trans_le (Nat.pow_le_pow_left hdp 3)
  | succ k hk ih =>
    rw [pow_succ]
    have h : 16*d*(k+1) ≤ 16*d*k*p := by
      nlinarith [Nat.mul_le_mul_left (16*d*k) (show 2 ≤ p by omega)]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by omega))

private lemma first_gap {a l r : ℕ} (ha : 15 ≤ a) (hl : 0 < l) (he : a+1=r)
    (ho : Odd l) (hs : 2*l+1 ≤ a)
    (hd : a^l ∣ (r+1)^l-r^l) : False := by
  subst r
  obtain ⟨J,hJ⟩ := hd
  have lt := Nat.pow_lt_pow_left (Nat.lt_succ_self (a+1)) hl.ne'
  have e : (a+1+1)^l = a^l * J + (a+1)^l := by rw [← hJ, Nat.sub_add_cancel lt.le]
  have he : (a+1) ∣ J+1 := by
    apply (ZMod.natCast_eq_zero_iff _ (a+1)).mp
    have u : (a : ZMod (a+1)) + 1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ (a+1)).mpr (dvd_refl (a+1))
    have v : (a:ZMod (a+1)) = -1 := eq_neg_of_add_eq_zero_left u
    have f := congrArg (fun n : ℕ => (n : ZMod (a+1))) e
    push_cast at f ⊢
    rw [u, zero_add, one_pow, zero_pow hl.ne', add_zero, v, ho.neg_pow, one_pow] at f
    linear_combination f
  have hj : a ≤ J := by have := Nat.le_of_dvd (Nat.succ_pos _) he; omega
  have b := diff_mul (a+1+1) a l (by omega)
  rw [show a+1+1-a=2 by omega] at b
  have nz : 0 < (a+1+1)^l := by positivity
  have hw : (a+1+1)^l - a^l + a^l = (a+1+1)^l := Nat.sub_add_cancel
    (Nat.pow_le_pow_left (by omega) _)
  have u : 3*(a+1+1)^l ≤ (a+1+1)*a^l := by
    nlinarith [congrArg (fun z => (a+1+1)*z) hw, Nat.mul_le_mul_right ((a+1+1)^l) hs]
  have w : (a+1+1)*a^l < 3*(a+1+1)^l := by
    have ee : a^l*J ≤ (a+1+1)^l := by omega
    nlinarith [Nat.mul_le_mul_left (a^l) hj, Nat.mul_le_mul_right (a^l) ha]
  omega

private theorem even_half {p l r : ℕ} (hp : p.Prime) (ho : Odd p)
    (hl : 0 < l) (he : Even l) (hnp : ¬ p ∣ r+1)
    (hd : p^l ∣ (r+1)^l-r^l) :
    p^2 ≤ 2*(r+1) := by
  obtain ⟨e, ee⟩ := he
  have hpe : 0 < e := by omega
  let x := (r+1)^e
  let y := r^e
  have hxy : y < x := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hpe.ne'
  have hny : ¬p ∣ x := fun h => hnp (hp.dvd_of_dvd_pow h)
  have hf : (r+1)^l-r^l = (x+y)*(x-y) := by
    rw [ee, pow_add, pow_add]
    change x*x-y*y = _
    rw [Nat.mul_sub, add_mul, add_mul, mul_comm y x]
    omega
  rw [hf] at hd
  have hbig : p^l ≤ 2*x := by
    by_cases hdv : p ∣ x+y
    · have hb : ¬p ∣ x-y := by
        intro hw
        have h2 : p ∣ 2*x := by
          rw [show 2*x=x+y+(x-y) by omega]
          exact dvd_add hdv hw
        rcases hp.dvd_mul.mp h2 with he | hm
        · have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) he
          have := hp.one_lt
          obtain ⟨_, _⟩ := ho
          omega
        · exact hny hm
      have key : p^l ∣ x+y :=
        ((hp.coprime_iff_not_dvd.mpr hb).pow_left l).dvd_of_dvd_mul_right hd
      exact (Nat.le_of_dvd (by omega) key).trans (by omega)
    · have key : p^l ∣ x-y :=
        ((hp.coprime_iff_not_dvd.mpr hdv).pow_left l).dvd_of_dvd_mul_left hd
      exact (Nat.le_of_dvd (by omega) key).trans (by omega)
  have hp2 : (2:ℕ) ≤ 2^e := by
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hpe
  by_contra! hh
  have hh' := Nat.pow_lt_pow_left hh hpe.ne'
  rw [mul_pow, ← pow_mul, two_mul, ← ee] at hh'
  exact hh'.not_ge (hbig.trans (Nat.mul_le_mul_right x hp2))

private lemma residue {a l r q : ℕ} (he : r = a*q+1) (hl : 0 < l)
    (hd : a^l ∣ (r+1)^l-r^l) : a ∣ 2^l-1 := by
  have hh := (dvd_pow_self _ hl.ne').trans hd
  have h := (ZMod.natCast_eq_zero_iff _ a).mpr hh
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)] at h
  apply (ZMod.natCast_eq_zero_iff _ a).mp
  rw [Nat.cast_sub (Nat.one_le_pow l 2 (by decide))]
  rw [he] at h
  push_cast at h ⊢
  rw [ZMod.natCast_self, zero_mul, zero_add, one_pow, one_add_one_eq_two] at h
  exact h

private lemma strict_base {a l r : ℕ} (_ha : 0 < a) (hr : 0 < r) (hl : 0 < l)
    (hd : a^l ∣ (r+1)^l-r^l) : a < r+1 := by
  have lt : r^l < (r+1)^l := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) hd
  have h0 : 0 < r^l := by positivity
  by_contra! hh
  have h' := Nat.pow_le_pow_left hh l
  omega

set_option maxHeartbeats 1700000 in
private lemma low_table (a l q : ℕ) (hb : 15 ≤ a) (ha : a ≤ 31) (ho : Odd a)
    (hl : l ≤ 60) (hq : q ≤ 64) (hw : a ∣ 2^l-1) (hn : 0 < q) (hh : 0 < l)
    (hd : a^l ∣ (a*q+1+1)^l-(a*q+1)^l) : False := by
  let rowOK (a l q : ℕ) := decide (0 < q → ¬ a^l ∣ (a*q+1+1)^l-(a*q+1)^l)
  let expOK (a l : ℕ) := if 0 < l ∧ a ∣ 2^l-1 then
      (List.range 65).all (rowOK a l) else true
  let allOK := (List.range 9).all fun j => (List.range 61).all (expOK (15+2*j))
  have proof : allOK = true := by
    unfold allOK expOK rowOK
    decide +kernel
  obtain ⟨j, hj⟩ : ∃ j, a=15+2*j := by
    obtain ⟨t,h⟩ := ho
    exact ⟨t-7,by omega⟩
  have u := List.all_eq_true.mp proof j (List.mem_range.mpr (by omega))
  rw [← hj] at u
  have ue := List.all_eq_true.mp u l (List.mem_range.mpr (by omega))
  unfold expOK at ue
  rw [if_pos ⟨hh,hw⟩] at ue
  have ur := List.all_eq_true.mp ue q (List.mem_range.mpr (by omega))
  exact of_decide_eq_true ur hn hd

/-- The first digit and the arithmetic progression at boundary d=2
force room for the telescoping estimate. -/
theorem rank_range {a l r q : ℕ} (ha : 15 ≤ a) (ho : Odd a)
    (hr : 0 < r) (hl : 0 < l) (he : r=a*q+1) (hd : a^l ∣ (r+1)^l-r^l) :
    4 ≤ l ∧ (16*l < r+1 ∨ 31 < a ∧ 6 ≤ l ∧ 4*l < r+1) := by
  have hs := strict_base (by omega) hr hl hd
  have hq : 0 < q := by by_contra! h; simp [show q=0 by omega] at he; omega
  have hw := residue he hl hd
  have ha2 : a ≤ 2^l-1 := Nat.le_of_dvd (by
    have := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hl
    norm_num at this
    omega) hw
  have h4 : 4 ≤ l := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show l≤3 by omega)
    norm_num at this
    omega
  refine ⟨h4,?_⟩
  by_cases hu : 16*l < r+1
  · exact Or.inl hu
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ a := Nat.minFac_dvd _
  have hpa := Nat.le_of_dvd (show 0<a by omega) dv
  have hpo : Odd p := hp.odd_of_ne_two (by
    intro hh
    rw [hh] at dv
    obtain ⟨w,hw'⟩ := ho
    omega)
  have hpp := hp.one_lt
  have dp : p^l ∣ (r+1)^l-r^l := (pow_dvd_pow_of_dvd dv l).trans hd
  obtain ⟨d,k,d2,dd,hk,hv⟩ := rank_div hp hpo hl dp
  have hdp : d < p := by have := Nat.le_of_dvd (show 0 < p-1 by omega) dd; omega
  have h0 : 0 < k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have V : p^l ∣ ((r+1)^d-(r+1-1)^d)*k := by simpa using hv
  by_cases hb : a ≤ 31
  · have cut := power_cut (by omega : 1<r+1) d2 hl hk V (by omega : r+1≤16*l)
    have h5 : k < 5 := by by_contra! h; exact (medium_k d2 hdp h).not_ge cut
    have h60 : l ≤ 60 := by
      by_cases kk : k ≤ 2
      · nlinarith
      have : d ≤ 5 := by
        by_contra! h
        exact (large_d (k := k) (by omega) hdp (by omega)).not_ge cut
      nlinarith
    have h64 : q ≤ 64 := by nlinarith
    apply False.elim
    rw [he] at hd
    exact low_table a l q ha hb ho h60 h64 hw hq hl hd
  right
  have h6 : 6 ≤ l := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show l≤5 by omega)
    norm_num at this
    omega
  refine ⟨by omega, h6, ?_⟩
  by_contra! H
  have cut := power_cut (by omega : 1<r+1) d2 hl hk V H
  have h3 : k < 3 := by by_contra! h; exact (high_k d2 hdp h).not_ge cut
  have h1 : k = 1 := by
    by_contra! h
    rw [show k=2 by omega] at cut hk
    have hp6 : p ≤ 6 := by nlinarith
    obtain ⟨w,hw'⟩ := hpo
    omega
  rw [h1,mul_one] at hk
  subst d
  have hr2 : ¬p ∣ r+1 := by
    intro hh
    have hv' : p ∣ a*q := dvd_mul_of_dvd_left dv q
    rw [he, add_assoc] at hh
    have h2 := (Nat.dvd_add_right hv').mp hh
    have := Nat.le_of_dvd (by decide : 0 < 1+1) h2
    omega
  rcases Nat.even_or_odd l with ev | od
  · have bound := even_half hp hpo hl ev hr2 dp
    nlinarith [Nat.pow_le_pow_left (show l+1≤p by omega) 2]
  · have hpl : 2*l+1 ≤ p := by
      obtain ⟨t,ht⟩ := dd
      by_cases h : t ≤ 1
      · interval_cases t
        · simp at ht; omega
        · rw [mul_one] at ht
          obtain ⟨u,he'⟩ := hpo
          obtain ⟨v,ho'⟩ := od
          omega
      · have := Nat.mul_le_mul_left l (show 2 ≤ t by omega)
        omega
    have hq1 : q=1 := by nlinarith
    rw [hq1,mul_one] at he
    exact first_gap ha hl he.symm od (by omega) hd
private lemma narrow_k {p d k : ℕ} (hd : 2 ≤ d) (hdp : d < p)
    (hk : 7 ≤ k) : 80*d*k < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 80*d*7 < (d+1)^7 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.zero_le (t^7), Nat.zero_le (t^5), Nat.zero_le (t^3)]
    exact h.trans_le (Nat.pow_le_pow_left hdp 7)
  | succ k hk ih =>
    rw [pow_succ]
    have h : 80*d*(k+1) ≤ 80*d*k*p := by
      nlinarith [Nat.mul_le_mul_left (80*d*k) (show 2 ≤ p by omega)]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by omega))

private lemma narrow_d {p d k : ℕ} (hd : 6 ≤ d) (hdp : d < p)
    (hk : 4 ≤ k) : 80*d*k < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 80*d*4 < (d+1)^4 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.zero_le (t^3)]
    exact h.trans_le (Nat.pow_le_pow_left hdp 4)
  | succ k hk ih =>
    rw [pow_succ]
    have h : 80*d*(k+1) ≤ 80*d*k*p := by
      nlinarith [Nat.mul_le_mul_left (80*d*k) (show 2 ≤ p by omega)]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by omega))


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma narrow_table (a l q : ℕ) (hb : 7 ≤ a) (ha : a ≤ 13) (ho : Odd a)
    (hl : l ≤ 36) (hq : q ≤ 411) (hw : a ∣ 2^l-1) (hn : 0 < q) (hh : 4 ≤ l)
    (hd : a^l ∣ (a*q+1+1)^l-(a*q+1)^l) : False := by
  let rowOK (a l q : ℕ) := decide (0 < q → ¬ a^l ∣ (a*q+1+1)^l-(a*q+1)^l)
  let expOK (a l : ℕ) := if 4 ≤ l ∧ a ∣ 2^l-1 then
      (List.range 412).all (rowOK a l) else true
  let allOK := (List.range 4).all fun j => (List.range 37).all (expOK (7+2*j))
  have proof : allOK = true := by
    unfold allOK expOK rowOK
    decide +kernel
  obtain ⟨j, hj⟩ : ∃ j, a=7+2*j := by
    obtain ⟨t,h⟩ := ho
    exact ⟨t-3,by omega⟩
  have u := List.all_eq_true.mp proof j (List.mem_range.mpr (by omega))
  rw [← hj] at u
  have ue := List.all_eq_true.mp u l (List.mem_range.mpr (by omega))
  unfold expOK at ue
  rw [if_pos ⟨hh,hw⟩] at ue
  have ur := List.all_eq_true.mp ue q (List.mem_range.mpr (by omega))
  exact of_decide_eq_true ur hn hd

private theorem narrow_rank {a l r q : ℕ} (ha : 7 ≤ a) (hb : a ≤ 13) (ho : Odd a)
    (hr : 0 < r) (hl : 4 ≤ l) (he : r=a*q+1) (hd : a^l ∣ (r+1)^l-r^l) :
    6 ≤ l ∧ 80*l < r+1 := by
  have hl0 : 0 < l := by omega
  have hs := strict_base (by omega) hr hl0 hd
  have hq : 0 < q := by by_contra! h; simp [show q=0 by omega] at he; omega
  have hw := residue he hl0 hd
  have h6 : 6 ≤ l := by
    by_contra! h
    interval_cases l <;> norm_num at hw <;> interval_cases a <;> norm_num at hw
  refine ⟨h6,?_⟩
  by_contra! hu
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ a := Nat.minFac_dvd _
  have hpa := Nat.le_of_dvd (show 0<a by omega) dv
  have hpo : Odd p := hp.odd_of_ne_two (by
    intro hh
    rw [hh] at dv
    obtain ⟨w,hw'⟩ := ho
    omega)
  have hpp := hp.one_lt
  have dp : p^l ∣ (r+1)^l-r^l := (pow_dvd_pow_of_dvd dv l).trans hd
  obtain ⟨d,k,d2,dd,hk,hv⟩ := rank_div hp hpo hl0 dp
  have hdp : d < p := by have := Nat.le_of_dvd (show 0 < p-1 by omega) dd; omega
  have V : p^l ∣ ((r+1)^d-(r+1-1)^d)*k := by simpa using hv
  have cut := power_cut (by omega : 1<r+1) d2 hl0 hk V hu
  have h7 : k < 7 := by by_contra! h; exact (narrow_k d2 hdp h).not_ge cut
  have h36 : l ≤ 36 := by
    by_cases kk : k ≤ 3
    · nlinarith
    have : d ≤ 5 := by
      by_contra! h
      exact (narrow_d (k := k) (by omega) hdp (by omega)).not_ge cut
    nlinarith
  have h411 : q ≤ 411 := by nlinarith
  rw [he] at hd
  exact narrow_table a l q ha hb ho h36 h411 hw hq hl hd

open Finset OMA.S_arxiv_2604_14639

/- The row expansions, two-digit test, positivity proof and cross multiplication
are quoted or adapted from @pRizz's GlasbyTieDigits and main in the official
arxiv-2604.14639.R1.H3.R1.H2.R1 reduction, https://lefttosolve.com/r/26631 . -/
private theorem row_one (n r l a : ℕ) : ∃ W, (∑ i ∈ range (r+1), (n.choose i * a^i)^l) = 1 + a^l*W := by
  refine ⟨∑ i ∈ range r, (n.choose (i+1) * a^i)^l, ?_⟩
  rw [sum_range_succ', mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ a, ← mul_assoc, mul_pow]
  rw [mul_comm]

private theorem row_three (n r l a : ℕ) (hr : 2 ≤ r) :
    ∃ W, (∑ i ∈ range (r+1), (n.choose i * a^i)^l) = 1 + (a^l)*n^l + (a^l)^2*(n.choose 2)^l + (a^l)^3*W := by
  let B := a^l
  let c := fun i : ℕ => (n.choose i)^l * B^i
  refine ⟨∑ j ∈ range (r-2), (n.choose (j+3))^l * B^j, ?_⟩
  have hrow : (∑ i ∈ range (r+1), (n.choose i * a^i)^l) = ∑ i ∈ range (r+1), c i := by
    apply sum_congr rfl
    intro i _
    dsimp [c,B]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i l]
  rw [hrow, show r+1=3+(r-2) by omega, sum_range_add, mul_sum]
  have hsum : ∑ j ∈ range (r-2), c (3+j) =
      ∑ j ∈ range (r-2), B^3*((n.choose (j+3))^l*B^j) := by
    apply sum_congr rfl
    intro j _
    simp only [c,pow_add,add_comm 3 j]
    ring
  rw [hsum, sum_range_succ, sum_range_succ, sum_range_succ]
  simp [c, B, Nat.choose_one_right]
  ring

/-- A ratio tie forces the first two nonconstant coefficients of the
denominator difference to cancel modulo the square of the power base. -/
theorem tie_second_digit {m a l r : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (ht : let R := fun n j : ℕ => ∑ i ∈ range (j+1), (n.choose i*a^i)^l
      R m r * R (r+1) (r+1) = R m (r+1) * R r r) :
    ((a : ℤ)^l)^2 ∣ ((r : ℤ)+1)^l - (r : ℤ)^l +
      (a : ℤ)^l * ((((r+1).choose 2 : ℕ) : ℤ)^l - ((r.choose 2 : ℕ) : ℤ)^l) := by
  let B := a^l
  let row := fun n j : ℕ => ∑ i ∈ range (j+1), (n.choose i*a^i)^l
  let N := row m r
  let D := row r r
  let T := row (r+1) (r+1)
  let v := (m.choose (r+1))^l * B^(r+1)
  have hB : 0 < B := pow_pos ha _
  have hn : row m (r+1) = N+v := by
    change (∑ i ∈ range ((r+1)+1), (m.choose i*a^i)^l) =
      (∑ i ∈ range (r+1), (m.choose i*a^i)^l) + (m.choose (r+1))^l * B^(r+1)
    rw [sum_range_succ]
    congr 1
    dsimp only [B]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (r+1) l]
  change N*T = row m (r+1) * D at ht
  rw [hn, add_mul] at ht
  have hNpos : 0 < N := by obtain ⟨W,hW⟩ := row_one m r l a; change N = _ at hW; omega
  have hDT : D ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hNpos
    omega
  have hDvd : B^3 ∣ v := dvd_mul_of_dvd_right (Nat.pow_dvd_pow B (by omega)) _
  have hdiff : N*(T-D) = v*D := by rw [Nat.mul_sub, ht]; omega
  have hco : (B^3).Coprime N := by
    obtain ⟨W,hW⟩ := row_one m r l a
    change N = 1+B*W at hW
    rw [hW]
    exact (by simp : B.Coprime (1+B*W)).pow_left 3
  have hd : B^3 ∣ T-D := hco.dvd_of_dvd_mul_left (by
    rw [hdiff]
    exact dvd_mul_of_dvd_left hDvd _)
  obtain ⟨k,hk⟩ := hd
  obtain ⟨U,hU⟩ := row_three r r l a hr
  obtain ⟨W,hW⟩ := row_three (r+1) (r+1) l a (by omega)
  have hu : (D:ℤ) = 1 + (B:ℤ)*(r:ℤ)^l + (B:ℤ)^2*(r.choose 2:ℤ)^l + (B:ℤ)^3*U := by
    exact_mod_cast hU
  have hw : (T:ℤ) = 1 + (B:ℤ)*((r:ℤ)+1)^l + (B:ℤ)^2*((r+1).choose 2:ℤ)^l +
      (B:ℤ)^3*W := by exact_mod_cast hW
  have hki : (T:ℤ)-(D:ℤ) = (B:ℤ)^3*k := by
    exact_mod_cast (show T-D=B^3*k from hk)
  change (B:ℤ)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (B:ℤ)*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)
  refine ⟨(k:ℤ)-W+U, ?_⟩
  apply mul_left_cancel₀ (show (B:ℤ) ≠ 0 by exact_mod_cast hB.ne')
  rw [hw,hu] at hki
  linear_combination hki


private theorem sum_positive (n r l a : ℕ) :
    0 < ∑ i ∈ range (r+1), (n.choose i * a^i)^l := by
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (Nat.succ_pos r),by simp⟩

private abbrev second (a l r : ℕ) : Prop :=
  ((a:ℤ)^l)^2 ∣ 2^l * (((r:ℤ)+1)^l-(r:ℤ)^l) +
    (a:ℤ)^l * ((((r:ℤ)+1)*r)^l - ((r:ℤ)*(r-1 : ℤ))^l)

private lemma second_nec {a l m r : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (ht : x m l a r = x m l a (r+1)) : second a l r := by
  let R := fun n j : ℕ => ∑ i ∈ range (j+1), (n.choose i*a^i)^l
  have ht' : (R m r:ℝ)/(R r r:ℝ) = (R m (r+1):ℝ)/(R (r+1) (r+1):ℝ) := by
    simpa [x,R] using ht
  have hpos (n j : ℕ) : (R n j:ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (sum_positive n j l a))
  have hcross : R m r * R (r+1) (r+1) = R m (r+1) * R r r := by
    exact_mod_cast (div_eq_div_iff (hpos r r) (hpos (r+1) (r+1))).mp ht'
  have hs := tie_second_digit ha hr hcross
  have two (n : ℕ) (hn : 1 ≤ n) :
      (n.choose 2 : ℤ)*2 = n*((n:ℤ)-1) := by
    have h := congrArg (fun z : ℕ => (z:ℤ)) (Nat.choose_succ_right_eq n 1)
    simpa [Nat.choose_one_right, Nat.cast_sub hn] using h
  have u := two (r+1) (by omega)
  push_cast at u
  rw [add_sub_cancel_right] at u
  unfold second
  rw [← u,← two r (by omega),mul_pow,mul_pow]
  obtain ⟨w, hw⟩ := hs
  refine ⟨w*2^l, ?_⟩
  linear_combination ((2:ℤ)^l)*hw

private theorem short_residue {a l n r k j : ℕ}
    (hr : r=a*(n*j+k)+1)
    (hd : a*n ∣ (r+1)^l-r^l) : a*n ∣ (a*k+1+1)^l-(a*k+1)^l := by
  have H := (ZMod.natCast_eq_zero_iff _ (a*n)).mpr hd
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) l)] at H
  apply (ZMod.natCast_eq_zero_iff _ (a*n)).mp
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)]
  have hr' : r=(a*n)*j+(a*k+1) := by rw [hr]; ring
  have he : (r:ZMod (a*n)) = ((a*k+1 : ℕ) : ZMod (a*n)) := by
    rw [hr', Nat.cast_add, Nat.cast_mul (a*n), ZMod.natCast_self, zero_mul, zero_add]
  simp only [Nat.cast_pow,Nat.cast_succ] at H ⊢
  rw [he] at H
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using H

private abbrev each_check (a n l k : ℕ) : Bool :=
  if a*n ∣ (a*k+1+1)^l-(a*k+1)^l then
    (List.range 77).all fun j => decide (¬ second a l (a*(n*j+k)+1))
  else true

private theorem each_check_ok {a n l q r : ℕ} (hr : r=a*q+1)
    (hq : q < 77*n) (hd : a*n ∣ (r+1)^l-r^l) (hs : second a l r)
    (ht : (List.range n).all (each_check a n l) = true) : False := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
  have hdiv : q/n < 77 := (Nat.div_lt_iff_lt_mul hn).mpr hq
  have he : r=a*(n*(q/n)+q%n)+1 := by rw [Nat.div_add_mod,←hr]
  have good := List.all_eq_true.mp ht (q%n) (List.mem_range.mpr (Nat.mod_lt _ hn))
  unfold each_check at good
  rw [if_pos (short_residue he hd)] at good
  have nn := List.all_eq_true.mp good (q/n) (List.mem_range.mpr hdiv)
  exact of_decide_eq_true nn (by rw [← he]; exact hs)

set_option maxHeartbeats 1800000 in
private theorem table_five {l q r : ℕ} (hr : r=5*q+1)
    (hl : 4 ≤ l) (hb : l ≤ 24) (hw : 5 ∣ 2^l-1) (hq : q < 77*125)
    (hd : 5^l ∣ (r+1)^l-r^l) (hs : second 5 l r) : False := by
  let good (l : ℕ) := if 4≤l ∧ 5∣2^l-1 then (List.range 125).all (each_check 5 125 l)
    else true
  have all : (List.range 25).all good = true := by
    unfold good
    decide +kernel
  have h := List.all_eq_true.mp all l (List.mem_range.mpr (by omega))
  unfold good at h
  rw [if_pos ⟨hl,hw⟩] at h
  have dv : 5*125 ∣ 5^l := by
    rw [show 5*125=(5:ℕ)^4 by decide]
    exact pow_dvd_pow 5 hl
  exact each_check_ok hr hq (dv.trans hd) hs h

set_option maxHeartbeats 1200000 in
private theorem table_seven {q r : ℕ} (hr : r=7*q+1) (hq : q < 77*49)
    (hd : 7^3 ∣ (r+1)^3-r^3) (hs : second 7 3 r) : False := by
  have h : (List.range 49).all (each_check 7 49 3) = true := by decide +kernel
  exact each_check_ok hr hq (show 7*49 ∣ (r+1)^3-r^3 by exact hd) hs h

private theorem five_height {l q r : ℕ} (hr : r=5*q+1)
    (hl : 4 ≤ l) (hw : 5 ∣ 2^l-1)
    (hd : 5^l ∣ (r+1)^l-r^l) (hs : second 5 l r) : 2000*l < r+1 := by
  by_contra! H
  obtain ⟨d,k,d2,dd,hk,hv⟩ :=
    rank_div (p:=5) (by decide) (by decide) (by omega : 0 < l) hd
  have d4 : d ≤ 4 := Nat.le_of_dvd (by decide : 0<5-1) dd
  have V : 5^l ∣ ((r+1)^d-(r+1-1)^d)*k := by simpa using hv
  have cut := power_cut (by omega : 1<r+1) d2 (by omega : 0<l) hk V H
  have hkbound (n : ℕ) (h : 7 ≤ n) : 8000*n < 5^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have h6 : k ≤ 6 := by by_contra! h; nlinarith [hkbound k h]
  have h24 : l ≤ 24 := by nlinarith
  exact table_five hr hl h24 hw (by omega) hd hs

private lemma margin_rank {a l r : ℕ} (ha : 15 ≤ a)
    (hb : 16*l < r+1 ∨ 31 < a ∧ 6 ≤ l ∧ 4*l < r+1) :
    Margin a (2*l/((r:ℝ)+1)) l := by
  let h := 2*(l : ℝ)/((r:ℝ)+1)
  have s : (0:ℝ)<r+1 := by positivity
  have ha' : (15:ℝ) ≤ a := by exact_mod_cast ha
  rcases hb with hh | ⟨ha'', hl6, hh⟩
  · have hh' : (16:ℝ)*l < r+1 := by exact_mod_cast hh
    have h0 : h ≤ 1/8 := by unfold h; rw [div_le_iff₀ s]; linarith
    refine ⟨show h ≤ 1/2 by linarith, Or.inl ?_⟩
    change 40 ≤ (3-4*h)*((a:ℝ)+1)
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (show (0:ℝ) ≤ a+1 by positivity)]
  · have hh' : (4:ℝ)*l < r+1 := by exact_mod_cast hh
    have h0 : h ≤ 1/2 := by unfold h; rw [div_le_iff₀ s]; linarith
    have ha31 : (31:ℝ)<a := by exact_mod_cast ha''
    refine ⟨h0, Or.inr ⟨hl6,?_⟩⟩
    change 32 ≤ (3-4*h)*((a:ℝ)+1)
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (show (0:ℝ) ≤ a+1 by positivity)]

/-- Every odd integral weight at least five is excluded from the
remaining left-hand tie, with no restrictions on the exponent or row. -/
theorem left_five {a m r l : ℕ} (ha : 5 ≤ a) (ho : Odd a) (hl : 0 < l)
    (hr : 1 ≤ r) (hm : 2*r+2 ≤ m)
    (hc : (a*m+a+2)/(2*a+1)=r+1)
    (hs : a*m < (r+1)*(a+1)+a*r)
    (hd : (a:ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l) :
    OMA.S_arxiv_2604_14639.x m l a r ≠ OMA.S_arxiv_2604_14639.x m l a (r+1) := by
  intro ht
  have hd' : a^l ∣ (r+1)^l-r^l := by
    have h : ((a^l:ℕ):ℤ) ∣ (((r+1)^l-r^l:ℕ):ℤ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)]
      push_cast
      exact hd
    exact_mod_cast h
  have hw := (Nat.le_div_iff_mul_le (show 0 < 2*a+1 by omega)).mp hc.ge
  let q := m-(2*r+1)
  have hq : q+(2*r+1)=m := Nat.sub_add_cancel (by omega)
  have hh := congrArg (fun n : ℕ => a*n) hq
  change a*(q+(2*r+1))=a*m at hh
  have cases : r=a*q ∨ r=a*q+1 := by
    have hu : a*q ≤ r := by nlinarith
    have hv : r ≤ a*q+1 := by nlinarith
    omega
  rcases cases with he | he
  · have hr0 := (dvd_pow_self _ hl.ne').trans hd'
    have z := (ZMod.natCast_eq_zero_iff _ a).mpr hr0
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _), he] at z
    push_cast at z
    rw [ZMod.natCast_self, zero_mul, zero_add, one_pow, zero_pow hl.ne', sub_zero] at z
    have h1 : a ∣ 1 := (ZMod.natCast_eq_zero_iff 1 a).mp (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) h1
    omega
  · have hrl : 2 ≤ r := by
      have := strict_base (by omega) hr hl hd'
      omega
    have hc2 := second_nec (by omega : 0<a) hrl ht
    have h : 3 ≤ l ∧ Valid a (2*l/((r:ℝ)+1)) l := by
      by_cases h5 : a=5
      · subst a
        have hv := residue he hl hd'
        have h4 : 4 ≤ l := by by_contra! H; interval_cases l <;> norm_num at hv
        have hh := five_height he h4 hv hd' hc2
        have hlt : (2000:ℝ)*l < r+1 := by exact_mod_cast hh
        refine ⟨by omega, Or.inr ⟨Or.inl ⟨by norm_num,h4⟩,?_⟩⟩
        rw [div_le_iff₀ (show (0:ℝ)<r+1 by positivity)]
        linarith
      have ha7 : 7 ≤ a := by obtain ⟨_,_⟩ := ho; omega
      by_cases h7 : a=7 ∧ l=3
      · obtain ⟨rfl,rfl⟩ := h7
        have hh : 2000*3 < r+1 := by
          by_contra! h
          exact table_seven he (by omega) hd' hc2
        have hlt : (2000:ℝ)*3 < r+1 := by exact_mod_cast hh
        refine ⟨by omega, Or.inr ⟨Or.inr ⟨by norm_num,rfl⟩,?_⟩⟩
        rw [div_le_iff₀ (show (0:ℝ)<r+1 by positivity)]
        push_cast
        linarith
      have hcub : a=7 → l≠3 := fun e e' => h7 ⟨e,e'⟩
      have h4room : 4 ≤ l ∧ Room a (2*l/((r:ℝ)+1)) l := by
        by_cases hu : 15 ≤ a
        · have hh := rank_range hu ho hr hl he hd'
          exact ⟨hh.1, Or.inl ⟨by exact_mod_cast hu,margin_rank hu hh.2⟩⟩
        · have hb : a ≤ 13 := by obtain ⟨_,_⟩ := ho; omega
          have h4 : 4 ≤ l := by
            have hv := residue he hl hd'
            have hbound : a ≤ 2^l-1 := Nat.le_of_dvd (by
              have := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hl
              norm_num at this
              omega) hv
            by_contra! hh
            interval_cases l <;> norm_num at hbound <;> omega
          have hh := narrow_rank ha7 hb ho hr h4 he hd'
          have hlt : (80:ℝ)*l < r+1 := by exact_mod_cast hh.2
          refine ⟨h4,Or.inr ⟨by exact_mod_cast (by omega : a<15),hh.1,?_⟩⟩
          rw [div_le_iff₀ (show (0:ℝ)<r+1 by positivity)]
          linarith

      exact ⟨by have := h4room.1; omega, Or.inl ⟨by exact_mod_cast ha7,h4room⟩⟩
    refine (ascent a m r l ha h.1 (by omega) h.2 ?_).ne ht
    rw [Nat.mul_sub]
    have hmul := Nat.mul_le_mul_left a (show r ≤ m by omega)
    rw [show a*m-a*r+2 = a*m+2-a*r by omega]
    rw [Nat.le_sub_iff_add_le (show a*r ≤ a*m+2 by omega)]
    nlinarith

end ModeArithmetic

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H1_R1.H1 := by
  intro l a m r hl ha ho hr hm hc hs hd
  exact ModeArithmetic.left_five ha ho hl hr hm hc hs hd
