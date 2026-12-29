import OMAReductions.R_oeis_a108069_R3_H1_R2_H2_R2
import Mathlib

/-!
# An absolute bound on the span of three nested factorial-product pairs

Source: https://oeis.org/A108069 and Daniel M. Kane,
https://cseweb.ucsd.edu/~dakane/Factorials.pdf (Conjectures 2 and 3).
The Diophantine target is the tail reduction on R3. Credit to
@ordinarybob for sorting the representations, @NONO6202 for an earlier
cubic bound, @Dope-Trope for logarithmic block and difference comparisons
and @wzwzwz9394 for the dyadic observation. The early estimates reuse the
author's PR #405428, now with upper blocks of length one allowed throughout.

We rule out log H >= 160 by summing binomial bounds in four directions
with the SAME prime weights. The two coordinates cannot both be so
concentrated while their sum and difference are so spread out.
The final corollary positive_limsup gives the precise asymptotic
consequence for the ordered positive pairs counted by the statement.
The global maximum in Conjecture 3 still needs a finite exclusion.
-/

/-!
Logarithmic estimates for two successive factorial blocks.
The exact bound with log comes from @Dope-Trope's A108069 contest note (12 Dec 2026).
We use upper tangent inequalities for logarithms, summed on both sides of a cut.
-/
namespace KaneBound
open Real

noncomputable def F (a : ℕ) : ℝ := log (a.factorial : ℝ)

lemma F_succ (a : ℕ) : F (a+1) = F a + log ((a:ℝ)+1) := by
  have h : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  unfold F
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) h.ne', add_comm]

lemma F_lower (a d : ℕ) :
    (d:ℝ) * log ((a:ℝ)+1) ≤ F (a+d) - F a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, F_succ, Nat.cast_succ, Nat.cast_add]
    have hh := log_le_log (by positivity : 0 < (a:ℝ)+1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) d] :
        (a:ℝ)+1 ≤ (a:ℝ)+d+1)
    linarith

lemma F_upper (a d : ℕ) :
    F (a+d) - F a ≤ (d:ℝ) * log ((a:ℝ)+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, F_succ, Nat.cast_succ, Nat.cast_add, ← add_assoc (a:ℝ) (d:ℝ) 1]
    by_cases hd : d = 0
    · simp [hd]
    have h := log_le_log (by positivity : 0 < (a:ℝ)+d)
      (by linarith : (a:ℝ)+d ≤ (a:ℝ)+d+1)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]

lemma tilt {z x y : ℝ} (hx : 0 < x) (hz : z ≤ x) (hxy : x ≤ y) :
    z * (log y - log x) ≤ y - x := by
  have hy := hx.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have g : log y - log x + 1 ≤ y / x := by linarith
  have le := (le_div_iff₀ hx).mp g
  have non := sub_nonneg.mpr (log_le_log hx hxy)
  linarith [mul_le_mul_of_nonneg_right hz non]

lemma left_piece (a d : ℕ) {z c : ℝ} (hz : z ≤ a+1)
    (hc : (a:ℝ)+d ≤ c) :
    2*z*((d:ℝ) * log c - (F (a+d) - F a)) ≤
      d*(2*c - 2*a - (d:ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, F_succ, Nat.cast_succ, Nat.cast_add]
    rw [Nat.cast_succ] at hc
    have h := tilt (z:=z) (x:= (a:ℝ)+d+1) (y:=c) (by positivity)
      (by linarith [Nat.cast_nonneg (α:=ℝ) d]) (by linarith)
    linarith only [ih (by linarith), h]

lemma right_piece (a d : ℕ) {z c : ℝ} (hc : 0 < c) (hz : z ≤ c)
    (ha : c ≤ (a:ℝ)+1) :
    2*z*(F (a+d) - F a - (d:ℝ)*log c) ≤
      d*(2*(a:ℝ) + d + 1 - 2*c) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, F_succ, Nat.cast_succ, Nat.cast_add]
    have h := tilt hc hz (y:= (a:ℝ)+d+1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) d])
    linarith only [ih,h]

lemma mean_gap (a d e : ℕ) {z : ℝ} (hz : z ≤ (a:ℝ)+1) :
    2*z*((d:ℝ)*(F (a+d+e) - F (a+d)) - (e:ℝ)*(F (a+d) - F a)) ≤
      d*e*((d:ℝ)+e) := by
  have hd : 0 ≤ (d:ℝ) := by positivity
  have he : 0 ≤ (e:ℝ) := by positivity
  let c := (a:ℝ)+d+1
  have l := left_piece a d (c:=c) hz (by unfold c; linarith)
  have r := right_piece (a+d) e (c:=c) (z:=z) (by unfold c; positivity)
    (by unfold c; linarith) (by unfold c; push_cast; linarith)
  rw [Nat.cast_add] at r
  linarith only [mul_le_mul_of_nonneg_left l he, mul_le_mul_of_nonneg_left r hd]

lemma mean_gap_pos (a d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    0 < (d:ℝ)*(F (a+d+e) - F (a+d)) - (e:ℝ)*(F (a+d) - F a) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have lg := Real.log_lt_log (by positivity : 0 < (a:ℝ)+d)
    (by linarith : (a:ℝ)+d < (a:ℝ)+d+1)
  have g := F_lower (a+d) e
  rw [Nat.cast_add] at g
  linarith only [mul_lt_mul_of_pos_left lg (mul_pos hd' he'),
    mul_le_mul_of_nonneg_left (F_upper a d) he'.le, mul_le_mul_of_nonneg_left g hd'.le]

end KaneBound

namespace KaneBound
open Real

lemma shorter {a d u p : ℕ} (hd : 0 < d) (_hp : 0 < p) (hsep : a+d ≤ u)
    (eq : F (a+d) - F a = F (u+p) - F u) : p < d := by
  by_contra! bad
  have dp : (d:ℝ) ≤ p := by exact_mod_cast bad
  have du : (a:ℝ) + d < (u:ℝ)+1 := by exact_mod_cast (show a+d < u+1 by omega)
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have non : 0 ≤ log ((u:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) u])
  have hlog := log_lt_log (by positivity) du
  exact (not_lt.mpr (F_lower u p)) (calc
    F (u+p) - F u = F (a+d) - F a := eq.symm
    _ ≤ d * log ((a:ℝ)+d) := F_upper a d
    _ < d * log ((u:ℝ)+1) := mul_lt_mul_of_pos_left hlog pos
    _ ≤ p * log ((u:ℝ)+1) := mul_le_mul_of_nonneg_right dp non)

lemma strict_slope {d e p q A B : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hA : 0 < A) (hl : 0 < d*B-e*A) (hr : 0 < q*A-p*B) : e*p < d*q := by
  apply lt_of_mul_lt_mul_right _ hA.le
  linarith only [mul_pos hp hl, mul_pos hd hr]

lemma log_core {z d e p q A B : ℝ}
    (hz : 1 < z) (hd : 0 < d) (he : 0 < e)
    (hp : 0 < p) (hq : 0 < q) (pd : p ≤ d) (qe : q ≤ e)
    (slope : 1+e*p ≤ d*q) (hA : d*log z ≤ A)
    (hl : 2*z*(d*B-e*A) ≤ d*e*(d+e))
    (hr : 2*z*(q*A-p*B) ≤ q*p*(q+p)) :
    2*z*(d*q-e*p)*log z ≤ p*(e*(d+e)+q*(q+p)) ∧
    4*z*log z ≤ (d+e)^3 := by
  have zpos : 0 < z := by linarith
  have gap : 1 ≤ d*q-e*p := by linarith
  have gap' : 0 < d*q-e*p := by linarith
  have first : 2*z*(d*q-e*p)*log z ≤ p*(e*(d+e)+q*(q+p)) := by
    apply le_of_mul_le_mul_left _ hd
    calc
      d * (2*z*(d*q-e*p)*log z) = (2*z*(d*q-e*p))*(d*log z) := by ring
      _ ≤ (2*z*(d*q-e*p))*A := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = p*(2*z*(d*B-e*A)) + d*(2*z*(q*A-p*B)) := by ring
      _ ≤ p*(d*e*(d+e)) + d*(q*p*(q+p)) := add_le_add
        (mul_le_mul_of_nonneg_left hl hp.le) (mul_le_mul_of_nonneg_left hr hd.le)
      _ = d*(p*(e*(d+e)+q*(q+p))) := by ring
  have aux : q*(q+p) ≤ e*(d+e) := mul_le_mul qe (by linarith) (by positivity) he.le
  have est : p*(e*(d+e)+q*(q+p)) ≤ d*(2*e*(d+e)) := by
    apply mul_le_mul pd (by linarith) (by positivity) hd.le
  have lz := log_pos hz
  have small : 2*z*log z ≤ 2*z*(d*q-e*p)*log z :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) gap) lz.le
  refine ⟨first, ?_⟩
  linarith only [small.trans (first.trans est),
    mul_nonneg (sq_nonneg (d-e)) (show 0 ≤ d+e by positivity)]

lemma block_slope {a d e u q p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hp : 0 < p) (hq : 0 < q)
    (eq₁ : F (a+d) - F a = F (u+q+p) - F (u+q))
    (eq₂ : F (a+d+e) - F (a+d) = F (u+q) - F u) :
    e*p < d*q := by
  have h₁ := mean_gap_pos a d e hd he
  have h₂ := mean_gap_pos u q p hq hp
  rw [← eq₁, ← eq₂] at h₂
  have hd' : 0 < (d:ℝ) := by positivity
  have hA := (mul_pos hd' (log_pos (by exact_mod_cast (show 1 < a+1 by omega) :
    1 < (a:ℝ)+1))).trans_le (F_lower a d)
  exact_mod_cast strict_slope hd' (by exact_mod_cast hp) hA h₁ h₂

theorem two_blocks {a d e u q p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hp : 0 < p) (hq : 0 < q)
    (sep : a+d+e ≤ u)
    (eq₁ : F (a+d) - F a = F (u+q+p) - F (u+q))
    (eq₂ : F (a+d+e) - F (a+d) = F (u+q) - F u) :
    2*((a:ℝ)+1)*((d:ℝ)*q-(e:ℝ)*p)*log ((a:ℝ)+1) ≤
      (p:ℝ)*((e:ℝ)*(d+e:ℝ)+(q:ℝ)*(q+p:ℝ)) ∧
    4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (d+e:ℝ)^3 := by
  have pd := shorter hd hp (by omega : a+d ≤ u+q) eq₁
  have qe := shorter he hq sep eq₂
  have slope := block_slope ha hd he hp hq eq₁ eq₂
  have hl := mean_gap a d e (z:=(a:ℝ)+1) le_rfl
  have hr := mean_gap u q p (z:=(a:ℝ)+1)
    (by exact_mod_cast (show a+1 ≤ u+1 by omega))
  rw [← eq₁, ← eq₂] at hr
  exact log_core (by exact_mod_cast (show 1 < a+1 by omega))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast pd.le) (by exact_mod_cast qe.le)
    (by exact_mod_cast (show 1 + e*p ≤ d*q by omega)) (F_lower a d) hl hr

end KaneBound

namespace KaneBound
open Real

lemma F_equal {a b v w : ℕ}
    (e : a.factorial * w.factorial = b.factorial * v.factorial) :
    F b - F a = F w - F v := by
  have u (r : ℕ) : (r.factorial : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.factorial_pos r)
  have q := congrArg (fun t : ℕ => log (t:ℝ)) e
  simp only [Nat.cast_mul, log_mul (u a) (u w), log_mul (u b) (u v)] at q
  unfold F
  linarith

theorem triple_estimates {a b c u v w : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cu : c ≤ u)
    (uv : u < v) (vw : v < w)
    (eq₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (eq₂ : b.factorial * v.factorial = c.factorial * u.factorial) :
    w-v < b-a ∧ v-u < c-b ∧ (c-b)*(w-v) < (b-a)*(v-u) ∧
    2*((a:ℝ)+1)*(((b-a:ℕ):ℝ)*(v-u:ℕ)-((c-b:ℕ):ℝ)*(w-v:ℕ))*log ((a:ℝ)+1) ≤
      ((w-v:ℕ):ℝ)*(((c-b:ℕ):ℝ)*(c-a:ℕ)+((v-u:ℕ):ℝ)*(w-u:ℕ)) ∧
    4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 := by
  have e₁ : F (a+(b-a)) - F a = F (u+(v-u)+(w-v)) - F (u+(v-u)) := by
    rw [Nat.add_sub_of_le ab.le, Nat.add_sub_of_le uv.le, Nat.add_sub_of_le vw.le]
    exact F_equal eq₁
  have e₂ : F (a+(b-a)+(c-b)) - F (a+(b-a)) = F (u+(v-u)) - F u := by
    rw [Nat.add_sub_of_le ab.le, Nat.add_sub_of_le bc.le, Nat.add_sub_of_le uv.le]
    exact F_equal eq₂
  have hd := Nat.sub_pos_of_lt ab
  have he := Nat.sub_pos_of_lt bc
  have hp := Nat.sub_pos_of_lt vw
  have hq := Nat.sub_pos_of_lt uv
  have sep : a+(b-a)+(c-b) ≤ u := by omega
  refine ⟨shorter hd hp (by omega : a+(b-a) ≤ u+(v-u)) e₁, shorter he hq sep e₂,
    block_slope ha hd he hp hq e₁ e₂, ?_⟩
  have main := two_blocks ha hd he hp hq sep e₁ e₂
  have s : ((c-a:ℕ):ℝ) = ((b-a:ℕ):ℝ)+((c-b:ℕ):ℝ) :=
    by exact_mod_cast (show c-a = b-a+(c-b) by omega)
  have t : ((w-u:ℕ):ℝ) = ((v-u:ℕ):ℝ)+((w-v:ℕ):ℝ) :=
    by exact_mod_cast (show w-u = v-u+(w-v) by omega)
  rw [s,t]
  exact main

lemma height_from_log {a H : ℕ} (ha : 0 < a)
    (bound : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    2*(a+1) < H^3 := by
  have lo : (2:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast (show 2 ≤ a+1 by omega)
  have logarithm : (1:ℝ)/2 < log ((a:ℝ)+1) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (log_le_log (by norm_num) lo)
  have g : 2*((a:ℝ)+1) < (H:ℝ)^3 := by
    linarith only [bound, mul_lt_mul_of_pos_left logarithm
      (show 0 < (a:ℝ)+1 by positivity)]
  exact_mod_cast g

theorem triple_height {a b c u v w : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cu : c ≤ u)
    (uv : u < v) (vw : v < w)
    (eq₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (eq₂ : b.factorial * v.factorial = c.factorial * u.factorial) :
    w-u < c-a ∧ c < (c-a)^3 := by
  obtain ⟨h₁,h₂,_,_,ht⟩ := triple_estimates ha ab bc cu uv vw eq₁ eq₂
  have small := height_from_log ha ht
  have sq : 4 ≤ (c-a)^2 :=
    by simpa using Nat.pow_le_pow_left (show 2 ≤ c-a by omega) 2
  have big := Nat.mul_le_mul_left (c-a) sq
  have mul : (c-a) * (c-a)^2 = (c-a)^3 := by ring
  omega

end KaneBound

/- The sorting argument is adapted from @ordinarybob, PR #137054,
R2 blob 20dc5899c1959d7b780356d3d2dc1e2f5343d596, Apache-2.0. -/
namespace KaneBound
open OMA.S_oeis_a108069 Finset

private theorem increasing_three {keys : Finset ℕ} (many : 2 < keys.card) :
    ∃ first ∈ keys, ∃ second ∈ keys, ∃ third ∈ keys, first < second ∧ second < third := by
  obtain ⟨first, second, third, hf, hs, ht, fs, ft, st⟩ := Finset.two_lt_card_iff.mp many
  by_cases front : first < second
  · by_cases last : second < third
    · exact ⟨first, hf, second, hs, third, ht, front, last⟩
    · by_cases mid : first < third
      · exact ⟨first, hf, third, ht, second, hs, mid, by omega⟩
      · exact ⟨third, ht, first, hf, second, hs, by omega, front⟩
  · by_cases last : first < third
    · exact ⟨second, hs, first, hf, third, ht, by omega, last⟩
    · by_cases mid : second < third
      · exact ⟨second, hs, third, ht, first, hf, mid, by omega⟩
      · exact ⟨third, ht, second, hs, first, hf, by omega, by omega⟩

private theorem upper_falls {left middle top center : ℕ} (positive : 1 ≤ left) (rise : left < middle)
    (equal : left.factorial * top.factorial = middle.factorial * center.factorial) : center < top := by
  by_contra! reverse
  have less := Nat.mul_lt_mul_of_pos_right ((Nat.factorial_lt positive).mpr rise) top.factorial_pos
  have more := Nat.mul_le_mul_left middle.factorial (Nat.factorial_le reverse)
  omega

theorem counting (value : ℕ) (avoid : ∀ a b c u v w : ℕ,
    0 < a → a < b → b < c → c ≤ u → u < v → v < w →
    a.factorial * w.factorial = value → b.factorial * v.factorial = value →
    c.factorial * u.factorial = value → False) : a value ≤ 4 := by
  classical
  let pairs := ((Icc 1 value ×ˢ Icc 1 value).filter fun pair : ℕ × ℕ =>
    pair.1.factorial * pair.2.factorial = value)
  let sorted := pairs.filter fun pair => pair.1 ≤ pair.2
  let keys := sorted.image Prod.fst
  have data {pair : ℕ × ℕ} (member : pair ∈ pairs) :
      1 ≤ pair.1 ∧ pair.1 ≤ value ∧ 1 ≤ pair.2 ∧ pair.2 ≤ value ∧
      pair.1.factorial * pair.2.factorial = value := by
    simp only [pairs, mem_filter, mem_product, mem_Icc] at member
    exact ⟨member.1.1.1, member.1.1.2, member.1.2.1, member.1.2.2, member.2⟩
  have item {key : ℕ} (h : key ∈ keys) :
      ∃ upper, 1 ≤ key ∧ key ≤ upper ∧ key.factorial * upper.factorial = value := by
    obtain ⟨pair, member, rfl⟩ := mem_image.mp h
    obtain ⟨both, order⟩ := mem_filter.mp member
    have info := data both
    exact ⟨pair.2, info.1, order, info.2.2.2.2⟩
  have bound : keys.card ≤ 2 := by
    by_contra! tooMany
    obtain ⟨left, hl, middle, hm, right, hr, lm, mr⟩ := increasing_three tooMany
    obtain ⟨top, lp, _, ef⟩ := item hl
    obtain ⟨center, mp, _, es⟩ := item hm
    obtain ⟨bottom, _, rb, et⟩ := item hr
    have first := ef.trans es.symm
    have second := es.trans et.symm
    exact avoid left middle right bottom center top lp lm mr rb (upper_falls mp mr second)
      (upper_falls lp lm first) ef es et
  have injective : Set.InjOn Prod.fst (sorted : Set (ℕ × ℕ)) := by
    rintro ⟨first, upper⟩ hFirst ⟨second, other⟩ hSecond same
    change first = second at same
    subst second
    have info := data (mem_filter.mp hFirst).1
    have also := data (mem_filter.mp hSecond).1
    have equal : upper.factorial = other.factorial := Nat.mul_left_cancel first.factorial_pos
      (info.2.2.2.2.trans also.2.2.2.2.symm)
    have agree : upper = other := by
      by_cases large : 1 < upper ∨ 1 < other
      · exact (Nat.factorial_inj' large).mp equal
      · have hu : 1 ≤ upper := info.2.2.1
        have ho : 1 ≤ other := also.2.2.1
        omega
    cases agree
    rfl
  have sortedBound : sorted.card ≤ 2 := (card_image_of_injOn injective).symm.le.trans bound
  have cover : pairs ⊆ sorted ∪ sorted.image Prod.swap := by
    rintro ⟨first, second⟩ member
    by_cases order : first ≤ second
    · exact mem_union_left _ (mem_filter.mpr ⟨member, order⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(second, first), mem_filter.mpr ⟨?_, by omega⟩, rfl⟩)
      obtain ⟨lo, hi, lo', hi', eq⟩ := data member
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨lo', hi'⟩, mem_Icc.mpr ⟨lo, hi⟩⟩,
        (Nat.mul_comm _ _).trans eq⟩
  change pairs.card ≤ 4
  have total := (card_le_card cover).trans (card_union_le _ _)
  have imageBound : (sorted.image Prod.swap).card ≤ sorted.card := card_image_le
  omega


/-- The largest larger index is bounded in terms of the smaller indices' span. -/
theorem index_bound {a b c u v w K : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cu : c ≤ u)
    (uv : u < v) (vw : v < w)
    (eq₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (eq₂ : b.factorial * v.factorial = c.factorial * u.factorial)
    (span : c-a ≤ K) : w ≤ (K^3).factorial + K := by
  obtain ⟨hw,hc⟩ := triple_height ha ab bc cu uv vw eq₁ eq₂
  have hv : (u+1)*u.factorial ≤ c.factorial * u.factorial := by
    rw [← Nat.factorial_succ, ← eq₂]
    exact (Nat.factorial_le uv).trans (Nat.le_mul_of_pos_left _ b.factorial_pos)
  have hu := Nat.le_of_mul_le_mul_right hv u.factorial_pos
  have hc' := Nat.factorial_le (hc.le.trans (Nat.pow_le_pow_left span 3))
  omega

/-- The hypothesis here is only the span bound, proved on paper in Kane.md. -/
theorem eventually_at_most_four {K : ℕ}
    (span : ∀ a b c u v w : ℕ, 0 < a → a < b → b < c → c ≤ u → u < v → v < w →
      a.factorial * w.factorial = b.factorial * v.factorial →
      b.factorial * v.factorial = c.factorial * u.factorial → c-a ≤ K) (N : ℕ)
    (big : ((K^3).factorial + K).factorial ^ 2 < N) : a N ≤ 4 := by
  apply counting
  intro a b c u v w ha ab bc cu uv vw e1 e2 e3
  have x := e1.trans e2.symm
  have y := e2.trans e3.symm
  have bd := index_bound ha ab bc cu uv vw x y (span a b c u v w ha ab bc cu uv vw x y)
  have aa : a ≤ (K^3).factorial + K := by omega
  apply not_le.mpr big
  rw [← e1, sq]
  exact Nat.mul_le_mul (Nat.factorial_le aa) (Nat.factorial_le bd)

end KaneBound

namespace KaneBound
open OMA.S_oeis_a108069 Finset

/-- Ordered representations of the iterated factorial. -/
theorem four_examples (s : ℕ) (hs : 3 ≤ s) :
    4 ≤ a s.factorial.factorial := by
  let t := s.factorial
  have st : s < t-1 := by
    have s3 : 3 ≤ s := hs
    have f : 2 ≤ s-1 := by omega
    have g := Nat.factorial_le f
    change 2 ≤ (s-1).factorial at g
    have e : t = s * (s-1).factorial := by
      unfold t
      have e := Nat.factorial_succ (s-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
      exact e
    have m := Nat.mul_le_mul_left s g
    omega
  have tpos : 1 ≤ t := by omega
  have tt : t < t.factorial := Nat.lt_factorial_self (by omega)
  have eq : s.factorial * (t-1).factorial = t.factorial := by
    have e := Nat.factorial_succ (t-1)
    rw [Nat.sub_add_cancel tpos] at e
    exact e.symm
  let examples : Finset (ℕ × ℕ) := {(1,t),(t,1),(s,t-1),(t-1,s)}
  have size : examples.card = 4 := by
    have ne1 : 1 ≠ t := by omega
    have ne2 : 1 ≠ s := by omega
    have ne3 : 1 ≠ t-1 := by omega
    have ne4 : t ≠ s := by omega
    have ne5 : t ≠ t-1 := by omega
    have ne6 : s ≠ t-1 := by omega
    simp [examples,ne1,ne2,ne3,ne4,ne5,ne6]
  change 4 ≤ ((Icc 1 t.factorial ×ˢ Icc 1 t.factorial).filter
    fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = t.factorial).card
  calc
    _ = examples.card := size.symm
    _ ≤ _ := by
      apply card_le_card
      intro p mem
      simp only [examples, mem_insert, mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by constructor <;> omega),
          mem_Icc.mpr (by constructor <;> omega)⟩, by simp⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by constructor <;> omega),
          mem_Icc.mpr (by constructor <;> omega)⟩, by simp⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by constructor <;> omega),
          mem_Icc.mpr (by constructor <;> omega)⟩, eq⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by constructor <;> omega),
          mem_Icc.mpr (by constructor <;> omega)⟩, (Nat.mul_comm _ _).trans eq⟩

theorem unbounded_examples : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ 4 ≤ a n := by
  intro N
  let s := N+3
  have hs : 3 ≤ s := by unfold s; omega
  have first := Nat.lt_factorial_self hs
  have second := Nat.lt_factorial_self (show 3 ≤ s.factorial by omega)
  exact ⟨s.factorial.factorial, by unfold s at *; omega, four_examples s hs⟩

/-- The two assertions in the public asymptotic formulation.
The finite-span assumption is explicit. -/
theorem asymptotic_version {K : ℕ}
    (span : ∀ a b c u v w : ℕ, 0 < a → a < b → b < c → c ≤ u → u < v → v < w →
      a.factorial * w.factorial = b.factorial * v.factorial →
      b.factorial * v.factorial = c.factorial * u.factorial → c-a ≤ K) :
    (∃ N : ℕ, ∀ n > N, a n ≤ 4) ∧ (∀ M : ℕ, ∃ n > M, a n = 4) := by
  let N := ((K^3).factorial + K).factorial ^ 2
  refine ⟨⟨N, eventually_at_most_four span⟩, ?_⟩
  intro M
  obtain ⟨n, hn, h⟩ := unbounded_examples (max M N)
  exact ⟨n, by omega, Nat.le_antisymm (eventually_at_most_four span n (by unfold N at hn; omega)) h⟩

end KaneBound

namespace KaneBound
open Finset

/-- In a block staying in one dyadic interval of width 2^(M+1), the
binomial part has no binary carry of order greater than M. -/
lemma carries_inside {lo top M : ℕ} (ord : lo ≤ top)
    (inside : lo / 2^(M+1) = top / 2^(M+1)) :
    (top.choose (top-lo)).factorization 2 ≤ M := by
  rw [Nat.factorization_choose Nat.prime_two (Nat.sub_le top lo)
    (Nat.lt_succ_self (Nat.log 2 top))]
  refine le_trans (Finset.card_le_card (t := Finset.Ico 1 (M+1)) ?_) (by simp)
  intro i hi
  obtain ⟨hi, carry⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, ?_⟩
  by_contra! high
  have same : lo / 2^i = top / 2^i := by
    have decomp : 2^i = 2^(M+1) * 2^(i-(M+1)) := by
      rw [← pow_add, Nat.add_sub_of_le high]
    rw [decomp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, inside]
  rw [show top-(top-lo)=lo by omega] at carry
  have divs := Nat.add_div (a := top-lo) (b := lo) (show 0 < 2^i by positivity)
  rw [Nat.sub_add_cancel ord, if_pos carry, same] at divs
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_left _ _))) divs

/-- Two adjacent blocks of total length shorter than a dyadic interval
cannot both meet a boundary of such intervals in their interiors or at
their right endpoint. -/
lemma one_inside {u v w L : ℕ} (uv : u ≤ v) (vw : v ≤ w)
    (small : w-u < L) :
    u / L = v / L ∨ v / L = w / L := by
  have pos : 0 < L := by omega
  have su := Nat.mod_lt u pos
  have dd := Nat.mod_add_div u L
  have endpt : w / L < u / L + 2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [add_mul, mul_comm (u/L) L]
    omega
  have a := Nat.div_le_div_right uv (c := L)
  have b := Nat.div_le_div_right vw (c := L)
  omega

/-- If an upper product contains d! as a divisor, its number of
factors cannot fall short of d by as much as twice the dyadic order. -/
lemma carry_excess {lo top d M : ℕ} (ord : lo ≤ top) (base : 2 ≤ M)
    (inside : lo / 2^(M+1) = top / 2^(M+1))
    (dv : d.factorial ∣ top.descFactorial (top-lo)) :
    d < top-lo + 2*M := by
  by_contra! large
  rw [Nat.descFactorial_eq_factorial_mul_choose] at dv
  have both := (Nat.factorial_mul_factorial_dvd_factorial_add (top-lo) (2*M)).trans
    ((Nat.factorial_dvd_factorial large).trans dv)
  have cut : (2*M).factorial ∣ top.choose (top-lo) :=
    (mul_dvd_mul_iff_left (Nat.factorial_ne_zero (top-lo))).mp both
  have k := Nat.factorization_le_factorization_of_dvd_right (a := 2) cut
    (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (Nat.sub_le _ _))
  rw [Nat.factorization_factorial_mul Nat.prime_two] at k
  have val := Nat.factorization_le_factorization_of_dvd_right (a := 2)
    (Nat.dvd_factorial (by decide : 0 < 2) base) (by decide) (Nat.factorial_ne_zero M)
  rw [Nat.prime_two.factorization_self] at val
  have upper := carries_inside ord inside
  omega

end KaneBound

/-!
From the outer interval exclusion to the asymptotic assertion.
We include a single-factor upper block, where the bound in the
reduction from #405428 had used two factors. The sorted triples
and the product cancellation follow @ordinarybob (#137054).
-/
namespace KaneBound
open OMA.S_oeis_a108069

lemma cancel_two_blocks {a b v w : ℕ} (ab : a ≤ b) (vw : v ≤ w)
    (eq : a.factorial * w.factorial = b.factorial * v.factorial) :
    b.descFactorial (b-a) = w.descFactorial (w-v) := by
  have rule (i j : ℕ) (ij : i ≤ j) :
      i.factorial * j.descFactorial (j-i) = j.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le j i)
    rwa [show j-(j-i) = i by omega] at h
  apply Nat.mul_left_cancel (Nat.mul_pos a.factorial_pos v.factorial_pos)
  rw [mul_right_comm, rule a b ab, ← eq, mul_assoc, rule v w vw]

lemma carry_tiny_height {u lo top low c d M : ℕ}
    (base : 2 ≤ M) (start : u ≤ lo) (len : lo < top) (endpt : low ≤ c)
    (inside : lo / 2^(M+1) = top / 2^(M+1))
    (dv : d.factorial ∣ top.descFactorial (top-lo))
    (same : low.descFactorial d = top.descFactorial (top-lo))
    (cp : 0 < c) :
    u < c^(2*M+2) := by
  have lim := carry_excess (by omega : lo ≤ top) base inside dv
  have mh : d ≤ (2*M+2) * (top-lo) := by
    have p := Nat.mul_le_mul_left (2*M) (show 1 ≤ top-lo by omega)
    rw [add_mul]
    rw [mul_one] at p
    omega
  have lb : (u+1)^(top-lo) ≤ (c^(2*M+2))^(top-lo) := by
    rw [← pow_mul]
    calc
      _ ≤ (top+1-(top-lo))^(top-lo) := Nat.pow_le_pow_left (by omega) _
      _ ≤ top.descFactorial (top-lo) := Nat.pow_sub_le_descFactorial _ _
      _ = low.descFactorial d := same.symm
      _ ≤ low^d := Nat.descFactorial_le_pow _ _
      _ ≤ c^d := Nat.pow_le_pow_left endpt _
      _ ≤ c^((2*M+2)*(top-lo)) := Nat.pow_le_pow_right cp mh
  by_contra! bad
  exact (not_lt_of_ge lb) (Nat.pow_lt_pow_left (show c^(2*M+2) < u+1 by omega)
    (show top-lo ≠ 0 by omega))

lemma any_upper_bound {a b c u v w : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cu : c ≤ u)
    (uv : u < v) (vw : v < w)
    (eq₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (eq₂ : b.factorial * v.factorial = c.factorial * u.factorial) :
    w < 2*c^(2*Nat.log 2 (c-a)+2) := by
  obtain ⟨left,right,_,_,_⟩ := triple_estimates ha ab bc cu uv vw eq₁ eq₂
  have gap : w-u+2 ≤ c-a := by omega
  have ww : w < 2*u := by omega
  have first := cancel_two_blocks ab.le vw.le eq₁
  have second := cancel_two_blocks bc.le uv.le eq₂
  have d1 : (b-a).factorial ∣ w.descFactorial (w-v) := by
    rw [← first, Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_right _ _
  have d2 : (c-b).factorial ∣ v.descFactorial (v-u) := by
    rw [← second, Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_right _ _
  let M := Nat.log 2 (c-a)
  have base : 2 ≤ M :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have span : w-u < 2^(M+1) :=
    lt_of_lt_of_le (by omega : w-u < c-a) (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  apply lt_trans ww
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  rcases one_inside uv.le vw.le span with early | late
  · exact carry_tiny_height base le_rfl uv le_rfl early d2 second (by omega)
  · exact carry_tiny_height base uv.le vw bc.le late d1 first (by omega)

/-- The uniform bound has no side condition on the two inner cuts. -/
theorem span_of_outer (large : ∀ ⦃a c u w : ℕ⦄, 0 < a → a < c → c ≤ u → u < w → w-u ≤ c-a →
    160 ≤ Real.log ((c-a:ℕ):ℝ) → w < 2*c^(2*Nat.log 2 (c-a)+2) →
    4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
    c.descFactorial (c-a) ≠ w.descFactorial (w-u))
    {a b c u v w : ℕ} (ha : 0 < a) (ab : a < b) (bc : b < c) (cu : c ≤ u)
    (uv : u < v) (vw : v < w)
    (eq₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (eq₂ : b.factorial * v.factorial = c.factorial * u.factorial) :
    Real.log ((c-a:ℕ):ℝ) < 160 := by
  obtain ⟨left,right,_,_,cube⟩ := triple_estimates ha ab bc cu uv vw eq₁ eq₂
  by_contra! bk
  exact large ha (by omega) cu (by omega) (by omega) bk
    (any_upper_bound ha ab bc cu uv vw eq₁ eq₂) cube
    (cancel_two_blocks (by omega) (by omega) (eq₁.trans eq₂))

end KaneBound

/-!
# Large equal products of disjoint intervals

For each prime in the lower binomial coefficient, use Kummer to select
one multiple in each interval. Preserve the same prime weight for the
two chosen coordinates, their difference and their sum. Every length n
window in each projection admits a common binomial estimate. Summing the
window bounds with the consecutive differences of squares lets us apply
the parallelogram identity at each prime. The resulting four estimates
are incompatible for log H at least 160.

Earlier binary, logarithmic and common-difference ideas appear in the A108069 public notes
by @wzwzwz9394, @Dope-Trope and @NONO6202. This proof also uses the
termwise ratio comparison from the team's interval analysis.
-/

namespace KaneProjection

open Finset

lemma carry {t n p i : ℕ} (h : n ≤ t) (hp : 0 < p) :
    p^i ≤ n % p^i + (t-n) % p^i ↔ t / p^i = n / p^i + (t-n) / p^i + 1 := by
  have hdiv := Nat.add_div (a:=n) (b:=t-n) (pow_pos hp i)
  rw [Nat.add_sub_of_le h] at hdiv
  split at hdiv <;> omega

/-- A binomial coefficient valuation can be witnessed in its numerator interval. -/
lemma witness {t n p : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n ≤ t) :
    ∃ x : ℕ, t-n < x ∧ x ≤ t ∧ p^((t.choose n).factorization p) ∣ x := by
  let e := (t.choose n).factorization p
  by_cases he : e = 0
  · refine ⟨t,by omega,le_rfl,?_⟩
    change p^e ∣ t
    rw [he, pow_zero]
    exact one_dvd _
  let s := (Ico 1 (Nat.log p t + 1)).filter fun i => p^i ≤ n % p^i + (t-n) % p^i
  have hc : e = s.card := Nat.factorization_choose hp h (Nat.lt_succ_self _)
  obtain ⟨i,hi,he'⟩ : ∃ i ∈ s, e ≤ i := by
    by_contra! fail
    have sub : s ⊆ Ico 1 e := by
      intro i hi
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1,fail i hi⟩
    have sm := card_le_card sub
    rw [Nat.card_Ico] at sm
    omega
  have step := (carry h hp.pos).mp (mem_filter.mp hi).2
  refine ⟨t / p^i * p^i,?_,Nat.div_mul_le_self _ _,?_⟩
  · by_contra! bad
    have L := (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).mpr bad
    rw [step] at L
    exact Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_add_left _ _)) L
  · exact (pow_dvd_pow p he').trans (dvd_mul_left _ _)

/-- In any short positive interval containing such a witness, the excess
over the first log_p H levels belongs to its binomial coefficient. -/
lemma capture {t n x p e H : ℕ} (hp : p.Prime) (h : n ≤ t)
    (hn : n ≤ H) (hx : t-n < x) (hi : x ≤ t) (hd : p^e ∣ x) :
    e - Nat.log p H ≤ (t.choose n).factorization p := by
  have he : e ≤ Nat.log p t :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hd).trans hi)
  rw [Nat.factorization_choose hp h (Nat.lt_succ_self _)]
  have test : Ico (Nat.log p H+1) (e+1) ⊆
      (Ico 1 (Nat.log p t + 1)).filter (fun i => p^i ≤ n % p^i + (t-n) % p^i) := by
    intro i hi'
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi'
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    have hi'' : p^i ∣ x := (pow_dvd_pow p (show i ≤ e by omega)).trans hd
    have zero : n / p^i = 0 := Nat.div_eq_of_lt
      (hn.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt ha))
    have step : (t-n) / p^i < t / p^i := by
      by_contra! bad
      have b : x / p^i ≤ t / p^i := Nat.div_le_div_right hi
      have r := Nat.mul_le_mul_right (p^i) (b.trans bad)
      rw [Nat.div_mul_cancel hi''] at r
      have : x ≤ t-n := r.trans (Nat.div_mul_le_self _ _)
      omega
    have hdiv := Nat.add_div (a:=n) (b:=t-n) (pow_pos hp.pos i)
    rw [Nat.add_sub_of_le h,zero] at hdiv
    split at hdiv <;> omega
  simpa using card_le_card test

lemma paired {c H w h : ℕ} (hc : H ≤ c) (hw : h ≤ w) (pos : 0 < h) (short : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) :
    ∃ x y : ℕ → ℕ, ∀ p ∈ (c.choose H).primeFactors,
      c-H < x p ∧ x p ≤ c ∧ w-h < y p ∧ y p ≤ w ∧
      p^((c.choose H).factorization p) ∣ x p ∧
      p^((c.choose H).factorization p) ∣ y p := by
  have hdiv : c.choose H ∣ w.choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at eq
    obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial short
    rw [hk,mul_assoc] at eq
    rw [← Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) eq]
    exact dvd_mul_left _ _
  have vle := (Nat.factorization_le_iff_dvd (Nat.choose_ne_zero hc)
    (Nat.choose_ne_zero hw)).mpr hdiv
  have pick (p : ℕ) (hp : Nat.Prime p) :
      ∃ x y : ℕ, c-H < x ∧ x ≤ c ∧ w-h < y ∧ y ≤ w ∧
      p^((c.choose H).factorization p) ∣ x ∧
      p^((c.choose H).factorization p) ∣ y := by
    obtain ⟨x,hx,tx,dx⟩ := witness hp (by omega) hc
    obtain ⟨y,hy,ty,dy⟩ := witness hp pos hw
    exact ⟨x,y,hx,tx,hy,ty,dx,(pow_dvd_pow p (vle p)).trans dy⟩
  choose! x y spec using pick
  exact ⟨x,y,fun p hp => spec p (Nat.prime_of_mem_primeFactors hp)⟩

end KaneProjection

namespace KaneProjection

open Finset Real

noncomputable def dose (N H p : ℕ) : ℝ :=
  ((N.factorization p - Nat.log p H : ℕ):ℝ) * log p

lemma dose_nonneg (N H p : ℕ) : 0 ≤ dose N H p := by
  unfold dose
  by_cases hp : p = 0
  · simp [hp]
  exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))

lemma log_sum {N : ℕ} (hn : N ≠ 0) :
    (∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * log p) = log N := by
  have eq := congrArg (fun t : ℕ => log t) (Nat.prod_primeFactors_pow_factorization hn)
  rw [Nat.cast_prod, log_prod] at eq
  · simp only [Nat.cast_pow,log_pow] at eq
    exact eq.symm
  · intro p hp
    have : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

lemma log_partial {N : ℕ} (hn : N ≠ 0) (s : Finset ℕ) :
    (∑ p ∈ s, (N.factorization p : ℝ) * log p) ≤ log N := by
  rw [← log_sum hn]
  have eq : (∑ p ∈ s ∩ N.primeFactors, (N.factorization p : ℝ) * log p) =
      (∑ p ∈ s, (N.factorization p : ℝ) * log p) := by
    refine sum_subset inter_subset_left ?_
    intro p hp notin
    have h : p ∉ N.primeFactors := fun h => notin (mem_inter.mpr ⟨hp,h⟩)
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at h
    simp [not_not.mp h]
  rw [← eq]
  refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
  intro p hp _
  exact mul_nonneg (by positivity)
    (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

lemma mass_floor {N H : ℕ} (hn : N ≠ 0) :
    log N - Chebyshev.psi H ≤ ∑ p ∈ N.primeFactors, dose N H p := by
  rw [Chebyshev.psi_eq_log_lcmUpto, ← log_sum hn]
  refine le_trans (sub_le_sub_left (log_partial (Nat.lcmUpto_ne_zero H) N.primeFactors) _) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_lcmUpto H h, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast h.one_le))
  rw [sub_le_iff_le_add]
  exact_mod_cast (show N.factorization p ≤ N.factorization p - Nat.log p H + Nat.log p H by omega)

lemma lower {c H : ℕ} (hc : H ≤ c) (hH : 0 < H) :
    (H:ℝ) * (log (c+1-H:ℕ) - log H) - Chebyshev.psi H ≤
      ∑ p ∈ (c.choose H).primeFactors, dose (c.choose H) H p := by
  refine le_trans (sub_le_sub_right ?_ _) (mass_floor (Nat.choose_ne_zero hc))
  have h0 : 0 < c+1-H := by omega
  have h1 := Nat.choose_pos hc
  have hl := Nat.pow_sub_le_descFactorial c H
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hl
  have hs := hl.trans (Nat.mul_le_mul_right (c.choose H) (Nat.factorial_le_pow H))
  have ht : ((c+1-H:ℕ):ℝ)^H ≤ (H:ℝ)^H * (c.choose H:ℝ) := by exact_mod_cast hs
  have hf := log_le_log (by positivity) ht
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hf
  linarith

lemma log_binom {t n B H : ℕ} (hn : n ≤ t) (ht : t ≤ B) (hH : 0 < H)
    (hB : 0 < B) :
    log (t.choose n) ≤ (n:ℝ)*(log B-log H)+H := by
  have h1 : ((t.choose n):ℝ) ≤ (B:ℝ)^n / n.factorial :=
    (Nat.choose_le_pow_div n t).trans (by gcongr)
  have h2 := Real.pow_div_factorial_le_exp (H:ℝ) (by positivity) n
  have hb := Nat.choose_pos hn
  have hf := Nat.factorial_pos n
  have a := log_le_log (by positivity) h1
  have b := log_le_log (by positivity) h2
  rw [log_div (by positivity) (by positivity), log_pow] at a
  rw [log_div (by positivity) (by positivity), log_pow, log_exp] at b
  linarith

def Window (s : Finset ℕ) (m : ℕ → ℝ) (f : ℕ → ℕ) (H : ℕ) (A : ℝ) : Prop :=
  ∀ t n : ℕ, n ≤ H → n ≤ t →
    ∑ p ∈ s with t-n < f p ∧ f p ≤ t, m p ≤ (n:ℝ)*A+H

theorem capacity {N B H : ℕ} (hp : 0 < H) (hB : H ≤ B) (f : ℕ → ℕ)
    (hit : ∀ p ∈ N.primeFactors, 0 < f p ∧ f p ≤ B ∧ p^(N.factorization p) ∣ f p) :
    Window N.primeFactors (dose N H) f H (log B-log H) := by
  intro t n hn ht
  have ord : n ≤ min t B := le_min ht (hn.trans hB)
  refine le_trans ?_ (log_binom ord (min_le_right t B) hp (hp.trans_le hB))
  refine le_trans ?_ (log_partial (Nat.choose_ne_zero ord)
    (N.primeFactors.filter fun p => t-n < f p ∧ f p ≤ t))
  refine sum_le_sum fun p hx => ?_
  obtain ⟨mem,lo,hi⟩ := mem_filter.mp hx
  have hpr := Nat.prime_of_mem_primeFactors mem
  obtain ⟨_,hh,hd⟩ := hit p mem
  have he := capture hpr ord hn (lt_of_le_of_lt (Nat.sub_le_sub_right (min_le_left t B) n) lo)
    (le_min hi hh) hd
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he)
    (log_nonneg (by exact_mod_cast hpr.one_le))

end KaneProjection

namespace KaneProjection

open Finset

def radius (x t : ℕ) := x-t+(t-x)

noncomputable def layer (s : Finset ℕ) (m : ℕ → ℝ) (f : ℕ → ℕ) (t r : ℕ) : ℝ :=
  ∑ p ∈ s, m p * ((min (radius (f p) t) r:ℕ):ℝ)^2

noncomputable def moment (s : Finset ℕ) (m : ℕ → ℝ) (f : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ p ∈ s, m p * ((f p:ℝ) - t)^2

lemma radius_sq (x t : ℕ) : ((radius x t:ℕ):ℝ)^2 = ((x:ℝ) - t)^2 := by
  rcases le_total x t with h | h
  · rw [show radius x t = t-x by unfold radius;omega, Nat.cast_sub h]
    ring
  · rw [show radius x t = x-t by unfold radius;omega, Nat.cast_sub h]

variable {s : Finset ℕ} {m : ℕ → ℝ} {f : ℕ → ℕ} {t H B : ℕ} {A : ℝ}

lemma increment (s : Finset ℕ) (m : ℕ → ℝ) (f : ℕ → ℕ) (t r : ℕ) :
    layer s m f t (r+1) = layer s m f t r +
    (2*(r:ℝ)+1) * ∑ p ∈ s with r < radius (f p) t, m p := by
  rw [layer, layer, sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hr : r < radius (f p) t
  · rw [if_pos hr,min_eq_right (Nat.succ_le_of_lt hr),min_eq_right hr.le,Nat.cast_succ]
    ring
  · rw [if_neg hr,min_eq_left (by omega),min_eq_left (by omega)]
    ring

lemma tail {r : ℕ} (win : Window s m f H A) (lo : B < t) (bound : B ≤ H)
    (edge : ∀ p ∈ s, radius (f p) t ≤ B) (hr : r < B) :
    (∑ p ∈ s with r < radius (f p) t, m p) ≤
      2 * (((B:ℝ) - r)*A+H) := by
  have h1 := win (t-r-1) (B-r) (by omega) (by omega)
  have h2 := win (t+B) (B-r) (by omega) (by omega)
  rw [two_mul,← Nat.cast_sub hr.le]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := edge p hp
  unfold radius at *
  split_ifs <;> first | omega | ring

lemma center {r : ℕ} (win : Window s m f H A) (lo : r < t) (hr : r < H) :
    (∑ p ∈ s, m p) ≤ (∑ p ∈ s with r < radius (f p) t, m p) +
      (2*(r:ℝ)+1)*A+2*H := by
  have h1 := win t (r+1) (by omega) (by omega)
  have h2 := win (t+r) r (by omega) (by omega)
  rw [show (∑ p ∈ s with r < radius (f p) t, m p) + (2*(r:ℝ)+1)*A+2*H =
      (∑ p ∈ s with r < radius (f p) t, m p) +
      ((((r+1:ℕ):ℝ) * A + H) + ((r:ℝ)*A+H)) by push_cast;ring]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (add_le_add h1 h2))
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold radius
  split_ifs <;> first | omega | ring

lemma upper (win : Window s m f H A) (lo : B < t) (bound : B ≤ H)
    (edge : ∀ p ∈ s, radius (f p) t ≤ B) :
    moment s m f t ≤ ((B:ℝ)*(B+1)*(2*B+1)/3)*A + 2*B^2*(H:ℝ) := by
  have full (r : ℕ) (hr : r ≤ B) : layer s m f t r ≤
      (2*B*(r:ℝ)^2 - (r:ℝ)*(r-1)*(4*r+1)/3)*A + 2*(r:ℝ)^2*H := by
    induction r with
    | zero => simp [layer]
    | succ r ih =>
      rw [increment]
      have q := mul_le_mul_of_nonneg_left (tail win lo bound edge hr)
        (by positivity : (0:ℝ) ≤ 2*(r:ℝ)+1)
      refine le_trans (add_le_add (ih (by omega)) q) (le_of_eq ?_)
      push_cast
      ring
  have eq : moment s m f t = layer s m f t B := by
    refine sum_congr rfl fun p hp => ?_
    rw [min_eq_left (edge p hp),radius_sq]
  rw [eq]
  exact (full B le_rfl).trans (le_of_eq (by ring))

lemma lower_moment (win : Window s m f H A) (lo : B ≤ t) (bound : B ≤ H)
    (pos : ∀ p ∈ s, 0 ≤ m p) :
    (B:ℝ)^2 * (∑ p ∈ s, m p) ≤ moment s m f t +
      ((B:ℝ)*(4*B^2-1)/3)*A + 2*B^2*(H:ℝ) := by
  have full (r : ℕ) (hr : r ≤ B) : (r:ℝ)^2 * (∑ p ∈ s, m p) ≤
      layer s m f t r + ((r:ℝ)*(4*r^2-1)/3)*A + 2*(r:ℝ)^2*H := by
    induction r with
    | zero => simp [layer]
    | succ r ih =>
      rw [increment]
      have q := mul_le_mul_of_nonneg_left (center win (t:=t) (r:=r) (by omega) (by omega))
        (by positivity : (0:ℝ) ≤ 2*(r:ℝ)+1)
      push_cast
      linarith only [ih (by omega),q]
  have eq : layer s m f t B ≤ moment s m f t := by
    refine sum_le_sum fun p hp => ?_
    rw [← radius_sq]
    apply mul_le_mul_of_nonneg_left _ (pos p hp)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le_left (radius (f p) t) B) _
  exact (full B le_rfl).trans (add_le_add (add_le_add eq le_rfl) le_rfl)

end KaneProjection

namespace KaneProjection

open Finset Real

variable {s : Finset ℕ} {m : ℕ → ℝ} {x y : ℕ → ℕ} {a b H B : ℕ} {A D : ℝ}

lemma axes (ha : ∀ p ∈ s, x p ≤ y p) (h : a ≤ b) :
    moment s m (fun p => y p - x p) (b-a) +
    moment s m (fun p => y p + x p) (b+a) =
    2 * moment s m x a + 2 * moment s m y b := by
  unfold moment
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (ha p hp), Nat.cast_sub h, Nat.cast_add,Nat.cast_add]
  ring

theorem geometry
    (win1 : Window s m x H A) (win2 : Window s m y H A)
    (winD : Window s m (fun p => y p - x p) H D)
    (winS : Window s m (fun p => y p + x p) H A)
    (edge1 : ∀ p ∈ s, radius (x p) a ≤ B)
    (edge2 : ∀ p ∈ s, radius (y p) b ≤ B)
    (pos : ∀ p ∈ s, 0 ≤ m p) (sep : ∀ p ∈ s, x p ≤ y p)
    (base : B < a) (wid : B ≤ H) (gap : a + H ≤ b) :
    ((H:ℝ)^2 + (B:ℝ)^2) * (∑ p ∈ s, m p) ≤
      (B:ℝ)*(2*B+1)^2*A + (H:ℝ)*(4*H^2-1)/3*D +
        2*(H:ℝ)*(H^2+5*B^2) := by
  have l := upper win1 base wid edge1
  have r := upper win2 (by omega : B < b) wid edge2
  have d := lower_moment (t:=b-a) winD (by omega : H ≤ b-a) le_rfl pos
  have v := lower_moment (t:=b+a) winS (by omega : B ≤ b+a) wid pos
  have e := axes (m:=m) sep (by omega : a ≤ b)
  linarith only [l,r,d,v,e]

/-- Common prime powers are placed simultaneously on two positive intervals,
their differences, and their sums. -/
theorem four_directions {c H w h B : ℕ} (hc : H ≤ c) (hw : h ≤ w)
    (pos : 0 < h) (short : h ≤ H) (sep : c ≤ w-h)
    (wid : B ≤ H) (fit : H ≤ 2*B+1)
    (eq : c.descFactorial H = w.descFactorial h) :
    ((H:ℝ)^2 + (B:ℝ)^2) *
      ((H:ℝ)*(log (c+1-H:ℕ) - log H) - Chebyshev.psi H) ≤
      (B:ℝ)*(2*B+1)^2*(log (2*w:ℕ)-log H) +
        (H:ℝ)*(4*H^2-1)/3*(log (w-(c-H):ℕ)-log H) +
        2*(H:ℝ)*(H^2+5*B^2) := by
  have hH : 0 < H := by omega
  let a := c-H+1+B
  let b := w-h+1+B
  let N := c.choose H
  obtain ⟨x,y,pair⟩ := paired hc hw pos short eq
  have h1 : H ≤ 2*w := by omega
  have h2 : H ≤ w-(c-H) := by omega
  have xh (p : ℕ) (hp : p ∈ N.primeFactors) :
      0 < x p ∧ x p ≤ 2*w ∧ p^(N.factorization p) ∣ x p := by
    obtain ⟨l,r,_,_,dx,_⟩ := pair p hp
    exact ⟨by omega,by omega,dx⟩
  have yh (p : ℕ) (hp : p ∈ N.primeFactors) :
      0 < y p ∧ y p ≤ 2*w ∧ p^(N.factorization p) ∣ y p := by
    obtain ⟨_,_,l,r,_,dy⟩ := pair p hp
    exact ⟨by omega,by omega,dy⟩
  have dh (p : ℕ) (hp : p ∈ N.primeFactors) :
      0 < y p-x p ∧ y p-x p ≤ w-(c-H) ∧ p^(N.factorization p) ∣ y p-x p := by
    obtain ⟨l,r,u,v,dx,dy⟩ := pair p hp
    exact ⟨by omega,by omega,Nat.dvd_sub dy dx⟩
  have sh (p : ℕ) (hp : p ∈ N.primeFactors) :
      0 < y p+x p ∧ y p+x p ≤ 2*w ∧ p^(N.factorization p) ∣ y p+x p := by
    obtain ⟨l,r,u,v,dx,dy⟩ := pair p hp
    exact ⟨by omega,by omega,dvd_add dy dx⟩
  refine le_trans (mul_le_mul_of_nonneg_left (lower hc hH) (by positivity)) ?_
  refine geometry (a:=a) (b:=b) (B:=B)
    (capacity hH h1 x xh) (capacity hH h1 y yh)
    (capacity hH h2 (fun p => y p-x p) dh)
    (capacity hH h1 (fun p => y p+x p) sh) ?_ ?_
    (fun p _ => dose_nonneg _ _ _) ?_ ?_ wid ?_
  · intro p hp
    obtain ⟨l,r,_⟩ := pair p hp
    unfold radius a
    omega
  · intro p hp
    obtain ⟨_,_,l,r,_⟩ := pair p hp
    unfold radius b
    omega
  · intro p hp
    obtain ⟨_,r,u,_⟩ := pair p hp
    omega
  · unfold a
    omega
  · unfold a b
    omega

end KaneProjection

namespace KaneProjection

open Real

lemma scale_absurd {H B J X Z D A P : ℝ} (big : 160 ≤ J)
    (size : 10000 ≤ H) (b0 : H ≤ 2*B+1) (b1 : 2*B ≤ H)
    (px : X ≤ 2*J-4) (zx : X-1/2 ≤ Z) (pp : P ≤ 3/2*H)
    (dp : 0 ≤ D) (dx : D ≤ X-J+49/10+2*log J)
    (ap : 0 ≤ A) (ax : A ≤ X+7/10)
    (moment : (H^2+B^2)*(H*Z-P) ≤
      B*(2*B+1)^2*A + H*(4*H^2-1)/3*D + 2*H*(H^2+5*B^2)) : False := by
  have hp : 0 < H := by linarith
  have bp : 0 < B := by linarith
  have jpos : 0 < J := by linarith
  have lj : log J ≤ J/128+39/10 := by
    have h := log_le_sub_one_of_pos (show 0 < J/(2:ℝ)^7 by positivity)
    rw [log_div jpos.ne' (by positivity),log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have xb : 2 ≤ X := by linarith only [lj,dx,dp,big]
  have cmp1 : 1249/1000*H^2 ≤ H^2+B^2 := by
    have a : 4999/10000*H ≤ B := by linarith
    nlinarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg H]
  have cmp2 : B*(2*B+1)^2 ≤ 501/1000*H^3 := by
    have b : 2*B+1 ≤ 10001/10000*H := by linarith
    refine (mul_le_mul (show B ≤ H/2 by linarith)
      (pow_le_pow_left₀ (by positivity) b 2) (sq_nonneg _) (by positivity)).trans ?_
    linarith only [show 0 < H^3 by positivity]
  have cmp3 : H*(4*H^2-1)/3 ≤ 4/3*H^3 := by linarith
  have cmp4 : 2*H*(H^2+5*B^2) ≤ 9/2*H^3 := by
    have hq := pow_le_pow_left₀ bp.le (show B ≤ H/2 by linarith) 2
    linarith only [mul_le_mul_of_nonneg_left hq hp.le]
  have low : H*(X-2) ≤ H*Z-P := by
    linarith only [mul_le_mul_of_nonneg_left zx hp.le,pp]
  have eq := mul_le_mul cmp1 low (mul_nonneg hp.le (sub_nonneg.mpr xb)) (by positivity)
  have red : 1249/1000*(X-2) ≤ 501/1000*A + 4/3*D + 9/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < H^3 by positivity)
    linarith only [eq,moment,cmp4,mul_le_mul_of_nonneg_right cmp2 ap,
      mul_le_mul_of_nonneg_right cmp3 dp]
  linarith only [red,lj,ax,dx,px,big]

lemma size_exp {J : ℝ} (big : 160 ≤ J) : 10000 * J^2 ≤ exp J := by
  have H := pow_div_factorial_le_exp J (by linarith) 7
  have H' := pow_le_pow_left₀ (show (0:ℝ) ≤ 160 by norm_num) big 5
  rw [show Nat.factorial 7 = 5040 by decide] at H
  norm_num at H
  have K := mul_le_mul_of_nonneg_left H' (sq_nonneg J)
  linarith only [H,K,sq_nonneg J]

lemma psi_small {H : ℝ} (hp : 0 < H) (large : 160 ≤ log H) :
    Chebyshev.psi H ≤ 3/2 * H := by
  have h := size_exp large
  rw [exp_log hp] at h
  have h1 : 1 ≤ H := by nlinarith
  have h2 : 10 * (2 * log H) ≤ √H := by
    nlinarith only [large, h, Real.sq_sqrt hp.le, Real.sqrt_nonneg H]
  have h3 : log 4 ≤ 7/5 := by
    rw [show (4:ℝ)=2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  refine (Chebyshev.psi_le h1).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h3 hp.le,
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg H), Real.sq_sqrt hp.le]

end KaneProjection

namespace KaneProjection

open Finset Real

lemma log2_floor {n : ℕ} (hp : 0 < n) :
    (Nat.log 2 n:ℝ) ≤ 2 * log n := by
  have h0 := Nat.pow_log_le_self 2 hp.ne'
  have h1 := log_le_log (by positivity) (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast h0)
  rw [log_pow] at h1
  linarith only [h1, mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by
    linarith [log_two_gt_d9]) (show (0:ℝ) ≤ ↑(Nat.log 2 n) by positivity)]

lemma valuation_length {c w H h : ℕ} (hw : h ≤ w) (wp : 0 < w) (hs : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) :
    (H:ℝ) - h ≤ 4 * log w + 1 := by
  have hdiv : (H-h).factorial ∣ w.choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at eq
    obtain ⟨k,hk⟩ := Nat.factorial_mul_factorial_dvd_factorial hs
    rw [hk,mul_assoc,mul_assoc] at eq
    rw [← Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) eq]
    exact dvd_mul_right _ _
  have b := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.choose_ne_zero hw)).mpr hdiv 2
  have hi := b.trans Nat.factorization_choose_le_log
  let K := H-h
  have low : K/2 ≤ K.factorial.factorization 2 := by
    rw [Nat.factorization_factorial Nat.prime_two (show Nat.log 2 K < Nat.log 2 K + 2 by omega)]
    simpa only [pow_one] using
      (single_le_sum (f:=fun i : ℕ => K / 2^i) (fun i _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log 2 K + 2) from mem_Ico.mpr ⟨le_rfl,by omega⟩))
  have nat : H ≤ h + (2 * Nat.log 2 w + 1) := by
    have := low.trans hi
    unfold K at *
    omega
  have a : (H:ℝ) ≤ h + (2*(Nat.log 2 w:ℝ)+1) := by exact_mod_cast nat
  linarith only [a,log2_floor wp]

/-- Termwise ratio estimate from the team's KaneCubicFloor. -/
lemma term_ratio {x w : ℕ} (xw : x ≤ w) (n : ℕ) :
    w^n * x.descFactorial n ≤ x^n * w.descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : w * (x-n) ≤ x * (w-n) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm x w]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ xw) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    exact le_trans (le_of_eq (by ring :
      w^n * w * ((x-n) * x.descFactorial n) =
        (w^n * x.descFactorial n) * (w * (x-n))))
      ((Nat.mul_le_mul ih h).trans (by apply le_of_eq; ring))

lemma spacing_logs {c w H h : ℕ} (hc : H ≤ c) (cp : 0 < c)
    (cw : c ≤ w) (short : h ≤ H) (eq : c.descFactorial H = w.descFactorial h) :
    (h:ℝ) * log w ≤ (H:ℝ) * log c ∧
    (h:ℝ)*((w:ℝ)-c) ≤ ((H:ℝ)-h)*log c*w := by
  have b := term_ratio cw h
  rw [← eq] at b
  have cut := Nat.descFactorial_mul_descFactorial (n:=c) short
  have q : w^h ≤ c^H := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.descFactorial_pos.mpr (short.trans hc))
    refine b.trans ?_
    have powc : c^H = c^h*c^(H-h) := by rw [← pow_add,Nat.add_sub_of_le short]
    rw [← cut,powc]
    have low : (c-h).descFactorial (H-h) ≤ c^(H-h) :=
      (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    calc
      _ ≤ c^h*(c^(H-h)*c.descFactorial h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)
      _ = _ := by ring
  have wp : 0 < w := cp.trans_le cw
  have a := log_le_log (by positivity) (show (w:ℝ)^h ≤ (c:ℝ)^H by exact_mod_cast q)
  rw [log_pow,log_pow] at a
  refine ⟨a,?_⟩
  have b0 := log_le_sub_one_of_pos (show (0:ℝ) < (c:ℝ)/w by positivity)
  rw [log_div (by positivity) (by positivity)] at b0
  have b1 := (le_div_iff₀ (by positivity : (0:ℝ) < w)).mp
    (show log c - log w + 1 ≤ (c:ℝ)/w by linarith only [b0])
  linarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ w by positivity),
    mul_le_mul_of_nonneg_left b1 (show (0:ℝ) ≤ h by positivity)]

lemma raw_height {c H w : ℕ} (ch : 0 < c) (hh : 0 < H) (wp : 0 < w)
    (bound : w < 2*c^(2*Nat.log 2 H+2)) :
    log w ≤ log 2 + (4*log H+2)*log c := by
  have q := log_le_log (by positivity) (show (w:ℝ) ≤ 2*(c:ℝ)^(2*Nat.log 2 H+2) by
    exact_mod_cast bound.le)
  rw [log_mul (by norm_num) (by positivity), log_pow] at q
  push_cast at q
  have h0 : 0 ≤ log c := log_nonneg (by exact_mod_cast ch)
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [log2_floor hh]) h0))

end KaneProjection

namespace KaneProjection

open Real

/-- The supplied binary degree bound first makes h close to H.
The exact product comparison can then replace that bound. -/
lemma shape {H h w c z : ℝ}
    (hp : 0 < H) (big : 160 ≤ log H)
    (hz : 2 ≤ z) (base : c+1 = z+H) (hc : H ≤ c)
    (hw : c+h ≤ w) (ph : 0 < h) (_hs : h ≤ H)
    (raw : log w ≤ log 2 + (4*log H+2)*log c)
    (bin : H-h ≤ 4*log w+1)
    (fit : h*log w ≤ H*log c)
    (space : h*(w-c) ≤ (H-h)*log c*w)
    (cube : 4*z*log z ≤ H^3) :
    log w-log H ≤ 2*log H-4 ∧
    log w-log H-1/2 ≤ log z-log H ∧
    log (w-(c-H))-log H ≤ (log w-log H)-log H+49/10+2*log (log H) := by
  have room := size_exp big
  rw [exp_log hp] at room
  have size : 10000 ≤ H := by nlinarith only [room,big]
  have cp : 0 < c := hp.trans_le hc
  have wp : 0 < w := by linarith
  have zp : 0 < z := by linarith
  have jp : 0 < log H := by linarith
  have wc : c ≤ w := by linarith
  have hi : H ≤ w := hc.trans wc
  have lc := log_nonneg (by linarith : 1 ≤ c)
  have lw := log_nonneg (by linarith : 1 ≤ w)
  have l2 : log 2 < 7/10 := by linarith [log_two_lt_d9]
  have c3 : c ≤ H^3 := by
    have lz : 1/2 ≤ log z := (show (1:ℝ)/2 ≤ log 2 by
      linarith [log_two_gt_d9]).trans (log_le_log (by norm_num) hz)
    have eu : 2*H ≤ H^3 := by
      nlinarith only [size,mul_le_mul_of_nonneg_left
        (show 2 ≤ H^2 by nlinarith only [size]) hp.le]
    linarith only [eu,base,cube,mul_le_mul_of_nonneg_left lz zp.le]
  have cL : log c ≤ 3*log H := by
    have t := log_le_log cp c3
    rw [log_pow] at t
    exact_mod_cast t
  have rough : log w ≤ 13*(log H)^2 := by
    nlinarith only [raw,big,l2,
      mul_le_mul_of_nonneg_left cL (show 0 ≤ 4*log H+2 by linarith)]
  have close : 9/10*H ≤ h := by nlinarith only [rough,bin,big,room]
  have height : log w ≤ 10/3*log H := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [fit,mul_le_mul_of_nonneg_right close lw,
      mul_le_mul_of_nonneg_left cL hp.le]
  have excess : H-h ≤ 14*log H := by linarith
  let G := w-(c-H)
  have gp : 0 < G := by unfold G;linarith
  have g1 : G*H ≤ 3*(w-c)*h := by
    have g0 : G ≤ 5/2*(w-c) := by unfold G;linarith
    have h0 : H ≤ 6/5*h := by linarith
    linarith only [mul_le_mul g0 h0 hp.le (by linarith : 0 ≤ 5/2*(w-c))]
  have g2 : G*H ≤ 128*w*(log H)^2 := by
    have km := mul_le_mul excess cL lc (by positivity)
    linarith only [g1,space,mul_le_mul_of_nonneg_right km wp.le,
      show 0 < w*(log H)^2 by positivity]
  have tiny : 10*G ≤ w := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [g2,mul_le_mul_of_nonneg_left room wp.le,
      show 0 < w*(log H)^2 by positivity]
  have zw : w ≤ 3/2*z := by unfold G at tiny; linarith
  have zL : log w - 1/2 ≤ log z := by
    have t := log_le_sub_one_of_pos (show 0 < w/z by positivity)
    rw [log_div wp.ne' zp.ne'] at t
    linarith only [t,(div_le_iff₀ zp).mpr zw]
  have z64 : 64 ≤ log z := by linarith only [zL,log_le_log hp hi,big]
  have w3 : 2^7*w ≤ H^3 := by
    linarith only [mul_le_mul_of_nonneg_left z64 zp.le,cube,zw,zp]
  refine ⟨?_,by linarith only [zL],?_⟩
  · have t := log_le_log (by positivity) w3
    rw [log_mul (by norm_num) wp.ne',log_pow,log_pow] at t
    norm_num at t
    linarith only [t,log_two_gt_d9]
  · have t := log_le_log (mul_pos gp hp) g2
    rw [log_mul gp.ne' hp.ne',log_mul (by positivity) (by positivity),
        log_mul (by norm_num) wp.ne', show (128:ℝ)=2^7 by norm_num,log_pow,log_pow] at t
    norm_num at t
    unfold G at t
    linarith only [t,l2]

end KaneProjection

namespace KaneProjection

open Real

theorem large {a c u w : ℕ} (pa : 0 < a) (ac : a < c) (cu : c ≤ u) (uw : u < w)
    (short : w-u ≤ c-a) (big : 160 ≤ Real.log ((c-a:ℕ):ℝ))
    (bound : w < 2*c^(2*Nat.log 2 (c-a)+2))
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3) :
    c.descFactorial (c-a) ≠ w.descFactorial (w-u) := by
  intro eq
  let H := c-a
  let h := w-u
  let B := H/2
  let G := w-a
  change 160 ≤ log H at big
  change h ≤ H at short
  change c.descFactorial H = w.descFactorial h at eq
  have hc : H ≤ c := Nat.sub_le c a
  have hw : h ≤ w := Nat.sub_le w u
  have hp : 0 < H := by unfold H; omega
  have ph : 0 < h := by unfold h; omega
  have xp : 0 < w := by omega
  have cp : 0 < c := by omega
  have hp' : (0:ℝ) < H := by exact_mod_cast hp
  have sep : c ≤ w-h := by unfold h; omega
  have gp : H ≤ G := by unfold H G; omega
  have gh : H ≤ 2*w := by omega
  have b0 : H ≤ 2*B+1 := by unfold B; omega
  have b1 : 2*B ≤ H := by unfold B; omega
  have b2 : B ≤ H := by omega
  have raw := raw_height cp hp xp bound
  have bin := valuation_length (c:=c) hw xp short eq
  obtain ⟨fit,space⟩ := spacing_logs hc cp (cu.trans uw.le) short eq
  have base : (c:ℝ)+1 = ((a:ℝ)+1)+H := by
    exact_mod_cast (show c+1 = a+1+H by unfold H;omega)
  obtain ⟨px,zx,dx⟩ := shape hp' big
    (show (2:ℝ) ≤ (a:ℝ)+1 by exact_mod_cast (show 2 ≤ a+1 by omega))
    base (by exact_mod_cast hc)
    (show (c:ℝ)+h ≤ w by exact_mod_cast (show c+h ≤ w by omega))
    (by exact_mod_cast ph) (by exact_mod_cast short)
    raw bin fit space cube
  have gm : (w:ℝ)-((c:ℝ)-H) = G := by
    rw [show (c:ℝ)-H = a by linarith only [base]]
    exact (Nat.cast_sub (by omega : a ≤ w)).symm
  rw [gm] at dx
  have room := size_exp big
  rw [exp_log hp'] at room
  have size : (10000:ℝ) ≤ H := by nlinarith only [room,big]
  have dp := sub_nonneg.mpr (log_le_log hp' (show (H:ℝ) ≤ G by exact_mod_cast gp))
  have ap := sub_nonneg.mpr (log_le_log hp'
    (show (H:ℝ) ≤ ((2*w:ℕ):ℝ) by exact_mod_cast gh))
  have ax : log (2*w:ℕ) - log H ≤ log w - log H + 7/10 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith only [log_two_lt_d9]
  have mass := four_directions hc hw ph short sep b2 b0 eq
  rw [show c+1-H=a+1 by unfold H;omega,
      show w-(c-H)=G by unfold G H;omega,Nat.cast_add,Nat.cast_one] at mass
  exact scale_absurd (B:=(B:ℝ)) big size (by exact_mod_cast b0)
    (by exact_mod_cast b1) px zx (psi_small hp' big) dp dx ap ax mass

end KaneProjection

namespace KaneBound
open OMA.S_oeis_a108069

/-- An effective uniform bound for all triples of nested representations.
The proof also treats upper blocks of one factor. -/
theorem finite_lengths {a b c u v w : ℕ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cu : c ≤ u)
    (uv : u < v) (vw : v < w)
    (eq₁ : a.factorial * w.factorial = b.factorial * v.factorial)
    (eq₂ : b.factorial * v.factorial = c.factorial * u.factorial) :
    c-a < 2^231 ∧ c < (c-a)^3 ∧ w-v < b-a ∧ v-u < c-b ∧
    (c-b)*(w-v) < (b-a)*(v-u) := by
  obtain ⟨le₁,le₂,det,_,_⟩ := triple_estimates ha ab bc cu uv vw eq₁ eq₂
  refine ⟨?_,(triple_height ha ab bc cu uv vw eq₁ eq₂).2,le₁,le₂,det⟩
  have short := span_of_outer @KaneProjection.large ha ab bc cu uv vw eq₁ eq₂
  by_contra! bad
  have real_le : (2:ℝ)^231 ≤ (↑(c-a:ℕ):ℝ) := by exact_mod_cast bad
  have L := Real.log_le_log (by positivity) real_le
  rw [Real.log_pow] at L
  norm_num only [Nat.cast_ofNat] at L
  linarith only [short,L,Real.log_two_gt_d9]

/-- Daniel M. Kane's Conjecture 2, for *positive* integer arguments.
The upper bound follows for all sufficiently large n. Iterated factorials
give arbitrarily large witnesses for the lower bound. -/
theorem positive_limsup :
    (∃ N : ℕ, ∀ n > N, a n ≤ 4) ∧ (∀ M : ℕ, ∃ n > M, a n = 4) := by
  apply asymptotic_version (K := 2^231)
  intro x y z i j k hx xy yz zi ij jk e₁ e₂
  exact (finite_lengths hx xy yz zi ij jk e₁ e₂).1.le

end KaneBound

theorem OMA.solution : OMA.R_oeis_a108069_R3_H1_R2_H2_R2.H1 := by
  intro a b c u v w ha ab bc cu uv vw ew ev
  exact KaneBound.finite_lengths ha ab bc cu uv vw ew ev
