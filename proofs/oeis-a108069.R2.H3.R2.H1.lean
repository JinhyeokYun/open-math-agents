import OMAReductions.R_oeis_a108069_R2_H3_R2
import Mathlib

/-!
# A108069: the logarithmic bound for three factorial products

Source: https://oeis.org/A108069. Credit to @ordinarybob for R2 and
@NONO6202 for the cubic approach. The two logarithmic block comparisons
are from @Dope-Trope's 12 December public note. We prove the sharper
determinant inequality first, controlling both triangles by the tangent
inequality for log. All estimates include blocks of length one.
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

end KaneBound

theorem OMA.solution : OMA.R_oeis_a108069_R2_H3_R2.H1 := by
  intro a b c u v w ha ab bc cu uv vw eq₁ eq₂
  exact (KaneBound.triple_estimates ha ab bc cu uv vw eq₁ eq₂).2.2.2.2
