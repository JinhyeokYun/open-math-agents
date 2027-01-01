import OMAReductions.R_oeis_a108069_R2_H3_R3
import Mathlib

/-!
# A108069, large span exclusion via projections and logarithms

Daniel Kane, Conjecture 3, https://cseweb.ucsd.edu/~dakane/Factorials.pdf
Problem and counting convention https://oeis.org/A108069

Extracted from our full proof in open-math-agents PR #407908. This step
continues @ordinarybob's R2 and our #405428, with ideas from our #405783.
The single-factor cases were solved in @AlexZander-666's batch #185820.
Credit to @wzwzwz9394 for the binary carry observation, @Dope-Trope
for the logarithmic comparison, and @NONO6202 for the cubic inequality
and finite sieving. Original sources and licenses are preserved in the
open-math-agents repository (Apache-2.0).
-/

/- Source module KaneMean -/
section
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
end

/- Source module KaneSlope -/
section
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
end

/- Source module KaneTriple -/
section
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
end

/- Source module KaneClosure -/
section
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
    (hw : c+h ≤ w) (ph : 0 < h) (hs : h ≤ H)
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
end

/- Source module PackCore -/
section
/-! Common notation for the comparison of candidate powers. -/
noncomputable section
namespace KanePacking

open Finset Real

def M (x y : ℝ) : ℝ := y - x

def D (x y H : ℝ) : ℝ := M x y / H^2

def Lam (x y H : ℝ) : ℝ := M x y * H / x

def C (x y : ℝ) : ℝ := x / (M x y)^2

def theta (d lam : ℝ) : ℝ := 1 / (d * lam)

def Q (H B d : ℝ) : ℝ := (d * H + 1) / B

def P0 (H B d : ℝ) : ℝ := (d * H - 1) / (2 * B)

def eta (d lam : ℝ) : ℝ := 1.001 * (1 + 4.02 * theta d lam)

def eps (B d lam : ℝ) : ℝ := 1.001 * eta d lam / B

def c0 (lam S : ℝ) : ℝ := 1.002 * (1 + 4.03 / (lam * S))

structure Good (x y H : ℝ) (S : Finset ℕ) (n k : ℕ → ℕ) : Prop where
  odd : ∀ s ∈ S, Odd s
  pos : ∀ s ∈ S, 0 < k s
  left : ∀ s ∈ S, |(n s : ℝ) * s - x| ≤ H / 2
  right : ∀ s ∈ S, |((n s : ℝ) + k s) * s - y| ≤ H / 2

def x_j (B : ℝ) (j : ℕ) : ℝ := 1 - 2 * 1.001 / (B * j)

def y_j (L : ℝ) (j : ℕ) : ℝ := 1 + 2 * 1.001 / (L * j)

def A_j (B : ℝ) (j : ℕ) (D : ℝ) : ℝ := B^2 * j * x_j B j / (2 * D)

def Z_j (L : ℝ) (j : ℕ) (D : ℝ) : ℝ := L^2 * j * y_j L j / (2 * D)

def R_j (B : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (1 + 1.001^2 / (B^2 * (j : ℝ)^2 * x_j B j))

def w (a : ℕ) (D : ℝ) : ℝ := 1.001 / Real.sqrt (2 * (a : ℝ) * D)

def V (a : ℕ) (D H : ℝ) : ℝ := H * Real.sqrt (D / (2 * (a : ℝ)))

def F_j (B L D _H b : ℝ) (j J : ℕ) : ℝ :=
  2 * 1.001^2 * R_j B j / J *
    ((1 + 1 / (2 * A_j B j D)) / (B * Real.sqrt (x_j B j)) -
      1 / (L * Real.sqrt (y_j L j))) +
  1.001 / (2 * (J : ℝ) * b * Real.sqrt (x_j B j)) *
    (1 / A_j B j D + Real.log (Z_j L j D / A_j B j D))

def G_j (B L D H b : ℝ) (j J : ℕ) : ℝ :=
  ((J : ℝ) - j + 2.01 / B + 0.003) / J *
    (4 * b / H * 1.001 * R_j B j * Real.sqrt ((j : ℝ) / (2 * D)) *
      (1 / Real.sqrt (A_j B j D) + 2 * (Real.sqrt (Z_j L j D) - Real.sqrt (A_j B j D))) +
      (Z_j L j D + 1) / H)


def bound8 (H B D lam S : ℝ) : ℝ :=
  let L := Real.log (B * H)
  1.001 / B * (S * (2*L + 4) + D * (L + 1)) +
  2 * (c0 lam S + 1.002 / lam) / (B * (1 - c0 lam S / B)) *
    (L + 1 + D/S * (2*L/3 + 4/9)) +
  2.002 / (lam * S * (1 - c0 lam S / B)) *
    (2*L + 4 + D*(L + 1)/S)

def bound9 (H B D lam : ℝ) : ℝ :=
  let L := Real.log (B * H)
  Q H B D / H * (L + 1) + 2 * eps B D lam * (L + 1) / (1 - eps B D lam) +
  (2 * theta D lam * (1/2 + max 0 (Real.log (Q H B D))) + 2.002 / (lam * B)) /
    (1 - eps B D lam) * Real.log (D * H^2 + H)

def bound10 (H B D lam : ℝ) (J : ℕ) : ℝ :=
  let P := P0 H B D
  let q := Q H B D
  let E := eta D lam / (D*H)
  let c := theta D lam / H
  2 * E * (q - P) / J + 2 * theta D lam * Real.log (q/P) + 2 * c * (q-P) +
    (1 + E*(q+P)) / H * (E / (2*c*J) * (1 + max 0 (Real.log (H/P))) + H/P)

def bound16 (H B D lam : ℝ) (J : ℕ) : ℝ :=
  let b := H / lam + 1/2
  Real.log (2*B*H) *
    ((Q H B D - P0 H B D + J) / (J * H) + bound10 H B D lam J +
      ∑ j ∈ Ico 1 J, (F_j B (2*B) D H b j J + G_j B (2*B) D H b j J))

end KanePacking

end
end

/- Source module PackMono -/
section
namespace KanePacking
open Finset Real

lemma Good.gap {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) {s : ℕ} (hs : s ∈ S) :
    |(k s : ℝ) * s - M x y| ≤ H := by
  have u := abs_le.mp (good.left s hs)
  have v := abs_le.mp (good.right s hs)
  unfold M
  exact abs_le.mpr ⟨by linarith only [u.2, v.1], by linarith only [u.1, v.2]⟩

lemma Good.cut {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ} (good : Good x y H S n k)
    {s : ℕ} (hs : s ∈ S) {B : ℝ} (hb : 0 < B) (hh : 0 < H) (hcut : B * H ≤ s) :
    (k s : ℝ) ≤ Q H B (D x y H) := by
  have := (abs_le.mp (good.gap hs)).2
  unfold Q D
  apply (le_div_iff₀ hb).2
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = (k s : ℝ) * (B * H) := by ring
    _ ≤ k s * (s : ℝ) := by gcongr
    _ ≤ M x y + H := by linarith only [this]
    _ = _ := by field_simp

lemma Good.floor_cut {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ} (good : Good x y H S n k)
    {s : ℕ} (hs : s ∈ S) {B : ℝ} (hb : 0 < B) (hh : 0 < H) (hcut : (s:ℝ) ≤ 2*B*H) :
    P0 H B (D x y H) ≤ (k s : ℝ) := by
  have := (abs_le.mp (good.gap hs)).1
  unfold P0 D
  apply (div_le_iff₀ (by positivity : 0 < 2*B)).2
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = M x y - H := by field_simp
    _ ≤ (k s : ℝ) * s := by linarith only [this]
    _ ≤ (k s : ℝ) * (2 * B * H) := by gcongr
    _ = _ := by ring

lemma Good.nstrict {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    {s t : ℕ} (hs : s ∈ S) (ht : t ∈ S) (st : s < t) (b : H < t)
    (e : k s = k t) : n t < n s := by
  have v : n s ≠ n t := fun h => st.ne (unique hs ht (Prod.ext h e))
  by_contra! z
  have ge : (n s:ℝ)+1 ≤ n t := by exact_mod_cast (show n s+1 ≤ n t by omega)
  have stop := mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ t by exact_mod_cast st.le)
    (show 0 ≤ (n s:ℝ) by positivity)
  have extra := mul_le_mul_of_nonneg_right ge (show 0 ≤ (t:ℝ) by positivity)
  linarith only [stop,extra,b,(abs_le.mp (good.left s hs)).1,(abs_le.mp (good.left t ht)).2]

lemma odd_diff {s t : ℕ} (hs : Odd s) (ht : Odd t) (h : s < t) :
    0 < (t-s)/2 ∧ (t:ℝ)-s = 2 * (↑((t-s)/2 : ℕ) : ℝ) := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨by omega, sub_eq_iff_eq_add.mpr ?_⟩
  exact_mod_cast (show t = 2*((t-s)/2)+s by omega)

lemma reciprocal_gap {s k M H : ℝ} (hs : 0 < s) (_hk : 0 < k)
    (hh : 0 < H) (hm : 1980 * H ≤ M) (h : |k*s-M| ≤ H) :
    1 / s ≤ 1.001*k/M ∧ |1/s-k/M| ≤ 1.001*H*k/M^2 := by
  have mp : 0 < M := by linarith
  have e : 1 / s ≤ 1.001*k/M := by
    apply (div_le_div_iff₀ hs mp).mpr
    norm_num
    linarith only [(abs_le.mp h).1, hm, hh]
  refine ⟨e, ?_⟩
  calc
    _ = |k*s-M| * (1/s) / M := by
      rw [show 1/s-k/M = -((k*s-M)*(1/s)/M) by field_simp; ring, abs_neg, abs_div,
        abs_mul, abs_of_pos (by positivity : 0 < 1/s), abs_of_pos mp]
    _ ≤ H * (1.001*k/M) / M := by gcongr
    _ = _ := by ring

lemma reciprocal_product {s t k M H : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hh : 0 < H) (hm : 1980 * H ≤ M) (u : |k*s-M| ≤ H) (v : |k*t-M| ≤ H) :
    |1/s*(1/t) - (k/M)^2| ≤ 2.01*H*k^2/M^3 := by
  have mp : 0 < M := by linarith
  obtain ⟨hs₁,hs₂⟩ := reciprocal_gap hs hk hh hm u
  obtain ⟨_,ht₂⟩ := reciprocal_gap ht hk hh hm v
  calc
    _ = |1/s * (1/t-k/M) + (1/s-k/M)*(k/M)| := by congr 1; ring
    _ ≤ |1/s * (1/t-k/M)| + |(1/s-k/M)*(k/M)| := abs_add_le _ _
    _ ≤ 1.001*k/M * (1.001*H*k/M^2) + 1.001*H*k/M^2 * (k/M) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1/s),
        abs_of_pos (by positivity : 0 < k/M)]
      gcongr
    _ = (1.001*1.001+1.001)*H*k^2/M^3 := by ring
    _ ≤ _ := by gcongr; norm_num

lemma approx_unit {s x p H : ℝ} (hs : 0 < s) (h : |p*s-x| ≤ H/2) :
    |x/s-p| ≤ H/2*(1/s) := by
  rw [show x/s-p = -(p*s-x) / s by field_simp; ring, abs_div, abs_neg, abs_of_pos hs,
    ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right h hs.le

lemma resonance_real {s t a k p q M x H r : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hk : 0 < k) (hx : 0 < x)
    (hh : 0 < H) (hm : 1980 * H ≤ M) (hr : 0 < r)
    (u : |k*s-M| ≤ H) (v : |k*t-M| ≤ H)
    (hp : |p*s-x| ≤ H/2) (hq : |q*t-x| ≤ H/2)
    (dist : t-s = 2*a) (short : a*k*r ≤ H) :
    |2*a*(x/M^2)*k^2-(p-q)| ≤
      1.001*(1+4.02*(x/M^2*H)/r)*H/M * k := by
  have mp : 0 < M := by linarith
  have e := (reciprocal_gap hs hk hh hm u).1
  have f := (reciprocal_gap ht hk hh hm v).1
  let m := (2*a*x)*(1/s*(1/t))
  have first : |m-(p-q)| ≤ 1.001*H*k/M := by
    calc
      _ = |(x/s-p) - (x/t-q)| := by
        congr 1; dsimp [m]; rw [← dist]; field_simp; ring
      _ ≤ |x/s-p| + |x/t-q| := abs_sub _ _
      _ ≤ H/2 * (1.001*k/M) + H/2 * (1.001*k/M) := by
        exact add_le_add ((approx_unit hs hp).trans (by gcongr))
          ((approx_unit ht hq).trans (by gcongr))
      _ = _ := by ring
  have other : |2*a*(x/M^2)*k^2 - m| ≤ 4.02*(x/M^2*H)/r*H/M*k := by
    calc
      _ = |(2*a*x)*((k/M)^2-1/s*(1/t))| := by congr 1; dsimp [m]; ring
      _ ≤ (2*a*x)*(2.01*H*k^2/M^3) := by
        rw [abs_mul,abs_of_pos (by positivity : 0 < 2*a*x),abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (reciprocal_product hs ht hk hh hm u v) (by positivity)
      _ = (a*k*r) * (4.02*(x/M^2*H)/r/M*k) := by field_simp; ring
      _ ≤ H * (4.02*(x/M^2*H)/r/M*k) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |2*a*(x/M^2)*k^2-m| + |m-(p-q)| := abs_sub_le _ _ _
    _ ≤ 4.02*(x/M^2*H)/r*H/M*k + 1.001*H*k/M := add_le_add other first
    _ ≤ _ := by
      have hh' : 0 ≤ 4.02*(x/M^2*H)/r*H/M*k := by positivity
      rw [show 1.001*(1+4.02*(x/M^2*H)/r)*H/M*k =
        1.001*(4.02*(x/M^2*H)/r*H/M*k) + 1.001*H*k/M by ring]
      exact add_le_add (le_mul_of_one_le_left hh' (by norm_num)) le_rfl

end KanePacking
end

/- Source module TailCenter -/
section
/-! Center the two constraints together before counting resonances.
The tolerance falls with both the displacement and the separation. -/
noncomputable section
namespace KanePacking.Centered
variable {x y n m s t H a k M P r C : ℝ}

def coef (x y : ℝ) := (x+y)/2 / (y-x)^2
def noise (H M : ℝ) := H / (M-H)
def slope (H M C r : ℝ) := 4*C*H*M / (r*(M-H))
def top (H M e : ℝ) := 1 + e*H/(2*M)
def drop (e : ℝ) := 1-e
def mid (H M s t k : ℝ) := |k*(s+t)/2-M| / H
def reach (H M s t a k : ℝ) := max (mid H M s t k) (a*k/H)

private lemma center_unit (hs : 0 < s) (_hk : 0 < k) (hM : H < y-x)
    (left : |n*s-x| ≤ H/2) (right : |(n+k)*s-y| ≤ H/2) :
    |(x+y)/2/s-(n+k/2)| ≤ (H-|k*s-(y-x)|)/2*(k/(y-x-H)) := by
  have p := abs_le.mp left
  have q := abs_le.mp right
  have loc : |(n+k/2)*s-(x+y)/2| ≤ (H-|k*s-(y-x)|)/2 := by
    rcases le_total 0 (k*s-(y-x)) with e|e
    · rw [abs_of_nonneg e]
      exact abs_le.mpr ⟨by linarith only [p.1], by linarith only [q.2]⟩
    · rw [abs_of_nonpos e]
      exact abs_le.mpr ⟨by linarith only [q.1], by linarith only [p.2]⟩
  have f : 0 ≤ (H-|k*s-(y-x)|)/2 := (abs_nonneg _).trans loc
  have b : 1/s ≤ k/(y-x-H) := by
    apply (div_le_div_iff₀ hs (sub_pos.mpr hM)).mpr
    linarith only [p.2,q.1]
  rw [show (x+y)/2/s-(n+k/2) = -(((n+k/2)*s-(x+y)/2)*(1/s)) by field_simp; ring,
      abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1/s)]
  exact mul_le_mul loc b (by positivity) f

private lemma center_gap (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hM : H < y-x)
    (ls : |n*s-x| ≤ H/2) (rs : |(n+k)*s-y| ≤ H/2)
    (lt : |m*t-x| ≤ H/2) (rt : |(m+k)*t-y| ≤ H/2)
    (dist : t-s=2*a) (g : 2*P*H ≤ |k*s-(y-x)|+|k*t-(y-x)|) :
    |2*a*((x+y)/2)*(1/s*(1/t))-(n-m)| ≤ (H-P*H)*(k/(y-x-H)) := by
  have k0 := sub_pos.mpr hM
  calc
    _ = |((x+y)/2/s-(n+k/2))-((x+y)/2/t-(m+k/2))| := by
      congr 1
      rw [← dist]
      field_simp
      ring
    _ ≤ |(x+y)/2/s-(n+k/2)|+|(x+y)/2/t-(m+k/2)| := abs_sub _ _
    _ ≤ _ := by
      refine le_trans (add_le_add (center_unit hs hk hM ls rs) (center_unit ht hk hM lt rt)) ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [g]) (by positivity)

lemma reach_bound (hH : 0 < H) (dist : t-s=2*a) :
    2*reach H M s t a k*H ≤ |k*s-M|+|k*t-M| := by
  have g : 2*a*k ≤ |k*s-M|+|k*t-M| := by
    linarith only [congrArg (fun z => z*k) dist, neg_le_abs (k*s-M), le_abs_self (k*t-M)]
  have e : 2*|k*(s+t)/2-M| ≤ |k*s-M|+|k*t-M| := by
    exact (show 2*|k*(s+t)/2-M| = |(k*s-M)+(k*t-M)| by
      rw [show k*s-M+(k*t-M)=2*(k*(s+t)/2-M) by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]).le.trans (abs_add_le _ _)
  rw [mul_assoc, reach, max_mul_of_nonneg _ _ hH.le, mid, div_mul_cancel₀ _ hH.ne',
    div_mul_cancel₀ _ hH.ne', mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact max_le e (by linarith only [g])

lemma reach_le_one (hH : 0 < H) (dist : t-s=2*a)
    (u : |k*s-M| ≤ H) (v : |k*t-M| ≤ H) :
    reach H M s t a k ≤ 1 := by
  apply le_of_mul_le_mul_right _ hH
  linarith only [reach_bound (M:=M) (k:=k) hH dist, u, v]

lemma fraction (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hH : 0 < H) (hM : H < M)
    (u : |k*s-M| ≤ H) (v : |k*t-M| ≤ H)
    (far : mid H M s t k ≤ P) :
    |1 - M^2 / (k^2*s*t)| ≤ (2*M*H*P+H^2)/(M-H)^2 := by
  have hm := hH.trans hM
  have hp : 0 ≤ P := le_trans (by unfold mid; positivity) far
  have md := sub_pos.mpr hM
  have den : (M-H)^2 ≤ k^2*s*t := by
    calc
      _ = (M-H)*(M-H) := sq _
      _ ≤ k*s*(k*t) := by
        exact mul_le_mul (by linarith only [(abs_le.mp u).1])
          (by linarith only [(abs_le.mp v).1]) md.le (by positivity)
      _ = _ := by ring
  have num : |k^2*s*t-M^2| ≤ 2*M*H*P+H^2 := by
    rw [show k^2*s*t-M^2 = 2*M*(k*(s+t)/2-M)+(k*s-M)*(k*t-M) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*M), abs_mul, mul_assoc (2*M), sq H]
    apply add_le_add
    · unfold mid at far
      have hh := (div_le_iff₀ hH).mp far
      rw [mul_comm P H] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    · exact mul_le_mul u v (abs_nonneg _) hH.le
  rw [show 1-M^2/(k^2*s*t)=(k^2*s*t-M^2)/(k^2*s*t) by field_simp,
      abs_div,abs_of_pos (by positivity : 0 < k^2*s*t)]
  exact (div_le_div_of_nonneg_right num (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) den)

private lemma replace_bound (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (ha : 0 < a)
    (hx : 0 < x) (hH : 0 < H) (hM : H < y-x) (hr : 0 < r)
    (u : |k*s-(y-x)| ≤ H) (v : |k*t-(y-x)| ≤ H)
    (small : a*k*r ≤ H) (far : mid H (y-x) s t k ≤ P) :
    |2*a*coef x y*k^2-2*a*((x+y)/2)*(1/s*(1/t))| ≤
       noise H (y-x)*k*slope H (y-x) (coef x y) r*(P+H/(2*(y-x))) := by
  have hm := hH.trans hM
  have hy : 0 < y := by linarith
  have hc : 0 < coef x y := by unfold coef; positivity
  have hp : 0 ≤ P := le_trans (by unfold mid; positivity) far
  have den := sub_pos.mpr hM
  have ne := hm.ne'
  have ak : 2*a*coef x y*k^2 ≤ 2*coef x y*H*k/r := by
    apply (le_div_iff₀ hr).mpr
    calc
      _ = 2*coef x y*k*(a*k*r) := by ring
      _ ≤ 2*coef x y*k*H := by gcongr
      _ = _ := by ring
  calc
    _ = |2*a*coef x y*k^2*(1-(y-x)^2/(k^2*s*t))| := by
      congr 1
      unfold coef
      field_simp
    _ ≤ (2*coef x y*H*k/r) * ((2*(y-x)*H*P+H^2)/(y-x-H)^2) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*a*coef x y*k^2)]
      exact mul_le_mul ak (fraction hs ht hk hH hM u v far) (abs_nonneg _) (by positivity)
    _ = _ := by
      unfold noise slope
      field_simp
      ring

lemma paired (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (ha : 0 < a)
    (hx : 0 < x) (hH : 0 < H) (hM : H < y-x) (hr : 0 < r)
    (ls : |n*s-x| ≤ H/2) (rs : |(n+k)*s-y| ≤ H/2)
    (lt : |m*t-x| ≤ H/2) (rt : |(m+k)*t-y| ≤ H/2)
    (u : |k*s-(y-x)| ≤ H) (v : |k*t-(y-x)| ≤ H)
    (dist : t-s=2*a) (small : a*k*r ≤ H) :
    let e := slope H (y-x) (coef x y) r
    |2*a*coef x y*k^2-(n-m)| ≤ noise H (y-x)*k*
      (top H (y-x) e - drop e * reach H (y-x) s t a k) := by
  let P := reach H (y-x) s t a k
  have center := center_gap hs ht hk hM ls rs lt rt dist (reach_bound hH dist)
  have ad := replace_bound hs ht hk ha hx hH hM hr u v small
    (show mid H (y-x) s t k ≤ P from le_max_left _ _)
  apply (abs_sub_le _ (2*a*((x+y)/2)*(1/s*(1/t))) _).trans
  refine (add_le_add ad center).trans ?_
  change _ + (H-P*H)*(k/(y-x-H)) ≤ _
  dsimp only [top,drop,noise,P]
  have h : y-x-H ≠ 0 := (sub_pos.mpr hM).ne'
  apply le_of_eq
  field_simp
  ring

end KanePacking.Centered
end
end

/- Source module PackRank -/
section
namespace KanePacking
open Finset MeasureTheory Real

lemma rank_interval (m : ℕ) {c r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t)
    (cap : r ≤ c*t^(m+1)) :
    ∃ l u : ℝ, 0 ≤ l ∧ l ≤ u ∧ u ≤ t ∧ c*l^(m+1) = r-1 ∧ c*u^(m+1) = r := by
  let f := fun s : ℝ => c*s^(m+1)
  have zero : f 0 = 0 := by simp [f]
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc ht cont.continuousOn
    (show r ∈ Set.Icc (f 0) (f t) from ⟨zero.le.trans (by linarith),cap⟩)
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc hu.1 cont.continuousOn
    (show r-1 ∈ Set.Icc (f 0) (f u) from ⟨by linarith,by linarith⟩)
  exact ⟨l,u,hl.1,hl.2,hu.2,el,eu⟩

lemma rank_disjoint {m : ℕ} {c r s l u t : ℝ} (hc : 0 < c) (hl : 0 ≤ l)
    (e1 : c*l^(m+1) = s-1) (e2 : c*u^(m+1) = r)
    (hs : r + 1 ≤ s) (ht : l < t) (hu : t ≤ u) : False := by
  have a : c*l^(m+1) < c*u^(m+1) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (ht.trans_le hu) hl (Nat.succ_ne_zero m)) hc
  linarith

lemma rank_integral (m : ℕ) {c r l u : ℝ} (w : ℝ)
    (hl : 0 ≤ l) (hu : l ≤ u) (ht : u ≤ 1)
    (e1 : c*l^(m+1) = r-1) (e2 : c*u^(m+1) = r) :
    (∫ z in Set.Ioc (0:ℝ) 1,
      (Set.Ioc l u).indicator (fun t => (w*c*((m:ℝ)+1))*t^m) z) = w := by
  have sub : Set.Ioc l u ⊆ Set.Ioc 0 1 := fun _ h => ⟨hl.trans_lt h.1,h.2.trans ht⟩
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right sub,
    ← intervalIntegral.integral_of_le hu,intervalIntegral.integral_const_mul,integral_pow]
  have hp : 0 < (m:ℝ)+1 := by positivity
  calc
    _ = w * (c*u^(m+1)-c*l^(m+1)) := by field_simp
    _ = _ := by rw [e1,e2]; ring

/-- A common integration variable transports each atom to an interval below its own cutoff.
    Intervals of equal label are disjoint. -/
theorem rank_pack {ι κ : Type*} {T : Finset ι} {m : ℕ} {Q : ℝ}
    {w k c r : ι → ℝ} {f : ι → κ} (hq : 0 < Q)
    (hc : ∀ i ∈ T, 0 < c i)
    (hk : ∀ i ∈ T, 0 ≤ k i ∧ k i ≤ Q)
    (hr : ∀ i ∈ T, 1 ≤ r i ∧ r i ≤ c i * (Real.sqrt (k i/Q))^(m+1))
    (sep : ∀ i ∈ T, ∀ j ∈ T, f i = f j → i ≠ j →
       c i = c j ∧ (r i + 1 ≤ r j ∨ r j + 1 ≤ r i))
    {G : ℝ → ℝ} (hG : IntegrableOn G (Set.Ioc 0 1) volume)
    (point : ∀ z ∈ Set.Ioc (0:ℝ) 1, ∀ A ⊆ T, Set.InjOn f (A : Set ι) →
       (∀ i ∈ A, Q*z^2 ≤ k i) →
       (∑ i ∈ A, w i*c i*((m:ℝ)+1)*z^m) ≤ G z) :
    (∑ i ∈ T, w i) ≤ ∫ z in Set.Ioc (0:ℝ) 1, G z := by
  classical
  choose! l u hl hlu htop el eu using (show ∀ i ∈ T, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      b ≤ Real.sqrt (k i/Q) ∧ c i*a^(m+1) = r i-1 ∧ c i*b^(m+1) = r i from
    fun i hi => rank_interval m (hr i hi).1 (Real.sqrt_nonneg _) (hr i hi).2)
  let W := fun (i : ι) => (Set.Ioc (l i) (u i)).indicator
    (fun z => w i*c i*((m:ℝ)+1)*z^m)
  have iw : ∀ i ∈ T, IntegrableOn (W i) (Set.Ioc 0 1) volume := by
    intro i _
    apply IntegrableOn.indicator _ measurableSet_Ioc
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (show Continuous (fun z : ℝ => w i*c i*((m:ℝ)+1)*z^m) by
      fun_prop).intervalIntegrable _ _
  have ew : ∀ i ∈ T, (∫ z in Set.Ioc (0:ℝ) 1, W i z) = w i := by
    intro i hi
    have b : u i ≤ 1 := (htop i hi).trans (Real.sqrt_le_one.mpr
      ((div_le_one hq).mpr (hk i hi).2))
    exact rank_integral m (w i) (hl i hi) (hlu i hi) b (el i hi) (eu i hi)
  calc
    _ = ∑ i ∈ T, ∫ z in Set.Ioc (0:ℝ) 1, W i z :=
      sum_congr rfl (fun i hi => (ew i hi).symm)
    _ = ∫ z in Set.Ioc (0:ℝ) 1, ∑ i ∈ T, W i z :=
      (integral_finsetSum T (f:=W) iw).symm
    _ ≤ _ := by
      apply setIntegral_mono_on (integrable_finsetSum T iw) hG measurableSet_Ioc
      intro z hz
      let A := T.filter (fun i => z ∈ Set.Ioc (l i) (u i))
      have sub : A ⊆ T := filter_subset _ _
      have inj : Set.InjOn f (A : Set ι) := by
        intro i hi j hj h
        obtain ⟨hi',li,ui⟩ := mem_filter.mp (show i ∈ A from hi)
        obtain ⟨hj',lj,uj⟩ := mem_filter.mp (show j ∈ A from hj)
        by_contra n
        obtain ⟨e,d⟩ := sep i hi' j hj' h n
        rcases d with d|d
        · exact rank_disjoint (hc i hi') (hl j hj') (e.symm ▸ el j hj') (eu i hi') d lj ui
        · exact rank_disjoint (hc j hj') (hl i hi') (e ▸ el i hi') (eu j hj') d li uj
      have cov : ∀ i ∈ A, Q*z^2 ≤ k i := by
        intro i hi
        obtain ⟨u',_,e⟩ := mem_filter.mp hi
        have e' : z ≤ Real.sqrt (k i/Q) := e.trans (htop i u')
        rw [mul_comm, ← le_div_iff₀ hq]
        calc
          _ ≤ (Real.sqrt (k i/Q))^2 := by gcongr; exact hz.1.le
          _ = _ := Real.sq_sqrt (div_nonneg (hk i u').1 hq.le)
      have res := point z hz A sub inj cov
      dsimp [A] at res
      rw [sum_filter] at res
      apply le_trans _ res
      exact le_of_eq (sum_congr rfl (fun i _ => by
        by_cases h : z ∈ Set.Ioc (l i) (u i) <;> simp [W,h]))

end KanePacking
end

/- Source module PackCount -/
section
namespace KanePacking
open Finset Real

lemma num_card {A : Finset ℕ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ a ∈ A, 0 < a ∧ (a : ℝ) ≤ L) : (A.card : ℝ) ≤ L := by
  have sub : A ⊆ Icc 1 ⌊L⌋₊ := by
    intro a ha
    exact mem_Icc.mpr ⟨(h a ha).1, Nat.le_floor (h a ha).2⟩
  have b := card_le_card sub
  rw [Nat.card_Icc] at b
  exact le_trans (Nat.cast_le.mpr (by omega : A.card ≤ ⌊L⌋₊)) (Nat.floor_le hl)

lemma num_diam {A : Finset ℕ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a : ℝ) - b ≤ L) : (A.card : ℝ) ≤ L+1 := by
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,card_empty,Nat.cast_zero]; linarith
  let a := A.min' ha
  let b := A.max' ha
  have z : a ≤ b := A.min'_le _ (A.max'_mem ha)
  have sub : A ⊆ Icc a b := fun i hi =>
    mem_Icc.mpr ⟨A.min'_le _ hi,A.le_max' _ hi⟩
  have v := card_le_card sub
  rw [Nat.card_Icc] at v
  have g : (A.card:ℝ) + a ≤ (b:ℝ) + 1 :=
    by exact_mod_cast (show A.card + a ≤ b + 1 by omega)
  have u : (b:ℝ) - a ≤ L := h b (A.max'_mem ha) a (A.min'_mem ha)
  linarith

lemma int_diam {A : Finset ℤ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a : ℝ) - b ≤ L) : (A.card : ℝ) ≤ L+1 := by
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,card_empty,Nat.cast_zero]; linarith
  let a := A.min' ha
  let b := A.max' ha
  have z : a ≤ b := A.min'_le _ (A.max'_mem ha)
  have sub : A ⊆ Icc a b := fun i hi =>
    mem_Icc.mpr ⟨A.min'_le _ hi,A.le_max' _ hi⟩
  have v := card_le_card sub
  rw [Int.card_Icc] at v
  have g : (A.card:ℝ) + a ≤ (b:ℝ) + 1 :=
    by exact_mod_cast (show (A.card:ℤ) + a ≤ b + 1 by omega)
  have u : (b:ℝ) - a ≤ L := h b (A.max'_mem ha) a (A.min'_mem ha)
  linarith

lemma card_fiber_bound {ι κ : Type*} [DecidableEq κ] {T : Finset ι} {f : ι → κ}
    {M : ℝ} (bound : ∀ b ∈ T.image f, ((T.filter (fun i => f i = b)).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ ((T.image f).card : ℝ) * M := by
  calc
    _ = ∑ i ∈ T, (1:ℝ) := by simp
    _ = ∑ b ∈ T.image f, ∑ i ∈ T with f i = b, (1:ℝ) :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _b ∈ T.image f, M := sum_le_sum (fun b hb => by simpa using bound b hb)
    _ = _ := by simp

lemma resonance_width {l e k k' m : ℝ} (hl : 0 < l) (_he : 0 ≤ e)
    (hk : 0 < k) (hk' : 0 < k')
    (f : |l * k^2-m| ≤ e*k) (g : |l * k'^2-m| ≤ e*k') :
    k-k' ≤ e/l := by
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_right _ (add_pos hk hk')
  nlinarith only [(abs_le.mp f).2,(abs_le.mp g).1]

/-- The estimate for any prefix, with one positive secondary quotient for each k. -/
lemma resonance_prefix {A : Finset ℕ} {l e p q : ℝ}
    (hl : 0 < l) (he : 0 ≤ e) (hp : 0 ≤ p) (hq : p ≤ q) (hsmall : e*q < 1)
    (valid : ∀ k ∈ A, 0 < k ∧ (k:ℝ) ≤ p ∧ ∃ m : ℕ, 0 < m ∧ |l*(k:ℝ)^2-m| ≤ e*k) :
    (A.card:ℝ) ≤ (e+l)/(1-e*q)*p^2 := by
  classical
  have pos : ∀ k ∈ A, (0:ℝ) < k := fun k hk => by exact_mod_cast (valid k hk).1
  choose! m hm mfit using (show ∀ k ∈ A, ∃ m : ℕ, 0 < m ∧ |l*(k:ℝ)^2-m| ≤ e*k
    from fun k hk => (valid k hk).2.2)
  have hs : 0 < 1-e*q := by linarith
  have card : ((A.image m).card : ℝ) ≤ l*p^2/(1-e*q) := by
    apply num_card (by positivity)
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    refine ⟨hm k hk, (le_div_iff₀ hs).mpr ?_⟩
    have a := (valid k hk).2.1
    have b : l*(k:ℝ)^2 ≤ l*p^2 := by gcongr
    have c : e*k ≤ e*q := by gcongr; exact a.trans hq
    have d : e*q ≤ (m k : ℝ)*(e*q) :=
      le_mul_of_one_le_left (mul_nonneg he (hp.trans hq))
        (by exact_mod_cast (show 1 ≤ m k from hm k hk))
    linarith only [b,c,d,(abs_le.mp (mfit k hk)).1]
  have fib : (A.card : ℝ) ≤ ((A.image m).card : ℝ)*(e/l+1) := by
    apply card_fiber_bound
    intro z _
    apply num_diam (by positivity)
    intro i hi j hj
    obtain ⟨u,f⟩ := mem_filter.mp hi
    obtain ⟨v,g⟩ := mem_filter.mp hj
    have a := mfit i u
    have b := mfit j v
    rw [f] at a
    rw [g] at b
    exact resonance_width hl he (pos i u) (pos j v) a b
  calc
    _ ≤ ((A.image m).card : ℝ)*(e/l+1) := fib
    _ ≤ l*p^2/(1-e*q)*(e/l+1) := by gcongr
    _ = _ := by field_simp

end KanePacking
end

/- Source module TailBook -/
section
/-! Compress all k with a fixed distance label and integer resonance.
Only the smallest k in each group is needed by the density estimate. -/
noncomputable section
namespace KanePacking.Centered
open Finset Real MeasureTheory

structure Model (C E Z F q : ℝ) : Prop where
  hc : 0 < C
  he : 0 ≤ E
  hf : 0 ≤ F
  hz : F ≤ Z
  hq : 0 < q
  cap : E*q*Z < 1

structure Ledger (T : Finset (ℕ × ℕ)) (u : ℕ → ℕ → ℝ) (C E Z F q : ℝ) : Prop where
  ap : ∀ a k, (a,k) ∈ T → 0 < a
  kp : ∀ a k, (a,k) ∈ T → 0 < k
  kt : ∀ a k, (a,k) ∈ T → (k:ℝ) ≤ q
  low : ∀ a k, (a,k) ∈ T → 0 ≤ u a k
  high : ∀ a k, (a,k) ∈ T → u a k ≤ 1
  fit : ∀ a k, (a,k) ∈ T → ∃ m : ℕ, 0 < m ∧
    |2*(a:ℝ)*C*k^2 - m| ≤ E*k*(Z-F*u a k)

variable {T : Finset (ℕ × ℕ)} {u : ℕ → ℕ → ℝ} {C E Z F q : ℝ}

def freq (C E Z q : ℝ) (a : ℕ) : ℝ := 2*(a:ℝ)*C*q^2/(1-E*q*Z)

lemma resonance_rank (w : Model C E Z F q) (b : Ledger T u C E Z F q)
    {a k m : ℕ} (h : (a,k) ∈ T) (mp : 0 < m)
    (fit : |2*(a:ℝ)*C*k^2-m| ≤ E*k*(Z-F*u a k)) :
    1 ≤ (m:ℝ) ∧ (m:ℝ) ≤ freq C E Z q a * (Real.sqrt ((k:ℝ)/q))^(3+1) := by
  have hf := w.hf
  have he := w.he
  have hz := w.hf.trans w.hz
  have hq := w.hq
  have hp := sub_pos.mpr w.cap
  have up : E*k*(Z-F*u a k) ≤ E*q*Z := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self Z (mul_nonneg hf (b.low _ _ h))) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b.kt _ _ h) he) hz
  have p : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from mp)
  refine ⟨p,?_⟩
  calc
    _ ≤ 2*(a:ℝ)*C*k^2/(1-E*q*Z) := by
      apply (le_div_iff₀ hp).mpr
      have lim := le_mul_of_one_le_left (by positivity : 0 ≤ E*q*Z) p
      linarith only [(abs_le.mp fit).1, up, lim]
    _ = _ := by
      unfold freq
      rw [show (3+1:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
      field_simp

def sectionK (T : Finset (ℕ × ℕ)) (key : ℕ × ℕ → ℕ × ℕ) (i : ℕ × ℕ) :=
  (T.filter (fun j => key j = i)).image Prod.snd

theorem transport (w : Model C E Z F q) (b : Ledger T u C E Z F q)
    {cost weight : ℕ → ℕ → ℝ} {G : ℝ → ℝ}
    (block : ∀ (a m : ℕ) (K : Finset ℕ) (t : ℕ), t ∈ K →
      (∀ j ∈ K, t ≤ j ∧ (a,j) ∈ T ∧
        |2*(a:ℝ)*C*j^2-m| ≤ E*j*(Z-F*u a j)) →
      (∑ j ∈ K, weight a j)*(2*(a:ℝ)*C) ≤ cost a t)
    (hG : IntegrableOn G (Set.Ioc 0 1) volume)
    (point : ∀ z ∈ Set.Ioc (0:ℝ) 1, ∀ (A : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℕ),
       Set.InjOn Prod.fst (A : Set (ℕ × ℕ)) →
       (∀ i ∈ A, (i.1,t i) ∈ T ∧ q*z^2 ≤ t i) →
       (∑ i ∈ A, cost i.1 (t i)) * (4*z^3*q^2/(1-E*q*Z)) ≤ G z) :
    (∑ i ∈ T, weight i.1 i.2) ≤ ∫ z in Set.Ioc (0:ℝ) 1, G z := by
  classical
  choose! m mp fit using (show ∀ i ∈ T, ∃ m : ℕ, 0 < m ∧
      |2*(i.1:ℝ)*C*i.2^2-m| ≤ E*i.2*(Z-F*u i.1 i.2) from
      fun i h => b.fit _ _ h)
  let key := fun i : ℕ × ℕ => (i.1,m i)
  let U := T.image key
  let K := sectionK T key
  have yes : ∀ i ∈ U, (K i).Nonempty := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j.2,mem_image_of_mem _ (mem_filter.mpr ⟨hj,rfl⟩)⟩
  have spec : ∀ i ∈ U, ∀ k ∈ K i, (i.1,k) ∈ T ∧ m (i.1,k) = i.2 := by
    intro i _ k h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨mem,eq⟩ := mem_filter.mp hj
    rw [← eq]
    exact ⟨mem,rfl⟩
  let t := fun i => if h : i ∈ U then (K i).min' (yes i h) else 0
  have least : ∀ i ∈ U, t i ∈ K i ∧ ∀ j ∈ K i, t i ≤ j := by
    intro i h
    simp only [t,dif_pos h]
    exact ⟨min'_mem _ _,fun j hj => min'_le _ _ hj⟩
  have tag : ∀ i ∈ U, (i.1,t i) ∈ T := fun i h =>
    (spec _ h _ (least _ h).1).1
  let mass := fun i : ℕ × ℕ => ∑ j ∈ K i, weight i.1 j
  have total : (∑ i ∈ T, weight i.1 i.2) = ∑ i ∈ U, mass i := by
    rw [← sum_fiberwise_of_maps_to (t:=U) (g:=key) (fun j h => mem_image_of_mem key h) (fun i => weight i.1 i.2)]
    apply sum_congr rfl
    intro i _
    have inj : Set.InjOn Prod.snd (↑(T.filter fun j => key j = i) : Set (ℕ × ℕ)) := by
      intro j hj l hl e
      have same := congrArg Prod.fst ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
      exact Prod.ext same e
    unfold mass K sectionK
    rw [sum_image inj]
    apply sum_congr rfl
    intro j hj
    have same := congrArg Prod.fst (mem_filter.mp hj).2
    exact congrArg (fun a => weight a j.2) same
  rw [total]
  have hc := w.hc
  have hq := w.hq
  have hd := sub_pos.mpr w.cap
  refine rank_pack (f:=Prod.fst) (m:=3) (k:=fun i => (t i:ℝ))
    (r:=fun i => (i.2:ℝ)) (c:=fun i => freq C E Z q i.1) hq ?_ ?_ ?_ ?_ hG ?_
  · intro i h
    have ap := b.ap _ _ (tag _ h)
    unfold freq
    positivity
  · intro i h
    exact ⟨by positivity,b.kt _ _ (tag _ h)⟩
  · intro i h
    rw [← (spec _ h _ (least _ h).1).2]
    exact resonance_rank w b (tag _ h) (mp _ (tag _ h)) (fit _ (tag _ h))
  · intro i hi j hj e ne
    refine ⟨congrArg (freq C E Z q) e,?_⟩
    have sq : i.2 ≠ j.2 := fun h => ne (Prod.ext e h)
    exact_mod_cast (show i.2 + 1 ≤ j.2 ∨ j.2 + 1 ≤ i.2 by omega)
  · intro z hz A sub inj lo
    have zp := hz.1
    apply le_trans _ (point z hz A t inj (fun i h => ⟨tag _ (sub h),lo _ h⟩))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have h := sub hi
    have cb : mass i*(2*(i.1:ℝ)*C) ≤ cost i.1 (t i) := by
      refine block i.1 i.2 _ _ (least _ h).1 ?_
      intro j hj
      obtain ⟨mem,eq⟩ := spec _ h _ hj
      exact ⟨(least _ h).2 _ hj,mem, eq ▸ fit (i.1,j) mem⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right cb (by positivity : 0 ≤ 4*z^3*q^2/(1-E*q*Z)))
    unfold freq
    push_cast
    exact le_of_eq (by ring)

end KanePacking.Centered
end
end

/- Source module TailTags -/
section
/-! Keep the farthest witness of every distance-quotient pair. -/
noncomputable section
namespace KanePacking.Centered
open Finset Real

def tag (k : ℕ → ℕ) (i : ℕ × ℕ) := ((i.2-i.1)/2,k i.1)

def spanValue (H M : ℝ) (k : ℕ → ℕ) (i : ℕ × ℕ) : ℝ :=
   reach H M i.1 i.2 (tag k i).1 (k i.1)

def mark (S : Finset ℕ) (k : ℕ → ℕ) (A : ℕ → ℝ) :=
  (S ×ˢ S).filter fun i =>
    i.1 < i.2 ∧ k i.1 = k i.2 ∧ (i.2:ℝ)-i.1 ≤ 2*A (k i.1)

structure Tags (S : Finset ℕ) (k : ℕ → ℕ) (H M : ℝ) (A : ℕ → ℝ)
    (T : Finset (ℕ × ℕ)) (u : ℕ → ℕ → ℝ) : Prop where
  small : ∀ a j, (a,j) ∈ T → (a:ℝ) ≤ A j
  occur : ∀ a j, (a,j) ∈ T → j ∈ S.image k
  frac : ∀ a j, (a,j) ∈ T → (a:ℝ)*j/H ≤ u a j
  pair : ∀ s ∈ S, ∀ t ∈ S, s < t → k s=k t → (t:ℝ)-s ≤ 2*A (k s) →
    ((t-s)/2,k s) ∈ T ∧ mid H M s t (k s) ≤ u ((t-s)/2) (k s)

variable {x y H q r : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ} {A : ℕ → ℝ}

lemma pick (V : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (k : ℕ → ℕ) :
    ∃ u : ℕ → ℕ → ℝ,
      (∀ i ∈ V, f i ≤ u (tag k i).1 (tag k i).2) ∧
      (∀ a j, (a,j) ∈ V.image (tag k) → ∃ i ∈ V, tag k i = (a,j) ∧ u a j = f i) := by
  classical
  let R := fun a j => V.filter (fun i => tag k i = (a,j))
  let u := fun a j => if h : (R a j).Nonempty then (R a j).sup' h f else 0
  refine ⟨u,?_,?_⟩
  · intro i hi
    have m : i ∈ R (tag k i).1 (tag k i).2 := mem_filter.mpr ⟨hi,rfl⟩
    simp only [u,dif_pos (show (R _ _).Nonempty from ⟨i,m⟩)]
    exact le_sup' f m
  · intro a j hj
    obtain ⟨i,hi,e⟩ := mem_image.mp hj
    have pos : (R a j).Nonempty := ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
    obtain ⟨l,hl,eq⟩ := exists_mem_eq_sup' pos f
    refine ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2,?_⟩
    simp only [u,dif_pos pos,eq]

set_option maxHeartbeats 600000 in
theorem label_set (good : Good x y H S n k)
    (uniq : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 0 < H) (hm : H < M x y) (hr : 0 < r)
    (tall : ∀ s ∈ S, H < (s:ℝ)) (topK : ∀ s ∈ S, (k s:ℝ) ≤ q)
    (short : ∀ s ∈ S, A (k s)*k s*r ≤ H) :
    let C := coef x y
    let E := noise H (M x y)
    let e := slope H (M x y) C r
    ∃ (T : Finset (ℕ × ℕ)) (u : ℕ → ℕ → ℝ), Tags S k H (M x y) A T u ∧
       Ledger T u C E (top H (M x y) e) (drop e) q := by
  let C := coef x y
  let E := noise H (M x y)
  let e := slope H (M x y) C r
  let V := mark S k A
  let T := V.image (tag k)
  obtain ⟨u,all,rep⟩ := pick V (spanValue H (M x y) k) k
  have properties : ∀ a j, (a,j) ∈ T →
      0 < a ∧ (a:ℝ) ≤ A j ∧ j ∈ S.image k ∧
      (a:ℝ)*j/H ≤ u a j ∧ u a j ≤ 1 ∧
      ∃ m : ℕ, 0 < m ∧ |2*(a:ℝ)*C*j^2-m| ≤ E*j*(top H (M x y) e-drop e*u a j) := by
    intro a j mem
    obtain ⟨⟨s,t⟩,inV,eq,um⟩ := rep a j mem
    obtain ⟨p,st,same,ab⟩ := mem_filter.mp inV
    obtain ⟨hs,ht⟩ := mem_product.mp p
    simp only [tag,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨ap,dist⟩ := odd_diff (good.odd _ hs) (good.odd _ ht) st
    have sm : (↑((t-s)/2 : ℕ) : ℝ) ≤ A (k s) := by
      dsimp at ab
      linarith only [ab,dist]
    have pk : 0 < (k s:ℝ) := by exact_mod_cast good.pos _ hs
    have less : n t < n s := good.nstrict uniq hs ht st (tall t ht) same
    have right := good.right _ ht
    have gap := good.gap ht
    change k s = k t at same
    rw [← same] at gap right
    rw [um]
    refine ⟨ap,sm,mem_image_of_mem _ hs,le_max_right _ _,
      reach_le_one hh dist (good.gap hs) gap, n s-n t, Nat.sub_pos_of_lt less,?_⟩
    rw [Nat.cast_sub less.le]
    exact paired (hh.trans (tall s hs)) (hh.trans (tall t ht)) pk (by exact_mod_cast ap)
      hx hh hm hr (good.left _ hs) (good.right _ hs) (good.left _ ht) right (good.gap hs) gap
      dist (le_trans (by gcongr) (short s hs))
  have occurs := fun a j h => (properties a j h).2.2.1
  refine ⟨T,u,⟨fun a j h => (properties a j h).2.1,occurs,
    fun a j h => (properties a j h).2.2.2.1,?_⟩,
    ⟨fun a j h => (properties a j h).1,?_,?_,?_,
    fun a j h => (properties a j h).2.2.2.2.1, fun a j h => (properties a j h).2.2.2.2.2⟩⟩
  · intro s hs t ht st same d
    have mem : (s,t) ∈ V := mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,st,same,d⟩
    have a := all (s,t) mem
    simp only [spanValue,reach,tag,max_le_iff] at a
    exact ⟨mem_image_of_mem (tag k) mem,a.1⟩
  · intro a j h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (occurs a j h)
    exact good.pos _ hs
  · intro a j h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (occurs a j h)
    exact topK _ hs
  · intro a j h
    exact le_trans (by positivity) (properties a j h).2.2.2.1

end KanePacking.Centered
end
end

/- Source module TailLayers -/
section
/-! Slice a family of common integer resonances by an auxiliary real weight. -/
noncomputable section
namespace KanePacking.Centered
open Finset MeasureTheory Real

lemma layer_int {u : ℝ} (h : 0 ≤ u) (cap : u ≤ 1) :
    (∫ z in Set.Ioc (0:ℝ) 1, (Set.Ioc (0:ℝ) u).indicator (fun _ => (1:ℝ)) z) = u := by
  have sub : Set.Ioc (0:ℝ) u ⊆ Set.Ioc 0 1 := fun _ h => ⟨h.1,h.2.trans cap⟩
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right sub,
    setIntegral_const,Real.volume_real_Ioc_of_le h]
  simp

lemma line_cost (l E Z F : ℝ) :
    (∫ z in Set.Ioc (0:ℝ) 1, E*(Z-F*z)/l+1) = E*(Z-F/2)/l+1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have a : IntervalIntegrable (fun z : ℝ => E*(Z-F*z)/l) volume 0 1 :=
    (show Continuous (fun z : ℝ => E*(Z-F*z)/l) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add a intervalIntegrable_const,
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun z : ℝ => F*z) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const,integral_id]
  simp
  <;> ring

variable {T : Finset ℕ} {l E Z F m : ℝ} {u : ℕ → ℝ}

theorem layers (hl : 0 < l) (he : 0 ≤ E) (hf : 0 ≤ F) (hZ : F ≤ Z)
    (ok : ∀ k ∈ T, 0 < k ∧ 0 ≤ u k ∧ u k ≤ 1 ∧
        |l*(k:ℝ)^2 - m| ≤ E*k*(Z-F*u k)) :
    (∑ k ∈ T, u k) ≤ E*(Z-F/2)/l+1 := by
  classical
  let I := Set.Ioc (0:ℝ) 1
  let f := fun k => (Set.Ioc (0:ℝ) (u k)).indicator (fun _ => (1:ℝ))
  have fi : ∀ k ∈ T, IntegrableOn (f k) I volume := by
    intro k _
    unfold f
    apply IntegrableOn.indicator _ measurableSet_Ioc
    exact integrableOn_const (by unfold I; rw [Real.volume_Ioc]; finiteness)
  have gi : IntegrableOn (fun z => E*(Z-F*z)/l+1) I volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (show Continuous (fun z : ℝ => E*(Z-F*z)/l+1) by fun_prop).intervalIntegrable _ _
  calc
    _ = ∑ k ∈ T, ∫ z in I, f k z := by
      exact sum_congr rfl fun k h => (layer_int (ok k h).2.1 (ok k h).2.2.1).symm
    _ = ∫ z in I, ∑ k ∈ T, f k z := (integral_finsetSum T (f:=f) fi).symm
    _ ≤ ∫ z in I, E*(Z-F*z)/l+1 := by
      refine setIntegral_mono_on (integrable_finsetSum T fi) gi measurableSet_Ioc ?_
      intro z hz
      let U := T.filter (fun k => z ∈ Set.Ioc (0:ℝ) (u k))
      have card : (∑ k ∈ T, f k z) = (U.card:ℝ) := by
        rw [show (U.card:ℝ) = ∑ _i ∈ U, (1:ℝ) by simp]
        unfold U
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : z ∈ Set.Ioc (0:ℝ) (u i)
        · simp only [f,Set.indicator_of_mem h,if_pos h]
        · simp only [f,Set.indicator_of_notMem h,if_neg h]
      have nn : 0 ≤ Z-F*z := sub_nonneg.mpr ((mul_le_of_le_one_right hf hz.2).trans hZ)
      have test : ∀ k ∈ U, 0 < (k:ℝ) ∧ |l*(k:ℝ)^2-m| ≤ E*(Z-F*z)*k := by
        intro k hk
        obtain ⟨h,j⟩ := mem_filter.mp hk
        refine ⟨by exact_mod_cast (ok k h).1, (ok k h).2.2.2.trans ?_⟩
        rw [mul_right_comm E _ (k:ℝ)]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_left (mul_le_mul_of_nonneg_left j.2 hf) Z) (by positivity)
      rw [card]
      refine num_diam (by positivity) ?_
      intro a h b j
      exact resonance_width hl (by positivity) (test _ h).1 (test _ j).1 (test _ h).2 (test _ j).2
    _ = _ := line_cost _ _ _ _

end KanePacking.Centered
end
end

/- Source module PackPrefix -/
section
noncomputable section
namespace KanePacking
open Finset Real

lemma num_first {A : Finset ℕ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ a ∈ A, (a : ℝ) ≤ L) :
    (∑ a ∈ A, (a:ℝ)) * 2 ≤ L*(L+1) := by
  let m := ⌊L⌋₊
  have sub : A ⊆ range (m+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h i hi)))
  have em : (∑ i ∈ range (m+1), (i:ℝ)) * 2 = ((m:ℝ)+1)*m := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ i ∈ range (m+1), i) * 2 = (m+1)*m by
      simpa only [Nat.add_sub_cancel] using sum_range_id_mul_two (m+1))
  have le : (m:ℝ) ≤ L := Nat.floor_le hl
  calc
    _ ≤ (∑ i ∈ range (m+1), (i:ℝ))*2 := by
      gcongr
    _ = _ := em
    _ ≤ (L+1)*L := by gcongr
    _ = _ := by ring

def pref (T : Finset (ℕ × ℕ)) (i : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  T.filter (fun j => j.1 = i.1 ∧ j.2 ≤ i.2)

lemma pref_mem {T : Finset (ℕ × ℕ)} {i : ℕ × ℕ} (hi : i ∈ T) : i ∈ pref T i :=
  mem_filter.mpr ⟨hi,rfl,le_rfl⟩

lemma pref_lt {T : Finset (ℕ × ℕ)} {i j : ℕ × ℕ} (hj : j ∈ T)
    (h : i.1 = j.1) (lt : i.2 < j.2) :
    ((pref T i).card:ℝ)+1 ≤ (pref T j).card := by
  have sub : pref T i ⊆ pref T j := by
    intro p hp
    obtain ⟨a,b,c⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,b.trans h,c.trans lt.le⟩
  have miss : j ∉ pref T i := fun hm => lt.not_ge (mem_filter.mp hm).2.2
  have ssub : pref T i ⊂ pref T j := ⟨sub,fun e => miss (e (pref_mem hj))⟩
  exact_mod_cast (show (pref T i).card+1 ≤ (pref T j).card from card_lt_card ssub)

def resonant (l e : ℝ) (k : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ |l*(k:ℝ)^2-m| ≤ e*k

structure Extra (T : Finset (ℕ × ℕ)) (q r H C E : ℝ) : Prop where
  apos : ∀ p ∈ T, 0 < p.1
  kpos : ∀ p ∈ T, 0 < p.2
  cut : ∀ p ∈ T, (p.2 : ℝ) ≤ q
  size : ∀ p ∈ T, (p.1:ℝ)*p.2*(r*Real.sqrt (q/p.2)) ≤ H
  fit : ∀ p ∈ T, resonant (2*(p.1:ℝ)*C) E p.2

def rate (q C E : ℝ) (a : ℕ) : ℝ := (E+2*(a:ℝ)*C)/(1-E*q)*q^2

lemma Extra.bound {T : Finset (ℕ × ℕ)} {q r H C E : ℝ}
    (info : Extra T q r H C E) (hq : 0 < q) (hc : 0 < C) (he : 0 ≤ E) (eq : E*q < 1)
    {p : ℕ × ℕ} (hp : p ∈ T) :
    1 ≤ ((pref T p).card:ℝ) ∧
    ((pref T p).card:ℝ) ≤ rate q C E p.1 * (Real.sqrt ((p.2:ℝ)/q))^(3+1) := by
  refine ⟨by exact_mod_cast (show 1 ≤ (pref T p).card from card_pos.mpr ⟨p,pref_mem hp⟩),?_⟩
  have ha := info.apos p hp
  have inj : Set.InjOn Prod.snd (pref T p : Set (ℕ × ℕ)) := by
    intro i hi j hj e
    exact Prod.ext ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) e
  have raw : (((pref T p).image Prod.snd).card:ℝ) ≤
      (E+2*(p.1:ℝ)*C)/(1-E*q)*(p.2:ℝ)^2 := by
    apply resonance_prefix (by positivity) he (by positivity) (info.cut p hp) eq
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨iT,ie,ik⟩ := mem_filter.mp hi
    exact ⟨info.kpos i iT,Nat.cast_le.mpr ik,ie ▸ info.fit i iT⟩
  rw [card_image_of_injOn inj] at raw
  calc
    _ ≤ _ := raw
    _ = _ := by
      unfold rate
      rw [show (3+1:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
      have hpos : 0 < 1-E*q := by linarith
      field_simp

lemma rate_sum {A : Finset ℕ} {q C E U : ℝ} (hq : 0 < q)
    (hc : 0 < C) (he : 0 ≤ E) (eq : E*q < 1) (hu : 0 ≤ U)
    (v : ∀ a ∈ A, 0 < a ∧ (a:ℝ) ≤ U) :
    (∑ a ∈ A, rate q C E a) ≤ q^2/(1-E*q)*((E+C)*U+C*U^2) := by
  have hp : 0 < 1-E*q := by linarith
  have s := num_first hu (A:=A) (fun a ha => (v a ha).2)
  have c := num_card hu v
  calc
    _ = ((A.card:ℝ)*E + 2*(∑ a ∈ A,(a:ℝ))*C)/(1-E*q)*q^2 := by
      unfold rate
      rw [← sum_mul, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
    _ ≤ (U*E + (U*(U+1))*C)/(1-E*q)*q^2 := by
      rw [mul_comm (2:ℝ)]
      gcongr
    _ = _ := by ring

end KanePacking
end
end

/- Source module TailSums -/
section
/-! Endpoint-corrected triangular weights at every real cutoff. -/
noncomputable section
namespace KanePacking.Centered
open Finset Real

def ramp (A : ℝ) (a : ℕ) := 1-(a:ℝ)/A

lemma ramp_sums {A : ℝ} (ha : 0 < A) (n : ℕ) :
    A*(∑ i ∈ Icc 1 n, ramp A i) = n*A - (n:ℝ)*(n+1)/2 ∧
    3*A*(∑ i ∈ Icc 1 n, 2*(i:ℝ)*ramp A i) = (n:ℝ)*(n+1)*(3*A-(2*n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have no : n+1 ∉ Icc 1 n := by simp
    rw [step,sum_insert no,sum_insert no,mul_add,mul_add (3*A),ih.1,ih.2]
    unfold ramp
    push_cast
    constructor <;> field_simp <;> ring

lemma ramp_mass {T : Finset ℕ} {A : ℝ} (ha : 0 < A)
    (ok : ∀ i ∈ T, 0 < i ∧ (i:ℝ) ≤ A) :
    (∑ a ∈ T, ramp A a) ≤ A/2 ∧
    (∑ a ∈ T, 2*(a:ℝ)*ramp A a) ≤ A^2/3 := by
  let n := ⌊A⌋₊
  let U := Icc 1 n
  have sub : T ⊆ U := fun i h => mem_Icc.mpr ⟨(ok i h).1,Nat.le_floor (ok i h).2⟩
  have fl : (n:ℝ) ≤ A := Nat.floor_le ha.le
  have rp : ∀ i ∈ U, 0 ≤ ramp A i := fun i h =>
    sub_nonneg.mpr ((div_le_one ha).mpr ((Nat.cast_le.mpr (mem_Icc.mp h).2).trans fl))
  obtain ⟨h1,h2⟩ := ramp_sums ha n
  constructor
  · refine (sum_le_sum_of_subset_of_nonneg sub (fun i h _ => rp i h)).trans ?_
    apply le_of_mul_le_mul_left _ ha
    change A*(∑ i ∈ Icc 1 n, ramp A i) ≤ _
    rw [h1]
    nlinarith only [sq_nonneg (A-n),Nat.cast_nonneg (α:=ℝ) n]
  · refine (sum_le_sum_of_subset_of_nonneg sub
      (fun i h _ => mul_nonneg (by positivity : 0 ≤ 2*(i:ℝ)) (rp i h))).trans ?_
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*A)
    change 3*A*(∑ i ∈ Icc 1 n, 2*(i:ℝ)*ramp A i) ≤ _
    rw [h2]
    have hp := sub_nonneg.mpr fl
    have u : 0 ≤ (A-n)^3+3*(n:ℝ)*(A-n-1/2)^2+n/4 := by positivity
    linarith only [u]

end KanePacking.Centered
end
end

/- Source module PackIntegral -/
section
noncomputable section
namespace KanePacking

open MeasureTheory Finset Real

/-- Density used after the quadratic change of variable for the quotient. -/
def lineWeight (L : ℝ) (m : ℕ) (t : ℝ) : ℝ := t^m * (L-2*Real.log t)

lemma log_monomial (n : ℕ) :
    (∫ x in (0:ℝ)..1, x^n*Real.log x) = -1/((n:ℝ)+1)^2 := by
  have eq :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a:=0) (b:=1) (f:=fun z : ℝ => z^(n+1))
      (f':=fun z : ℝ => ((n:ℝ)+1)*z^n) (g:=Real.log)
      (by fun_prop)
      (by
        intro z _
        simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using hasDerivAt_pow (n+1) z)
      (by
        intro z hz
        have : 0 < z := by simpa [min_eq_left (by norm_num : (0:ℝ) ≤ 1)] using hz.1
        positivity)
  have expand : (fun z : ℝ => (Real.log ∘ (fun x : ℝ => x^(n+1))) z *
      (((n:ℝ)+1)*z^n)) = (fun z : ℝ => ((n:ℝ)+1)^2 * (z^n*Real.log z)) := by
    funext z
    simp only [Function.comp_apply, Real.log_pow, Nat.cast_add, Nat.cast_one]
    ring
  rw [expand, intervalIntegral.integral_const_mul, one_pow, zero_pow (by omega : n+1 ≠ 0),
    integral_log_from_zero, Real.log_one] at eq
  apply (eq_div_iff (by positivity : ((n:ℝ)+1)^2 ≠ 0)).mpr
  rw [mul_comm]
  simpa using eq

lemma line_intble (L : ℝ) (m : ℕ) :
    IntervalIntegrable (lineWeight L m) volume 0 1 := by
  exact ((intervalIntegrable_const (c:=L)).sub
    ((intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).const_mul 2)).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => t^m) _ by fun_prop)

lemma line_integral (L : ℝ) (m : ℕ) :
    (∫ z in (0:ℝ)..1, lineWeight L m z) =
      L/((m:ℝ)+1) + 2/((m:ℝ)+1)^2 := by
  have iv : IntervalIntegrable (fun z : ℝ => z^m*Real.log z) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).continuousOn_mul (by fun_prop)
  rw [show lineWeight L m = (fun z : ℝ => L*z^m - 2*(z^m*Real.log z)) by
       funext z; unfold lineWeight; ring]
  have ic : IntervalIntegrable (fun z : ℝ => L*z^m) volume 0 1 :=
    (show Continuous (fun z : ℝ => L*z^m) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ic (iv.const_mul 2), intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const_mul, integral_pow, log_monomial, one_pow,
     zero_pow (by omega : m+1 ≠ 0)]
  ring

def quadWeight (L u v w z : ℝ) : ℝ :=
  u*lineWeight L 0 z + v*lineWeight L 1 z + w*lineWeight L 2 z

lemma quad_intble (L u v w : ℝ) :
    IntegrableOn (quadWeight L u v w) (Set.Ioc 0 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (((line_intble L 0).const_mul u).add ((line_intble L 1).const_mul v)).add
    ((line_intble L 2).const_mul w)

lemma quad_integral (L u v w : ℝ) :
    (∫ z in Set.Ioc (0:ℝ) 1, quadWeight L u v w z) =
      u*(L+2) + v*(L/2+1/2) + w*(L/3+2/9) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold quadWeight
  rw [intervalIntegral.integral_add
    (((line_intble L 0).const_mul u).add ((line_intble L 1).const_mul v))
    ((line_intble L 2).const_mul w),
    intervalIntegral.integral_add ((line_intble L 0).const_mul u) ((line_intble L 1).const_mul v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,line_integral,line_integral,line_integral]
  norm_num

end KanePacking
end
end

/- Source module PackHead -/
section
noncomputable section
namespace KanePacking

open MeasureTheory Finset Real

def atom (q r L : ℝ) (k : ℕ) : ℝ :=
  (r*Real.sqrt (q/k)+1)*(L+Real.log (q/k))

lemma atom_le {q r L z : ℝ} {k : ℕ} (hq : 0 < q) (hr : 0 < r) (hL : 0 ≤ L)
    (hk : (k:ℝ) ≤ q) (hz : z ∈ Set.Ioc (0:ℝ) 1) (lo : q*z^2 ≤ k) :
    atom q r L k ≤ (r/z+1)*(L-2*Real.log z) := by
  have zp := hz.1
  have pos : (0:ℝ) < k := lt_of_lt_of_le (by positivity) lo
  have hl : 0 ≤ Real.log (q/k) := Real.log_nonneg ((one_le_div pos).mpr hk)
  have v : q/k ≤ (1/z)^2 := by
    rw [div_pow,one_pow]
    exact (div_le_div_iff₀ pos (by positivity)).mpr (by simpa using lo)
  have t : Real.sqrt (q/k) ≤ 1/z :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,v⟩)
  have u : Real.log (q/k) ≤ -(2*Real.log z) := by
    have p := Real.log_le_log (by positivity) v
    simpa only [Real.log_pow,Real.log_div (by norm_num : (1:ℝ) ≠ 0) zp.ne',
      Real.log_one, Nat.cast_ofNat, zero_sub,mul_neg] using p
  unfold atom
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [div_eq_mul_one_div r]
    gcongr
  · linarith

lemma atom_sqrt {q z : ℝ} {k : ℕ} (hq : 0 < q) (hz : 0 < z) (lo : q*z^2 ≤ k) :
    z * Real.sqrt (q/k) ≤ 1 := by
  have pos : (0:ℝ) < k := lt_of_lt_of_le (by positivity) lo
  rw [mul_comm, ← le_div_iff₀ hz, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,one_pow]
  exact (div_le_div_iff₀ pos (by positivity)).mpr (by simpa using lo)

lemma atom_quota {q r H z : ℝ} {a k : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hz : 0 < z) (lo : q*z^2 ≤ k)
    (short : (a:ℝ)*k*(r*Real.sqrt (q/k)) ≤ H) : (a:ℝ) ≤ H/(r*q*z) := by
  have hk : (0:ℝ) < k := lt_of_lt_of_le (by positivity) lo
  have aux : q*z ≤ (k:ℝ)*Real.sqrt (q/k) := by
    calc
      _ = (z * Real.sqrt (q/k))*((k:ℝ)*Real.sqrt (q/k)) := by
        rw [show (z * Real.sqrt (q/k))*((k:ℝ)*Real.sqrt (q/k)) =
          z*k*(Real.sqrt (q/k))^2 by ring, Real.sq_sqrt (by positivity)]
        field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (atom_sqrt hq hz lo)
  apply (le_div_iff₀ (by positivity : 0 < r*q*z)).mpr
  calc
    _ = (a:ℝ)*r*(q*z) := by ring
    _ ≤ (a:ℝ)*r*(k*Real.sqrt (q/k)) := by gcongr
    _ = (a:ℝ)*k*(r*Real.sqrt (q/k)) := by ring
    _ ≤ _ := short

lemma atom_head (A : Finset ℕ) {q r L : ℝ} (hq : 0 < q) (hr : 0 < r) (hL : 0 ≤ L)
    (valid : ∀ k ∈ A, 0 < k ∧ (k:ℝ) ≤ q) :
    (∑ k ∈ A, atom q r L k) ≤ q*(r*(2*L+4)+L+1) := by
  let G := quadWeight L (2*q*r) (2*q) 0
  have pack : (∑ k ∈ A, atom q r L k) ≤ ∫ z in Set.Ioc (0:ℝ) 1, G z := by
    refine rank_pack (f:=fun _ => ()) (m:=1) (k:=fun k : ℕ => (k:ℝ))
      (r:=fun k : ℕ => (k:ℝ)) (c:=fun _ => q) hq (fun _ _ => hq)
      (fun k hk => ⟨by positivity,(valid k hk).2⟩) ?_ ?_ (quad_intble _ _ _ _) ?_
    · intro k hk
      refine ⟨by exact_mod_cast ((valid k hk).1 : 1 ≤ k),?_⟩
      rw [Real.sq_sqrt (by positivity)]
      exact le_of_eq (by field_simp)
    · intro i _ j _ _ n
      refine ⟨rfl,?_⟩
      exact_mod_cast (show i+1 ≤ j ∨ j+1 ≤ i by omega)
    · intro z hz B sub inj lo
      have b : B.card ≤ 1 := card_le_one.mpr (fun _ h _ e => inj h e rfl)
      rcases B.eq_empty_or_nonempty with e|⟨k,hk⟩
      · have hw : 0 ≤ L-2*Real.log z := by linarith only [hL,Real.log_nonpos hz.1.le hz.2]
        rw [e,sum_empty]
        have hz' := hz.1
        unfold G quadWeight lineWeight
        positivity
      · have e : B = {k} := by
          ext j
          rw [mem_singleton]
          exact ⟨fun hj => card_le_one.mp b j hj k hk, fun eq => eq.symm ▸ hk⟩
        rw [e,sum_singleton]
        have hz' := hz.1
        calc
          _ ≤ (r/z+1)*(L-2*Real.log z)*q*((↑(1:ℕ):ℝ)+1)*z^1 := by
            gcongr
            exact atom_le hq hr hL (valid k (sub hk)).2 hz (lo k hk)
          _ = G z := by
            unfold G quadWeight lineWeight
            push_cast
            field_simp
            ring
  rw [show G = quadWeight L (2*q*r) (2*q) 0 from rfl,quad_integral] at pack
  exact pack.trans_eq (by ring)

end KanePacking
end
end

/- Source module TailShort -/
section
noncomputable section
namespace KanePacking.Centered
open Real Finset

def logs (q L : ℝ) (k : ℕ) := L + log (q/k)
def scale (q r : ℝ) (k : ℕ) := r * Real.sqrt (q/k)
def width (H q r : ℝ) (k : ℕ) := H / (k*scale q r k)
def saved (H q r : ℝ) (a k : ℕ) := ramp (width H q r k) a

variable {q r H C E Z F L G : ℝ} {a i j : ℕ}

lemma log_mono (hq : 0 < q) (hi : 0 < i) (ij : i ≤ j) :
    logs q L j ≤ logs q L i := by
  have xi : (0:ℝ) < i := by exact_mod_cast hi
  have xj : (i:ℝ) ≤ j := by exact_mod_cast ij
  have jj := xi.trans_le xj
  unfold logs
  exact add_le_add_right (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hq.le xi xj)) _

lemma log_pos (hl : 0 ≤ L) (hi : 0 < i) (h : (i:ℝ) ≤ q) : 0 ≤ logs q L i :=
  add_nonneg hl (Real.log_nonneg ((one_le_div (by exact_mod_cast hi : (0:ℝ)< i)).mpr h))

lemma scale_pos (hq : 0 < q) (hr : 0 < r) (hi : 0 < i) : 0 < scale q r i := by
  unfold scale
  positivity

lemma scale_mono (hq : 0 < q) (hr : 0 < r) (hi : 0 < i) (ij : i ≤ j) :
    scale q r j ≤ scale q r i := by
  unfold scale
  have xi : (0:ℝ) < i := by exact_mod_cast hi
  gcongr

lemma width_pos (hh : 0 < H) (hq : 0 < q) (hr : 0 < r) (hi : 0 < i) :
    0 < width H q r i := by
  have := scale_pos hq hr hi
  unfold width
  positivity

lemma scale_eq (hq : 0 < q) (hi : 0 < i) (r : ℝ) :
    i*scale q r i = r * Real.sqrt (q*i) := by
  have xi : (0:ℝ) < i := by exact_mod_cast hi
  have root : Real.sqrt (q*i) = i*Real.sqrt (q/i) := by
    calc
      _ = Real.sqrt ((i:ℝ)^2*(q/i)) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq xi.le]
  unfold scale
  rw [root]; ring

lemma width_mono (hh : 0 < H) (hq : 0 < q) (hr : 0 < r) (hi : 0 < i) (ij : i ≤ j) :
    width H q r j ≤ width H q r i := by
  unfold width
  apply div_le_div_of_nonneg_left hh.le (mul_pos (by exact_mod_cast hi) (scale_pos hq hr hi))
  rw [scale_eq hq hi,scale_eq hq (hi.trans_le ij)]
  gcongr

lemma ramp_mono {u v : ℝ} (hu : 0 < u) (h : u ≤ v) (a : ℕ) :
    ramp u a ≤ ramp v a := by
  unfold ramp
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hu h) _

lemma log_layer (hq : 0 < q) (_hl : 0 ≤ L)
    {z : ℝ} (hz : z ∈ Set.Ioc (0:ℝ) 1) (lo : q*z^2 ≤ i) :
    logs q L i ≤ L-2*Real.log z := by
  have zp := hz.1
  have pos : (0:ℝ) < i := lt_of_lt_of_le (by positivity) lo
  have v : q/i ≤ (1/z)^2 := by
    rw [div_pow,one_pow]
    exact (div_le_div_iff₀ pos (by positivity)).mpr (by simpa using lo)
  have u : Real.log (q/i) ≤ -(2*Real.log z) := by
    have p := Real.log_le_log (by positivity) v
    simpa only [Real.log_pow,Real.log_div (by norm_num : (1:ℝ) ≠ 0) zp.ne',
      Real.log_one, Nat.cast_ofNat, zero_sub,mul_neg] using p
  unfold logs
  linarith only [u]

lemma width_layer (hh : 0 < H) (hr : 0 < r) (hq : 0 < q)
    {z : ℝ} (hz : 0 < z) (lo : q*z^2 ≤ i) :
    width H q r i ≤ H/(r*q*z) := by
  have ip : (0:ℝ) < i := lt_of_lt_of_le (by positivity) lo
  have jp : 0 < i := by exact_mod_cast ip
  unfold width
  rw [scale_eq hq jp]
  apply div_le_div_of_nonneg_left hh.le (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply Real.le_sqrt_of_sq_le
  calc
    _ = q*(q*z^2) := by ring
    _ ≤ _ := by gcongr

end KanePacking.Centered
end
end

/- Source module TailCover -/
section
/-! Count a finite set in translated windows using one largest reference per window. -/
noncomputable section
namespace KanePacking.Centered
open Finset MeasureTheory Real

def bar (z b : ℝ) : ℝ → ℝ := (Set.Ioc (z-b) (z+b)).indicator (fun _ => 1)

lemma bar_int (z b : ℝ) : Integrable (bar z b) volume := by
  unfold bar
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; finiteness)

lemma bar_area (z : ℝ) {b : ℝ} (hb : 0 ≤ b) : (∫ c, bar z b c) = 2*b := by
  unfold bar
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le (by linarith : z-b ≤ z+b)]
  simp
  ring

lemma bar_count {ι : Type*} (T : Finset ι) (z b : ι → ℝ) (c : ℝ) :
    (∑ i ∈ T, bar (z i) (b i) c) =
      ((T.filter fun i => c ∈ Set.Ioc (z i-b i) (z i+b i)).card : ℝ) := by
  rw [show ((T.filter fun i => c ∈ Set.Ioc (z i-b i) (z i+b i)).card : ℝ) =
     ∑ _i ∈ T.filter (fun i => c ∈ Set.Ioc (z i-b i) (z i+b i)), (1:ℝ) by simp, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : c ∈ Set.Ioc (z i-b i) (z i+b i)
  · simp only [bar,Set.indicator_of_mem h,if_pos h]
  · simp only [bar,Set.indicator_of_notMem h,if_neg h]

variable {T D : Finset ℕ} {A z V : ℝ} {b : ℕ → ℝ}

lemma window_point (c : ℝ)
    (location : ∀ s ∈ T, |(s:ℝ)-z| ≤ V)
    (pair : ∀ s ∈ T, ∀ t ∈ T, s < t → (t:ℝ)-s ≤ 2*A →
      (t-s)/2 ∈ D ∧ (t:ℝ)-s = 2*↑((t-s)/2 : ℕ) ∧
      |((s:ℝ)+t)/2-z| + A-↑((t-s)/2 : ℕ) ≤ b ((t-s)/2)) :
    (∑ s ∈ T, bar (s:ℝ) A c) ≤ bar z (V+A) c + ∑ a ∈ D, bar z (b a) c := by
  classical
  let U := T.filter fun s : ℕ => c ∈ Set.Ioc ((s:ℝ)-A) (s+A)
  let W := D.filter fun a => c ∈ Set.Ioc (z-b a) (z+b a)
  rw [bar_count T (fun s => (s:ℝ)) (fun _ => A), bar_count D (fun _ => z) b]
  change (U.card:ℝ) ≤ bar z (V+A) c + (W.card:ℝ)
  rcases U.eq_empty_or_nonempty with e|he
  · rw [e,card_empty,Nat.cast_zero]
    have : 0 ≤ bar z (V+A) c := Set.indicator_nonneg (fun _ _ => by norm_num) c
    positivity
  let t := U.max' he
  have ht : t ∈ U := U.max'_mem he
  obtain ⟨htT,hct⟩ := mem_filter.mp ht
  have lt := (abs_le.mp (location t htT))
  have rc : c ∈ Set.Ioc (z-(V+A)) (z+(V+A)) :=
    ⟨by linarith only [hct.1,lt.1], by linarith only [hct.2,lt.2]⟩
  unfold bar
  rw [Set.indicator_of_mem rc]
  let f := fun s : ℕ => (t-s)/2
  have valid : ∀ s ∈ U.erase t, f s ∈ W ∧ (t:ℝ)-s = 2*(f s:ℝ) := by
    intro s hs
    obtain ⟨ne,mem⟩ := mem_erase.mp hs
    have st : s < t := lt_of_le_of_ne (U.le_max' s mem) ne
    obtain ⟨hsT,hcs⟩ := mem_filter.mp mem
    obtain ⟨hd,eq,hb⟩ := pair s hsT t htT st (by linarith only [hct.1,hcs.2])
    refine ⟨mem_filter.mpr ⟨hd,?_,?_⟩,eq⟩
    · dsimp only [f]
      linarith only [hct.1,hb,eq,neg_le_abs (((s:ℝ)+t)/2-z)]
    · dsimp only [f]
      linarith only [hcs.2,hb,eq,le_abs_self (((s:ℝ)+t)/2-z)]
  have size : (U.erase t).card ≤ W.card := by
    apply card_le_card_of_injOn f (fun s hs => (valid s hs).1)
    intro i hi j hj e
    have eq := (valid i hi).2
    rw [e] at eq
    exact_mod_cast (show (i:ℝ) = j by linarith only [eq,(valid j hj).2])
  exact_mod_cast (show U.card ≤ 1 + W.card by
    have := card_erase_add_one ht
    omega)

theorem window (ha : 0 ≤ A) (hv : 0 ≤ V) (hp : ∀ a ∈ D, 0 ≤ b a)
    (location : ∀ s ∈ T, |(s:ℝ)-z| ≤ V)
    (pair : ∀ s ∈ T, ∀ t ∈ T, s < t → (t:ℝ)-s ≤ 2*A →
      (t-s)/2 ∈ D ∧ (t:ℝ)-s = 2*↑((t-s)/2 : ℕ) ∧
      |((s:ℝ)+t)/2-z| + A-↑((t-s)/2 : ℕ) ≤ b ((t-s)/2)) :
    (T.card:ℝ)*A ≤ V+A+∑ a ∈ D, b a := by
  have f : ∀ s ∈ T, Integrable (bar (s:ℝ) A) volume := fun _ _ => bar_int _ _
  have g : ∀ a ∈ D, Integrable (bar z (b a)) volume := fun _ _ => bar_int _ _
  have le := integral_mono (integrable_finsetSum T f)
    ((bar_int z (V+A)).add (integrable_finsetSum D g)) (window_point · location pair)
  have eq : (∑ a ∈ D, ∫ c, bar z (b a) c) = 2*∑ a ∈ D, b a := by
    rw [mul_sum]
    exact sum_congr rfl fun a h => bar_area _ (hp _ h)
  dsimp at le
  rw [integral_finsetSum T f, integral_add (bar_int _ _) (integrable_finsetSum D g),
      integral_finsetSum D g,eq,bar_area _ (add_nonneg hv ha)] at le
  simp only [bar_area _ ha,sum_const,nsmul_eq_mul] at le
  linarith only [le]

end KanePacking.Centered
end
end

/- Source module TailFiber -/
section
/-! The total score can be obtained by adding the inequalities for each k. -/
noncomputable section
namespace KanePacking.Centered
open Finset Real

def cluster (S : Finset ℕ) (k : ℕ → ℕ) (j : ℕ) := S.filter fun s => k s = j

def labels (T : Finset (ℕ × ℕ)) (j : ℕ) := (T.filter fun i => i.2 = j).image Prod.fst

lemma label_mem {a j : ℕ} {T : Finset (ℕ × ℕ)} :
    a ∈ labels T j ↔ (a,j) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨h,e⟩ := mem_filter.mp hp
    change q = j at e
    exact e ▸ h
  · intro h
    exact mem_image.mpr ⟨(a,j),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma sum_rows {T : Finset (ℕ × ℕ)} {S : Finset ℕ} {k : ℕ → ℕ}
    {base : ℕ → ℝ} {weight : ℕ → ℕ → ℝ}
    (occ : ∀ a j, (a,j) ∈ T → j ∈ S.image k)
    (row : ∀ j ∈ S.image k, (∑ s ∈ cluster S k j, Real.log (s:ℝ)) ≤
      base j + ∑ a ∈ labels T j, weight a j) :
    (∑ s ∈ S, Real.log (s:ℝ)) ≤
      (∑ j ∈ S.image k, base j) + ∑ i ∈ T, weight i.1 i.2 := by
  have main := sum_le_sum row
  rw [sum_add_distrib] at main
  have each : ∀ j, (∑ a ∈ labels T j, weight a j) =
      ∑ i ∈ T.filter (fun i => i.2=j), weight i.1 i.2 := by
    intro j
    have inj : Set.InjOn Prod.fst (↑(T.filter fun i => i.2=j) : Set (ℕ × ℕ)) := by
      intro a h b g e
      exact Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)
    unfold labels
    rw [sum_image inj]
    exact sum_congr rfl fun i h => congrArg (weight i.1) (mem_filter.mp h).2.symm
  simp_rw [each] at main
  unfold cluster at main
  rw [sum_fiberwise_of_maps_to (g:=k) (fun i h => mem_image_of_mem _ h),
      sum_fiberwise_of_maps_to (g:=Prod.snd) (fun i h => occ _ _ h)] at main
  exact main

lemma upper_logs {x y H q B L G : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (hh : 0 < H) (hb : 0 < B)
    (lm : log H+log B ≤ L) (hq : q=Q H B (D x y H))
    (mg : log (M x y+H) ≤ G) {s : ℕ} (mem : s ∈ S) (sp : 0 < (s:ℝ)) :
    log (s:ℝ) ≤ min G (logs q L (k s)) := by
  have kp : 0 < (k s:ℝ) := by exact_mod_cast good.pos _ mem
  have top : (k s:ℝ)*s ≤ M x y+H := by
    linarith only [(abs_le.mp (good.gap mem)).2]
  have le := (Real.log_le_log (mul_pos kp sp) top)
  rw [Real.log_mul kp.ne' sp.ne'] at le
  have qEq : M x y + H = H*B*q := by
    rw [hq]
    unfold Q D
    field_simp
  have qp : 0 < q := pos_of_mul_pos_right (show 0 < H*B*q by
    rw [← qEq]; exact (mul_pos kp sp).trans_le top) (by positivity)
  have one : 1 ≤ (k s:ℝ) := by exact_mod_cast (show 1 ≤ k s from good.pos _ mem)
  refine le_min (by linarith only [Real.log_nonneg one,le,mg]) ?_
  rw [qEq,Real.log_mul (by positivity) qp.ne',Real.log_mul hh.ne' hb.ne'] at le
  unfold logs
  rw [Real.log_div qp.ne' kp.ne']
  linarith only [lm,le]

end KanePacking.Centered
end
end

/- Source module TailBlock -/
section
noncomputable section
namespace KanePacking.Centered
open Real Finset

def singleWeight (q L G : ℝ) (_a k : ℕ) := min G (logs q L k)
def splitWeight (H q r L : ℝ) (u : ℕ → ℕ → ℝ) (a k : ℕ) :=
    (scale q r k*u a k + saved H q r a k)*logs q L k
def fee0 (H q C E Z F L G : ℝ) (a k : ℕ) :=
    (2*(a:ℝ)*C+E*(Z-F*(a*k/H)))*singleWeight q L G a k
def feeS (H q C E Z F r L : ℝ) (a k : ℕ) :=
    ((2*(a:ℝ)*C+E*(Z-F/2))*scale q r k+
      (2*(a:ℝ)*C+E*Z)*saved H q r a k)*logs q L k

variable {T : Finset (ℕ × ℕ)} {u : ℕ → ℕ → ℝ} {C E Z F q H L G r : ℝ}

lemma width_count {K : Finset ℕ} {l e m : ℝ}
    (hl : 0 < l) (he : 0 ≤ e)
    (ok : ∀ k ∈ K, 0 < k ∧ |l*(k:ℝ)^2 - m| ≤ e*k) :
    (K.card:ℝ)*l ≤ l+e := by
  have le : (K.card:ℝ) ≤ e/l + 1 := by
    apply num_diam (by positivity)
    intro i hi j hj
    exact resonance_width hl he (by exact_mod_cast (ok i hi).1)
      (by exact_mod_cast (ok j hj).1) (ok i hi).2 (ok j hj).2
  have f : (K.card:ℝ)-1 ≤ e/l := by linarith only [le]
  linarith only [(le_div_iff₀ hl).mp f]

lemma block_single (w : Model C E Z F q) (b : Ledger T u C E Z F q)
    (hh : 0 < H) (hl : 0 ≤ L) (hg : 0 ≤ G)
    (fit : ∀ a k, (a,k) ∈ T → (a:ℝ)*k/H ≤ u a k)
    (a m : ℕ) (K : Finset ℕ) (t : ℕ) (ht : t ∈ K)
    (run : ∀ j ∈ K, t ≤ j ∧ (a,j) ∈ T ∧
      |2*(a:ℝ)*C*j^2-m| ≤ E*j*(Z-F*u a j)) :
    (∑ j ∈ K, singleWeight q L G a j)*(2*(a:ℝ)*C) ≤ fee0 H q C E Z F L G a t := by
  have mem := (run t ht).2.1
  have tp := b.kp _ _ mem
  have ap := b.ap _ _ mem
  have hc := w.hc
  have he := w.he
  have li : 0 < 2*(a:ℝ)*C := by positivity
  have tz : F*((a:ℝ)*t/H) ≤ Z :=
    (mul_le_of_le_one_right w.hf ((fit _ _ mem).trans (b.high _ _ mem))).trans w.hz
  have count : (K.card:ℝ)*(2*(a:ℝ)*C) ≤ 2*(a:ℝ)*C+E*(Z-F*(a*t/H)) := by
    refine width_count (m:=(m:ℝ)) li (mul_nonneg he (sub_nonneg.mpr tz)) ?_
    intro j hj
    obtain ⟨tj,hjT,f⟩ := run j hj
    have low : (a:ℝ)*t/H ≤ u a j :=
      le_trans (by gcongr : (a:ℝ)*t/H ≤ a*j/H) (fit _ _ hjT)
    refine ⟨b.kp _ _ hjT,f.trans ?_⟩
    rw [mul_right_comm E (Z-_) (j:ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left low w.hf) _) (by positivity)
  have low : 0 ≤ singleWeight q L G a t :=
    le_min hg (log_pos hl tp (b.kt _ _ mem))
  calc
    _ ≤ (∑ _j ∈ K, singleWeight q L G a t)*(2*(a:ℝ)*C) := by
      apply mul_le_mul_of_nonneg_right _ li.le
      apply sum_le_sum
      intro j hj
      exact min_le_min le_rfl (log_mono w.hq tp (run _ hj).1)
    _ = (K.card:ℝ)*(2*(a:ℝ)*C)*singleWeight q L G a t := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right count low

lemma block_split (w : Model C E Z F q) (b : Ledger T u C E Z F q)
    (hh : 0 < H) (hl : 0 ≤ L) (hr : 0 < r)
    (fit : ∀ a k, (a,k) ∈ T → (a:ℝ) ≤ width H q r k)
    (a m : ℕ) (K : Finset ℕ) (t : ℕ) (ht : t ∈ K)
    (run : ∀ j ∈ K, t ≤ j ∧ (a,j) ∈ T ∧
      |2*(a:ℝ)*C*j^2-m| ≤ E*j*(Z-F*u a j)) :
    (∑ j ∈ K, splitWeight H q r L u a j)*(2*(a:ℝ)*C) ≤ feeS H q C E Z F r L a t := by
  have mem := (run t ht).2.1
  have tp := b.kp _ _ mem
  have ap := b.ap _ _ mem
  have hc := w.hc
  have hq := w.hq
  have he := w.he
  have hz := w.hf.trans w.hz
  let l := 2*(a:ℝ)*C
  have li : 0 < l := by unfold l; positivity
  have count : (K.card:ℝ)*l ≤ l+E*Z := by
    refine width_count (m:=(m:ℝ)) li (by positivity) ?_
    intro j hj
    obtain ⟨_,hjT,f⟩ := run j hj
    refine ⟨b.kp _ _ hjT,f.trans ?_⟩
    rw [mul_right_comm E Z (j:ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg w.hf (b.low _ _ hjT))) (by positivity)
  have layer : (∑ j ∈ K, u a j)*l ≤ l+E*(Z-F/2) := by
    have bud := layers (T:=K) (u:=u a) (m:=(m:ℝ)) li he w.hf w.hz (by
      intro j hj
      obtain ⟨_,hjT,f⟩ := run j hj
      exact ⟨b.kp _ _ hjT,b.low _ _ hjT,b.high _ _ hjT,f⟩)
    have f : (∑ j ∈ K, u a j)-1 ≤ E*(Z-F/2)/l := by linarith only [bud]
    linarith only [(le_div_iff₀ li).mp f]
  have st := scale_pos hq hr tp
  have lt := log_pos hl tp (b.kt _ _ mem)
  have sa : 0 ≤ saved H q r a t :=
    sub_nonneg.mpr ((div_le_one (width_pos hh hq hr tp)).mpr (fit _ _ mem))
  calc
    _ ≤ (∑ j ∈ K, (scale q r t*u a j+saved H q r a t)*logs q L t)*l := by
      apply mul_le_mul_of_nonneg_right _ li.le
      apply sum_le_sum
      intro j hj
      obtain ⟨tj,hjT,_⟩ := run j hj
      have up := b.low _ _ hjT
      have jp := b.kp _ _ hjT
      refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (scale_mono hq hr tp tj) up)
        (ramp_mono (width_pos hh hq hr jp) (width_mono hh hq hr tp tj) a))
        (log_mono hq tp tj) (log_pos hl jp (b.kt _ _ hjT)) (by positivity)
    _ = (((∑ j ∈ K, u a j)*l)*scale q r t+
          ((K.card:ℝ)*l)*saved H q r a t)*logs q L t := by
      rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right layer st.le) (mul_le_mul_of_nonneg_right count sa)) lt

end KanePacking.Centered
end
end

/- Source module TailRow -/
section
noncomputable section
namespace KanePacking.Centered
open Finset Real

structure Frame (x y H q B L : ℝ) (S : Finset ℕ) (n k : ℕ → ℕ) : Prop where
  good : Good x y H S n k
  uniq : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ)
  hx : 0 < x
  hh : 0 < H
  hm : H < M x y
  hb : 1 < B
  hl : 0 ≤ L
  lm : log H+log B ≤ L
  hq : q=Q H B (D x y H)
  cut : ∀ s ∈ S, B*H < s

variable {x y H B L G r q : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    {T : Finset (ℕ × ℕ)} {u : ℕ → ℕ → ℝ} {j : ℕ}

lemma Frame.tall (b : Frame x y H q B L S n k) (s : ℕ) (h : s ∈ S) : H < s :=
  (le_mul_of_one_le_left b.hh.le b.hb.le).trans_lt (b.cut s h)

lemma Frame.topK (b : Frame x y H q B L S n k) (s : ℕ) (h : s ∈ S) : (k s:ℝ) ≤ q := by
  rw [b.hq]
  exact b.good.cut h (zero_lt_one.trans b.hb) b.hh (b.cut s h).le

lemma Frame.goodK (b : Frame x y H q B L S n k) (j : ℕ) (h : j ∈ S.image k) :
    0 < j ∧ (j:ℝ) ≤ q := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  exact ⟨b.good.pos _ hs,b.topK _ hs⟩

lemma Frame.loc (b : Frame x y H q B L S n k) (s : ℕ) (hs : s ∈ cluster S k j) :
    |(s:ℝ)-M x y/j| ≤ H/j := by
  obtain ⟨mem,rfl⟩ := mem_filter.mp hs
  have hp : 0 < (k s:ℝ) := by exact_mod_cast b.good.pos _ mem
  rw [show (s:ℝ)-M x y/k s = ((k s:ℝ)*s-M x y)/(k s) by field_simp,
      abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (b.good.gap mem) hp.le

lemma Frame.log_row (b : Frame x y H q B L S n k) (hg : log (M x y + H) ≤ G) (j : ℕ) :
    (∑ s ∈ cluster S k j, log (s:ℝ)) ≤
      ((cluster S k j).card:ℝ)*min G (logs q L j) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  obtain ⟨mem,rfl⟩ := mem_filter.mp hs
  exact upper_logs b.good b.hh (zero_lt_one.trans b.hb) b.lm b.hq hg mem (b.hh.trans (b.tall _ mem))

lemma Frame.card0 (b : Frame x y H q B L S n k)
    (tags : Tags S k H (M x y) (fun j : ℕ => H/j) T u)
    (hj : j ∈ S.image k) :
    (cluster S k j).card ≤ 1+(labels T j).card := by
  let V := cluster S k j
  have hv : V.Nonempty := by
    obtain ⟨s,hs,e⟩ := mem_image.mp hj
    exact ⟨s,mem_filter.mpr ⟨hs,e⟩⟩
  let t := V.max' hv
  have ht : t ∈ V := max'_mem V hv
  have tagIn : ∀ s ∈ V.erase t,
      (t-s)/2 ∈ labels T j ∧ (t:ℝ)-s=2*↑((t-s)/2 : ℕ) := by
    intro s hs
    obtain ⟨ne,h⟩ := mem_erase.mp hs
    have lt : s < t := lt_of_le_of_ne (V.le_max' s h) ne
    obtain ⟨sm,se⟩ := mem_filter.mp h
    obtain ⟨tm,te⟩ := mem_filter.mp ht
    have len : (t:ℝ)-s ≤ 2*(H/k s) := by
      rw [se]
      linarith only [(abs_le.mp (b.loc _ ht)).2,(abs_le.mp (b.loc _ h)).1]
    have ref := (tags.pair s sm t tm lt (se.trans te.symm) len).1
    rw [se] at ref
    exact ⟨label_mem.mpr ref,(odd_diff (b.good.odd _ sm) (b.good.odd _ tm) lt).2⟩
  have small : (V.erase t).card ≤ (labels T j).card := by
    apply card_le_card_of_injOn (fun s => (t-s)/2) (fun s h => (tagIn s h).1)
    intro i hi l hl e
    have eq := (tagIn i hi).2
    change (t-i)/2=(t-l)/2 at e
    rw [e] at eq
    exact_mod_cast (show (i:ℝ) = l by linarith only [eq,(tagIn l hl).2])
  change V.card ≤ _
  have := card_erase_add_one ht
  omega

lemma Frame.sum0 (b : Frame x y H q B L S n k)
    (tags : Tags S k H (M x y) (fun j : ℕ => H/j) T u)
    (hg : 0 ≤ G) (gm : log (M x y+H) ≤ G) :
    (∑ s ∈ S, log (s:ℝ)) ≤
      (∑ j ∈ S.image k, logs q L j) + ∑ i ∈ T, singleWeight q L G i.1 i.2 := by
  apply sum_rows tags.occur
  intro j hj
  have lp := log_pos b.hl (b.goodK j hj).1 (b.goodK j hj).2
  have m : ((cluster S k j).card:ℝ) ≤ 1+((labels T j).card:ℝ) := by
    exact_mod_cast b.card0 tags hj
  apply (b.log_row gm j).trans
  apply (mul_le_mul_of_nonneg_right m (le_min hg lp)).trans
  unfold singleWeight
  rw [sum_const,nsmul_eq_mul,add_mul,one_mul]
  exact add_le_add (min_le_right _ _) le_rfl

end KanePacking.Centered
end
end

/- Source module TailRowS -/
section
noncomputable section
namespace KanePacking.Centered
open Finset Real

variable {x y H B L r q : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    {T : Finset (ℕ × ℕ)} {u : ℕ → ℕ → ℝ} {j : ℕ}

lemma center_dist {s t m H j : ℝ} (hh : 0 < H) (hj : 0 < j) :
    |(s+t)/2-m/j| = H/j*mid H m s t j := by
  rw [show (s+t)/2-m/j = (j*(s+t)/2-m)/j by field_simp,abs_div,abs_of_pos hj]
  unfold mid
  field_simp

lemma Frame.cardS (b : Frame x y H q B L S n k)
    (hq : 0 < q) (hr : 0 < r) (tags : Tags S k H (M x y) (width H q r) T u)
    (up : ∀ a j, (a,j) ∈ T → 0 ≤ u a j)
    (hj : j ∈ S.image k) :
    ((cluster S k j).card:ℝ) ≤ scale q r j+1 +
      ∑ a ∈ labels T j, (scale q r j*u a j+saved H q r a j) := by
  have hh := b.hh
  have jp := (b.goodK j hj).1
  have kp : (0:ℝ) < j := by exact_mod_cast jp
  let A := width H q r j
  let V := H/j
  let z := M x y/j
  let g := fun a : ℕ => V*u a j+A-a
  have ap : 0 < A := width_pos hh hq hr jp
  have vp : 0 < V := by unfold V; positivity
  have sp := scale_pos hq hr jp
  have hA : scale q r j*A = V := by
    unfold A V width
    field_simp
  have gp : ∀ a ∈ labels T j, 0 ≤ g a := by
    intro a ha
    have u0 := up _ _ (label_mem.mp ha)
    exact sub_nonneg.mpr ((tags.small _ _ (label_mem.mp ha)).trans
      (le_add_of_nonneg_left (mul_nonneg vp.le u0)))
  have count : ((cluster S k j).card:ℝ)*A ≤ V+A+∑ a ∈ labels T j, g a := by
    refine window (z:=z) ap.le vp.le gp (fun _ h => b.loc _ h) ?_
    intro s hs t ht st ds
    obtain ⟨sm,se⟩ := mem_filter.mp hs
    obtain ⟨tm,te⟩ := mem_filter.mp ht
    have d := (odd_diff (b.good.odd _ sm) (b.good.odd _ tm) st).2
    have aux := tags.pair s sm t tm st (se.trans te.symm) (by rw [se]; exact ds)
    rw [se] at aux
    refine ⟨label_mem.mpr aux.1,d,?_⟩
    unfold g z
    rw [center_dist hh kp]
    exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left aux.2 vp.le) le_rfl) le_rfl
  apply le_of_mul_le_mul_right _ ap
  apply count.trans_eq
  rw [add_mul,add_mul,one_mul,hA,sum_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  unfold g saved ramp
  change V*u a j+A-a=(scale q r j*u a j+(1-(a:ℝ)/A))*A
  rw [← hA]
  field_simp
  ring

theorem Frame.sumS (b : Frame x y H q B L S n k)
    (hq : 0 < q) (hr : 0 < r) (tags : Tags S k H (M x y) (width H q r) T u)
    (up : ∀ a j, (a,j) ∈ T → 0 ≤ u a j) :
    (∑ s ∈ S, log (s:ℝ)) ≤
      (∑ j ∈ S.image k, atom q r L j) + ∑ i ∈ T, splitWeight H q r L u i.1 i.2 := by
  apply sum_rows tags.occur
  intro j hj
  have lp := log_pos b.hl (b.goodK j hj).1 (b.goodK j hj).2
  apply (b.log_row (le_refl _) j).trans
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  apply (mul_le_mul_of_nonneg_right (b.cardS hq hr tags up hj) lp).trans_eq
  rw [add_mul,sum_mul]
  rfl

end KanePacking.Centered
end
end

/- Source module PackBoard -/
section
noncomputable section
namespace KanePacking
open Finset Real

def opening (k : ℕ → ℕ) (J s : ℕ) : Finset ℤ := Ioc ((k s:ℤ)-J) (k s)

def board (S : Finset ℕ) (k : ℕ → ℕ) (J : ℕ) : Finset ℤ :=
  S.biUnion (opening k J)

def row (S : Finset ℕ) (k : ℕ → ℕ) (J : ℕ) (i : ℤ) : Finset ℕ :=
  S.filter (fun s => i ∈ opening k J s)

def edgeWin (S : Finset ℕ) (k : ℕ → ℕ) (J j a : ℕ) : Finset ℤ :=
  (board S k J).filter (fun i =>
    ∃ s ∈ row S k J i, ∃ t ∈ row S k J i, s < t ∧ (t-s)/2=a ∧ k s=k t+j)

def indices (S : Finset ℕ) (k : ℕ → ℕ) (J j : ℕ) : Finset ℕ :=
  (Icc 1 (S.sup id)).filter (fun a => (edgeWin S k J j a).Nonempty)

lemma mem_row {S : Finset ℕ} {k : ℕ → ℕ} {J s : ℕ} {i : ℤ} (hs : s ∈ row S k J i) :
    s ∈ S ∧ (k s:ℤ) - J < i ∧ i ≤ k s := by
  simpa only [row,mem_filter,opening,mem_Ioc] using hs

lemma mem_edge {S : Finset ℕ} {k : ℕ → ℕ} {J j a : ℕ} {i : ℤ}
    (hi : i ∈ edgeWin S k J j a) :
    ∃ s ∈ S, ∃ t ∈ S, s < t ∧ (t-s)/2 = a ∧ k s = k t + j ∧
      (k s:ℤ)-J+1 ≤ i ∧ i ≤ k t := by
  obtain ⟨_,s,hs,t,ht,lt,eq,e⟩ := mem_filter.mp hi
  exact ⟨s,(mem_row hs).1,t,(mem_row ht).1,lt,eq,e,(mem_row hs).2.1,(mem_row ht).2.2⟩

lemma board_size (S : Finset ℕ) (k : ℕ → ℕ) (J : ℕ) :
    J * S.card = ∑ i ∈ board S k J, (row S k J i).card := by
  calc
    _ = ∑ s ∈ S, (opening k J s).card := by
      simp [opening,Int.card_Ioc,mul_comm]
    _ = ∑ s ∈ S, ∑ i ∈ board S k J, if i ∈ opening k J s then 1 else 0 := by
      refine sum_congr rfl ?_
      intro s hs
      rw [← sum_filter]
      have e : (board S k J).filter (fun i => i ∈ opening k J s) = opening k J s := by
        ext i
        rw [mem_filter]
        exact ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨s,hs,h⟩,h⟩⟩
      simp [e]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i hi
      rw [← sum_filter]
      simp [row]

lemma board_diam {S : Finset ℕ} {k : ℕ → ℕ} {J : ℕ} {p q : ℝ}
    (hj : 1 ≤ J) (hpq : p ≤ q) (low : ∀ s ∈ S, p ≤ k s) (hi : ∀ s ∈ S, (k s:ℝ) ≤ q) :
    ((board S k J).card:ℝ) ≤ q-p+J := by
  have jr : (1:ℝ) ≤ J := by exact_mod_cast hj
  have d := int_diam (A:=board S k J) (L:=q-p+J-1) (by linarith)
  apply le_trans _ (show q-p+(J:ℝ)-1+1 ≤ q-p+J by linarith)
  apply d
  intro a ha b hb
  obtain ⟨s,hs,hsa⟩ := mem_biUnion.mp ha
  obtain ⟨t,ht,htb⟩ := mem_biUnion.mp hb
  have r : (a:ℝ) ≤ k s := by exact_mod_cast (mem_Ioc.mp hsa).2
  have l : (k t:ℝ)-J+1 ≤ b := by
    exact_mod_cast (show (k t:ℤ)-J+1 ≤ b from (mem_Ioc.mp htb).1)
  linarith only [l,r,hi s hs,low t ht]

lemma Good.order {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (large : ∀ s ∈ S, 2*H < s)
    {s t : ℕ} (hs : s ∈ S) (ht : t ∈ S) (lt : s < t) : k t ≤ k s := by
  by_contra! h
  have e : (k s:ℝ)+1 ≤ (k t:ℝ) := by exact_mod_cast (show k s+1 ≤ k t by omega)
  have a := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg t)
  have b := mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ t by exact_mod_cast lt.le)
    (Nat.cast_nonneg (k s))
  linarith only [a,b,large t ht,(abs_le.mp (good.gap ht)).2,(abs_le.mp (good.gap hs)).1]

end KanePacking
end
end

/- Source module PackGroup -/
section
namespace KanePacking
open Finset Real

lemma pack_window {T : Finset ℕ} {A : Finset (ℕ × ℕ)} {k : ℕ} {R : ℝ}
    (cover : ∀ s ∈ T, ∀ t ∈ T, s < t → (t:ℝ) - s ≤ R →
      ((t-s)/2,k) ∈ A)
    (odd : ∀ t ∈ T, Odd t)
    {m : ℕ} (hm : 0 < m)
    (width : ∀ s ∈ T, ∀ t ∈ T, (t:ℝ)-s ≤ (m:ℝ)*R) :
    T.card ≤ m * ((A.filter (fun p => p.2 = k)).card+1) := by
  induction m,hm using Nat.le_induction generalizing T with
  | base =>
    rcases T.eq_empty_or_nonempty with e|u
    · simp [e]
    let t := T.max' u
    have ht : t ∈ T := T.max'_mem u
    have a : (T.erase t).card ≤ (A.filter (fun p => p.2 = k)).card := by
      apply card_le_card_of_injOn (fun s => ((t-s)/2,k))
      · intro s hs
        obtain ⟨n,h⟩ := mem_erase.mp hs
        have b := width s h t ht
        simp only [Nat.cast_one,one_mul] at b
        exact mem_filter.mpr ⟨cover s h t ht (lt_of_le_of_ne (T.le_max' s h) n) b,rfl⟩
      · intro i hi j hj e
        have vi := (mem_erase.mp hi).2
        have vj := (mem_erase.mp hj).2
        have vi' : i ≤ t := T.le_max' i vi
        have vj' : j ≤ t := T.le_max' j vj
        obtain ⟨_,ii⟩ := odd i vi
        obtain ⟨_,jj⟩ := odd j vj
        have eq := congrArg Prod.fst e
        dsimp at eq
        omega
    have z := card_erase_add_one ht
    omega
  | succ m hm ih =>
    let U := T.filter (fun s : ℕ => ∀ t ∈ T, (t:ℝ)-s ≤ R)
    have up : U ⊆ T := filter_subset _ _
    have lp : T \ U ⊆ T := sdiff_subset
    have cut : ∀ i ∈ T \ U, ∃ j ∈ T, R < (j:ℝ)-i := by
      intro i hi
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨lp hi,h⟩)
    have low := ih (T:=T \ U) (fun i hi j hj => cover i (lp hi) j (lp hj))
      (fun i hi => odd i (lp hi)) (fun i hi j hj => by
        obtain ⟨b,hb,hgap⟩ := cut j hj
        have eq := width i (lp hi) b hb
        push_cast at eq
        linarith)
    have high : U.card ≤ (A.filter (fun p => p.2 = k)).card+1 := by
      rcases U.eq_empty_or_nonempty with e|u
      · simp [e]
      let t := U.max' u
      have ht : t ∈ U := U.max'_mem u
      have a : (U.erase t).card ≤ (A.filter (fun p => p.2 = k)).card := by
        apply card_le_card_of_injOn (fun s => ((t-s)/2,k))
        · intro s hs
          obtain ⟨n,h⟩ := mem_erase.mp hs
          have b := (mem_filter.mp h).2 t (up ht)
          exact mem_filter.mpr ⟨cover s (up h) t (up ht)
            (lt_of_le_of_ne (U.le_max' s h) n) b,rfl⟩
        · intro i hi j hj e
          have vi := (mem_erase.mp hi).2
          have vj := (mem_erase.mp hj).2
          have vi' : i ≤ t := U.le_max' i vi
          have vj' : j ≤ t := U.le_max' j vj
          obtain ⟨_,ii⟩ := odd i (up vi)
          obtain ⟨_,jj⟩ := odd j (up vj)
          have eq := congrArg Prod.fst e
          dsimp at eq
          omega
      have z := card_erase_add_one ht
      omega
    rw [Nat.succ_mul]
    exact (card_sdiff_add_card_eq_card up).symm.le.trans (Nat.add_le_add low high)

noncomputable section

def extras (S : Finset ℕ) (k : ℕ → ℕ) (q r H : ℝ) : Finset (ℕ × ℕ) :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ k p.1 = k p.2 ∧
    (↑((p.2-p.1)/2 : ℕ):ℝ) * k p.1 * (r * Real.sqrt (q / k p.1)) ≤ H)).image
    (fun p => ((p.2-p.1)/2, k p.1))

def err (x y H r : ℝ) : ℝ := 1.001 * (1 + 4.02*(C x y * H)/r)*H/M x y

lemma Good.extras_valid {x y H q r : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 0 < H) (hm : 1980 * H ≤ M x y) (hr : 0 < r)
    (big : ∀ s ∈ S, H < s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q) :
    Extra (extras S k q r H) q r H (C x y) (err x y H r) := by
  have aux : ∀ p ∈ extras S k q r H, 0 < p.1 ∧ 0 < p.2 ∧ (p.2:ℝ) ≤ q ∧
      (p.1:ℝ)*p.2*(r*Real.sqrt (q/p.2)) ≤ H ∧ resonant (2*(p.1:ℝ)*C x y)
        (err x y H r) p.2 := by
    intro p hp
    obtain ⟨⟨s,t⟩,st,rfl⟩ := mem_image.mp hp
    obtain ⟨st,lt,e,short⟩ := mem_filter.mp st
    obtain ⟨hs,ht⟩ := mem_product.mp st
    dsimp only at lt e short ⊢
    have kp := good.pos s hs
    have kr : (0:ℝ) < k s := by exact_mod_cast kp
    have a := odd_diff (good.odd s hs) (good.odd t ht) lt
    have b := good.nstrict unique hs ht lt (big t ht) e
    refine ⟨a.1,kp,cut s hs,short,n s-n t,Nat.sub_pos_of_lt b,?_⟩
    have le : 1 ≤ Real.sqrt (q/k s) :=
      Real.one_le_sqrt.mpr ((one_le_div kr).mpr (cut s hs))
    have z : (↑((t-s)/2 : ℕ):ℝ) * k s * r ≤ H := by
      apply le_trans _ short
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le le) (by positivity)
    rw [Nat.cast_sub b.le]
    have v := good.gap ht
    rw [← e] at v
    exact resonance_real (hh.trans (big s hs)) (hh.trans (big t ht))
      (by exact_mod_cast a.1) kr hx hh hm hr (good.gap hs) v
      (good.left s hs) (good.left t ht) a.2 z
  exact ⟨fun i h => (aux i h).1, fun i h => (aux i h).2.1,
    fun i h => (aux i h).2.2.1,fun i h => (aux i h).2.2.2.1,
    fun i h => (aux i h).2.2.2.2⟩

end
end KanePacking
end

/- Source module PackScale -/
section
namespace KanePacking
open Finset Real

lemma coord {x y H : ℝ} (hx : 0 < x) (hh : 0 < H) (m : 0 < M x y) :
    0 < D x y H ∧ 0 < Lam x y H ∧
    C x y * H = theta (D x y H) (Lam x y H) ∧ M x y = D x y H * H^2 ∧
    H/Lam x y H + 1/2 = (x+y)/(2*M x y) ∧
    (D x y H)*H = M x y / H := by
  have aux : y = x+M x y := by unfold M; ring
  unfold D Lam C theta
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · field_simp
  · field_simp
  · field_simp
    linear_combination -aux
  · field_simp

lemma err_one {x y H : ℝ} (hx : 0 < x) (hh : 0 < H) (m : 0 < M x y) :
    err x y H 1 = eta (D x y H) (Lam x y H) / (D x y H * H) := by
  obtain ⟨_,_,hc,_,_,hm⟩ := coord hx hh m
  unfold err eta
  rw [hc,hm,div_one]
  field_simp

lemma tail_cost {B d lam H R : ℝ}
    (hb : 0 < B) (hd : 0 < d) (hl : 0 < lam) (hh : 0 < H) (hr : 0 < R)
    (hm : 1980 ≤ d*H) :
    Q H B d ≤ 1.001*d*H/B ∧
    1.001 * (1 + 4.02*theta d lam/(R/d))/(d*H) * Q H B d ≤ c0 lam R/B ∧
    theta d lam / H * Q H B d ≤ (1.002 / lam)/B ∧
    theta d lam / (R/d) = 1/(lam*R) := by
  have qa : Q H B d ≤ 1.0009*d*H/B := by
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [hm]
  have p : 0 < theta d lam := by unfold theta; positivity
  have tr : theta d lam / (R/d) = 1/(lam*R) := by unfold theta; field_simp
  refine ⟨qa.trans (div_le_div_of_nonneg_right (by linarith only [hm]) hb.le),?_,?_,tr⟩
  · calc
      _ ≤ 1.001 * (1 + 4.02*theta d lam/(R/d))/(d*H) * (1.0009*d*H/B) :=
        mul_le_mul_of_nonneg_left qa (by positivity)
      _ = (1.001*1.0009*(1+4.02/(lam*R)))/B := by
        unfold theta
        field_simp
      _ ≤ _ := by
        unfold c0
        apply div_le_div_of_nonneg_right _ hb.le
        field_simp
        nlinarith [mul_pos hl hr]
  · calc
      _ ≤ theta d lam / H * (1.0009*d*H/B) := mul_le_mul_of_nonneg_left qa (by positivity)
      _ = (1.0009/lam)/B := by unfold theta; field_simp
      _ ≤ _ := by gcongr; norm_num

end KanePacking
end

/- Source module PackFilter -/
section
namespace KanePacking
open Finset Real

lemma slot_lower {m k p c E : ℝ} (hp : 0 < p) (hk : p ≤ k)
    (hc : 0 < c) (hm : 0 ≤ m) (ok : |c*k^2-m| ≤ E*k) : c*p^2-E*p ≤ m := by
  by_cases h : c*p ≤ E
  · linarith only [hm,mul_le_mul_of_nonneg_right h hp.le]
  · have lo : 0 ≤ c*k+c*p-E := by
      linarith only [h,mul_pos hc (hp.trans_le hk)]
    linarith only [(abs_le.mp ok).2,mul_nonneg lo (sub_nonneg.mpr hk)]

lemma slot_count {I : Finset ℤ} {J : ℕ} {p q u c E : ℝ}
    (hj : 1 ≤ J) (hp : 0 < p) (hu : p ≤ u) (hq : u ≤ q) (hc : 0 < c)
    (he : 0 ≤ E)
    (ok : ∀ i ∈ I, ∃ k : ℝ, ∃ m : ℕ, 0 < m ∧ p ≤ k ∧ k ≤ u ∧ k-J+1 ≤ i ∧
      (i:ℝ) ≤ k ∧ |c*k^2-m| ≤ E*k) :
    (I.card:ℝ) ≤ (c*(u^2-p^2)+E*(q+p)+1)*(E/c+J) := by
  have jr : (1:ℝ) ≤ J := by exact_mod_cast hj
  have qh : 0 < q := hp.trans_le (hu.trans hq)
  have sq : 0 ≤ u^2-p^2 := sub_nonneg.mpr (by gcongr)
  choose! k m hm kp ku ki ik ok' using ok
  have step : ((I.image m).card:ℝ) ≤ c*(u^2-p^2)+E*(q+p)+1 := by
    apply num_diam (by positivity)
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have kpos : 0 < k i := hp.trans_le (kp i hi)
    have hiu := ku i hi
    have r : c * (k i)^2 ≤ c*u^2 := by gcongr
    have s : E*k i ≤ E*q := mul_le_mul_of_nonneg_left (hiu.trans hq) he
    have t := slot_lower hp (kp j hj) hc (Nat.cast_nonneg _) (ok' j hj)
    linarith only [r,s,t,(abs_le.mp (ok' i hi)).1]
  apply le_trans _ (mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ E/c+J))
  apply card_fiber_bound
  intro z _
  rw [show E/c+J = E/c+J-1+1 by ring]
  apply int_diam (by linarith [div_nonneg he hc.le])
  intro i hi j hj
  obtain ⟨hi,ei⟩ := mem_filter.mp hi
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  have x := ok' i hi
  have y := ok' j hj
  rw [ei] at x
  rw [ej] at y
  have d := resonance_width hc he (hp.trans_le (kp i hi)) (hp.trans_le (kp j hj)) x y
  linarith only [d,ik i hi,ki j hj]

end KanePacking
end

/- Source module PackAnchor -/
section
namespace KanePacking
open Finset Real

lemma Good.zero_witness {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 0 < H) (hm : 1980 * H ≤ M x y)
    (big : ∀ s ∈ S, H < s)
    {P q : ℝ} (low : ∀ s ∈ S, P ≤ k s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q)
    {J a : ℕ} (ha : 0 < a) (i : ℤ) (hi : i ∈ edgeWin S k J 0 a) :
    ∃ t : ℝ, ∃ m : ℕ, 0 < m ∧ P ≤ t ∧ t ≤ min q (H/a) ∧ t-J+1 ≤ i ∧
      (i:ℝ) ≤ t ∧ |2*(a:ℝ)*C x y*t^2-m| ≤ err x y H 1*t := by
  obtain ⟨s,hs,t,ht,st,ae,e,le,ge⟩ := mem_edge hi
  rw [Nat.add_zero] at e
  have kr : (0:ℝ) < k s := by exact_mod_cast good.pos s hs
  have ar : (0:ℝ) < a := by exact_mod_cast ha
  have gap : (t:ℝ)-s = 2*a := by
    rw [(odd_diff (good.odd s hs) (good.odd t ht) st).2,ae]
  have v := good.gap ht
  rw [← e] at v ge
  have small : (a:ℝ) * k s ≤ H := by
    linarith only [congrArg (fun z : ℝ => z*(k s:ℝ)) gap,
      (abs_le.mp v).2,(abs_le.mp (good.gap hs)).1]
  have lt := good.nstrict unique hs ht st (big t ht) e
  refine ⟨k s,n s-n t,Nat.sub_pos_of_lt lt,low s hs, le_min (cut s hs) ?_,
    by exact_mod_cast le,by exact_mod_cast ge,?_⟩
  · exact (le_div_iff₀ ar).mpr (by rwa [mul_comm])
  rw [Nat.cast_sub lt.le]
  exact resonance_real (hh.trans (big s hs)) (hh.trans (big t ht)) ar kr hx hh hm
    (by norm_num : (0:ℝ) < 1) (good.gap hs) v (good.left s hs) (good.left t ht)
    gap (by simpa using small)

lemma Good.zero_bound {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 0 < H) (hm : 1980 * H ≤ M x y)
    (big : ∀ s ∈ S, H < s) {P q : ℝ} (hp : 0 < P)
    (low : ∀ s ∈ S, P ≤ k s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q)
    {J : ℕ} (hj : 1 ≤ J) (a : ℕ) (ha : a ∈ indices S k J 0) :
    let d := D x y H
    let lam := Lam x y H
    let E := eta d lam/(d*H)
    let c := theta d lam/H
    (0 < a ∧ (a:ℝ) ≤ H/P) ∧
    ((edgeWin S k J 0 a).card:ℝ) ≤
      (2*(a:ℝ)*c*((min q (H/a))^2-P^2)+E*(q+P)+1)*(E/(2*a*c)+J) := by
  obtain ⟨a0,i,hi⟩ := mem_filter.mp ha
  have ap : 0 < a := (mem_Icc.mp a0).1
  have ar : (0:ℝ) < a := by exact_mod_cast ap
  have witness := good.zero_witness (J:=J) unique hx hh hm big low cut ap
  obtain ⟨t,_,_,lo,hi',_⟩ := witness i hi
  have bound := lo.trans hi'
  have am : (a:ℝ) ≤ H/P :=
    (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans
      ((le_div_iff₀ ar).mp (bound.trans (min_le_right _ _))))
  have mp : 0 < M x y := by linarith
  have cp : 0 < C x y := by unfold C; positivity
  have ep : 0 ≤ err x y H 1 := by unfold err; positivity
  refine ⟨⟨ap,am⟩,?_⟩
  have co := (coord hx hh mp).2.2.1
  rw [← err_one hx hh mp,← co,mul_div_cancel_right₀ _ hh.ne']
  exact slot_count hj hp bound (min_le_left _ _) (by positivity) ep witness

end KanePacking
end

/- Source module PackSlide -/
section
namespace KanePacking
open Finset Real

lemma Good.row_card {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (large : ∀ s ∈ S, 2*H < s)
    {J : ℕ} (i : ℤ) :
    (row S k J i).card ≤ 1 +
      ∑ j ∈ range J, ∑ a ∈ Icc 1 (S.sup id), if i ∈ edgeWin S k J j a then 1 else 0 := by
  let T := row S k J i
  rcases T.eq_empty_or_nonempty with e|u
  · change T.card ≤ _
    rw [e,card_empty]
    exact Nat.zero_le _
  let t := T.max' u
  have ht : t ∈ T := T.max'_mem u
  let U := ((range J) ×ˢ (Icc 1 (S.sup id))).filter
    (fun p => i ∈ edgeWin S k J p.1 p.2)
  have cover : (T.erase t).card ≤ U.card := by
    apply card_le_card_of_injOn (fun s => (k s-k t,(t-s)/2))
    · intro s hs
      obtain ⟨ne,hs⟩ := mem_erase.mp hs
      have st : s < t := lt_of_le_of_ne (T.le_max' _ hs) ne
      obtain ⟨s0,s1,_⟩ := mem_row hs
      obtain ⟨t0,_,t1⟩ := mem_row ht
      have a := (odd_diff (good.odd s s0) (good.odd t t0) st).1
      have l := good.order large s0 t0 st
      have sup : t ≤ S.sup id := le_sup (f:=id) t0
      have j : k s-k t < J := by omega
      have b : i ∈ board S k J := mem_biUnion.mpr ⟨s,s0,(mem_filter.mp hs).2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr j,
        mem_Icc.mpr ⟨a,by dsimp; omega⟩⟩,mem_filter.mpr ⟨b,s,hs,t,ht,st,rfl,by dsimp; omega⟩⟩
    · intro s hs v hv e
      obtain ⟨_,hs⟩ := mem_erase.mp hs
      obtain ⟨_,hv⟩ := mem_erase.mp hv
      have a : s ≤ t := T.le_max' _ hs
      have b : v ≤ t := T.le_max' _ hv
      obtain ⟨_,o⟩ := good.odd s (mem_row hs).1
      obtain ⟨_,p⟩ := good.odd v (mem_row hv).1
      have z := congrArg Prod.snd e
      dsimp at z
      omega
  have eq : U.card =
      ∑ j ∈ range J, ∑ a ∈ Icc 1 (S.sup id), if i ∈ edgeWin S k J j a then 1 else 0 := by
    calc
      _ = ∑ _z ∈ U, (1:ℕ) := by simp
      _ = _ := by unfold U; rw [sum_filter,sum_product]
  have size := card_erase_add_one ht
  change T.card ≤ _
  omega

lemma Good.slide {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (large : ∀ s ∈ S, 2*H < s) (J : ℕ) :
    (J:ℝ)*S.card ≤ ((board S k J).card:ℝ) +
      ∑ j ∈ range J, ∑ a ∈ indices S k J j, ((edgeWin S k J j a).card:ℝ) := by
  suffices J*S.card ≤ (board S k J).card +
      ∑ j ∈ range J, ∑ a ∈ indices S k J j, (edgeWin S k J j a).card by
    exact_mod_cast this
  rw [board_size]
  apply le_trans (sum_le_sum (fun i _ => good.row_card (J:=J) large i))
  rw [sum_add_distrib,sum_comm]
  simp only [sum_const,smul_eq_mul,mul_one]
  apply Nat.add_le_add_left
  refine sum_le_sum ?_
  intro j _
  rw [sum_comm]
  unfold indices
  apply le_of_eq
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro a _
  rw [← sum_filter]
  have e : (board S k J).filter (fun i => i ∈ edgeWin S k J j a) = edgeWin S k J j a := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [e]
  rcases (edgeWin S k J j a).eq_empty_or_nonempty with z|z
  · simp [z]
  · simp [z]

end KanePacking
end

/- Source module QuotBudget -/
section
namespace KanePacking.QuotBounds

open Real Finset

/-- A discrete charge paid by the increment since the preceding
abscissa. The abscissae need not be consecutive. -/
lemma budget (f F : ℝ → ℝ) (Q : ℝ)
    (nz : ∀ y, 0 ≤ y → y ≤ Q → 0 ≤ F y)
    (mono : ∀ x y, 1 ≤ x → x ≤ y → y ≤ Q → F x ≤ F y)
    (first : ∀ y, 1 ≤ y → y ≤ Q → f y ≤ F y)
    (step : ∀ x y, 1 ≤ x → x+1 ≤ y → y ≤ Q → f y ≤ F y-F x)
    (I : Finset ℕ) {Z : ℝ} (z : 0 ≤ Z) (lim : Z ≤ Q)
    (box : ∀ i ∈ I, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ Z) :
    ∑ i ∈ I, f i ≤ F Z := by
  induction I using Finset.induction_on_max generalizing Z with
  | empty => rw [sum_empty]; exact nz _ z lim
  | insert i I lt ih =>
    have ne : i ∉ I := fun h => lt_irrefl _ (lt i h)
    rw [sum_insert ne]
    obtain ⟨pi,li⟩ := box i (mem_insert_self i I)
    have last := mono _ _ pi li lim
    rcases I.eq_empty_or_nonempty with e|e
    · rw [e,sum_empty,add_zero]
      exact (first _ pi (li.trans lim)).trans last
    let p := I.max' e
    have pI : p ∈ I := I.max'_mem e
    have small : ∀ j ∈ I, 1 ≤ (j:ℝ) ∧ (j:ℝ) ≤ p := fun j hj =>
      ⟨(box j (mem_insert_of_mem hj)).1,by exact_mod_cast (show j ≤ p from I.le_max' j hj)⟩
    have pj := (small p pI).1
    have gap : (p:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt (lt p pI))
    have prev := ih (Nat.cast_nonneg p) (by linarith only [gap,li,lim]) small
    linarith only [prev,last,step _ _ pj gap (li.trans lim)]

lemma log_step {x y : ℝ} (p : 0 < x) (le : x ≤ y) :
    (y-x)/y ≤ log y - log x ∧ x*(log y-log x) ≤ y-x := by
  have h := p.trans_le le
  have a := log_le_sub_one_of_pos (div_pos p h)
  have d := log_le_sub_one_of_pos (div_pos h p)
  rw [log_div p.ne' h.ne'] at a
  rw [log_div h.ne' p.ne'] at d
  constructor
  · rw [show (y-x)/y = 1-x/y by field_simp]
    linarith only [a]
  · rw [mul_comm,← le_div_iff₀ p,show (y-x)/x = y/x-1 by field_simp]
    exact d

lemma harmonic (I : Finset ℕ) {Q : ℝ} (pq : 0 ≤ Q)
    (box : ∀ i ∈ I, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ Q) :
    ∑ i ∈ I, 1/(i:ℝ) ≤ 1+max 0 (log Q) := by
  refine budget (fun x => 1/x) (fun x => 1+max 0 (log x)) Q ?_ ?_ ?_ ?_
    I pq le_rfl box
  · intro y _ _
    exact add_nonneg zero_le_one (le_max_left _ _)
  · intro x y p l _
    exact add_le_add le_rfl (max_le_max le_rfl (log_le_log (zero_lt_one.trans_le p) l))
  · intro y p _
    exact (one_div_le_one_div_of_le zero_lt_one p).trans
      (by rw [div_one]; exact le_add_of_nonneg_right (le_max_left _ _))
  · intro x y p g _
    have le : x ≤ y := by linarith only [g]
    have hy := p.trans le
    rw [max_eq_right (log_nonneg p), max_eq_right (log_nonneg hy)]
    have a := div_le_div_of_nonneg_right (show 1 ≤ y-x by linarith only [g])
      (zero_le_one.trans hy)
    linarith only [a,(log_step (zero_lt_one.trans_le p) le).1]

end KanePacking.QuotBounds
end

/- Source module WidthZeroData -/
section
namespace KanePacking.Zero

open Real Finset

/-! The two moment comparisons for equal quotient differences.
A discrete primitive avoids integrating sums with a moving cutoff. -/
noncomputable def radius (H q x : ℝ) := min q (H/x)
noncomputable def gap (H q P x : ℝ) := (radius H q x)^2-P^2
noncomputable def first (H q P x : ℝ) :=
  x*gap H q P x + 2*H*(q-radius H q x)
noncomputable def second (H q P x : ℝ) :=
  x^2*gap H q P x + 2*H^2*log (q/radius H q x)

variable {H q P x y : ℝ}

lemma radial (_h : 0 < H) (p : 0 < P) (u : P ≤ q) (z : 0 < x) (l : x ≤ H/P) :
    P ≤ radius H q x ∧ radius H q x ≤ q ∧ x * radius H q x ≤ H := by
  have r := (le_div_iff₀ p).mp l
  have a : P ≤ H/x := (le_div_iff₀ z).mpr (by linarith only [r])
  exact ⟨le_min u a,min_le_left _ _,by
    rw [mul_comm]
    exact (le_div_iff₀ z).mp (min_le_right q (H/x))⟩

lemma signs (h : 0 < H) (p : 0 < P) (u : P ≤ q) (z : 0 < x) (l : x ≤ H/P) :
    0 ≤ gap H q P x ∧ 0 ≤ 2*H*(q-radius H q x) ∧
      0 ≤ 2*H^2*log (q/radius H q x) := by
  obtain ⟨a,b,_⟩ := radial h p u z l
  have e := Real.log_nonneg ((one_le_div (p.trans_le a)).mpr b)
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ p.le a 2),
    mul_nonneg (by positivity) (sub_nonneg.mpr b),mul_nonneg (by positivity) e⟩

lemma positive (h : 0 < H) (p : 0 < P) (u : P ≤ q) (z : 0 ≤ x) (l : x ≤ H/P) :
    0 ≤ first H q P x ∧ 0 ≤ second H q P x := by
  rcases z.eq_or_lt with rfl|z
  · have qp := p.le.trans u
    simp only [first,second,radius,div_zero,min_eq_right qp,zero_mul,sub_zero,zero_add,
      log_zero,mul_zero,sq]
    exact ⟨mul_nonneg (by positivity) qp,le_rfl⟩
  obtain ⟨a,b,c⟩ := signs h p u z l
  exact ⟨add_nonneg (mul_nonneg z.le a) b,add_nonneg (mul_nonneg (sq_nonneg _) a) c⟩

lemma log_loss {a d : ℝ} (h : 0 < H) (p : 0 < d) (le : d ≤ a)
    (hx : 0 ≤ x) (m : x*a ≤ H) (mq : a ≤ q) :
    x^2*(a^2-d^2) ≤ 2*H^2*(log (q/d)-log (q/a)) := by
  have ap := p.trans_le le
  have qp := ap.trans_le mq
  rw [log_div qp.ne' p.ne',log_div qp.ne' ap.ne']
  have sum : x*(a+d) ≤ 2*H := by
    linarith only [mul_le_mul_of_nonneg_left le hx,m]
  have main : x^2*(a+d) ≤ 2*H^2/a := by
    apply (le_div_iff₀ ap).mpr
    have mm := mul_le_mul sum m (mul_nonneg hx ap.le) (show 0 ≤ 2*H by positivity)
    linarith only [mm]
  calc
    _ = x^2*(a+d)*(a-d) := by ring
    _ ≤ (2*H^2/a)*(a-d) := mul_le_mul_of_nonneg_right main (sub_nonneg.mpr le)
    _ = 2*H^2*((a-d)/a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith only [(QuotBounds.log_step p le).1]) (by positivity)

lemma steps (h : 0 < H) (p : 0 < P) (u : P ≤ q) (z : 0 < x) (le : x ≤ y)
    (l : y ≤ H/P) :
    (y-x)*gap H q P y ≤ first H q P y-first H q P x ∧
    (y^2-x^2)*gap H q P y ≤ second H q P y-second H q P x := by
  obtain ⟨a,b,m⟩ := radial h p u z (le.trans l)
  have py := (radial h p u (z.trans_le le) l).1
  have e : radius H q y ≤ radius H q x :=
    min_le_min le_rfl (div_le_div_of_nonneg_left h.le z le)
  constructor
  · have k : x*(radius H q x+radius H q y) ≤ 2*H := by
      linarith only [m,mul_le_mul_of_nonneg_left e z.le]
    have r := mul_le_mul_of_nonneg_right k (sub_nonneg.mpr e)
    unfold first gap
    linarith only [r]
  · have r := log_loss h (p.trans_le py) e z.le m b
    unfold second gap
    linarith only [r]

lemma endpoints (h : 0 < H) (p : 0 < P) (u : P ≤ q) :
    first H q P (H/P) = 2*H*(q-P) ∧ second H q P (H/P) = 2*H^2*log (q/P) := by
  have e : radius H q (H/P) = P := by
    unfold radius
    rw [show H/(H/P) = P by field_simp,min_eq_right u]
  simp [first,second,gap,e]

end KanePacking.Zero
end

/- Source module WidthZeroMoments -/
section
namespace KanePacking.Zero

open Real Finset

variable {H q P x y : ℝ}

lemma mono (h : 0 < H) (p : 0 < P) (u : P ≤ q) (z : 0 < x) (le : x ≤ y)
    (l : y ≤ H/P) :
    first H q P x ≤ first H q P y ∧ second H q P x ≤ second H q P y := by
  have g := (signs h p u (z.trans_le le) l).1
  obtain ⟨a,b⟩ := steps h p u z le l
  exact ⟨sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr le) g).trans a),
    sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ z.le le 2)) g).trans b)⟩

lemma sum_first (h : 0 < H) (p : 0 < P) (u : P ≤ q) (A : Finset ℕ)
    (box : ∀ a ∈ A, 1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ H/P) :
    ∑ a ∈ A, gap H q P a ≤ 2*H*(q-P) := by
  rw [← (endpoints h p u).1]
  refine QuotBounds.budget (gap H q P) (first H q P) (H/P)
    (fun _ a b => (positive h p u a b).1)
    (fun _ _ a b c => (mono h p u (zero_lt_one.trans_le a) b c).1)
    ?_ ?_ A (div_pos h p).le le_rfl box
  · intro y py l
    have e := signs h p u (zero_lt_one.trans_le py) l
    unfold first
    linarith only [e.2.1,mul_le_mul_of_nonneg_right py e.1]
  intro x y px g l
  have a := zero_lt_one.trans_le px
  have d : x ≤ y := by linarith only [g]
  have e := (signs h p u (a.trans_le d) l).1
  have r := mul_le_mul_of_nonneg_right (show 1 ≤ y-x by linarith only [g]) e
  linarith only [r,(steps h p u a d l).1]

lemma sum_weighted (h : 0 < H) (p : 0 < P) (u : P ≤ q) (A : Finset ℕ)
    (box : ∀ a ∈ A, 1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ H/P) :
    ∑ a ∈ A, (2*(a:ℝ)*gap H q P a) ≤ 2*H^2*log (q/P)+2*H*(q-P) := by
  rw [← (endpoints h p u).2,← (endpoints h p u).1]
  refine QuotBounds.budget (fun x => 2*x*gap H q P x)
    (fun x => second H q P x+first H q P x) (H/P) ?_ ?_ ?_ ?_
    A (div_pos h p).le le_rfl box
  · intro y z l
    have e := positive h p u z l
    exact add_nonneg e.2 e.1
  · intro x y px d l
    have e := mono h p u (zero_lt_one.trans_le px) d l
    exact add_le_add e.2 e.1
  · intro y py l
    have g := signs h p u (zero_lt_one.trans_le py) l
    unfold first second
    have v := mul_nonneg (mul_nonneg (zero_le_one.trans py) (sub_nonneg.mpr py)) g.1
    linarith only [g.2.1,g.2.2,v]
  intro x y px d l
  have xp := zero_lt_one.trans_le px
  have e : x ≤ y := by linarith only [d]
  have yp := xp.trans_le e
  have g := (signs h p u yp l).1
  have v := mul_nonneg (mul_nonneg (sub_nonneg.mpr d) (add_nonneg xp.le yp.le)) g
  obtain ⟨a,b⟩ := steps h p u xp e l
  linarith only [a,b,v]

end KanePacking.Zero
end

/- Source module WidthZeroSum -/
section
namespace KanePacking.Zero

open Real Finset

variable {H q P E C J : ℝ}

lemma sum_all (h : 0 < H) (p : 0 < P) (u : P ≤ q)
    (e : 0 ≤ E) (c : 0 < C) (j : 0 < J)
    (A : Finset ℕ) (box : ∀ a ∈ A, 1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ H/P) :
    (∑ a ∈ A, (2*(a:ℝ)*C*((min q (H/a))^2-P^2)+E*(q+P)+1)*(E/(2*a*C)+J)) ≤
      E*(2*H*(q-P))+C*J*(2*H^2*log (q/P)+2*H*(q-P))+
      (1+E*(q+P))*(E/(2*C)*(1+max 0 (log (H/P)))+J*(H/P)) := by
  have l := sum_first h p u A box
  have r := sum_weighted h p u A box
  have d := QuotBounds.harmonic A (div_pos h p).le box
  have ct : (A.card:ℝ) ≤ H/P := by
    have b := QuotBounds.budget (fun _ => 1) id (H/P) (fun _ z _ => z)
      (fun _ _ _ a _ => a) (fun _ a _ => a)
      (fun x y _ g _ => (show (1:ℝ) ≤ y-x by linarith only [g])) A (div_pos h p).le le_rfl box
    simpa using b
  have qp := p.trans_le u
  have ell : 0 ≤ 1+E*(q+P) := by positivity
  have bound := add_le_add (add_le_add (mul_le_mul_of_nonneg_left l e)
    (mul_le_mul_of_nonneg_left r (mul_nonneg c.le j.le)))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left d (show 0 ≤ E/(2*C) by positivity))
      (mul_le_mul_of_nonneg_left ct j.le)) ell)
  refine le_trans (le_of_eq ?_) bound
  rw [mul_comm J (A.card:ℝ),← nsmul_eq_mul,← sum_const]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro a ha
  have v := zero_lt_one.trans_le (box a ha).1
  unfold gap radius
  field_simp
  ring

lemma normalize (h : 0 < H) (j : 0 < J) (c : 0 < C)
    (q P E : ℝ) :
    (E*(2*H*(q-P))+C*J*(2*H^2*log (q/P)+2*H*(q-P))+
      (1+E*(q+P))*(E/(2*C)*(1+max 0 (log (H/P)))+J*(H/P)))/(J*H) =
    2*E*(q-P)/J+2*(C*H)*log (q/P)+2*C*(q-P)+
      (1+E*(q+P))/H*(E/(2*C*J)*(1+max 0 (log (H/P)))+H/P) := by
  field_simp
  ring

end KanePacking.Zero
end

/- Source module WidthZero -/
section
namespace KanePacking

open Finset Real

/-- The case of equal quotient differences in a strip. -/
theorem width_zero {B d lam H : ℝ} {J : ℕ} {aI : Finset ℕ}
    (hB : 8 ≤ B) (hd : 1/2 ≤ d) (hl : 0 < lam) (hH : 8500000 ≤ H) (hj : 1 ≤ J)
    (ha : ∀ a ∈ aI, 0 < a ∧ (a:ℝ) ≤ H / P0 H B d) :
    let q := Q H B d
    let P := P0 H B d
    let E := eta d lam/(d*H)
    let C := theta d lam/H
    (∑ a ∈ aI, (2*(a:ℝ)*C*((min q (H/a))^2-P^2)+E*(q+P)+1)*(E/(2*a*C)+J)) /
      ((J:ℝ)*H) ≤ bound10 H B d lam J := by
  have bp : 0 < B := by linarith only [hB]
  have dp : 0 < d := by linarith only [hd]
  have hp : 0 < H := by linarith only [hH]
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj)
  have dh : 1 < d*H := by linarith only [mul_le_mul hd hH (by norm_num) dp.le]
  have pp : 0 < P0 H B d := div_pos (sub_pos.mpr dh) (by positivity)
  have pq : P0 H B d ≤ Q H B d := by
    unfold P0 Q
    field_simp
    linarith only [dh]
  have cp : 0 < theta d lam/H := by unfold theta; positivity
  have ep : 0 ≤ eta d lam/(d*H) := by unfold eta theta; positivity
  have boxes : ∀ a ∈ aI, 1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ H/P0 H B d := by
    intro a h
    exact ⟨by exact_mod_cast (show 1 ≤ a from (ha a h).1),(ha a h).2⟩
  have s := Zero.sum_all hp pp pq ep cp jp aI boxes
  have e := Zero.normalize hp jp cp (Q H B d) (P0 H B d) (eta d lam/(d*H))
  rw [div_mul_cancel₀ _ hp.ne'] at e
  exact (div_le_div_of_nonneg_right s (mul_pos jp hp).le).trans e.le

end KanePacking
end

/- Source module PackTotal -/
section
namespace KanePacking
open Real Finset

lemma Good.flat_windows {x y H B : ℝ} {J : ℕ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 8500000 ≤ H) (hm : 1980*H ≤ M x y)
    (hd : 1/2 ≤ D x y H) (hb : 8 ≤ B)
    (big : ∀ s ∈ S, H < s)
    (low : ∀ s ∈ S, P0 H B (D x y H) ≤ k s)
    (cut : ∀ s ∈ S, (k s:ℝ) ≤ Q H B (D x y H))
    (hj : 1 ≤ J) (hp : 0 < P0 H B (D x y H)) :
    (∑ a ∈ indices S k J 0, ((edgeWin S k J 0 a).card:ℝ))/((J:ℝ)*H) ≤
      bound10 H B (D x y H) (Lam x y H) J := by
  have h : 0 < H := by linarith only [hh]
  have lam : 0 < Lam x y H :=
    (coord hx h (by linarith only [h,hm])).2.1
  have flat := good.zero_bound unique hx h hm big hp low cut hj
  exact (div_le_div_of_nonneg_right (sum_le_sum (fun a ha => (flat a ha).2))
    (by positivity)).trans (width_zero hb hd lam hh hj (fun a ha => (flat a ha).1))

lemma Good.total_windows {x y H : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (large : ∀ s ∈ S, 2*H < s)
    {J : ℕ} {P q z : ℝ} {F : ℕ → ℝ}
    (hh : 0 < H) (hj : 1 ≤ J) (pq : P ≤ q)
    (low : ∀ s ∈ S, P ≤ k s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q)
    (flat : (∑ a ∈ indices S k J 0, ((edgeWin S k J 0 a).card:ℝ))/((J:ℝ)*H) ≤ z)
    (jump : ∀ j ∈ Ico 1 J,
      (∑ a ∈ indices S k J j, ((edgeWin S k J j a).card:ℝ))/((J:ℝ)*H) ≤ F j) :
    (S.card:ℝ)/H ≤ (q-P+J)/(J*H) + z + ∑ j ∈ Ico 1 J, F j := by
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj)
  let f : ℕ → ℝ := fun j => ∑ a ∈ indices S k J j, ((edgeWin S k J j a).card:ℝ)
  have split : (∑ j ∈ range J, f j) = f 0 + ∑ j ∈ Ico 1 J, f j := by
    rw [← sum_range_add_sum_Ico f hj, sum_range_one]
  calc
    _ = (J*S.card:ℝ)/(J*H) := by field_simp
    _ ≤ (((board S k J).card:ℝ) + ∑ j ∈ range J, f j)/(J*H) :=
      div_le_div_of_nonneg_right (good.slide large J) (by positivity)
    _ = ((board S k J).card:ℝ)/(J*H) + f 0/(J*H) +
        ∑ j ∈ Ico 1 J, f j/(J*H) := by
      rw [split,← add_assoc,add_div,add_div,← Finset.sum_div]
    _ ≤ _ := add_le_add
      (add_le_add (div_le_div_of_nonneg_right (board_diam hj pq low cut)
        (by positivity)) flat) (sum_le_sum jump)

end KanePacking
end

/- Source module PackMean -/
section
namespace KanePacking
open Real Finset

lemma divide_gap {k s M H B : ℝ} (hh : 0 < H) (hb : 0 < B) (h : B*H ≤ s)
    (gap : |k*s-M| ≤ H) : |M/s-k| ≤ 1/B := by
  have hs : 0 < s := (mul_pos hb hh).trans_le h
  rw [show M/s-k = -(k*s-M)/s by field_simp; ring,abs_div,abs_neg,abs_of_pos hs]
  apply (div_le_div_iff₀ hs hb).mpr
  exact (mul_le_mul_of_nonneg_right gap hb.le).trans (by linarith only [h])

lemma paired_mean {u v g k B J j P : ℝ}
    (hb : 8 ≤ B) (hp : 2000 < P) (narrow : (J+2)^2 < 0.01 * P)
    (hj' : j ≤ J) (uv : v ≤ u) (pv : P ≤ v)
    (g0 : 0 ≤ g) (gm : g^2=u*v) (a : |u-(k+j)| ≤ 1/B) (b : |v-k| ≤ 1/B) :
    |g-(k+j/2)| ≤ 1/B+0.00125 ∧ (u+v)/2 ≤ 1.001*g := by
  have bp : 0 < B := by linarith
  have c : 1/B ≤ 1 := (div_le_one bp).mpr (by linarith)
  have vp : 0 < v := by linarith
  have dg : v ≤ g := by nlinarith only [uv,vp,g0,gm,mul_le_mul_of_nonneg_left uv vp.le]
  have pos : 2000 < g := hp.trans_le (pv.trans dg)
  have d : u-v ≤ J+2 := by linarith only [(abs_le.mp a).2,(abs_le.mp b).1,hj',c]
  have ds : (u-v)^2 < 0.01*P :=
    lt_of_le_of_lt (pow_le_pow_left₀ (sub_nonneg.mpr uv) d 2) narrow
  have lower : g ≤ (u+v)/2 := by nlinarith only [vp,uv,gm,g0,sq_nonneg (u-v)]
  have upper : (u+v)/2 ≤ g+0.00125 := by
    nlinarith only [gm,g0,ds,pv,dg,uv,vp]
  have e := abs_le.mp a
  have f := abs_le.mp b
  exact ⟨abs_le.mpr ⟨by linarith only [upper,e.1,f.1],
    by linarith only [lower,e.2,f.2]⟩,by linarith only [pos,upper]⟩

lemma paired_shrink {B X m j w : ℝ}
    (f : |(B-1/2)*X-m| ≤ w) (g : |(B+1/2)*X-(m+j)| ≤ w) :
    |B*X-(m+j/2)| ≤ w-|X-j|/2 := by
  obtain ⟨flo,fhi⟩ := abs_le.mp f
  obtain ⟨glo,ghi⟩ := abs_le.mp g
  rcases le_total j X with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    exact abs_le.mpr ⟨by linarith only [flo],by linarith only [ghi]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    exact abs_le.mpr ⟨by linarith only [glo],by linarith only [fhi]⟩

lemma paired_compare {s t M X x p q b H w : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hp : |p*s-x| ≤ H/2) (hq : |q*t-x| ≤ H/2)
    (hb : b*M = x) (scale : X = M/s-M/t)
    (hw : H/2*(1/s)+H/2*(1/t) ≤ w) :
    |b*X-(p-q)| ≤ w := by
  have e : b*X-(p-q) = (x/s-p)-(x/t-q) := by rw [scale,← hb]; ring
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add (approx_unit hs hp) (approx_unit ht hq)).trans hw)

end KanePacking
end

/- Source module PackRadial -/
section
namespace KanePacking
open Real Finset

lemma radial_window {B L d g X : ℝ} {j a : ℕ}
    (hb : 8 ≤ B) (lo : B ≤ g) (hi : g ≤ L) (hd : 0 < d) (hj : 1 ≤ j)
    (hz : |X-j| ≤ 2*1.001/g) (scale : X*g^2 = 2*(a:ℝ)*d) :
    A_j B j d ≤ a ∧ (a:ℝ) ≤ Z_j L j d := by
  have jr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp : (0:ℝ) < j := by linarith only [jr]
  have bp : 0 < B := by linarith only [hb]
  have gp := bp.trans_le lo
  have lp := gp.trans_le hi
  obtain ⟨u,v⟩ := abs_le.mp hz
  have a0 : -(2*1.001) ≤ (X-j)*g :=
    by rw [← neg_div] at u; exact (div_le_iff₀ gp).mp u
  have b0 := (le_div_iff₀ gp).mp v
  have l : B^2*j*x_j B j = j*B^2-2*1.001*B := by
    unfold x_j
    field_simp
  have r : L^2*j*y_j L j = j*L^2+2*1.001*L := by
    unfold y_j
    field_simp
  unfold A_j Z_j
  rw [l,r]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2*d)).mpr
    have zj : 0 ≤ (j:ℝ)*(g+B)-2*1.001 := by
      linarith only [lo,hb,le_mul_of_one_le_left (add_nonneg gp.le bp.le) jr]
    linarith only [scale,mul_le_mul_of_nonneg_right a0 gp.le,
      mul_nonneg (sub_nonneg.mpr lo) zj]
  · apply (le_div_iff₀ (by positivity : 0 < 2*d)).mpr
    have zj : 0 ≤ (j:ℝ)*(L+g)+2*1.001 := by positivity
    linarith only [scale,mul_le_mul_of_nonneg_right b0 gp.le,
      mul_nonneg (sub_nonneg.mpr hi) zj]

lemma radial_value {d H g : ℝ} {a : ℕ}
    (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2*g^2 = 2*(a:ℝ)*d ∧
      w a d*r = 1.001/g ∧ V a d H*r = d*H/g := by
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  refine ⟨Real.sqrt (2*a*d)/g,by positivity,?_,?_,?_⟩
  · rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  · have rp : 0 < Real.sqrt (2*a*d) := by positivity
    unfold w
    field_simp
  · unfold V
    rw [← mul_div_assoc, mul_assoc,← Real.sqrt_mul (by positivity),
      show d/(2*a)*(2*a*d) = d^2 by field_simp,Real.sqrt_sq hd.le,mul_comm H]

lemma radial_anchor {B L s t M H : ℝ}
    (hb : 0 < B) (hh : 0 < H)
    (lo : B*H ≤ s) (st : s ≤ t) (hi : t ≤ L*H) :
    ∃ g : ℝ, B ≤ g ∧ g ≤ L ∧ g^2*H^2=s*t ∧
      (M/H/g)^2 = M/s*(M/t) := by
  have sp : 0 < s := (mul_pos hb hh).trans_le lo
  have tp := sp.trans_le st
  have g1 : s ≤ Real.sqrt (s*t) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left st sp.le)
  have g2 : Real.sqrt (s*t) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨tp.le,by rw [sq]; exact mul_le_mul_of_nonneg_right st tp.le⟩
  refine ⟨Real.sqrt (s*t)/H,(le_div_iff₀ hh).mpr (lo.trans g1),
    (div_le_iff₀ hh).mpr (g2.trans hi),?_,?_⟩
  · rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  · rw [div_div_div_cancel_right₀ hh.ne',div_pow,Real.sq_sqrt (by positivity)]
    field_simp

lemma radial_diff {s t g d H M X a : ℝ}
    (sp : 0 < s) (tp : 0 < t)
    (scale : M = d*H^2) (origin : g^2*H^2 = s*t)
    (gap : t-s = 2*a) (x : X*g^2 = 2*a*d) :
    X = M/s-M/t := by
  apply mul_right_cancel₀ (show s*t ≠ 0 by positivity)
  calc
    X*(s*t) = X*g^2*H^2 := by rw [← origin]; ring
    _ = M*(t-s) := by rw [x,gap,scale]; ring
    _ = _ := by field_simp

end KanePacking
end

/- Source module PackPair -/
section
namespace KanePacking
open Real Finset

noncomputable def slotHigh (J j : ℕ) (B : ℝ) : ℝ := (J:ℝ)-1-(j:ℝ)/2+(1/B+0.00125)

noncomputable def slotLow (j : ℕ) (B : ℝ) : ℝ := (j:ℝ)/2-(1/B+0.00125)

lemma Good.pair_geometry {x y H B : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k)
    (hx : 0 < x) (hh : 0 < H) (hm : 0 < M x y)
    (hb : 8 ≤ B) (lo : ∀ s ∈ S, B*H < s) (hi : ∀ s ∈ S, (s:ℝ) ≤ 2*B*H)
    {J : ℕ} (hp : 2000 < P0 H B (D x y H))
    (narrow : ((J:ℝ)+2)^2 < 0.01 * P0 H B (D x y H))
    {j a : ℕ} (hj : 1 ≤ j) (hjJ : j < J) (ha : 0 < a)
    (i : ℤ) (hi' : i ∈ edgeWin S k J j a) :
    let d := D x y H
    let b := H/Lam x y H+1/2
    (A_j B j d ≤ a ∧ (a:ℝ) ≤ Z_j (2*B) j d) ∧
    ∃ (m : ℤ) (r : ℝ), 0 ≤ r ∧
      |b*r^2-((m:ℝ)+(j:ℝ)/2)| ≤ w a d*r-|r^2-(j:ℝ)|/2 ∧
      V a d H*r-slotHigh J j B ≤ (i:ℝ) ∧ (i:ℝ) ≤ V a d H*r-slotLow j B := by
  obtain ⟨s,hs,t,ht,st,ae,e,le,ge⟩ := mem_edge hi'
  have bp : 0 < B := by linarith
  have sp := (mul_pos bp hh).trans (lo s hs)
  have tp := (mul_pos bp hh).trans (lo t ht)
  have lt : (s:ℝ) ≤ t := by exact_mod_cast st.le
  have gap : (t:ℝ)-s = 2*a := by
    rw [(odd_diff (good.odd s hs) (good.odd t ht) st).2,ae]
  obtain ⟨hd,_,_,scale,bm,dm⟩ := coord hx hh hm
  obtain ⟨g,gl,gh,g0,gm⟩ :=
    radial_anchor (M:=M x y) bp hh (lo s hs).le lt (hi t ht)
  have gp := bp.trans_le gl
  obtain ⟨r,rp,rg,wr,vr⟩ := radial_value (H:=H) hd ha gp
  have rx := radial_diff sp tp scale g0 gap rg
  rw [dm] at vr
  have uv := div_le_div_of_nonneg_left hm.le sp lt
  have pv : P0 H B (D x y H) ≤ M x y/t := by
    unfold P0
    rw [dm]
    calc
      _ ≤ (M x y/H)/(2*B) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = M x y/(2*B*H) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hm.le tp (hi t ht)
  have e0 : (k s:ℝ) = (k t:ℝ)+j := by exact_mod_cast e
  have u0 := divide_gap hh bp (lo s hs).le (good.gap hs)
  rw [e0] at u0
  obtain ⟨win,avg⟩ := paired_mean hb hp narrow (by exact_mod_cast hjJ.le)
    uv pv (by positivity) gm u0 (divide_gap hh bp (lo t ht).le (good.gap ht))
  have hw : H/2*(1/(s:ℝ))+H/2*(1/(t:ℝ)) ≤ 1.001/g := by
    calc
      _ = H/M x y * ((M x y/s+M x y/t)/2) := by field_simp
      _ ≤ H/M x y * (1.001*(M x y/H/g)) :=
        mul_le_mul_of_nonneg_left avg (by positivity)
      _ = _ := by field_simp
  let b := H/Lam x y H+1/2
  have bl : (b-1/2)*M x y=x := by
    unfold b
    rw [bm]
    field_simp
    unfold M
    ring
  have bh : (b+1/2)*M x y=y := by
    unfold b
    rw [bm]
    field_simp
    unfold M
    ring
  have l1 := paired_compare sp tp (good.left s hs) (good.left t ht) bl rx hw
  have r1 := paired_compare sp tp (good.right s hs) (good.right t ht) bh rx hw
  rw [e0,show (n s:ℝ)+((k t:ℝ)+j)-(n t+k t) = (n s:ℝ)-n t+j by ring] at r1
  have box := paired_shrink l1 r1
  have hxi : |r^2-(j:ℝ)| ≤ 2*1.001/g := by
    rw [mul_div_assoc]
    linarith only [box,abs_nonneg (b*r^2-((n s:ℝ)-n t+(j:ℝ)/2))]
  refine ⟨radial_window hb gl gh hd hj hxi rg,(n s:ℤ)-n t,r,rp,?_,?_,?_⟩
  · push_cast
    rwa [wr]
  · rw [vr]
    have le' : (k s:ℝ)-J+1 ≤ i := by exact_mod_cast le
    unfold slotHigh
    linarith only [le',e0,(abs_le.mp win).2]
  · rw [vr]
    have ge' : (i:ℝ) ≤ k t := by exact_mod_cast ge
    unfold slotLow
    linarith only [ge',(abs_le.mp win).1]

end KanePacking
end

/- Source module WidthCore -/
section
/-! Finite estimate for lengths of sections of a quadratic strip. -/
namespace KanePacking.Width

noncomputable def tol (z w r : ℝ) : ℝ := w*r - |r^2-z^2|/2
noncomputable def lower (z w b r : ℝ) : ℝ := b*r^2 - tol z w r
noncomputable def upper (z w b r : ℝ) : ℝ := b*r^2 + tol z w r

structure Config (z w b s : ℝ) : Prop where
  hz : 1 ≤ z
  hw0 : 0 < w
  hw : w ≤ 18/100
  hb : 1 < b
  hs0 : 0 ≤ s
  hsq : s^2 = z^2 + w^2

structure Section (z w b s q t u : ℝ) : Prop where
  ht : s-w ≤ t
  htu : t ≤ u
  hu : u ≤ s+w
  rt : upper z w b t = q
  lu : lower z w b u = q

variable {z w b s q t u x y : ℝ}

lemma Config.root (c : Config z w b s) : 1 ≤ s := by
  nlinarith only [c.hz, c.hs0, c.hsq, sq_nonneg w]

lemma Config.start (c : Config z w b s) : 4/5 ≤ s-w := by
  linarith only [c.root,c.hw]

lemma Config.ends (c : Config z w b s) : tol z w (s-w) = 0 ∧ tol z w (s+w) = 0 := by
  have hp : 0 < 2*w := by linarith only [c.hw0]
  have ha : (s-w)^2-z^2 = -(2*w*(s-w)) := by linarith only [c.hsq]
  have hd : (s+w)^2-z^2 = 2*w*(s+w) := by linarith only [c.hsq]
  have hs : 0 ≤ s-w := by linarith only [c.start]
  have ht : 0 ≤ s+w := by linarith only [c.root,c.hw0]
  unfold tol
  rw [ha,hd,abs_neg,abs_of_nonneg (mul_nonneg hp.le hs),abs_of_nonneg (mul_nonneg hp.le ht)]
  constructor <;> ring

lemma Config.inside (c : Config z w b s) (hx : 0 ≤ x) (h : 0 ≤ tol z w x) :
    s-w ≤ x ∧ x ≤ s+w := by
  unfold tol at h
  constructor
  · by_contra! bad
    have f := mul_pos (show 0 < s-(x+w) by linarith only [bad])
      (show 0 < s+(x+w) by linarith only [hx,c.hw0,c.root])
    linarith only [f,h,c.hsq,neg_le_abs (x^2-z^2)]
  · by_contra! bad
    have f := mul_pos (show 0 < x-w-s by linarith only [bad])
      (show 0 < x-w+s by linarith only [bad,c.root])
    linarith only [f,h,c.hsq,le_abs_self (x^2-z^2)]

lemma Config.increase (c : Config z w b s) (hx : s-w ≤ x) (hy : x < y) :
    lower z w b x < lower z w b y ∧ upper z w b x < upper z w b y := by
  have d : 0 < y-x := sub_pos.mpr hy
  have v := mul_pos d (show 0 < y+x-1 by linarith only [hx,hy,c.start])
  have e : 0 < y^2-x^2 := by linarith only [v,d]
  have f := mul_pos (sub_pos.mpr c.hb) e
  have g := mul_lt_mul_of_pos_right (show w < 1/2 by linarith only [c.hw]) d
  have k := mul_pos c.hw0 d
  have a := abs_sub_le (x^2) (y^2) (z^2)
  have a' := abs_sub_le (y^2) (x^2) (z^2)
  rw [abs_sub_comm (x^2) (y^2),abs_of_pos e] at a
  rw [abs_of_pos e] at a'
  unfold lower upper tol
  constructor <;> linarith only [a,a',f,v,g,k,d]

lemma Config.monotone (c : Config z w b s) (hx : s-w ≤ x) (hy : x ≤ y) :
    lower z w b x ≤ lower z w b y ∧ upper z w b x ≤ upper z w b y := by
  rcases hy.eq_or_lt with rfl|h
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨(c.increase hx h).1.le,(c.increase hx h).2.le⟩

lemma Config.extend (c : Config z w b s) (hx : 0 ≤ x) (hxy : x ≤ y)
    (px : |b*x^2-q| ≤ tol z w x) (py : |b*y^2-q| ≤ tol z w y) :
    ∃ t u, Section z w b s q t u ∧ t ≤ x ∧ y ≤ u := by
  have h0 := c.inside hx ((abs_nonneg _).trans px)
  have h1 := c.inside (hx.trans hxy) ((abs_nonneg _).trans py)
  have e := c.ends
  have u0 : q ≤ upper z w b x := by
    unfold upper
    linarith only [(abs_le.mp px).1]
  have u1 : upper z w b (s-w) ≤ q := by
    have h := (c.monotone le_rfl h0.1).1
    unfold lower at h
    unfold upper
    rw [e.1] at h ⊢
    linarith only [h,(abs_le.mp px).2]
  have v0 : lower z w b y ≤ q := by
    unfold lower
    linarith only [(abs_le.mp py).2]
  have v1 : q ≤ lower z w b (s+w) := by
    have h := (c.monotone h1.1 h1.2).2
    unfold upper at h
    unfold lower
    rw [e.2] at h ⊢
    linarith only [h,(abs_le.mp py).1]
  have hc : Continuous (upper z w b) := by unfold upper tol; fun_prop
  have hd : Continuous (lower z w b) := by unfold lower tol; fun_prop
  obtain ⟨t,ht,rt⟩ := intermediate_value_Icc h0.1 hc.continuousOn (show q ∈
    Set.Icc (upper z w b (s-w)) (upper z w b x) from ⟨u1,u0⟩)
  obtain ⟨u,hu,lu⟩ := intermediate_value_Icc h1.2 hd.continuousOn (show q ∈
    Set.Icc (lower z w b y) (lower z w b (s+w)) from ⟨v0,v1⟩)
  exact ⟨t,u,⟨ht.1,ht.2.trans (hxy.trans hu.1),hu.2,rt,lu⟩,ht.2,hu.1⟩

lemma Config.startSection (c : Config z w b s) :
    Section z w b s (b*(s-w)^2) (s-w) (s-w) :=
  ⟨le_rfl, le_rfl, by linarith only [c.hw0], by simp [upper,c.ends.1], by simp [lower,c.ends.1]⟩

lemma Config.endSection (c : Config z w b s) :
    Section z w b s (b*(s+w)^2) (s+w) (s+w) :=
  ⟨by linarith only [c.hw0], le_rfl, le_rfl, by simp [upper,c.ends.2], by simp [lower,c.ends.2]⟩

lemma Section.ordered {q' t' u' : ℝ} (v : Section z w b s q t u)
    (v' : Section z w b s q' t' u') (c : Config z w b s) (le : q ≤ q') :
    t ≤ t' ∧ u ≤ u' := by
  constructor
  · by_contra! bad
    have d := (c.increase v'.ht bad).2
    rw [v'.rt,v.rt] at d
    exact le.not_gt d
  · by_contra! bad
    have d := (c.increase (v'.ht.trans v'.htu) bad).1
    rw [v'.lu,v.lu] at d
    exact le.not_gt d

lemma Section.range (v : Section z w b s q t u) (c : Config z w b s) :
    b*(s-w)^2 ≤ q ∧ q ≤ b*(s+w)^2 := by
  have h := (c.monotone le_rfl v.ht).2
  have h' := (c.monotone (v.ht.trans v.htu) v.hu).1
  rw [v.rt,c.startSection.rt] at h
  rw [v.lu,c.endSection.lu] at h'
  exact ⟨h,h'⟩

lemma Section.cap (v : Section z w b s q t u) (c : Config z w b s) :
    u-t ≤ w/(b+1/2) := by
  have h := v.rt.trans v.lu.symm
  unfold upper lower tol at h
  apply (le_div_iff₀ (show 0 < b+1/2 by linarith only [c.hb])).mpr
  apply le_of_mul_le_mul_right _ (show 0 < u+t by linarith only [v.ht,v.htu,c.start])
  linarith only [h,le_abs_self (u^2-z^2),neg_le_abs (t^2-z^2)]

end KanePacking.Width
end

/- Source module WidthSlope -/
section
namespace KanePacking.Width

variable {z w b s x y h v : ℝ}

lemma sqDiffLo {x z : ℝ} (hx : 0 ≤ x) (h : x ≤ z) :
    |x^2-z^2| = -(x^2-z^2) :=
  abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h 2))

lemma sqDiffHi {x z : ℝ} (hz : 0 ≤ z) (h : z ≤ x) :
    |x^2-z^2| = x^2-z^2 :=
  abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hz h 2))

/-- Superlevel intervals of the widths follow from quadratic expressions
on the left, middle and right portions of the radial coordinate. -/
lemma Config.bridge (c : Config z w b s) (h0 : 0 ≤ h) (h1 : h ≤ w/(b+1/2))
    (hx : s-w ≤ x) (hxv : x ≤ v) (hvy : v ≤ y)
    (hL : lower z w b (x+h) ≤ upper z w b x)
    (hR : lower z w b (y+h) ≤ upper z w b y) :
    lower z w b (v+h) ≤ upper z w b v := by
  have hpay := (le_div_iff₀ (show 0 < b+1/2 by linarith only [c.hb])).mp h1
  have hp : 0 ≤ w-b*h := by linarith only [hpay,h0]
  have hxp : 0 ≤ x := by linarith only [c.start,hx]
  have hv := hxp.trans hxv
  have hz : 0 ≤ z := by linarith only [c.hz]
  unfold lower upper tol at hL hR ⊢
  by_cases a : v+h ≤ z
  · have vz : v ≤ z := by linarith only [a,h0]
    have xx : x+h ≤ v+h := by linarith only [hxv]
    rw [sqDiffLo hxp (hxv.trans vz), sqDiffLo (add_nonneg hxp h0) (xx.trans a)] at hL
    rw [sqDiffLo hv vz,sqDiffLo (add_nonneg hv h0) a]
    have p := pow_le_pow_left₀ hxp hxv 2
    have u := pow_le_pow_left₀ (add_nonneg hxp h0) xx 2
    linarith only [hL,p,u,mul_nonneg hp (sub_nonneg.mpr hxv)]
  by_cases d : z ≤ v
  · have yz := d.trans hvy
    rw [sqDiffHi hz yz,sqDiffHi hz (show z ≤ y+h by linarith only [yz,h0])] at hR
    rw [sqDiffHi hz d,sqDiffHi hz (show z ≤ v+h by linarith only [d,h0])]
    have hpb : 0 < b := by linarith only [c.hb]
    have f := mul_nonneg (sub_nonneg.mpr hvy)
      (show 0 ≤ y+v+h-2*(w-b*h) by
        linarith only [hvy,d,c.hz,c.hw,h0,mul_nonneg hpb.le h0])
    linarith only [hR,f]
  rw [sqDiffLo hv (le_of_not_ge d),sqDiffHi hz (le_of_not_ge a)]
  linarith only [mul_nonneg (sub_nonneg.mpr hpay)
    (show 0 ≤ 2*v+h by linarith only [hv,h0])]

variable {q t u : ℝ}

lemma Section.sameSide (c : Config z w b s) (a : Section z w b s q t u)
    (h0 : 0 ≤ h) (h1 : h ≤ u-t) : lower z w b (t+h) ≤ upper z w b t := by
  have f := (c.monotone (show s-w ≤ t+h by linarith only [a.ht,h0])
    (show t+h ≤ u by linarith only [h1])).1
  rw [a.rt,←a.lu]
  exact f

lemma Section.above (c : Config z w b s) (a : Section z w b s q t u)
    (e : lower z w b (t+h) ≤ upper z w b t) : h ≤ u-t := by
  by_contra! bad
  have d := (c.increase (a.ht.trans a.htu) (show u < t+h by linarith only [bad])).1
  rw [a.lu] at d
  rw [a.rt] at e
  exact d.not_ge e

lemma Section.unimodal {q₁ t₁ u₁ q₃ t₃ u₃ : ℝ} (c : Config z w b s)
    (a : Section z w b s q₁ t₁ u₁) (d : Section z w b s q t u)
    (e : Section z w b s q₃ t₃ u₃) (ad : q₁ ≤ q) (de : q ≤ q₃) :
    min (u₁-t₁) (u₃-t₃) ≤ u-t := by
  let h := min (u₁-t₁) (u₃-t₃)
  have h0 : 0 ≤ h := le_min (sub_nonneg.mpr a.htu) (sub_nonneg.mpr e.htu)
  have l : h ≤ u₁-t₁ := min_le_left _ _
  have r : h ≤ u₃-t₃ := min_le_right _ _
  exact d.above c (c.bridge h0 (l.trans (a.cap c)) a.ht
    (a.ordered d c ad).1 (d.ordered e c de).1 (a.sameSide c h0 l) (e.sameSide c h0 r))

end KanePacking.Width
end

/- Source module WidthCubic -/
section
namespace KanePacking.Width

noncomputable def cusp (z r : ℝ) : ℝ := (r-z)^2*(r+2*z)/3
noncomputable def mass (z w r : ℝ) : ℝ :=
  w*r^2/2 - (if r ≤ z then -cusp z r else cusp z r)/2
noncomputable def L (z w b r : ℝ) : ℝ := b*r^3/3 - mass z w r
noncomputable def R (z w b r : ℝ) : ℝ := b*r^3/3 + mass z w r

/-- A cubic substitution identity on either side of a fixed point. -/
def Cubic (z : ℝ) (f F : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → (y ≤ z ∨ z ≤ x) →
    F y - F x = (y-x) * (f x + 4*f ((x+y)/2) + f y) / 6

variable {z w b s x y q t u h : ℝ}

lemma mass_lo (w : ℝ) (hx : x ≤ z) : mass z w x = w*x^2/2 + cusp z x/2 := by
  unfold mass
  rw [if_pos hx]
  ring

lemma mass_hi (w : ℝ) (hx : z ≤ x) : mass z w x = w*x^2/2 - cusp z x/2 := by
  rcases hx.eq_or_lt with rfl|e
  · simp [mass,cusp]
  · simp [mass,not_le.mpr e]

lemma cubic_tol (w : ℝ) (hz : 0 ≤ z) : Cubic z (tol z w) (mass z w) := by
  intro x y hx hy side
  have hm : 0 ≤ (x+y)/2 := by linarith only [hx,hy]
  unfold tol
  rcases side with a|a
  · have d : (x+y)/2 ≤ z := by linarith only [hy,a]
    rw [mass_lo w a,mass_lo w (hy.trans a),sqDiffLo hx (hy.trans a),
      sqDiffLo hm d,sqDiffLo (hx.trans hy) a]
    unfold cusp
    ring
  · have d : z ≤ (x+y)/2 := by linarith only [hy,a]
    rw [mass_hi w a,mass_hi w (a.trans hy),sqDiffHi hz a,sqDiffHi hz d,
      sqDiffHi hz (a.trans hy)]
    unfold cusp
    ring

lemma cubic_lower (w b : ℝ) (hz : 0 ≤ z) : Cubic z (lower z w b) (L z w b) := by
  intro x y hx hy side
  unfold lower L
  linarith only [cubic_tol w hz x y hx hy side]

lemma cubic_upper (w b : ℝ) (hz : 0 ≤ z) : Cubic z (upper z w b) (R z w b) := by
  intro x y hx hy side
  unfold upper R
  linarith only [cubic_tol w hz x y hx hy side]

lemma split_at {F : ℝ → ℝ} (z : ℝ) (hxy : x ≤ y)
    (step : ∀ a b, x ≤ a → a ≤ b → b ≤ y → (b ≤ z ∨ z ≤ a) → F a ≤ F b) :
    F x ≤ F y := by
  rcases le_total y z with h|h
  · exact step x y le_rfl hxy le_rfl (.inl h)
  rcases le_total z x with f|f
  · exact step x y le_rfl hxy le_rfl (.inr f)
  exact (step x z le_rfl f h (.inl le_rfl)).trans (step z y f h le_rfl (.inr le_rfl))

lemma Cubic.maximal {f F : ℝ → ℝ} (c : Cubic z f F)
    (mono : ∀ {a b : ℝ}, s-w ≤ a → a ≤ b → f a ≤ f b)
    (hs : 0 ≤ s-w) (hx : s-w ≤ x) (ht : s-w ≤ t) (e : f t = q) :
    q*x-F x ≤ q*t-F t := by
  rcases le_total x t with h|h
  · refine split_at (F:=fun r => q*r-F r) z h ?_
    intro a b xa ab bt side
    have ha := hx.trans xa
    have am : a ≤ (a+b)/2 := by linarith only [ab]
    have mb : (a+b)/2 ≤ b := by linarith only [ab]
    have ub := (mono (ha.trans ab) bt).trans e.le
    have um := (mono (ha.trans am) mb).trans ub
    have ua := (mono ha ab).trans ub
    have bound := mul_le_mul_of_nonneg_left
      (show f a+4*f ((a+b)/2)+f b ≤ 6*q by linarith only [ua,um,ub]) (sub_nonneg.mpr ab)
    linarith only [bound,c a b (hs.trans ha) ab side]
  · suffices d : F t-q*t ≤ F x-q*x by linarith only [d]
    refine split_at (F:=fun r => F r-q*r) z h ?_
    intro a b ta ab _ side
    have ha := ht.trans ta
    have am : a ≤ (a+b)/2 := by linarith only [ab]
    have la := e.ge.trans (mono ht ta)
    have lm := la.trans (mono ha am)
    have lb := la.trans (mono ha ab)
    have bound := mul_le_mul_of_nonneg_left
      (show 6*q ≤ f a+4*f ((a+b)/2)+f b by linarith only [la,lm,lb]) (sub_nonneg.mpr ab)
    linarith only [bound,c a b (hs.trans ha) ab side]

lemma compare_mass (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : x ≤ y) (hh : 0 ≤ h)
    (ineq : ∀ r, x ≤ r → r ≤ y → lower z w b (r+h) ≤ upper z w b r) :
    R z w b x - L z w b (x+h) ≤ R z w b y - L z w b (y+h) := by
  let F := fun r => R z w b r - L z w b (r+h)
  refine split_at (F:=F) z hy ?_
  intro i j xi ij jy e
  refine split_at (F:=F) (z-h) ij ?_
  intro a d ia ad dj f
  have xa := xi.trans ia
  have dy := dj.trans jy
  have h1 : d ≤ z ∨ z ≤ a := e.imp (dj.trans ·) (·.trans ia)
  have h2 : d+h ≤ z ∨ z ≤ a+h := by
    rcases f with g|g
    · exact .inl (by linarith only [g])
    · exact .inr (by linarith only [g])
  have h3 := cubic_lower w b hz (a+h) (d+h) (add_nonneg (hx.trans xa) hh)
    (show a+h ≤ d+h by linarith only [ad]) h2
  rw [show (a+h+(d+h))/2 = (a+d)/2+h by ring] at h3
  have h4 := cubic_upper w b hz a d (hx.trans xa) ad h1
  have h5 := ineq ((a+d)/2) (by linarith only [xa,ad]) (by linarith only [ad,dy])
  have wgt := mul_le_mul_of_nonneg_left (show
    lower z w b (a+h)+4*lower z w b ((a+d)/2+h)+lower z w b (d+h) ≤
    upper z w b a+4*upper z w b ((a+d)/2)+upper z w b d by
      linarith only [ineq a xa (ad.trans dy),h5,ineq d (xa.trans ad) dy]) (sub_nonneg.mpr ad)
  dsimp [F]
  linarith only [wgt,h3,h4]

end KanePacking.Width
end

/- Source module WidthPotential -/
section
namespace KanePacking.Width

noncomputable def pot (z w b q t u : ℝ) : ℝ :=
  q*(u-t) - L z w b u + R z w b t

variable {z w b s q t u : ℝ}

/-- Secant slope between two sections bounds their smaller width. -/
lemma Section.secant {p x y : ℝ} (c : Config z w b s)
    (a : Section z w b s q t u) (d : Section z w b s p x y) (e : q ≤ p) :
    (p-q)*min (u-t) (y-x) ≤ pot z w b p x y - pot z w b q t u := by
  let h := min (u-t) (y-x)
  have h0 : 0 ≤ h := le_min (sub_nonneg.mpr a.htu) (sub_nonneg.mpr d.htu)
  have hl : h ≤ u-t := min_le_left _ _
  have hr : h ≤ y-x := min_le_right _ _
  have ord := a.ordered d c e
  have ht : t ≤ u-h := by linarith only [hl]
  have hu : u-h ≤ x := by
    dsimp [h]
    rcases le_total (u-t) (y-x) with l|l
    · rw [min_eq_left l]
      linarith only [ord.1]
    · rw [min_eq_right l]
      linarith only [ord.2]
  have hs : 0 ≤ s-w := by linarith only [c.start]
  have hz : 0 ≤ z := by linarith only [c.hz]
  have main := compare_mass (w:=w) (b:=b) hz (hs.trans (a.ht.trans ht)) hu h0
    (fun r l r' => c.bridge h0 (hl.trans (a.cap c)) a.ht (ht.trans l) r'
       (a.sameSide c h0 hl) (d.sameSide c h0 hr))
  rw [sub_add_cancel] at main
  have Rm := (cubic_upper w b hz).maximal
    (fun h1 h2 => (c.monotone h1 h2).2) hs (a.ht.trans ht) a.ht a.rt
  have Lm := (cubic_lower w b hz).maximal
    (fun h1 h2 => (c.monotone h1 h2).1) hs
    (show s-w ≤ x+h by linarith only [d.ht,h0]) (d.ht.trans d.htu) d.lu
  change (p-q)*h ≤ _
  unfold pot
  linarith only [main,Rm,Lm]

lemma Section.potBounds (c : Config z w b s) (a : Section z w b s q t u) :
    2*mass z w (s-w) ≤ pot z w b q t u ∧ pot z w b q t u ≤ 2*mass z w (s+w) := by
  have g := a.range c
  have lo := c.startSection.secant c a g.1
  have hi := a.secant c c.endSection g.2
  have h := sub_nonneg.mpr a.htu
  rw [sub_self,min_eq_left h,mul_zero] at lo
  rw [sub_self,min_eq_right h,mul_zero] at hi
  unfold pot L R at lo hi ⊢
  constructor <;> linarith only [lo,hi]

lemma Config.massBound (c : Config z w b s) :
    2*mass z w (s+w) - 2*mass z w (s-w) ≤ 2*w^2*s := by
  have hz : 0 ≤ z := by linarith only [c.hz]
  have both := c.inside hz (show 0 ≤ tol z w z by simpa [tol] using mul_nonneg c.hw0.le hz)
  rw [mass_hi w both.2,mass_lo w both.1]
  unfold cusp
  have p := mul_nonneg (sq_nonneg (s-z)) (show 0 ≤ s+2*z by linarith only [c.hs0,hz])
  linarith only [p,congrArg (fun r : ℝ => s*r) c.hsq]

end KanePacking.Width
end

/- Source module WidthGrid -/
section
namespace KanePacking.Width

open Finset

lemma sum_to {α : Type} [LinearOrder α] (S : Finset α) (f g : α → ℝ)
    (p : α) (low : ℝ) (bound : ∀ i ∈ S, low ≤ g i)
    (jump : ∀ i ∈ S, ∀ j ∈ S, i < j → j ≤ p → f i ≤ g j - g i)
    (T : Finset α) (sub : T ⊆ S) (k : α) (hk : k ∈ S) (kp : k ≤ p)
    (ht : ∀ i ∈ T, i < k) : ∑ i ∈ T, f i ≤ g k - low := by
  induction T using Finset.induction_on_max generalizing k with
  | empty => simpa using sub_nonneg.mpr (bound k hk)
  | insert a T top ih =>
    have at' : a ∉ T := fun ha => lt_irrefl a (top a ha)
    have e := ht a (mem_insert_self a T)
    have h := sub (mem_insert_self a T)
    have s : T ⊆ S := fun m hm => sub (mem_insert_of_mem hm)
    have f1 := ih s a h (e.le.trans kp) top
    rw [sum_insert at']
    linarith only [f1,jump a h k hk e kp]

lemma sampled (I : Finset ℤ) (f g : ℤ → ℝ) (low high cap : ℝ)
    (range : low ≤ high) (cp : 0 ≤ cap) (box : ∀ i ∈ I, low ≤ g i ∧ g i ≤ high ∧ f i ≤ cap)
    (level : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≤ j → j ≤ k → min (f i) (f k) ≤ f j)
    (pay : ∀ i ∈ I, ∀ j ∈ I, i < j → min (f i) (f j) ≤ g j - g i) :
    ∑ i ∈ I, f i ≤ high - low + cap := by
  rcases I.eq_empty_or_nonempty with z|h
  · rw [z,sum_empty]
    linarith only [cp,range]
  obtain ⟨p,hp,top⟩ := exists_max_image I f h
  let A := I.filter fun x => x < p
  let B := I.filter fun x => p < x
  have ma : ∑ i ∈ A, f i ≤ g p-low := by
    refine sum_to I f g p low (fun i hi => (box i hi).1) ?_ A (filter_subset _ _) p hp
      le_rfl (fun _ hi => (mem_filter.mp hi).2)
    intro i hi j hj ij jp
    have le := level i hi j hj p hp ij.le jp
    rw [min_eq_left (top i hi)] at le
    exact (min_eq_left le).symm.le.trans (pay i hi j hj ij)
  have jump : ∀ i ∈ I, ∀ j ∈ I, j < i → p ≤ j → f i ≤ -g j - (-g i) := by
    intro i hi j hj ij jp
    have le := level p hp j hj i hi jp ij.le
    rw [min_eq_right (top i hi)] at le
    have e := pay j hj i hi ij
    rw [min_eq_right le] at e
    linarith only [e]
  have sub : B ⊆ I := filter_subset _ _
  have bo : ∀ x ∈ B, p < x := fun _ h' => (mem_filter.mp h').2
  have mb : ∑ i ∈ B, f i ≤ -g p - (-high) :=
    sum_to (α:=ℤᵒᵈ) I f (fun i => -g i) p (-high)
      (fun i hi => neg_le_neg (box i hi).2.1) jump B sub p hp le_rfl bo
  have eq : I.erase p = A ∪ B := by
    ext x
    simp only [A,B,mem_erase,mem_union,mem_filter]
    constructor
    · rintro ⟨e,xI⟩
      exact (lt_or_gt_of_ne e).imp (fun h => ⟨xI,h⟩) (fun h => ⟨xI,h⟩)
    · rintro (⟨xI,e⟩ | ⟨xI,e⟩)
      · exact ⟨e.ne,xI⟩
      exact ⟨e.ne',xI⟩
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro x a b
    exact lt_asymm (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [← sum_erase_add _ f hp,eq,sum_union d]
  linarith only [ma,mb,(box p hp).2.2]

lemma int_count (I : Finset ℤ) (a d r : ℝ) (h : a ≤ d)
    (inside : ∀ m ∈ I, a ≤ (m:ℝ)+r ∧ (m:ℝ)+r ≤ d) :
    (I.card:ℝ) ≤ d-a+1 := by
  rcases I.eq_empty_or_nonempty with z|e
  · rw [z,card_empty,Nat.cast_zero]
    linarith only [h]
  let t := I.min' e
  let u := I.max' e
  have tl : t ∈ I := min'_mem I e
  have ur : u ∈ I := max'_mem I e
  have sub : I ⊆ Icc t u := fun i hi => mem_Icc.mpr ⟨min'_le I i hi,le_max' I i hi⟩
  have tu := (mem_Icc.mp (sub ur)).1
  have le : (I.card:ℤ) ≤ u+1-t := by
    rw [← Int.card_Icc_of_le t u (show t ≤ u+1 by omega)]
    exact_mod_cast card_le_card sub
  have le' : (I.card:ℝ) ≤ (u:ℝ)+1-t := by exact_mod_cast le
  linarith only [le',(inside t tl).1,(inside u ur).2]

end KanePacking.Width
end

/- Source module WidthBound -/
section
namespace KanePacking.Width

open Finset

lemma grid_length {z w b s r : ℝ} (c : Config z w b s) (I : Finset ℤ) (t u : ℤ → ℝ)
    (h : ∀ m ∈ I, Section z w b s ((m:ℝ)+r) (t m) (u m)) :
    (I.card:ℝ) ≤ 4*b*w*s+1 ∧
    ∑ m ∈ I, (u m-t m) ≤ 2*w^2*s + w/(b+1/2) := by
  have sr := c.startSection.range c
  constructor
  · have ct := int_count I _ _ r sr.2 (fun m hm => (h m hm).range c)
    linarith only [ct]
  let f := fun i => u i - t i
  let g := fun i : ℤ => pot z w b ((i:ℝ)+r) (t i) (u i)
  have bs : 0 < b+1/2 := by linarith only [c.hb]
  have le := (c.startSection.potBounds c).2
  have mass0 : 2*mass z w (s-w) ≤ 2*mass z w (s+w) :=
    (c.startSection.potBounds c).1.trans le
  refine le_trans (sampled I f g _ _ _ mass0 (div_nonneg c.hw0.le bs.le) ?_ ?_ ?_)
    (add_le_add c.massBound le_rfl)
  · intro i hi
    exact ⟨((h i hi).potBounds c).1,((h i hi).potBounds c).2,(h i hi).cap c⟩
  · intro i hi j hj k hk le1 le2
    have i1 : (i:ℝ) ≤ j := by exact_mod_cast le1
    have i2 : (j:ℝ) ≤ k := by exact_mod_cast le2
    exact Section.unimodal c (h i hi) (h j hj) (h k hk)
      (by linarith only [i1]) (by linarith only [i2])
  · intro i hi j hj lt
    have sep : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    have hfg := (h i hi).secant c (h j hj)
      (show (i:ℝ)+r ≤ (j:ℝ)+r by linarith only [sep])
    have nz : 0 ≤ min (u i-t i) (u j-t j) :=
      le_min (sub_nonneg.mpr (h i hi).htu) (sub_nonneg.mpr (h j hj).htu)
    have big := mul_le_mul_of_nonneg_right
      (show 1 ≤ (j:ℝ)+r-((i:ℝ)+r) by linarith only [sep]) nz
    rw [one_mul] at big
    exact big.trans hfg

end KanePacking.Width

namespace KanePacking

open Finset Real Width

/-- Each occupied integer ordinate may carry any subinterval of its section. -/
theorem width_bound (j w b : ℝ) (hj : 1 ≤ j) (hw : 0 < w) (hw' : w ≤ 18/100)
    (hb : 1 < b) (I : Finset ℤ) (lo hi : ℤ → ℝ)
    (hbox : ∀ m ∈ I, 0 ≤ lo m ∧ lo m ≤ hi m ∧
      |b*(lo m)^2-((m:ℝ)+j/2)| ≤ w*lo m-|(lo m)^2-j|/2 ∧
      |b*(hi m)^2-((m:ℝ)+j/2)| ≤ w*hi m-|(hi m)^2-j|/2) :
    (I.card:ℝ) ≤ 4*b*w*sqrt (j+w^2)+1 ∧
    ∑ m ∈ I, (hi m-lo m) ≤ 2*w^2*sqrt (j+w^2) + w/(b+1/2) := by
  let z := sqrt j
  let s := sqrt (j+w^2)
  have jp : 0 ≤ j := by linarith only [hj]
  have zp : z^2 = j := sq_sqrt jp
  have c : Config z w b s := by
    refine ⟨?_,hw,hw',hb,sqrt_nonneg _,?_⟩
    · have h := Real.sqrt_le_sqrt hj
      rw [Real.sqrt_one] at h
      exact h
    · rw [zp]
      exact sq_sqrt (add_nonneg jp (sq_nonneg w))
  have specs : ∀ i : ℤ, ∃ t u, i ∈ I →
      Section z w b s ((i:ℝ)+j/2) t u ∧ t ≤ lo i ∧ hi i ≤ u := by
    intro i
    by_cases e : i ∈ I
    · obtain ⟨a,d,h₁,h₂⟩ := hbox i e
      obtain ⟨t,u,h⟩ := c.extend (q:=(i:ℝ)+j/2) a d
        (by unfold tol; rwa [zp]) (by unfold tol; rwa [zp])
      exact ⟨t,u,fun _ => h⟩
    exact ⟨0,0,fun x => (e x).elim⟩
  choose t u h using specs
  have g := grid_length (r:=j/2) c I t u (fun i hi' => (h i hi').1)
  exact ⟨g.1,(sum_le_sum (fun i hi' => sub_le_sub (h i hi').2.2 (h i hi').2.1)).trans g.2⟩

end KanePacking
end

/- Source module WidthWindow -/
section
namespace KanePacking

open Finset Real Width

/-- For given a and j each charged integer window start determines
one ordinate m and one radius r. At fixed m the range of r costs
its width, with the endpoint allowance paid once for this m. -/
theorem width_windows {j w b V high low E : ℝ}
    (hj : 1 ≤ j) (hw : 0 < w) (hw' : w ≤ 18/100) (hb : 1 < b)
    (v0 : 0 ≤ V) (ep : 0 ≤ E) (hc : high-low+1 ≤ E)
    (A : Finset ℤ) (m : ℤ → ℤ) (r : ℤ → ℝ)
    (ok : ∀ k ∈ A, 0 ≤ r k ∧
      |b*(r k)^2-((m k:ℝ)+j/2)| ≤ w*r k-|(r k)^2-j|/2 ∧
      V*r k-high ≤ (k:ℝ) ∧ (k:ℝ) ≤ V*r k-low) :
    (A.card:ℝ) ≤ V * (2*w^2*sqrt (j+w^2) + w/(b+1/2)) +
      E * (4*b*w*sqrt (j+w^2)+1) := by
  let I := A.image m
  let S := fun i => A.filter fun k => m k = i
  have spec : ∀ i : ℤ, ∃ x y, i ∈ I →
      (0 ≤ x ∧ x ≤ y ∧ |b*x^2-((i:ℝ)+j/2)| ≤ w*x-|x^2-j|/2 ∧
        |b*y^2-((i:ℝ)+j/2)| ≤ w*y-|y^2-j|/2) ∧
      ((S i).card:ℝ) ≤ V*(y-x)+E := by
    intro i
    by_cases h : i ∈ I
    · obtain ⟨p,hp,hpi⟩ := mem_image.mp h
      have nz : (S i).Nonempty := ⟨p,mem_filter.mpr ⟨hp,hpi⟩⟩
      obtain ⟨a,ha,small⟩ := exists_min_image (S i) r nz
      obtain ⟨d,hd,big⟩ := exists_max_image (S i) r nz
      obtain ⟨aA,ai⟩ := mem_filter.mp ha
      obtain ⟨dA,di⟩ := mem_filter.mp hd
      obtain ⟨az,am,al,_⟩ := ok a aA
      have dm := (ok d dA).2.1
      rw [ai] at am
      rw [di] at dm
      refine ⟨r a,r d,fun _ => ⟨⟨az,small d hd,am,dm⟩,?_⟩⟩
      have bound : ∀ k ∈ S i, V*r a-high ≤ (k:ℝ)+0 ∧ (k:ℝ)+0 ≤ V*r d-low := by
        intro k hk
        have hk' := ok k (mem_filter.mp hk).1
        have e := mul_le_mul_of_nonneg_left (small k hk) v0
        have f := mul_le_mul_of_nonneg_left (big k hk) v0
        constructor <;> linarith only [e,f,hk'.2.2.1,hk'.2.2.2]
      have lim := int_count (S i) _ _ 0 ((bound a ha).1.trans (bound a ha).2) bound
      linarith only [lim,hc]
    exact ⟨0,0,fun hi => (h hi).elim⟩
  choose x y h using spec
  obtain ⟨count,length⟩ := width_bound j w b hj hw hw' hb I x y (fun i hi => (h i hi).1)
  have rep : A.card = ∑ i ∈ I, (S i).card :=
    card_eq_sum_card_fiberwise (f:=m) (t:=I) (fun _ ha => mem_image_of_mem m ha)
  calc
    (A.card:ℝ) = ∑ i ∈ I, ((S i).card:ℝ) := by rw [rep,Nat.cast_sum]
    _ ≤ ∑ i ∈ I, (V*(y i-x i)+E) := sum_le_sum (fun i hi => (h i hi).2)
    _ = V*(∑ i ∈ I, (y i-x i)) + E*(I.card:ℝ) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm E]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left length v0)
      (mul_le_mul_of_nonneg_left count ep)

end KanePacking
end

/- Source module WidthScale -/
section
namespace KanePacking.Width

open Real

variable {a j : ℕ} {B L D H : ℝ}

lemma x_range (hj : 1 ≤ j) (p : 8 ≤ B) : 1/2 ≤ x_j B j ∧ x_j B j ≤ 1 := by
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have bp : 0 < B := by linarith
  have bj : (8:ℝ) ≤ B*j := by
    linarith only [p,mul_le_mul_of_nonneg_left jp bp.le]
  have bj' : 0 < B*(j:ℝ) := by linarith
  unfold x_j
  constructor
  · have hh : 2*1.001/(B*(j:ℝ)) ≤ 1/2 := (div_le_iff₀ bj').mpr (by linarith only [bj])
    linarith only [hh]
  · exact sub_le_self _ (by positivity)

lemma strip_range (hj : 1 ≤ j) (p : 8 ≤ B) (l : L = 2*B) (d : 0 < D) :
    0 < A_j B j D ∧ A_j B j D ≤ Z_j L j D ∧ 1 ≤ y_j L j := by
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp' : 0 < (j:ℝ) := by linarith
  have bp : 0 < B := by linarith
  have lp : 0 < L := by linarith
  have xp : 0 < x_j B j := by linarith only [(x_range hj p).1]
  have yp : 1 ≤ y_j L j := by unfold y_j; exact le_add_of_nonneg_right (by positivity)
  have xy := (x_range hj p).2.trans yp
  have bs : B^2 ≤ L^2 := pow_le_pow_left₀ bp.le (by linarith) _
  refine ⟨?_,?_,yp⟩
  · unfold A_j
    positivity
  unfold A_j Z_j
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right bs jp'.le) xy xp.le (by positivity)) (by positivity)

lemma strip_radius (hj : 1 ≤ j) (p : 8 ≤ B) (d : 0 < D) (h : A_j B j D ≤ a) :
    0 < (a:ℝ) ∧ 0 < w a D ∧ w a D ≤ 18/100 ∧
    sqrt ((j:ℝ)+(w a D)^2) ≤ R_j B j*sqrt j := by
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have bp : 0 < B := by linarith
  have jp' : 0 < (j:ℝ) := by linarith
  have xp : 0 < x_j B j := by linarith only [(x_range hj p).1]
  have bp' : 64 ≤ B^2*(j:ℝ) := by
    have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 8 by norm_num) p 2
    linarith only [q,mul_le_mul_of_nonneg_left jp (sq_nonneg B)]
  have bot : 32 ≤ B^2*j*x_j B j := by
    linarith only [mul_le_mul bp' (x_range hj p).1 (by norm_num) (by positivity)]
  have ba : B^2*j*x_j B j ≤ 2*(a:ℝ)*D := by
    unfold A_j at h
    linarith only [(div_le_iff₀ (show 0 < 2*D by positivity)).mp h]
  have ap : 0 < (a:ℝ) := by
    exact lt_of_lt_of_le (show 0 < A_j B j D by unfold A_j; positivity) h
  have wp : 0 < w a D := by unfold w; positivity
  have sq : (w a D)^2 ≤ 1.001^2/(B^2*j*x_j B j) := by
    unfold w
    rw [div_pow,sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ba
  have ws := sq.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) bot)
  refine ⟨ap,wp,?_,?_⟩
  · nlinarith only [wp,ws]
  unfold R_j
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  calc
    _ ≤ (j:ℝ)+1.001^2/(B^2*j*x_j B j) := add_le_add le_rfl sq
    _ = _ := by field_simp

lemma Vw (a0 : 0 < (a:ℝ)) (d : 0 < D) (H : ℝ) :
    V a D H * w a D = H*1.001/(2*a) := by
  have q : 2*(a:ℝ)*D = (2*(a:ℝ))^2 * (D/(2*a)) := by field_simp
  unfold V w
  rw [q, sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  field_simp

lemma w_root (a0 : 0 < (a:ℝ)) (_d : 0 < D) (j : ℕ) :
    w a D * sqrt j = 1.001 * sqrt ((j:ℝ)/(2*D)) / sqrt a := by
  unfold w
  rw [show 2*(a:ℝ)*D = a*(2*D) by ring, sqrt_mul a0.le,
    sqrt_div (show 0 ≤ (j:ℝ) by positivity)]
  ring

lemma root_form {T X : ℝ} (t : 0 ≤ T) (x : 0 ≤ X) (j : ℕ) (D : ℝ) :
    sqrt (T^2*j*X/(2*D)) = T*sqrt X*sqrt ((j:ℝ)/(2*D)) := by
  rw [show T^2*j*X/(2*D) = T^2*X*((j:ℝ)/(2*D)) by ring,
    sqrt_mul (show 0 ≤ T^2*X by positivity),sqrt_mul (sq_nonneg _),sqrt_sq t]

end KanePacking.Width
end

/- Source module WidthPoint -/
section
namespace KanePacking.Width

open Real Finset

variable {a j : ℕ} {B D H b high low E : ℝ}

lemma point_bound
    (hj : 1 ≤ j) (bp : 8 ≤ B) (dp : 0 < D) (hp : 0 < H)
    (hb : 1 < b) (ep : 0 ≤ E) (hc : high-low+1 ≤ E)
    (ha : A_j B j D ≤ (a:ℝ))
    (T : Finset ℤ) (m : ℤ → ℤ) (r : ℤ → ℝ)
    (ok : ∀ k ∈ T, 0 ≤ r k ∧
      |b*(r k)^2-((m k:ℝ)+(j:ℝ)/2)| ≤ w a D*r k-|(r k)^2-(j:ℝ)|/2 ∧
      V a D H*r k-high ≤ (k:ℝ) ∧ (k:ℝ) ≤ V a D H*r k-low) :
    (T.card:ℝ) ≤
      H*1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D)) * (1/((a:ℝ)*sqrt a)) +
      H*1.001/(2*b*sqrt (x_j B j)) * (1/(a:ℝ)) +
      E*(4*b*1.001*R_j B j*sqrt ((j:ℝ)/(2*D)) * (1/sqrt a) + 1) := by
  obtain ⟨ap,wp,ws,rs⟩ := strip_radius hj bp dp ha
  have vp : 0 ≤ V a D H := by unfold V; positivity
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have pb : 0 < b := by linarith only [hb]
  have xp : 0 < x_j B j := by linarith only [(x_range hj bp).1]
  have xs := Real.sqrt_le_sqrt (x_range hj bp).2
  rw [sqrt_one] at xs
  have rv : 0 < b*sqrt (x_j B j) := by positivity
  have bs : b*sqrt (x_j B j) ≤ b+1/2 := by
    linarith only [mul_le_mul_of_nonneg_left xs pb.le]
  have wc := width_windows jp wp ws hb vp ep hc T m r ok
  have ur := mul_le_mul_of_nonneg_left rs wp.le
  rw [← mul_assoc, mul_right_comm (w a D) (R_j B j),w_root ap dp] at ur
  refine wc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ep))
  · rw [mul_add]
    refine add_le_add ?_ ?_
    · calc
        _ = 2*(V a D H*w a D)*(w a D*sqrt ((j:ℝ)+(w a D)^2)) := by ring
        _ ≤ 2*(V a D H*w a D)*(1.001*sqrt ((j:ℝ)/(2*D))/sqrt a * R_j B j) :=
          mul_le_mul_of_nonneg_left ur (by positivity)
        _ = _ := by rw [Vw ap dp]; ring
    · rw [←mul_div_assoc,Vw ap dp]
      refine (div_le_div_of_nonneg_left (by positivity) rv bs).trans ?_
      exact le_of_eq (by ring)
  · calc
      _ = 4*b*(w a D*sqrt ((j:ℝ)+(w a D)^2))+1 := by ring
      _ ≤ 4*b*(1.001*sqrt ((j:ℝ)/(2*D))/sqrt a * R_j B j)+1 :=
        add_le_add (mul_le_mul_of_nonneg_left ur (by positivity)) le_rfl
      _ = _ := by ring

end KanePacking.Width
end

/- Source module WidthCosts -/
section
namespace KanePacking.Width

open Finset Real

/-- Integral comparison on any finite set of positive integer abscissae,
proved directly by telescoping the one-sided secant bound. -/
lemma decreasing_cost {A Z : ℝ} (f F : ℝ → ℝ)
    (nonneg : ∀ x, 0 < x → 0 ≤ f x)
    (dec : ∀ x y, 0 < x → x ≤ y → f y ≤ f x)
    (inc : ∀ x y, 0 < x → x ≤ y → (y-x)*f y ≤ F y-F x)
    (hA : 0 < A) (hZ : A ≤ Z) (I : Finset ℕ)
    (box : ∀ a ∈ I, A ≤ (a:ℝ) ∧ (a:ℝ) ≤ Z) :
    ∑ a ∈ I, f a ≤ f A + (F Z - F A) := by
  have mono : ∀ x y, 0 < x → x ≤ y → F x ≤ F y := by
    intro x y px le
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr le) (nonneg y (px.trans_le le))).trans
      (inc x y px le))
  induction I using Finset.induction_on_max generalizing Z with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (nonneg _ hA) (sub_nonneg.mpr (mono _ _ hA hZ))
  | insert a I top ih =>
    have na : a ∉ I := fun h => lt_irrefl _ (top a h)
    rw [sum_insert na]
    obtain ⟨al,ar⟩ := box a (mem_insert_self a I)
    have n := nonneg _ (hA.trans_le al)
    have endp := mono _ _ (hA.trans_le al) ar
    rcases I.eq_empty_or_nonempty with u|u
    · rw [u,sum_empty,add_zero]
      linarith only [dec _ _ hA al,mono _ _ hA hZ]
    let p := I.max' u
    have pp : p ∈ I := max'_mem I u
    have ap := (box p (mem_insert_of_mem pp)).1
    have small : ∀ i ∈ I, A ≤ (i:ℝ) ∧ (i:ℝ) ≤ p := by
      intro i hi
      exact ⟨(box i (mem_insert_of_mem hi)).1,
        by exact_mod_cast (show i ≤ p from le_max' I i hi)⟩
    have sep : (p:ℝ)+1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt (top _ pp))
    have le : (p:ℝ) ≤ a := by linarith only [sep]
    have paid := inc _ _ (hA.trans_le ap) le
    have pay1 := mul_le_mul_of_nonneg_right (show 1 ≤ (a:ℝ)-p by linarith only [sep]) n
    linarith only [ih ap small,endp,paid,pay1]

lemma sqrt_step (x y : ℝ) (hx : 0 < x) (le : x ≤ y) :
    (y-x)*(1/sqrt y) ≤ 2*sqrt y - 2*sqrt x := by
  have hy := hx.trans_le le
  rw [← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (sqrt_pos.mpr hy)).mpr
  linarith only [sq_nonneg (sqrt y-sqrt x),sq_sqrt hx.le,sq_sqrt hy.le]

lemma three_step (x y : ℝ) (hx : 0 < x) (le : x ≤ y) :
    (y-x)*(1/(y*sqrt y)) ≤ -(2/sqrt y) - -(2/sqrt x) := by
  have hy := hx.trans_le le
  have lx := sqrt_pos.mpr hx
  have ly := sqrt_pos.mpr hy
  have sy := sqrt_le_sqrt le
  have small : sqrt x*sqrt y ≤ y := by
    simpa only [← pow_two,sq_sqrt hy.le] using mul_le_mul_of_nonneg_right sy ly.le
  calc
    _ = (y-x)*(1/sqrt y)/y := by ring
    _ ≤ (2*sqrt y-2*sqrt x)/y := div_le_div_of_nonneg_right (sqrt_step x y hx le) hy.le
    _ ≤ (2*sqrt y-2*sqrt x)/(sqrt x*sqrt y) :=
      div_le_div_of_nonneg_left (by linarith only [sy]) (mul_pos lx ly) small
    _ = _ := by field_simp; ring

lemma costs {A Z : ℝ} (hA : 0 < A) (hZ : A ≤ Z) (I : Finset ℕ)
    (box : ∀ a ∈ I, A ≤ (a:ℝ) ∧ (a:ℝ) ≤ Z) :
    (∑ a ∈ I, 1/((a:ℝ)*sqrt a)) ≤ 1/(A*sqrt A) + 2/sqrt A - 2/sqrt Z ∧
    (∑ a ∈ I, 1/(a:ℝ)) ≤ 1/A + log (Z/A) ∧
    (∑ a ∈ I, 1/sqrt (a:ℝ)) ≤ 1/sqrt A + 2*(sqrt Z-sqrt A) ∧
    (I.card:ℝ) ≤ Z+1 := by
  refine ⟨?_,?_,?_,?_⟩
  · have f := decreasing_cost (fun x => 1/(x*sqrt x)) (fun x => -(2/sqrt x))
      (fun x hx => by positivity)
      (fun x y h l => one_div_le_one_div_of_le (by positivity)
        (mul_le_mul l (sqrt_le_sqrt l) (sqrt_nonneg _) (h.le.trans l)))
      three_step hA hZ I box
    linarith only [f]
  · rw [log_div (hA.trans_le hZ).ne' hA.ne']
    refine decreasing_cost (fun x => 1/x) log (fun x hx => by positivity)
      (fun _ _ h l => one_div_le_one_div_of_le h l) ?_ hA hZ I box
    intro x y h l
    have p := h.trans_le l
    have d := log_le_sub_one_of_pos (div_pos h p)
    rw [log_div h.ne' p.ne'] at d
    rw [show (y-x)*(1/y) = 1-x/y by field_simp]
    linarith only [d]
  · have f := decreasing_cost (fun x => 1/sqrt x) (fun x => 2*sqrt x)
      (fun x hx => by positivity)
      (fun _ _ h l => one_div_le_one_div_of_le (sqrt_pos.mpr h) (sqrt_le_sqrt l))
      sqrt_step hA hZ I box
    linarith only [f]
  · have f := decreasing_cost (fun _ => 1) id (fun _ _ => zero_le_one)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => by simp) hA hZ I box
    simp only [sum_const,nsmul_eq_mul,mul_one,id_eq] at f
    linarith only [f,hA]

end KanePacking.Width
end

/- Source module WidthCombine -/
section
namespace KanePacking.Width

open Finset Real

lemma combine {A Z : ℝ} (hA : 0 < A) (hZ : A ≤ Z) (I : Finset ℕ)
    (box : ∀ a ∈ I, A ≤ (a:ℝ) ∧ (a:ℝ) ≤ Z)
    {P Q R E : ℝ} (pc : 0 ≤ P) (qc : 0 ≤ Q) (rc : 0 ≤ R) (ec : 0 ≤ E)
    (f : ℕ → ℝ) (cost : ∀ a ∈ I, f a ≤ P*(1/((a:ℝ)*sqrt a))+
      Q*(1/(a:ℝ))+E*(R*(1/sqrt a)+1)) :
    ∑ a ∈ I, f a ≤ P*(1/(A*sqrt A)+2/sqrt A-2/sqrt Z)+Q*(1/A+log (Z/A))+
      E*(R*(1/sqrt A+2*(sqrt Z-sqrt A))+(Z+1)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := costs hA hZ I box
  have v := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul,mul_one] at v
  exact v.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ pc)
    (mul_le_mul_of_nonneg_left h₂ qc)) (mul_le_mul_of_nonneg_left
       (add_le_add (mul_le_mul_of_nonneg_left h₃ rc) h₄) ec))

end KanePacking.Width
end

/- Source module WidthStrip -/
section
namespace KanePacking.Width

open Real Finset

private lemma reduce_sum {H : ℝ} (hp : 0 < H) (x y z J : ℝ) :
    (H*x+H*y+z)/(J*H) = x/J+y/J+z/(J*H) := by
  rw [mul_comm J H, add_div, add_div, mul_div_mul_left x J hp.ne',mul_div_mul_left y J hp.ne']

private lemma scaled_root {T P X : ℝ} (p : 0 < T) (q : 0 < P) (x : 0 < X) :
    T / (P*sqrt X*T) = 1/(P*sqrt X) := by field_simp

lemma normalize {B L D H b : ℝ} {j J : ℕ}
    (hj : 1 ≤ j) (bp : 8 ≤ B) (hl : L = 2*B)
    (dp : 0 < D) (hp : 0 < H) :
    (H*1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D)) *
       (1/(A_j B j D*sqrt (A_j B j D))+2/sqrt (A_j B j D)-2/sqrt (Z_j L j D)) +
     H*1.001/(2*b*sqrt (x_j B j))*(1/A_j B j D+log (Z_j L j D/A_j B j D)) +
     ((J:ℝ)-j+2.01/B+0.003) *
       (4*b*1.001*R_j B j*sqrt ((j:ℝ)/(2*D)) *
        (1/sqrt (A_j B j D)+2*(sqrt (Z_j L j D)-sqrt (A_j B j D))) + (Z_j L j D+1))) /
       ((J:ℝ)*H) = F_j B L D H b j J + G_j B L D H b j J := by
  have xp : 0 < x_j B j := by linarith only [(x_range hj bp).1]
  have yp : 0 < y_j L j := by linarith only [(strip_range hj bp hl dp).2.2]
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  have bp' : 0 < B := by linarith only [bp]
  have lp : 0 < L := by linarith only [hl,bp]
  let T := sqrt ((j:ℝ)/(2*D))
  have tp : 0 < T := by unfold T; positivity
  have ar : T/sqrt (A_j B j D) = 1/(B*sqrt (x_j B j)) := by
    unfold A_j
    rw [root_form bp'.le xp.le]
    exact scaled_root tp bp' xp
  have zr : T/sqrt (Z_j L j D) = 1/(L*sqrt (y_j L j)) := by
    unfold Z_j
    rw [root_form lp.le yp.le]
    exact scaled_root tp lp yp
  have am : (1+1/(2*A_j B j D))/(B*sqrt (x_j B j)) =
      (1+1/(2*A_j B j D))*(T/sqrt (A_j B j D)) := by rw [ar]; ring
  unfold F_j G_j
  rw [am,← zr]
  rw [show H*1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D)) =
        H*(1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D))) by ring,
      show H*1.001/(2*b*sqrt (x_j B j)) = H*(1.001/(2*b*sqrt (x_j B j))) by ring,
      mul_assoc H, mul_assoc H, reduce_sum hp]
  unfold T
  ring

end KanePacking.Width

namespace KanePacking

open Real Finset

/-- Aggregating the positively separated quotient windows in one strip. -/
theorem width_strip {aI : Finset ℕ} {A : ℕ → Finset ℤ} {j J : ℕ}
    {B L D H b high low : ℝ}
    (hj : 1 ≤ j) (hjJ : j < J) (hB : 8 ≤ B) (hL : L = 2*B)
    (hD : 1/2 ≤ D) (hH : 8500000 ≤ H) (hb : 1 < b)
    (hc : high-low+1 ≤ (J:ℝ)-j+2.01/B+0.003)
    (ha : ∀ a ∈ aI, A_j B j D ≤ a ∧ (a:ℝ) ≤ Z_j L j D)
    (hw : ∀ a ∈ aI, ∃ (m : ℤ → ℤ) (r : ℤ → ℝ), ∀ k ∈ A a,
      0 ≤ r k ∧ |b*(r k)^2-((m k:ℝ)+(j:ℝ)/2)| ≤ w a D*r k-|(r k)^2-(j:ℝ)|/2 ∧
      V a D H*r k-high ≤ (k:ℝ) ∧ (k:ℝ) ≤ V a D H*r k-low) :
    (∑ a ∈ aI, ((A a).card:ℝ))/((J:ℝ)*H) ≤ F_j B L D H b j J + G_j B L D H b j J := by
  have jp : (j:ℝ) < J := by exact_mod_cast hjJ
  have j0 : 0 < (J:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) jp
  have dp : 0 < D := by linarith only [hD]
  have hp : 0 < H := by linarith only [hH]
  have bp : 0 < B := by linarith only [hB]
  have p : 0 < b := by linarith only [hb]
  have ec : 0 ≤ (J:ℝ)-j+2.01/B+0.003 :=
    add_nonneg (add_nonneg (sub_nonneg.mpr jp.le) (by positivity)) (by norm_num)
  have xp : 0 < x_j B j := by linarith only [(Width.x_range hj hB).1]
  have rp : 0 ≤ R_j B j := sqrt_nonneg _
  obtain ⟨ap,az,_⟩ := Width.strip_range hj hB hL dp
  rw [← Width.normalize hj hB hL dp hp]
  refine div_le_div_of_nonneg_right
    (Width.combine ap az aI ha (by positivity) (by positivity) (by positivity) ec
       (fun a => ((A a).card:ℝ)) ?_) (by positivity)
  intro a aIn
  obtain ⟨m,r,h⟩ := hw a aIn
  exact Width.point_bound hj hB dp hp hb ec hc (ha a aIn).1 (A a) m r h

end KanePacking
end

/- Source module PackStrip -/
section
namespace KanePacking
open Real Finset

lemma Good.jump_windows {x y H B : ℝ} {J : ℕ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (hx : 0 < x) (hh : 8500000 ≤ H) (hm : 0 < M x y)
    (hd : 1/2 ≤ D x y H) (hb : 8 ≤ B)
    (cut : ∀ s ∈ S, B*H < s) (upper : ∀ s ∈ S, (s:ℝ) ≤ 2*B*H)
    (hp : 2000 < P0 H B (D x y H)) (narrow : ((J:ℝ)+2)^2 < 0.01 * P0 H B (D x y H))
    (hbig : 1 < H/Lam x y H+1/2) (j : ℕ) (hj : j ∈ Ico 1 J) :
    let d := D x y H
    let b := H/Lam x y H+1/2
    (∑ a ∈ indices S k J j, ((edgeWin S k J j a).card:ℝ))/((J:ℝ)*H) ≤
      F_j B (2*B) d H b j J + G_j B (2*B) d H b j J := by
  obtain ⟨hj,hjJ⟩ := mem_Ico.mp hj
  have bp : 0 < B := by linarith only [hb]
  have h : 0 < H := by linarith only [hh]
  have hc : slotHigh J j B-slotLow j B+1 ≤ (J:ℝ)-j+2.01/B+0.003 := by
    unfold slotHigh slotLow
    field_simp
    linarith only [bp]
  apply width_strip (A:=edgeWin S k J j) hj hjJ hb rfl hd hh hbig hc
  · intro a ha
    obtain ⟨ai,i,u⟩ := mem_filter.mp ha
    have ap : 0 < a := (mem_Icc.mp ai).1
    exact (good.pair_geometry hx h hm hb cut upper hp narrow hj hjJ ap i u).1
  · intro a ha
    have ap : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have g := good.pair_geometry hx h hm hb cut upper hp narrow hj hjJ ap
    choose! m r a0 a1 a2 a3 using (fun i u => (g i u).2)
    exact ⟨m,r,fun i u => ⟨a0 i u,a1 i u,a2 i u,a3 i u⟩⟩

theorem pack16 {x y H B : ℝ} {J : ℕ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 8500000 ≤ H) (hd : 1/2 ≤ D x y H) (hb : 8 ≤ B)
    (cut : ∀ s ∈ S, B*H < s) (upper : ∀ s ∈ S, (s:ℝ) ≤ 2*B*H)
    (hj : 2 ≤ J) (hp : 2000 < P0 H B (D x y H))
    (narrow : ((J:ℝ)+2)^2 < 0.01 * P0 H B (D x y H))
    (hbig : 1 < H/Lam x y H+1/2) :
    (∑ s ∈ S, Real.log (s:ℝ))/H ≤ bound16 H B (D x y H) (Lam x y H) J := by
  have h : 0 < H := by linarith only [hh]
  have bp : 0 < B := by linarith only [hb]
  have jp : 1 ≤ J := by omega
  have p : 0 < P0 H B (D x y H) := by linarith only [hp]
  have dp : 0 < D x y H := by linarith only [hd]
  have pq : P0 H B (D x y H) ≤ Q H B (D x y H) := by
    unfold P0 Q
    field_simp
    linarith only [mul_pos dp h]
  have hm : 1980*H ≤ M x y := by
    have e := (le_div_iff₀ (by positivity : 0 < H^2)).mp hd
    linarith only [e,mul_le_mul_of_nonneg_right hh h.le,h]
  have m : 0 < M x y := by linarith only [hm,h]
  have large : ∀ s ∈ S, 2*H < s := fun s hs =>
    lt_trans (mul_lt_mul_of_pos_right (by linarith only [hb]) h) (cut s hs)
  have big : ∀ s ∈ S, H < s := fun s hs => by linarith only [large s hs,h]
  have low := fun s hs => good.floor_cut hs bp h (upper s hs)
  have high := fun s hs => good.cut hs bp h (cut s hs).le
  have flat := good.flat_windows unique hx hh hm hd hb big low high jp p
  have jump := good.jump_windows hx hh m hd hb cut upper hp narrow hbig
  have z := good.total_windows large h jp pq low high flat jump
  have lp : 0 ≤ Real.log (2*B*H) :=
    Real.log_nonneg (by linarith only [mul_le_mul hb hh (by norm_num) bp.le])
  calc
    _ ≤ (∑ _s ∈ S, Real.log (2*B*H))/H := by
      apply div_le_div_of_nonneg_right _ h.le
      exact sum_le_sum (fun s hs => Real.log_le_log (h.trans (big s hs)) (upper s hs))
    _ = Real.log (2*B*H)*((S.card:ℝ)/H) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left z lp


end KanePacking
end

/- Source module PackExtra -/
section
noncomputable section
namespace KanePacking
open Finset Real MeasureTheory

def charge (q r H C E L : ℝ) : ℝ :=
  2 * H / (1-E*q) * ((E+C)*q*(L+1+(2*L/3+4/9)/r) + C*H/r * (2*L+4+(L+1)/r))

def extraG (q r H C E L : ℝ) : ℝ → ℝ :=
  quadWeight L (4*C*H^2/((1-E*q)*r))
    (4*(E+C)*H*q/(1-E*q) + 4*C*H^2/((1-E*q)*r^2))
    (4*(E+C)*H*q/((1-E*q)*r))

lemma extra_int (q r H C E L : ℝ) (hr : 0 < r) (eq : E*q < 1) :
    (∫ z in Set.Ioc (0:ℝ) 1, extraG q r H C E L z) = charge q r H C E L := by
  have p : 0 < 1-E*q := by linarith
  unfold extraG charge
  rw [quad_integral]
  field_simp
  ring

lemma extra_eq {q r z H C E L : ℝ} (hq : 0 < q) (hr : 0 < r) (hz : 0 < z)
    (eq : E*q < 1) :
    ((r/z+1)*(L-2*Real.log z))*4*z^3 *
      (q^2/(1-E*q)*((E+C)*(H/(r*q*z))+C*(H/(r*q*z))^2)) = extraG q r H C E L z := by
  have p : 0 < 1-E*q := by linarith
  unfold extraG quadWeight lineWeight
  field_simp
  ring

lemma extra_point {T : Finset (ℕ × ℕ)} {q r H C E L : ℝ}
    (info : Extra T q r H C E) (hq : 0 < q) (hr : 0 < r) (hh : 0 < H)
    (hc : 0 < C) (he : 0 ≤ E) (eq : E*q < 1) (hl : 0 ≤ L)
    {z : ℝ} (hz : z ∈ Set.Ioc (0:ℝ) 1)
    {A : Finset (ℕ × ℕ)} (sub : A ⊆ T)
    (inj : Set.InjOn Prod.fst (A : Set (ℕ × ℕ)))
    (lo : ∀ p ∈ A, q*z^2 ≤ p.2) :
    (∑ p ∈ A, atom q r L p.2 * rate q C E p.1 * ((↑(3:ℕ):ℝ)+1)*z^3) ≤
      extraG q r H C E L z := by
  have zp := hz.1
  have ap : 0 ≤ L - 2*Real.log z := by linarith only [Real.log_nonpos zp.le hz.2,hl]
  have hp : 0 < 1-E*q := by linarith
  let U := H/(r*q*z)
  have vf : ∀ a ∈ A.image Prod.fst, 0 < a ∧ (a:ℝ) ≤ U := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨info.apos i (sub hi),atom_quota hq hr zp (lo i hi) (info.size i (sub hi))⟩
  let v := (r/z+1)*(L-2*Real.log z)
  have vp : 0 ≤ v := by unfold v; positivity
  calc
    _ ≤ ∑ p ∈ A, v*4*z^3*rate q C E p.1 := by
      apply sum_le_sum
      intro i hi
      have rp : 0 ≤ rate q C E i.1 := by unfold rate; positivity
      rw [show v*4*z^3*rate q C E i.1 =
        v*rate q C E i.1*((↑(3:ℕ):ℝ)+1)*z^3 by push_cast; ring]
      gcongr
      exact atom_le hq hr hl (info.cut i (sub hi)) hz (lo i hi)
    _ = v*4*z^3 * ∑ a ∈ A.image Prod.fst, rate q C E a := by rw [sum_image inj,mul_sum]
    _ ≤ v*4*z^3 * (q^2/(1-E*q)*((E+C)*U+C*U^2)) :=
      mul_le_mul_of_nonneg_left (rate_sum hq hc he eq (by dsimp [U]; positivity) vf) (by positivity)
    _ = _ := extra_eq hq hr zp eq

theorem Extra.weight {T : Finset (ℕ × ℕ)} {q r H C E L : ℝ}
    (info : Extra T q r H C E) (hq : 0 < q) (hr : 0 < r) (hh : 0 < H)
    (hc : 0 < C) (he : 0 ≤ E) (eq : E*q < 1) (hl : 0 ≤ L) :
    (∑ p ∈ T, atom q r L p.2) ≤ charge q r H C E L := by
  rw [← extra_int q r H C E L hr eq]
  have hp : 0 < 1-E*q := by linarith
  refine rank_pack (m:=3) (c:=fun p : ℕ × ℕ => rate q C E p.1)
    (k:=fun p => (p.2:ℝ)) (r:=fun p => ((pref T p).card:ℝ)) (f:=Prod.fst)
    hq ?_ (fun i hi => ⟨by positivity,info.cut i hi⟩)
    (fun i hi => info.bound hq hc he eq hi) ?_ (quad_intble _ _ _ _) ?_
  · intro i hi
    have hi' := info.apos i hi
    unfold rate
    positivity
  · intro i hi j hj f n
    refine ⟨by rw [f],?_⟩
    rcases lt_trichotomy i.2 j.2 with less|same|more
    · exact Or.inl (pref_lt hj f less)
    · exact (n (Prod.ext f same)).elim
    · exact Or.inr (pref_lt hi f.symm more)
  · intro z hz A sub inj lo
    exact extra_point info hq hr hh hc he eq hl hz sub inj lo

end KanePacking
end
end

/- Source module PackCharge -/
section
namespace KanePacking
open Finset Real

lemma Good.block_count {x y H q r : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (hh : 0 < H) (hr : 0 < r) (hq : 0 < q)
    {j : ℕ} (hj : j ∈ S.image k) :
    ((S.filter (fun s => k s = j)).card:ℝ) ≤
      (r*Real.sqrt (q/j)+1)*(((extras S k q r H).filter (fun p => p.2 = j)).card+1:ℝ) := by
  obtain ⟨b,hb,eb⟩ := mem_image.mp hj
  have jp : 0 < j := eb ▸ good.pos b hb
  have jr : (0:ℝ) < j := by exact_mod_cast jp
  let v := r * Real.sqrt (q/j)
  have vp : 0 < v := by dsimp [v]; positivity
  let R := 2*H/(j*v)
  let m := ⌈v⌉₊
  let A := extras S k q r H
  have mp : 0 < m := Nat.ceil_pos.mpr vp
  have cover : ∀ s ∈ S.filter (fun t => k t = j), ∀ t ∈ S.filter (fun u => k u = j),
      s < t → (t:ℝ)-s ≤ R → ((t-s)/2,j) ∈ A := by
    intro s hs t ht h cut
    obtain ⟨i,fi⟩ := mem_filter.mp hs
    obtain ⟨u,fu⟩ := mem_filter.mp ht
    refine mem_image.mpr ⟨(s,t),mem_filter.mpr
      ⟨mem_product.mpr ⟨i,u⟩,h,fi.trans fu.symm,?_⟩, by simp [fi]⟩
    dsimp only
    rw [fi]
    have z := (le_div_iff₀ (by positivity : (0:ℝ)<j*v)).mp cut
    rw [(odd_diff (good.odd s i) (good.odd t u) h).2] at z
    change (↑((t-s)/2 : ℕ):ℝ)*j*v ≤ H
    linarith only [z]
  have width : ∀ s ∈ S.filter (fun t => k t = j), ∀ t ∈ S.filter (fun u => k u = j),
      (t:ℝ)-s ≤ (m:ℝ)*R := by
    intro s hs t ht
    obtain ⟨i,fi⟩ := mem_filter.mp hs
    obtain ⟨u,fu⟩ := mem_filter.mp ht
    have c := (abs_le.mp (good.gap i)).1
    have d := (abs_le.mp (good.gap u)).2
    rw [fi] at c
    rw [fu] at d
    calc
      _ ≤ 2*H / j := (le_div_iff₀ jr).mpr (by linarith only [c,d])
      _ = v*R := by unfold R; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil v) (by unfold R; positivity)
  have u := pack_window cover (fun s hs => good.odd s (mem_filter.mp hs).1) mp width
  calc
    _ ≤ (m:ℝ)*((A.filter (fun p => p.2=j)).card+1:ℝ) := by exact_mod_cast u
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one vp.le).le (by positivity)


lemma Good.block_log {x y H q r L Z : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (hh : 0 < H) (hr : 0 < r) (hq : 0 < q)
    (hl : 0 ≤ L) (hz : 0 < Z) (hzl : Real.log Z = L) (mul : M x y+H = Z*q)
    (big : ∀ s ∈ S, H < s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q)
    (j : ℕ) (hj : j ∈ S.image k) :
    (∑ s ∈ S with k s=j, Real.log (s:ℝ)) ≤ atom q r L j +
      ∑ p ∈ extras S k q r H with p.2=j, atom q r L p.2 := by
  have jp : 0 < j ∧ (j:ℝ) ≤ q := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact ⟨good.pos b hb,cut b hb⟩
  have jr : (0:ℝ) < j := by exact_mod_cast jp.1
  have lp := Real.log_nonneg ((one_le_div jr).mpr jp.2)
  have yp : 0 < q/j := by positivity
  calc
    _ ≤ ∑ _s ∈ S with k _s=j, (L+Real.log (q/j)) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hs,e⟩ := mem_filter.mp hs
      rw [← hzl,← Real.log_mul hz.ne' yp.ne', ← mul_div_assoc]
      apply Real.log_le_log (hh.trans (big s hs))
      have v := (abs_le.mp (good.gap hs)).2
      rw [e] at v
      exact (le_div_iff₀ jr).mpr (by linarith)
    _ = ((S.filter (fun s => k s = j)).card:ℝ) * (L+Real.log (q/j)) := by simp [mul_add]
    _ ≤ (r*Real.sqrt (q/j)+1)*(((extras S k q r H).filter
        (fun p => p.2 = j)).card+1:ℝ) * (L+Real.log (q/j)) :=
      mul_le_mul_of_nonneg_right (good.block_count hh hr hq hj) (by positivity)
    _ = atom q r L j + ∑ _p ∈ extras S k q r H with _p.2=j, atom q r L j := by
      rw [sum_const,nsmul_eq_mul]
      unfold atom
      ring
    _ = _ := by
      congr 1
      exact sum_congr rfl (fun _ hp => by rw [(mem_filter.mp hp).2])

theorem Good.raw {x y H q r L Z : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 0 < H) (hm : 1980*H ≤ M x y) (hr : 0 < r) (hq : 0 < q)
    (hl : 0 ≤ L) (hz : 0 < Z) (hzl : Real.log Z = L) (mul : M x y+H = Z*q)
    (big : ∀ s ∈ S, H < s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q)
    (eq : err x y H r * q < 1) :
    (∑ s ∈ S, Real.log (s:ℝ)) ≤ q*(r*(2*L+4)+L+1)+charge q r H (C x y) (err x y H r) L := by
  have mp : 0 < M x y := by linarith only [hh,hm]
  have cp : 0 < C x y := by unfold C; positivity
  have ep : 0 ≤ err x y H r := by unfold err; positivity
  have valid := good.extras_valid unique hx hh hm hr big cut
  have contained : ∀ p ∈ extras S k q r H, p.2 ∈ S.image k := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hi).1).1
  calc
    _ = ∑ j ∈ S.image k, ∑ s ∈ S with k s=j, Real.log (s:ℝ) :=
      (sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem k hs)
        (fun s => Real.log (s:ℝ))).symm
    _ ≤ ∑ j ∈ S.image k, (atom q r L j +
        ∑ p ∈ extras S k q r H with p.2=j, atom q r L p.2) :=
      sum_le_sum (good.block_log hh hr hq hl hz hzl mul big cut)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_fiberwise_of_maps_to contained]
      apply add_le_add _ (valid.weight hq hr hh cp ep eq hl)
      apply atom_head _ hq hr hl
      intro j hj
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      exact ⟨good.pos s hs,cut s hs⟩

end KanePacking
end

/- Source module PackWeight -/
section
namespace KanePacking
open Finset Real

lemma charge_norm {H B d lam R c E : ℝ} (hh : 0 < H) (hb : 0 < B) (hd : 0 < d)
    (hl : 0 < lam) (hr : 0 < R) (hc : 0 < c) (he : 0 ≤ E)
    (hL : 0 ≤ Real.log (B*H)) (cost : c0 lam R < B)
    (qa : Q H B d ≤ 1.001*d*H/B) (eq : E*Q H B d ≤ c0 lam R / B)
    (cq : c*Q H B d ≤ (1.002 / lam)/B) (ct : c*H / (R/d) = 1/(lam*R)) :
    let q := Q H B d
    let L := Real.log (B*H)
    let r := R/d
    (q*(r*(2*L+4)+L+1)+charge q r H c E L)/H ≤ bound8 H B d lam R := by
  let q := Q H B d
  let L := Real.log (B*H)
  let r := R/d
  let W := 1-c0 lam R/B
  have wp : 0 < W := sub_pos.mpr ((div_lt_one hb).mpr cost)
  have qt : 0 < q := by unfold q Q; positivity
  have rp : 0 < r := by unfold r; positivity
  have lp : 0 ≤ L := hL
  have le : W ≤ 1-E*q := sub_le_sub_left eq 1
  have den : 0 < 1-E*q := wp.trans_le le
  have f : (E+c)*q ≤ (c0 lam R+1.002/lam)/B := by
    rw [add_mul,add_div]
    exact add_le_add eq cq
  have base : q*(r*(2*L+4)+L+1)/H ≤ 1.001/B*(R*(2*L+4)+d*(L+1)) := by
    calc
      _ ≤ (1.001*d*H/B)*(r*(2*L+4)+L+1)/H := by gcongr
      _ = _ := by unfold r; field_simp; ring
  have a : 2/(1-E*q)*((E+c)*q)*(L+1+(2*L/3+4/9)/r) ≤
      2*(c0 lam R+1.002/lam)/(B*W)*(L+1+d/R*(2*L/3+4/9)) := by
    have e : (2*L/3+4/9)/r = d/R*(2*L/3+4/9) := by unfold r; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 2/W*((c0 lam R+1.002/lam)/B) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) wp le) f
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have b : 2/(1-E*q)*(c*H/r)*(2*L+4+(L+1)/r) ≤
      2.002/(lam*R*W)*(2*L+4+d*(L+1)/R) := by
    have e : (L+1)/r = d*(L+1)/R := by unfold r; field_simp
    rw [e, show c*H/r = 1/(lam*R) from ct]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 2/W*(1/(lam*R)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) wp le)
          (by positivity)
      _ = 2/(lam*R*W) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine le_trans ?_ (add_le_add (add_le_add base a) b)
  change (q*(r*(2*L+4)+L+1)+charge q r H c E L)/H ≤ _
  unfold charge
  exact le_of_eq (by field_simp; ring)

theorem pack8 {x y H B R : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (hx : 0 < x) (hh : 8500000 ≤ H) (hm : 1980*H ≤ M x y)
    (hb : 1 < B) (cut : ∀ s ∈ S, B*H < s)
    (hr : 0 < R) (cost : c0 (Lam x y H) R < B) :
    (∑ s ∈ S, Real.log (s:ℝ))/H ≤ bound8 H B (D x y H) (Lam x y H) R := by
  have h : 0 < H := by linarith
  have b : 0 < B := by linarith
  have mp : 0 < M x y := by linarith
  have cp : 0 < C x y := by unfold C; positivity
  obtain ⟨hd,hl,hc,_,_,dm⟩ := coord hx h mp
  have high : 1980 ≤ D x y H*H := by rw [dm]; exact (le_div_iff₀ h).mpr hm
  have uq : M x y+H = (B*H)*Q H B (D x y H) := by
    unfold Q
    rw [dm]
    field_simp
  have q : 0 < Q H B (D x y H) := by unfold Q; positivity
  have L : 0 ≤ Real.log (B*H) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hb.le (by linarith))
  have big : ∀ s ∈ S, H < s := fun s hs =>
    lt_trans (lt_mul_of_one_lt_left h hb) (cut s hs)
  have cq : ∀ s ∈ S, (k s:ℝ) ≤ Q H B (D x y H) :=
    fun s hs => good.cut hs b h (cut s hs).le
  obtain ⟨qa,ea,ca,ct⟩ := tail_cost b hd hl h hr high
  have ep : 0 ≤ err x y H (R / D x y H) := by unfold err; positivity
  have eq : err x y H (R/D x y H) * Q H B (D x y H) ≤ c0 (Lam x y H) R / B := by
    unfold err
    rw [hc,show ∀ z : ℝ, z*H/M x y = z/(D x y H*H) from
      fun z => by rw [dm]; field_simp]
    exact ea
  have small := eq.trans_lt ((div_lt_one b).mpr cost)
  have raw := good.raw unique hx h hm (by positivity) q L (show 0 < B*H by positivity)
    rfl uq big cq small
  apply (div_le_div_of_nonneg_right raw h.le).trans
  refine charge_norm h b hd hl hr cp ep L cost qa eq ?_ ?_
  · rw [← hc,mul_div_cancel_right₀ _ h.ne'] at ca
    exact ca
  · rwa [hc]

end KanePacking
end

/- Source module PackSplit -/
section
namespace KanePacking
open Real Finset

/-- Uniform upper bound above a given cut. -/
def PackLimit (x y H B u : ℝ) : Prop :=
  ∀ {S : Finset ℕ} {n k : ℕ → ℕ}, Good x y H S n k →
    Set.InjOn (fun s => (n s,k s)) (S : Set ℕ) → (∀ s ∈ S, B*H < s) →
    (∑ s ∈ S, Real.log (s:ℝ))/H ≤ u

namespace PackLimit
variable {x y H B R u v : ℝ} {J : ℕ}

lemma extend (h : PackLimit x y H B u) (uv : u ≤ v) : PackLimit x y H B v :=
  fun g e c => (h g e c).trans uv

lemma tail (hx : 0 < x) (hh : 8500000 ≤ H) (hm : 1980*H ≤ M x y)
    (hb : 1 < B) (hr : 0 < R) (cost : c0 (Lam x y H) R < B) :
    PackLimit x y H B (bound8 H B (D x y H) (Lam x y H) R) :=
  fun g e c => pack8 g e hx hh hm hb c hr cost

lemma strip (hx : 0 < x) (hh : 8500000 ≤ H) (hd : 1/2 ≤ D x y H) (hb : 8 ≤ B)
    (hj : 2 ≤ J) (hp : 2000 < P0 H B (D x y H))
    (narrow : ((J:ℝ)+2)^2 < 0.01 * P0 H B (D x y H))
    (hbig : 1 < H/Lam x y H+1/2)
    (rest : PackLimit x y H (2*B) u) :
    PackLimit x y H B (bound16 H B (D x y H) (Lam x y H) J + u) := by
  classical
  intro S n k good unique cut
  let p : ℕ → Prop := fun s => (s:ℝ) ≤ 2*B*H
  let T := S.filter p
  let U := S.filter (fun s => ¬ p s)
  have sub : ∀ A ⊆ S, Good x y H A n k := fun _ h =>
    ⟨fun s hs => good.odd s (h hs),fun s hs => good.pos s (h hs),
      fun s hs => good.left s (h hs),fun s hs => good.right s (h hs)⟩
  have ti : T ⊆ S := filter_subset _ _
  have ui : U ⊆ S := filter_subset _ _
  have a := pack16 (sub T ti) (unique.mono (fun _ hi => ti hi))
    hx hh hd hb (fun s hs => cut s (ti hs)) (fun _ hs => (mem_filter.mp hs).2)
    hj hp narrow hbig
  have b := rest (sub U ui) (unique.mono (fun _ hi => ui hi))
    (fun _ hs => lt_of_not_ge (mem_filter.mp hs).2)
  rw [← sum_filter_add_sum_filter_not S p,add_div]
  exact add_le_add a b

end PackLimit
end KanePacking
end

/- Source module LowerPsi -/
section
/-! A period-30 upper bound for Chebyshev's psi function. -/
namespace KanePacking
open Real Finset
open scoped ArithmeticFunction

lemma divisor_sum {k N : ℕ} (hk : k ≠ 0) (cap : k ≤ N) :
    ∑ i ∈ Ioc 0 N, (if i ∣ k then Λ i else 0) = log k := by
  rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
  congr 1
  ext i
  simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,hk⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hk),
       (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h.1).trans cap⟩,h.1⟩⟩

lemma factorial_sum {n N : ℕ} (cap : n ≤ N) :
    log n.factorial = ∑ i ∈ Ioc 0 N, ((n/i:ℕ):ℝ)*Λ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
      ih (by omega), ← divisor_sum (Nat.succ_ne_zero n) cap, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∣ n+1
    · rw [if_pos h, Nat.succ_div_of_dvd h, Nat.cast_add, Nat.cast_one]
      ring
    · rw [if_neg h, Nat.succ_div_of_not_dvd h, zero_add]

lemma coeff30 (m : ℕ) : m/2 + m/3 + m/5 ≤ m + m/30 := by
  omega

lemma small30 (m : ℕ) (l : 1 ≤ m) (u : m < 6) :
    m/2 + m/3 + m/5 + 1 ≤ m + m/30 := by
  interval_cases m <;> decide

lemma change_div (n d i : ℕ) : n / d / i = n / i / d := by
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_div_eq_div_mul]

lemma cheby_step (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi (↑(n/6:ℕ)) ≤
      log n.factorial + log (n/30).factorial -
      (log (n/2).factorial + log (n/3).factorial + log (n/5).factorial) := by
  have eq : Ioc 0 (n/6) = (Ioc 0 n).filter (fun i => i ≤ n/6) := by
    ext i
    simp only [mem_filter,mem_Ioc]
    omega
  rw [Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast,eq,sum_filter,
    factorial_sum le_rfl,factorial_sum (Nat.div_le_self n 30),
    factorial_sum (Nat.div_le_self n 2),factorial_sum (Nat.div_le_self n 3),
    factorial_sum (Nat.div_le_self n 5),← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨pi,le⟩ := mem_Ioc.mp hi
  rw [change_div n 30,change_div n 2,change_div n 3,change_div n 5,
    ← add_mul,← add_mul,← add_mul,← sub_mul]
  by_cases c : i ≤ n/6
  · rw [if_pos c,sub_self]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast coeff30 (n/i)))
      ArithmeticFunction.vonMangoldt_nonneg
  rw [if_neg c,sub_zero]
  have high : n/i < 6 := by
    rw [Nat.div_lt_iff_lt_mul pi]
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp (lt_of_not_ge c)
  have low : 1 ≤ n/i := Nat.div_pos le pi
  have j := small30 (n/i) low high
  generalize n/i = m at j ⊢
  refine le_trans (le_of_eq (one_mul (Λ i)).symm) ?_
  apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
  rw [le_sub_iff_add_le']
  exact_mod_cast j

end KanePacking
end

/- Source module LowerStirling -/
section
/-! Elementary, explicit log-factorial bounds by comparison of two logarithms. -/
noncomputable section
namespace KanePacking
open Real

def prim (x : ℝ) := x*log x-x

lemma tangent {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    x*(log y-log x) ≤ y-x := by
  have m := log_le_sub_one_of_pos (div_pos yp xp)
  rw [log_div yp.ne' xp.ne'] at m
  refine (mul_le_mul_of_nonneg_left m xp.le).trans_eq ?_
  field_simp

lemma prim_bounds {x y : ℝ} (xp : 0 < x) (yp : 0 < y) :
    (y-x)*log x ≤ prim y-prim x ∧ prim y-prim x ≤ (y-x)*log y := by
  unfold prim
  constructor
  · linarith only [tangent yp xp]
  · linarith only [tangent xp yp]

lemma lf_nat {n : ℕ} (h : 1 ≤ n) :
    prim n + 1 ≤ log n.factorial ∧ log n.factorial ≤ prim n + 1 + log n := by
  induction n,h using Nat.le_induction with
  | base => simp [prim]
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
      Nat.cast_succ]
    obtain ⟨l,r⟩ := prim_bounds (show 0 < (n:ℝ) by positivity)
      (show 0 < (n:ℝ)+1 by positivity)
    rw [add_sub_cancel_left,one_mul] at l r
    constructor
    · linarith only [ih.1,r]
    · linarith only [ih.2,l]

lemma lf_floor {x : ℝ} (h : 1 ≤ x) :
    prim x - log x ≤ log ⌊x⌋₊.factorial ∧
    log ⌊x⌋₊.factorial ≤ prim x + 1 + log x := by
  have h1 := (Nat.one_le_floor_iff x).mpr h
  have n1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  have n0 := zero_lt_one.trans_le n1
  have x0 := zero_lt_one.trans_le h
  have l := Nat.floor_le x0.le
  have u := Nat.lt_floor_add_one x
  have lb := log_nonneg n1
  have ub := log_nonneg h
  have m := log_le_log n0 l
  have g := lf_nat h1
  have b := prim_bounds n0 x0
  have q : 0 ≤ (x - ⌊x⌋₊) * log ⌊x⌋₊ := mul_nonneg (sub_nonneg.mpr l) lb
  have r : (x - ⌊x⌋₊) * log x ≤ 1 * log x :=
    mul_le_mul_of_nonneg_right (by linarith only [u]) ub
  constructor
  · linarith only [b.2,r,g.1]
  · linarith only [b.1,q,g.2,m]

lemma lf_div {n d : ℕ} (h : d ≤ n) (p : 0 < d) :
    prim ((n:ℝ)/d) - log n ≤ log (n/d).factorial ∧
    log (n/d).factorial ≤ prim ((n:ℝ)/d) + 1 + log n := by
  have hp : (0:ℝ) < d := by exact_mod_cast p
  have hd : (1:ℝ) ≤ d := by exact_mod_cast p
  have a : (1:ℝ) ≤ (n:ℝ)/d := (one_le_div hp).mpr (by exact_mod_cast h)
  have m := log_le_log (zero_lt_one.trans_le a) (div_le_self (Nat.cast_nonneg n) hd)
  have lt := lf_floor a
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at lt
  exact ⟨le_trans (sub_le_sub_left m _) lt.1,lt.2.trans (by gcongr)⟩

lemma base_log : 15.95 < log 8500000 ∧ log 8500000 < 16 := by
  have g := tangent (show (0:ℝ) < 8500000 by norm_num) (show (0:ℝ)<2^23 by norm_num)
  have h := tangent (show (0:ℝ)<2^23 by norm_num) (show (0:ℝ) < 8500000 by norm_num)
  rw [log_pow] at g h
  norm_num only [Nat.cast_ofNat] at g h
  constructor
  · linarith only [g,log_two_gt_d9]
  · linarith only [h,log_two_lt_d9]

lemma log_large {x : ℝ} (hx : 8500000 ≤ x) :
    15.95 < log x ∧ log x ≤ 16 * √(x/8500000) ∧ 1 ≤ √(x/8500000) := by
  have px : 0 < x := by linarith
  have a := log_le_log (by norm_num) hx
  have b : 1 ≤ √(x/8500000) := by
    apply Real.one_le_sqrt.mpr
    rw [one_le_div (by norm_num)]
    exact hx
  have k := log_le_sub_one_of_pos (show 0 < √(x/8500000) by positivity)
  rw [log_sqrt (by positivity),log_div px.ne' (by norm_num)] at k
  exact ⟨base_log.1.trans_le a,by linarith only [b,k,base_log.2],b⟩

lemma square_large {x : ℝ} (hx : 8500000 ≤ x) :
    (log x)^2 ≤ 0.000031*x ∧ 30*(1+log x)^2 ≤ 0.002*x := by
  have px : 0 < x := by linarith
  obtain ⟨g,k,l⟩ := log_large hx
  have a := pow_le_pow_left₀ (by linarith only [g] : 0 ≤ log x) k 2
  have b := pow_le_pow_left₀ (by linarith only [g] : 0 ≤ 1 + log x)
    (show 1+log x ≤ 17 * √(x/8500000) by linarith only [k,l]) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at a b
  exact ⟨by linarith only [a,hx],by linarith only [b,hx]⟩

end KanePacking
end
end

/- Source module LowerCheby -/
section
/-! An explicit elementary upper bound for prime-power mass. -/
namespace KanePacking
open Real Finset

lemma main_term {x : ℝ} (xp : 0 < x) :
    prim x + prim (x/30) - (prim (x/2) + prim (x/3) + prim (x/5)) ≤
    0.9216*x := by
  have id : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ)=2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  have val : log 2/2 + log 3/3 + log 5/5 - log 30/30 ≤ 0.9216 := by
    linarith only [id,log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]
  unfold prim
  rw [log_div xp.ne' (by norm_num : (30:ℝ) ≠ 0),
    log_div xp.ne' (by norm_num : (2:ℝ) ≠ 0), log_div xp.ne' (by norm_num : (3:ℝ) ≠ 0),
    log_div xp.ne' (by norm_num : (5:ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_right val xp.le]

lemma psi_step {n : ℕ} (low : 30 ≤ n) :
    Chebyshev.psi n ≤ Chebyshev.psi (↑(n/6:ℕ)) + 0.9216*n + 2 + 5*log n := by
  have a := (lf_nat (n:=n) (by omega)).2
  have b := (lf_div low (by decide)).2
  have c := (lf_div (n:=n) (d:=2) (by omega) (by decide)).1
  have d := (lf_div (n:=n) (d:=3) (by omega) (by decide)).1
  have e := (lf_div (n:=n) (d:=5) (by omega) (by decide)).1
  norm_num only [Nat.cast_ofNat] at b c d e
  linarith only [a,b,c,d,e,cheby_step n,main_term (show 0 < (n:ℝ) by positivity)]

lemma psi_iter (n : ℕ) :
    Chebyshev.psi n ≤ 1.106*n + 30*(1+log n)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h]
    have ln : 0 ≤ log n := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    by_cases small : n < 30
    · have pc : (Nat.primeCounting n:ℝ) ≤ 30 := by
        exact_mod_cast (Nat.monotone_primeCounting small.le).trans
          (show Nat.primeCounting 30 ≤ 30 by decide)
      refine (Chebyshev.psi_le_primeCounting_mul_log n).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right pc ln,ln,sq_nonneg (log n),Nat.cast_nonneg (α:=ℝ) n]
    have g := psi_step (show 30 ≤ n by omega)
    have j := ih (n/6) (by omega)
    have p : 1 ≤ (↑(n/6:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n/6 by omega)
    have r : 6 * (↑(n/6:ℕ):ℝ) ≤ n := by exact_mod_cast (show 6*(n/6) ≤ n by omega)
    have m := log_le_log (by positivity) r
    rw [log_mul (by norm_num) (by positivity),show log 6 = log 2 + log 3 by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num] at m
    have s : 1+log (↑(n/6:ℕ):ℝ) ≤ log n := by
      linarith only [m,log_two_gt_d9,log_three_gt_d9]
    have ss := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg p)) s 2
    linarith only [ss,ln,j,r,g,Nat.cast_nonneg (α:=ℝ) n]

theorem psi_nat {n : ℕ} (h : 8500000 ≤ n) : Chebyshev.psi n ≤ 1.108*n := by
  have l := square_large (show (8500000:ℝ) ≤ n by exact_mod_cast h)
  linarith only [l.2,psi_iter n]

theorem psi_real {x : ℝ} (h : 8500000 ≤ x) : Chebyshev.psi x ≤ 1.108*x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have u : 8500000 ≤ ⌊x⌋₊ := (Nat.le_floor (by exact_mod_cast h))
  exact (psi_nat u).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

end KanePacking
end

/- Source module LowerVal -/
section
/-!
A uniform affine refinement of the binary deficit bound using just
four terms of Legendre's formula. No varying digit-sum estimate is needed.
-/
namespace KanePacking
open Finset Real KaneProjection

lemma valuation_floor (K : ℕ) :
    15*K ≤ 16*K.factorial.factorization 2 + 49 := by
  let b := Nat.log 2 K + 5
  rw [Nat.factorization_factorial Nat.prime_two (show Nat.log 2 K < b by unfold b;omega)]
  have lg : ∑ i ∈ Ico 1 5, K/2^i ≤ ∑ i ∈ Ico 1 b, K/2^i := by
    refine sum_le_sum_of_subset ?_
    intro i hi
    simp only [mem_Ico,b] at hi ⊢
    omega
  rw [show Ico 1 5 = ({1,2,3,4}:Finset ℕ) by decide] at lg
  norm_num at lg
  omega

lemma log_floor {w : ℕ} (pw : 0 < w) :
    0.693 * (Nat.log 2 w : ℝ) ≤ log w := by
  have b := Nat.pow_log_le_self 2 pw.ne'
  have a := log_le_log (by positivity) (show (2:ℝ)^Nat.log 2 w ≤ w by exact_mod_cast b)
  rw [log_pow,mul_comm] at a
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg _)) a

lemma deficit_affine {c H w h : ℕ} (hw : h ≤ w) (pw : 0 < w) (hs : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) :
    15*((H:ℝ) - h) ≤ 23.1*log w + 49 := by
  have d : (H-h).factorial ∣ w.choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at eq
    obtain ⟨k,hk⟩ := Nat.factorial_mul_factorial_dvd_factorial hs
    rw [hk,mul_assoc,mul_assoc] at eq
    rw [← Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) eq]
    exact dvd_mul_right _ _
  have v := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.choose_ne_zero hw)).mpr d 2
  have j : 15*(H-h) ≤ 16*Nat.log 2 w+49 :=
    (valuation_floor _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (v.trans Nat.factorization_choose_le_log)) _)
  have k : 15*((H:ℝ) - h) ≤ 16*(Nat.log 2 w:ℝ) + 49 := by
    rw [← Nat.cast_sub hs]
    exact_mod_cast j
  linarith only [k,log_floor pw,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 w)]

lemma two_slopes {W K : ℝ} (l : 15.95 ≤ W) (b : 15*K ≤ 23.1*W + 49) :
    K ≤ 1.75*W ∧ (29.9 ≤ W → K ≤ 1.65*W) := by
  constructor
  · linarith only [l,b]
  · intro h
    linarith only [h,b]

end KanePacking
end

/- Source module LowerGeom -/
section
/-! Elementary scalar inputs and the first bound on the relative displacement. -/
namespace KanePacking
open Real

structure Setup (H h z c w G : ℝ) : Prop where
  base : 8500000 ≤ H
  left : 2 ≤ z
  identity : c+1 = z+H
  sep : c+h ≤ w
  right : w+1 = z+G
  short : 0 < h
  drop : h+2 ≤ H
  cube : 4*z*log z ≤ H^3
  logc : log c ≤ 3*log H
  raw : log w ≤ log 2+(4*log H+2)*log c
  binary : 15*(H-h) ≤ 23.1*log w+49
  fit : h*log w ≤ H*log c
  step : h*(w-c) ≤ (H-h)*log c*w
  far : H*log z ≤ h*log w
  diff : log z-log H ≤ 2.12+2*(log G-log H)

structure Early (H h z c w G : ℝ) : Prop where
  scale : 15.95 < log H
  hw : log H ≤ log w
  close : 0.999*H ≤ h
  height : log w ≤ 3.01*log H
  gap : G*H ≤ 33*w*(log H)^2
  near : w ≤ 1.002*z
  left : 5 < log z-log H
  move : 3*H ≤ G

theorem early {H h z c w G : ℝ} (b : Setup H h z c w G) :
    Early H h z c w G := by
  have hp : 0 < H := by linarith only [b.base]
  have hc : H ≤ c := by linarith only [b.identity,b.left]
  have cp := hp.trans_le hc
  have cw : c ≤ w := by linarith only [b.short,b.sep]
  have wp := cp.trans_le cw
  have zp : 0 < z := by linarith only [b.left]
  have gp : 0 < G := by linarith only [b.right,b.identity,cw,hp]
  have big := (log_large b.base).1
  have room := (square_large b.base).1
  have hw := log_le_log hp (hc.trans cw)
  have lc := log_nonneg (by linarith only [b.base,hc] : 1 ≤ c)
  have lw : 0 ≤ log w := by linarith only [big,hw]
  have lt : 0 ≤ log H := by linarith only [big]
  have slope := (two_slopes (big.le.trans hw) b.binary).1
  have rough : log w ≤ 13*(log H)^2 := by
    nlinarith only [b.raw,big,log_two_lt_d9,
      mul_le_mul_of_nonneg_left b.logc (show 0 ≤ 4*log H+2 by positivity)]
  have close : 0.999*H ≤ h := by linarith only [rough,room,slope,hp]
  have height : log w ≤ 3.01*log H := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [b.fit,mul_le_mul_of_nonneg_right close lw,
      mul_le_mul_of_nonneg_left b.logc hp.le,mul_nonneg hp.le lt]
  have g1 : G*H ≤ 2.02*(w-c)*h := by
    have g0 : G ≤ 2.003*(w-c) := by linarith only [b.right,b.identity,close,b.sep,hp]
    have h0 : H ≤ 1.002*h := by linarith only [close,hp]
    have pos : 0 ≤ w-c := sub_nonneg.mpr cw
    linarith only [mul_le_mul g0 h0 hp.le (by positivity),mul_nonneg pos b.short.le]
  have g2 : G*H ≤ 33*w*(log H)^2 := by
    have km := mul_le_mul (slope.trans (mul_le_mul_of_nonneg_left height
      (by norm_num : (0:ℝ) ≤ 1.75))) b.logc lc (by positivity)
    linarith only [g1,b.step,mul_le_mul_of_nonneg_right km wp.le,
      show 0 ≤ w*(log H)^2 by positivity]
  have near : w ≤ 1.002*z := by
    have k : G ≤ 0.0011*w := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [g2,mul_le_mul_of_nonneg_left room wp.le,mul_pos wp hp]
    linarith only [b.right,k,zp]
  have zbig : 256*H ≤ z := by
    have k : G ≤ 0.0011*z := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [g2,mul_le_mul_of_nonneg_left room wp.le,
        mul_le_mul_of_nonneg_right near hp.le,mul_pos zp hp]
    linarith only [b.right,b.identity,b.sep,k,hp,b.short]
  have left : 5 < log z-log H := by
    have m := log_le_log (by positivity) zbig
    rw [log_mul (by norm_num) hp.ne',show (256:ℝ)=2^8 by norm_num,log_pow] at m
    norm_num only [Nat.cast_ofNat] at m
    linarith only [m,log_two_gt_d9]
  have move : 3*H ≤ G := by
    apply (log_le_log_iff (by positivity) gp).mp
    rw [log_mul (by norm_num) hp.ne']
    linarith only [b.diff,left,log_three_lt_d9]
  exact ⟨big,hw,close,height,g2,near,left,move⟩

end KanePacking
end

/- Source module LowerWide -/
section
/-! Combining the difference count with a displacement estimate. -/
namespace KanePacking
open Real

lemma move_by {H h z c w G t : ℝ} (b : Setup H h z c w G)
    (e : Early H h z c w G) (tp : 0 < t) (slope : H-h ≤ t * log w) :
    (G-H)*H ≤ 1.006*t*(log z)^2*z := by
  have hp : 0 < H := by linarith only [b.base]
  have hc : H ≤ c := by linarith only [b.identity,b.left]
  have cp := hp.trans_le hc
  have cw : c ≤ w := by linarith only [b.short,b.sep]
  have wp := cp.trans_le cw
  have zp : 0 < z := by linarith only [b.left]
  have lc := log_nonneg (by linarith only [b.base,hc] : 1 ≤ c)
  have wc := log_le_log cp cw
  have lz : 20 ≤ log z := by linarith only [e.left,e.scale]
  have pz : 0 ≤ log z := by linarith only [lz]
  have l : log w ≤ 1.001 * log z := by
    have j := tangent zp wp
    apply le_of_mul_le_mul_left _ zp
    linarith only [j,e.near,mul_le_mul_of_nonneg_left lz zp.le,zp]
  have q : 0.999*((G-H)*H) ≤ h*(w-c) := by
    linarith only [mul_le_mul_of_nonneg_right e.close (sub_nonneg.mpr cw),
      congrArg (fun r : ℝ => H*r) (show G-H=w-c by linarith only [b.right,b.identity])]
  have p : (H-h)*log c ≤ (t * (1.001 * log z)) * (1.001 * log z) :=
    mul_le_mul (slope.trans (mul_le_mul_of_nonneg_left l tp.le)) (wc.trans l) lc
      (by positivity)
  have r := mul_le_mul p e.near wp.le (by positivity)
  linarith only [q,r,b.step,show 0 ≤ t*(log z)^2*z by positivity]

lemma log_thirty : log 30 < 3.41 := by
  rw [show (30:ℝ)=2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]

lemma wide_log {H h z c w G : ℝ} (b : Setup H h z c w G)
    (e : Early H h z c w G) : 2*log H-2 < log z := by
  have hp : 0 < H := by linarith only [b.base]
  have zp : 0 < z := by linarith only [b.left]
  have gp : 0 < G := by linarith only [e.move,hp]
  have lz : 0 < log z := by linarith only [e.left,e.scale]
  have v := move_by b e (by norm_num : (0:ℝ) < 1.75)
    (two_slopes (e.scale.le.trans e.hw) b.binary).1
  have up : G*H ≤ 2.65*(log z)^2*z := by
    linarith only [v,mul_le_mul_of_nonneg_right e.move hp.le,
      show 0 ≤ (log z)^2*z by positivity]
  have g := log_le_log (by positivity) up
  rw [log_mul gp.ne' hp.ne',log_mul (by positivity) zp.ne',
    log_mul (by norm_num) (by positivity), log_pow] at g
  norm_num only [Nat.cast_ofNat] at g
  have l : log 2.65 < 1 := (log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith only [exp_one_gt_d9])
  have y := tangent (show (0:ℝ)<30 by norm_num) lz
  linarith only [g,y,b.diff,e.scale,l,log_thirty]

theorem wide {H h z c w G : ℝ} (b : Setup H h z c w G) :
    2*log H-2 < log z ∧ 256*H ≤ G ∧
    524288*H ≤ z ∧ (G-H)*H ≤ 1.67*(log z)^2*z := by
  have hp : 0 < H := by linarith only [b.base]
  have zp : 0 < z := by linarith only [b.left]
  have e := early b
  have gp : 0 < G := by linarith only [e.move,hp]
  have l := wide_log b e
  have gh : 256*H ≤ G := by
    apply (log_le_log_iff (by positivity) gp).mp
    rw [show (256:ℝ) = 2^8 by norm_num,log_mul (by norm_num) hp.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [b.diff,l,log_two_lt_d9,e.scale]
  have zh : 524288*H ≤ z := by
    apply (log_le_log_iff (by positivity) zp).mp
    rw [show (524288:ℝ) = 2^19 by norm_num,log_mul (by norm_num) hp.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [l,log_two_lt_d9,e.scale]
  have zw := log_le_log zp (show z ≤ w by linarith only [b.right,gh,b.base])
  have slope := (two_slopes (e.scale.le.trans e.hw) b.binary).2
    (by linarith only [l,zw,e.scale])
  have up := move_by b e (by norm_num : (0:ℝ) < 1.65) slope
  exact ⟨l,gh,zh,by linarith only [up,show 0 ≤ (log z)^2*z by positivity]⟩

end KanePacking
end

/- Source module LowerScales -/
section
/-! From the original midpoint geometry to dimensionless bounds. -/
noncomputable section
namespace KanePacking
open Real

def ratioY (x H : ℝ) := x/H^2

structure Scales (x y H X : ℝ) : Prop where
  base : 8500000 ≤ H
  logH : 15.95 < log H
  high : H < x
  gap : 255*H ≤ M x y
  width : M x y ≤ 0.001*x
  upper : Lam x y H ≤ 15.2*(log H)^2
  lower : 1.988*(log H+X) ≤ Lam x y H
  strong : 54 < Lam x y H
  top : D x y H ≤ 1.28*log H
  linked : D x y H*(log H+X) ≤ 0.251 * Lam x y H
  initial : log H-2 < X
  ybound : log H+log (ratioY x H)-0.001 ≤ X
  ylower : -2 ≤ log (ratioY x H)

lemma move_lower {H h z c w G : ℝ} (b : Setup H h z c w G) :
    2*z*log z ≤ H*G := by
  have hp : 0 < H := by linarith only [b.base]
  have zp : 0 < z := by linarith only [b.left]
  have wp : 0 < w := by linarith only [b.short,b.sep,b.left,b.identity,hp]
  have lz := log_nonneg (show 1 ≤ z by linarith only [b.left])
  have y := tangent zp wp
  have z1 : 2*log z ≤ h*(log w-log z) := by
    linarith only [b.far,mul_le_mul_of_nonneg_right b.drop lz]
  have d : h*(w-z) ≤ H*G :=
    mul_le_mul (by linarith only [b.drop]) (by linarith only [b.right])
      (by linarith only [b.identity,b.sep,b.base,b.short]) hp.le
  linarith only [mul_le_mul_of_nonneg_left z1 zp.le,mul_le_mul_of_nonneg_left y b.short.le,d]

lemma lam_bounds {H h z c w G x y : ℝ} (b : Setup H h z c w G)
    (hx : x = z + (H-1)/2) (hy : y = w-(h-1)/2) :
    H < x ∧ z ≤ x ∧ x ≤ 1.000001*z ∧ 255*H ≤ M x y ∧
    1.988*log z ≤ Lam x y H ∧ Lam x y H ≤ 1.68*(log z)^2 := by
  obtain ⟨l,gh,zh,disp⟩ := wide b
  have hp : 0 < H := by linarith only [b.base]
  have zp : 0 < z := by linarith only [b.left]
  have z₀ : z ≤ x := by linarith only [hx,b.base]
  have xp := zp.trans_le z₀
  have z₁ : x ≤ 1.000001*z := by linarith only [hx,zh,hp]
  have lz := log_nonneg (show 1 ≤ z by linarith only [b.left])
  have id : M x y = G-(H+h)/2 := by
    unfold M
    linarith only [hx,hy,b.right]
  have mg : 0.996*G ≤ M x y := by linarith only [id,gh,b.drop,hp]
  have m1 : 255*H ≤ M x y := by linarith only [id,gh,b.drop]
  have m2 : M x y ≤ 1.005*(G-H) := by linarith only [id,gh,b.short,hp]
  refine ⟨by linarith only [z₀,zh,hp],z₀,z₁,m1,?_,?_⟩
  · unfold Lam
    rw [le_div_iff₀ xp]
    linarith only [mul_le_mul_of_nonneg_right z₁ lz,move_lower b,
      mul_le_mul_of_nonneg_right mg hp.le,mul_nonneg zp.le lz]
  unfold Lam
  rw [div_le_iff₀ xp]
  linarith only [mul_le_mul_of_nonneg_right m2 hp.le,disp,
    mul_le_mul_of_nonneg_right z₀ (sq_nonneg (log z)),
    mul_nonneg zp.le (sq_nonneg (log z))]

lemma ratio_identity {x y H : ℝ} (p : 0 < H) (q : 0 < x) :
    D x y H * H = ratioY x H * Lam x y H := by
  unfold D ratioY Lam
  field_simp

end KanePacking
end
end

/- Source module QuotCore -/
section
namespace KanePacking

noncomputable def quotP (x y H : ℝ) : ℝ := H*(M x y+2*x)/((M x y)^2-H^2)
noncomputable def quotR (x y H : ℝ) : ℝ := H*(M x y+H)/(2*(x-H/2))
noncomputable def quotQ (x y H B : ℝ) : ℝ := (M x y+H)/(B*H)

namespace QuotBounds

open Finset Real

structure Data (x y H B : ℝ) (S : Finset ℕ) (n k : ℕ → ℕ) : Prop where
  good : Good x y H S n k
  cond : ∀ s ∈ S, 0 < n s ∧ B*H < (s:ℝ)
  hB : 1 ≤ B
  hH : 8500000 ≤ H
  hM : 200*H < M x y
  hx : H < x

variable {x y H B : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
         {s t i j : ℕ}

lemma Data.bh (d : Data x y H B S n k) : 1 ≤ B*H := by
  linarith only [d.hH,mul_le_mul_of_nonneg_right d.hB (show 0 ≤ H by linarith only [d.hH])]

lemma Data.total (d : Data x y H B S n k) : 1 ≤ M x y+H := by
  linarith only [d.hM,d.hH]

lemma Data.P (d : Data x y H B S n k) : 0 < quotP x y H := by
  have p : 0 < H := by linarith only [d.hH]
  have m : 0 < M x y := by linarith only [d.hM,p]
  have u := p.trans d.hx
  have v : 0 < M x y - H := by linarith only [d.hM,p]
  unfold quotP
  rw [sq_sub_sq]
  positivity

lemma Data.R (d : Data x y H B S n k) : 0 < quotR x y H := by
  have p : 0 < H := by linarith only [d.hH]
  have m : 0 < M x y + H := by linarith only [d.total]
  have u : 0 < x-H/2 := by linarith only [d.hx,p]
  unfold quotR
  positivity

lemma Data.Q (d : Data x y H B S n k) : 0 < quotQ x y H B :=
  div_pos (zero_lt_one.trans_le d.total) (zero_lt_one.trans_le d.bh)

lemma Data.point (d : Data x y H B S n k) (sS : s ∈ S) :
    0 < (s:ℝ) ∧ 1 ≤ (k s:ℝ) ∧ (k s:ℝ)*s ≤ M x y+H ∧
    (k s:ℝ) ≤ quotQ x y H B ∧ log (s:ℝ) ≤ log (M x y+H)-log (k s) := by
  have p : 0 < (s:ℝ) := by linarith only [(d.cond s sS).2,d.bh]
  have kp : (1:ℝ) ≤ k s := by exact_mod_cast (show 1 ≤ k s from d.good.pos s sS)
  have q : 0 < (k s:ℝ) := by linarith only [kp]
  have gap : (k s:ℝ)*s ≤ M x y + H := by linarith only [(abs_le.mp (d.good.gap sS)).2]
  refine ⟨p,kp,gap,?_,?_⟩
  · exact (le_div_iff₀ (zero_lt_one.trans_le d.bh)).mpr
      ((mul_le_mul_of_nonneg_left (d.cond s sS).2.le q.le).trans gap)
  have e := log_le_log (mul_pos q p) gap
  rw [log_mul q.ne' p.ne'] at e
  linarith only [e]

lemma Data.bounds (d : Data x y H B S n k) (sS : s ∈ S) (e : k s = j) :
    (j:ℝ)*(x-H/2)/(M x y+H) ≤ n s ∧ (n s:ℝ) ≤ j*(x+H/2)/(M x y-H) := by
  subst j
  have f := abs_le.mp (d.good.gap sS)
  have g := abs_le.mp (d.good.left s sS)
  have np : 0 ≤ (n s:ℝ) := by positivity
  have kp : 0 ≤ (k s:ℝ) := by positivity
  constructor
  · apply (div_le_iff₀ (zero_lt_one.trans_le d.total)).mpr
    linarith only [mul_le_mul_of_nonneg_left f.2 np,mul_le_mul_of_nonneg_left g.1 kp]
  apply (le_div_iff₀ (show 0 < M x y-H by linarith only [d.hM,d.hH])).mpr
  linarith only [mul_le_mul_of_nonneg_left f.1 np,mul_le_mul_of_nonneg_left g.2 kp]

lemma Data.diam (d : Data x y H B S n k) (sS : s ∈ S) (tS : t ∈ S)
    (a : k s = j) (b : k t = j) : (n s:ℝ)-n t ≤ quotP x y H*j := by
  refine (sub_le_sub (d.bounds sS a).2 (d.bounds tS b).1).trans (le_of_eq ?_)
  have l := zero_lt_one.trans_le d.total
  have r : 0 < M x y-H := by linarith only [d.hH,d.hM]
  unfold quotP
  rw [sq_sub_sq]
  field_simp
  ring

lemma Data.spacing (d : Data x y H B S n k) (sS : s ∈ S) (tS : t ∈ S)
    (e : n s = n t) (a : k s = j) : ((s/2:ℕ):ℝ) - (↑(t/2:ℕ):ℝ) ≤ quotR x y H / j := by
  have oddhalf : ∀ v : ℕ, Odd v → (v:ℝ) = 2*(↑(v/2:ℕ):ℝ)+1 := by
    rintro v ⟨m,em⟩
    exact_mod_cast (show v = 2*(v/2)+1 by omega)
  have l := (abs_le.mp (d.good.left s sS)).2
  have r := (abs_le.mp (d.good.left t tS)).1
  rw [← e] at r
  rw [oddhalf s (d.good.odd s sS)] at l
  rw [oddhalf t (d.good.odd t tS)] at r
  have np : 0 < (n s:ℝ) := by exact_mod_cast (d.cond s sS).1
  have jp : 0 < (j:ℝ) := by rw [←a]; exact_mod_cast (d.good.pos s sS)
  have xp : 0 < x-H/2 := by linarith only [d.hH,d.hx]
  have h : 0 < H := by linarith only [d.hH]
  have u := zero_lt_one.trans_le d.total
  calc
    _ ≤ H/(2*n s) := by apply (le_div_iff₀ (by positivity : 0 < 2*(n s:ℝ))).mpr; linarith only [l,r]
    _ ≤ H/(2*((j:ℝ)*(x-H/2)/(M x y+H))) :=
      div_le_div_of_nonneg_left h.le (by positivity)
        (mul_le_mul_of_nonneg_left (d.bounds sS a).1 (by norm_num))
    _ = _ := by unfold quotR; field_simp

end QuotBounds
end KanePacking
end

/- Source module LowerCoeff -/
section
/-! Uniform comparison of the quotient lengths with the midpoint scales. -/
noncomputable section
namespace KanePacking
open Real

def pRatio (x y H : ℝ) := quotP x y H * (M x y+H) / (2*H^2)

lemma ratio_lam {x y H : ℝ} (hx : 0 < x) (hp : 0 < H) (hm : H < M x y) :
    pRatio x y H * Lam x y H =
      (M x y+2*x)/(2*x) * (M x y / (M x y-H)) := by
  unfold pRatio quotP Lam
  have mp := hp.trans hm
  have d := sub_pos.mpr hm
  rw [sq_sub_sq]
  field_simp

lemma ratio_r {x y H : ℝ} (hx : 0 < x) (hp : 0 < H) (hc : H < x) (hm : H < M x y) :
    quotR x y H = Lam x y H / 2 * ((M x y+H)/M x y) * (x/(x-H/2)) := by
  unfold quotR Lam
  have mp := hp.trans hm
  have d : 0 < x-H/2 := by linarith only [hc,hp]
  field_simp

structure Costs (x y H : ℝ) : Prop where
  p_pos : 0 < pRatio x y H
  p_cap : pRatio x y H * Lam x y H ≤ 1.005
  p_small : pRatio x y H ≤ 0.019
  r_pos : 0 < quotR x y H
  r_cap : quotR x y H ≤ 0.503 * Lam x y H
  both : pRatio x y H * quotR x y H ≤ 0.506

lemma costs {x y H X : ℝ} (v : Scales x y H X) : Costs x y H := by
  have hp : 0 < H := by linarith only [v.base]
  have xp := hp.trans v.high
  have hm : H < M x y := by linarith only [v.gap,hp]
  have mp := hp.trans hm
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have d := sub_pos.mpr hm
  have hx : 0 < x-H/2 := by linarith only [v.high,hp]
  have pc : 0 < pRatio x y H := by
    unfold pRatio quotP
    rw [sq_sub_sq]
    positivity
  have rc : 0 < quotR x y H := by unfold quotR; positivity
  have c : pRatio x y H * Lam x y H ≤ 1.005 := by
    rw [ratio_lam xp hp hm]
    have a : (M x y+2*x)/(2*x) ≤ 1.0005 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [v.width]
    have b : M x y / (M x y-H) ≤ 1.004 := by
      rw [div_le_iff₀ d]
      linarith only [v.gap,hp]
    exact (mul_le_mul a b (by positivity) (by norm_num)).trans (by norm_num)
  have r : quotR x y H ≤ 0.503 * Lam x y H := by
    rw [ratio_r xp hp v.high hm]
    have a : (M x y+H)/M x y ≤ 1.004 := by
      rw [div_le_iff₀ mp]
      linarith only [v.gap,hp]
    have b : x/(x-H/2) ≤ 1.00001 := by
      rw [div_le_iff₀ hx]
      linarith only [v.gap,v.width,hp]
    have u := mul_le_mul_of_nonneg_left a (show 0 ≤ Lam x y H / 2 by positivity)
    have i := mul_le_mul u b (by positivity) (by positivity)
    linarith only [i,lp]
  refine ⟨pc,c,?_,rc,r,?_⟩
  · linarith only [c,mul_le_mul_of_nonneg_left v.strong.le pc.le]
  linarith only [c,mul_le_mul_of_nonneg_left r pc.le]

end KanePacking
end
end

/- Source module LowerDirect -/
section
/-! Reducing the direct quotient count to three coefficient bounds. -/
namespace KanePacking
open Real
variable {x y H X B : ℝ}

lemma cube_scale (h : 15.95 < log H) (hp : 0 < H) :
    (log H)^3 ≤ 0.0005*H := by
  have lt : 0 < log H := by linarith
  have a := tangent (by norm_num : (0:ℝ) < 16) lt
  rw [show (16:ℝ)=2^4 by norm_num, log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) hp.ne',log_pow,
    show (0.0005:ℝ) = (2^4*5^3)⁻¹ by norm_num,log_inv,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,a,log_two_lt_d9,log_five_lt_d9]

lemma rel_y (hx : 0 < x) (hp : 0 < H) :
    ratioY x H * Lam x y H = M x y / H := by
  unfold ratioY Lam
  field_simp

lemma small_move (v : Scales x y H X) (s : ratioY x H ≤ 40) :
    M x y+H ≤ 0.019*H^2 := by
  have hp : 0 < H := by linarith only [v.base]
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have a := mul_le_mul_of_nonneg_right s lp.le
  rw [rel_y (hp.trans v.high) hp] at a
  rw [div_le_iff₀ hp] at a
  have t : 40*Lam x y H ≤ 0.018848*H := by
    linarith only [v.upper,(square_large v.base).1]
  linarith only [a,hp,mul_le_mul_of_nonneg_right t hp.le,
    mul_le_mul_of_nonneg_right v.base hp.le]

lemma linear_cost (v : Scales x y H X) (s : ratioY x H ≤ 40) (bp : 0 < B) :
    quotQ x y H B * (1+quotP x y H/2+quotP x y H*quotR x y H) / H ≤ 1.06/B := by
  have hp : 0 < H := by linarith only [v.base]
  have c := costs v
  calc
    _ = ((M x y+H)/H^2+pRatio x y H+2*(pRatio x y H*quotR x y H))/B := by
      unfold quotQ pRatio
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ bp.le
      have l := (div_le_iff₀ (by positivity)).mpr (small_move v s)
      linarith only [l,c.p_small,c.both]

lemma quadratic_cost (v : Scales x y H X) (bp : 0 < B) :
    quotP x y H * (quotQ x y H B)^2 / 2 / H ≤ 1.01*ratioY x H / B^2 := by
  have hp : 0 < H := by linarith only [v.base]
  have xp := hp.trans v.high
  have yp : 0 < ratioY x H := by unfold ratioY; positivity
  have c := costs v
  have a : 255 ≤ M x y / H := (le_div_iff₀ hp).mpr v.gap
  calc
    _ = pRatio x y H * (M x y/H + 1) / B^2 := by
      unfold quotQ pRatio
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← rel_y xp hp] at a ⊢
      linarith only [mul_le_mul_of_nonneg_left a c.p_pos.le,
        mul_le_mul_of_nonneg_right c.p_cap yp.le,yp]

lemma r_cost (v : Scales x y H X) :
    quotR x y H*(1+log H) / H ≤ 0.0041 := by
  have hp : 0 < H := by linarith only [v.base]
  have h := cube_scale v.logH hp
  have l : 0 ≤ 1+log H := by linarith only [v.logH]
  rw [div_le_iff₀ hp]
  linarith only [h,(square_large v.base).1,hp,
    mul_le_mul_of_nonneg_right (costs v).r_cap l,mul_le_mul_of_nonneg_right v.upper l]

end KanePacking
end

/- Source module LowerCompare -/
section
/-!
Two choices of cutoff suffice up to Y=40.
For 8 ≤ Y ≤ 40 we use log Y ≥ log 40 + 1 - 40/Y.
-/
noncomputable section
namespace KanePacking
open Real

def directBound (T Y B : ℝ) :=
  1.108*B-1+0.0084*T+1.06/B*(T+log B+1)+1.01*Y/B^2*(T+log B+1/2)

lemma log_eight : log 8 < 2.08 := by
  rw [show (8:ℝ)=2^3 by norm_num,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_lt_d9]

lemma log_twelve : log 12 < 2.49 := by
  rw [show (12:ℝ)=2^2*3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_lt_d9,log_three_lt_d9]

lemma log_forty : 3.68 < log 40 := by
  rw [show (40:ℝ)=2^3*5 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_gt_d9,log_five_gt_d9]

lemma below_eight {T Y : ℝ} (t : 15.95 < T) (p : 0 < Y) (s : Y ≤ 8) :
    directBound T Y 8 < T-2 := by
  have m : 0 ≤ T+2.08+1/2 := by linarith only [t]
  unfold directBound
  linarith only [mul_le_mul_of_nonneg_right log_eight.le p.le,log_eight,
    mul_le_mul_of_nonneg_right s m,t]

lemma below_forty {T Y : ℝ} (t : 15.95 < T) (p : 8 ≤ Y) (s : Y ≤ 40) :
    directBound T Y 12 < T+log Y-0.001 := by
  have yp : 0 < Y := by linarith only [p]
  have w : 0 ≤ T-15.95 := by linarith
  have b : directBound T Y 12 ≤ directBound 15.95 Y 12 + (T-15.95) := by
    unfold directBound
    linarith only [mul_le_mul_of_nonneg_right s w,w]
  have u : directBound 15.95 Y 12 < 15.95+log Y-0.001 := by
    apply lt_of_mul_lt_mul_right _ yp.le
    unfold directBound
    have a := mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr s)
    have c := tangent yp (by norm_num : (0:ℝ)<40)
    linarith only [a,c,mul_le_mul_of_nonneg_left log_twelve.le yp.le,
      mul_le_mul_of_nonneg_left log_twelve.le (sq_nonneg Y),
      mul_le_mul_of_nonneg_left log_forty.le yp.le,p,yp]
  linarith only [u,b]

end KanePacking
end
end

/- Source module QuotFiber -/
section
namespace KanePacking.QuotBounds

open Finset

lemma select (S : Finset ℕ) (n k : ℕ → ℕ) :
    ∃ T ⊆ S, Set.InjOn (fun s => (n s,k s)) (T : Set ℕ) ∧
      ∀ s ∈ S, ∃ t ∈ T, n t = n s ∧ k t = k s := by
  classical
  let f := fun s => (n s,k s)
  let T := S.filter fun s => ∀ t ∈ S, f t = f s → s ≤ t
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · intro a ha b hb e
    obtain ⟨aS,m⟩ := mem_filter.mp (show a ∈ T from ha)
    obtain ⟨bS,l⟩ := mem_filter.mp (show b ∈ T from hb)
    exact le_antisymm (m b bS e.symm) (l a aS e)
  intro s hs
  let A := S.filter fun t => f t = f s
  have h : A.Nonempty := ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩
  let t := A.min' h
  obtain ⟨tm,e⟩ := mem_filter.mp (show t ∈ A from A.min'_mem h)
  refine ⟨t,mem_filter.mpr ⟨tm,?_⟩, congrArg Prod.fst e,congrArg Prod.snd e⟩
  intro u hu eq
  exact A.min'_le _ (mem_filter.mpr ⟨hu,eq.trans e⟩)

variable {x y H B : ℝ} {S U T : Finset ℕ} {n k : ℕ → ℕ} {i j : ℕ}

lemma Data.nCount (d : Data x y H B S n k) (sub : U ⊆ S) (h : ∀ s ∈ U, k s = j) :
    ((U.image n).card:ℝ) ≤ 1+quotP x y H*j := by
  rw [add_comm]
  apply num_diam (mul_nonneg d.P.le (Nat.cast_nonneg j))
  intro l hl r hr
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hl
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  exact d.diam (sub hs) (sub ht) (h s hs) (h t ht)

lemma Data.pairs (d : Data x y H B S n k) (sub : U ⊆ S)
    (hn : ∀ s ∈ U, n s = i) (hk : ∀ s ∈ U, k s = j) :
    (U.card:ℝ) ≤ 1+quotR x y H/j := by
  let f := fun t : ℕ => t/2
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro s hs t ht e
    obtain ⟨a,ha⟩ := d.good.odd s (sub hs)
    obtain ⟨b,hb⟩ := d.good.odd t (sub ht)
    change s/2=t/2 at e
    omega
  rw [← card_image_of_injOn inj,add_comm]
  apply num_diam (div_nonneg d.R.le (Nat.cast_nonneg j))
  intro l hl r hr
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hl
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  exact d.spacing (sub hs) (sub ht) ((hn s hs).trans (hn t ht).symm) (hk s hs)

lemma Data.balance (d : Data x y H B S n k) (hT : T ⊆ S)
    (cover : ∀ s ∈ S, ∃ t ∈ T, n t = n s ∧ k t = k s) (sub : U ⊆ S \ T)
    (hn : ∀ s ∈ U, n s = i) (hk : ∀ s ∈ U, k s = j) :
    (U.card:ℝ) ≤ quotR x y H/j := by
  rcases U.eq_empty_or_nonempty with e|⟨s,hs⟩
  · rw [e,card_empty,Nat.cast_zero]
    exact div_nonneg d.R.le (Nat.cast_nonneg _)
  obtain ⟨t,ht,tn,tk⟩ := cover s (mem_sdiff.mp (sub hs)).1
  have no : t ∉ U := fun c => (mem_sdiff.mp (sub c)).2 ht
  have inS : insert t U ⊆ S := insert_subset (hT ht) (sub.trans sdiff_subset)
  have nn : ∀ r ∈ insert t U, n r = i := by
    intro r hr
    rcases mem_insert.mp hr with rfl|a
    · exact tn.trans (hn s hs)
    exact hn _ a
  have kk : ∀ r ∈ insert t U, k r = j := by
    intro r hr
    rcases mem_insert.mp hr with rfl|a
    · exact tk.trans (hk s hs)
    exact hk _ a
  have b := d.pairs inS nn kk
  rw [card_insert_of_notMem no,Nat.cast_add,Nat.cast_one] at b
  linarith only [b]

lemma Data.grid (d : Data x y H B S n k) (hT : T ⊆ S)
    (cover : ∀ s ∈ S, ∃ t ∈ T, n t = n s ∧ k t = k s)
    (hj : j ∈ (S \ T).image k) : 1 ≤ (j:ℝ) ∧ (j:ℝ) ≤ quotR x y H := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  have h := (d.point (mem_sdiff.mp hs).1).2.1
  have q := d.balance hT cover (singleton_subset_iff.mpr hs)
    (i:=n s) (j:=k s) (by simp) (by simp)
  rw [card_singleton,Nat.cast_one] at q
  exact ⟨h,by simpa only [one_mul] using (le_div_iff₀ (zero_lt_one.trans_le h)).mp q⟩

end KanePacking.QuotBounds
end

/- Source module QuotWeight -/
section
namespace KanePacking.QuotBounds

open Real Finset

noncomputable def F (L x : ℝ) := x*(L-log x+1)
noncomputable def G (L x : ℝ) := x^2/2*(L-log x+1/2)

lemma moments {x y L : ℝ} (p : 0 < x) (le : x ≤ y) :
    (y-x)*(L-log y) ≤ F L y-F L x ∧
    (y^2-x^2)/2*(L-log y) ≤ G L y-G L x := by
  have u := (log_step p le).2
  unfold F G
  constructor
  · linarith only [u]
  · linarith only [mul_le_mul_of_nonneg_left u p.le,sq_nonneg (y-x)]

lemma weight_moments (I : Finset ℕ) {Q L : ℝ} (pq : 0 ≤ Q)
    (cut : log Q ≤ L) (box : ∀ i ∈ I, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ Q) :
    ∑ i ∈ I, (L-log (i:ℝ)) ≤ F L Q ∧
    ∑ i ∈ I, (i:ℝ)*(L-log (i:ℝ)) ≤ G L Q + F L Q/2 := by
  have lp : ∀ x, 0 < x → x ≤ Q → 0 ≤ L-log x := fun x h le =>
    sub_nonneg.mpr ((log_le_log h le).trans cut)
  have nz : ∀ x, 0 ≤ x → x ≤ Q → 0 ≤ F L x ∧ 0 ≤ G L x := by
    intro x h le
    rcases h.eq_or_lt with rfl|p
    · simp [F,G]
    have v := lp x p le
    unfold F G
    constructor <;> positivity
  have mono : ∀ x y, 1 ≤ x → x ≤ y → y ≤ Q → F L x ≤ F L y ∧ G L x ≤ G L y := by
    intro x y p l q
    have hx := zero_lt_one.trans_le p
    have v := lp y (hx.trans_le l) q
    have u := moments (L:=L) hx l
    exact ⟨sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr l) v).trans u.1),
      sub_nonneg.mp ((mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.le l 2))
        (by norm_num)) v).trans u.2)⟩
  constructor
  · refine budget (fun x => L-log x) (F L) Q (fun x a b => (nz x a b).1)
      (fun x y a b c => (mono x y a b c).1) ?_ ?_ I pq le_rfl box
    · intro y py l
      unfold F
      linarith only [mul_le_mul_of_nonneg_right py (lp y (zero_lt_one.trans_le py) l),py]
    · intro x y px g l
      have h := zero_lt_one.trans_le px
      have e : x ≤ y := by linarith only [g]
      have r := mul_le_mul_of_nonneg_right (show 1 ≤ y-x by linarith only [g])
        (lp y (h.trans_le e) l)
      linarith only [r,(moments (L:=L) h e).1]
  · refine budget (fun x => x*(L-log x)) (fun x => G L x+F L x/2) Q
      (fun x a b => add_nonneg (nz x a b).2 (div_nonneg (nz x a b).1 (by norm_num))) ?_ ?_ ?_
      I pq le_rfl box
    · intro x y a b c
      obtain ⟨f,g⟩ := mono x y a b c
      linarith only [f,g]
    · intro y p l
      have hy := zero_lt_one.trans_le p
      have v := mul_nonneg (sub_nonneg.mpr p) (mul_nonneg hy.le (lp y hy l))
      unfold F G
      linarith only [v,sq_nonneg y,p]
    · intro x y px g l
      have h := zero_lt_one.trans_le px
      have e : x ≤ y := by linarith only [g]
      have hy := h.trans_le e
      have v := mul_nonneg (mul_nonneg (sub_nonneg.mpr g) (add_nonneg h.le hy.le)) (lp y hy l)
      obtain ⟨a,b⟩ := moments (L:=L) h e
      linarith only [a,b,v]

noncomputable def charge (P R L i : ℝ) :=
  (1+P*R)*(L-log i)+P*(i*(L-log i))+(R*L)*(1/i)

lemma charge_bound {P R L i : ℝ} (p : 1 ≤ i) (r : 0 ≤ R) :
    (1+P*i)*(1+R/i)*(L-log i) ≤ charge P R L i := by
  have h := zero_lt_one.trans_le p
  have d := mul_nonneg (div_nonneg r h.le) (log_nonneg p)
  have e : (1+P*i)*(1+R/i) = 1+P*R+P*i+R/i := by field_simp; ring
  unfold charge
  rw [e,show R*L*(1/i)=R/i*L by ring]
  linarith only [d]

lemma charges (I : Finset ℕ) {Q L P R : ℝ} (pq : 0 ≤ Q) (l : 0 ≤ L)
    (p : 0 ≤ P) (r : 0 ≤ R) (cut : log Q ≤ L)
    (box : ∀ i ∈ I, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ Q) :
    ∑ i ∈ I, charge P R L (i:ℝ) ≤ Q*(1+P/2+P*R)*(L-log Q+1) +
      P*Q^2/2*(L-log Q+1/2) + R*(1+max 0 (log Q))*L := by
  obtain ⟨a,b⟩ := weight_moments I pq cut box
  have h := harmonic I pq box
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have u := add_le_add (add_le_add (mul_le_mul_of_nonneg_left a
    (show 0 ≤ 1+P*R by positivity)) (mul_le_mul_of_nonneg_left b p))
    (mul_le_mul_of_nonneg_left h (mul_nonneg r l))
  refine u.trans (le_of_eq ?_)
  unfold F G
  ring

end KanePacking.QuotBounds
end

/- Source module QuotFinal -/
section
namespace KanePacking

open Finset Real

namespace QuotBounds
variable {x y H B : ℝ} {S T : Finset ℕ} {n k : ℕ → ℕ} {j : ℕ}

lemma Data.group (d : Data x y H B S n k) (h : j ∈ S.image k) :
    (∑ s ∈ S with k s = j, log (s:ℝ)) ≤
      charge (quotP x y H) (quotR x y H) (log (M x y+H)) (j:ℝ) := by
  let A := S.filter fun s => k s = j
  obtain ⟨i,hi,ji⟩ := mem_image.mp h
  have kpos : 1 ≤ (j:ℝ) := by rw [← ji]; exact (d.point hi).2.1
  have upper : ((A.image n).card:ℝ) ≤ 1+quotP x y H*j :=
    d.nCount (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  have cnt : (A.card:ℝ) ≤ (1+quotP x y H*j)*(1+quotR x y H/j) := by
    apply le_trans (card_fiber_bound (T:=A) (f:=n) (M:=1+quotR x y H/j) ?_)
    · exact mul_le_mul_of_nonneg_right upper
        (add_nonneg zero_le_one (div_nonneg d.R.le (Nat.cast_nonneg _)))
    intro l _
    exact d.pairs (i:=l) ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ ht => (mem_filter.mp ht).2) (fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).2)
  have price : ∀ s ∈ A, log (s:ℝ) ≤ log (M x y+H)-log (j:ℝ) := by
    intro s hs
    obtain ⟨ss,sk⟩ := mem_filter.mp hs
    rw [←sk]
    exact (d.point ss).2.2.2.2
  have nonneg : 0 ≤ log (M x y+H)-log (j:ℝ) := by
    have ih : i ∈ A := mem_filter.mpr ⟨hi,ji⟩
    exact (log_nonneg (d.bh.trans (d.cond i hi).2.le)).trans (price i ih)
  refine (sum_le_sum price).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right cnt nonneg).trans (charge_bound kpos d.R.le)

lemma Data.missing (d : Data x y H B S n k) (hT : T ⊆ S)
    (cover : ∀ s ∈ S, ∃ t ∈ T, n t = n s ∧ k t = k s) :
    ((S \ T).card:ℝ) ≤ quotR x y H*(1+max 0 (log (quotR x y H))) +
      quotP x y H*(quotR x y H)^2 := by
  let A := S \ T
  let I := A.image k
  have box : ∀ i ∈ I, 1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ quotR x y H :=
    fun _ h => d.grid hT cover h
  have fr := harmonic I d.R.le box
  have num := num_card d.R.le (A:=I)
    (fun i hi => ⟨by exact_mod_cast (box i hi).1,(box i hi).2⟩)
  have cost : ∀ i ∈ I, ((A.filter (fun s => k s = i)).card:ℝ) ≤
      quotR x y H*(1/(i:ℝ))+quotP x y H*quotR x y H := by
    intro i hi
    let U := A.filter fun s => k s = i
    have sub : U ⊆ S \ T := filter_subset _ _
    have u := d.nCount (j:=i) (sub.trans sdiff_subset) (fun _ hu => (mem_filter.mp hu).2)
    have pos := zero_lt_one.trans_le (box i hi).1
    calc
      _ ≤ ((U.image n).card:ℝ)*(quotR x y H/i) := by
        refine card_fiber_bound (T:=U) (f:=n) ?_
        intro l _
        exact d.balance (i:=l) hT cover ((filter_subset _ _).trans sub)
          (fun _ hv => (mem_filter.mp hv).2) (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2)
      _ ≤ (1+quotP x y H*i)*(quotR x y H/i) :=
        mul_le_mul_of_nonneg_right u (div_nonneg d.R.le pos.le)
      _ = _ := by field_simp
  have eq : A.card = ∑ i ∈ I, (A.filter (fun s => k s = i)).card :=
    card_eq_sum_card_fiberwise (f:=k) (t:=I) (fun _ h => mem_image_of_mem k h)
  have main := sum_le_sum cost
  rw [sum_add_distrib,←mul_sum, sum_const,nsmul_eq_mul,← Nat.cast_sum,← eq] at main
  linarith only [main,mul_le_mul_of_nonneg_left fr d.R.le,
    mul_le_mul_of_nonneg_right num (mul_nonneg d.P.le d.R.le)]

end QuotBounds

open QuotBounds

variable {x y H B : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}

/-- Weighted count over odd common moduli with a fixed lower cutoff. -/
theorem quotient_direct (good : Good x y H S n k)
    (cond : ∀ s ∈ S, 0 < n s ∧ B*H < (s:ℝ)) (hB : 1 ≤ B) (hH : 8500000 ≤ H)
    (hM : 200*H < M x y) (hx : H < x) :
    (∑ s ∈ S, log (s:ℝ)) ≤
      quotQ x y H B*(1+quotP x y H/2+quotP x y H*quotR x y H)*(log (B*H)+1) +
      quotP x y H*(quotQ x y H B)^2/2*(log (B*H)+1/2) +
      quotR x y H*(1+max 0 (log (quotQ x y H B)))*log (M x y+H) := by
  have d : QuotBounds.Data x y H B S n k := ⟨good,cond,hB,hH,hM,hx⟩
  have l : log (M x y+H)-log (quotQ x y H B) = log (B*H) := by
    unfold quotQ
    rw [log_div (zero_lt_one.trans_le d.total).ne' (zero_lt_one.trans_le d.bh).ne']
    ring
  have cut : log (quotQ x y H B) ≤ log (M x y+H) := by
    linarith only [l,log_nonneg d.bh]
  have box : ∀ j ∈ S.image k, 1 ≤ (j:ℝ) ∧ (j:ℝ) ≤ quotQ x y H B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨(d.point hi).2.1,(d.point hi).2.2.2.1⟩
  have e := charges (S.image k) d.Q.le (log_nonneg d.total) d.P.le d.R.le cut box
  rw [l] at e
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=S.image k) (g:=k) (fun _ h =>
    mem_image_of_mem k h) (fun s => log (s:ℝ))]
  exact (sum_le_sum (fun _ hi => d.group hi)).trans e

/-- Retaining one representative per pair of quotients charges all the
discarded moduli once, independently of subsequent cutoffs. -/
theorem quotient_trim (good : Good x y H S n k)
    (cond : ∀ s ∈ S, 0 < n s ∧ B*H < (s:ℝ)) (hB : 1 ≤ B) (hH : 8500000 ≤ H)
    (hM : 200*H < M x y) (hx : H < x) :
    ∃ S' ⊆ S, Set.InjOn (fun s => (n s,k s)) (S' : Set ℕ) ∧
    (∑ s ∈ S, log (s:ℝ)) ≤ (∑ s ∈ S', log (s:ℝ)) +
      (quotR x y H*(1+max 0 (log (quotR x y H)))+quotP x y H*(quotR x y H)^2)*
        log (M x y+H) := by
  have d : QuotBounds.Data x y H B S n k := ⟨good,cond,hB,hH,hM,hx⟩
  obtain ⟨T,sub,inj,cover⟩ := QuotBounds.select S n k
  refine ⟨T,sub,inj,?_⟩
  rw [← sum_sdiff sub,add_comm]
  refine add_le_add le_rfl ?_
  have charge : ∀ s ∈ S \ T, log (s:ℝ) ≤ log (M x y+H) := by
    intro s hs
    obtain ⟨_,kp,_,_,last⟩ := d.point (mem_sdiff.mp hs).1
    linarith only [last,log_nonneg kp]
  refine (sum_le_sum charge).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (d.missing sub cover) (log_nonneg d.total)

end KanePacking
end

/- Source module LowerBounded -/
section
/-!
Associate a single prime power to each prime. Its exponent is the
valuation of the lower binomial, not the order of a particular factor.
-/
noncomputable section
namespace KanePacking
open Finset Real KaneProjection
open scoped Classical

def valuationPower (N p : ℕ) := p^(N.factorization p)

def high (N : ℕ) (A : ℝ) :=
  N.primeFactors.filter fun p => p ≠ 2 ∧ A < (valuationPower N p : ℝ)

def powers (N : ℕ) (A : ℝ) := (high N A).image (valuationPower N)

lemma atom_injective {N : ℕ} :
    Set.InjOn (valuationPower N) (N.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  obtain ⟨pp,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  have hit : p ∣ q^(N.factorization q) := by
    change p ∣ valuationPower N q
    rw [← eq]
    exact dvd_pow_self p (pp.factorization_pos_of_dvd nz dv).ne'
  exact (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq)).mp
    (pp.dvd_of_dvd_pow hit)

lemma dose_le {N p : ℕ} (M : ℕ) (hp : Nat.Prime p) :
    dose N M p ≤ log (valuationPower N p) := by
  rw [dose,valuationPower,Nat.cast_pow,log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _)
    (log_nonneg (by exact_mod_cast hp.one_le))

lemma power_sum {N c : ℕ} {A : ℝ} (nz : N ≠ 0) (pc : 0 < c)
    (bound : ∀ p ∈ N.primeFactors, valuationPower N p ≤ c) :
    log N - Chebyshev.psi A ≤ log c + ∑ s ∈ powers N A, log s := by
  have inj : Set.InjOn (valuationPower N) (high N A : Set ℕ) :=
    atom_injective.mono (by intro p hp; exact (mem_filter.mp hp).1)
  rw [Chebyshev.psi_eq_psi_coe_floor,powers,sum_image inj,high,sum_filter]
  refine (mass_floor nz).trans ?_
  let t := N.primeFactors
  have loss : ∑ p ∈ t, (if (2:ℕ) = p then log c else 0) ≤ log c := by
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact log_nonneg (by exact_mod_cast pc)
  refine le_trans ?_ (add_le_add_left loss _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have pos : 0 < valuationPower N p := pow_pos pp.pos _
  by_cases two : p = 2
  · rw [if_pos two.symm,if_neg (fun h => h.1 two),add_zero]
    exact (dose_le _ pp).trans (log_le_log (by positivity) (by exact_mod_cast bound p hp))
  rw [if_neg (Ne.symm two),zero_add]
  by_cases large : A < (valuationPower N p:ℝ)
  · rw [if_pos ⟨two,large⟩]
    exact dose_le _ pp
  rw [if_neg (fun h => large h.2)]
  have v : valuationPower N p ≤ ⌊A⌋₊ := Nat.le_floor (le_of_not_gt large)
  have e : N.factorization p ≤ Nat.log p ⌊A⌋₊ := Nat.le_log_of_pow_le pp.one_lt v
  simp [dose,Nat.sub_eq_zero_of_le e]

lemma power_facts {N : ℕ} {A : ℝ} {s : ℕ} (hs : s ∈ powers N A) :
    Odd s ∧ A < (s:ℝ) ∧ ∃ p ∈ N.primeFactors, s = valuationPower N p := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨hit,ne,gt⟩ := mem_filter.mp hp
  exact ⟨((Nat.prime_of_mem_primeFactors hit).odd_of_ne_two ne).pow,gt,p,hit,rfl⟩

end KanePacking
end

/-!
Logarithmic mass of the odd powers which occur in both intervals.
All weights are accounted for by a single exponent per prime.
-/
noncomputable section
namespace KanePacking
open Real Finset KaneProjection

def mid (lo hi : ℕ) : ℝ := ((lo:ℝ) + hi + 1)/2

lemma middle {a c s n H : ℕ} (l : a < n*s) (r : n*s ≤ c) (size : c-a ≤ H) :
    |(n:ℝ)*s-mid a c| ≤ (H:ℝ)/2 := by
  have l' : (a:ℝ)+1 ≤ (n:ℝ)*s := by exact_mod_cast (show a+1 ≤ n*s from l)
  have r' : (n:ℝ)*s ≤ c := by exact_mod_cast r
  have s' : (c:ℝ) ≤ (a:ℝ)+H := by exact_mod_cast (show c ≤ a+H by omega)
  unfold mid
  rw [abs_le]
  constructor <;> linarith only [l',r',s']

lemma normalize {a c u w s i j : ℕ}
    (cu : c ≤ u) (size : w-u ≤ c-a)
    (ai : a < i) (ic : i ≤ c) (uj : u < j) (jw : j ≤ w)
    (di : s ∣ i) (dj : s ∣ j) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
    |(n:ℝ)*s - mid a c| ≤ ((c-a:ℕ):ℝ)/2 ∧
    |((n:ℝ)+k)*s - mid u w| ≤ ((c-a:ℕ):ℝ)/2 := by
  obtain ⟨n,rfl⟩ := di
  obtain ⟨m,rfl⟩ := dj
  rw [Nat.mul_comm s n] at ai ic
  rw [Nat.mul_comm s m] at uj jw
  have l : n < m := Nat.lt_of_mul_lt_mul_right (ic.trans_lt (cu.trans_lt uj))
  have p : 0 < n := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt ai)
  refine ⟨n,m-n,p,by omega,middle ai ic le_rfl,?_⟩
  rw [← Nat.cast_add,Nat.add_sub_of_le l.le]
  exact middle uj jw size

lemma power_assignment {a c u w : ℕ} (cu : c ≤ u) (uw : u < w)
    (size : w-u ≤ c-a)
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u)) (A : ℝ) :
    let N := c.choose (c-a)
    let S := powers N A
    (∀ p ∈ N.primeFactors, valuationPower N p ≤ c) ∧
    ∃ n k : ℕ → ℕ, Good (mid a c) (mid u w) (c-a:ℕ) S n k ∧
      ∀ s ∈ S, 0 < n s ∧ A < (s:ℝ) := by
  obtain ⟨x,y,f⟩ := paired (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) size eq
  have ac : a ≤ c := by omega
  rw [Nat.sub_sub_self ac,Nat.sub_sub_self uw.le] at f
  constructor
  · intro p hp
    obtain ⟨l,r,_,_,d,_⟩ := f p hp
    exact (Nat.le_of_dvd ((Nat.zero_le _).trans_lt l) d).trans r
  let S := powers (c.choose (c-a)) A
  have ex : ∀ s ∈ S, ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
      |(n:ℝ)*s - mid a c| ≤ ((c-a:ℕ):ℝ)/2 ∧
      |((n:ℝ)+k)*s - mid u w| ≤ ((c-a:ℕ):ℝ)/2 := by
    intro s h
    obtain ⟨_,_,p,hp,rfl⟩ := power_facts h
    obtain ⟨l,r,v,t,e,g⟩ := f p hp
    exact normalize cu size l r v t e g
  choose! n k hn hk hl hr using ex
  exact ⟨n,k,⟨fun _ h => (power_facts h).1,hk,hl,hr⟩,
    fun s h => ⟨hn s h,(power_facts h).2.1⟩⟩

lemma binomial_mass {a c H : ℕ} (span : c = a + H) (pos : 0 < H) :
    (H:ℝ)*(log ((a:ℝ)+1) - log H + 1) - log H - 1 ≤ log (c.choose H) := by
  have hc : H ≤ c := by omega
  have m := Nat.pow_sub_le_descFactorial c H
  rw [show c+1-H=a+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at m
  have b : ((a:ℝ)+1)^H ≤ (H.factorial:ℝ) * (c.choose H:ℝ) := by exact_mod_cast m
  have p := Nat.choose_pos hc
  have r := log_le_log (by positivity) b
  rw [log_pow,log_mul (by positivity) (by positivity)] at r
  have y := (lf_nat pos).2
  unfold prim at y
  linarith only [r,y]

end KanePacking
end

/-! The lower bound (1) in the common-power packing argument. -/
noncomputable section
namespace KanePacking
open Real Finset KaneProjection

def NeedsMass (x y H X : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B →
    ∃ (S : Finset ℕ) (n k : ℕ → ℕ), Good x y H S n k ∧
      (∀ s ∈ S, 0 < n s ∧ B*H < (s:ℝ)) ∧
      X ≤ 1.108*B-1+5*log H/H+(∑ s ∈ S, log s)/H

lemma cubic_log {c H : ℕ} (hc : H ≤ c) (p : 0 < H) (b : c ≤ H^3) :
    log c ≤ 3*log H := by
  have m := log_le_log (show 0 < (c:ℝ) by exact_mod_cast p.trans_le hc)
    (show (c:ℝ) ≤ (H:ℝ)^3 by exact_mod_cast b)
  rw [log_pow] at m
  norm_num only [Nat.cast_ofNat] at m
  exact m

theorem bound_one {a c u w H : ℕ} (span : c = a+H) (large : 8500000 ≤ H)
    (cu : c ≤ u) (uw : u < w) (size : w-u ≤ H) (cap : c ≤ H^3)
    (eq : c.descFactorial H = w.descFactorial (w-u)) :
    NeedsMass (mid a c) (mid u w) H (log ((a:ℝ)+1) - log H) := by
  intro B pb
  have hp : 0 < H := by omega
  have pr : 0 < (H:ℝ) := by exact_mod_cast hp
  have r : (8500000:ℝ) ≤ H := by exact_mod_cast large
  have z := (log_large r).1
  have l : 8500000 ≤ B*H := r.trans (le_mul_of_one_le_left pr.le pb)
  have pc : 0 < c := by omega
  have hc : H ≤ c := by omega
  have he := power_assignment (a:=a) cu uw (by omega) (by rwa [show c-a = H by omega]) (B*H)
  rw [show c-a = H by omega] at he
  obtain ⟨bd,n,k,good,ok⟩ := he
  refine ⟨powers (c.choose H) (B*H),n,k,good,ok,?_⟩
  have hu := power_sum (A:=B*H) (Nat.choose_ne_zero hc) pc bd
  have ps := psi_real l
  have cb := cubic_log hc hp cap
  have bm := binomial_mass span hp
  rw [← sub_le_iff_le_add',le_div_iff₀ pr] -- isolate the mass on the right
  rw [sub_mul,add_mul,div_mul_cancel₀ _ pr.ne']
  linarith only [hu,ps,cb,bm,z]

end KanePacking
end

/-! Put each common prime power on a difference. Two bins cover all of them. -/
namespace KanePacking
open Finset Real KaneProjection

lemma double_window {s : Finset ℕ} {m : ℕ → ℝ} {f : ℕ → ℕ} {H h G : ℕ} {A : ℝ}
    (win : Window s m f H A)
    (area : ∀ p ∈ s, G-H-h < f p ∧ f p ≤ G)
    (g : H+h ≤ G) (short : h ≤ H) (a : 0 ≤ A) :
    ∑ p ∈ s, m p ≤ 2*(H:ℝ)*(1+A) := by
  have l := win (G-H) h short (by omega)
  have r := win G H le_rfl (by omega)
  have upper := add_le_add l r
  rw [sum_filter,sum_filter,← sum_add_distrib] at upper
  refine le_trans (le_trans ?_ upper) ?_
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨u,v⟩ := area p hp
    split_ifs with left right right
    · omega
    · simp
    · simp
    · omega
  · have k : (h:ℝ)*A ≤ (H:ℝ)*A :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast short) a
    linarith only [k]

lemma differences {a c u w H G : ℕ} (span : c = a+H) (top : w = a+G)
    (cu : c ≤ u) (uw : u < w) (size : w-u ≤ H)
    (eq : c.descFactorial H = w.descFactorial (w-u)) :
    log (c.choose H) - Chebyshev.psi H ≤ 2*(H:ℝ)*(1+(log G-log H)) := by
  have hc : H ≤ c := by omega
  have hp : 0 < H := by omega
  have gp : H ≤ G := by omega
  have pr : 0 < (H:ℝ) := by exact_mod_cast hp
  obtain ⟨x,y,f⟩ := paired hc (Nat.sub_le w u) (by omega) size eq
  let d := fun p => y p-x p
  let N := c.choose H
  have hit : ∀ p ∈ N.primeFactors, 0 < d p ∧ d p ≤ G ∧ p^(N.factorization p) ∣ d p := by
    intro p g
    obtain ⟨a₁,a₂,b₁,b₂,r,t⟩ := f p g
    unfold d
    exact ⟨by omega,by omega,Nat.dvd_sub t r⟩
  refine (mass_floor (Nat.choose_ne_zero hc)).trans
    (double_window (h:=w-u) (G:=G) (H:=H) (capacity hp gp d hit) ?_ (by omega) size ?_)
  · intro p g
    obtain ⟨a₁,a₂,b₁,b₂,_,_⟩ := f p g
    unfold d
    omega
  exact sub_nonneg.mpr (log_le_log pr (by exact_mod_cast gp))

theorem size_by_differences {a c u w H G : ℕ} (span : c = a+H) (top : w = a+G)
    (large : 8500000 ≤ H) (cu : c ≤ u) (uw : u < w) (size : w-u ≤ H)
    (eq : c.descFactorial H = w.descFactorial (w-u)) :
    log ((a:ℝ)+1)-log H ≤ 2.12 + 2*(log G-log H) := by
  have hs := differences span top cu uw size eq
  have p : 0 < H := by omega
  have p' : 0 < (H:ℝ) := by exact_mod_cast p
  have r : (8500000:ℝ) ≤ H := by exact_mod_cast large
  have a₁ := binomial_mass span p
  have a₂ := psi_nat large
  have a₃ := (square_large r).1
  have m : 1+log H ≤ 0.012*(H:ℝ) := by
    nlinarith only [a₃,r,sq_nonneg (log H-1)]
  apply le_of_mul_le_mul_left _ p'
  linarith only [hs,a₁,a₂,m]

end KanePacking

/-!
The hypotheses on a single outer factorial product imply all the
elementary inputs at once, with no reference to an inner cut.
-/
namespace KanePacking
open Real Finset KaneProjection

lemma lower_power {a c H w h : ℕ} (span : c = a+H)
    (eq : c.descFactorial H = w.descFactorial h) :
    (H:ℝ)*log ((a:ℝ)+1) ≤ (h:ℝ)*log w := by
  have l := Nat.pow_sub_le_descFactorial c H
  rw [show c+1-H = a+1 by omega,eq] at l
  have t : ((a:ℝ)+1)^H ≤ (w:ℝ)^h := by exact_mod_cast l.trans (Nat.descFactorial_le_pow _ _)
  have s := log_le_log (by positivity) t
  rw [log_pow,log_pow] at s
  exact s

lemma cap_c {a c H : ℕ} (pa : 0 < a) (span : c = a+H) (large : 8500000 ≤ H)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) : c ≤ H^3 := by
  have g : 2 ≤ (a:ℝ)+1 := by exact_mod_cast (show 2 ≤ a+1 by omega)
  have l : (1:ℝ)/2 ≤ log ((a:ℝ)+1) :=
    le_trans (by linarith only [log_two_gt_d9]) (log_le_log (by norm_num) g)
  have u : 2*(a+1) ≤ H^3 := by
    have i : (2:ℝ)*((a:ℝ)+1) ≤ (H:ℝ)^3 := by
      linarith only [cube,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (a:ℝ)+1)]
    exact_mod_cast i
  have j := Nat.mul_le_mul_right H (show 2 ≤ H^2 from
    (show 2 ≤ 8500000^2 by decide).trans (Nat.pow_le_pow_left large 2))
  rw [show H^2*H = H^3 by ring] at j
  omega

theorem pack_inputs {a c u w : ℕ} (pa : 0 < a) (large : 8500000 < c-a)
    (cu : c ≤ u) (ph : 4 ≤ w-u) (small : w-u+2 ≤ c-a)
    (bound : w < 2*c^(Nat.log 2 (c-a)+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3)
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u)) :
    Setup (c-a:ℕ) (w-u:ℕ) ((a:ℝ)+1) c w (w-a:ℕ) ∧
    NeedsMass (mid a c) (mid u w) (c-a:ℕ) (log ((a:ℝ)+1)-log (c-a:ℕ)) := by
  have span : c = a+(c-a) := by omega
  have top : w = a+(w-a) := by omega
  have cap := cap_c pa span large.le cube
  have hp : 0 < c-a := by omega
  have pos : 0 < w := by omega
  have low : w < 2*c^(2*Nat.log 2 (c-a)+2) :=
    bound.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega)))
  have hs : w-u ≤ c-a := by omega
  obtain ⟨fit,step⟩ := spacing_logs (Nat.sub_le c a) (by omega) (by omega : c ≤ w) hs eq
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,cube,cubic_log (Nat.sub_le _ _) hp cap,
    raw_height (by omega) hp pos low,deficit_affine (Nat.sub_le _ _) pos hs eq,fit,step,
    lower_power span eq,?_⟩,bound_one span large.le cu (by omega) hs cap eq⟩
  · exact_mod_cast large.le
  · exact_mod_cast (show 2 ≤ a+1 by omega)
  · exact_mod_cast (show c+1 = a+1+(c-a) by omega)
  · exact_mod_cast (show c+(w-u) ≤ w by omega)
  · exact_mod_cast (show w+1 = a+1+(w-a) by omega)
  · exact_mod_cast (show 0 < w-u by omega)
  · exact_mod_cast small
  exact size_by_differences span top large.le cu (by omega) hs eq

end KanePacking

/-! Output of the first scale change, including the logarithmic binomial weight. -/
namespace KanePacking
open Real Finset

lemma linked {H h z c w G x y : ℝ} (b : Setup H h z c w G)
    (hx : x = z+(H-1)/2) (hy : y = w-(h-1)/2) :
    D x y H * log z ≤ 0.251 * Lam x y H := by
  obtain ⟨p,_,near,gap,_,_⟩ := lam_bounds b hx hy
  have hp : 0 < H := by linarith only [b.base]
  have xp := hp.trans p
  have _mp : 0 < M x y := by linarith only [gap,hp]
  have lz := log_nonneg (show 1 ≤ z by linarith only [b.left])
  have t : x*log z ≤ 0.251*H^3 := by
    linarith only [b.cube,mul_le_mul_of_nonneg_right near lz,show 0 < H^3 by positivity]
  unfold D Lam
  field_simp
  linarith only [t]

lemma y_scale {H z x : ℝ} (hp : 0 < H) (zp : 0 < z)
    (hz : 2*log H-2 < log z) (lo : z ≤ x) (hi : x ≤ 1.000001*z) :
    log H+log (ratioY x H)-0.001 ≤ log z-log H ∧ -2 ≤ log (ratioY x H) := by
  have xp := zp.trans_le lo
  have m := log_le_log zp lo
  have t : log x-log z ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [tangent zp xp,hi,zp]
  unfold ratioY
  rw [log_div xp.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [t],by linarith only [hz,m]⟩

theorem setup_scales {H h z c w G x y : ℝ} (b : Setup H h z c w G)
    (hx : x = z+(H-1)/2) (hy : y = w-(h-1)/2) :
    Scales x y H (log z-log H) := by
  obtain ⟨p,lo,near,gap,ll,lu⟩ := lam_bounds b hx hy
  have hp : 0 < H := by linarith only [b.base]
  have xp := hp.trans p
  have zp : 0 < z := by linarith only [b.left]
  have hz := (wide b).1
  have third := (log_large b.base).1
  have lz : 0 < log z := by linarith only [hz,third]
  have zc := log_le_log zp (show z ≤ c by linarith only [b.base,b.identity])
  have t := zc.trans b.logc
  have sq := pow_le_pow_left₀ lz.le t 2
  have up : Lam x y H ≤ 15.2*(log H)^2 := by
    linarith only [lu,sq,sq_nonneg (log H)]
  have width : M x y ≤ 0.001*x := by
    have a : Lam x y H ≤ 0.001*H := by linarith only [up,(square_large b.base).1,hp]
    rw [Lam,div_le_iff₀ xp] at a
    apply le_of_mul_le_mul_right _ hp
    linarith only [a]
  have g := linked b hx hy
  have top : D x y H ≤ 1.28*log H := by
    apply le_of_mul_le_mul_right _ lz
    linarith only [g,lu,mul_le_mul_of_nonneg_right t lz.le,sq_nonneg (log z)]
  obtain ⟨m,n⟩ := y_scale hp zp hz lo near
  refine ⟨b.base,third,p,gap,width,up,?_,?_,top,?_,?_,m,n⟩
  · linarith only [ll]
  · linarith only [ll,hz,third]
  · rw [show log H+(log z-log H)=log z by ring]
    exact g
  linarith only [hz]

theorem from_outer_products {a c u w : ℕ} (pa : 0 < a) (large : 8500000 < c-a)
    (cu : c ≤ u) (ph : 4 ≤ w-u) (small : w-u+2 ≤ c-a)
    (bound : w < 2*c^(Nat.log 2 (c-a)+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3)
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u)) :
    Scales (mid a c) (mid u w) (c-a:ℕ) (log ((a:ℝ)+1)-log (c-a:ℕ)) ∧
    NeedsMass (mid a c) (mid u w) (c-a:ℕ) (log ((a:ℝ)+1)-log (c-a:ℕ)) := by
  obtain ⟨b,q⟩ := pack_inputs pa large cu ph small bound cube eq
  refine ⟨setup_scales b ?_ ?_,q⟩
  · rw [mid,Nat.cast_sub (by omega : a ≤ c)]
    ring
  rw [mid,Nat.cast_sub (by omega : u ≤ w)]
  ring

end KanePacking

/-! A proof that the scaled midpoint Y=x/H² must exceed 40. -/
namespace KanePacking
open Real Finset
variable {x y H X B : ℝ}

lemma direct_logs (v : Scales x y H X) (s : ratioY x H ≤ 40) (b : 1 ≤ B) :
    0 ≤ log (M x y+H) ∧ log (M x y+H) ≤ 2*log H ∧
    max 0 (log (quotQ x y H B)) ≤ log H := by
  have hp : 0 < H := by linarith only [v.base]
  have bp : 0 < B := by linarith only [b]
  have mp : 1 ≤ M x y+H := by linarith only [v.gap,v.base]
  have cap : M x y+H ≤ H^2 := by linarith only [small_move v s,sq_nonneg H]
  have g := log_le_log (zero_lt_one.trans_le mp) cap
  rw [log_pow] at g
  norm_num only [Nat.cast_ofNat] at g
  refine ⟨log_nonneg mp,g,max_le (by linarith only [v.logH]) ?_⟩
  unfold quotQ
  apply log_le_log (div_pos (zero_lt_one.trans_le mp) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  linarith only [cap,mul_le_mul_of_nonneg_right b (sq_nonneg H)]

lemma direct_loss (v : Scales x y H X) (s : ratioY x H ≤ 40) (b : 1 ≤ B) :
    quotR x y H*(1+max 0 (log (quotQ x y H B)))*log (M x y+H)/H ≤
      0.0082*log H := by
  obtain ⟨n,g,u⟩ := direct_logs v s b
  have h := (costs v).r_pos
  have hp : 0 < H := by linarith only [v.base]
  have a : quotR x y H*(1+max 0 (log (quotQ x y H B))) / H ≤ 0.0041 := by
    refine le_trans ?_ (r_cost v)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [u]) h.le) hp.le
  rw [mul_div_right_comm]
  exact (mul_le_mul a g n (by norm_num)).trans_eq (by ring)

lemma mass_direct (v : Scales x y H X) (need : NeedsMass x y H X)
    (s : ratioY x H ≤ 40) (b : 1 ≤ B) : X ≤ directBound (log H) (ratioY x H) B := by
  obtain ⟨S,n,k,good,cond,t⟩ := need B b
  have hp : 0 < H := by linarith only [v.base]
  have bp : 0 < B := by linarith only [b]
  have l := quotient_direct good cond b v.base (by linarith only [v.gap,hp]) v.high
  have a := div_le_div_of_nonneg_right l hp.le
  rw [add_div,add_div] at a
  have d := direct_loss v s b
  have ln : 0 ≤ log (B*H) := log_nonneg
    (le_trans (by linarith only [v.base] : 1 ≤ H) (le_mul_of_one_le_left hp.le b))
  have c₁ := mul_le_mul_of_nonneg_right (linear_cost v s bp)
    (show 0 ≤ log (B*H)+1 by linarith only [ln])
  have c₂ := mul_le_mul_of_nonneg_right (quadratic_cost v bp)
    (show 0 ≤ log (B*H)+1/2 by linarith only [ln])
  rw [div_mul_eq_mul_div] at c₁ c₂
  have cut : 5*log H/H ≤ 0.0002*log H := by
    rw [div_le_iff₀ hp]
    have lp : 0 ≤ log H := by linarith only [v.logH]
    linarith only [lp,mul_le_mul_of_nonneg_left v.base lp]
  unfold directBound
  rw [add_comm (log H) (log B), ← log_mul bp.ne' hp.ne']
  linarith only [a,d,t,c₁,c₂,cut]

theorem above_forty (v : Scales x y H X) (need : NeedsMass x y H X) :
    40 < ratioY x H := by
  by_contra! s
  by_cases h : ratioY x H ≤ 8
  · have m := mass_direct v need s (by norm_num : (1:ℝ) ≤ 8)
    have hp : 0 < H := by linarith only [v.base]
    have xp := hp.trans v.high
    exact (below_eight v.logH (by unfold ratioY; positivity) h).not_ge (v.initial.le.trans m)
  have m := mass_direct v need s (by norm_num : (1:ℝ) ≤ 12)
  exact (below_forty v.logH (le_of_not_ge h) s).not_ge (v.ybound.trans m)

end KanePacking

/-! Repeated quotient pairs can be discarded at a controlled logarithmic cost. -/
noncomputable section
namespace KanePacking
open Real Finset
variable {x y H X B : ℝ}

def collisionCost (H Y lam d : ℝ) :=
  (0.51*lam*(1+log lam)/H + 0.51/Y) * log (d*H^2 + H)

lemma repeated_square (v : Scales x y H X) :
    quotP x y H * (quotR x y H)^2 / H ≤ 0.51 / ratioY x H := by
  have hp : 0 < H := by linarith only [v.base]
  have xp := hp.trans v.high
  have mp : 0 < M x y := by linarith only [v.gap,hp]
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have yp : 0 < ratioY x H := by unfold ratioY; positivity
  have c := costs v
  have q : quotP x y H * (quotR x y H)^2 / H =
      2 * (pRatio x y H * quotR x y H) * quotR x y H /
        (ratioY x H * Lam x y H + 1) := by
    rw [rel_y xp hp,pRatio]
    field_simp
  rw [q,div_le_div_iff₀ (by positivity) yp]
  have a := mul_le_mul c.both c.r_cap c.r_pos.le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right a yp.le,mul_pos yp lp]

lemma repeated_log (v : Scales x y H X) :
    quotR x y H * (1 + max 0 (log (quotR x y H))) / H ≤
    0.51 * Lam x y H * (1 + log (Lam x y H)) / H := by
  have c := costs v
  have lp : 1 ≤ Lam x y H := by linarith only [v.strong]
  have a : max 0 (log (quotR x y H)) ≤ log (Lam x y H) :=
    max_le (log_nonneg lp) (log_le_log c.r_pos (by linarith only [lp,c.r_cap]))
  apply div_le_div_of_nonneg_right _ (by linarith only [v.base])
  exact mul_le_mul (by linarith only [lp,c.r_cap]) (by linarith only [a])
    (add_nonneg zero_le_one (le_max_left _ _)) (by linarith only [lp])

theorem thin (v : Scales x y H X) (need : NeedsMass x y H X) (b : 1 ≤ B) :
    ∃ (S : Finset ℕ) (n k : ℕ → ℕ), Good x y H S n k ∧
      Set.InjOn (fun s => (n s,k s)) (S : Set ℕ) ∧ (∀ s ∈ S, B*H < (s:ℝ)) ∧
      X ≤ 1.108*B-1+5*log H/H+collisionCost H (ratioY x H) (Lam x y H) (D x y H) +
        (∑ s ∈ S, log s)/H := by
  have hp : 0 < H := by linarith only [v.base]
  obtain ⟨T,n,k,good,cond,cap⟩ := need B b
  obtain ⟨S,sub,unique,loss⟩ := quotient_trim good cond b v.base
    (by linarith only [v.gap,hp]) v.high
  have keep : Good x y H S n k :=
    ⟨fun s a => good.odd s (sub a), fun s a => good.pos s (sub a),
     fun s a => good.left s (sub a), fun s a => good.right s (sub a)⟩
  refine ⟨S,n,k,keep,unique,fun s h => (cond s (sub h)).2,?_⟩
  have m : D x y H*H^2 = M x y := div_mul_cancel₀ _ (by positivity)
  have g := div_le_div_of_nonneg_right loss hp.le
  rw [add_div,mul_div_right_comm _ (log (M x y+H)),add_div] at g
  have l := log_nonneg (show 1 ≤ M x y+H by linarith only [v.base,v.gap])
  have r := mul_le_mul_of_nonneg_right (add_le_add (repeated_log v) (repeated_square v)) l
  rw [collisionCost,m]
  linarith only [cap,g,r]

end KanePacking
end
end

/- Source module LowerBox -/
section
/-! The region left by the two direct quotient estimates. -/
noncomputable section
namespace KanePacking
open Real Finset

structure Region (x y H X : ℝ) : Prop extends Scales x y H X where
  mass : NeedsMass x y H X
  forty : 40 < ratioY x H
  lam : 70.7 ≤ Lam x y H
  near : Lam x y H ≤ 0.000472 * H
  plus : 1980 * H ≤ M x y
  dp : 0 < D x y H
  identity : D x y H * H = ratioY x H * Lam x y H

variable {x y H X B R : ℝ}

theorem region (s : Scales x y H X) (n : NeedsMass x y H X) : Region x y H X := by
  have hp : 0 < H := by linarith only [s.base]
  have xp := hp.trans s.high
  have mp : 0 < M x y := by linarith only [hp,s.gap]
  have y0 := above_forty s n
  have l := log_le_log (by norm_num) y0.le
  have ll : 70.7 ≤ Lam x y H := by linarith only [s.lower,s.logH,s.ybound,l,log_forty]
  have hi := (square_large s.base).1
  have g : 1980 * H ≤ M x y := by
    rw [← le_div_iff₀ hp,← rel_y xp hp]
    exact le_trans (by norm_num) (mul_le_mul y0.le ll (by norm_num) (by positivity))
  refine ⟨s,n,y0,ll,?_,g,?_,ratio_identity hp xp⟩
  · linarith only [s.upper,hi,hp]
  unfold D
  positivity

def rep (H l : ℝ) := 0.51*l*(1+log l)/H

lemma rep_upper (v : Region x y H X) :
    rep H (Lam x y H) ≤ 0.00412 := by
  have hp : 0 < H := by linarith only [v.base]
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have l := log_le_log lp (show Lam x y H ≤ H by linarith only [v.near,hp])
  unfold rep
  rw [div_le_iff₀ hp]
  have m : 0 ≤ 1+log H := by linarith only [v.logH]
  linarith only [mul_le_mul_of_nonneg_left l lp.le,
    mul_le_mul_of_nonneg_right v.upper m,(square_large v.base).1,
    cube_scale v.logH hp,hp]

lemma rep_200 (v : Region x y H X) (h : Lam x y H ≤ 200) :
    rep H (Lam x y H) ≤ 0.00009 := by
  have hp : 0 < H := by linarith only [v.base]
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have m := log_le_log lp h
  rw [show (200:ℝ)=2^3*5^2 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow] at m
  norm_num only [Nat.cast_ofNat] at m
  have l : log (Lam x y H) ≤ 5.3 := by linarith only [m,log_two_lt_d9,log_five_lt_d9]
  unfold rep
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left l lp.le,h,v.base]

lemma charge8 (v : Region x y H X) (b : 1 < B) (r : 0 < R)
    (c : c0 (Lam x y H) R < B) :
    X ≤ 1.108*B-1+5*log H/H+collisionCost H (ratioY x H) (Lam x y H) (D x y H) +
      bound8 H B (D x y H) (Lam x y H) R := by
  obtain ⟨S,n,k,good,unique,cut,cap⟩ := thin v.toScales v.mass b.le
  have xp : 0 < x := by linarith only [v.base,v.high]
  have tail := pack8 good unique xp v.base v.plus b cut r c
  exact cap.trans (by gcongr)

end KanePacking
end
end

/- Source module LowerPrice -/
section
/-! A monotone estimate for (8), also used to close the final tail of (16). -/
noncomputable section
namespace KanePacking
open Real

def cost8 (L B g w S : ℝ) :=
  1.001 / B * (S * (2*L + 4) + g * (L + 1)) +
  2 * (c0 w S + 1.002 / w) / (B * (1 - c0 w S / B)) *
    (L + 1 + g/S * (2*L/3 + 4/9)) +
  2.002 / (w * S * (1 - c0 w S / B)) *
    (2*L + 4 + g*(L + 1)/S)

lemma c_antitone {w l S : ℝ} (pw : 0 < w) (ps : 0 < S) (le : w ≤ l) :
    c0 l S ≤ c0 w S := by unfold c0; gcongr

lemma cost_mono {p L B d g w l S : ℝ} (pp : 0 ≤ p) (up : p ≤ L) (pd : 0 ≤ d)
    (pg : d ≤ g) (pw : 0 < w) (pl : w ≤ l) (pb : 0 < B) (ps : 0 < S)
    (c : c0 w S < B) :
    cost8 p B d l S ≤ cost8 L B g w S := by
  have ph := pw.trans_le pl
  have pg' := pd.trans pg
  have pl' := pp.trans up
  have k := c_antitone pw ps pl
  have m : 0 < 1-c0 w S / B := sub_pos.mpr ((div_lt_one pb).mpr c)
  have n : 0 < 1-c0 l S / B := sub_pos.mpr ((div_lt_one pb).mpr (k.trans_lt c))
  have z : 0 < c0 l S := by unfold c0; positivity
  have y : 0 < c0 w S := by unfold c0; positivity
  unfold cost8
  gcongr

lemma cost_cover {x y H X w g B S k : ℝ} (v : Region x y H X)
    (pw : 0 < w) (ll : w ≤ Lam x y H) (dd : D x y H ≤ g)
    (b : 1 < B) (s : 0 < S) (c : c0 w S < B) (k₀ : log B ≤ k) :
    bound8 H B (D x y H) (Lam x y H) S ≤ cost8 (log H+k) B g w S := by
  have hp : 0 < H := by linarith only [v.base]
  have bp := zero_lt_one.trans b
  have a : 0 ≤ log (B*H) :=
    log_nonneg (by linarith only [v.base,mul_le_mul_of_nonneg_right b.le hp.le])
  have l : log (B*H) ≤ log H+k := by
    rw [log_mul bp.ne' hp.ne']
    linarith only [k₀]
  exact cost_mono a l v.dp.le dd pw ll bp s c

lemma small_rep {x y H X E Y : ℝ} (v : Region x y H X)
    (d : D x y H ≤ 1/2) (e : rep H (Lam x y H) ≤ E)
    (py : 0 < Y) (y0 : Y ≤ ratioY x H) :
    collisionCost H (ratioY x H) (Lam x y H) (D x y H) ≤
      (E+0.51/Y)*(2*log H) := by
  have hp : 0 < H := by linarith only [v.base]
  have lp : 1 ≤ Lam x y H := by linarith only [v.lam]
  have pp := zero_lt_one.trans_le lp
  have a := log_nonneg lp
  have yp := py.trans_le y0
  have z : 0 < rep H (Lam x y H) := by unfold rep; positivity
  have l : 0 < D x y H*H^2 + H := by have := v.dp; positivity
  have u : D x y H*H^2 + H ≤ H^2 := by
    linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg H),
      mul_le_mul_of_nonneg_right v.base hp.le,hp]
  have t := log_le_log l u
  rw [log_pow] at t
  norm_num only [Nat.cast_ofNat] at t
  unfold collisionCost
  change (rep H (Lam x y H) + _) * _ ≤ _
  have lpH : 0 ≤ log H := by linarith only [v.logH]
  refine (mul_le_mul_of_nonneg_left t (by positivity :
    0 ≤ rep H (Lam x y H) + 0.51/ratioY x H)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add e (by gcongr)

lemma small_price {x y H X w g B S k E Y r : ℝ} (v : Region x y H X)
    (d : D x y H ≤ 1/2) (e : rep H (Lam x y H) ≤ E)
    (py : 0 < Y) (y0 : Y ≤ ratioY x H) (ry : r ≤ log Y)
    (pw : 0 < w) (ll : w ≤ Lam x y H) (dd : D x y H ≤ g)
    (b : 1 < B) (s : 0 < S) (c : c0 w S < B) (k₀ : log B ≤ k) :
    log H + r - 0.001 ≤ 1.108*B-1+0.000001*log H +
      (E+0.51/Y)*(2*log H) + cost8 (log H+k) B g w S := by
  have cut := charge8 v b s ((c_antitone pw s ll).trans_lt c)
  have hi := cost_cover v pw ll dd b s c k₀
  have loss := small_rep v d e py y0
  have ap : 0 ≤ log H := by linarith only [v.logH]
  have err : 5*log H/H ≤ 0.000001*log H := by
    rw [div_le_iff₀ (by linarith only [v.base])]
    linarith only [ap,mul_le_mul_of_nonneg_left v.base ap]
  linarith only [cut,hi,loss,err,v.ybound,ry,log_le_log py y0]

end KanePacking
end
end

/- Source module CheckMoments -/
section
/-! Uniform estimates for summing a strip with J shifts. -/
namespace KanePacking
open Real Finset

lemma inverse_narrow {J : ℕ} (h : 2 ≤ J) :
    (∑ j ∈ Ico 1 J, (j:ℝ)⁻¹) ≤ (J:ℝ)/2 := by
  induction J,h using Nat.le_induction with
  | base => norm_num [show Ico 1 2 = ({1}:Finset ℕ) by decide]
  | succ n h ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n),Nat.cast_succ]
    have hi : (2:ℝ) ≤ n := by exact_mod_cast h
    have k : (n:ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hi
    linarith only [ih,k]

lemma inverse_wide {J : ℕ} (h : 2 ≤ J) (u : J ≤ 64) :
    (∑ j ∈ Ico 1 J, (j:ℝ)⁻¹) ≤ 6 := by
  let n := J-1
  have q : 0 < n := by unfold n; omega
  have b : (n:ℝ) ≤ 2^6 := by exact_mod_cast (show n ≤ 2^6 by unfold n; omega)
  have a := log_le_log (by positivity) b
  rw [log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  have g := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at g
  rw [show Ico 1 J = Icc 1 n by ext i; simp only [mem_Ico,mem_Icc]; unfold n;omega]
  linarith only [a,g,log_two_lt_d9]

lemma moments {J : ℕ} (h : 1 ≤ J) :
    (∑ j ∈ Ico 1 J, (j:ℝ)) = (J:ℝ)*(J-1)/2 ∧
    (∑ j ∈ Ico 1 J, (j:ℝ)^2) = (J:ℝ)*(J-1)*(2*J-1)/6 := by
  induction J,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h,sum_Ico_succ_top h,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

lemma const_strip {J : ℕ} (h : 1 ≤ J) (a : ℝ) :
    (∑ _j ∈ Ico 1 J, a) = ((J:ℝ)-1)*a := by
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h,Nat.cast_one]

lemma weight_moments {J : ℕ} (h : 1 ≤ J) :
    (∑ j ∈ Ico 1 J, ((J:ℝ)-j+0.255)/J) ≤ (J:ℝ)/2 ∧
    (∑ j ∈ Ico 1 J, ((J:ℝ)-j+0.255)/J*j) ≤ (J:ℝ)^2/6+0.13*J := by
  have hj : (1:ℝ) ≤ J := by exact_mod_cast h
  have jp := zero_lt_one.trans_le hj
  constructor
  · rw [← sum_div,sum_add_distrib,sum_sub_distrib,const_strip h,const_strip h,(moments h).1,
      div_le_iff₀ jp]
    linarith only [hj]
  simp_rw [div_mul_eq_mul_div,add_mul,sub_mul,← sq]
  rw [← sum_div,sum_add_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum,(moments h).1,
    (moments h).2,div_le_iff₀ jp]
  linarith only [hj,sq_nonneg (J:ℝ)]

end KanePacking
end

/- Source module CheckSum -/
section
/-! Envelope sums without a variable-length harmonic calculation. -/
noncomputable section
namespace KanePacking
open Real Finset

def envF (B J g v : ℝ) :=
  2.027/(J*B) * (0.5*(J-1)+(1.52/B+1.546*g/B^2)*min (J/2) 6) +
    0.58*v/J * (2.68*g/B^2*min (J/2) 6+1.8*(J-1))

def envG (B J d w e : ℝ) :=
  4.056/w * ((1.156/B+2.1/d)*(J/2) + B/d*(J^2/6+0.13*J)) +
    e * (2.252*B^2/d*(J^2/6+0.13*J)+J/2)

lemma sum_two {J : ℕ} (p : 1 ≤ J) (u v : ℝ) :
    (∑ j ∈ Ico 1 J, (u+v/(j:ℝ))) = ((J:ℝ)-1)*u + v*∑ j ∈ Ico 1 J, (j:ℝ)⁻¹ := by
  simp only [div_eq_mul_inv,sum_add_distrib,← mul_sum,const_strip p]

variable {B d H l : ℝ}

lemma sum_envelope_f {J : ℕ} (p : 2 ≤ J) (cap : J ≤ 64)
    (b : 0 < B) (h : 0 < H) (k : 0 < d) (a : 0 < l) :
    (∑ j ∈ Ico 1 J,
      (2.027/((J:ℝ)*B)*(0.5+(1.52/B+1.546*d/B^2)/(j:ℝ)) +
       0.58*l/((J:ℝ)*H)*(2.68*d/B^2/(j:ℝ)+1.8))) ≤ envF B J d (l/H) := by
  have q : 1 ≤ J := by omega
  have r : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have s := le_min (inverse_narrow p) (inverse_wide p cap)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_two q]
  simp_rw [add_comm (_ / (↑(_ : ℕ) : ℝ)) (1.8:ℝ)]
  rw [sum_two q]
  unfold envF
  rw [show 0.58*l/((J:ℝ)*H) = 0.58*(l/H)/J by ring]
  have l₁ := mul_le_mul_of_nonneg_left s
    (show 0 ≤ 2.027/((J:ℝ)*B)*(1.52/B+1.546*d/B^2) by positivity)
  have l₂ := mul_le_mul_of_nonneg_left s
    (show 0 ≤ 0.58*(l/H)/J*(2.68*d/B^2) by positivity)
  linarith only [l₁,l₂]

lemma sum_envelope_g {J : ℕ} (p : 2 ≤ J)
    (b : 0 < B) (h : 0 < H) (k : 0 < d) (a : 0 < l) :
    (∑ j ∈ Ico 1 J, ((J:ℝ)-j+0.255)/J * (4.056/l*(1.156/B+2.1/d+B/d*(j:ℝ))+
        (2.252*B^2/d*(j:ℝ)+1)/H)) ≤ envG B J d l (1/H) := by
  obtain ⟨s,t⟩ := weight_moments (J:=J) (by omega)
  let w := fun j : ℕ => ((J:ℝ)-j+0.255)/J
  let u := 4.056/l*(1.156/B+2.1/d)+1/H
  let v := 4.056/l*(B/d)+2.252*B^2/d/H
  have e : ∀ j : ℕ, w j * (4.056/l*(1.156/B+2.1/d+B/d*(j:ℝ))+
        (2.252*B^2/d*(j:ℝ)+1)/H) = u*w j + v*(w j*j) := by
    intro j
    unfold u v
    ring
  change (∑ j ∈ Ico 1 J, w j * _) ≤ _
  simp_rw [e,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left s (show 0 ≤ u by unfold u; positivity))
    (mul_le_mul_of_nonneg_left t (show 0 ≤ v by unfold v; positivity))).trans_eq ?_
  unfold u v envG
  ring

end KanePacking
end
end

/- Source module WidthNumbers -/
section
namespace KanePacking.Width

open Real

variable {B D H lam t x y u : ℝ} {j J : ℕ}

lemma envelope_data (hB : 8 ≤ B) (hj : 1 ≤ j) :
    0 < 1/(B*(j:ℝ)) ∧ x_j B j = 1-2.002*(1/(B*(j:ℝ))) ∧
    y_j (2*B) j = 1+1.001*(1/(B*(j:ℝ))) ∧
    0.749 ≤ x_j B j ∧ y_j (2*B) j ≤ 1.126 ∧ R_j B j ≤ 1.011 := by
  have bp : 0 < B := by linarith
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp' : 0 < (j:ℝ) := by linarith
  have bj : (8:ℝ) ≤ B*j := by linarith only [hB,mul_le_mul_of_nonneg_left jp bp.le]
  have pt : 0 < 1/(B*(j:ℝ)) := by positivity
  have ut : 1/(B*(j:ℝ)) ≤ 1/8 := by exact one_div_le_one_div_of_le (by norm_num) bj
  have x : x_j B j = 1-2.002*(1/(B*(j:ℝ))) := by unfold x_j; ring
  have y : y_j (2*B) j = 1+1.001*(1/(B*(j:ℝ))) := by unfold y_j; ring
  have lx : 0.749 ≤ x_j B j := by linarith only [x,ut]
  refine ⟨pt,x,y,lx,by linarith only [y,ut],?_⟩
  have ux : 0 < x_j B j := by linarith only [lx]
  have bd : 64*0.749 ≤ B^2*(j:ℝ)^2*x_j B j := by
    rw [←mul_pow]
    exact mul_le_mul (by rw [show (64:ℝ)=8^2 by norm_num]; exact pow_le_pow_left₀ (show (0:ℝ) ≤ 8 by norm_num) bj 2)
       lx (by norm_num) (by positivity)
  unfold R_j
  apply (sqrt_le_left (by norm_num)).mpr
  have h : 1.001^2/(B^2*(j:ℝ)^2*x_j B j) ≤ (0.022:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [bd])
  linarith only [h]

lemma root_envelope (pt : 0 < t) (xx : x = 1-2.002*t) (yy : y = 1+1.001*t)
    (hx : 0.749 ≤ x) :
    0.8654 ≤ sqrt x ∧ 1/sqrt x ≤ 1.156 ∧
    1/sqrt x - 1/(2*sqrt y) ≤ 0.5 + 1.52*t ∧
    2*sqrt y-sqrt x ≤ 1+2.1*t := by
  have px : 0 < x := by linarith
  have py : 1 ≤ y := by linarith
  have ux : sqrt x ≤ 1 := (sqrt_le_left (by norm_num)).mpr (by linarith)
  have lx : 0.8654 ≤ sqrt x := (le_sqrt (by norm_num) px.le).mpr (by linarith)
  have ly : 1 ≤ sqrt y := by simpa using sqrt_le_sqrt py
  have sl : 1 - sqrt x ≤ 1.074*t := by
    have h := mul_le_mul_of_nonneg_left lx (sub_nonneg.mpr ux)
    linarith only [h,sq_sqrt px.le,xx,pt]
  have su : sqrt y - 1 ≤ 0.5005*t := by
    linarith only [sq_nonneg (sqrt y-1),sq_sqrt (show 0 ≤ y by linarith),yy]
  have fx : 1/sqrt x ≤ 1+1.25*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left lx pt.le,sl,pt]
  have fy : 0.5-0.27*t ≤ 1/(2*sqrt y) := by
    rw [le_div_iff₀ (by linarith only [ly])]
    linarith only [mul_le_mul_of_nonneg_left ly pt.le,su,pt]
  refine ⟨lx,?_,by linarith only [fx,fy],by linarith only [su,sl,pt]⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [lx]

lemma envelope_log (hx : 0.749 ≤ x) (py : 0 < y) (hy : y ≤ 1.126) :
    log (4*y/x) ≤ 1.8 := by
  have px : 0 < x := by linarith
  have le : 4*y/x ≤ 2*3*1.003 := (div_le_iff₀ px).mpr (by linarith only [hx,hy])
  have h := log_le_log (show 0 < 4*y/x by positivity) le
  rw [log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)] at h
  linarith only [h,log_two_lt_d9,log_three_lt_d9,
    log_le_sub_one_of_pos (show (0:ℝ) < 1.003 by norm_num)]

end KanePacking.Width
end

/- Source module WidthMajorants -/
section
namespace KanePacking.Width

open Real

variable {B D H lam t x y u R b z : ℝ}

private lemma envelope_mul {a b c d : ℝ} (h : a ≤ b) (g : c ≤ d)
    (p : 0 ≤ a) (q : 0 ≤ d) : a*c ≤ b*d :=
  (mul_le_mul_of_nonneg_left g p).trans (mul_le_mul_of_nonneg_right h q)

lemma first_envelope (hB : 0 < B) (hz : 0 < z) (pt : 0 < t) (pu : 0 < u)
    (pr : 0 ≤ R) (hr : R ≤ 1.011) (hx : 0.749 ≤ x)
    (ix : 1/sqrt x ≤ 1.156)
    (ex : 1/sqrt x - 1/(2*sqrt y) ≤ 0.5+1.52*t) :
    2*1.001^2*R/(z*B)*((1+u/x)/sqrt x - 1/(2*sqrt y)) ≤
    2.027/(z*B)*(0.5+1.52*t+1.546*u) := by
  have px : 0 < x := by linarith
  refine envelope_mul (div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity))
      ?_ (by positivity) (by positivity)
  rw [show (1+u/x)/sqrt x = 1/sqrt x + (u/x)*(1/sqrt x) by ring]
  have h : (u/x)*1.156 ≤ 1.546*u := by
    rw [div_mul_eq_mul_div,div_le_iff₀ px]
    linarith only [mul_le_mul_of_nonneg_left hx pu.le,pu]
  linarith only [ex,(mul_le_mul_of_nonneg_left ix (show 0 ≤ u/x by positivity)).trans h]

lemma second_envelope (hz : 0 < z) (hh : 0 < H) (hl : 0 < lam)
    (pb : 0 < b) (hb : H ≤ lam*b) (pu : 0 < u) (hx : 0.749 ≤ x)
    (sx : 0.8654 ≤ sqrt x) (ly : log (4*y/x) ≤ 1.8) :
    1.001/(2*z*b*sqrt x)*(2*u/x+log (4*y/x)) ≤
    0.58*lam/(z*H)*(2.68*u+1.8) := by
  have px : 0 < x := by linarith
  refine envelope_mul ?_ (add_le_add ?_ ly) (by positivity) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul hb sx (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h hz.le,mul_pos hz hh]
  · rw [div_le_iff₀ px]
    linarith only [mul_le_mul_of_nonneg_left hx pu.le,pu]

lemma third_envelope (hB : 0 < B) (hd : 0 < D) (hh : 0 < H)
    (hl : 0 < lam) (pb : 0 < b) (hb : lam*b ≤ 1.0005*H)
    (pr : 0 ≤ R) (hr : R ≤ 1.011) (hz : 0 < z)
    (ix : 1/sqrt x ≤ 1.156)
    (ey : 2*sqrt y-sqrt x ≤ 1+2.1*(1/(B*z))) :
    4*b/H*1.001*R*((1/sqrt x)/B+(2*sqrt y-sqrt x)*z*B/D) ≤
    4.056/lam*(1.156/B + 2.1/D + B/D*z) := by
  refine envelope_mul ?_ ?_ (by positivity) (by positivity)
  · rw [show 4*b/H*1.001*R=(4*1.001*b*R)/H by ring,div_le_div_iff₀ hh hl]
    linarith only [mul_le_mul hb hr pr (by positivity),hh]
  · calc
      _ ≤ 1.156/B + (1+2.1*(1/(B*z)))*z*B/D := by
        exact add_le_add (div_le_div_of_nonneg_right ix hB.le)
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ey hz.le) hB.le) hd.le)
      _ = _ := by field_simp; ring

lemma envelope_delta (hB : 8 ≤ B) (hz : 0 < z) (hu : u ≤ z) :
    0 ≤ (z-u+2.01/B+0.003)/z ∧
    (z-u+2.01/B+0.003)/z ≤ (z-u+0.255)/z := by
  have bp : 0 < B := by linarith
  have nn : 0 ≤ z-u := sub_nonneg.mpr hu
  have p : 2.01/B ≤ 0.252 := (div_le_iff₀ bp).mpr (by linarith only [hB])
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith only [p]) hz.le⟩

lemma envelope_Z {j : ℕ} (hB : 0 < B) (hd : 0 < D) (hy : y_j (2*B) j ≤ 1.126) :
    Z_j (2*B) j D ≤ 2.252*B^2/D*(j:ℝ) := by
  unfold Z_j
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hd]
  linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ B^2*(j:ℝ)*D by positivity)]

end KanePacking.Width
end

/- Source module WidthEnvelope -/
section
namespace KanePacking

open Real Width

variable {B D H lam : ℝ} {j J : ℕ}

private lemma normalized_G (bp : 0 < B) (jp : 0 < (j:ℝ)) (hd : 0 < D)
    (px : 0 < x_j B j) (py : 0 < y_j (2*B) j) :
    sqrt ((j:ℝ)/(2*D)) *
      (1/sqrt (A_j B j D) + 2*(sqrt (Z_j (2*B) j D) - sqrt (A_j B j D))) =
      (1/sqrt (x_j B j))/B +
        (2*sqrt (y_j (2*B) j)-sqrt (x_j B j))*(j:ℝ)*B/D := by
  let t := sqrt ((j:ℝ)/(2*D))
  let u := sqrt (x_j B j)
  let v := sqrt (y_j (2*B) j)
  have tp : 0 < t := by unfold t; positivity
  have up : 0 < u := by unfold u; positivity
  have a : sqrt (A_j B j D) = B*u*t := root_form bp.le px.le j D
  have z : sqrt (Z_j (2*B) j D) = 2*B*v*t :=
    root_form (show 0 ≤ 2*B by positivity) py.le j D
  have sq : t^2 = (j:ℝ)/(2*D) := sq_sqrt (by positivity)
  rw [a,z,mul_add,show t*(1/(B*u*t)) = (1/u)/B by field_simp,
    show t*(2*(2*B*v*t-B*u*t)) = 2*(2*B*v-B*u)*t^2 by ring,sq]
  unfold v u
  ring

theorem width_envelope (hB : 8 ≤ B) (hd : 0 < D) (hh : 0 < H)
    (hl : 0 < lam) (ll : lam ≤ 0.001*H) (hJ : 2 ≤ J) (hj : 1 ≤ j) (hjJ : j < J) :
    F_j B (2*B) D H (H/lam+1/2) j J ≤
      2.027/((J:ℝ)*B)*(0.5+(1.52/B+1.546*D/B^2)/(j:ℝ)) +
      0.58*lam/((J:ℝ)*H)*(2.68*D/B^2/(j:ℝ)+1.8) ∧
    G_j B (2*B) D H (H/lam+1/2) j J ≤
      ((J:ℝ)-j+0.255)/J * (4.056/lam*(1.156/B+2.1/D+B/D*(j:ℝ))+
        (2.252*B^2/D*(j:ℝ)+1)/H) := by
  have bp : 0 < B := by linarith
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have zp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have jz : (j:ℝ) ≤ J := by exact_mod_cast hjJ.le
  let b := H/lam+1/2
  have pb : 0 < b := by unfold b; positivity
  have eq : lam*b = H+lam/2 := by unfold b; field_simp
  have lb : H ≤ lam*b := by linarith only [hl,eq]
  have ub : lam*b ≤ 1.0005*H := by linarith only [ll,eq]
  obtain ⟨pt,xx,yy,hx,hy,hr⟩ := envelope_data hB hj
  have r0 : 0 ≤ R_j B j := sqrt_nonneg _
  have px : 0 < x_j B j := by linarith only [hx]
  have py : 0 < y_j (2*B) j := by linarith only [yy,pt]
  obtain ⟨sx,ix,ex,ey⟩ := root_envelope pt xx yy hx
  constructor
  · let u := D/(B^2*(j:ℝ))
    have pu : 0 < u := by unfold u; positivity
    have h₁ := first_envelope bp zp pt pu r0 hr hx ix ex
    have h₂ := second_envelope zp hh hl pb lb pu hx sx (envelope_log hx py hy)
    have A : 1/(2*A_j B j D) = u/x_j B j := by
      unfold A_j u
      field_simp
    have A' : 1/A_j B j D = 2*u/x_j B j := by
      unfold A_j u
      field_simp
    have Z : Z_j (2*B) j D/A_j B j D = 4*y_j (2*B) j/x_j B j := by
      unfold Z_j A_j
      field_simp
      <;> ring
    unfold F_j
    rw [A,A',Z]
    refine (add_le_add ?_ ?_)
    · refine le_trans (le_of_eq ?_) (h₁.trans (le_of_eq ?_))
      · ring
      · unfold u
        ring
    · refine h₂.trans (le_of_eq ?_)
      unfold u
      ring
  · obtain ⟨pδ,bδ⟩ := envelope_delta hB zp jz
    have h₃ := third_envelope bp hd hh hl pb ub r0 hr jp ix ey
    have h₄ := div_le_div_of_nonneg_right
      (add_le_add (envelope_Z bp hd hy) (le_refl (1:ℝ))) hh.le
    unfold G_j
    rw [mul_assoc (4*b/H*1.001*R_j B j) (sqrt ((j:ℝ)/(2*D))),normalized_G bp jp hd px py]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) pδ).trans ?_
    exact mul_le_mul_of_nonneg_right bδ (by positivity)


end KanePacking
end

/- Source module PackFit -/
section
namespace KanePacking
open Real

theorem strip_fit {H B d : ℝ} {J : ℕ} (hh : 8500000 ≤ H) (hd : 1/2 ≤ d)
    (hb : 8 ≤ B) (cap : B ≤ 512) (hw : B*((J:ℝ)+2)^2 ≤ 42499*d) :
    2000 < P0 H B d ∧ ((J:ℝ)+2)^2 < 0.01*P0 H B d := by
  have dp : 0 < d := by linarith
  have bp : 0 < B := by linarith
  have m := mul_le_mul_of_nonneg_left hh dp.le
  unfold P0
  constructor <;> field_simp <;> linarith only [m,hd,cap,hw]

theorem strip_fit64 {H B d : ℝ} {J : ℕ} (hh : 8500000 ≤ H) (hd : 1/2 ≤ d)
    (hb : 8 ≤ B) (cap : B ≤ 512) (hj : J ≤ 64) (hw : J ≤ 4 ∨ B ≤ 9.75*d) :
    2000 < P0 H B d ∧ ((J:ℝ)+2)^2 < 0.01*P0 H B d := by
  have bp : 0 < B := by linarith
  apply strip_fit hh hd hb cap
  rcases hw with h|h
  · have u : (J:ℝ)+2 ≤ 6 := by linarith [show (J:ℝ) ≤ 4 by exact_mod_cast h]
    have v : B*((J:ℝ)+2)^2 ≤ 512*6^2 := by gcongr
    linarith
  · have u : (J:ℝ)+2 ≤ 66 := by linarith [show (J:ℝ) ≤ 64 by exact_mod_cast hj]
    have v : B*((J:ℝ)+2)^2 ≤ 9.75*d*66^2 := by gcongr
    linarith

namespace ZeroCap

lemma small_log {x : ℝ} (hx : 0 < x) (h : x ≤ 2.001) : log x ≤ 0.7 := by
  have a := log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [log_div hx.ne' (by norm_num)] at a
  linarith only [h,a,log_two_lt_d9]

lemma large_log {x : ℝ} (hx : 0 < x) (h : x ≤ 2051) :
    max 0 (log x) ≤ 8 := by
  have a := log_le_sub_one_of_pos (show 0 < x/2^11 by positivity)
  rw [log_div hx.ne' (by norm_num),log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  exact max_le (by norm_num) (by linarith only [h,a,log_two_lt_d9])

lemma eta_le {d l : ℝ} (hd : 1/2 ≤ d) (hl : 70.7 ≤ l) :
    0 < eta d l ∧ eta d l ≤ 1.115 := by
  have p : 0 < d := by linarith
  have r : 0 < l := by linarith
  unfold eta theta
  refine ⟨by positivity,?_⟩
  field_simp
  linarith only [mul_le_mul hd hl (by norm_num) p.le]

end ZeroCap
end KanePacking
end

/- Source module PackZeroMain -/
section
namespace KanePacking.ZeroCap
open Real

lemma diff (H B d : ℝ) (hb : 0 < B) : Q H B d - P0 H B d = (d*H+3)/(2*B) := by
  unfold Q P0
  field_simp
  ring

lemma span {H B d : ℝ} (hh : 8500000 ≤ H) (hd : 1/2 ≤ d) (hb : 8 ≤ B) :
    0 < P0 H B d ∧ Q H B d/P0 H B d ≤ 2.001 ∧ H/P0 H B d ≤ 4.004*B := by
  have hp : 0 < H := by linarith
  have dp : 0 < d := by linarith
  have bp : 0 < B := by linarith
  have dh : 4250000 ≤ d*H := by linarith only [mul_le_mul hd hh (by norm_num) dp.le]
  have pp : 0 < P0 H B d := by unfold P0; exact div_pos (by linarith) (by positivity)
  refine ⟨pp,(div_le_iff₀ pp).mpr ?_,(div_le_iff₀ pp).mpr ?_⟩
  · unfold Q P0
    field_simp
    linarith only [dh]
  · unfold P0
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right hd hp.le]

lemma weighted {H B d l t : ℝ}
    (hh : 8500000 ≤ H) (hd : 1/2 ≤ d) (hl : 70.7 ≤ l) (hb : 8 ≤ B) (hj : 2 ≤ t) :
    let E := eta d l/(d*H)
    let c := theta d l/H
    (Q H B d - P0 H B d + t)/(t*H) +
      (2*E*(Q H B d-P0 H B d)/t + 2*theta d l * log (Q H B d/P0 H B d) +
        2*c*(Q H B d-P0 H B d)) ≤
      (d+2.24)/(2*B*t)+1.4/(d*l)+1.001/(l*B)+0.2*B/H := by
  have hp : 0 < H := by linarith
  have dp : 0 < d := by linarith
  have lp : 0 < l := by linarith
  have bp : 0 < B := by linarith
  have tp : 0 < t := by linarith
  have dh : 4250000 ≤ d*H := by linarith only [mul_le_mul hd hh (by norm_num) dp.le]
  have base : (Q H B d-P0 H B d+t)/(t*H) ≤ d/(2*B*t)+0.2*B/H := by
    have a : (Q H B d-P0 H B d+t)/(t*H) =
        d/(2*B*t)+(1+3/(2*B*t))/H := by rw [diff H B d bp]; field_simp; ring
    rw [a]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hp.le
    have b : 3/(2*B*t) ≤ (0.1:ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by
        linarith only [mul_le_mul hb hj (by norm_num) bp.le])
    linarith only [b,hb]
  have q : 2*(eta d l/(d*H))*(Q H B d - P0 H B d)/t ≤ 2.24/(2*B*t) := by
    rw [diff H B d bp]
    field_simp
    have z := (eta_le hd hl).2
    linarith only [z,mul_le_mul_of_nonneg_right z (mul_nonneg dp.le hp.le),dh]
  have w : 2*theta d l*log (Q H B d/P0 H B d) ≤ 1.4/(d*l) := by
    obtain ⟨pp,a,_⟩ := span hh hd hb
    have r := small_log (by unfold Q; positivity) a
    unfold theta
    field_simp
    linarith only [r]
  have v : 2*(theta d l/H)*(Q H B d - P0 H B d) ≤ 1.001/(l*B) := by
    rw [diff H B d bp]
    unfold theta
    field_simp
    linarith only [dh]
  dsimp only
  rw [add_div d 2.24]
  linarith only [base,q,w,v]

end KanePacking.ZeroCap
end

/- Source module PackZeroCap -/
section
namespace KanePacking
open Real

namespace ZeroCap

lemma factor {H B d l : ℝ}
    (hh : 8500000 ≤ H) (hd : 1/2 ≤ d) (hl : 70.7 ≤ l) (hb : 8 ≤ B) :
    0 ≤ 1+eta d l/(d*H)*(Q H B d+P0 H B d) ∧
    1+eta d l/(d*H)*(Q H B d+P0 H B d) ≤ 1.21 := by
  have hp : 0 < H := by linarith
  have dp : 0 < d := by linarith
  have bp : 0 < B := by linarith
  have dh : 4250000 ≤ d*H := by linarith only [mul_le_mul hd hh (by norm_num) dp.le]
  have p := (span hh hd hb).1
  obtain ⟨ep,e⟩ := eta_le hd hl
  have qp : 0 < Q H B d := by unfold Q; positivity
  refine ⟨by positivity,?_⟩
  unfold Q P0
  field_simp
  linarith only [e,dh,mul_le_mul_of_nonneg_right e (mul_nonneg dp.le hp.le),
    mul_le_mul_of_nonneg_right hb (mul_nonneg dp.le hp.le)]

lemma remainder {H B d l t : ℝ}
    (hh : 8500000 ≤ H) (hd : 1/2 ≤ d) (hl : 70.7 ≤ l)
    (hb : 8 ≤ B) (cap : B ≤ 512) (hj : 2 ≤ t) :
    let E := eta d l/(d*H)
    let c := theta d l/H
    let P := P0 H B d
    (1+E*(Q H B d+P))/H*(E/(2*c*t)*(1+max 0 (log (H/P)))+H/P) ≤
      (6.2*l/t+4.9*B)/H := by
  have hp : 0 < H := by linarith
  have dp : 0 < d := by linarith
  have lp : 0 < l := by linarith
  have bp : 0 < B := by linarith
  have tp : 0 < t := by linarith
  obtain ⟨fp,fu⟩ := factor hh hd hl hb
  obtain ⟨pp,_,b⟩ := span hh hd hb
  obtain ⟨ep,e⟩ := eta_le hd hl
  have a := large_log (div_pos hp pp) (show H/P0 H B d ≤ 2051 by linarith only [b,cap])
  have c : eta d l/(d*H)/(2*(theta d l/H)*t) = eta d l*l/(2*t) := by
    unfold theta
    field_simp
  have v : eta d l*l/(2*t)*(1+max 0 (log (H/P0 H B d)))+H/P0 H B d ≤
      1.115*l/(2*t)*9+4.004*B := by
    have z : 1+max 0 (log (H/P0 H B d)) ≤ 9 := by linarith only [a]
    have nn : 0 ≤ max 0 (log (H/P0 H B d)) := le_max_left _ _
    refine add_le_add (mul_le_mul ?_ z (by positivity) (by positivity)) b
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e lp.le) (by positivity)
  dsimp only
  rw [c,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_trans (mul_le_mul_of_nonneg_left v fp)
  apply le_trans (mul_le_mul_of_nonneg_right fu (by positivity))
  field_simp
  linarith only [lp,mul_pos bp tp]

end ZeroCap

theorem zero_cap {H B d l : ℝ} {J : ℕ}
    (hh : 8500000 ≤ H) (hd : 1/2 ≤ d) (hl : 70.7 ≤ l)
    (hb : 8 ≤ B) (cap : B ≤ 512) (hj : 2 ≤ J) :
    (Q H B d - P0 H B d + J) / (J * H) + bound10 H B d l J ≤
      (d+2.24)/(2*B*J)+1.4/(d*l)+1.001/(l*B)+(6.2*l/J+5.1*B)/H := by
  have j : (2:ℝ) ≤ J := by exact_mod_cast hj
  have main := ZeroCap.weighted hh hd hl hb j
  have tail := ZeroCap.remainder hh hd hl hb cap j
  unfold bound10
  dsimp only at main tail ⊢
  rw [← add_assoc _ _ ((1+_) / H * _)]
  apply (add_le_add main tail).trans_eq
  ring


end KanePacking
end

/- Source module PackBand -/
section
namespace KanePacking
open Real Finset

noncomputable def band (B J d g w : ℝ) :=
  ((g+2.24)/(2*B*J)+1.4/(d*w)+1.001/(w*B)+(6.2*0.000472/J+5.1*B*(1/8500000))) +
    envF B J g 0.000472 + envG B J d w (1/8500000)

theorem band_cap {H B D l d g w : ℝ} {J : ℕ}
    (hh : 8500000 ≤ H) (dp : 1/2 ≤ d) (ld : d ≤ D) (dg : D ≤ g)
    (pw : 70.7 ≤ w) (wl : w ≤ l) (ll : l ≤ 0.000472 * H) (hb : 8 ≤ B) (cap : B ≤ 512)
    (hj : 2 ≤ J) (ju : J ≤ 64) :
    bound16 H B D l J ≤ Real.log (2*B*H) * band B J d g w := by
  have h : 0 < H := by linarith only [hh]
  have b : 0 < B := by linarith only [hb]
  have p : 0 < d := by linarith only [dp]
  have q : 0 < w := by linarith only [pw]
  have pd := p.trans_le ld
  have pl := q.trans_le wl
  have pg := pd.trans_le dg
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have j1 : 0 ≤ (J:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ J by omega))
  have jl : 0 ≤ min ((J:ℝ)/2) 6 := by positivity
  have r : l/H ≤ 0.000472 := (div_le_iff₀ h).mpr ll
  have v : 1/H ≤ 1/8500000 := by gcongr
  have f : envF B J D (l/H) ≤ envF B J g 0.000472 := by unfold envF; gcongr
  have a : envG B J D l (1/H) ≤ envG B J d w (1/8500000) := by unfold envG; gcongr
  have z := zero_cap hh (dp.trans ld) (pw.trans wl) hb cap hj
  have z' : (Q H B D - P0 H B D + J)/(J*H)+bound10 H B D l J ≤
      (g+2.24)/(2*B*J)+1.4/(d*w)+1.001/(w*B)+(6.2*0.000472/J+5.1*B*(1/8500000)) := by
    apply z.trans
    rw [show (6.2*l/J+5.1*B)/H = 6.2*(l/H)/J+5.1*B*(1/H) by ring]
    gcongr
  have c := fun {j : ℕ} => width_envelope (j:=j) hb pd h pl (by linarith only [ll,h]) hj
  have ff := sum_envelope_f hj ju b h pd pl
  have gg := sum_envelope_g hj b h pd pl
  unfold bound16 band
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (log_nonneg
    (show 1 ≤ 2*B*H by linarith only [mul_le_mul hb hh (by norm_num) b.le]))
  rw [sum_add_distrib,← add_assoc]
  refine add_le_add (add_le_add z' ?_) ?_
  · exact (sum_le_sum (fun j h => (c (mem_Ico.mp h).1 (mem_Ico.mp h).2).1)).trans (ff.trans f)
  · exact (sum_le_sum (fun j h => (c (mem_Ico.mp h).1 (mem_Ico.mp h).2).2)).trans (gg.trans a)


end KanePacking
end

/- Source module CheckRational -/
section
/-!
Exact rational counterparts of the two positive cost formulas.
There is no approximation at the conversion to the real bounds.
-/
namespace KanePacking
namespace Ticket
open Real

def cQ (w S : ℚ) := 1.002 * (1 + 4.03 / (w * S))

def costQ (L B g w S : ℚ) :=
  1.001 / B * (S * (2*L + 4) + g * (L + 1)) +
  2 * (cQ w S + 1.002 / w) / (B * (1 - cQ w S / B)) *
    (L + 1 + g/S * (2*L/3 + 4/9)) +
  2.002 / (w * S * (1 - cQ w S / B)) *
    (2*L + 4 + g*(L + 1)/S)

def fQ (B J g v : ℚ) :=
  2.027/(J*B) * (0.5*(J-1)+(1.52/B+1.546*g/B^2)*min (J/2) 6) +
    0.58*v/J * (2.68*g/B^2*min (J/2) 6+1.8*(J-1))

def gQ (B J d w e : ℚ) :=
  4.056/w * ((1.156/B+2.1/d)*(J/2) + B/d*(J^2/6+0.13*J)) +
    e * (2.252*B^2/d*(J^2/6+0.13*J)+J/2)

def bandQ (B J d g w : ℚ) :=
  ((g+2.24)/(2*B*J)+1.4/(d*w)+1.001/(w*B)+(6.2*0.000472/J+5.1*B*(1/8500000))) +
    fQ B J g 0.000472 + gQ B J d w (1/8500000)

lemma c_cast (w S : ℚ) : (cQ w S : ℝ) = c0 w S := by
  simp only [cQ,c0]
  norm_num

lemma cost_cast (L B g w S : ℚ) :
    (costQ L B g w S : ℝ) = cost8 L B g w S := by
  simp only [costQ,cost8]
  norm_num [c_cast]

lemma f_cast (B J g v : ℚ) : (fQ B J g v : ℝ) = envF B J g v := by
  simp only [fQ,envF]
  norm_num

lemma g_cast (B J d w e : ℚ) : (gQ B J d w e : ℝ) = envG B J d w e := by
  simp only [gQ,envG]
  norm_num

lemma band_cast (B J d g w : ℚ) : (bandQ B J d g w : ℝ) = band B J d g w := by
  simp only [bandQ,band]
  norm_num [f_cast,g_cast]

def ok (d w S B : ℚ) : List ℕ → Bool
  | [] => decide (cQ w S < B)
  | J::rest => decide (B ≤ 512 ∧ 2 ≤ J ∧ J ≤ 64 ∧ B*((J:ℚ)+2)^2 ≤ 42499*d) &&
    ok d w S (2*B) rest

def price (t d g w S B k : ℚ) : List ℕ → ℚ
  | [] => costQ (t+k) B g w S
  | J::rest => (t+(k+0.694))*bandQ B J d g w +
      price t d g w S (2*B) (k+0.694) rest

end Ticket
end KanePacking
end

/- Source module LowerFive -/
section
/-! Five estimates for the entire range 0 < D ≤ 1/2. -/
namespace KanePacking
open Real

lemma eight_point_four : log 8.4 ≤ 2.13 := by
  linarith only [tangent (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ)<8.4),log_eight]

lemma nine_cap : log 9 ≤ 2.20 := by
  rw [show (9:ℝ)=3^2 by norm_num,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_three_lt_d9]

lemma ten_cap : log 10 ≤ 2.31 := by
  rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lt_d9,log_five_lt_d9]

lemma eighty_low : 4.37 ≤ log 80 := by
  rw [show (80:ℝ)=2*40 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_gt_d9,log_forty]

lemma large_low : 7.62 ≤ log 2048 := by
  rw [show (2048:ℝ)=2^11 by norm_num,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_gt_d9]

lemma middle_low : 5.7 ≤ log 300 := by
  rw [show (300:ℝ)=2^2*3*5^2 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num),log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

set_option maxHeartbeats 1200000 in
theorem small_boxes {x y H X : ℝ} (v : Region x y H X) : 1/2 < D x y H := by
  by_contra! d
  have t := v.logH
  have hp : 0 < H := by linarith only [v.base]
  have yp : 0 < ratioY x H := by linarith only [v.forty]
  by_cases a : Lam x y H ≤ 200
  · have e := rep_200 v a
    by_cases d1 : D x y H ≤ 0.002
    · have f := small_price v d e (by norm_num) v.forty.le log_forty.le
        (by norm_num) v.lam d1 (by norm_num) (by norm_num : (0:ℝ)<0.59)
        (by norm_num [c0]) eight_point_four
      norm_num [cost8,c0] at f
      linarith only [t,f]
    by_cases d2 : D x y H ≤ 0.055
    · have y1 : 80 ≤ ratioY x H := by
        linarith only [v.identity,mul_le_mul_of_nonneg_left a yp.le,
          mul_le_mul_of_nonneg_right (lt_of_not_ge d1).le hp.le,v.base]
      have f := small_price v d e (by norm_num) y1 eighty_low
        (by norm_num) v.lam d2 (by norm_num) (by norm_num : (0:ℝ)<0.67)
        (by norm_num [c0]) nine_cap
      norm_num [cost8,c0] at f
      linarith only [t,f]
    have y2 : 2048 ≤ ratioY x H := by
      linarith only [v.identity,mul_le_mul_of_nonneg_left a yp.le,
        mul_le_mul_of_nonneg_right (lt_of_not_ge d2).le hp.le,v.base]
    have f := small_price v d e (by norm_num) y2 large_low
      (by norm_num) v.lam d (by norm_num) (by norm_num : (0:ℝ)<1)
      (by norm_num [c0]) ten_cap
    norm_num [cost8,c0] at f
    linarith only [t,f]
  have b := (lt_of_not_ge a).le
  have e := rep_upper v
  by_cases d3 : D x y H ≤ 0.15
  · have f := small_price v d e (by norm_num) v.forty.le log_forty.le
      (by norm_num) b d3 (by norm_num) (by norm_num : (0:ℝ)<0.5)
      (by norm_num [c0]) log_eight.le
    norm_num [cost8,c0] at f
    linarith only [t,f]
  have y3 : 300 ≤ ratioY x H := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [v.identity,mul_le_mul_of_nonneg_left v.near yp.le,
      mul_le_mul_of_nonneg_right (lt_of_not_ge d3).le hp.le,hp]
  have f := small_price v d e (by norm_num) y3 middle_low
    (by norm_num) b d (by norm_num) (by norm_num : (0:ℝ)<0.75)
    (by norm_num [c0]) ten_cap
  norm_num [cost8,c0] at f
  linarith only [t,f]

end KanePacking
end

/- Source module CheckScale -/
section
/-! A one-dimensional reduction for the remaining numerical comparisons. -/
namespace KanePacking
open Real
variable {x y H X d t : ℝ}

lemma log_scale_cap {u T : ℝ} (p : 0 < u) (q : 0 < T) (up : u ≤ 15.2*T^2) :
    log u ≤ 0.125*T + 6.27 := by
  have l := log_le_log p up
  rw [log_mul (by norm_num) (by positivity),log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  have a := tangent (show (0:ℝ) < 16 by norm_num) q
  have b := tangent (show (0:ℝ) < 16 by norm_num) (by norm_num : (0:ℝ) < 15.2)
  have e : log 16 = 4 * log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num
  linarith only [a,b,e,l,log_two_lt_d9]

lemma large_y_log (v : Region x y H X) (p : 0 < d) (dd : d ≤ D x y H) :
    2*log H + log d - log (Lam x y H) - 0.001 ≤ X := by
  have hp : 0 < H := by linarith only [v.base]
  have yp : 0 < ratioY x H := by linarith only [v.forty]
  have lp : 0 < Lam x y H := by linarith only [v.lam]
  have j := log_le_log (mul_pos p hp)
    ((mul_le_mul_of_nonneg_right dd hp.le).trans_eq v.identity)
  rw [log_mul p.ne' hp.ne',log_mul yp.ne' lp.ne'] at j
  linarith only [v.ybound,j]

lemma floor_by_d (v : Region x y H X) (p : 0 < d) (dd : d ≤ D x y H) :
    1.875*log H + log d - 6.28 ≤ X := by
  have a := large_y_log v p dd
  have g := log_scale_cap (by linarith only [v.lam] : 0 < Lam x y H)
    (by linarith only [v.logH]) v.upper
  linarith only [a,g]

lemma log_area (v : Region x y H X) :
    log (D x y H*H^2+H) ≤ 2.2*log H := by
  have hp : 0 < H := by linarith only [v.base]
  have p := v.dp
  have a : D x y H + 1/H ≤ 1.28*log H+1 := by
    have b : 1/H ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [v.base])
    linarith only [b,v.top]
  have g := tangent (by norm_num : (0:ℝ)<20) (show 0 < D x y H+1/H by positivity)
  have l : log 20 < 3 := by
    rw [show (20:ℝ)=2^2*5 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9,log_five_lt_d9]
  rw [show D x y H*H^2+H=(D x y H+1/H)*H^2 by field_simp,
    log_mul (by positivity) (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [g,a,v.logH,l]

lemma err_total (v : Region x y H X) :
    5*log H/H+collisionCost H (ratioY x H) (Lam x y H) (D x y H) ≤ 0.0103*log H := by
  have hp : 0 < H := by linarith only [v.base]
  have yp : 0 < ratioY x H := by linarith only [v.forty]
  have t : 0 ≤ log H := by linarith only [v.logH]
  have r := small_boxes v
  have low : 0.51 / ratioY x H ≤ 0.000482 := by
    rw [div_le_iff₀ yp]
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_left v.near yp.le,
      v.identity,mul_lt_mul_of_pos_right r hp,hp]
  have e : 5*log H/H ≤ 0.000001*log H := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left v.base t,t]
  have k := mul_le_mul (add_le_add (rep_upper v) low) (log_area v)
    (log_nonneg (show 1 ≤ D x y H*H^2+H by
      linarith only [v.base,mul_nonneg v.dp.le (sq_nonneg H)])) (by norm_num)
  unfold collisionCost
  unfold rep at k
  linarith only [k,e,t]

end KanePacking
end

/- Source module CheckLinear -/
section
/-! Homogeneous upper estimates for the last tail. -/
namespace KanePacking
open Real
variable {x y H X w g d B S k t U L : ℝ}

lemma cost8_expand (B g w S L : ℝ) :
    cost8 (U*L) B g w S = U * cost8 L B g w S + (1-U)*cost8 0 B g w S := by
  unfold cost8
  ring

lemma cost8_scale (b : 0 < B) (s : 0 < S) (pw : 0 < w) (pg : 0 ≤ g)
    (fit : c0 w S < B) (u : 1 ≤ U) :
    cost8 (U*L) B g w S ≤ U * cost8 L B g w S := by
  have a : 0 < c0 w S := by unfold c0; positivity
  have k : 0 < 1-c0 w S/B := sub_pos.mpr ((div_lt_one b).mpr fit)
  have n : 0 ≤ cost8 0 B g w S := by unfold cost8; positivity
  rw [cost8_expand]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) n)

lemma log_scaled (hp : 0 < H) (tp : 0 < t) (t0 : t ≤ log H)
    (bp : 0 < B) (k₀ : log B ≤ k) (k₁ : 0 ≤ k) :
    log (B*H) ≤ log H/t * (t+k) := by
  have u : 1 ≤ log H/t := (one_le_div tp).mpr t0
  rw [log_mul bp.ne' hp.ne',mul_add,div_mul_cancel₀ _ tp.ne']
  linarith only [k₀,mul_le_mul_of_nonneg_right u k₁]

lemma scaled_tail (v : Region x y H X) (tp : 0 < t) (t0 : t ≤ log H)
    (pw : 0 < w) (wl : w ≤ Lam x y H) (dg : D x y H ≤ g)
    (hb : 1 < B) (k₀ : log B ≤ k) (hs : 0 < S) (cost : c0 w S < B) :
    PackLimit x y H B (log H/t * cost8 (t+k) B g w S) := by
  have hp : 0 < H := by linarith only [v.base]
  have bp := zero_lt_one.trans hb
  have kn := (log_nonneg hb.le).trans k₀
  have u := (one_le_div tp).mpr t0
  have pn : 0 ≤ log (B*H) := log_nonneg
    (le_trans (show 1 ≤ H by linarith only [v.base]) (le_mul_of_one_le_left hp.le hb.le))
  have n := cost_mono pn (log_scaled hp tp t0 bp k₀ kn) v.dp.le dg pw wl bp hs cost
  have upper := n.trans (cost8_scale bp hs pw (v.dp.le.trans dg) cost u)
  intro S' n k' good inj cut
  exact (PackLimit.tail (hp.trans v.high) v.base v.plus hb hs
    ((c_antitone pw hs wl).trans_lt cost) good inj cut).trans upper

lemma price_contradiction (v : Region x y H X) (tp : 0 < t) (t0 : t ≤ log H)
    (hb : 1 < B) {r p : ℝ} (low : (log H/t)*r ≤ X)
    (price : 1.108*B-1+0.0103*t+p < r)
    (lim : PackLimit x y H B ((log H/t)*p)) : False := by
  have a := (one_le_div tp).mpr t0
  have p0 : 0 < log H/t := zero_lt_one.trans_le a
  obtain ⟨S,n,k,good,inj,cut,b⟩ := thin v.toScales v.mass hb.le
  have e := err_total v
  have c := lim good inj cut
  have q := div_mul_cancel₀ (log H) tp.ne'
  linarith only [e,b,c,low,q,mul_lt_mul_of_pos_left price p0,
    mul_le_mul_of_nonneg_right a (by linarith only [hb] : 0 ≤ 1.108*B-1)]

end KanePacking
end

/- Source module CheckStrip -/
section
/-! Climb from a bound for the tail at 2B to the tail at B. -/
namespace KanePacking
open Real
variable {x y H X B k t d g w : ℝ} {J : ℕ}

lemma double_cut (b : 0 < B) (k₀ : log B ≤ k) : log (2*B) ≤ k+0.694 := by
  rw [log_mul (by norm_num) b.ne']
  linarith only [k₀,log_two_lt_d9]

lemma scaled_strip (v : Region x y H X) (tp : 0 < t) (t0 : t ≤ log H)
    (dp : 1/2 ≤ d) (ld : d ≤ D x y H) (dg : D x y H ≤ g)
    (pw : 70.7 ≤ w) (wl : w ≤ Lam x y H)
    (hb : 8 ≤ B) (cap : B ≤ 512) (k₀ : log B ≤ k)
    (hj : 2 ≤ J) (ju : J ≤ 64) (fit : B*((J:ℝ)+2)^2 ≤ 42499*d)
    {u : ℝ} (rest : PackLimit x y H (2*B) (log H/t*u)) :
    PackLimit x y H B (log H/t*((t+(k+0.694))*band B J d g w+u)) := by
  have hp : 0 < H := by linarith only [v.base]
  have bp : 0 < B := by linarith only [hb]
  have dp' : 0 < d := by linarith only [dp]
  have gp := dp'.trans_le (ld.trans dg)
  have wp : 0 < w := by linarith only [pw]
  have lp := wp.trans_le wl
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have kn : 0 ≤ k := (log_nonneg (by linarith only [hb] : 1 ≤ B)).trans k₀
  have cost := band_cap v.base dp ld dg pw wl v.near hb cap hj ju
  have pos : 0 ≤ band B J d g w := by
    have r : 0 ≤ (J:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ J by omega))
    unfold band envF envG
    positivity
  have sc := log_scaled hp tp t0 (by positivity) (double_cut bp k₀) (by positivity)
  have up := cost.trans (mul_le_mul_of_nonneg_right sc pos)
  have f : B*((J:ℝ)+2)^2 ≤ 42499*D x y H :=
    fit.trans (mul_le_mul_of_nonneg_left ld (by norm_num))
  obtain ⟨h₁,h₂⟩ := strip_fit v.base (dp.trans ld) hb cap f
  have big : 1 < H/Lam x y H+1/2 := by
    have f : 1/2 < H/Lam x y H := (lt_div_iff₀ lp).mpr (by linarith only [v.near,hp])
    linarith only [f]
  intro S n k' good unique cut
  have raw := PackLimit.strip (hp.trans v.high) v.base (dp.trans ld) hb hj h₁ h₂ big
    rest good unique cut
  exact raw.trans ((add_le_add_left up _).trans_eq (by ring))

end KanePacking
end

/- Source module CheckList -/
section
/-! Each list records the actual number of shifts at the successive doubled cutoffs. -/
namespace KanePacking.Ticket
open Real

lemma reach {x y H X : ℝ} (v : Region x y H X)
    {t d g w S B k : ℚ} {js : List ℕ}
    (tp : 0 < (t:ℝ)) (t0 : (t:ℝ) ≤ log H)
    (dp : 1/2 ≤ (d:ℝ)) (ld : (d:ℝ) ≤ D x y H) (dg : D x y H ≤ g)
    (pw : 70.7 ≤ (w:ℝ)) (wl : (w:ℝ) ≤ Lam x y H)
    (hs : 0 < (S:ℝ)) (hb : 8 ≤ (B:ℝ)) (hk : log B ≤ (k:ℝ))
    (check : ok d w S B js = true) :
    PackLimit x y H B (log H/t * (price t d g w S B k js:ℝ)) := by
  induction js generalizing B k with
  | nil =>
    simp only [ok,decide_eq_true_eq] at check
    have c : c0 w S < (B:ℝ) := by
      rw [← c_cast]
      exact_mod_cast check
    simp only [price,cost_cast,Rat.cast_add]
    intro T n k' good inj cut
    exact scaled_tail v tp t0 (by linarith only [pw]) wl dg
      (by linarith only [hb]) hk hs c good inj cut
  | cons j rest ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨cap,pj,uj,fit⟩,tail⟩ := check
    have fc : (B:ℝ)*((j:ℝ)+2)^2 ≤ 42499*(d:ℝ) := by exact_mod_cast fit
    have b₂ : 8 ≤ ((2*B:ℚ):ℝ) := by
      push_cast
      linarith only [hb]
    have h₂ : log ((2*B:ℚ):ℝ) ≤ (↑(k+0.694:ℚ):ℝ) := by
      push_cast
      exact double_cut (by linarith only [hb]) hk
    have step : PackLimit x y H (2*(B:ℝ)) (log H/t *
        (price t d g w S (2*B) (k+0.694) rest:ℝ)) := by
      rw [show 2*(B:ℝ)=((2*B:ℚ):ℝ) by norm_num]
      intro U n k' good inj cut
      exact ih b₂ h₂ tail good inj cut
    rw [price,Rat.cast_add,Rat.cast_mul,band_cast]
    push_cast
    intro U n k' good inj cut
    exact scaled_strip v tp t0 dp ld dg pw wl hb (by exact_mod_cast cap) hk pj uj fc
      step good inj cut

end KanePacking.Ticket
end

/- Source module CheckZone -/
section
/-!
A single parameter interval suffices after distinguishing three ranges
of lambda. We keep the logarithmic bounds for D explicit.
-/
namespace KanePacking
open Real
variable {x y H X C F L d t m r w : ℝ}

structure Zone (x y H X L C F : ℝ) : Prop where
  reg : Region x y H X
  low : L ≤ Lam x y H
  start : C * log H + log (D x y H) - F ≤ X

lemma general_zone (v : Region x y H X) {L : ℝ} (a : L ≤ Lam x y H) :
    Zone x y H X L 1.875 6.28 :=
  ⟨v,a,floor_by_d v v.dp le_rfl⟩

lemma zone_200 (v : Region x y H X) (a : Lam x y H ≤ 200) :
    Zone x y H X 70.7 2 5.301 := by
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have m := log_le_log lp a
  rw [show (200:ℝ)=2^3*5^2 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow] at m
  norm_num only [Nat.cast_ofNat] at m
  exact ⟨v,v.lam,by linarith only [m,large_y_log v v.dp le_rfl,
    log_two_lt_d9,log_five_lt_d9]⟩

lemma zone_500 (v : Region x y H X) (a : 200 ≤ Lam x y H) (b : Lam x y H ≤ 500) :
    Zone x y H X 200 2 6.221 := by
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have m := log_le_log lp b
  rw [show (500:ℝ)=2^2*5^3 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow] at m
  norm_num only [Nat.cast_ofNat] at m
  exact ⟨v,a,by linarith only [m,large_y_log v v.dp le_rfl,
    log_two_lt_d9,log_five_lt_d9]⟩

lemma anchor (p : 0 < d) (i : ℕ) :
    0.693 * i - 0.694 + 1 - 2^i/(2*d) ≤ log d := by
  have a := tangent p (show (0:ℝ) < 2^i/2 by positivity)
  rw [log_div (by positivity) (by norm_num),log_pow] at a
  have k : 0.693 * i - 0.694 ≤ (i:ℝ)*log 2 - log 2 := by
    linarith only [log_two_lt_d9,mul_le_mul_of_nonneg_left
      (show (0.693:ℝ) ≤ log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg i)]
  rw [show (2:ℝ)^i/(2*d)=2^i/2/d by field_simp]
  rw [sub_le_comm,le_div_iff₀ p]
  linarith only [a,mul_le_mul_of_nonneg_left k p.le]

theorem zone_floor (z : Zone x y H X L C F) (pd : 0 < d) (dd : d ≤ D x y H)
    (pc : 0 ≤ C) (pt : 0 < t) (time : t ≤ 15.95 ∨ 1.28*t ≤ d)
    (ml : m ≤ log d) (cut : r ≤ C*t+m-F) (sl : r ≤ C*t)
    (pick : w ≤ L ∨ 0.251*w ≤ d*(t+r)) :
    t ≤ log H ∧ (log H/t)*r ≤ X ∧ w ≤ Lam x y H := by
  have t0 : t ≤ log H := by
    rcases time with a|a
    · exact a.trans z.reg.logH.le
    linarith only [a,dd,z.reg.top]
  have hi := ml.trans (log_le_log pd dd)
  have xx : r ≤ X := by
    linarith only [cut,z.start,hi,mul_le_mul_of_nonneg_left t0 pc]
  have q : (log H/t)*r ≤ X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pt]
    linarith only [mul_le_mul_of_nonneg_right z.start pt.le,
      mul_le_mul_of_nonneg_right hi pt.le,mul_le_mul_of_nonneg_right cut pt.le,
      mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr t0)]
  refine ⟨t0,q,?_⟩
  rcases pick with p|p
  · exact p.trans z.low
  have pos : 0 ≤ log H + X := by linarith only [z.reg.initial,z.reg.logH]
  have v := mul_le_mul_of_nonneg_right dd pos
  linarith only [p,v,z.reg.linked,mul_le_mul_of_nonneg_left (add_le_add t0 xx) pd.le]

end KanePacking
end

/- Source module CheckTicket -/
section
/-!
A row is valid if its rational comparisons cover every transformed
constraint, with a strict inequality between the two mass estimates.
-/
namespace KanePacking.Ticket
open Real

structure Row where
  right : ℚ
  t : ℚ
  r : ℚ
  w : ℚ
  s : ℚ
  scale : ℕ
  ten : Bool
  shifts : List ℕ

def mark (i : ℕ) (d : ℚ) : ℚ := 0.693 * i - 0.694 + 1 - 2^i/(2*d)

def initial (b : Bool) : ℚ := if b then 10 else 8
def offset (b : Bool) : ℚ := if b then 2.31 else 2.08

def inside (L C F d : ℚ) (a : Row) : Bool :=
  decide (0 ≤ C ∧ 1/2 ≤ d ∧ 0 < a.t ∧ (a.t ≤ 15.95 ∨ 1.28*a.t ≤ d) ∧
    a.r ≤ C*a.t + mark a.scale d - F ∧ a.r ≤ C*a.t ∧
    70.7 ≤ a.w ∧ (a.w ≤ L ∨ 0.251*a.w ≤ d*(a.t+a.r)) ∧
    0 < a.s) &&
  ok d a.w a.s (initial a.ten) a.shifts &&
  decide (1.108*initial a.ten-1+0.0103*a.t+
    price a.t d a.right a.w a.s (initial a.ten) (offset a.ten) a.shifts < a.r)

lemma initial_lower (b : Bool) : 8 ≤ (initial b:ℝ) := by cases b <;> norm_num [initial]

lemma initial_log (b : Bool) : log (initial b) ≤ (offset b:ℝ) := by
  cases b
  · simpa [initial,offset] using log_eight.le
  · simpa [initial,offset] using ten_cap

lemma real_mark (i : ℕ) {d : ℚ} (dp : 0 < (d:ℝ)) : (mark i d:ℝ) ≤ log d := by
  unfold mark
  push_cast
  exact anchor dp i

lemma inside_sound {x y H X : ℝ} {L C F d : ℚ} {a : Row}
    (z : Zone x y H X L C F) (lo : (d:ℝ) ≤ D x y H) (hi : D x y H ≤ a.right)
    (tested : inside L C F d a = true) : False := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at tested
  obtain ⟨⟨body,check⟩,cheap⟩ := tested
  obtain ⟨pc,dp,tp,time,cut,sl,pw,pick,hs⟩ := body
  have d0 : 1/2 ≤ (d:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr dp
    norm_num at h ⊢
    exact h
  have dd : 0 < (d:ℝ) := by linarith only [d0]
  have t0 : 0 < (a.t:ℝ) := by exact_mod_cast tp
  have wc : 70.7 ≤ (a.w:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr pw
    norm_num at h ⊢
    exact h
  have sc : 0 < (a.s:ℝ) := by exact_mod_cast hs
  obtain ⟨ht,rx,wc'⟩ := zone_floor (t:=a.t) (r:=a.r) (w:=a.w) z dd lo
    (by exact_mod_cast pc) t0 (by
      have h := time.imp (Rat.cast_le (K:=ℝ)).mpr (Rat.cast_le (K:=ℝ)).mpr
      norm_num at h ⊢
      exact h) (real_mark a.scale dd)
    (by exact_mod_cast cut) (by exact_mod_cast sl) (by
      have h := pick.imp (Rat.cast_le (K:=ℝ)).mpr (Rat.cast_le (K:=ℝ)).mpr
      norm_num at h ⊢
      exact h)
  have base := initial_lower a.ten
  refine price_contradiction (B:=initial a.ten)
    (p:=(price a.t d a.right a.w a.s (initial a.ten) (offset a.ten) a.shifts:ℝ))
    z.reg t0 ht (by linarith only [base]) rx (by
      have h := (Rat.cast_lt (K:=ℝ)).mpr cheap
      norm_num at h ⊢
      exact h) ?_
  intro S n k good inj cond
  exact reach z.reg t0 ht d0 lo hi wc wc' sc base (initial_log a.ten) check good inj cond

def cover (L C F top d : ℚ) : List Row → Bool
  | [] => decide (top < d)
  | a::rest => inside L C F d a && cover L C F top a.right rest

theorem cover_sound {x y H X : ℝ} {L C F top d : ℚ} (rows : List Row)
    (z : Zone x y H X L C F) (lo : (d:ℝ) ≤ D x y H) (hi : D x y H ≤ top)
    (tested : cover L C F top d rows = true) : False := by
  induction rows generalizing d with
  | nil =>
    simp only [cover,decide_eq_true_eq] at tested
    exact tested.not_ge (by exact_mod_cast (lo.trans hi))
  | cons a rest ih =>
    rw [cover,Bool.and_eq_true] at tested
    by_cases cut : D x y H ≤ a.right
    · exact inside_sound z lo cut tested.1
    exact ih (lt_of_not_ge cut).le tested.2

end KanePacking.Ticket
end

/- Source module CheckGridData -/
section
namespace KanePacking.Ticket

def rowsA : List Row := [
  ⟨219/200, 319/20, 5181/200, 833/10, 5/4, 0, true, []⟩,
  ⟨399/250, 319/20, 6671/250, 1859/10, 5/4, 1, false, [2]⟩,
  ⟨2501/1000, 319/20, 27037/1000, 2733/10, 3/2, 2, true, [2]⟩]

set_option maxHeartbeats 4000000 in
theorem certA : cover 70.7 2 5.301 2.5 0.5 rowsA = true := by
  decide +kernel

def rowsB : List Row := [
  ⟨567/500, 319/20, 4997/200, 200, 1, 0, true, []⟩,
  ⟨1463/1000, 319/20, 6449/250, 200, 5/4, 1, false, [2]⟩,
  ⟨1037/500, 319/20, 26003/1000, 489/2, 5/4, 2, true, [2]⟩,
  ⟨2501/1000, 319/20, 13203/500, 3499/10, 3/2, 2, false, [2, 2]⟩]

set_option maxHeartbeats 4000000 in
theorem certB : cover 200 2 6.221 2.5 0.5 rowsB = true := by
  decide +kernel

def rowsC : List Row := [
  ⟨457/500, 319/20, 5733/250, 500, 9/10, 0, false, [2]⟩,
  ⟨297/200, 319/20, 23531/1000, 500, 1, 1, true, [2]⟩,
  ⟨2289/1000, 319/20, 23971/1000, 500, 5/4, 2, false, [2, 2]⟩,
  ⟨2501/1000, 319/20, 6111/250, 500, 3/2, 2, true, [2, 2]⟩]

set_option maxHeartbeats 4000000 in
theorem certC : cover 500 1.875 6.28 2.5 0.5 rowsC = true := by
  decide +kernel

def rowsD : List Row := [
  ⟨366/125, 319/20, 12259/500, 403, 3/2, 2, true, [2, 2]⟩,
  ⟨3539/1000, 319/20, 4929/200, 947/2, 2, 3, false, [3, 2, 2]⟩,
  ⟨4587/1000, 319/20, 622/25, 2878/5, 2, 3, false, [4, 2, 2]⟩,
  ⟨3073/500, 319/20, 25139/1000, 3754/5, 2, 3, true, [4, 3, 2]⟩,
  ⟨2163/250, 319/20, 12701/500, 2025/2, 5/2, 4, true, [6, 4, 2, 2]⟩,
  ⟨6227/500, 319/20, 25779/1000, 7192/5, 3, 4, true, [8, 5, 3, 2, 2]⟩,
  ⟨18547/1000, 319/20, 3264/125, 2087, 4, 5, true, [14, 7, 5, 3, 2]⟩,
  ⟨14517/500, 319/20, 13267/500, 15696/5, 5, 5, true, [21, 11, 7, 4, 3, 2]⟩,
  ⟨88611/1000, 14517/640, 9903/250, 36029/5, 8, 6, true, [46, 26, 16, 10, 6, 4]⟩,
  ⟨205001/1000, 88611/1280, 31989/250, 69612, 12, 7, true, [64, 64, 63, 38, 22, 12]⟩]

set_option maxHeartbeats 4000000 in
theorem certD : cover 70.7 1.875 6.28 205 2.5 rowsD = true := by
  decide +kernel

end KanePacking.Ticket
end

/- Source module CheckIntermediate -/
section
/-!
The four lists of rational intervals cover the remaining portion of D.
This argument uses no estimate for an interval containing consecutive primes.
-/
namespace KanePacking
open Real Ticket
variable {x y H X : ℝ}

lemma applyA (z : Zone x y H X 70.7 2 5.301)
    (a : 1/2 ≤ D x y H) (b : D x y H ≤ 2.5) : False := by
  refine cover_sound (x:=x) (y:=y) (H:=H) (X:=X) rowsA ?_ ?_ ?_ certA
  · norm_num at z ⊢
    exact z
  · norm_num at a ⊢
    exact a
  norm_num at b ⊢
  exact b

lemma applyB (z : Zone x y H X 200 2 6.221)
    (a : 1/2 ≤ D x y H) (b : D x y H ≤ 2.5) : False := by
  refine cover_sound (x:=x) (y:=y) (H:=H) (X:=X) rowsB ?_ ?_ ?_ certB
  · norm_num at z ⊢
    exact z
  · norm_num at a ⊢
    exact a
  norm_num at b ⊢
  exact b

lemma applyC (z : Zone x y H X 500 1.875 6.28)
    (a : 1/2 ≤ D x y H) (b : D x y H ≤ 2.5) : False := by
  refine cover_sound (x:=x) (y:=y) (H:=H) (X:=X) rowsC ?_ ?_ ?_ certC
  · norm_num at z ⊢
    exact z
  · norm_num at a ⊢
    exact a
  norm_num at b ⊢
  exact b

lemma applyD (z : Zone x y H X 70.7 1.875 6.28)
    (a : 2.5 ≤ D x y H) (b : D x y H ≤ 205) : False := by
  refine cover_sound (x:=x) (y:=y) (H:=H) (X:=X) rowsD ?_ ?_ ?_ certD
  · norm_num at z ⊢
    exact z
  · norm_num at a ⊢
    exact a
  norm_num at b ⊢
  exact b

theorem mid_absurd (v : Region x y H X) (logH_lt : log H < 160) : False := by
  have low := (small_boxes v).le
  by_cases small : D x y H ≤ 2.5
  · by_cases first : Lam x y H ≤ 200
    · exact applyA (zone_200 v first) low small
    by_cases second : Lam x y H ≤ 500
    · exact applyB (zone_500 v (le_of_not_ge first) second) low small
    exact applyC (general_zone v (le_of_not_ge second)) low small
  exact applyD (general_zone v v.lam) (le_of_not_ge small)
    (by linarith only [v.top,logH_lt])

theorem intermediate :
  ∀ a c u w : ℕ, 0 < a → 8500000 < c-a → log ((c-a:ℕ):ℝ) < 160 →
    c ≤ u → 4 ≤ w-u → w-u+2 ≤ c-a →
    w < 2*u → w < 2*c^(Nat.log 2 (c-a)+1) →
    4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
    c.descFactorial (c-a) ≠ w.descFactorial (w-u) := by
  intro a c u w pa large logH_lt cu sh gap _upper bound cube eq
  obtain ⟨s,n⟩ := from_outer_products pa large cu sh gap bound cube eq
  exact mid_absurd (region s n) logH_lt

end KanePacking
end

open Real

theorem OMA.solution : OMA.R_oeis_a108069_R2_H3_R3.H4 := by
  intro a c u w pa ph cu sh gap upper bound cube eq
  by_cases big : 160 ≤ log ((c-a:ℕ):ℝ)
  · have ww : w < 2*c^(2*Nat.log 2 (c-a)+2) :=
      bound.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega)))
    exact KaneProjection.large pa (by omega) cu (by omega) (by omega) big ww cube eq
  exact KanePacking.intermediate a c u w pa (by omega) (lt_of_not_ge big)
    cu sh gap upper bound cube eq
