import OMAReductions.R_oeis_a108069_R2_H3_R3
import Mathlib

/-!
# A108069, the finite prime windows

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

/- Source module KaneRangeTools -/
section
/-!
An elementary descent for equal products. For arbitrary lengths H >= h,
the factorial of the deficit divides a binomial coefficient, and the
ratio of powers has a favorable sign. The three prime-window statements
used later are kept as explicit, independent hypotheses.
-/
namespace KaneRange
open Real Finset

/-- The binary order of B! for B < 4096. -/
def binary (B : ℕ) : ℕ :=
  B/2+B/4+B/8+B/16+B/32+B/64+B/128+B/256+B/512+B/1024+B/2048

lemma binary_eq {B : ℕ} (small : B < 4096) : B.factorial.factorization 2 = binary B := by
  have lim : Nat.log 2 B < 12 := Nat.log_lt_of_lt_pow' (by decide) small
  rw [Nat.factorization_factorial Nat.prime_two lim,
    show Ico 1 12 = ({1,2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
  norm_num [binary]
  omega

lemma deficit {c w H h W B : ℕ} (hw : h ≤ w) (short : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h)
    (bound : w < 2^W) (nz : W ≠ 0) (size : B < 4096) (cert : W ≤ binary B) :
    H < h+B := by
  by_contra! bad
  have hdiv : (H-h).factorial ∣ w.choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at eq
    obtain ⟨k,hk⟩ := Nat.factorial_mul_factorial_dvd_factorial short
    rw [hk,mul_assoc,mul_assoc] at eq
    rw [← Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) eq]
    exact dvd_mul_right _ _
  have dv := (Nat.factorial_dvd_factorial (show B ≤ H-h by omega)).trans hdiv
  have v := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.choose_ne_zero hw)).mpr dv 2
  rw [binary_eq size] at v
  exact (Nat.not_le_of_lt (Nat.log_lt_of_lt_pow' nz bound))
    (cert.trans (v.trans Nat.factorization_choose_le_log))

lemma power {c w H h : ℕ} (hc : H ≤ c) (cw : c ≤ w) (short : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) :
    w^h ≤ c^H := by
  have b := KaneProjection.term_ratio cw h
  rw [← eq] at b
  have cut := Nat.descFactorial_mul_descFactorial (n:=c) short
  apply Nat.le_of_mul_le_mul_right _ (Nat.descFactorial_pos.mpr (short.trans hc))
  refine b.trans ?_
  have powc : c^H = c^h*c^(H-h) := by rw [← pow_add,Nat.add_sub_of_le short]
  rw [← cut,powc]
  have low : (c-h).descFactorial (H-h) ≤ c^(H-h) :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)) (le_of_eq (by ring))

lemma improve {c w H h C W r s : ℕ} (fit : w^h ≤ c^H) (cp : 0 < c) (ph : 0 < h)
    (cc : c < C) (sp : 0 < s) (frac : r*H ≤ s*h) (cert : C^s ≤ W^r) : w < W := by
  by_contra! bad
  have small : w^(r*h) < w^(r*h) := calc
      _ = (w^h)^r := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (c^H)^r := Nat.pow_le_pow_left fit _
      _ = c^(r*H) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ c^(s*h) := Nat.pow_le_pow_right cp frac
      _ = (c^s)^h := pow_mul _ _ _
      _ < (C^s)^h := Nat.pow_lt_pow_left (Nat.pow_lt_pow_left cc sp.ne') ph.ne'
      _ ≤ (W^r)^h := Nat.pow_le_pow_left cert _
      _ ≤ (w^r)^h := Nat.pow_le_pow_left (Nat.pow_le_pow_left bad _) _
      _ = _ := (pow_mul _ _ _).symm
  exact small.false

lemma raw {c w H M b : ℕ} (bound : w < 2*c^(Nat.log 2 H+1))
    (nz : M ≠ 0) (lo : H < 2^M) (hi : c < 2^b) :
    w < 2^(b*M+1) := by
  have logb := Nat.log_lt_of_lt_pow' nz lo
  have z : c^(Nat.log 2 H+1) ≤ (2^b)^M :=
    (Nat.pow_le_pow_left hi.le _).trans (Nat.pow_le_pow_right (by positivity) logb)
  refine bound.trans_le ?_
  rw [pow_succ 2 (b*M), pow_mul, mul_comm 2]
  exact Nat.mul_le_mul_right _ z

lemma endpoint {a c H D C m : ℕ} (cap : H ≤ D) (span : H = c-a)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (s : 2^m ≤ C-D) (enough : 100*D^3 < 4*(C-D)*m*69) :
    c < C := by
  by_contra! bad
  have lb : (↑(C-D:ℕ):ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast (show C-D ≤ a+1 by omega)
  have l : (2:ℝ)^m ≤ (a:ℝ)+1 := le_trans (by exact_mod_cast s) lb
  have L := log_le_log (by positivity) l
  rw [log_pow] at L
  have ml : (m:ℝ)*(69/100) ≤ log ((a:ℝ)+1) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (69:ℝ)/100 ≤ log 2)
      (Nat.cast_nonneg m)) L
  have h1 : 100*(D:ℝ)^3 < 4*(↑(C-D:ℕ):ℝ)*m*69 := by exact_mod_cast enough
  have h2 : 4*(↑(C-D:ℕ):ℝ)*((m:ℝ)*(69/100)) ≤ (D:ℝ)^3 := calc
    _ ≤ 4*((a:ℝ)+1)*log ((a:ℝ)+1) := by gcongr
    _ ≤ (H:ℝ)^3 := cube
    _ ≤ _ := by gcongr
  linarith only [h1,h2]

lemma prime_free {c w H h : ℕ} (hc : H ≤ c) (hw : h ≤ w) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h) :
    ∀ p : ℕ, w-h < p → p ≤ w → ¬Nat.Prime p := by
  intro p pp pw hp
  have a := hp.dvd_factorial.mpr pw
  rw [← Nat.factorial_mul_descFactorial hw, ← eq] at a
  apply pp.not_ge
  rcases hp.dvd_mul.mp a with i|j
  · exact hp.dvd_factorial.mp i
  · refine le_trans (hp.dvd_factorial.mp ?_) sep
    rw [← Nat.factorial_mul_descFactorial hc]
    exact dvd_mul_of_dvd_right j _

end KaneRange
end

/- Source module KaneRange -/
section
/-!
All estimates in this file are unconditional consequences of the
two-interval hypotheses. The only uses of prime gaps are isolated
at the very end, as explicit hypotheses.
-/
namespace KaneRange
open Real

lemma cubic {a c H : ℕ} (pa : 0 < a) (ph : 256 ≤ H) (span : H = c-a)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c < H^3 := by
  have h := KaneBound.height_from_log pa cube
  have g := Nat.mul_le_mul_right H (show 2 ≤ H^2 from
    (show 2 ≤ 256^2 by decide).trans (Nat.pow_le_pow_left ph 2))
  rw [show H^2*H=H^3 by ring] at g
  omega

lemma small_c {a c H : ℕ} (cap : H ≤ 512) (span : H = c-a)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c < 2^22 :=
  endpoint (m:=21) cap span cube (by decide) (by decide)

lemma large_c {a c H : ℕ} (cap : H ≤ 8500000) (span : H = c-a)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c < 3700000000000000000 :=
  endpoint (m:=61) cap span cube (by decide) (by decide)

set_option maxHeartbeats 800000 in
theorem ceiling {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 256 ≤ H) (cap : H ≤ 8500000)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h) :
    w < 3900000000000000000 := by
  have cp : 0 < c := by omega
  have hc : H ≤ c := by omega
  have cw : c ≤ w := by omega
  have hw : h ≤ w := by omega
  have fit := power hc cw hs eq
  have tri := cubic pa low span cube
  have finish : 2^60 < (3900000000000000000 : ℕ) := by decide
  by_cases h0 : H < 512
  · have cc := small_c h0.le span cube
    have w199 := raw (M:=9) bound (by decide) h0 cc
    have k208 : H < h+208 := deficit hw hs eq w199 (by decide) (by decide) (by decide)
    have w132 : w < 2^132 := improve (r:=1) (s:=6) fit cp ph cc (by decide) (by omega) (by decide)
    have k140 : H < h+140 := deficit hw hs eq w132 (by decide) (by decide) (by decide)
    have w55 : w < 2^55 := improve (r:=2) (s:=5) fit cp ph cc (by decide) (by omega) (by decide)
    exact w55.trans ((by decide : (2:ℕ)^55 < 2^60).trans finish)
  by_cases h1 : H < 1024
  · have cc : c < 2^30 := tri.trans_le (Nat.pow_le_pow_left h1.le 3)
    have w301 := raw (M:=10) bound (by decide) h1 cc
    have k312 : H < h+312 := deficit hw hs eq w301 (by decide) (by decide) (by decide)
    have w90 : w < 2^90 := improve (r:=1) (s:=3) fit cp ph cc (by decide) (by omega) (by decide)
    have k96 : H < h+96 := deficit hw hs eq w90 (by decide) (by decide) (by decide)
    have w60 : w < 2^60 := improve (r:=1) (s:=2) fit cp ph cc (by decide) (by omega) (by decide)
    exact w60.trans finish
  by_cases h2 : H < 8192
  · have cc : c < 2^39 := tri.trans_le (Nat.pow_le_pow_left h2.le 3)
    have w508 := raw (M:=13) bound (by decide) h2 cc
    have k520 : H < h+520 := deficit hw hs eq w508 (by decide) (by decide) (by decide)
    have w117 : w < 2^117 := improve (r:=1) (s:=3) fit cp ph cc (by decide) (by omega) (by decide)
    have k128 : H < h+128 := deficit hw hs eq w117 (by decide) (by decide) (by decide)
    have w60 : w < 2^60 := improve (r:=2) (s:=3) fit cp ph cc (by decide) (by omega) (by decide)
    exact w60.trans finish
  by_cases h3 : H < 131072
  · have cc : c < 2^51 := tri.trans_le (Nat.pow_le_pow_left h3.le 3)
    have w868 := raw (M:=17) bound (by decide) h3 cc
    have k896 : H < h+896 := deficit hw hs eq w868 (by decide) (by decide) (by decide)
    have w60 : w < 2^60 := improve (r:=6) (s:=7) fit cp ph cc (by decide) (by omega) (by decide)
    exact w60.trans finish
  have maxc := large_c cap span cube
  have cc : c < 2^62 := maxc.trans (by decide)
  have w1489 := raw (M:=24) bound (by decide) (cap.trans_lt (by decide)) cc
  have k1536 : H < h+1536 := deficit hw hs eq w1489 (by decide) (by decide) (by decide)
  have w124 : w < 2^124 := improve (r:=1) (s:=2) fit cp ph cc (by decide) (by omega) (by decide)
  have k : H < h+128 := deficit hw hs eq w124 (by decide) (by decide) (by decide)
  have space := (KaneProjection.spacing_logs hc cp cw hs eq).2
  have zero : 0 ≤ (w:ℝ) - c := sub_nonneg.mpr (by exact_mod_cast cw)
  have lp : 0 ≤ log c := log_nonneg (by exact_mod_cast (show 1 ≤ c from cp))
  have lu : log c ≤ 44 := by
    have m := log_le_log (by positivity : (0:ℝ) < c) (show (c:ℝ) ≤ 2^62 by exact_mod_cast cc.le)
    rw [log_pow] at m
    norm_num only [Nat.cast_ofNat] at m
    linarith only [m,log_two_lt_d9]
  have hi : (H:ℝ)-h ≤ 127 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show H ≤ 127+h by omega)
  have g : 130945*((w:ℝ)-c) ≤ 127*44*w := calc
    _ ≤ (h:ℝ)*((w:ℝ)-c) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 130945 ≤ h by omega)) zero
    _ ≤ _ := space.trans (mul_le_mul_of_nonneg_right (mul_le_mul hi lu lp (by norm_num))
      (Nat.cast_nonneg w))
  have b : (c:ℝ) < 3700000000000000000 := by exact_mod_cast maxc
  have : (w:ℝ) < 3900000000000000000 := by linarith only [b,g]
  exact_mod_cast this

end KaneRange
end

/- Source module KaneDyadic -/
section
/-!
An exponent bound for every prime, with the bottom levels removed
before counting the carries. The upper block has length h > 0.
-/
namespace KaneDyadic
open Finset

lemma shifted {w h p e : ℕ} (pp : p.Prime) (ph : 0 < h) (hw : h ≤ w)
    (large : h < p^e) (need : e ≤ (h * w.choose h).factorization p) :
    ∃ x : ℕ, w-h < x ∧ x ≤ w ∧ p^e ∣ x := by
  let a := h.factorization p
  have dv : p^a ∣ h := Nat.ordProj_dvd _ _
  have ae : a < e := by
    by_contra! h0
    exact large.not_ge ((Nat.pow_le_pow_right pp.pos h0).trans (Nat.le_of_dvd ph dv))
  rw [Nat.factorization_mul ph.ne' (Nat.choose_ne_zero hw),Finsupp.add_apply] at need
  let s := (Ico 1 (Nat.log p w + 1)).filter fun i => p^i ≤ h % p^i + (w-h) % p^i
  have v : (w.choose h).factorization p = s.card :=
    Nat.factorization_choose pp hw (Nat.lt_succ_self _)
  have spot : ∃ i ∈ s, e ≤ i := by
    by_contra! bad
    have card : s ⊆ Ico (a+1) e := by
      intro i hi
      refine mem_Ico.mpr ⟨?_,bad i hi⟩
      have h1 := (mem_filter.mp hi).2
      by_contra! fail
      have q : h % p^i = 0 :=
        Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (show i ≤ a by omega)).trans dv)
      rw [q,zero_add] at h1
      exact (Nat.mod_lt (w-h) (pow_pos pp.pos i)).not_ge h1
    have hc := card_le_card card
    rw [Nat.card_Ico] at hc
    change e ≤ a + _ at need
    omega
  obtain ⟨i,hi,ie⟩ := spot
  have step := (KaneProjection.carry hw pp.pos).mp (mem_filter.mp hi).2
  refine ⟨w / p^i * p^i,?_,Nat.div_mul_le_self _ _,?_⟩
  · by_contra! bad
    have L := (Nat.le_div_iff_mul_le (pow_pos pp.pos i)).mpr bad
    rw [step] at L
    exact Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_add_left _ _)) L
  · exact (pow_dvd_pow p ie).trans (dvd_mul_left _ _)

lemma next_factorial {H h c w B : ℕ} (ph : 0 < h) (bound : h ≤ H)
    (gap : h+B ≤ H+1) (eq : c.descFactorial H = w.descFactorial h) :
    B.factorial ∣ h*w.choose h := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at eq
  have f : h.factorial=(h-1).factorial*h := by
    conv => lhs; rw [← Nat.sub_add_cancel ph]
    rw [Nat.factorial_succ,Nat.sub_add_cancel ph,Nat.mul_comm]
  obtain ⟨g,hg⟩ := Nat.factorial_mul_factorial_dvd_factorial (show h-1 ≤ H by omega)
  rw [hg,f,mul_assoc,mul_assoc,mul_assoc] at eq
  have same := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) eq
  rw [← same]
  exact (Nat.factorial_dvd_factorial (show B ≤ H-(h-1) by omega)).trans
    (dvd_mul_right _ _)

theorem high_deficit {c w H h B : ℕ} (ph : 0 < h) (hw : h ≤ w) (bound : h ≤ H)
    (gap : h+B ≤ H+1) (eq : c.descFactorial H = w.descFactorial h)
    (size : B < 4096) (s : h < 2^KaneRange.binary B) :
    ∃ x : ℕ, w-h < x ∧ x ≤ w ∧ 2^KaneRange.binary B ∣ x := by
  have dv := next_factorial ph bound gap eq
  have r := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.mul_ne_zero ph.ne' (Nat.choose_ne_zero hw))).mpr dv 2
  rw [KaneRange.binary_eq size] at r
  exact shifted Nat.prime_two ph hw s r

end KaneDyadic
end

/- Source module PrimeSound -/
section
/-!
A compact trial-divisor product.  The four paired factors for the
thirty residues avoid constructing an enormous factorial at every leaf.
-/
namespace PrimeStrip

def block (f : Nat → Nat) : Nat → Nat → Nat :=
  Nat.rec f fun j desc i =>
    Nat.mul (desc i) (desc (Nat.add i (Nat.shiftLeft 1 j)))

def coprime30 (i : Nat) : Nat :=
  let x := Nat.add 15 (Nat.mul 30 i)
  let z := Nat.mul x x
  Nat.mul (Nat.mul (Nat.sub z 196) (Nat.sub z 64))
    (Nat.mul (Nat.sub z 16) (Nat.sub z 4))

def divisors (m : Nat) : Nat := Nat.mul 30 (block coprime30 m 0)

def extract (width n : Nat) : Nat := Nat.land n (Nat.sub (Nat.shiftLeft 1 width) 1)

def multiply (s width : Nat) (decode : Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun x t => Nat.add x (decode (extract width t))) fun n prev x t =>
    let b := Nat.shiftLeft width n
    Nat.mul (prev x (extract b t))
      (prev (Nat.add x (Nat.shiftLeft s n)) (Nat.shiftRight t b))

def table (key code : Nat) : Nat :=
  Nat.land 255 (Nat.shiftRight key (Nat.shiftLeft code 3))

def check (s width key x m n code : Nat) : Bool :=
  Nat.beq (Nat.gcd (multiply s width (table key) n x code) (divisors m)) 1

def plain (s x m n code : Nat) : Bool :=
  Nat.beq (Nat.gcd (multiply s 8 id n x code) (divisors m)) 1

end PrimeStrip

namespace PrimeStrip

lemma hits_block {f : ℕ → ℕ} {n i j : ℕ} (lo : i ≤ j) (hi : j < i+2^n) :
    f j ∣ block f n i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    rw [show j=i by omega]
    exact dvd_refl _
  | succ n ih =>
    change f j ∣ block f n i * block f n (i + (1 <<< n))
    rw [Nat.shiftLeft_eq,one_mul]
    rw [pow_succ] at hi
    by_cases a : j < i + 2^n
    · exact dvd_mul_of_dvd_left (ih lo a) _
    exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

lemma expand30 (i : ℕ) :
    coprime30 i =
      ((30*i+1)*(30*i+29)*((30*i+7)*(30*i+23))) *
      ((30*i+11)*(30*i+19)*((30*i+13)*(30*i+17))) := by
  change ((15+30*i)*(15+30*i)-196)*((15+30*i)*(15+30*i)-64)*
    (((15+30*i)*(15+30*i)-16)*((15+30*i)*(15+30*i)-4)) = _
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (Nat.sub_eq_of_eq_add (by ring)) (Nat.sub_eq_of_eq_add (by ring)))
    (congrArg₂ (· * ·) (Nat.sub_eq_of_eq_add (by ring)) (Nat.sub_eq_of_eq_add (by ring)))
lemma base30 {r : ℕ} (p : Nat.Prime r) (d : ¬ r ∣ 30) :
    ¬2 ∣ r ∧ ¬3 ∣ r ∧ ¬5 ∣ r := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro q
    rcases (Nat.dvd_prime p).mp q with h|h
    · omega
    · subst r
      exact d (by decide)

lemma divides_all {r m : ℕ} (p : Nat.Prime r) (b : r ≤ 30*2^m) :
    r ∣ divisors m := by
  change r ∣ 30 * block coprime30 m 0
  by_cases d : r ∣ 30
  · exact dvd_mul_of_dvd_left d _
  obtain ⟨two,three,five⟩ := base30 p d
  let k := r/30
  have lo : k < 2^m := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<30)).mpr
    omega
  apply dvd_mul_of_dvd_right
  refine dvd_trans ?_ (hits_block (f:=coprime30) (Nat.zero_le k) (by simpa only [zero_add] using lo))
  rw [expand30]
  have classify : ∀ n : Fin 30, ¬2 ∣ n.val → ¬3 ∣ n.val → ¬5 ∣ n.val →
      n.val=1 ∨ n.val=29 ∨ n.val=7 ∨ n.val=23 ∨
      n.val=11 ∨ n.val=19 ∨ n.val=13 ∨ n.val=17 := by decide +kernel
  have nd (q : ℕ) (a : q ∣ 30) (b : ¬ q ∣ r) : ¬ q ∣ r%30 := by
    intro v
    apply b
    simpa only [Nat.mod_add_div] using Nat.dvd_add v (dvd_mul_of_dvd_left a (r/30))
  have rs := classify ⟨r%30,Nat.mod_lt _ (by decide)⟩
    (nd 2 (by decide) two) (nd 3 (by decide) three) (nd 5 (by decide) five)
  dsimp only at rs
  have residue : r = 30*k+1 ∨ r = 30*k+29 ∨ r = 30*k+7 ∨ r = 30*k+23 ∨ 
      r = 30*k+11 ∨ r = 30*k+19 ∨ r = 30*k+13 ∨ r = 30*k+17 := by
    rcases rs with h|h|h|h|h|h|h|h <;> omega
  rcases residue with h|h|h|h|h|h|h|h
  · rw [h]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  · rw [h]
    exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)

lemma prime_in_product {x Q m : ℕ} (one : 1 < x) (hi : x ≤ (30*2^m)^2)
    (divides : x ∣ Q) (cop : Nat.gcd Q (divisors m) = 1) : Nat.Prime x := by
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega : 0 < x) bad
  have bound : x.minFac ≤ 30*2^m := by
    by_contra! huge
    exact (Nat.pow_lt_pow_left huge (by decide : 2 ≠ 0)).not_ge (sq.trans hi)
  have pp := Nat.minFac_prime (by omega : x ≠ 1)
  have d := Nat.dvd_gcd ((Nat.minFac_dvd x).trans divides) (divides_all pp bound)
  rw [cop] at d
  exact pp.ne_one (Nat.eq_one_of_dvd_one d)

lemma selected {i n : ℕ} (s width x code key : ℕ) (hi : i < 2^n) :
    ∃ p : ℕ, x+i*s ≤ p ∧ p ≤ x+i*s+255 ∧ p ∣ multiply s width (table key) n x code := by
  induction n generalizing i x code with
  | zero =>
    rw [pow_zero] at hi
    rw [show i=0 by omega,zero_mul,add_zero]
    let a := table key (extract width code)
    have u : a ≤ 255 := Nat.and_le_left
    exact ⟨x+a,by omega,by omega,dvd_refl _⟩
  | succ n ih =>
    rw [pow_succ] at hi
    let b := width <<< n
    change ∃ p : ℕ, x+i*s ≤ p ∧ p ≤ x+i*s+255 ∧
      p ∣ multiply s width (table key) n x (extract b code) *
        multiply s width (table key) n (x+(s <<< n)) (code >>> b)
    by_cases a : i < 2^n
    · obtain ⟨p,l,r,d⟩ := ih x (extract b code) a
      exact ⟨p,l,r,dvd_mul_of_dvd_left d _⟩
    obtain ⟨p,l,r,d⟩ := ih (x+(s <<< n)) (code >>> b) (show i-2^n < 2^n by omega)
    have e : x+(s <<< n)+(i-2^n)*s=x+i*s := by
      rw [Nat.shiftLeft_eq,Nat.mul_comm s,add_assoc,← Nat.add_mul,
        Nat.add_sub_of_le (Nat.le_of_not_gt a)]
    rw [e] at l r
    exact ⟨p,l,r,dvd_mul_of_dvd_right d _⟩

theorem prime_row {s width key x m n code : ℕ} (pos : 1 < x)
    (bound : x + (2^n-1)*s + 255 ≤ (30*2^m)^2)
    (cert : check s width key x m n code = true) :
    ∀ i : ℕ, i < 2^n → ∃ p : ℕ, x+i*s ≤ p ∧ p ≤ x+i*s+255 ∧ Nat.Prime p := by
  intro i hi
  obtain ⟨p,l,r,d⟩ := selected s width x code key hi
  have step := Nat.mul_le_mul_right s (show i ≤ 2^n-1 by omega)
  exact ⟨p,l,r,prime_in_product (by omega) (by omega) d (Nat.eq_of_beq_eq_true cert)⟩

private lemma near_bounds {p x w s j : ℕ} (pos : 1 < x) (lo : x+255 ≤ w)
    (a : j ≤ w-(x+255)) (b : w-(x+255) < j+s)
    (l : x+j ≤ p) (r : p ≤ x+j+255) :
    w-(s+255) < p ∧ p ≤ w := by omega

theorem window {s width key x m n code : ℕ} (pos : 1 < x) (stride : 0 < s)
    (bound : x + (2^n-1)*s + 255 ≤ (30*2^m)^2)
    (cert : check s width key x m n code = true) :
    ∀ w : ℕ, x+255 ≤ w → w < x+255+2^n*s →
      ∃ p : ℕ, w-(s+255) < p ∧ p ≤ w ∧ Nat.Prime p := by
  intro w lo hi
  let i := (w-(x+255))/s
  have top : i < 2^n := (Nat.div_lt_iff_lt_mul stride).mpr (by omega)
  have a : i*s ≤ w-(x+255) := Nat.div_mul_le_self _ _
  have b := (Nat.div_lt_iff_lt_mul stride).mp (Nat.lt_succ_self i)
  rw [Nat.succ_mul] at b
  obtain ⟨p,l,r,pp⟩ := prime_row pos bound cert i top
  obtain ⟨left,right⟩ := near_bounds pos lo a b l r
  exact ⟨p,left,right,pp⟩


end PrimeStrip
end

/- Source module LiteHalfData -/
section
namespace PrimeStrip

def sparseData : Nat := 0x22041b0600000c050208111009070820020004080b0e0000010200060400030a00180800100503090406012c0317042a000000000b15032c0f21070300000e09070003010e0800001804000000000a0a000805070407051d05101e192614071c10012c06020a000003030100031f051e05121313140c0a0039220200000000000000160119010300080413100512080a0c0d262307000000080f0704060d000c01040a0212052e040f010f09050d060400000000070100000801010d1821010d0000020308102e020911000000002f1205241b0a09331124001d120216010016150302070d0a00001d0618010503100004040309110019310b001c150000050e000000002905040f0f0515000e011805050211181205000002060a040000130a122c0512170c1c0d1b1717011605050001040000060f0206000e1e090103000b00170504010b08090804030700000000011603000104011a090002391611090e01031f0b0214000000004e0c0204030109020a22161a0302050d120100000d0100000000170d01020b021a04012c1d000a2a06143e0805010407020600000002140b0e150007171a040001080302040d011000000e000000091207000c040200200101080903020100000c030000070a14060715061302060a03000d0217040c000b0c0901000000000007160d0a060f070f0f01331b02040f0400000b0622020000000003021209080c0000060b07220107030000002105000f01210000050e022806200011070c070211090b030708122000000d1c0000000001021a120d061f0d0e0310060d070211170100000200020d000018090412010a02290500241c08020506121d060b0000060e15020113010811050d15090408050e0707021a0219000000091404010411150e28010000080b071b100414120000040e000000000f0411122b2a045511020d01210b06020b3f0d0e0c1200000000050e082518070f03010d000200000b010f011a080709121900000d06220d150001120711020f0e04060b0c14020d0000092d00000005002707090a08000005120c081a091703030800000e04042300000104010209021d00000000020e0301081d2d00000000080e0b220d020200080312260608080000041d000122010e000010030713120502000908121a0d1f1e0400000a0f04051424000000000c1105000105240e00001e0d000211070105000020030000000007010a0202140810001d00050e1e0f1911021c0d1301143f00000005001207100917001e0206000008001712061100000d06000a1426040927040202050300010c0b0b0400020024000033080b000815031100090000150d0621071204020000101200000000100300000c05070d0c13051e00000601000b0a000d1d0000000021040e0c0501001a20260412002517080b1201130900040700000b03260100110000071e063100060a070002260c0000030800000b100413030c0b12001408060400010214021101000002031115000008030a0a040b002a0513030d0c0e26030019000f00000f0a0608010a000009350715031111030b03130206080204000002000d1b250200262609040406090a1004080629110601140000000006050b0910121505000002031c050214010d00000211000000000c06140d000e03060109071317000813010111030106030100001a0c0a1102002c04000a0200081f0a1303200e040000020305000702230e04030000060c010f03010c0b0a01100500000b010f021802110001070c0e0204090206090509001a121500000000060600000004000c020d192e00000216030505260e06000000000e000005001400001c14241b110d040a0f0301010a29171e000003020014070603010300011e010b1a053400030b000002130000000004280414110904000020170b0a030c10051400000f0b170b00001c08000301060d010903100f010102000a21091c000002090111081b20010d1303000e150717150904013016090b00000000263e13001b0a09050122000a02030d040c1106030516000000003e131907001702060304080605041c04000b0b12090a000000000d0b000017190008050208070016000c020c00070c0805040000380c1f18000202060101000506001403191a030600001c050000020709080214041c07100e230721001417230507000002000731000008271a0d2e07060316070c020608052d0c05000000000c070e061413091f020004030022051d01090d1f1218000000001700010006070000080400130206010d00003e170a100f110000000001040212020f0c0803020806061d051b0400000000150000000002030b0a0305030608011004170b0d1004040000070616050000020a060711140e00031005090415120412060518000005080d00090a0e24100f0301021e1101060500080406000a000000000402090017032d070000070407020026010c00000527000000001a031003131108440b0c12101e0e141318010209040a000000000e0312081b0905182e110206130d0007080f100000010000000009070917041e07080803070704080905020a370200001c0600000f0b04271f13141505060c16000e14101004060f0000010503030000001117062f33002b05080d10160e060b0207000000000a060904020c020118010820171e1e052a0c1006010a06080000012c151e07150705050301331c040e0000000c0102030207000000000201001a030916030000090b071f1801120e000007100000000003070b030a07070a0505160f04040502250d0d071102170300000909080d0601051d0a000c07000005071510260500002b0b082d0e03151d180e0b030704051123000d04140005000000000001100101061a050615050e200a00043402030000070500000000100200001706000e0f0204100000000c05060908060300000000000901030a080f0610010f050203100a0a08000c0107040e000016420c110f1d07060404121a110612010000261f00000e080000030a050013011b1c090008000107090001030a0100000216000700000215161914210709010d1d0310180605060305040000000f13000432110c02001502020c011600000f1e0e03031d0000040c010202002c000a0402110409070206140e0901290635000000000300080d0c04030f00000c020900201e000400000800000000000201010703150701010e1b1a0e01000a12061a0c0301030600000f131811070304020b0004010001110c2007310e00000721131006200501001d0000261f01130603070a1801060000000000000e0b0003310c1e0109000202022b13251917000222000000000216010105120b13130203090000070806050404221600000000030530051100000000022c0c03020f1a02030001050b1300000005080401120d02001d0a131003000d000404110200000a170000000009080209230603020000040021070f031f03000008030b0d00000808220909080200020d0104110c045116041e090000090402030e16072c0808071f010802020000030e050b021e00000000020c0f13051720070000140226010c020b030d001201000000001805020c17040004170605090405060311090602000900000000060600000414050802120301111707040c050206050f1616000010120717171b02030a0d05120e060008060e010000000217050006080802100437040005050a0402171a070a0a010000000021070000100603010e02130107010b0c1c1010082c03000000000e0c080a072b0302110c0a1100021404041d0c0c14310d04000004070a0e021a00002d0a08090810000b0000170c03012708000000000b0c0403040505000a0c000105000b0d091000000503000000000d13061312030812011605060201070102000a0f030d0b110000340100001416090732020d0d0a07350602030102000001010302271a0a1204071500140f1602120522071307081500000000090516131001080900000a2602200a0a1e1600000d00000000001a00000003050800010209002c000005020202070602000000000904080822090a0d0b08022a0101000605040f0a00020000000006060201010811032500040e0f080801150400120000090a0303052d1607080e0201010d0617110c1004120004280000000002060000110c17000404050901130c0a1b091001252e00000000030e2d03012109050906190c0c01080b0107061c0e0001130000002313070916051401030c1c03200a2207010006011b160200000000060b002935100101120b0113060d180514040000061b00000000110c0b0d1607260c131b1f073c0008160a20060807000d13000004000d0d002626210a0a150008010f0803060b1500000200051b00050200080c0c0505080404190103170409040100000000090a0f0b260d090a02021c0612041e05111900000912000000001a1b0000191d1e21161c18050000070c07070503070c00000000100315340606050d07280500050c04050f09100d07321b05000012110c0c040f0a0108051c032101020b00001c07000014010c0203241c1c060a030504030c010e3004000102000000000000000200000101000c05120d0b110c0e1e12040c050401000b000001102a11150c0000090a3e0b0501000a0000080013040c06000004110302110000051e0204060a0b0318010003140003130100000000021c0a050000350d0a0a0c0807152105200e00000a0400000000160e0b17070c1013121d010c0105172334031505030f0e1e00002d02011b010b2f090125001002020107160e020f00001e070318070306220508010003070f050418300d050f470900000000020009050e0e0100070411050207001a1224010401110000000010010802040d0049440c010400000612134909021806000000000305020c0f0800000d0a000a0f060d000c070f0b160c0d0400000b062b1c0009171b030a121b2c0f0904180f0e000000050813060000021702012d13001800000004080c1603062e0000000000040000110301260902112501022003040707110200041200001d03140d000200080106091300002e0300000e3011040111000000001b071406050d060d0000100d040b30060e3c0301000000000000020b05041e1108050401210411290e000c110200083300000000140104130202110900050202020704020e06190a150209000000010100200e10011a020b0b090604030628010001000011071e05110f0200011c1403260a0a040509021f21041527000000000f06000015080b020201180b0f0e1607030b0902040a000000000d1e0304061204000d0200141712001a0000011c07040e05000025200017020100000f0008010711000e0000070200000e1e00000c0301041301140e14031613081402040310180200000c1117180000000e2305220f041c1d031400030a110004000102080f0e160000022f00001602000b2022030d1102010f0d260f0800000a0d0e080a011b0406081a0918051a030a2a070403051c0a00000000053409080008020a00000b030e00001c060600000a050000000000130000011000080b020100010800081c162107061b000000002a2317010d110612110304100006050912050f09050103070000080c07280500081e160805000a07190202001d280000031b0b01040b120b1a0303020014170d010223180d000107000000000d080000050003070800021201021400070c0f131b1500000000020217000f250502040f06251102260106260605040018080000011206203521020f09021106110f062f0b110a01071105020000000015210710030414080a31180d02021a03150400001101070a00000e0107070011040c1601020c0a01000512170b060d0411090000010b06000100030d18000d0304010b02010f0d0800000000041f1403010d0f010f0c0b011214001501070720030000000000030f1f0d091903031112070d091401071b0d0805070f00000000110700001e0e01002416110200000c0114230d011b040000000001111217010f000b0323100a0f0d0202160900040b1119180000020b020613021a2c0a10011d0c0b0b0918010c080000002c0c0301010004020001151811020f000001251414170a000000000a0700000218110000140b06010c2e1d000b01190108000000000a1324050e0100000c0302120c04000000000a02060c010d00000500012e030b03061115120e18030a010902171501071b100000000003160f1d1d0015082d0f0e03092b0209010900000c0f021b0000023307040a3b32210a00000708092804040a02350a0f180700000b130c04091a013f16081e05070406071109140900000808100103080c0f0d000a1c06030110041c1d1b0000070e0000000006110205080409040511040f0604380b0206042b0524000000000f120201090106181606040e0902020101010b0c0100000000000d0103010f050000042e0f0c11010d04020e070c0429213200000d170b080107220b06060b0c1f050e02010d060700000503070b00001409030e0005020101021702140c00020b000000000000170000030106050e00100a080519030c011d0502040f01000002040131020201180a11050c04030c340000040406160c00000000000900080900110c080000190e021705101004080c0801000000000a040004000205090014000e040401040015220c011000000000100a1d002c0000190e0f38010000060e350f0713200202150000000b29040d0a0c0619031c051d030703030806260000131a1d140206120706122203000b05111407031f080c080700000000171300000e15080403020b05000022200612070a2e0b000000001305050c046304010c20050406260f0c14190302090904040000081d04060c040c0c14001207151e040401020e1b2200190200000707040a02020804011d2600040a1b0e08060e0100000b0604030000080b280f01190808111003010805020c0607060e00000413000020271205120317001b0b060804060001032102100000121d01030f05000004030f0a000204011b020905171e0007000000000a023b052910040700002f03030a0e00080300001808000000000503000015200929040a071a06000700040d03001d1c00000000160c0a2e02050b011e011e0c10120607030028010301080500000c021b060a0300001d00070907021d02010c01110000020f000402141113011d120201034311020b10151f2c0c0300000000020b0000330702080d00090200002c0910130c150804000000000a1001082918000006170502490a000e030b011f040b0f030000091d0f080d01091011021310042f06000701130b002307030000000016040a050f1702221004080517030414000000000d140508000015100502310f0711000622040c252a0f100c030b00000116000000051300012638051d100917171a13092210260900001302231a0409011a0f1b010a000203020101010405060a310000000010063c073e1e01150705020f05000704110807061605000000000116000002040f130308050100000b11430a063d052000000000030e0e0301040817020c00080b27200a0c0702170701270500000e18070b0503111f090a030302091905180302130000120908060000060f01000701050f133a0a0106120e0a04070000000007020000164f0001031a0a03100a2706010c070b030f042a00000918040715010000051c1207001b010700000829100a1c0d000000000f170e0501000607051d050d03010611051f030d090c000000001b210106090426050a01101400002b0409260b020a16000b000005061f0d0c1b190003082a0313012b0b150013030000121a00000107111e0a09010d110316100702020c1709090a00000a07030a00080407010806003b00061f020502071f050c110000000002082c030c0e02140b0d002f06000101251409063715000000000803030b00081a01011a420b040d03010b001d09010500000000070d0018161809111d20140a030100050206011005090b00000008051d010c080b000110030b39030216090e1b06000007081b000000010211050e070617060e081e1501140e04040000000022060000061b0e030108021e0719000515001c130f11023300001f13051a020103011506141619050611130615050c170e0f000000000d15001000021728000002050d0c190b1e08000016140000000019040209070107070000020c0a14000b0106011c181a0d0000001a17010d011009080e000119170511041b07030b00000702000002010a0e030f3a011c010812012d0310030513040000061a11031b01031b191307222f060b2a060d03052c070a0d0000000010010000081206022614040400001d001f15000d2f0c000000001b0604091034300304130f11030b2f0f04052908022e000a0000280713010209160f030b0c122e21010a000002210f140200000013051e000710191618020801091603080501030100001f033105000005060001180001011002001702100c0d000c0513000002000000130100024906000100000b150000142701160d350000100c070a0b050118130805120a04040220020100011100020000000002000e07012c00002b0a000208020b130d1f0000190300000000130a0000020c010f07161800000000040e0217060f110f02000006020c060a0f34040b090507061c06090804360100000703000006050e1000070208130c0007060f0200090706030000000b14090a1000040209010301050c020200092c1d0e020600000000020d0029000908101605110800000c0105000a0300160000000004010605140c0000090b1610101903050a1f01051a2d130000000309040a070202000b280c02230f0212070400410400031100000000011108151a00001700000118040209060400000003051304000024020b07010202002001030700060d100d0b0b030000031100000818030b0208141c01260c02100109251a0c050700001400140010050c1819180000123804190410150604150d05000000001e130502020c3004090e0106040b000c041e03040508000000000003190604020603160d070e000011011b0a14170b09000e00001104040506051c0312140309050f0c080c1b07090000000f00000001080529010f0805050b01010400003704000800000100101700001303041a18051f0410070e00200c0904050b0000000005000e06071003150b030f012f051003120e03020a180f0e000001060c25020600002a0e210311070105000007180a040c020000000003170e09122b0503050f06100b15070610010f03081000000000021b0001140010030701090317040c010502070100020b150000000e000014060a1d1e030700091d060e080f09160000024800000f12190c16040c00010c1c0a141e07070001153000000108060301030d14081a0d03010b084211040d050000021c000000000e0f00000c0b071910070e140e03100b08090404240100000000030e180014090a0d0b111a0d0614172301010920240608070000090c0a0f0002020f02010102020b0401120e0002000022190000530f01050e003b1f04050605022d060e1d0e01010000060008370000001205041601050e020403041e110d1f181400120000010805142f0c0a050602010c12280202081e25053e050b1c00000502050104100009080c1302183b1c0416140621071003010000000030010518130d0c010000071607112f0c190400000c05000000000323040715040e1a050a100e090014000c401b05010327080000010f160d080c040909040c00050a04081b060504000000000000061011020101011a020e1a041304020204060a170000070f0019081a020107140209071e010502111606040503030000000017080000010a0b1d0712150100000200010a09021d1500000000040309040b111d0700010b12010112051d0c05070004140f000013011709170615190b060a030126030007091202050605030000021401040407000c0100000e001b081810170c0600000d0205150000031a08030a09010b1d0c100c0907020c0500390400000500070208050800030708050d040f0706020b0a0010120000001208350f040600140314080a37070e05070f00070603071500000000130900110c03050a060b0317040612170c080000010800000000090e00000215040e0005011e1302020201070a010b082c04000000301c13190205090d0112080903160c010d150500000d11000029120c020602160901100505050f0401000014420000020505060f1123150b01160b0e1a080d040703150412031000000000030a0918131b121f05020b091b250809021906010811000000000314190d0722000001270c020215103a00000611081304200000221e240806050d1b070a1d120e061528080c02101905230b00000000000308040114064d080a0d01063c0206010e0000041e000400000a0006110218020a0301000b35010707060c011300000c02000004010f0b01000104090310000d1f0000070a041a00000500210e1b020a15000100000a10070506000b150405080f0000000006000803180105171104040b0b2320042510080c010f0000000007210f0b182907131913030900000011050605000a020e32000003010c380e0907100900050007130c120409010d0000070100000505110f0013031811150722050204120904180b0000010d021200000a0a0b0c020c190d00002204071c002a0e040000000005060404030216240922020201000001061d0207090e06110000000a0600010a000b0b05080a1210140000000401001214030000000005060002051a070c00000b050a0607080521172e010700000000071011091113151a022c01162513001b0a0c0104140001100000120b1d0a121014050a0a0325000314092a1409060000010a0000280a0614180904130d0e02021101070d05140806000006110a03150418051d03000003020d0a040a03170000131400000000090800000a1b00020202020c091120090410030b020600000000030602000101051d0200180a002d1c120038150f070a210a0000020012111826000000010503010c04020333322e000006060000000d090907250111410b1700030700020a0d031600001d04120b00000b03090209113418190b090014090000060e051800000b0b0218091400000209060100062e160301080001032e0700000404010d1706170600111220080d0a041a0222031b0e060f000000000b24080d1304081b0000001418080718000a0000130a00000000040a030d0006020601050f06010d0101140c220303190200000000070c17010c5108060305160a070e00041b000a0000050700000b08010c00011515201e0f0e18050207010d0600000006010005081500050903014f0c011e0e100403470018163400000000070100001826080303200914000003020e14012a03200000000018010f0507001b021e090107032205230122060708000b030000390b1f09062509000401002b1106010a1604120200000111000000000407030c17060702050504071c1a06020d0d0000080808130000020c080301080902010a01051b061a060002061200000604000e08042705020602182105030902120d0e0509070700000000021b0104022707070a05060002030a020b170401090b000000001b07051e0d060c05080b0706191d0f0f02121038093600000000000610000d1a0f12430003140e17070f010102060412090500000000061a110201091908150910030c020f00040d0000150200001c2806060403010421000a00180408020401010400000d010c08000c1403000409021303000b291a102b06080600000000001b0f1601100e060b07000f16081104000607050b170a00000000140718220c1500000008050c0801100d00000203000b0e00000003050c05070f030409032e031c02051e0b07310700002b1300000000170403560015020424020b051a0c0d0202050000030d0903000004010c0905002b01230002090a041b02070c0c0b00001c012a2600230d00061406122e0f120506000b09012800060000000000020b0c280100240000031a080b1400070200000b06000000000101121f02020404010e0e020d03011302060d19090a00000000011100090409150d05091100064c03060a04010a06090504000005020d0701282f03254904021a170839060805020000040200000813030a0003010401050b02020d04080321080100000503160d00000f0f25060702001b290004040b030b18030200000000000a0e180d151207060b01091601180301010105030310030000030f19071b050211040f09111106010700000f0f010c03010000000003170f0b0e090f4c00001901100e150b051800001a03000000001d120103010e03140d0724022f050209000d0209160003070000290001051b0905180001060200000a050600020300000623020f01311a0302060704081a2604001a0f020a0f27010000000000102f030b07031d02000d0110051e00100c000011000000000009200000040b02170a030a1100001f0c030200000106000000000d040705002108220905030b011e1f0205080403150105150000070208050507071309051f010a2c00020703014000001f1f00001d0604030d0b080f101e010d1b12280a0908170600000705230c0000010412020410001f020608000d17421a23061e0b00000a1210080c02010601110c1a020c1b05060f02000911001500000902020602164e0103210d00001400030700041d0521200c00000000070a09051402080300001802020d0401062100000414000000001307020202061302000b07031329093c00001f0212060706000006081f271217110901030001091a020c0c020c00000000040317081b001100140000070b0605230604020015320300000000050906100e0e020921110e140700190212020a003a0400000000190408021f090f040217190000002a0204010a340e23000000000208070f06130000170904340f020213130a05080a07301f0000021600130326020d062e0b0c0e150026110001060000020500000000110007010019261b1c06000a08120d1201100000020700370000041512010e091007160a1e110e0c0a07060e070f000011390813130b230c0515030405080103000005080b15070b000000000610080010090101090804031208000b040d04290c050000000000090e091b08022701100302090605030f020b000804000000000e19000020050e03093a060504271e1126080706090e003200000c07060304000c010024140a010a05020e0a0101000008190014022a0410150d0205022213072c03131b120211110000280503020000061002090b00030b060b1c010008061d0b160000000002010d072c110d1504021a020b01280206021101070a03030000031a080b140100000005024906110018000001010e0310040000000014092a1914151400040b00020e04031f020600000f0700000000010d0500100109052929040301020808020319071d0f011300000202020304040f0002060704090505130d0703080000071303080104040109030404040d0208040a0f070c14042800000000130a0f11110607280000050204010101050300001214000000000a1411180d06000b052711060d130e09112a120405140000000011000a161b042a09072b0705121d10040f050f08051b000000000e01120205050d0701050627020303071502051e000009020b01211605050a090f071d0e11060110000e0410060100000a09031a0000050a040a0c022f0c0c05270e0400240112060000000005020815060d17230d090320021708060a0d08030b18131400000509002c15030207150d120f0200070715021c2d010d000b0000000003020204101711063513030d0603010109010000080100000000100301071103100c09050b000d040004020b20012116210300000401080516071814060308061001050c0400220200000d0c0f070f02040c00011e0501090a0206150b1003010b1400000000213f170401011a0b140303142700110407080000020300000000110d0000000516031508170000000f0d00150a0000130000000000040315410a061a0900380a0008061a010600200e1217180000124a2b0a0014032925190d100309350000000b0300000a080e02011001010303020300082c032b0719020944160f0000020e0a060000121504060f04020610150d01170322000d0e120300002b0a050c011500000e0f1c0c1805000e000003131505010900000917370104042d050809041000060b0113160f0001070705000000000102050505091b01110e1a0a13070c0504030000020600000000000b1016070b0800011e0f1106170a24220717020e03060500000425092f020b0204000e0c1b0e070608230e2c0a000002021d040d0405120118000a183c05041e0b110f0a00041100000000010e0c080200042800030a24010506020a0000041e0600000000050b11150a260202160604010000040009010203020700000000070007051a120000252c020e1106000406090a070d050b00000022010e230d040902120b0b1e04200e081d090401000010372502000005130a0205150210000000051c071f1f0e0e000016010b1d0000150803001112011c0800010909260320161306040000070d0c0d121a04122b070c0b0e27000100000112010d080f000000000205010a0007090000001905030804010132150b0506000000000800000d05120704012303030200030142021f01151a000000000101020825010a080211021e0f160c0905130c070600020a0000110b0509000a0f061612031003121006190812180000210b2909020c030a05000200040a09201f00000b05062603000000000b07000008090b1b0408051e1409010a000f0219061f0000000007190202040701050e0e0a0a0c0e031822000c04090b1a0d00000e00100301110000101201110c080a0f0000110017040f020000160f0c07080c02060104031b08071523000c020f00002003000000000312232203080c140401000e06000207061106030e06000e000052000000000b070c00070f0204001c04050b01090000030807030617201408010f0e09022c24000e2a00081b1604000000001c040e1702090d2500000b100c01080807030000140e000000000003000007140345050a24250e030a000d1102290400000000000e16000b230c131b0c0b0511080a000200060401030d081e000016140c0f0a06390b1a0604090f070f020b191e130000040c0102121811040c0705090100000b0506082e0126120600000000080000000408062016150f11051b021306050c080e0000000000160001010b0305010f10050b1115000a1703130703080b09000000043e20110c00050617020c1301000c0510040b05030501000000000701181408120d010f04180b070d0d05290000000c0d000000000101051d0404041a08330b0c0f01000c1a09032e08000d0300000b060118010d12050d0f180b200616041f0703020000000008150b00160412020a0000220c0e050406130909230a000000000b06000d18021a090c0511020504040211171306010d00000000160e000013040611030904090000031a190f0d050b090000000005021307061005110407000d0c0501001317020025100719000016001610140f0d1c0701120c050301040609020c0000080e0b0306191200071012080c0e0e19030b000e07090305000000000702000001042801000b0d16100b001701010420000e000000000803112704100000011207050500021600000311111c0a130000040c0701020013000f0103050b0d1c1f02050b010301060c00000000020b3504130a12000822041c0608080a0c05000008130000000005060d0732021700120a0306010006260806160013080b0000000617000e1d070c07110c14001607080c260a0004000029030008020905121e040905290712230608160100000200000000001111010a310a1109021b19201e1108072104030902010000000005130117060e2b101b1900032512040206060b0d0305000000000901142913090000202f3d132e010500141606080c4b0a0000001503081e00040c03011824070902051f000d0e0c000000021202000006130e33141906110035020a070b082c080d000000000d00000008050b0f06080608070a190203061901060a0000000025050c0305010a10001b1c0600010b080000120a0c02110700000000110a013806092015000000051000070400090e0a0a13000000001b010f17070d000112051401130a30050b0406110008000000000f15010a0c4709200500090700000b1c00050c091300071300000216060700000207011c0517080901010506010400000b0b0b031c0d0305040f01022f000100062212000410012200000000070e00000a030f0b170026130000091b0a01060a030000000000171b050a1f0e120304010402080c0507010411061d220a13000007010304060917030a041b060b25010103080e0600101e110000060800021d0c0a1638113a0f0a0202120b01071d00000a130f0d000002161005090e040004350812131612012a02010a000002080000000b0006100c0701051a02040a010b0e14010a02000028092101290e130f0911170307030d100f1a01161002140200000000030e1a030d070e0900001c0808151a0d03130000040a0000000013040000060308030011120014120a0a08021d00220400000000090d000b022503010302050103190215050118140b02290a00000303021c000000000e0122430f03041b0413000c0000090b0624130422040b0c190101101111010c18081a122603000000000e070000061b01070c05050c0000030e020c021009010000000003040308070600000005010d091c000502090111030b070a00001703050d04110205140c010236150e4001010e0c0b1b010200000000150b000c1715000208000a0603010c110500000009110b000000061a04030016320f110718040c0b041500011a0600001e1700001c0d060a0b03010d0f05111a0b10190202021100000000180800060e151502000104141b052d270d3c1a04040010000000001208080e0e15042c1111040101050b0501010f010208000000001b0c0000000211111715030500000503040e08140d07000000000b010119080807000307030605040101000205040425110f0000091a0e2301090f0e0e000803150e180f0a030f0400000b0d042e0000081e030a12001d0a010d00020109040e0c0b000000000902000000220000051206170b020800071102000d00000a000010030f050305000006040b00041f130a00000e0f0008020c000000001e06040400100c1b1c0f0901061807000d040c030106000000000b0d21040c1d0d0c04200e0e1010180a090905010a040f1200001b0b200b0a0301040b240d21010105000201060a00000d0000000e000104130a0200140a030a2a0219120a0a001b000001040312050104170500010913070b08070c22050217010900000000470a090520001900073402060703060d0e0014060604000000000d080805010434200806080a10040617041e0c142908000000000b140509010402020707070702350a0401110c03070a031a00000a0310010515070f0a08020b07070907060001010000002d110000000c05052204010f0320030014141101060332000000000f080000020f131f0f1b34071005050c0d251616050c07130000090201060f2c05080a0c280103242003011135050d01070500000000090500061100150700000e220705030e041200000e1100000000050e230a0702001a1004010b2d2319030717170f01010d250000010a000e120014002a0a18021307090e03150507000018090000120d120801040d010511130a130402020b13030e000013100a08170013060a020e00201e001c003607040a110318000000001e2000000004081108011001000029190d041818080d000000003e100c2e06000712340715032001210b09031904220500060000000b03182e032e01080016102b0a1a00000003020009160d0000004429120c050e0e0b002205000c0b010d0200050000000112000000070d002d0e04041a080b05181616200f140a1507000001040000261d0207060703022600160800001a04240d02060000010b08020815071102030501010202051406000815000e070000000005040c051542023c041f001716090004050800000904000000000d0800000e0100011b050e1b00000c11071622140f001300000005020b12130203080a030407081a0d010a040e080809070700000d001f0b06002c0a0108050f01040a1a050304000000000505031911060302042d1c0b060d07241008050a0a040500000000060d000007122a0505020e090000180b0503120b030b000000001b020e041e0200000518030e08002e03010408020e10040200000a09150409030a010f1706290d001b05002614000704032c00000000240b0709030117020000100e03001a000f3100000e1e060700000d0f25080f03051b192c020820000c07020b070d000002020000091a060502120a132303020703170b03161f1e100000410000011503010d0d0e00000122160a121511250f01030b000000000e0f0710060d08081000070a150504121c25091e02040000000001130002110011040a021206000006081405130d0704000000000f07380f01060d1a08020403060706000409062b24051706000027000704060e14020400150121172201010b02030000000427030000010d030501120c0802021310000202090d0000000000020700000206020a010e02020401000105080119010400020000090800020d0a00000c0e08070c050f0500000f1129031710000000000b070907150e051604040b0508010c02170602061508000000001f0d060601040908030205071e19140604120613351d070c00001d09000000110608011300021d05050904050c0500001f050000021200110905340a00042005020f0302031d011f000003111404060406001c030d1906060115000a1803000018040000000010040000040604250b06170706020f030706190e02030000000005110107030e17021306000a06001307010d061213060c11000007120d040b1105010c011a3908122d0a001b1c01030408030000002609090b000601001a130306020e0e02121005000001031b0a00000109001f08050809192914121a1c150112140a04000008000000010b0e141a03070503060b13012f2c06070f0c080000050303022a000e1e0d1a0c0c0804150217001403010b0615000000002a290404060206050000060403170801010e0000050400000000250107051e0b0418000b00110104061305150d061317260c0000041c02090201040414050e06070e143c26060a1d0000000000000821050704040f1b012127051408021e0d2c0b00000003070c170b01040500050a0403280e081c42040205020204000000000b010000050e0a3a132b1a080000012f0b171a0f240500000000090d00111004010a12000a07000d0c062e03031d0c000e0000000e0b0a24011c08110112060e0203260104022f0b040f070800000419160a020202010f07030502180c17031107070000030c171e00000e080d030401090201011002020501372205090300000607000026060305000e1409061a11032510030a024a010c000008080b0c030a09020d030608150208332a4009000e162b0100000000030b0003100600051a0902010a023306260400000605000000000f08000022140500070a010706020412010a030e10090014000005030f010f0602041e29080905041c0105150d0000000903000031290c0302031508031e01030407080b000016070000250f060711140e00010e021a080f07020308082d0d100b0b000000000202021901040900140107020c110800130e1a152206000000002c01031f12020000030b1e02083d0f01000010000a010c1e00000d0506000110070e140c0e0009130000080300050f05020100000000110d040d1808260304010009010c1b0d06060000151a0e11000003020c05010a000500000206070211060206191700000521000000000d030325140301000c05060805190c280e1800001b02050c23270d0808020000000103090a0a003114110410000000000d01210712000100040808060b130917020207090a170000000001130c0e140016071b0b0a010000001a080a18040006130600000c0904031e230e03010c000d231d070c06080520000000050000080c131106060a030a010f11100704100b033a0100001e001f1c00000000310d03021a0200000d010f0f0209090400000000070a1a031c1800101a181903071114001903240a0808010d0000150b0231012e0f0b0a03010a1d0b0709000003050a0a1b1100000000060803060419010800000103000b08021003001a0202000000001202140a0616020b080000020018130601021e0308150c01000008100908030814000317090c2218031902111101000003020000040205050d00151c23080a091204050b0807060a000002091f1f121a070d010b09060200030b09020401000006020000000000000000070b060001041605141102010c010f0308030000000005010301060e0716150b0809160c070a1d061d07040a081100002b05031d050f0000140b04190608051a0b0c010b00000a0d00000908040922010c03170f150b171a110410021414000004053202000049010509021b100200210131000100030d1c280500000e0d0d0a1911000f16151f0200090b0303100c0004000004020e0a06160838002f10251300142233002003180d101f010200050a090508030500250d180208000711060b170c06050c060706060e0312160000021202050106140900142e000400060115090a0f0f0b25000e0e030409030102083b0101050e111400100b1d1d0e070f0a05140103121a1114050003190b151a0001070609110101043803080f0116000b11270405260202030001061b0d06010b1803041f1c040e0602010931081a012e0423350b0a0c040e0006010007051418040f001d0b08102406110033050c000106230b0c211103060e030402090811060707090b0407010403090d03130a12120e130002200b100406010000220f0d0112030b0c18041115081c090138000e0416141e0814042e170b02051301020359040106161400050400050b1202160f0b0026080104100c08080a011108081106040d0e060a27000d1a0b100003112015013a101a141b1706210e05001d100402050501120101020304070401000623180110271408000a0d0b1d0719540720060506060115030b070404080b100a01110502231e031c080801031802031108031e0b3e030b04070733060106091a11030a0c0f010e0311001602050e0d15030e2002010304041a0908010607000e0201010403181c30010818090b1f010e150c11070002110c0a0907160c020501122000054301094d0515140615013300010a0304051b2801100d0c0e1c040116210f04071f140800070400040b0f010a0c10060908060c1a060304010a042700011b0604000e0a18090a0c320404190500080a01030b00390d131e10000e2f12010d0f0c0521220b110319180904020b140412082f0502061513091d0712010d050b0b073c04030204221e04062c010d101136090700150118080b0004041e021f0404050b00020f000b03211001090a141e050f0a010612170a2804093b050c061d39001000001102020412150d00081d0007101d240b4307020e0202210f1308000b090d230b0205000408000507100001060e1a0a071608090506150b03060a0f0c0205110e0916110209070121040e031601130e02001c0409010b0b0b31030e3906171204050f0314001507082c020710070f0005010d280b02130a041330122c030301060504011201090810000002002c0b1510040300020f0304001a0a0d0c050000431001021803020618051d1d0210000502171d0307050c06010921072317070f000e0905010a130202021a1604100805020d000212090d01010123001d1b0111182d0800060700090204030a020c01031902110204180d230f0331100f081a001010190817140a061e100314011e04041b1b08061b080e0c050c39111517040c060e4505321513080900291b041a0602051204020503041f000b000604100008080005043c0812020122120202110b00031a1d0e2300160712081d390107030902271c010e0301002107170904190907020820060c022603260a0f0d091a070703140e150a0007020302012109010c0f0701031f03000201062505060503150d020c020309111a11104c16140202130106201203401e15020c02382b0f140306011303010526010107101a182c000710030e101c010a080007160a1a0e211907030108090d00090a0002040f0c0703081d1b0717030f0d03000a0608040404021b12010f0d070926021928250517010f060e1115010628050b0f0a070d20050e0a0a0c170500070a24251d081106070a0e0225011904151a0528001f0b0c0b03010b1b000407010409080706101609051104491a3312020c1b0e05021a041b1005030d0f070103141c190102180b08150d1302001d1b00161b032209010802000d070d200f060b031804200510060114081e0e0d1205170201000114000308340f1a0f120715071c1b051a0c01051a0804001241030304000105110202062104000608030c071b0b26071e04060505002b0515171a0d3105051205010610060e0e1c180a030011010d1315001a00301a05080b000310020c0201000e0005070c0a07050905010d0a0e02040d031f15110b09060706080406000b030e0100330a030007031f0d0b1a100a041402170104060d0f09130000080b0613300c04030911060101110c0e090016140b221e01010f0c0e0f0d13080302000a1605091a1603010e02040a0f0a11080b091207053c07101e0103240703131100060a07031008020107091f150201100c012d0c0404160205030400000e261b320415050202130a0007000e0a031f07020c020115010800040c0f1c091b071006041a0005031201050c0d0403050b170409190100000103190700050d13100a300002040004351101180605062c070f190805030e1f043a0c00100400080802051c040408031a154f250e1d13011f08150902300a0e0e000d1001040203040703130c09140a01022c1e070012040f050800150e030e292406080614070a09110b060115130209270719030106000d0f193208000512000a1206050a091f060301121308020008040a01061d0d070616020002180a1a180f070d1b070206080003260f0304010304060602011f130900170309100b030b090002054e2209090a1b0c05000d010800010a071400021709000a0300250009191203010406010e1e07010c1d3b0634190005032d0207001d02080507041008030b2d0310060e0e000149001504010a04120b1c01061c06050107030406020a090702000002040307050f020f0404000e07060f080e02052b181a06150a13160105082c0901260621041b1325021a0716120a124b140a21250008040113140603080c100e0b0016150905050601091f011203050d0a1000091003011f0502261f1f1d0f00160701080f38083303040b0322001b0e0212040601020b2a02000a1100000112040d091d02040308031a01130c04080b01060c0a0b09040006013300010704140f181f0128050c06111b0404030201101c0b05030d0037160009070a0c0a030e1101000d0e06070304011b3304101b0d050008010002090f080a0c0403000704102212350b0d0a01120208001201000007460a160503521b0c260c02070d030a27050a070723000801010c050e110201010e0300201c0f07090c0d0c2805020210160c250b1b1406040b110c19002d0103000b2101051105170d131f02021d031602001b23031808091217011c01060f020f0104000c49330a2b1511191b070b03091c100425050f260a010b30150d121811030f1016063a080505001b020f08100106140c1d07070a131509010d1e05090005063d10020c0b09000211110d0a040800450506000d0536010a091400001910090b03030a0f3623020e19002101060316150101050904010617140e05010d0b0c05022a074108261d0122070f182f251f1a291d35011b14230c1f0431050c030207000100171f060d0205050404060d0506072400040f1407060f0a170605090404030b083103080b050a0901080e14020a0007000b0804090a1d030107070b0002170306020903051300071a0e01150a041d050501011a06060e0a090702031403130805050d010701000e04061313120607070901021401250c130c0217120302060e0516150b0e1d0b011e07260219153308020c3b16090100120a01060106031115030803120201520500060806000b1a023404121f03021c04100b0902040c0a1c03150e0004131e0b0d040a05060810070d0502061003041002030a090601000f070f0c0802000804010a0e0b0a030c23111d0d06041606120200011a0f0b0d01070d0e020207000b0b020e00070e02021306060a02020a0a2a0e1a00010607111b0b071f011008080516041f02020a00042b15020206241c2305040d161100091c0d09051d0b011e09020f0c05010307150c0a060d25000301000604120225330d0a240301210f19110b140a0608182d0809101603170e00060e1b2007030026080202070716120601040607060e110c031a060022060604001d080600040b110b0f0f02001b23000602050f0a000c0403090e103107270e070304080e261a160d0400060418390205032807070d06062601070411020507000b1114040d0a0500021a0103020217070133020e21020600020c092001010809170a2809070802040410080c0e02070307120904030f1309060b0100190c05010a1c050b560415060a052022060726030802240a0403050106060a0b0356031325031d043d06251d0c26183f1d050e070a0f11050c7d12001402081007031011091000071106051d0603070b240803070502050a0d0101170b040f1614000910001202020202040c07290520010f070909110c1232030f040a0f0108121f0a1219090219010613080f0e0a0702020f1621030803030b120c280f0635211010021b050600130014081c0108120b1c010308270611040f07030908000c081b000e090a0403120e1004160c0201011c0503000403001d110905090311000216060004002726000407140020270a0108030e160f07000b050104080f05021003131d052c03010a0c0008040d040b2d13160c0a05030e221c0d0200050a191a21091d100002031129030a05020c1a2507161b0c080d0d0a200505090c010003041e01141b020b09090102031a0a04040f060d0d160b0f00022d0d1a060b1101010423090110030a12000709070a2921040a061600000a1600160823171f070a170b0a0d0a14150c232100040c1a26001c0a000e040000010009010d041c1b290501093821110700000a1b02052e06020e0f070a100b2d051d0c060705060207131f0b0c20031e160003220015200f0017060101090e020300071e1e08160a1003080504130705180131161100000406060b17080b002413050f01060122091e0e1904010c020a15392f000c041f03040608022a0023000605100f31030816032a0700080a1801010c050a00060e09092f0618052a060a011001060202040a07110b0404040106030a0906080645070318042d0e1006120d020f010c0937020601040d0818000528060d0e2317030405052401060d050211041c030503091a01030214090e0f031c000f130a04070002050c01041500011e090205080500130515000400150414050d01040508001403180a2a0c0b0703200017040d010711171c0c19071214010c000514140a0303350317040f120206080d04090b090522090c020b0308070607031402030a010200010a09020220222812020f0f02000f110521080019052a020510000a111419121c11080305010307270e050a010106120810040411050b0715050c0c050d0404000c04010402050207060f26030007120a28031d0721190121050e0309010f09190d0c07020f0701072e080f0400100e0f2a020d00010206010404020c1d28010707180808040102031811160613170008070404080804000a1d1402050d2b1915120509060200301d060622050f201b000a08050b09040a06150a060749020c0a25060100260d101611020507031213020204030440030e08120105051713072b080b0b4d0600281802021c0a04060010090f05000e23061b162000080f07041400020309080f0011062e0a2c06051c180403090504100705030e040c1c170301061932170e050919080803010c09010627050d010102200206060b00080b0c07020c0008010605080605092205001d050101020c0331070c041d0f04190c1d14091c010026083520160901050819000705142317060f02121e07100c19210e0b061501090005090c021406050304100c2005070d1006140b010c131d021c030d051a15041e0005051b0d001201050220010002061a02120604050c0215040b0c021a00072226090a010107051207010c2203080100070d030207040305020207130d072d09010403071d0c0406030114051c1218071e24140c0f0d1b060a00090205180e12060d0500161b12020005020306020c02010106130b00110c0a01152a0503040502080407072f030002120007090e052701170906012a251f08020d090c01000508010d0418032015010e08181c0d121309000400000a000c1f27221700200201031d0003020110161d000a1804190317191c0713060b170d0102090c254f00100e00110f00020933013119100b0c310f00133c09010a160802090d0f0c0b06030100100202000d06000d081407161e070308052d210d06320209150e12030e01060403141607001c021516040c1114081306011715390500003d1e06082b180a000e08130d042a000222190e03020500090b0f002636011a08050b010c1c080c01010f191d06012a0a0215031412091400110a010310001404000705113202030308060302120a0200090e0109351a180d19060b08060206150e1d0c320404083e02130a0401080e08373a0b050511010708090f1303000409050801040a181419000d20110c0e0404070c00071b010d240004030a2c09020b24061a1b2411000d0e02120800030a0e48042a071c1712160f0104030b0b0c00130300140304113e150b0f1801150011190f04000802070a3227062007220a1102070a1b1005271f00010102030207000b03090d0704081b15020d19040206040c09100502220f0d080b0307041b0b530b0107010405052609000a08242800043415060e010d140c0205071b040324020606050f3e0206181903000b0c130e02060106131a0f2604101508060011001b04092f08030d01061a1613030e1e18100a181c180f050a16041703021e00050c0e0a16120527000a120d0b11060500030b111b040407070303170a180202230b220010080c11040401020c1301011105090204250421291d01130205001a0913040906340909051b11280d07070f120e0a1e02030807100f130f152b01100502080a2b1c01000c140d09010b05130619102c000b030c070e470d031f141705040d1c02080e0d030407001208001b0b0b0f01010944080b07040d101717050f041006080a000108060002010a17050e02060128030c010715140e022216130b020e0101160506082013002f1e0058061008030c071812230b0f01030019050814001302000f0e00001d0809130c24081b111a030401090302041e281103040607081a12140c01020306170a070d0c000b043f1a2c0b1903120402082b061c02091207090a1303030e01040e08151a07061a0206010907190b0213330911002005100307140e0b07011600051412090d02200200070a0606221330100c1704000720050025120c081e0c16060305030301210007060601120c0a09030e070a02000f070a22052609190909010b1405070305061b1f011617090308130f02000807190713090510072d05064e070007040002050304170b051d090a07000b080a0408180f0701220d26050b0d18020c020409121706000e040a0b0503010f0408000f32011008090619030f23140e260a0c01000317070a0118030d10010e1b00021f000d080b0400000e1b030504060b141b04060c0426080d000419301502180a01063f052512021506050007100e09020103010800010c00164a02020413260903040f2202080e0d00150202000a01061c09052f0019070f1d0a0403290e05050c031902060b090d2500000800330d1512162d0a1605001406000a090510040d051a1213000701060014070d161705010d040403112606060402030200040b0b0b0a091225050f080c0102030b1f01000203000707091a02151d210a07060b190a3905090007000308060f101206080f141f21000b03022e191b2300080b040d0d0903020f011100170800060d36050a060f0d170202040401201b100003020239020f0c02030007160c14020501030104021401070c0100110112041432120a1f1202170501192d07020c080c03040c0c010f031100030b13030b00001100240806000112011103150506010e0805070a002f030219040617062d050600040621110c0f130c0e01091e290e1201000c041a0e0b2b211a001205071011080317000c0d00090106030a11000509030706061f0306141d080e060c010f0e071f1b140e050d0d00040208010703012a02011c0908200e0804280e00150e1500050c450707091308020e1c030e0c0b0a0603070b0f0215030d150302000a04021405090a01120f232528100c061d000108052c070400380b3601061607032005010304080c0213000a0003100a091f0620131e15040e030107010509090206120506150200002c11121f040401000531100a040b09040d13131b0201090005030f02003905022114000d02050e0501070b00091d0f270d0e00011000051803050d092c00090815161005272b0a2a040b090d1013140e0b050d0404020328180011111508000605110e07190a080603011e52070e0e370903130b0b04160737022405060102000f040c07021205041600040909010c0404020807003a07030e01360105090802040c160e053b160604051102030d1f150305120d0100201001271f0209260015020e030106340a0f0e07011c011700140c03190c090d0a030a1817050430070003040a0c08000f01010f0b3f003b0907110c02040304081502110c1c1a032d2b0a1e0a050208220f141802010f12011503082d0d08140502002e0d052117121b14020626121c100308020000040f1b101916071d0c0a100d021a001a0619020c1b0b150a19060304071910171a010f301147032f09060203092501010403090103120803020713040102180d04092e0b000707071100211c03160403420203100a0e060512001100020a0d010a0b0304060601050e020001220c09050d0008081e100325040f17050f06140c080407010114060b03100a090f08030d2e0800010a120203080e010623060e0d06030e212402120408030f1c04010d0205020f0c0e00061400060d061102070701050b1007000202290501090e0c021003180a06062b120601022c04040f0112080d07130d000e0106030b26000203031002080a19060500110509070830000419150400001118131d02000713070b0306042703160b0f2201030127000101000a080619131e0129020107281a0b0e0b2118011109111000080e00110c100409020d0d37080b00101c04020803050904070b0c041601010900251f060e021e050c060e0c120e0c0304320204011307060f160f06070e1401191e08362c1c01010b060b0e0f0c040003041301020003041001110309070d010d3c0b2b07090b0903050a07042302050101052014110a0a04030b1330010211110b1b1c5633230a0004070802050040071e050400030405170206001611000106360109150b0a0010230804121f0a0b2707090c16410f2c03160a110b0b073a081505290d2107140c0812130811030a060101030322123605050e052e04010612130a0002000b100a10021a0002280f2000030403222000020a06060b020002090a020308050006010e051c010002000f0d000717053b0d09000a151501090c0703200118010b23001422120208050b07000d02020203041912050b0904010317050009052c050836010403000401000d092341060008121505030c0539020d121f0500020209210108240d00000803090201060b060f1a0a040400081d04130105210a160a070006171504050c061421100d0b170b040f05000205040c0b1402110a00130e0004060c020200191c18050c002c04040202060401070a06081400061c0035080a040405000816090e090c1003040b08180a060c01060522000613081802032a0803050124090d0b2302040a101230010606253927171b191d050507030a260029051b1013180c010a000a1b0605210c0b4a030e010f070b0901010016000c071010010b2302030a02050b220a010d020308040010180f02070022020b021206010e140e070f021706080a090a290819010308230b160001050e1b011203011808192209010b11080d060202180e060104030f020c0013110e0701120a0e00140f000b0c08080404020b0802010701121411240a0e0c060501151d03080a1b1c11020205060d070f000e000a0408050b00100d050f0830091a0203071203160b20010f101a1a0c0a000316051202010c0821022503150b020204001b0e050308100607001113191f113000110701081e000203010d2002041800250b060d0d10410b2c0800101005050b010111000205040f08031707000c070f0b1c060316141805073d020508160701050005050451040605051b07040302050d06160c1128060002000f010710041115050713100e060a0f031905120801031406000e01060400000728220712200b221314240b1d03030408080500130520050a18060d031213000702181508091304030b1d0909010b271303010514142c1f120b0b031003010e000e0206031a0229010400020f4e04100d14140e161006040600040607130c060206001d06002318042206120101070209114a0007070823012e0a14180602120905031404160c1602080806011f050522041513230501011b171818080400261d030e160901121204090d0505120a07060405000b1e131402091a0300140b1407032b040302190f100100112f2200071d03010f0f02092405010d080c000e000c0b0309051204162302020119070309080104020000011300053b050e0d18280629053712080e1207000a0812321f0700281709021612130e060a0f0c070f020b0001050609051310160b0007151002030001070a1003080a040f020009010603231e032b07000803030107060a0f06050d09190c0607070d02060c0a0610010c000437160109081707010d0f09111c0026110f02000904061b170f04012c1405012e0809081d03040408090a160f0109020e2b0a100b1d010f090b1a0c1d000d1a270b1601180e11062013330b021a041c000106080a0d040d050507001f0e0006170a04162000280601050e030a0404050b09050112050e230804031105000725010a08021f34011009081f07000e03080d013905110c050f0d0121002b0006071b05160d001008001f12070115080821150d0c0317042502000320000107092307030a19030005090022061a1906270102000d1f1501090b175a060e030f0543000418032c04130411090406090a151e140601251e000e0c1011170902040613060816131b0423032c01090a0b0f07070601031401031f16030901180901290f020a0c050c1d220404020c0208000007150901070408080e020401130605050404020b030109090d060504000a01120902030107020614031f050b142000040206020d0f1f191d050e10191c090804060708050c01030004081514030f0a00060a03010b202735162807262d080d25040305020109010b03130900041a150804030206001400072b24151f06001c0c330b0100290300070009010f0204030c010012071506160006070a0113080b0509131f0206050700022f0213031b011a110e09060b0315020d0105021808030105090023044014021505041c05062705220a1c0005100a000d0506200615050800100a121306081f0012050508140612111d030e070116080601220904210c1d0403021206050001051e051704210212270e01071708150b09130a0302050a0002050605010402240f16092807001d0e010007000016030101170b0b0000041a060100180b0602020f001a210e020722040505252a13081103040f0313110304040126270f040c000d08140121150a170e0b060301021a05001e0400020b100d020508070901070f09160d190500241c0d06010211022d041f0b26041534291412050000341a141001250a140f19071c041800040d2b02172005010407060f0d180002180e110a0705020008010d190308011603070606040413190b0004040d0e05030d03100403000107120502050b180405050e0d15070209050a000a0b1a0831000004020c1c090d282100041b0004060301000c02062111040a070f230219070a000217010014350201040c1302150a03030100020a010d2c0f0e010c07131805020901080908130004050008050403110c0c08060307080302010102030b010700011d0c0e070701030805090101050228060607031202150708230e141509042a00010f0f0100080b0307080918260c0a01091713060f1708000801181403470113092208180101030109001c161b0b12090103060e0014020d0308110f0a0f0d11020201060d020c02040003100f00080d1b05080e100c090506080709040e0c0b0806033a050004000c08060017060f0408060d0c090106110416090111060b0303160c0f07003d081803010c040a17000522001a4e081a030004050901180902050e0506000812271a0f01052706080c001302110b12030221023501030a140c0216010b09140b10090400241716101311020b04093d020305000401000f1d04010d0b3c10070a1c140507161805090b011c040105090d1509280b00130a061c0b0f0d07010d000b070c0910080234000d0502020a06091a11120501102e050001010a13000201040308260814001201230b1712041a050819090c2b1e1202060413090b0b13040b1a000500001d02090a10182806020707001d090b0400150802092309010a0c0c0a0a0714000c28120607321b1704000d17330821191605021a0d041909050a070c050608100f1b0109000700070e090916070916390c07010101020007192501120b040a0c4405000709000808440207060508060801000411021309070a00061d150c070f120204010700091a000005000c0b0318081233110003050f020d0d011c050f0a1000020005040c09071105020109440603051b0025030b01031805062619100602093613030104030b2507031d061419190905021713040c1f000f0824191d030b01006304020c4612000d090f13310a110c0c0a1204010c23020003130300110d06191709160900010c11010c001d111a0b000305020811060002091a04570423000507151c0d1b0c0a031202050e0a22010d000e041b0f02050507000a130c14290c2204170502161e012d1d0512060a1120351e2101000008001305020008101214030c1903030a05020103070b1a0508130711031d010d010502270b010a0a2700011b0d050012080303080f0205010010080b07070011081417161301060602040c0e0606280d2123051e2307010b080804150402300e070615170800112d07232006260318140b0508000c010b000b010a020e150a3a0405150c040400010820050916010509110601111505100018020309080709050206190d040b0203040a1007181b0a09070203091c0a1b0d08150815000e0c03160425070b0904040d110b0205010a080506010301020005101300040200141628380202011803140c09081600010e06080d070702060509030e0b170a0a0c1403120421011f020802270008001a1001160a1e0c081319041a03041b0322080e013701020c030e010710030501031311021a0a040d1a06001419030708020a0021080b0804000d07261e101025040c20070d2e1d2a110b13091d020c0e0001160509020606040e300d1006070c020b011e0a06050509090405060d001b10142308040a260600100704140c0f010c3a0415031304030200110d042b1106030206060b140308060c08091d0109030a020004033010052c130a03050b12110a000224001a0d0008171e0a01090503261a090f0717110e1009010c0e0e0607080817070010130f0c0216090e0615021e1305030917220d1a1b090a010f010e0802480108020b170d04051d0c5003220a0b2c1f040408050204071e01241401030904050b05070d050203140012010302040303010c0508070f100303012409040f0202040d2820000e160f0700020500211c110014090c0b08240d031302123210270013030202190d0a0503010d0705022307090602380307011e050315020d012908150a000f07140e1f000d070002200a060e060510000a1d090205041e05151b07280004000c0b090c0a11020509070d0614010d04020002088e100a0e1b0207070e0227010301012000071b06071a0b4a100922052c0a1f001f0b060e0a074d051801331c0711002c0f0c380f121028010200060101010b060602120913320b050906050c09070f0d1c150922421b022a0c37120304150201030c2c052608060102360c1915000b030504012a0d0832170d090b020c04003102031b08060d01141e05160a250b060d060102020025060f191102020d0a0a020914010d020f09081003080e06040d062000020206120103060e3f09040612190a01110511070015010f05470015070014050104220314010c032e2029050401190b090e000f02060b070343050809020600080808070f120733061700090d4203072a1f042309040113042015232a011c091b230412053e0c0b0401100e00050003220b0501190407080202070008030501180f01000b040a0708020516003d0818180706010500002503040a240f02251802030c04040d010f050a090a130906071001040005010300050802072a0f01000e011506170502140a0c0118001316002202061a10131f0202162a0019000b081207050620040403220006100d04070914021503041208051e0a13000b08061005051211071508091222070c130f0b02160a010b060203040503030a000608060005223001080b08302513121511060108172925030a05080c0500030229000515002e0509040707140315140910010612040a0402211129060102050502040008050b110006051405170106051a060b0c030e080c10060316000313010f0414090b03000505110803190d03110219130e1a020a0d0402050c041028012400010c1b080f09071201130c02050c0d10080b0b271c0b060811000707000b02160f0500021410091715031d000f07030b0a06010202020d0f0d041424011c00140f110b04030d1a08010a040421020d1304430002130106160309020a01131109260600040200230a071906021c090d020e02220c000403060b0700170f240115000d12020a04121600060d00090702141d04100d1803040304020f091f04040b02031400031608170b101307090e02100a0203081a07360702240b042708020f0a19031d080b2b000707091d0a150a1c000508001f0e12021c0d0a1c0b0305030c0100150a0604171100020400131500130a060a020f0101060803141921070503060501010200030807070d00050100072602020b03131a020b010d000a00032803070b0c0e0206060b08050203041600001906130803050104090b121705000c1a0e02071300111d30011f0a02180e02150f0106021f16120700080e01070506000400160b061e070d060a09050718041003061107090100211913012e02030a01010b180826030402000b0a0304280b000b0319312309010001250911110f070b0f060b0c180411000530040106020b0c160708030a10210d06000200031d050e0d280004110c0209001d08080b0009040606080303190211080a0602470b01060a1d0c00141500051b2f0a000d0517111a0f03011d0c0213072f061701301e0802230a1b210d0814010a030b0303040f030a0009110a0d020306011c06070506071206050e0b020c0a01001808012a1418000d1f0302050b021b041700050a01033502050a1e1c04030c05190307000902010d0b001707210104000f0227100403330a0a000e02060a0012280509051306081508071c1322031a081f0608120001031b010f181c000401242a22014b011209072d0a04051a0b0304140e17161e001402290a0d0c05000f0a0f060714144c101e0d0224071c300d060b0e0d040402030519060b1b0e200700010e33040c0a0e111407180d1303031000030405090d01060809080700070e0808110110070c0c050400080b4402040a1006031303041400030e090102050b04060034051e0d131004081a04030d0203300d00010d0e05230c06110500071f1308110f140d2b260b0804120f101515010109050e030215001c0b0304000a04032319040404021b0a000702061d015103080b00021e030d0917130a01072c0b1609000803060b192805060904013001050f081b010e051507000104020f11031f0a1514142104110009100043010503080100010600020a09170306010d091d08030a031305021804010614050823000f1c080502010c0800050b15000a0b021f0918020202011001172a0e070003100f052c0004110c06050401044706021e04110c0c1d240c070b0c1c01012c030011160004050501060a10081102040001020b05011b050e090d040002141a08000705170b01130d130e03010304010f181000032b021107250607060e0e070422020b0203030d0c080207000a140304060107150e0d011c0117060206000a03050a060114020f0700031a0b200a03060b0009070f0307031e0b010a0e0020350627140900100418010f091001040209090d1315131a2102010a0a0c000b060a082c05021e1601051108010405020e1128070b0309110a041c0009012112260e0c1a072107110304130c080003131e100b09000e331602091b1c1300140c0510180a01051b0801070a0c1414090d01240001010f131802161306100e0304250010020b0e210901110e0d000102000907061626030f08090422110f010c18050802170f062309090509210d05062b1f090503091401120521000504031a0c031f03101100021c040601140901121804050b070100010e11071b0701020e3703010509020a00060d1a2d010304070f00020900130305010a041a03330a180702000307060f0b2915040104050c090501011708030203031621060b0d0d0715050a01032606081a16250e0006141513040c022303041a0508101f040d00080500060e000917241e130e0b1001100a021b0a07191d080b0806101f06000a04240106301c30060202290d09300b0e08040d130e200641040d02060f07010610060f040000222f0e05060a10060811070d1102090403040205210d010729030e0203090202180d090001260f0a0a280208080506030a050013000a02051e1721041d0023200c060509000b030d11110b0801060806080e040102120e0b0d010705060103010e0824010c0c2003030d0007080011130a1b0b120f0e030904000f081304051802040f180505150e1f04141a020d071001030835100f11080216010308090b0a090404050c043107160202051006260606010006040506011f030d0b14071e0c05020c0501010a090904090c101708110c09042000050313171205070a03020b2017191207000216060d0808002c06090218060707010403030203000b05090d1203012014074010130305110f1b0821090b06220b0e1e010c03010603133f070105051610120d1438310300051b1a1a04100a030304180c020b210d091007020e2f0a032609091106040405050a09420a0b000e1200050b081f00060a0c5d14010a02121d0b15060d1d0e160901050c060e0900131b0e010d04020c20070119011d08100d061c17060d03120115020e09250506150404180509170a001e0206050107070d030920030f0d020c05070013080b0127181606020d07070d08030e210405030f1401010103060400001a030313100405092c070a10101809081f00042009011301080b03021336010b030b0a1202020f020c010403120210160200050701090b031205090901050210000d0100091c191e08270e160d0405110b021803080b11072a0c010c0c0e06011c0b05040f06100f05010607040215022113041a000b00071a05110e0918020900040007380e121c01011c3b0202120d0a0c1419001b04000c13040401330f110f0007000b0103101403020204000d08020a00092202090b000302231d200715040309110106050c1d200304290c000400041a0c0314121301000011010f020306081900020e0c0110031406020a0d4801020301181b1a0c051100030b270e0d0a07110c000803090536020407070b030e13000307090302010607061e1601040805000103010a02021400070112061a2804520018052e1f0e000e07004f232c00070c010e4800050a000700120a0410050b0e02430611060007001617000902010a0b300010161e23150201130c3502030e00072f031510100a0408020703000a06060a16071f200828211b141408070401110f1211010c170e02010c132206150412071303120b062a0802001d00100203031f100402030c3501130e03050209190a00120b0d0c052f230700000212000e1b13230002020100140e0201031b07000c1019010514120206031d0006160f0113021b11150413090c0200030202060a03161a33081301030d051e040c00051b0608011208020b1f1b090503360413132e090922060f07000e10150102020510210d17120216000004021a2e01041f0c080a000620000f0d1001220200020101310b0c1a031802110204100708060f05070a1f081710060107050008030404020304281e160c0e0e06120102170a0c120705061307150e140e071301010912042b1b2505031900130b0023042d000103000201041c020601070a0b090b04070a0103020e0601010e0c050c1e11002d22000f05020b07060a05061510000d1a0206010f1f05092c1909370e1a00040007161e0c020101040c021303160b08363a0013160f0e050606170f0602151502080602010414080001040d0114063d01090211080406120109051c00070d32090a0d000112050e000f2802090410040a000e23060301030607010a2b0911111f0110021110120f37021d190913010600050106070314100306041b290b010f0a0600160303070308040d131a06080d221013091a0d00220d0e050a0303040308160a000124181019060a110519061001030b07010104080002041c0102210b0a00070b2131130111230c191e000800000e1e0c0d002c0204010b03061900190111080e040902050e0715031117051603070205090b0c0a1c241b011e130e0209040124080e0807160d102d003a0c0108050e1003000e2738110d0002000c1400031005050425070b09035b0609040c060b0d0f08060b140a071a02090b060c1f0c0016070f0e090304190a19050502300128060011030c0103020d0d0102000f0e0600080f0b0b000a0a09020707040d080802070702001d0501010b020c02130101170004031005000b07060a170200021c000214200801100b05140a13190b1203011015081d540504040402020a0d0910060e0e091017200802150c100b000215001303020101281c0800161b030a1b1813123910050308060d020903041c000a0800100100010e002900071112110a0a091106000d090701090b0b2d040e001e010101080205110a120a0302050001101b08080101042106020315170024050d1e140b15050a21040c2c010f0110180e19091c0d050f1c0013070c050a01100417050a13030a121501060307090005101008140f0d06010702140212000108120a0700020b0e1c0f010b0203110112080305020c000a02090a010a26030005070901030832002508140204090d101e081000011305180a01090d0b050e04000a2902101201010b021928010e05061106010203150b03150117000a0400100f1a05120611000c070f1011032325120c080c09110c2b0b090f010303100c09231801022f0e0707300709050b071f070c110804000d0203010c0a0403031901120d06110d1015010f1d021b070214020a0403050c02040c040b000805000128022a0e06010e0009011c0614001101120004020b100d0422061d051506020502020f001100000700010d03061601011312110e0c0f07240c0d0d21101d03041906072c000812010e0e020207000112031022000102272b01100a053905101c040308070c0905030507013f010200011904251211010f03161d2a1d0607080e0904160a071218050304170800070407010311040113080c000e130a0d0e081016090403090b0d10080205050d0a16051708010d0d090804001208080311071808091e0d06090b08051a07000200090d040c010602050a1210030b0400070e17054713011a120214190a1d0c060e01071100201101060803081d330104080005040308150b010f1c020203170a042b090017060c250505010306020e0b08041e0d06080b071c0b080b0a0606011b200e0a100205050103070402230b0300100e20050c03070b090a00150b000f04011b11080b0206010718001407011436120e130c110b15260d040d20142f0c0f041a0b010c060200000d0c180d082110040d0220020d031510060007060c08050810013c052015050300040b060100000e080804060d0a020305061602060007012516171d0a151201060c0b0918101a020a0a060709020d0f06010803010100070800081f03010e3904160402020b0112090505000a0f0111060f340c041103050a1306100b060204090e2602080a16021b0804000c07000e020c0c1318001f0300261b000522071303060b03030700081409010b0803100a0c0a141101100604030f140c0a040f0c0d0303140f020200060d18081a00070400060701180a080c0a0d04021124080125020527020407040812040343050f0e0804100b09121a030002050301010701000c020a06020b120101240e021d110d011a020f04040c14231205032e0a0c0c0404030d03030b00060712060b01010809080a0d04020f1b1003031f0b000d0106071d08100a100e030f01034504030332040a0500062e031f010b0f0e130f07080808060113090202090a0151292516030402060804040d0c0314060a0b03030b010404091e05010401060b010a0c0205080400061f091e1416000e05170d070020120e190c09130e0b110403010b080a010c1006000a18330103051715190202052506001c02170b09031405060401071a0e050406030714090403061408051107000a17050418000120090e0f150d1108170a03020e1a040d0108031e01030f190b15110d1b190003080033111a11131801011405160c06040c18020c21081d140207000412210b030d01060205062a0b0800040001140209021200100215051200200f031309070a0b0302000a07061a04030904001e0801100503030204070429150d040c0514090e1303173205080306140500020103041b030518090411021303070d2c030815030d060e17100f022002100100130c030a03030206210410310811001c060d110923010707130506010401041200020419051b080a04040a090c140a280e0003070618080200170113080602011e0002000e0b0a1014060e050100080005020d0a140014010c180103002c1c0c010233050401010214040c06041e03020609160c000d04130112140a0a0a07170b04040601151107010a040033160d041102020a0109041506010300160f0228000d08021d0706032615090400000412050d061e010e03020304071a0e220a1505000f04060f1118031a0713081400080c1c13170f01160001150301040d010f12020901204403160106070e0b0112042202171407030208020d0a150a0e03201019041400100110070e020804010502000a03040b03030e0303320c0c1306030d080b02070111001a0216091003020b0c000403030e2209051109350f001c060007030411092007160d010b0c01070a0712391d000c010c020d01001a0f03040a0108000007070f0803080709092905030a0a0601050f021803040e080b01041d0048100913010600020903010c03010d070506000434001603050e001b081b0901040a1317021907030a0808052803071514050901010603080004020200020700040905100a0707080905011b0a0b1108040007060f0e0706080e02081201100c030107300703110119040205112010060d170001070619001e0807000a0600070c1301031b191004020202140107010308071b1804030e0a0606080b1a0107000b0817040312020002080028040812040f010205020801000b0e05040a03010308042b150205080a071f0209060210180e05001410310d091a04160c05200204030d050f080d040f0217090e1c0407020511030a0a080610120c2200030500010b061811241e0b050b1315040705061c04210d020214090a070f0c0a03060b0b450401061018030d011526080001030401020f0e0909020f11140413010f02051b0002080e1a000425050c01151001030c1d040307080619030c161402070100081e000733002217000d1018320b02130a090a03020b13060a050808011c130e05080a090a1206110910131100020307100c0b131e04020b02071607070b06100a06070c1a020109050903010c0d1111021c0d0601050504040c080500022a15050805020100040e0b04040a02050608090d190200050f0d1d0e170424070502061021002206001a0f0a0706091301070b050504100a010e000d070c1412021a131832031407070416001104030901060e0a00060124051d010f05030b0b1203080b0004000f010b0c3206030511020415150100000e0d090202021906011a1b0602000a050f06010007101b0807040d0e0600021909020e110d01130421031f030c02020310000c14050008010a1308291128040a20061004060d020220300c0102090b090d0b02050806001f0300110a160817090701030d030c050f0c110f0e080f012300020804031709090d06010202001604030d0b0205031201230b050115051a050401070206030d000004000508060f01020f05000404020c011501112c050501011c

end PrimeStrip
end

/- Source module LiteHalfPair -/
section
namespace PrimeStrip

def turn (k : Nat) : Nat := Nat.mod (Nat.add (Nat.mul k 2147483648) 262144) 4782969

def onRow (k : Nat) : Bool := Nat.beq (k%8) 0 || Nat.beq (turn k / 524288) 0

def posRow (k : Nat) : Nat := bif Nat.beq (k%8) 0 then k/8-1 else 8192+turn k%7512

def oddOffset (r : Nat) : Nat := Nat.add 1 (Nat.shiftLeft (Nat.land 255 r) 1)

def pairAt (k : Nat) : Nat :=
  let n := Nat.shiftRight sparseData (Nat.shiftLeft (posRow k) 4)
  let t := Nat.mul k 33554432
  Nat.mul (Nat.sub t (oddOffset n)) (Nat.add t (oddOffset (Nat.shiftRight n 8)))

def leaf (k : Nat) : Nat := bif onRow k then pairAt k else 1

lemma odd_cap (r : ℕ) : oddOffset r ≤ 511 := by
  change 1+((255 &&& r) <<< 1) ≤ 511
  rw [Nat.shiftLeft_eq]
  have v : 255 &&& r ≤ 255 := Nat.and_le_left
  omega

lemma ifselect {b : Bool} {x : Nat} (h : b = true) : (bif b then x else 1) = x := by
  subst b
  rfl

lemma sparse_selected {k : ℕ} (elig : k%8=0 ∨ turn k<524288) : leaf k = pairAt k := by
  have h : onRow k = true := by
    unfold onRow
    rcases elig with v|v
    · rw [v] <;> rfl
    rw [Nat.div_eq_of_lt v]
    exact Bool.or_eq_true_iff.mpr (Or.inr rfl)
  exact ifselect (x:=pairAt k) h

theorem both_sides {k : ℕ} (cert : Nat.beq (Nat.gcd (block leaf 16 1) (divisors 16)) 1 = true) (lo : 1 ≤ k) (hi : k ≤ 2^16)
    (elig : k%8=0 ∨ turn k<524288) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p ≤ k*33554432 ∧ k*33554432 ≤ p+511 ∧
      k*33554432 ≤ q ∧ q ≤ k*33554432+511 := by
  let n := Nat.shiftRight sparseData (Nat.shiftLeft (posRow k) 4)
  let a := oddOffset n
  let b := oddOffset (Nat.shiftRight n 8)
  have ha : a ≤ 511 := odd_cap _
  have hb : b ≤ 511 := odd_cap _
  have d := hits_block (f:=leaf) (n:=16) lo (by omega)
  rw [sparse_selected elig] at d
  change (k*33554432-a)*(k*33554432+b) ∣ block leaf 16 1 at d
  have u : k*33554432-a ∣ block leaf 16 1 := (dvd_mul_right _ _).trans d
  have z : k*33554432+b ∣ block leaf 16 1 := (dvd_mul_left _ _).trans d
  have co : Nat.gcd (block leaf 16 1) (divisors 16) = 1 :=
    Nat.eq_of_beq_eq_true cert
  exact ⟨k*33554432-a,k*33554432+b,prime_in_product (by omega) (by omega) u co,
    prime_in_product (by omega) (by omega) z co,by omega,by omega,by omega,by omega⟩

theorem near8 (cert : Nat.beq (Nat.gcd (block leaf 16 1) (divisors 16)) 1 = true) {w h x : ℕ} (low : 8200 ≤ h) (upper : w < 2^44)
    (lo : w-h < x) (hi : x ≤ w) (dv : 2^31 ∣ x) :
    ∃ p : ℕ, Nat.Prime p ∧ w-h < 8*p ∧ 8*p ≤ w := by
  obtain ⟨j,rfl⟩ := dv
  obtain ⟨p,q,pp,pq,a,b,c,d⟩ := both_sides cert (k:=8*j) (by omega) (by omega)
    (Or.inl (by omega))
  by_cases v : 8*q ≤ w
  · exact ⟨q,pq,by omega,v⟩
  exact ⟨p,pp,by omega,by omega⟩

theorem near64 (cert : Nat.beq (Nat.gcd (block leaf 16 1) (divisors 16)) 1 = true) {w h x y : ℕ} (low : 65536 ≤ h) (cap : h ≤ 262144)
    (upper : w < 2^47) (lo : w-h < x) (hi : x ≤ w) (dv : 2^31 ∣ x)
    (yl : w-h < y) (yu : y ≤ w) (dy : 3^14 ∣ y) :
    ∃ p : ℕ, Nat.Prime p ∧ w-h < 64*p ∧ 64*p ≤ w := by
  obtain ⟨j,rfl⟩ := dv
  have shift : turn j < 524288 := by
    let a := j*2147483648+262144-y
    have ht : a < 524288 := by unfold a; omega
    have ht' : a < 4782969 := by omega
    have eq : j*2147483648+262144 = a+y := by unfold a; omega
    have hy : y%4782969 = 0 := Nat.mod_eq_zero_of_dvd dy
    change (j*2147483648+262144)%4782969 < 524288
    rw [eq,Nat.add_mod,hy,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt ht']
    exact ht
  obtain ⟨p,q,pp,pq,a,b,c,d⟩ := both_sides cert (k:=j) (by omega) (by omega) (Or.inr shift)
  by_cases v : 64*q ≤ w
  · exact ⟨q,pq,by omega,v⟩
  exact ⟨p,pp,by omega,by omega⟩

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
lemma checked_pairs : Nat.beq (Nat.gcd (block leaf 16 1) (divisors 16)) 1 = true := by
  decide +kernel

end PrimeStrip
end

/- Source module TickBase -/
section
namespace KaneFinite

def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec f fun q prev i => Nat.mul (prev i) (prev (Nat.add i (Nat.shiftLeft 1 q)))

lemma tree_dvd {f : ℕ → ℕ} {n i j : ℕ} (lo : i ≤ j) (hi : j < i+2^n) :
    f j ∣ tree f n i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    rw [show j=i by omega]
    exact dvd_refl _
  | succ n ih =>
    change f j ∣ tree f n i * tree f n (i+(1 <<< n))
    rw [Nat.shiftLeft_eq,one_mul]
    rw [pow_succ] at hi
    by_cases h : j < i+2^n
    · exact dvd_mul_of_dvd_left (ih lo h) _
    exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

lemma all_true {f : ℕ → Bool} {n i : ℕ}
    (a : (tree (fun i => (f i).toNat) n 0).beq 1 = true) (hi : i < 2^n) :
    f i = true := by
  have e := Nat.eq_of_beq_eq_true a
  have d : (f i).toNat ∣ 1 := e ▸
    (tree_dvd (f:=fun j => (f j).toNat) (n:=n) (Nat.zero_le i) (by simpa using hi))
  cases h : f i <;> simp_all

lemma prime {x m : ℕ} (one : 1 < x) (hi : x ≤ (2^m)^2)
    (cop : Nat.gcd x (tree Nat.succ m 0) = 1) : Nat.Prime x := by
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega : 0 < x) bad
  have bound : x.minFac ≤ 2^m := by
    by_contra! huge
    exact (Nat.pow_lt_pow_left huge (by decide : 2 ≠ 0)).not_ge (sq.trans hi)
  have pp := Nat.minFac_prime (by omega : x ≠ 1)
  have pos := pp.pos
  have d : x.minFac ∣ tree Nat.succ m 0 := by
    have v := tree_dvd (f:=Nat.succ) (n:=m) (Nat.zero_le (x.minFac-1)) (by omega)
    simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] using v
  have r := Nat.dvd_gcd (Nat.minFac_dvd x) d
  rw [cop] at r
  exact pp.ne_one (Nat.eq_one_of_dvd_one r)

def scan (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 100000000) fun _ prev t =>
    let x := Nat.land t 255
    bif Nat.beq (Nat.gcd (f x) m) 1 then x else prev (Nat.shiftRight t 8)

lemma scan_ok {f : ℕ → ℕ} {m n t : ℕ}
    (h : scan f m n t < 100000000) : Nat.gcd (f (scan f m n t)) m = 1 := by
  induction n generalizing t with
  | zero =>
    change 100000000 < 100000000 at h
    omega
  | succ n ih =>
    let v := Nat.land t 255
    let g := Nat.beq (Nat.gcd (f v) m) 1
    have e : scan f m (n+1) t =
        (bif g then v else scan f m n (Nat.shiftRight t 8)) := rfl
    rw [e] at h ⊢
    cases b : g with
    | false => rw [b] at h; exact ih h
    | true => exact Nat.eq_of_beq_eq_true b

end KaneFinite
end

/- Source module TickWindow -/
section
namespace KaneFinite

def tick (s d i : ℕ) := Nat.mul s (Nat.add d i)

def pass (m L t x : ℕ) : Bool :=
  Nat.ble (Nat.add (scan (Nat.sub x) m 48 t) (scan (Nat.add x) m 48 t)) L

def board (n m s d L t : ℕ) : Bool :=
  Nat.beq (tree (fun i => (pass (tree Nat.succ m 0) L t (tick s d i)).toNat) n 0) 1

def Windows (A B L : ℕ) : Prop :=
  ∀ w : ℕ, A ≤ w → w < B → ∃ p : ℕ, w-L < p ∧ p ≤ w ∧ Nat.Prime p

lemma covering {n m s d L t : ℕ}
    (sp : 0 < s) (sl : s ≤ L) (sL : L < 100000000)
    (lo : L+1 < s*d) (hi : s*(d+2^n)+L ≤ (2^m)^2)
    (cert : board n m s d L t = true) :
    Windows (s*d) (s*(d+2^n)) L := by
  intro w l h
  have p : d ≤ w/s := (Nat.le_div_iff_mul_le sp).mpr (by rwa [Nat.mul_comm])
  have q : w/s < d+2^n := (Nat.div_lt_iff_lt_mul sp).mpr (by rwa [Nat.mul_comm])
  have u := all_true (f:=fun i => pass (tree Nat.succ m 0) L t (tick s d i))
    (n:=n) (i:=w/s-d) cert (by omega)
  have at_tick : tick s d (w/s-d) = s*(w/s) := congrArg (s*·) (by omega : d+(w/s-d) = w/s)
  rw [at_tick] at u
  let x := s*(w/s)
  have hx : x ≤ w := Nat.mul_div_le _ _
  have xl : w < x+s := by
    have a := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self (w/s))
    rw [Nat.succ_mul, Nat.mul_comm (w/s)] at a
    exact a
  have large : L+1 < x := lo.trans_le (Nat.mul_le_mul_left _ p)
  let a := scan (Nat.sub x) (tree Nat.succ m 0) 48 t
  let b := scan (Nat.add x) (tree Nat.succ m 0) 48 t
  have good : a+b ≤ L := Nat.le_of_ble_eq_true u
  by_cases r : x+b ≤ w
  · refine ⟨x+b,by omega,r,?_⟩
    exact prime (by omega) (by omega : x+b ≤ (2^m)^2)
      (scan_ok (by omega : b < 100000000))
  · refine ⟨x-a,by omega,by omega,?_⟩
    exact prime (by omega) (by omega : x-a ≤ (2^m)^2)
      (scan_ok (by omega : a < 100000000))

lemma Windows.chain {A B C D L : ℕ} (h : Windows A B L) (g : Windows C D L)
    (join : C ≤ B) : Windows A D L := by
  intro w l r
  by_cases v : w < B
  · exact h w l v
  exact g w (by omega) r

end KaneFinite
end

/- Source module PrimeBands -/
section
namespace KaneFinite

lemma entry_dvd {c H x : ℕ} (lo : c-H < x) (hi : x ≤ c) : x ∣ c.descFactorial H := by
  induction H with
  | zero => omega
  | succ H ih =>
    rw [Nat.descFactorial_succ]
    by_cases y : c-H < x
    · exact dvd_mul_of_dvd_right (ih y) _
    have e : c-H=x := by omega
    rw [e]
    exact dvd_mul_right _ _

lemma dvd_entry {c H p : ℕ} (hc : H ≤ c) (pp : Nat.Prime p)
    (d : p ∣ c.descFactorial H) : ∃ x : ℕ, c-H < x ∧ x ≤ c ∧ p ∣ x := by
  induction H with
  | zero =>
    rw [Nat.descFactorial_zero] at d
    exact (pp.ne_one (Nat.eq_one_of_dvd_one d)).elim
  | succ H ih =>
    rw [Nat.descFactorial_succ] at d
    rcases pp.dvd_mul.mp d with d|d
    · exact ⟨c-H,by omega,by omega,d⟩
    obtain ⟨x,lo,hi,d⟩ := ih (by omega) d
    exact ⟨x,by omega,hi,d⟩

lemma paired_entry {c H w h p k : ℕ} (hc : H ≤ c) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h) (pp : Nat.Prime p)
    (lo : w-h < k*p) (hi : k*p ≤ w) :
    ∃ r : ℕ, 0 < r ∧ r < k ∧ c-H < r*p ∧ r*p ≤ c := by
  have d : p ∣ w.descFactorial h := (dvd_mul_left _ k).trans (entry_dvd lo hi)
  rw [← eq] at d
  obtain ⟨x,l,u,r,e⟩ := dvd_entry hc pp d
  rw [e,Nat.mul_comm] at l u
  have rp : 0 < r := Nat.pos_of_mul_pos_right (by omega : 0 < r*p)
  have rk : r < k := Nat.lt_of_mul_lt_mul_right (by omega : r*p < k*p)
  exact ⟨r,rp,rk,l,u⟩

lemma no_large_prime {c H w h p k : ℕ} (hc : H ≤ c) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h) (pp : Nat.Prime p)
    (lo : w-h < k*p) (hi : k*p ≤ w) : p < w-(c-H) := by
  obtain ⟨r,_,rk,l,_⟩ := paired_entry hc sep eq pp lo hi
  have a := Nat.mul_le_mul_right p (show r+1 ≤ k from rk)
  rw [Nat.succ_mul] at a
  omega

lemma no_adjacent {c H w h p q k : ℕ} (hc : H ≤ c) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h) (pp : Nat.Prime p) (pq : Nat.Prime q)
    (lo : w-h < k*p) (hi : k*p ≤ w) (lo' : w-h < (k+1)*q) (hi' : (k+1)*q ≤ w)
    (hk : k*(H+h)+h ≤ q) : False := by
  obtain ⟨r,rp,rk,rl,ru⟩ := paired_entry hc sep eq pp lo hi
  obtain ⟨s,sp,_,sl,su⟩ := paired_entry hc sep eq pq lo' hi'
  have gap : q+(H+h) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [Nat.succ_mul] at hi'
    rw [Nat.mul_add]
    omega
  have ppq : q ≤ p := by omega
  rcases le_or_gt s r with sr|rs
  · have a := Nat.mul_le_mul_right p sr
    have b := Nat.mul_le_mul_right s gap.le
    rw [Nat.add_mul, Nat.mul_comm q s,Nat.mul_comm p s] at b
    have c0 : H+h ≤ (H+h)*s := Nat.le_mul_of_pos_right _ sp
    omega
  have a := Nat.mul_le_mul_right q (show r+1 ≤ s from rs)
  rw [Nat.succ_mul] at a lo'
  have b := Nat.mul_le_mul_right (p-q) (show r+1 ≤ k from rk)
  rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_sub] at b
  have rq := Nat.mul_le_mul_left r ppq
  have kq := Nat.mul_le_mul_left k ppq
  omega

end KaneFinite
end

/- Source module PrimeReduce -/
section
namespace KaneFinite

lemma scaled_up {A B L w h k : ℕ} (win : Windows A B L)
    (kp : 0 < k) (fit : k*L ≤ h) (lo : A ≤ w/k) (hi : w/k < B) :
    ∃ p : ℕ, w-h < k*p ∧ k*p ≤ w ∧ Nat.Prime p ∧ w/k < p+L := by
  obtain ⟨p,a,b,u⟩ := win _ lo hi
  have g : w/k < p+L := by omega
  have y := (Nat.div_lt_iff_lt_mul kp).mp g
  rw [Nat.mul_comm,Nat.mul_add] at y
  refine ⟨p,?_,?_,u,g⟩
  · have kp' := Nat.mul_pos kp (show 0 < p by omega)
    omega
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le kp).mp b

lemma scaled_down {A B L w h k : ℕ} (hw : h ≤ w) (win : Windows A B L)
    (kp : 0 < k) (fit : k*L ≤ h) (lo : A ≤ (w-h)/k+L) (hi : (w-h)/k+L < B) :
    ∃ p : ℕ, w-h < k*p ∧ k*p ≤ w ∧ Nat.Prime p ∧ (w-h)/k < p := by
  obtain ⟨p,a,b,u⟩ := win _ lo hi
  rw [Nat.add_sub_cancel] at a
  have e := Nat.mul_le_mul_left k b
  rw [Nat.mul_add] at e
  refine ⟨p,?_,?_,u,a⟩
  · rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul kp).mp a
  · have z := Nat.mul_div_le (w-h) k
    omega

lemma single_band {c H w h U T m M L : ℕ} (hc : H ≤ c) (hw : h ≤ w)
    (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (win : Windows (U+L) (U+T+L) L) (up : 0 < U)
    (lo : m*U ≤ w-h) (hi : w-h < (M+1)*U)
    (mp : 0 < m) (ut : U ≤ m*T) (fit : M*L ≤ h)
    (gap : w-(c-H) ≤ U) : False := by
  let k := (w-h)/U
  have mk : m ≤ k := (Nat.le_div_iff_mul_le up).mpr lo
  have km : k ≤ M := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul up).mpr hi)
  have kp := mp.trans_le mk
  have a : U ≤ (w-h)/k :=
    (Nat.le_div_iff_mul_le kp).mpr (Nat.mul_div_le _ _)
  have b : (w-h)/k < U+T := by
    have u := (Nat.div_lt_iff_lt_mul up).mp (show (w-h)/U < k+1 from Nat.lt_succ_self _)
    rw [Nat.succ_mul,Nat.mul_comm k U] at u
    apply (Nat.div_lt_iff_lt_mul kp).mpr
    rw [Nat.add_mul, Nat.mul_comm T k]
    have v := Nat.mul_le_mul_right T mk
    omega
  obtain ⟨p,l,r,e,ap⟩ := scaled_down (w:=w) (h:=h) hw win kp
    ((Nat.mul_le_mul_right L km).trans fit) (by omega) (by omega)
  have z := no_large_prime hc sep eq e l r
  omega

theorem adjacent_band {c H w h U T m M L : ℕ} (hc : H ≤ c) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h)
    (win : Windows (U-T) (U+T) L) (up : 0 < U)
    (lo : m*U ≤ w) (hi : w < (M+1)*U)
    (mp : 0 < m) (ut : U ≤ m*T) (fit : (M+1)*L ≤ h)
    (gap : M*(H+h)+h+T+L ≤ U) : False := by
  let k := w/U
  have mk : m ≤ k := (Nat.le_div_iff_mul_le up).mpr lo
  have km : k ≤ M := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul up).mpr hi)
  have kp := mp.trans_le mk
  have a : U ≤ w/k := (Nat.le_div_iff_mul_le kp).mpr (Nat.mul_div_le _ _)
  have kt := ut.trans (Nat.mul_le_mul_right T mk)
  have b : w/k < U+T := by
    have u := (Nat.div_lt_iff_lt_mul up).mp (show w/U < k+1 from Nat.lt_succ_self _)
    rw [Nat.succ_mul,Nat.mul_comm k U] at u
    apply (Nat.div_lt_iff_lt_mul kp).mpr
    rw [Nat.add_mul,Nat.mul_comm T k]
    omega
  have r : U-T ≤ w/(k+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.sub_mul,Nat.mul_succ,Nat.mul_succ,Nat.mul_comm T k]
    have z : U*k ≤ w := Nat.mul_div_le _ _
    omega
  have s : w/(k+1) ≤ w/k := Nat.div_le_div_left (show k ≤ k+1 by omega) kp
  have f := (Nat.mul_le_mul_right L (show k+1 ≤ M+1 by omega)).trans fit
  have g := Nat.mul_le_mul_right L (show k ≤ k+1 by omega)
  obtain ⟨p,l,u,e,_⟩ := scaled_up (w:=w) win kp (g.trans f) (by omega) b
  obtain ⟨q,l',u',e',z⟩ := scaled_up (w:=w) win (show 0 < k+1 by omega) f r (s.trans_lt b)
  have v := Nat.mul_le_mul_right (H+h) km
  exact no_adjacent hc sep eq e e' l u l' u' (by omega)

end KaneFinite
end

/- Source module PrimeAdvance -/
section
namespace KaneFinite

lemma lag_from_low {c H w h B W K : ℕ} (hw : h ≤ w) (hs : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) (hi : w < B)
    (pow : B ≤ 2^W) (nz : W ≠ 0) (ks : K+1 < 4096) (cert : W ≤ KaneRange.binary (K+1)) :
    H ≤ h+K := by
  have u := KaneRange.deficit hw hs eq (hi.trans_le pow) nz ks cert
  omega

lemma gap_from_lag {c H w h N B W K E U : ℕ} (hc : H ≤ c) (cp : 0 < c)
    (cw : c ≤ w) (hs : h ≤ H) (eq : c.descFactorial H = w.descFactorial h)
    (cap : H ≤ N) (low : E < H) (hi : w < B) (pow : B ≤ 2^W) (lag : H ≤ h+K)
    (ep : K ≤ E) (bound : 10*(E+1-K)*N + 7*K*W*B ≤ 10*(E+1-K)*U) :
    w-(c-H) ≤ U := by
  have ln : Real.log (c:ℝ) ≤ (W:ℝ)*(7/10) := by
    have le := Real.log_le_log (by positivity : (0:ℝ) < c)
      (show (c:ℝ) ≤ 2^W by exact_mod_cast (cw.trans (hi.le.trans pow)))
    rw [Real.log_pow] at le
    exact le.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg W))
  have sp := (KaneProjection.spacing_logs hc cp cw hs eq).2
  have b : (↑(E+1-K:ℕ):ℝ) * (w-c:ℝ) ≤ (K:ℝ)*(W*(7/10))*B := calc
    _ ≤ (h:ℝ) * (w-c:ℝ) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show E+1-K ≤ h by omega)) (sub_nonneg.mpr (by exact_mod_cast cw))
    _ ≤ _ := sp.trans (mul_le_mul
      (mul_le_mul (by rw [sub_le_iff_le_add]; exact_mod_cast (show H ≤ K+h by omega))
        ln (Real.log_nonneg (by exact_mod_cast cp)) (by positivity))
      (by exact_mod_cast hi.le) (by positivity) (by positivity))
  have g : 10*(↑(E+1-K:ℕ):ℝ)*N + 7*(K:ℝ)*W*B ≤ 10*(↑(E+1-K:ℕ):ℝ)*U :=
    by exact_mod_cast bound
  have gn : 0 < (↑(E+1-K:ℕ):ℝ) := by exact_mod_cast (show 0 < E+1-K by omega)
  have ans : (w:ℝ)+N ≤ (U:ℝ)+c := by
    apply le_of_mul_le_mul_left _ gn
    linarith only [b,g]
  have a : w+N ≤ U+c := by exact_mod_cast ans
  omega

theorem single_step {c H w h N A B W K E U T m M L : ℕ} (hc : H ≤ c) (cp : 0 < c)
    (hs : h ≤ H) (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (cap : H ≤ N) (low : E < H) (start : A ≤ w)
    (win : Windows (U+L) (U+T+L) L)
    (pow : B ≤ 2^W) (nz : W ≠ 0) (ks : K+1 < 4096) (cert : W ≤ KaneRange.binary (K+1))
    (ep : K ≤ E) (bound : 10*(E+1-K)*N + 7*K*W*B ≤ 10*(E+1-K)*U)
    (up : 0 < U) (lo : m*U+N ≤ A) (hi : B ≤ (M+1)*U) (mp : 0 < m)
    (ut : U ≤ m*T) (fit : M*L ≤ E+1-K) : B ≤ w := by
  by_contra! bad
  have hw : h ≤ w := by omega
  have lag := lag_from_low hw hs eq bad pow nz ks cert
  have gap := gap_from_lag hc cp (by omega) hs eq cap low bad pow lag ep bound
  exact single_band (M:=M) hc hw sep eq win up (by omega) (by omega) mp ut (by omega) gap

theorem adjacent_step {c H w h N A B W K E U T m M L : ℕ} (hc : H ≤ c)
    (hs : h ≤ H) (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (cap : H ≤ N) (low : E < H) (start : A ≤ w)
    (win : Windows (U-T) (U+T) L)
    (pow : B ≤ 2^W) (nz : W ≠ 0) (ks : K+1 < 4096) (cert : W ≤ KaneRange.binary (K+1))
    (up : 0 < U) (lo : m*U ≤ A) (hi : B ≤ (M+1)*U) (mp : 0 < m)
    (ut : U ≤ m*T) (fit : (M+1)*L ≤ E+1-K)
    (bound : M*(N+N)+N+T+L ≤ U) : B ≤ w := by
  by_contra! bad
  have hw : h ≤ w := by omega
  have lag := lag_from_low hw hs eq bad pow nz ks cert
  have width := Nat.mul_le_mul_left M (show H+h ≤ N+N by omega)
  exact adjacent_band (M:=M) hc sep eq win up (by omega) (by omega) mp ut (by omega) (by omega)

theorem direct_step {c H w h A B W K E L : ℕ} (hc : H ≤ c)
    (hs : h ≤ H) (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (low : E < H) (start : A ≤ w) (win : Windows A B L)
    (pow : B ≤ 2^W) (nz : W ≠ 0) (ks : K+1 < 4096) (cert : W ≤ KaneRange.binary (K+1))
    (fit : L ≤ E+1-K) : B ≤ w := by
  by_contra! bad
  have hw : h ≤ w := by omega
  have lag := lag_from_low hw hs eq bad pow nz ks cert
  obtain ⟨p,lo,hi,pp⟩ := win w start bad
  exact KaneRange.prime_free hc hw sep eq p (by omega) hi pp

theorem push_step {a c w H h E F C B K t m : ℕ} (span : H = c-a)
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (cp : 0 < c) (ph : 0 < h) (fit : w^h ≤ c^H)
    (lag : H ≤ h+K) (low : E < H) (high : B ≤ w)
    (small : 2^m ≤ C-F) (enough : 100*F^3 < 4*(C-F)*m*69)
    (part : (t+1)*K ≤ E+1) (win : C^(t+1) ≤ B^t) : F < H := by
  by_contra! bad
  have cc := KaneRange.endpoint bad span cube small enough
  have gap := Nat.mul_le_mul_left (t+1) lag
  have u : t*H ≤ (t+1)*h := by
    rw [Nat.mul_add, Nat.succ_mul] at gap
    omega
  exact high.not_gt (KaneRange.improve fit cp ph cc (Nat.succ_pos t) u win)

end KaneFinite
end

/- Source module FastAdvance -/
section
namespace KaneFinite

/-- A window over a first interval extends over a second one with a larger gap.
The left endpoints of the tested prime intervals are kept fixed. -/
lemma fast_widen {U T V L R : ℕ}
    (left : Windows (U+L) (U+T+L) L) (h : L ≤ R)
    (right : Windows (U+T+R) (U+V+R) R) : Windows (U+R) (U+V+R) R := by
  intro z l u
  by_cases early : z < U+T+R
  · obtain ⟨p,a,b,c⟩ := left (z-R+L) (by omega) (by omega)
    exact ⟨p,by omega,by omega,c⟩
  exact right _ (by omega) u

/-- Two distinct denominators reach the same bank from the same side. -/
lemma fast_pair_window {w h k j U T L : ℕ}
    (hw : h ≤ w) (win : Windows (U+L) (U+T+L) L)
    (kp : 0 < k) (fit : (k+j)*L ≤ h)
    (lo : (k+j)*U ≤ w-h) (hi : w-h < (k+j+1)*U)
    (room : (j+1)*U ≤ k*T) :
    ∃ p q : ℕ, w-h < k*p ∧ k*p ≤ w ∧ Nat.Prime p ∧ U < p ∧ p < U+T+L ∧
      w-h < (k+j)*q ∧ (k+j)*q ≤ w ∧ Nat.Prime q ∧ U < q ∧ q < U+T+L := by
  have jk : 0 < k+j := by omega
  have a : U ≤ (w-h)/(k+j) := (Nat.le_div_iff_mul_le jk).mpr (by rwa [Nat.mul_comm])
  have b : (w-h)/(k+j) ≤ (w-h)/k := Nat.div_le_div_left (by omega) kp
  have c : (w-h)/k < U+T := by
    apply (Nat.div_lt_iff_lt_mul kp).mpr
    rw [Nat.add_assoc, Nat.add_mul] at hi
    rw [Nat.add_mul, Nat.mul_comm U, Nat.mul_comm T]
    omega
  have f := (Nat.mul_le_mul_right L (show k ≤ k+j by omega)).trans fit
  obtain ⟨p,l,r,d⟩ := win ((w-h)/k+L) (by omega) (by omega)
  obtain ⟨q,l',r',d'⟩ := win ((w-h)/(k+j)+L) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at l l'
  have lower : w-h < k*p := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul kp).mp l
  have lower' : w-h < (k+j)*q := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul jk).mp l'
  have y := Nat.mul_le_mul_left k r
  have z := Nat.mul_le_mul_left (k+j) r'
  rw [Nat.mul_add] at y z
  have x := Nat.mul_div_le (w-h) k
  have x' := Nat.mul_div_le (w-h) (k+j)
  exact ⟨p,q,lower,by omega,d,by omega,by omega,lower',by omega,d',by omega,by omega⟩

lemma fast_adjacent {c H w h U T m M L : ℕ} (hc : H ≤ c) (hw : h ≤ w)
    (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (win : Windows (U+L) (U+T+L) L) (up : 0 < U)
    (lo : m*U ≤ w-h) (hi : w-h < (M+1)*U)
    (mp : 1 < m) (ut : 2*U ≤ (m-1)*T) (fit : M*L ≤ h)
    (gap : M*(H+h)+h ≤ U) : False := by
  let k := (w-h)/U-1
  have mk : m ≤ (w-h)/U := (Nat.le_div_iff_mul_le up).mpr lo
  have km : (w-h)/U ≤ M := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul up).mpr hi)
  have jk : k+1 = (w-h)/U := by unfold k; omega
  have kl : (k+1)*U ≤ w-h := by rw [jk, Nat.mul_comm]; exact Nat.mul_div_le _ _
  have ku : w-h < (k+1+1)*U :=
    (Nat.div_lt_iff_lt_mul up).mp (by omega)
  have enough := ut.trans (Nat.mul_le_mul_right T (show m-1 ≤ k by omega))
  obtain ⟨p,q,pl,pu,pp,_,_,ql,qu,pq,qup,_⟩ :=
    fast_pair_window hw win (show 0 < k by omega)
      ((Nat.mul_le_mul_right L (show k+1 ≤ M by omega)).trans fit) kl ku enough
  have v := Nat.mul_le_mul_right (H+h) (show k ≤ M by omega)
  exact no_adjacent hc sep eq pp pq pl pu ql qu (by omega)

set_option maxHeartbeats 1100000 in
theorem fast_advance {a c w H h N K E A F B U T L m M W C f t : ℕ}
    (span : H = c-a) (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (hc : H ≤ c) (cp : 0 < c) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (cap : H ≤ N) (lag : H ≤ h+K) (prev : E < H ∧ A ≤ w)
    (win : Windows (U+L) (U+T+L) L)
    (check : B ≤ 2^W ∧ K ≤ E ∧ 0 < U ∧ m*U+N ≤ A ∧ B ≤ (M+1)*U ∧
      0 < m ∧ M*L ≤ E+1-K ∧
      ((10*(E+1-K)*N + 7*K*W*B ≤ 10*(E+1-K)*U ∧ U ≤ m*T) ∨
       (1 < m ∧ 2*U ≤ (m-1)*T ∧ M*(N+N)+N ≤ U)) ∧
      2^f ≤ C-F ∧ 100*F^3 < 4*(C-F)*f*69 ∧ (t+1)*K ≤ E+1 ∧ C^(t+1) ≤ B^t) :
    F < H ∧ B ≤ w := by
  obtain ⟨pow,ep,up,lo,hi,mp,fit,branch,small,enough,part,cert⟩ := check
  obtain ⟨low,start⟩ := prev
  have cw : c ≤ w := by omega
  have hw : h ≤ w := by omega
  have high : B ≤ w := by
    by_contra! bad
    rcases branch with ⟨bound,ut⟩ | ⟨mp',ut,far⟩
    · have gap := gap_from_lag hc cp cw hs eq cap low bad pow lag ep bound
      exact single_band (M:=M) hc hw sep eq win up (by omega) (by omega) mp ut (by omega) gap
    have width := Nat.mul_le_mul_left M (show H+h ≤ N+N by omega)
    exact fast_adjacent (M:=M) hc hw sep eq win up (by omega) (by omega) mp' ut (by omega) (by omega)
  have power := KaneRange.power hc cw hs eq
  exact ⟨push_step span cube cp ph power lag low high small enough part cert, high⟩

end KaneFinite
end

/- Source module FastRaise -/
section
namespace KaneFinite

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem after_16384_from {a c w H h : ℕ} (span : H = c-a)
    (low : 16384 < H) (cap : H ≤ 8500000) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h) (lag : H ≤ h+30) (start : 49043411741 ≤ w)
    (r0 : Windows 4850000509 5135294627 509)
    (r1 : Windows 5135294837 5196429291 719)
    (r2 : Windows 5196429711 5223078063 1139)
    (r3 : Windows 5223078273 5335001349 1349)
    (r4 : Windows 20414000509 20973288181 509)
    (r5 : Windows 20973288391 21170074794 719)
    (r6 : Windows 21170075424 21341910440 1349)
    (r7 : Windows 21341910650 21548112671 1559)
    (r8 : Windows 21548112881 21689876769 1769)
    (r9 : Windows 21689876979 21872144837 1979) : 65536 < H ∧ 2520994705244 ≤ w := by
  have hc : H ≤ c := by omega
  have cp : 0 < c := by omega
  have z : 16384 < H ∧ 49043411741 ≤ w := ⟨low,start⟩
  have w0 := r0
  have w1 := fast_widen (U:=4850000000) (T:=285294118) (V:=346428572)
    (L:=509) (R:=719) w0 (by decide) r1
  have w2 := fast_widen (U:=4850000000) (T:=346428572) (V:=373076924)
    (L:=719) (R:=1139) w1 (by decide) r2
  have w3 := fast_widen (U:=4850000000) (T:=373076924) (V:=485000000)
    (L:=1139) (R:=1349) w2 (by decide) r3
  have w4 := r4
  have w5 := fast_widen (U:=20414000000) (T:=559287672) (V:=756074075)
    (L:=509) (R:=719) w4 (by decide) r5
  have w6 := fast_widen (U:=20414000000) (T:=756074075) (V:=927909091)
    (L:=719) (R:=1349) w5 (by decide) r6
  have w7 := fast_widen (U:=20414000000) (T:=927909091) (V:=1134111112)
    (L:=1349) (R:=1559) w6 (by decide) r7
  have w8 := fast_widen (U:=20414000000) (T:=1134111112) (V:=1275875000)
    (L:=1559) (R:=1769) w7 (by decide) r8
  have w9 := fast_widen (U:=20414000000) (T:=1275875000) (V:=1458142858)
    (L:=1769) (R:=1979) w8 (by decide) r9
  have z : 16712 < H ∧ 50548953992 ≤ w :=
    fast_advance (U:=4850000000) (T:=485000000) (L:=1349) (m:=10) (M:=10)
      (W:=36) (C:=48317928267) (f:=35) (t:=545)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 17047 < H ∧ 53607978632 ≤ w :=
    fast_advance (U:=4850000000) (T:=485000000) (L:=1349) (m:=10) (M:=11)
      (W:=36) (C:=51282229913) (f:=35) (t:=556)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 17388 < H ∧ 56846829627 ≤ w :=
    fast_advance (U:=4850000000) (T:=485000000) (L:=1349) (m:=11) (M:=11)
      (W:=36) (C:=54421675309) (f:=35) (t:=567)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 17736 < H ∧ 60284923645 ≤ w :=
    fast_advance (U:=4850000000) (T:=485000000) (L:=1349) (m:=11) (M:=12)
      (W:=36) (C:=57755061052) (f:=35) (t:=578)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 18091 < H ∧ 63928493414 ≤ w :=
    fast_advance (U:=4850000000) (T:=485000000) (L:=1349) (m:=12) (M:=13)
      (W:=36) (C:=61292978004) (f:=35) (t:=590)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 18453 < H ∧ 67793195929 ≤ w :=
    fast_advance (U:=4850000000) (T:=373076924) (L:=1139) (m:=13) (M:=13)
      (W:=36) (C:=65046501328) (f:=35) (t:=602)
      span cube hc cp ph hs sep eq cap lag z w2 (by decide +kernel)
  have z : 18823 < H ∧ 71569820870 ≤ w :=
    fast_advance (U:=4850000000) (T:=373076924) (L:=1139) (m:=13) (M:=14)
      (W:=37) (C:=68719495559) (f:=36) (t:=614)
      span cube hc cp ph hs sep eq cap lag z w2 (by decide +kernel)
  have z : 19200 < H ∧ 74135938439 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=14) (M:=15)
      (W:=37) (C:=71234801809) (f:=36) (t:=626)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 19584 < H ∧ 78617092158 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=15) (M:=16)
      (W:=37) (C:=75594940767) (f:=36) (t:=639)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 19976 < H ∧ 83380445616 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=16) (M:=17)
      (W:=37) (C:=80225810498) (f:=36) (t:=651)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 20376 < H ∧ 88431375281 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=17) (M:=18)
      (W:=37) (C:=85142288063) (f:=36) (t:=664)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 20784 < H ∧ 93785386984 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=18) (M:=19)
      (W:=37) (C:=90359936750) (f:=36) (t:=678)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 21200 < H ∧ 99469219388 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=19) (M:=20)
      (W:=37) (C:=95895029252) (f:=36) (t:=691)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 21624 < H ∧ 105489739468 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=20) (M:=21)
      (W:=37) (C:=101764571329) (f:=36) (t:=705)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 22057 < H ∧ 111885383288 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=21) (M:=23)
      (W:=37) (C:=108001014602) (f:=36) (t:=719)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 22499 < H ∧ 118671186888 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=23) (M:=24)
      (W:=37) (C:=114624683505) (f:=36) (t:=734)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 22949 < H ∧ 125857655244 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=24) (M:=25)
      (W:=37) (C:=121640948235) (f:=36) (t:=749)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 23408 < H ∧ 133482539587 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=25) (M:=27)
      (W:=37) (C:=129086677327) (f:=36) (t:=764)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 23877 < H ∧ 141587187729 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=27) (M:=29)
      (W:=38) (C:=137002272540) (f:=36) (t:=779)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 24355 < H ∧ 146115845274 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=29) (M:=30)
      (W:=38) (C:=141466520036) (f:=37) (t:=794)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 24843 < H ∧ 154988520894 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=30) (M:=31)
      (W:=38) (C:=150141718979) (f:=37) (t:=810)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 25340 < H ∧ 164382209253 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=31) (M:=33)
      (W:=38) (C:=159334233174) (f:=37) (t:=827)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 25847 < H ∧ 174356815830 ≤ w :=
    fast_advance (U:=4850000000) (T:=346428572) (L:=719) (m:=33) (M:=35)
      (W:=38) (C:=169090687035) (f:=37) (t:=843)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 26364 < H ∧ 184930746923 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=35) (M:=38)
      (W:=38) (C:=179441613875) (f:=37) (t:=860)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 26892 < H ∧ 196164455579 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=38) (M:=40)
      (W:=38) (C:=190440171079) (f:=37) (t:=877)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 27430 < H ∧ 208064790598 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=40) (M:=42)
      (W:=38) (C:=202100168510) (f:=37) (t:=895)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 27979 < H ∧ 220697275462 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=42) (M:=45)
      (W:=38) (C:=214479513239) (f:=37) (t:=913)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 28539 < H ∧ 234101628334 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=45) (M:=48)
      (W:=38) (C:=227617423318) (f:=37) (t:=931)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 29110 < H ∧ 248312158136 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=48) (M:=51)
      (W:=38) (C:=241554906030) (f:=37) (t:=950)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 29693 < H ∧ 263405791501 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=51) (M:=54)
      (W:=38) (C:=256360717860) (f:=37) (t:=969)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 30287 < H ∧ 279403315548 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=54) (M:=57)
      (W:=39) (C:=272055816127) (f:=37) (t:=988)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 30893 < H ∧ 288566323101 ≤ w :=
    fast_advance (U:=4850000000) (T:=285294118) (L:=509) (m:=57) (M:=59)
      (W:=39) (C:=281117331923) (f:=38) (t:=1008)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 31511 < H ∧ 306094888915 ≤ w :=
    fast_advance (U:=20414000000) (T:=1458142858) (L:=1979) (m:=14) (M:=14)
      (W:=39) (C:=298327936601) (f:=38) (t:=1028)
      span cube hc cp ph hs sep eq cap lag z w9 (by decide +kernel)
  have z : 32142 < H ∧ 324705301079 ≤ w :=
    fast_advance (U:=20414000000) (T:=1458142858) (L:=1979) (m:=14) (M:=15)
      (W:=39) (C:=316611040984) (f:=38) (t:=1049)
      span cube hc cp ph hs sep eq cap lag z w9 (by decide +kernel)
  have z : 32785 < H ∧ 344433354587 ≤ w :=
    fast_advance (U:=20414000000) (T:=1458142858) (L:=1979) (m:=15) (M:=16)
      (W:=39) (C:=335995087483) (f:=38) (t:=1070)
      span cube hc cp ph hs sep eq cap lag z w9 (by decide +kernel)
  have z : 33441 < H ∧ 365370696920 ≤ w :=
    fast_advance (U:=20414000000) (T:=1275875000) (L:=1769) (m:=16) (M:=17)
      (W:=39) (C:=356570269760) (f:=38) (t:=1091)
      span cube hc cp ph hs sep eq cap lag z w8 (by decide +kernel)
  have z : 34110 < H ∧ 387574318230 ≤ w :=
    fast_advance (U:=20414000000) (T:=1275875000) (L:=1769) (m:=17) (M:=18)
      (W:=39) (C:=378401211942) (f:=38) (t:=1113)
      span cube hc cp ph hs sep eq cap lag z w8 (by decide +kernel)
  have z : 34793 < H ∧ 411147437530 ≤ w :=
    fast_advance (U:=20414000000) (T:=1134111112) (L:=1559) (m:=18) (M:=20)
      (W:=39) (C:=401590092719) (f:=38) (t:=1136)
      span cube hc cp ph hs sep eq cap lag z w7 (by decide +kernel)
  have z : 35489 < H ∧ 436145570757 ≤ w :=
    fast_advance (U:=20414000000) (T:=1134111112) (L:=1559) (m:=20) (M:=21)
      (W:=39) (C:=426175661302) (f:=38) (t:=1158)
      span cube hc cp ph hs sep eq cap lag z w7 (by decide +kernel)
  have z : 36199 < H ∧ 462655594356 ≤ w :=
    fast_advance (U:=20414000000) (T:=1134111112) (L:=1559) (m:=21) (M:=22)
      (W:=39) (C:=452269265687) (f:=38) (t:=1182)
      span cube hc cp ph hs sep eq cap lag z w7 (by decide +kernel)
  have z : 36923 < H ∧ 490786079553 ≤ w :=
    fast_advance (U:=20414000000) (T:=927909091) (L:=1349) (m:=22) (M:=24)
      (W:=39) (C:=479952541333) (f:=38) (t:=1205)
      span cube hc cp ph hs sep eq cap lag z w6 (by decide +kernel)
  have z : 37662 < H ∧ 520646718343 ≤ w :=
    fast_advance (U:=20414000000) (T:=927909091) (L:=1349) (m:=24) (M:=25)
      (W:=39) (C:=509351383978) (f:=38) (t:=1229)
      span cube hc cp ph hs sep eq cap lag z w6 (by decide +kernel)
  have z : 38416 < H ∧ 552331885238 ≤ w :=
    fast_advance (U:=20414000000) (T:=927909091) (L:=1349) (m:=25) (M:=27)
      (W:=40) (C:=540559843673) (f:=38) (t:=1254)
      span cube hc cp ph hs sep eq cap lag z w6 (by decide +kernel)
  have z : 39185 < H ∧ 570914029704 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=27) (M:=27)
      (W:=40) (C:=558966646921) (f:=39) (t:=1279)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 39969 < H ∧ 605644523204 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=27) (M:=29)
      (W:=40) (C:=593193232929) (f:=39) (t:=1305)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 40769 < H ∧ 642512071847 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=29) (M:=31)
      (W:=40) (C:=629530123235) (f:=39) (t:=1331)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 41585 < H ∧ 681622618438 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=31) (M:=33)
      (W:=40) (C:=668092283100) (f:=39) (t:=1358)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 42417 < H ∧ 723107069941 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=33) (M:=35)
      (W:=40) (C:=708999917238) (f:=39) (t:=1385)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 43266 < H ∧ 767145371346 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=35) (M:=37)
      (W:=40) (C:=752430815703) (f:=39) (t:=1412)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 44132 < H ∧ 813854754018 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=37) (M:=39)
      (W:=40) (C:=798522510390) (f:=39) (t:=1441)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 45015 < H ∧ 863400806249 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=39) (M:=42)
      (W:=40) (C:=847418805498) (f:=39) (t:=1470)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 45916 < H ∧ 915994930484 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=42) (M:=44)
      (W:=40) (C:=899328744684) (f:=39) (t:=1499)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 46835 < H ∧ 971791107997 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=44) (M:=47)
      (W:=40) (C:=954416427669) (f:=39) (t:=1529)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 47772 < H ∧ 1030961542980 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=47) (M:=50)
      (W:=40) (C:=1012853427962) (f:=39) (t:=1560)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 48728 < H ∧ 1093765519773 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=50) (M:=53)
      (W:=40) (C:=1074885217108) (f:=39) (t:=1591)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 49703 < H ∧ 1131360267993 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=53) (M:=55)
      (W:=41) (C:=1112189407964) (f:=40) (t:=1623)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 50698 < H ∧ 1200321785080 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=55) (M:=58)
      (W:=41) (C:=1180329948057) (f:=40) (t:=1655)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 51712 < H ∧ 1273420669633 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=58) (M:=62)
      (W:=41) (C:=1252578488090) (f:=40) (t:=1688)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 52747 < H ∧ 1351028990334 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=62) (M:=66)
      (W:=41) (C:=1329303768660) (f:=40) (t:=1722)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 53802 < H ∧ 1433313110509 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=66) (M:=70)
      (W:=41) (C:=1410672511100) (f:=40) (t:=1757)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 54879 < H ∧ 1520700658056 ≤ w :=
    fast_advance (U:=20414000000) (T:=756074075) (L:=719) (m:=70) (M:=74)
      (W:=41) (C:=1497095516777) (f:=40) (t:=1792)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 55977 < H ∧ 1613371349982 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=74) (M:=79)
      (W:=41) (C:=1588765498548) (f:=40) (t:=1828)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 57097 < H ∧ 1711710408761 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=79) (M:=83)
      (W:=41) (C:=1686051405392) (f:=40) (t:=1864)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 58239 < H ∧ 1815995059089 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=83) (M:=88)
      (W:=41) (C:=1789256767532) (f:=40) (t:=1902)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 59404 < H ∧ 1926669049489 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=88) (M:=94)
      (W:=41) (C:=1898794689579) (f:=40) (t:=1940)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 60593 < H ∧ 2044164009247 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=94) (M:=100)
      (W:=41) (C:=2015107898889) (f:=40) (t:=1979)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 61805 < H ∧ 2168761683620 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=100) (M:=106)
      (W:=41) (C:=2138463152703) (f:=40) (t:=2018)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 63042 < H ∧ 2244878011882 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=106) (M:=109)
      (W:=42) (C:=2214098927218) (f:=41) (t:=2059)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 64303 < H ∧ 2381725634103 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=109) (M:=116)
      (W:=42) (C:=2349637030954) (f:=41) (t:=2100)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 65536 < H ∧ 2520994705244 ≤ w :=
    fast_advance (U:=20414000000) (T:=559287672) (L:=509) (m:=116) (M:=123)
      (W:=42) (C:=2487407070756) (f:=41) (t:=2142)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  exact z

end KaneFinite
end

/- Source module TickStart -/
section
namespace KaneFinite

def wheel : ℕ := 0xd1c7c5c1bfbbb5b3ada9a7a39d97958f8b89837f79716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b01

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
lemma root_check : board 15 12 210 20 222 wheel = true := by decide +kernel

lemma base_check : board 5 7 210 2 222 wheel = true := by decide +kernel

theorem windows_base : Windows 420 6885480 222 := by
  have u := covering (by decide) (by decide) (by decide) (by decide) (by decide) base_check
  have v := covering (by decide) (by decide) (by decide) (by decide) (by decide) root_check
  exact u.chain v (by decide)

end KaneFinite
end

/- Source module TickCut -/
section
namespace KaneFinite
open Real KaneRange

lemma shrink {c w H h C B E K : ℕ}
    (eq : w^h ≤ c^H) (cp : 0 < c) (ph : 0 < h)
    (hH : h ≤ H) (low : E ≤ H) (cut : H < h+K) (cc : c < C) (ep : 0 < E)
    (ke : K ≤ E+1) (test : C^E ≤ B^(E+1-K)) : w < B := by
  apply KaneRange.improve eq cp ph cc ep _ test
  have s : (E+1-K)+K=E+1 := Nat.sub_add_cancel ke
  have g := Nat.mul_le_mul_left E (show H+1 ≤ h+K by omega)
  have m := Nat.mul_le_mul_right (K-1) low
  have k : K=K-1+1 := by omega
  nlinarith only [g,m,congrArg (·*H) s,congrArg (·*H) k,congrArg (E*·) k]

lemma short_cut {c w H h C E : ℕ}
    (hc : H ≤ c) (cu : c ≤ w-h) (ph : 0 < h) (hH : h ≤ H)
    (span : 256 ≤ E) (low : E ≤ H) (hw : w < 2^62) (cc : c < C)
    (a : C^E ≤ (2^27)^(E+1-64)) (b : C^E ≤ (2^23)^(E+1-32))
    (r : C^E ≤ 6400000^(E+1-26))
    (eq : c.descFactorial H = w.descFactorial h) : False := by
  have cp : 0 < c := by omega
  have ep : 0 < E := by omega
  have wp : h ≤ w := by omega
  have fit := power hc (by omega : c ≤ w) hH eq
  have z : H < h+64 := deficit wp hH eq hw (by decide) (by decide) (by decide)
  have w0 := shrink fit cp ph hH low z cc ep (by omega) a
  have k : H < h+32 := deficit wp hH eq w0 (by decide) (by decide) (by decide)
  have w1 := shrink fit cp ph hH low k cc ep (by omega) b
  have l : H < h+26 := deficit wp hH eq w1 (by decide) (by decide) (by decide)
  have w2 := shrink fit cp ph hH low l cc ep (by omega) r
  obtain ⟨p,pl,pr,p0⟩ := windows_base w (by omega) (by omega)
  exact prime_free hc wp cu eq p (by omega) pr p0

theorem small {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 256 ≤ H) (cap : H ≤ 512) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c.descFactorial H ≠ w.descFactorial h := by
  intro eq
  have hw := ceiling pa span low (by omega) ph hs sep bound cube eq
  have z : w < 2^62 := hw.trans (by decide)
  by_cases left : H ≤ 400
  · have cc : c < 1200000 := endpoint (m:=20) left span cube (by decide) (by decide)
    exact short_cut (by omega) sep ph hs le_rfl low z cc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have cc : c < 2320000 := endpoint (m:=21) cap span cube (by decide) (by decide)
  exact short_cut (E:=400) (by omega) sep ph hs (by decide) (by omega) z cc
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

end KaneFinite
end

/- Source module Tick1024 -/
section
namespace KaneFinite

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
lemma tick_1024 : board 16 13 420 16000 480 wheel = true := by decide +kernel

lemma Windows.relax {A B L K : ℕ} (h : Windows A B L) (b : L ≤ K) : Windows A B K := by
  intro w l r
  obtain ⟨p,u,v,q⟩ := h w l r
  exact ⟨p,by omega,v,q⟩

theorem windows_1024 : Windows 420 34245120 480 := by
  have z := covering (by decide) (by decide) (by decide) (by decide) (by decide) tick_1024
  exact (windows_base.relax (by decide : 222 ≤ 480)).chain z (by decide)

end KaneFinite
end

/- Source module TickNext -/
section
namespace KaneFinite

lemma cut_window {c w H h C E A B K L M : ℕ}
    (win : Windows A B L) (hc : H ≤ c) (cu : c ≤ w-h)
    (ph : 0 < h) (hH : h ≤ H) (span : 256 ≤ E) (low : E ≤ H)
    (hw : w < 2^62) (cc : c < C)
    (a : C^E ≤ (2^M)^(E+1-64)) (b : C^E ≤ B^(E+1-K))
    (nz : M ≠ 0) (size : K < 4096) (cert : M ≤ KaneRange.binary K)
    (fitL : L+K ≤ E+1) (root : A ≤ E+L) (eq : c.descFactorial H = w.descFactorial h) :
    False := by
  have cp : 0 < c := by omega
  have ep : 0 < E := by omega
  have wp : h ≤ w := by omega
  have fit := KaneRange.power hc (by omega : c ≤ w) hH eq
  have z : H < h+64 := KaneRange.deficit wp hH eq hw (by decide) (by decide) (by decide)
  have w0 := shrink fit cp ph hH low z cc ep (by omega) a
  have k : H < h+K := KaneRange.deficit wp hH eq w0 nz size cert
  have w1 := shrink fit cp ph hH low k cc ep (by omega) b
  obtain ⟨p,pl,pr,p0⟩ := win w (by omega) w1
  exact KaneRange.prime_free hc wp cu eq p (by omega) pr p0

theorem small_1024 {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 256 ≤ H) (cap : H ≤ 1024) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c.descFactorial H ≠ w.descFactorial h := by
  by_cases short : H ≤ 512
  · exact small pa span low short ph hs sep bound cube
  intro eq
  have hw := KaneRange.ceiling pa span low (by omega) ph hs sep bound cube eq
  have z : w < 2^62 := hw.trans (by decide)
  by_cases left0 : H ≤ 800
  · have cc : c < 8500000 :=
      KaneRange.endpoint (m:=22) left0 span cube (by decide) (by decide)
    exact cut_window (E:=512) (M:=28) (K:=32) windows_1024
      (by omega) sep ph hs (by decide) (by omega) z cc
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) eq
  have cc : c < 17000000 :=
    KaneRange.endpoint (m:=23) cap span cube (by decide) (by decide)
  exact cut_window (E:=800) (M:=28) (K:=32) windows_1024
    (by omega) sep ph hs (by decide) (by omega) z cc
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) eq

end KaneFinite
end

/- Source module Tick2048 -/
section
namespace KaneFinite

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 5000 in
lemma tick_2048_0 : board 16 14 840 40000 990 wheel = true := by decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 5000 in
lemma tick_2048_1 : board 16 14 840 105536 990 wheel = true := by decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 5000 in
lemma tick_2048_2 : board 16 14 840 171072 990 wheel = true := by decide +kernel

theorem windows_2048 : Windows 420 198750720 990 := by
  have u0 := covering (by decide) (by decide) (by decide) (by decide) (by decide) tick_2048_0
  have u1 := covering (by decide) (by decide) (by decide) (by decide) (by decide) tick_2048_1
  have u2 := covering (by decide) (by decide) (by decide) (by decide) (by decide) tick_2048_2
  have z := windows_1024.relax (by decide : 480 ≤ 990)
  have z := z.chain u0 (by decide)
  have z := z.chain u1 (by decide)
  have z := z.chain u2 (by decide)
  exact z

end KaneFinite
end

/- Source module TickRange -/
section
namespace KaneFinite

theorem small_2048 {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 256 ≤ H) (cap : H ≤ 2048) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c.descFactorial H ≠ w.descFactorial h := by
  by_cases short : H ≤ 1024
  · exact small_1024 pa span low short ph hs sep bound cube
  intro eq
  have hw := KaneRange.ceiling pa span low (by omega) ph hs sep bound cube eq
  have z : w < 2^62 := hw.trans (by decide)
  by_cases left0 : H ≤ 1536
  · have cc : c < 53000000 :=
      KaneRange.endpoint (m:=25) left0 span cube (by decide) (by decide)
    exact cut_window (E:=1024) (M:=29) (K:=32) windows_2048
      (by omega) sep ph hs (by decide) (by omega) z cc
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) eq
  have cc : c < 120000000 :=
    KaneRange.endpoint (m:=26) cap span cube (by decide) (by decide)
  exact cut_window (E:=1536) (M:=29) (K:=32) windows_2048
    (by omega) sep ph hs (by decide) (by omega) z cc
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) eq

end KaneFinite
end

/- Source module LiteSwift -/
section
namespace KaneFinite.Rush

def Supported (M B : ℕ) := ∀ j : ℕ, 0 < j → j ≤ B → j ∣ M

def added (M A B n : ℕ) : Bool :=
  Nat.beq (tree (fun i => (Nat.ble B (Nat.add A i) ||
    Nat.beq (Nat.mod M (Nat.succ (Nat.add A i))) 0).toNat) n 0) 1

lemma unit : Supported 1 0 := by
  intro j a b
  omega

lemma extend {M A B n : ℕ} (old : Supported M A) (r : ℕ)
    (size : B ≤ A + 2^n) (ok : added (M*r) A B n = true) : Supported (M*r) B := by
  intro j pos hi
  by_cases small : j ≤ A
  · exact dvd_mul_of_dvd_left (old _ pos small) _
  have u := all_true (f:=fun i => Nat.ble B (Nat.add A i) ||
      Nat.beq (Nat.mod (M*r) (Nat.succ (Nat.add A i))) 0)
    (n:=n) (i:=j-A-1) ok (by omega)
  rcases Bool.or_eq_true_iff.mp u with a|a
  · have bad : B ≤ A + (j-A-1) := Nat.le_of_ble_eq_true a
    omega
  have v : M*r % (A+(j-A-1)+1) = 0 := Nat.eq_of_beq_eq_true a
  rw [show A+(j-A-1)+1=j by omega] at v
  exact Nat.dvd_of_mod_eq_zero v

lemma sound {x M B : ℕ} (good : Supported M B) (one : 1 < x) (hi : x ≤ B^2)
    (cop : Nat.gcd x M = 1) : Nat.Prime x := by
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega : 0 < x) bad
  have bound : x.minFac ≤ B := by
    by_contra! huge
    exact (Nat.pow_lt_pow_left huge (by decide : 2 ≠ 0)).not_ge (sq.trans hi)
  have pp := Nat.minFac_prime (by omega : x ≠ 1)
  have d := Nat.dvd_gcd (Nat.minFac_dvd x) (good _ pp.pos bound)
  rw [cop] at d
  exact pp.ne_one (Nat.eq_one_of_dvd_one d)

def sprint (M x D R : ℕ) : ℕ :=
  bif Nat.beq (Nat.gcd (Nat.add x 1) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 11) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 13) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 17) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 19) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 23) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 29) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 31) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 37) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 41) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 43) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 47) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 53) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 59) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 61) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 67) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 71) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 73) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 79) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 83) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 89) M) 1 then 1 else
  (Nat.ble (scan (Nat.add x) M 48 wheel) R ||
    Nat.ble (scan (Nat.sub x) M 48 wheel) D).toNat

lemma branch {c : Bool} {r : ℕ} (h : (bif c then 1 else r)=1) : c=true ∨ r=1 := by
  cases c <;> simp_all

lemma locate {M x D R : ℕ} (right : 89 ≤ R) (size : D+R < 100000000)
    (ok : sprint M x D R = 1) :
    ∃ y : ℕ, y ≤ x+R ∧ x ≤ y+D ∧ Nat.gcd y M = 1 := by
  unfold sprint at ok
  rcases branch ok with h|ok
  · exact ⟨x+1,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+11,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+13,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+17,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+19,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+23,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+29,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+31,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+37,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+41,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+43,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+47,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+53,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+59,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+61,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+67,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+71,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+73,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+79,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+83,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases branch ok with h|ok
  · exact ⟨x+89,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  let a := scan (Nat.sub x) M 48 wheel
  let b := scan (Nat.add x) M 48 wheel
  have test : (Nat.ble b R || Nat.ble a D) = true := by
    cases e : (Nat.ble b R || Nat.ble a D)
    · change (Nat.ble b R || Nat.ble a D).toNat = 1 at ok
      rw [e] at ok
      contradiction
    rfl
  rcases Bool.or_eq_true_iff.mp test with v|v
  · have s0 : b ≤ R := Nat.le_of_ble_eq_true v
    exact ⟨x+b,by omega,by omega,scan_ok (by omega : b < 100000000)⟩
  have s0 : a ≤ D := Nat.le_of_ble_eq_true v
  exact ⟨x-a,by omega,by omega,scan_ok (by omega : a < 100000000)⟩

def block (n M s d D R : ℕ) : Bool :=
  Nat.beq (tree (fun i => sprint M (tick s d i) D R) n 0) 1

theorem cover {B M n s d L D R : ℕ} (good : Supported M B) (right : 89 ≤ R)
    (sp : 0 < s) (sl : s+D+R ≤ L) (sz : L < 100000000)
    (lo : D+1 < s*d) (hi : s*(d+2^n)+R ≤ B^2)
    (cert : block n M s d D R = true) :
    Windows (s*d+R) (s*(d+2^n)+R) L := by
  intro w l h
  let r := w-R
  have e : w = r + R := by unfold r; omega
  have p : d ≤ r/s := (Nat.le_div_iff_mul_le sp).mpr (by rw [Nat.mul_comm];omega)
  have q : r/s < d+2^n := (Nat.div_lt_iff_lt_mul sp).mpr (by rw [Nat.mul_comm];omega)
  have ev : tree (fun i => sprint M (tick s d i) D R) n 0 = 1 := Nat.eq_of_beq_eq_true cert
  have dd : sprint M (tick s d (r/s-d)) D R ∣ 1 := ev ▸
    (tree_dvd (f:=fun i => sprint M (tick s d i) D R) (n:=n) (Nat.zero_le (r/s-d)) (by omega))
  have at_tick : tick s d (r/s-d) = s*(r/s) := congrArg (s*·) (by omega : d+(r/s-d) = r/s)
  rw [at_tick] at dd
  let x := s*(r/s)
  have hx : x ≤ r := Nat.mul_div_le _ _
  have xl : r < x+s := by
    have a := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self (r/s))
    rw [Nat.succ_mul, Nat.mul_comm (r/s)] at a
    exact a
  have large : D+1 < x := lo.trans_le (Nat.mul_le_mul_left _ p)
  obtain ⟨y,ya,yb,cop⟩ := locate right (by omega : D+R < 100000000) (Nat.eq_one_of_dvd_one dd)
  exact ⟨y,by omega,by omega,sound good (by omega) (by omega) cop⟩

end KaneFinite.Rush
end

/- Source module LiteModA -/
section
namespace KaneFinite.Rush

def q24523 : ℕ := 0x18deff6c9df54c1c50e8dea27e1f7bfa6a3ce3182ab07fce7689057732830dff18f5bf19384147d1d59630f38d971e04ae6c021d81212a18097aaeeb1ffdb8a77014204cd88aff821a930148d59c85d0545bef587d0e399c251fb3bf642dde280cc49977a7ac0d26a06de9ee14cd1784fe571aebd5c5709886fa5734033c99a29eb08f349b82c05d1658baa8e6cee198bf44f675eb0584344be94e4ac75ea2ab896af61bc20e41302a914e40d8d01773a0fb30b883ff2b34410d8eb25388cffe7a556265489a1658be0070c9f05a7a0bd4ac2d02a28738866994a6475bf19f1f02e02a6caa4025260d5a0e8c679cc6a7242072e584d0301825106b1a4fb4d5ecca9c1fe9087ed3181095f71a42a3ea5775925deb49336c807a2f6ad56b7cd979fdf0b3214919029820cf27b7d56e9b9dcfb7f21add7a05ccd82494b12b518992c623faddd2b6e7008af32f00f3eb23a5d5dcc0ee6259a902809ae1e447db0968222459753b85de2d6ae034ab27819018ea6581847ea2cbe7b87e64dea36ab626f579411e27ffa25e115223250980ceb3df754e07188ece5ce86da7197118f4bb4736d698446dfe72501704f7401873ab360e3c7d59bc05bba75feaab3b30d6e972885374c1a75641141388d3b0fc79a025249f7ff381f9aef6048e0e75b1c041a3eab78b971fc1c77ba39e5af21daafe9b47d614876668b9e3c94004fd6aa7d817065f3c1dd20709aaf0acda674d6498fd293113a4e4e8e3fe3df1f2038e5850315f248c263e9e500c204e25d0494953a45cff0170a52656538e03582e36e23bff78de91a980d26befef25a393afa332737ddab37de2c05e09b7e40f49279ae61ea12f9a5da19a7bed6ca3b6cf393b2c5d05ef49e1a2f97b0e8c670ee71b37a4a6e0052e7cdb1db5887ffd1bd4da761e5e6f2ef070e43aecce47257914daf6428f442c9c4a74bf8644994589b70c636069d9c703f0c0d2a63b97d6ecb2fe768df78560e2638f73628b2d24438008ee5a0582822329fa7ffb97f62931b836095041ca2091ac859c0acd53edacc53c3ac2f0ac476ccd71d32c4f62f937bebc86bb32f2668e5691a1fbd175f1691a4d1e17dc0aa3617c595c0df870ef561eaa195ee9dbb97298647bd0b89dadfdd32b07571b471115b1fc96b7a2b5d5f2d59651b164b9da74f6ff2bba32eb1db8734dc290b4fcf1213f5b25e75aafc6509bc54ecd55e05a405f41ea80b7fb2ddb9d7aeb7ecf35f4f1e0a318bab25cac2ba2d3631990de25c095aae1b72ea9ffbab77f00dad7751462784c48a3292b4c2ca808b127495a96a7c26ccedb1a3fa2de35e9cf098cbf81dfcd912f4f2c38f65e925b7c92ee61f63b5a26f2f1892067dda740da7cb1bef1e7a3aa6aeee91ab0f484308ea1db4737ee6f9d3f9a57fa550051d3de0f64f1df105d55212d3b64dedfec28f30487a8a0daf9d28e30cafdc4dc87ba35edfd5d1eeeac3e0b09eda7699ffa6d24d85f31d80bdd955f02441dd5469bd7421edeb206908d4f3a6bd5a22952089db48ca142ae65a808d0331c05de2153484d4b682da267941ddfe9206c0448614929a71c70e81abd7c9f3c2229320d606d5b189fdafa25af423e333b4e51fde949c40e8e1c067b6557dc963fabf9e5075a87f7b03d05cf1f032ffee0d549ae7deb5c7b00d94e257728b3ef8e1dfc1a538c14be1c6f1c3afc7425aa3a005cb3e807b7ccc679d98b2cd94ddba9fdf3b42d3d01780fab0db72bc60a83d00ea9f35d5d8d39db73054fb7ac3599f56d07691c3f7bc3e629d85cc1aaf0d50f62fd70b0466771084fa491cbe68968c969cdfbc203f16454856ffbc240fc0c6a679276d06d16367781335338cc2b1aa3221f23cec629c605bd39ddb829d4aa628a0e5ef7e0525ae7ee4442bee12c596599621734044473c37b818908e4911791045d8a94d9c845e6fd6e155a92cf0630d7882dcd557904fc951281b0363a1b326c93c8cd9d2edb2c6dc1c6d8158c0b773703404e5a769a598b921f96b774427647f50dc4258ce123fd0b258d1cedbecb129b0af05aed253b4574430ced4ae3b42051fba8681d810ecf12038d561b0d8fb965f5290bc9b396791f294ceede78cb7c596f14ec4dceba002fd93be59ae7498fd1d8cccba51b213f9b15990f1f09b094cb8be54088103bb5169b7ad6e274197bdab48bcaa9dfcceadfc6c77b9fa6c0b9ae25e95194db915be388055886a1bb74ef0cffc757eba1e281fb714ab849a5327e12b4ca8838cf2b21a98d70880abee3a06026bce8db1776d17ccab9bc94da60455a0647599a0ea47057ff824a64a093d0397f79fa12629ba80ad0349d1e3ce4a5549ae6c45e64bf6ae40d69c09ffe6a74f45ae89803c6253e2f7d9676d1c85064812aaaba46ac856e28a9d64a09be6384be3f2a4c6fef44c73f3aaae4b7f67d55cda6c840516eb4affbdbc23d7412f476aea061e2c415f9bf7017e49beb3064cbf0fc1b67353a583fe00072e1e488264dd29e7e450828d606e210dd8ca12d93a73f262ba1f6313248d0b8ed1e1587cd4bee231f83e9ef7cf887cf5ff0edc783fc8a836394335048f4607c6f1a83c0325e1a92c37015c10b58c5f72e52324ba48884386806bc2350cc087ec820753460aaa12b4840c463d1f08d38edd86beae84b036b976b7ddc2e6abee66b38e1637f6d0af548d3121b708cafdadc83d9831561e403b9cb143fed3c6db43e95d52dff28e0eeed6d8a2f34cbfebe45fddaca22d6385aabd3459eb1cdd6407c4e6fe60492b57138cdc2766f90ebdfb4fac74ddaea60cb0340ccd0002a265a946eaae4f69cbffa33e9c6b4df22e473f255d6232f3129291c52ecf66f3aed425aadd0fd9f9a7bb630602b1379f2323d2896b2e9ccce33121ac25887c9ed12f1ad4934700d8c3fd7c308d7f1e41f1121f3908ab0fe53753faaa38f7f8debdfd33025de79de45227c76aea17e8bb473bb11c876283dc09944b2defa48ffa861645d42b500e6675e209587fcc8aae9ab127ec6a11194a3d09e2606bd86c6a7cf4bbd280e9e7bfae74f114f8c08be0567197ff18f40a8b8b35166ad871003688271887364adf8485e3b820564334bb8e8d665df2ad3cc899e7adff4bbd8397b14f8bb1229a5e900930674857a90e0cc8e18760ac025b0dfaf429772de09d3a286a9a6ca3544e8921b810c14fed38cf0356b88c13edbe62f7755ef4312ba2cdc16d0008d4cf393f5c87a87bdc312423a9f2b9d0b3fb3c9431b824ceba423894540e1de8349706e907cd732fdf3b1424ddd18e2cca2830ed5d3060106813f005052f15b91d63e6d23f4f0b3dbd2d87a8eb72ba677c4036e9f7dc9f578622e6c3d37beae3069fc0f2881b746e1676bdda4aff4812e3274904c1e8dd55b66262a20bd74293e45a90f96b226fdfab456372e9f8d73801c1033530c5d5e26bd087888b50e1899847d4d002974858ef5982e8c3eb0d374f49c1f9b94493f91c5fdc35a2ebc3f2889f666831bb7a80063d85dc853d8cde8737e5ff45368454a910fb607d47bbd6ef1948d4c1429710ae6bbf67bca176d15193dec9216486d9d50fbd19386cb5bfc47f381b75103b633ed937bf0c9aa762bcc9380dfd971abccc373fea6f0bd148d809fa1784e98ddf087e58fc53211ed7dc294d8f38d82bc574638c011b770b7f09e5f08bfbaa8b01636356a921675aed48a3dc775c2152baf7cbc097e5b320300a9c1e58c165bb349b578f8bb473b56a3b745d3c9e36ccfad8305cc2f39b5c96f9120bc4f1feeea26128ce9f6a08015d05efe5fa892e6f6acf897790d4dd5c51fd93d0ee933b77a397aa20c36d148cd661d5e1f77ec30735f97786fbe07f077402f2a50d914fac276817dda02ca0424a48a21b78d648e95981c47303e93c4e0298d012871e3631038a118950e14b1fd3e980b3dfe0c603e249dea85848be25b0b72d32225a38a89512e4d807e586dd5959353ecfaed218929c63e380fe089c36fbd8074469a00fe788bfb6c362488d2d44b2bed6673b6bed955f31c570e6e1ef825e1fb0fe09222494bebe5862650356f762c273de0a7fcbd3a4525f66d108802ab69c20c80d85006fe2c9400d603ec9d27e5f95b563be3ad54cd815b59221071c7e8881b527ec36073fbe6303bcf125188d50397db4f518278273645d481a0524c07a5c797194aa0dee3bda5e41510e0973f47e18bedf0578bf8bb8ea1cc959dab0afd7b6ed5c1f28fef224e7fdf009daa99af33a17e756387b3f7d6689e143435a4da9ab2d8494b6ce6c33478dce21fba85f187e4fd4f11cabf2bb36a0aaa4d9b617494995a464fc33e72a7622f5be0082eee28a623f73e84b86ca8107043f78e2d7531a373ca389bcbe372d22b73d3525e4831bbd3c0634af8330b03c0814191763d47589f0d17d9d975087fbd5333322843e919ba1321dba8e3a693637067a64134f26e453ad899d9400527e97bc7eba62e31f9992109f7fe0e56738c65b319e5fab66b0860a1e260e3596b82ef1b553f07d3d420079dd1206e464e20a94e64537ef0a90e9078400e54369b186c85017171964a0b36d277cd6abf8aba7c6129db98ef50b3dbf4903deb386842873bd206dc6b8fbf2f1c5ca414fd9709ff4619986662c80adf2bc0eda6020870090b2284e44b9f120fba4300b01f1d3e40434fec9273f72a1923a7ed2eac00bee3d868e67f5e19e47de0f3a96c93d62cdc05df8c06aa7473bc6d1b0fa84fd651eb2cb9cf3d5bbf94e1623a932e687504f0b31574909608f95aea4849d643a0a8f8cf469aa350eace3093744ba1f95312ae2d059bde2bd2701cfd0d14fdb3dc969618e472284cc9d0363cd7c41af378881a8d5abe7e977b2f90cb3ae1c759d59357d994b5291c17011ba2c5dd1ec506bb1f7ebfe82691d17b4e165a5f98bec7e07e20d8978d9adcbe43585616a612f68dcf976991f68c83a16d0297c34be9a3e3ccbc28cb460a21f604b69c8c82dcce896792283a6ba1d5ae13f037c66213250eda6e4ea83a1450dab30bb93902dc58c533616b27639fca12b4204b15533b086380db81b24c92ce1f57121c70540d0b02e2a07c6273a7a146744ea64f2db481e25e2a2361afbea0bfeacc21eb0ab5c734621e96f4e568ebc14be8b603d92810219683831f2648079df47a5752ceff3245f6821b14644db389bba29cec7fe1865662d80f27d9bc9d5555f5e0ad0b44e898baf9c3f66fd562fbb4fe04fbb4173a398a284448c32a08a3b0ecd61fc82aa03ae1246fe374cbca3f755032f65fdd3ba269d49b6e343b1f67ff63ec77da421b3281b036a9f7aee049100909100455d44e88072a76829a5a748b2e860f62255df43f9511a493602ac5fefc848dece2506d8c02af5d1c219f0759c346a4605dbb3e146d9231224f234e810c028a392cc5101ee16a1cfa5e5c824104d4116922cdf0f9c8b540bdb398aabb68478a824c42d4be37442478c82c6b74873c5c4c91fcfa26d4048ebddaeb7c1b5155ad21c61b268bd03414426b6d4be870cc3954b8b3da00552313cc681443952cf014eb952dbedebc69713e863feebc36751eb8c4aa0c2ffaec0bcbd620e15d020da08ae6eb85f96cb7c6d3a4ac1aa63915e94423c2bab3f2dcf584a1714e195e04c6f80f2629af4e74261c914602fbf9d330c011694951569f1fac5fdba387a0ecf6c7db99c5d307c8620c3f705d4cea7e9ce2e5549fb4c54bfe1bcb8aa5db5693ee4abeca773c46ce9ca92e77787fd9cc480a6f75bfb008d66ada3608a948c95336275c12d425b0f851ff1f2f7a05722a77839dd335d8363726efd7c3b37020840d4688ec20f02da51a0fa8672648b7fc2306288ebd6b87a5147f5081edf4c9991e8287ccb37e5d75e14576f68b1391afb2f16a32aafc96b28d84274802ebecbb961d0f2b2a0eee370d0dbd3f84a1ed091eb1617704d551e8a5288dbfe92ee25b7fa3900e44e0edeb89b13406f3db9eaeb1431daf708d28282ca6e9f5c9e0283ae36e4c4254f66bed6d19cac2f4c92d6b1c164cc9030da6fbfc89feb16dbc3ade1625013e82905e99c5e6dcaa6b911f7606ae1490e55cba4857f843f099f23605e2a681e4e26058f38fb4259026ab550b893080082af251b8ace0aa9a1b6c82f39d41c2c1507ce84bd226f110e984aea4438758bb804c4d2b39fddd8993431befb8c889c573269bc07f31975430461f2ca6da11a6a8e083f472db1f00cba2710217d8182070fe9478a4417c3ff7aee52d64842aef97e10875946a9a0cd7034000
def m24523 : ℕ := 1 * q24523

set_option maxHeartbeats 4000000 in
lemma cert24523 : added m24523 0 24523 15 = true := by decide +kernel
lemma verified24523 : Supported m24523 24523 :=
  extend (n:=15) unit q24523 (by decide) cert24523

def q26413 : ℕ := 0x1ae4a4665e559d5c163eab3a100831640f6db6335c0f34641ba954b67a1e5f2a63630c5829e58518315ce4f83cae2fbbb42dc6d1c8c1e8bb784ee8b403ff3bc4cd823a90332f74b5205154b846ab6e477c580bbc2989ed9fcf3383eda57f57f688a3f1371fed9e472b7e11141f2a69794f34ce70e480858149dc8761de432397540fcc6013e80f04384596695651d56c9a101f6e4f6804b8f92b6d0ce3aafb731933c0d5fe2f6214f5f9b0e4e581fe50bef19fb70e9ddb093c61047019b98b5bbfdf9ab0b3cda48e679d8758cf821752325fb13ba54245d41c1dfb4ceac6150cb9fdb3c501a4ef4836a6aa80576adb327f81cf0127148a9f68916b61e57e6f2f9011b120f8ecdec2a0c949f93918be54e69c1eff280072c42f4c3a64dffab8dba59bda1a13b79f81ce60612b1c774a0733d5c5bcea6126c48a388215fbecd9a131cc6c945296df10a0cd90b1d
def m26413 : ℕ := m24523 * q26413

set_option maxHeartbeats 4000000 in
lemma cert26413 : added m26413 24523 26413 11 = true := by decide +kernel
lemma verified26413 : Supported m26413 26413 :=
  extend (n:=11) verified24523 q26413 (by decide) cert26413

def q32747 : ℕ := 0x16bc138cc0bf925abc48dbbf1f6c42aab4a0a5629e26216d34e0bfacc1352d8e95d78c7c4ae1e83463cddfbb9130ca20149061e68134926a711d1de6c5fc26fc4a97a21a4b370422a9f5a4a0bfeaffc44f296c3e44d33be37663964d80f5e638941c25ffb3d72440e42af21dcbbd1280bff2dcf81cbc102e134924b49dc6f01dbdf99785a3c75f291f0417d7652c5cf1b73ce8d7ab64a0d83649491b2996e6eb51fde3704e2fb86e480125d19531c36fa22298affbf3cc9e2f66d6266c4d44d2b2a54bb7a4fa0678e89ee55de353637d72894758edd9f107024ba901ce7aea5d6938a0187e73dff9efdd8dd13adae95169a9dcc9c181ce95e4f5b7f04afcf772db77391f79fbb98aa7e3ae38b28d95f2a034e2604ee53044c682a7f5915fb8ef5b9db8574cc0ae3ba7855f050a55d5db0f17456e29b104a15472e11b9cfa4a3db4b59e17bb0f53e528ca8bedde42ab7cd2cb04f5bebd16a1e1ab341fa945dc0d3cf411fb52e92acad855dabc56940a95cbcbd7e60420235bb48248016908486df973de4c0a99ba3be3accd11753f934d1eece6e1f074888e0a4e66ade8db68cc5118206e8b59c5256e168b323306ddba6f5df3f153d6713e35affba44cca0779eea4a94e7cac2eaba4a29c1c1038ce86f7842bfbf180f9c3b066955f67a5c5841ffb16d1beb74a0e79e359f1a48c433b81c5eec709c154f0a92b3a6dad6ba2e849959bf713398bc873b9106b8f5160c3f3395a189e010a3bf4518e14788742395797f36cde73695bff1f5bc5f838edbf0e0949fcd8b78f89fa92dbdd983fee08ac00932a008dad6e12b9cff218ded4766b376bd73adfdb3aa90e4a5b187402763aeaea8d3f4d905d5658e9b285d78860fffc13bdc174723c32127e3ae73d80b7c3732accdf8f0df03b67061ee590ff57c85d94893e8b26fc775ae5a86c113a5b418b7cc25211453ebc40849affe7f0e1f8d05ef7bf20b7cf46670d3a837affae9d3ce26c130cd7f68592fc52fe5d1a7631c3f3205d40e8be8cfb652f593645e4ea79e727d4cf9084e04f4ca3f7b1ba86967027ed38b2251be77f959d3f1c52be5d8b577920d17307253c35ffaffec4033fb5d873a1eb423b2cda5c82d00d1a2b0236ece90bb3c8697b461d158290240b5bfde0b4defde5a770ae6d783c98d7733ec00bd6d7ba6cd3c087e49deea378478f3b6e25b707c9eebd4d4f97eacff55722c941d844758fac4d60bb85e1076ca74c8549e9b4f23da3496080406ba419df8e408f45a0adcbf37b44b5f951f949707de3bd10af7441f5f56a713062b517d2c819253a54e3d32e3225f34e6a5cc989b4f5c04a27a96bb894a688a43aeac86aa62eae33a3aff74c429ad7516887130915e083b7215b9341bdbf975969948d36c29f9481f2555dd8050fadda7d9d2800e6a2873513c25d6e4eee3b68198d65253e40b514957b3484b7b9af656f1e6679c0053c2b9a93be40634d0c18ba2e82f36e54e4b257f98040378a6941e5cea80b4e49e925608107d4d0b9a4cb3db453465658e0e06e54bbf4f93465f209972567379d6a787a81e488c9d686761410f34b569a9f6be2e2df30a1f7ac3b541f8d88791
def m32747 : ℕ := m26413 * q32747

set_option maxHeartbeats 4000000 in
lemma cert32747 : added m32747 26413 32747 13 = true := by decide +kernel
lemma verified32747 : Supported m32747 32747 :=
  extend (n:=13) verified26413 q32747 (by decide) cert32747

def q33897 : ℕ := 0x15633aa9261ddc90b09d1ee5d112a1ba4db7507e9947999c4e05fa312fdb31fe0e27c2d0f50d02dfd9874289b5af09dcc2e68b667d48dde5c9b7eb0b1a79a01213e121f497edaad7df311c34d55a4329bc93b4a717314b770d5a37f643ca2deb17b9c106964ef168472344e8e5e24a2b196d208ad1f4e3c7192c6358a28d5525a4c79af3ead21b0cb7b10d184687eda97e2a7b6c6640e0824fbcaf21819d2487d34a468b4fecab889ea2c17403327345e3932782a5a92c78e6e38c8a2dbe275bf1b1bb04f5b8517881f7f5f40cd16eb402245322c25ac70d21535436e9a20172c2
def m33897 : ℕ := m32747 * q33897

set_option maxHeartbeats 4000000 in
lemma cert33897 : added m33897 32747 33897 11 = true := by decide +kernel
lemma verified33897 : Supported m33897 33897 :=
  extend (n:=11) verified32747 q33897 (by decide) cert33897

def q37175 : ℕ := 0xd5e1f6c89a40bee872c14f2d6519c48f8d26e058ef6fc1e337ce79252f7627993ea175ac1f73b1e5959a47160254206af68f580fbfbdccd3ab5b5f336a3fc2fc81a57a9e3a913eb8a65dfd60845176978c670bc963f501bcb04b964baaa44c91054b2ee8d2d401e9f170cebcd7ff7b6e1953481d33140f4db8e56f7aa352939f4a976ef71691cd19bc7818e8d7f496432fb1b8a2b3e1f52457c7b13a9687e5c19f175356841f3178ffe98bb222bb23414bbe7c19fdb050f16ff4b36374651246aaf4b64a6ae17beb8a16da99f3d1602672768e5f076a2771a27d7758b9cd907f063f88340599093885439c63d5ad2cef45ad8a53fe57de4ed31b707b13b4c48907eb1b42c271593d3203491c00681349a73eeb0ef0271640a7eb5054c250545387fb8b5435c070cd8fb731037db2fbf98956015d0df64d275aa193c709e37ccea67b4a89726cdd6c6b2d335392824fcdf5dd6b2476f7719e5a57dc4c2a0937aad71cf81157a504df27c7e8414dbb37323a98743532754a2bf64f16a8cc7e96bbcf5c5e6238891ddf1d4e42e9bbd6c9795f12d23910ce70aebf5cf0b0f01465593ea19a06c2178ccd657fd1a91f8f6b7278c78137e3e16ddcc1ad8b76a09f2cd4969ffc4edd3539f11c32dcd55aae37de71d89e848ad517ef3988515e8eb1458690389a73a2e28d24f6712764ac9cf2ad1d53380d87b407c33eeafb2450111c2a3c0f2a567cf8e514ae6a2c32a07d46e0d10b73474b19b32987b96559003e411afd5b79a618bde5c2769f32b25bdd2dbd1723f6fdaf9c17df97589d4a9ec2c9b0bd30827530d77f
def m37175 : ℕ := m33897 * q37175

set_option maxHeartbeats 4000000 in
lemma cert37175 : added m37175 33897 37175 12 = true := by decide +kernel
lemma verified37175 : Supported m37175 37175 :=
  extend (n:=12) verified33897 q37175 (by decide) cert37175

def q39205 : ℕ := 0xf7e9a36b38ea8941650f7bd71eb72b8123cb8eb7ac3e7a7248941b1e798c3b99e20c5cfe6474950fbc5f3c84dc600d4994b7b1a824b8a618e42a5e313da93984e2642feec28258a5c9eae7fe2fd69b768d14665e9e364ca1c1aeb183e73da223a1546ebf3ccf298444a2c3c8aeefb8620d99c578c8d3d7f5ada792d7916d0e58bcbb1da711ddaeb3de2000c76921f85ec08e9b6c48ea1529823f71cae4ab616979d8722ba73e8cdfe6a1a70b503bd65980814ea6aa1c5b99188dfeceb1ece17cb11585024900aa6d415dacce3c92f9fa5a3781d5fd6babb91d32d21a0f6e39ea5cedec76295e8a426907eedcc0ff6daf74776cfb6a51f132cc87076fe16791f299a20850d8093107d10e1828d61e0d512abb77dd02bd0a36fe7f7daa715d821ddcb5d21b0e6c49a312fda23b89b0a0f566bd9d352c3ff1f5df1f3d2882f80d020719af415a02282bc09cdf3b893f4014a133f44325dceebc7f69e2d3ff2d48f425000997ed4d1a066db
def m39205 : ℕ := m37175 * q39205

set_option maxHeartbeats 4000000 in
lemma cert39205 : added m39205 37175 39205 11 = true := by decide +kernel
lemma verified39205 : Supported m39205 39205 :=
  extend (n:=11) verified37175 q39205 (by decide) cert39205

def q48328 : ℕ := 0xb0ba0168293acc814986c1a18d3cf04e8bb2ecc9bb2799e4a1c5c58a715496c1231e09a543ec17ebf15785bcf651135179771e5acd0d5e6f6a0b1bd4a22c33080a7be8452f2b67fe49f022c8e6d45673473a2ebbcf483dd67bd9e17824a2d9dfd747e0f52bc67d2a8d484e62d847f6cb6b5dc4750e05635c76a4c7c1da5957336994fd09f75aef8c32c64fde5f6bd696bcc1d4fc34a4947f19025cd4f1a82ecc255ac78ca3d51c3090359c8cb58901ee5afade39d105b2c4c50fba3ad907cdc555a7e9ba160aa92f611b6981e790861de93ddab37b415f34fad87a18ac44d609e745ab026e9828633008d0dd421018fcc9e5f095ccb31ba52b8152bed1a7b139b3343416439b9b77784c6d1a8817721c72b230549d7a0ea697ed47ba98917999254bd2849211e795c03220b1b1c748b2b609c35bb851b60ef215fc7a9db33240fb67c5c0a4d815a4f52b173f86b6378e4f3adbe83661c778affd2d10642bae6942cbb7f3c685c0bb999e01bfc24408f9b59cd998d5b6d1b1910a780e2d12905f45df07af2a3884d6ae419f699cf81bd59da5b9ae212952b145405bf6269b68298bdc52934293d053e3649b022d30be82e6ec5ff05647f2305fc99ec9912570c648a4003d615a585d82e9170c6fa0a089ccc1af687419069a26f9dd4aab3302b7b80b13bb0c0ae6c5c0f13b715de23ca3946502dad1e3e9bf327c0bdb3fd210ca37f5118502714da0f1a59a2467fcc16279b03fc46086e4eb6959db46406782daa982d33162502e496f26892692bc588deab55ff7a1cd021b213ce8c3bd3b44e66db1af36011216471ac51584dfc8f3630609179acbef1c72d06f5ff9d754d1b23fc1076f294dd674cb7ea9a72ae3c32818437e71795c0e34e38e83a346a4640e9fdba4f09ca58c59b1d083580b617989a21f5582b067dd629ca93041777ac92a6e7ffbea789084209ef1b6223c798ae430c5628d3bc64096a527abb4cf67e22858e7f415ebca82550681511c607e968b15b0afdddcc1607e7d72a880e3f89c78074327dc3638f55758ea7b2c69545ce7530c2f24d673f25ca0d3b71b72b072fb91d013a5eca89bff474a170f2cffc06d748e3a61cfcb08665dc65b67b051a2b80bdde027440042bfdb0047752d70cd1614cd22ec0690735f72c9714cef6ff473391dd40336de70c73d43843faf08e2b38c4e93dcfe972278d5a15d5a21dc64ff0841065a926c3c745e352831adb78ed3948b94acaa4a1071787ad7e8df13030c6d232108190c9838b361787e9661dc5174adb325023476313d7b840564bb31c3d06a75ffc97bbf65492747e1923edbc2a7792317562fc37ce1448f6d204ffd3a8b4a1f7f6a87045f2bc7365859c2b967349685b02b4f8979b168090b52fece60584e381123a712256abd309b9ac360b426d5aa0bee1b5118c0a09c920ebaaac7bf7f9d4887281b27ff0bd189b3fe6ea7962fa22120f94cb9ab6caf9ff6352c5ef495f1db40805dedb9376149a91ac3a8a8f91fb1649f06b4f0ee806cad970f5f912106e16b7ebc2e0e5a5a6d53a3523f18be45e92930e744dddd739758312674bef2b2747395b058f8da83cf79f9b34dc733b37cb302d5114979c4e7d2aca20d19f511c7fdece8ff16272e20414f8af7b47ac58f075759f6cec28b4779dd9bf037632e63d7995adc8d28819ec18178091aa099df319aa3bb6a7431d51529626d171abfa4f6deee33909bc689d42d3b6994c9f29ed183b084e19424d22613836c32f49263ffe7d607f19ee1088b2467b8c097a5cb8f7fec2d78ead2b792d7fb47d50570737f69aa8cf29d0019d67e48845fe708c1147ed74b9688279e050261f6901dd4aeb2e16aafd4a618ff680dfaf4949dc3def10469dadfe6ac9b8781c8862d25489346f78ddbf97a39c25ad5516773e96e610ee9ba4ad97ccf6e17d1c99d35244cca0a638c0dda23b0c5e0683ad971f6adc9e709db2e577f2d03bf951b1266a414f8cfd4f35fafebbe04a608962c62255bd3efc8913506e9c901593414af2a7024ff1a4837b9d08879d91850bdde46d43ee827044123d87ce3c5245c1bd019ff61790941f360695b6850038f6163f090237b5dbf6e9a4952296db99e9508359c5351d82c1c404ed484f3f0045147daf8122b9fcc155b521079a23da232babcff53e095e0e0b4c7cb5c26bd9765d44106dd630bb345d5d4ef9ce688cc7233856dbd3360d0efb140b2f22565073c38472f710f1c8a995fbc53407994f5b382c9d18db83663f7cdb75608f1e6f1a77603d100331eafc7cc759fd178c04d
def m48328 : ℕ := m39205 * q48328

set_option maxHeartbeats 4000000 in
lemma cert48328 : added m48328 39205 48328 14 = true := by decide +kernel
lemma verified48328 : Supported m48328 48328 :=
  extend (n:=14) verified39205 q48328 (by decide) cert48328

def q55656 : ℕ := 0x2ee46b58d18a209c3002e2db2fe2e8a9db794e245cc78bbbb4937ed3a1f8bdab1ec38f23c7a6940a6dff315322eea4379755ac18c524ad27d7f24e1369e16139f1d33c7cab8ca88be17d75a7f19ad29b0a85b841a0b1aaabec669b79b7179c7f4edd3e5cd90d47e3dd4e35fc6c68108e62937f0b5cd5b507a08bae332d5a978b63287f9f34e064c8b6b4652b0b8491b826548297de74b30c887497a582afb5a6de47d89f4b608f4cbcd5f3d9ffcc48474b7583032df2265f8a0e49adc080620f7844fdb8d8a740dc99aaa5d3211a996225a3d7bf97588aec948c629851d0804d58f8cbba66282a374a54bd894aed9b0bfa2bb8197889919d8dfdcfe90ee195f8c47782945614c967bf36d3b86aba8998425dfe6bab25e252ddc8ad4c0e9670096b06dc08afc3824340b7b160b6b735d41c1777b83b3083c114b52ba0c22ef6e11b20ae63ca2fbac32b144a61dee7c95380901ff04381a25e6f4d8730153eb75157cbbe0bae46fe794c6464fa4f1fb1f9771688db695eab9b9f0614eb9a55a03448af611a2e7bff96f3176602e8e70b7911cfeea07cd75d026d0252b1dbb5220b2b3340554d434b0704f0a3a5574d4d52c4f4509b8452d56f5364d76b0130475c7e70fd62b80b8d439da41ca3b686b21b0c30b0f0baabb1f05e0bf7574e4dec5cb8ce0c4853eb227815093dc35ed35fa26012fa8751aec38e0a3d1d28c16e064d9eb5f306217ff80c04fa4ec77faeb319e8eab2e41492bf4a54de4a0f7af7e0e5dfb4875a12411c055a654d43ddbf446015a8dc25b5e5aa23a984cd0456c5806e897b62a275f6c4c6f7b052eb3f1f9599383813843354fc189b0d2ec16e25d2a23f8761b975ce6fe98e29bc086981eadae21e65afbfb7bd5c91cf6a496fa90358b92dd4fcabd11e96bd0898c8cd67e02f0d11dc314ef199a9d54b46f75c5081b699ae8845bd461e160270419ec3f935f63c4acd50323a2b2c3229620613f594e2ed71e406267666ac009d30dd02b88f958675d305e531edbec456b617da82135a0bff399ca8ef43c73c90086f4c2e9b08b1b67532c32eb842e71ac125b9bac41318352c6610fe26b59ef4844f24e4d4aa8c446186f5d3bed5accc5d08eb11577bd96fcc72c6a6c1156b24fc6f88bad9d08830cb52101cf50f2b7a52f7e5e63ecfe5a2c65337618c2aa3c06b65835c0a01f2a3c6365d319930e790ee75bda6fea8f4f3492840d78990ea564842a9fe47d1fa72ce61d44a4b2396b3f0076eecbf231962649a2f19f217987d20a7c5ceac6afe5720e65a924f60423c7375788609a67c23284e12befe100fa4a61e310ef6ca779d6485dd6cc5c116fe0e1d72af80b2fe64223f73ff21ec0167a5a83eb093219cbcda3f6090b9b239fe54ec57f75fa63acd7f6971e4149228a88d8bf25e2f76218304e20424391641592696f16f153bd00deb9136fe5676866d2c61d40c02428ea45e12c3fad05e4c805e4609bcfcc136813861e7f9e376989908a397f814dd4f99f98f708f64eca29f473d42d4d026812c59d9f6f812c945e05b936d7ad946db61258eee18d638218c7c2e47b89b641b4647b40c085bc0988cfd31bc3f0299f631c026486a13ed024a8097b5d78c88f54b543fd50d1db20eb57b6bf68907dfec360f96a38ef6d8b48c09c538d8d9a8d37e03a42bba1baf46067f4ef5517352dabe8d26e8f50369e74db1b809b237ab995bb208f8492efc495a576f3b4963a7b98483a6cffc322c1ebb28bc449933ae60cf8958efd57bffefcf5b7b7412030843f7bf4a198756c6712aecd71144eb934cb190de82afcff7e2fa8c920296f64c8c713dcb70bbd9a4a60af8b9deb0fba7bd0a371087abf445338670fcf
def m55656 : ℕ := m48328 * q55656

set_option maxHeartbeats 4000000 in
lemma cert55656 : added m55656 48328 55656 13 = true := by decide +kernel
lemma verified55656 : Supported m55656 55656 :=
  extend (n:=13) verified48328 q55656 (by decide) cert55656

def q62468 : ℕ := 0x2d8e9841d7ef4981c5cdc6c6b8dc25fe634a93ded1a8cb76ee0832fcdd92de816abec244cc2db59bb75bdd44e14cf15eb9278cd34dfe93f96c260a39dfc79d7c5e364bbdd8ebf949a9f13cb1836663fc60e618851dcb40a3c7e60b6a3ecfe85eabb262d5b3d2a0bef21b0ff75bafa5f48aefd9c2dcb447e166c22ae19bcbe918dec700abcdd9755959e7fc1a5a5c0a6753baca5e854889e83b878332af95fda9c111d12f588a733d3fdbed0f0fd0d4026c5d14e096113bb6e41783dd5c0cde8a2590148f555febf2e5d00c55116de3d5b644ec5a81d5d2d535230a121aa01bb6aa65723b0b9c78d88df4c1ce5cc45ebf6a685216d635a80e14ebcc27aad8ee22c21febbe51613a2fd230165fa3d0c7d040586f40e99168a5284069909a50835b191fbf487c9d4ea91289368e00d602b942138a957c3b9e38df17f5f387e0e2ba57b858b7bf4b972931a1c858d5557af58f5e96f23c24a6b61674ad9f09f4634cf1a17f9f277c80699b1097bea783dc73122c8b7a05cb9c553f52dc250e2f4eea3d4fff0737397010f400927f462160bbab141c87eacc0b76d31a386a5e32efc96a3fee17b1850b99734b1fec655c9663f17889714d1a67a3c112c3a524f06ad2186035db2e68e4ad1eebbbe793c4775f8d23c581dcd6123ede358464a736db3eaacb20383c05a566f4c0ac9845ef97b21f8647c4e84a2830749c75c0bf97b2b21ec5b6c8dee65cfc3615b887414ded2cb6338c4c4be4d18c460b48f3817fd7c002d555ba42df32d5e6048199c0c168504a505c0cbc9bb07d870ddb7115f7ab85b7fc8de1d4c664aeebb7b335b78a71736b578a5601e2ba63af3ca92b2a2e962e1f9bf2a3ac2636344d8d2e500154ada58283f67e97f2e799764c29d01e7d80d4a0ceea2544d0d342827e632cc7b7da8ca8280de18eae2937b815b7f59747c9f6ab0c71eb1ce34ed3e4c01793c27bdd45042530b9ee884d292a66f7e5c2a3ca24190435c287acab298c4352662a79e7557fc6d3f838e0d9c180115ea02dcdc8b7d6c954bc900ccdc902427511d244fced0a7cb6e2c6cb902229566db32bc0fb2b805e1c97f8a20e40d4d51179a02f73f51b89219bda6036b198e612840ae5b5f1fd4f864ac77161661c105c493d72db2753d811ff9e9d0d460e6bfa24e80d7e0d8f6bcec49eb6e33e640e3f049738407e940fd54554fc7fe0d52cc5ec19f0eed0ed071be6fe4b4ee226ddb142382f8f912dc1ddeb957a0d6ecf61a2ac21b17ad5116d059ba4e2fd9a2bae44752c3a05a3f830d66c31ddd57c82f9d10d88110ae3426b28b610e89440409f08315543bfd399c9d12bf395405fc84466bd170009267afb72ac95d2a5dc7648b0df2e841d9faecb5d15eec4e8768e42e5c6b01720f47fcf53062dffabe8dd6a09ee6d7d232ad2a4919d7a794fee876a9e1eb202cabc50a6f488a923ab5d0df2097735c3c2d544f5daa3cf5006db9db54b7a3dd4de2b4230161cc314a1f8269ebbb2a81a23ea89190af1e2be2e9b80701e292445570dca678afca8febe6d5212966aad2b45849622ad0a91e71c9f900d2cf63e934661624567184f7c0caa37e3033d9b75c3e3f195b4f9b6c58b19579d6be4335fa03ab6d87f71cfbf2298c297aa5e09151997dc49f0b58e521bd64a436b6eff93f0003b202fc7dd50425944b09b8b9c0cad0ceebe6e8cabea1bedba5a4ac520958850b3eb98f6f9fe7ad29a1b6842bb01179f544d0221bcfd02b4b
def m62468 : ℕ := m55656 * q62468

set_option maxHeartbeats 4000000 in
lemma cert62468 : added m62468 55656 62468 13 = true := by decide +kernel
lemma verified62468 : Supported m62468 62468 :=
  extend (n:=13) verified55656 q62468 (by decide) cert62468

def q69790 : ℕ := 0x2fe05f23fde46c934535f752175a9dff2d3ecb9ddd5a314e3fd92a38090ce46bddcf89e216a8b2738990047986d8d794e70f65399a702f50ee64667f2fc5052b3cfc30d5e0dbe1e4b34ba66541a54f5896821dadb35997fd4cd7e27a39cdb4ea64230210930d04ab3e9a890066c2afd62b304d15b88c188f26913ca1d62572f826517e2ef4585b7f6b96af27e2f19041e3bbf85154c543bd2a1ccb23632cd023635c0486bee711ebfee5d8ec14b14920fbbb24cb6a6e7fede6bf3566d9df30738a69d2c7ecaaadd1216fef279e649abd713a6a35ae9989b9d0c735e9065bf03bd487f6977a2effdb0fb8c988521e60a8317d626e6bc25ed735fa78057a6df3b1f480a82189712ec1b5a90c86781da227a30351f9fe3fd187db87af8237ae6260f6462aa03d5059487b64adf6e50ac3654b8baa784fe1b66b3fa63f611bae947e886beee8592a700f989a9a471a213ca9cb282e38e57a69c393198a57b246df1c30982873bcebcfde0cd0c8b12510f6cebd579e0c0e00a34f7c99848b201db311179475ba25b7323e97c86f553032bce48849110c98f4e160761307d019c3743e4c4dee5d737bd2fe6a71cc6e779206c6397e17670f188ad9768aef13f2bf38849da00add5098223f1580aee1aa13bfa062cc68c154342e5718760a664de241d99bbdda31f56f08819f978b1e246b5c86cda4a7872ee33fd6bb77228b61a70550611b2b15f9414e131b38c5d66b9a9f9e8c6f541f305c68de8752347cd78422053ba772fae769cd63c7cd05f7a12d98e32e6e2f025e3e1ff329828a98b719b8de814353cc2c6f57f7b2fb742b62c19115ab23100c9468650fead8ea3610ac5f71d122785f9b28ffe5665365d57307350a1a09a3007a79dc18e2c62051180636c68da1b63dfb9b2735697dc09c23d7a2c354339cc77ae9623c801875f76716313bc9b7fcd402d4fcd512382930dbb10a42b55eefcbed19b4ebd464ab074da139602600655c5821d6087d4de4636aed77546aac62a71d737a19bbf4d0ae103dc9238cba290c979fbbf18c2dcc3585528625532e6c2abecec0fa3f46cbd78df244bad520998e6b0556fc7a92d3ded077102ddd569da618b50b0b12907e40e932d0a7870e4031bc160ce741385f0e29cd0e9f327dff2b642c3fa22dbee9c03b6fd42c72c9ce11f0b71b89c283921ef707c36e7a1f6f62ccbe71d93aebc7e01945d72c2354905022054412957202d38c09077648c32f1d06b0830bba6be89100c9f6626d41a7d7dbd7337c3b3e83287ff395a39d4a5b6cc4395b89ea61182123a8cccc9742e7f2315b539798296431435364ea8992e7f2fbab7767d5f906fee2a8a7ef3d265e20220d1e5e6459ce2d73549a16b3f5a021e4e44a59e4cbb1a6b88f0ad6b8a0f2819c7151a55ad9c3d74d6c1cea88f78307c34e4f4d6f9e6cf1593f0f87166dd1481045962d27032b7de8aeac814a42d493762fb2b5a26dc9e12daa8be5a37002ef89af41d9f976204bef13599267f540733f0689388251e2040493d37e481488185d2b1d086f8b40a0107facd7ee124e7e4ff8902c2b4a4b360c189fe53859b5bd731ab10f330d182676b51d8e3a626da924e9f5cc40ff8d7c9f501675ce5b10bda5a5006791c39e3cdbdcef19a3ac9d434634ff155075141fc371a26b84035b895662de4629738ee8d35ca8aa13063fbca2730bef0fb19b0947ee4216dcf6f1aecac33ffa623a91f38a81ba0bc841a22e34515379143aa11ae030c8a3dbd3ebdb0d5127ebf5f55e6babb449f27ced91240157b2060aa1f61614afe7a5a45c4dbdc91b3c0c095caee9018b2920480506
def m69790 : ℕ := m62468 * q69790

set_option maxHeartbeats 4000000 in
lemma cert69790 : added m69790 62468 69790 13 = true := by decide +kernel
lemma verified69790 : Supported m69790 69790 :=
  extend (n:=13) verified62468 q69790 (by decide) cert69790

def q85316 : ℕ := 0x127f09602343d953329cf4f7c2c90ac38b04485f7fcad71cdef2bf956db9e981d267915e0193cc9312ddc013376449b9f2ff5e59acfa69ec7fa17f319d254195a4310696e63ad7098501aa37f709e5d65330d986bc503aff68e3350765c90706dba868bfe9036478db23c0363d2634e14809c6c0e846486bc04e6e67bd4cd3c6ebe7bbf01945e0bd74d92bcd8da4c3a9db44ae4f484d724024244190e7b5ad8dfbe43b4db374c4e1658cd4ac22498e6b83875490e56e47cbc5ee05812309425426bc4242d467782fa481d5b79f0c91fe98c366c06e9bcb6c62f9881b1857a41baf874672a8d652039147c7a6c4529fc18d69f7d7e17c8bc5571fc1fb39d832fd7d93dc5896065de71b72b7609f90ea5e19ecdc4acda5e023137e8aa61338788048173bd48e730a611d811aebfb5621cf73991ec4e88fe26ca792571deaef2f6cad749c2882d1fb19e42430dd98020a9c6b226d14e86d8ad14aa796e5f2ac2d1d98a08a55bd9339d3fc6affa305513302a863eb3664e4d0fbbec7d6e9bf46f1f6c9ffaf2645e6421a976d6b00e3cffa4af0a11c6cf38d623189374c058a0a758e7e7b83f1ef7aac592e25672232a1735db6191116621bb3c6c1bcd99a9b17ea864cf518142160b48b959cc0a5519f08b82fd66c030e7c44b74078a9d82a701c6acc346d7932e3a2ef5af184eea6701c584f41ffd64c7c19561eea8ed0b25f3a8ebcab40e3afb07345c59dc543c996a370cedb5f36cb9eb6b3fbc6001bc48ba6b44c8ad4ca549df7fd2490a4bed9cf701561cc860489784628cb13216803af92d84d898f76ab831cb346aa1fdc71ed91b0d7e29068c3d63311596302cc8c3cb36790b9393c2cf42cd0865951fc82266f5aa8671855df50c1b9fe5e89644b374350248a6864ec6acfb8e19fcadf7f22b758821f35dfd862d68ea1c1212aa08e156b4d9d95230a11c3614f77a164adbce60f54b4d879d9d3f6f207fdff22cd5a0d79bc7284985b4ba3dd6400e69d98ef41af7151dc66efc6536c79690e9e36c270163ca25878f359f6a1874c1945a38ab0dd15b76f212f087183f94948f508fac03f8716d9f82327377d80db1a6e04a6bcd060b1ffcc91eadb0614f355880b185dba5c504ad3b0fe41d942a8530e843ec5cdcdc926173a2350e17f4eb91841b98389ca8821d65c9173157104ea12efdb080a2c35a760b4e95f2c7c9bb5d8eee704024a1d87c99708583e1556bca997a8cd5a18140fb30e8cf395d7b6d6dfbf3cd66d7ed4630225217080fde60472441a042a20f3d36435f2e8ef97c854fd43c35289819ca06dcb06f061a8c6996f1de311e04b8f0527fe7577b04a66fbf06f6ff5361ef30b8a2e6241668d8e165fa0f2830ecf8f8d9774a14ef7a999de3c5ff2a0578ad08674b070d2fdcf4601c1daf617de9d81a3f7128218763c95868ceb6796a3dccc34ccbb5f91f47eed4c03c86cdb1a272605335c4f9022b919df00e8ad47e9939cf0646cbad0edec5eb36bb6f297643993e0c35db8d031a8606940d3b522228b5481d7ff96f938d008f0438758d86140b84e46cf1e32e6c7b6fa010840e573402838b35651e6cb74b4f9baaf23d9e93f8a9af983748aa8334e520d17d19d01df673e621f8a5837bd9e0ab1e9c6f1568836b92f3f3e1891497b9c0fca7f9f89a548e6420d75bffcc4a795d57771cf595bfd1c1cd6873e0da7a9930e9f9876708e18c505208e4e8671bddd192bfbcdc53401bee93c6fd439fa5341c2f6e9092ae3f83572bc4c6f3e4a828e705a1ab77bc9a50af577d9a8481ee4dab4562b170baf675ad653386082744798ba66c20b68a87690e4113b99deb0fe53a75660dc1ade5da8c8855699adeefeb0b0e834eb6a12c458ddcadd276a92710e85eb4380ae9ce4eae339c1c9e18a3244655e2eb2e551fedf834ebabf51f139914e7581abadb13f8e618831fa0b988be0c5cb0d03f556927558f589746035a9476be6fe70066160cdcb6d96bcc749d21f37d8674d8c780e343c988072e52a84daf672c0aef96983f2bbbe4777895c6b7b46650c0d2c3de96d1b70e7e0c0af2bd46a8c78b237fabdcfebb67bcb449b642040324190cb6bb80b13d37e55b48c28c3d186d6bbfb5c2fe44b547bc00ec5870735e414c84f7d264d20745b334bc6772539c6d7b2e401b53e87aeddbca12c3179b6d283c92e038274ec67d0bbf06ca97b2b7f097a5dfd083fc5b093c6ddb6495382531bfc7e34e53e5b96587799100c374f88f385ac045b5b12e9641e7ae18d364343c834cd383080a4aaba9050edf9ac4fc23e2026a3e92f1d5d1bbe382385d0aa6d1e34d8adac7286cd951aa20ae34143c0c50cf46ce66e79b401cd8efd61c63ba94cd0bf96d9de672dc840bcde9b7344645f3ea680ff038697e8f9f40a71cbecfeb21ebeaf3332f4a7a15ecac096fe263e3a5d43d747f457e41a72aa7fb95e095a85f9cf3531fd971dc7cbc9e35755daf44216478b03b08de5fe3603fd3edb3d6d98ec009d24468ac456aa456038ff0fc9e2d0e27719cbbb50106646e502f144ab8fc0a872dfbe3a952fce84e8dcfa770ebcff671457daf4085bde8b60abb61ea6ef0bbbff30c89aac793aca8f1e9b8cea97aa6a974d57919bc84853f89b41e5819be35581fe5e05b38b6cc5b27872ee3c68f60dc2399f5dc0dccb0e525175c1b2e767fd29dedc2e01e139a78d6626e84cfb9069ea8ec75d226994b7c43b16c1d404cbfbbe9d931dbf6cf982142f61430eeb169ad291fafa97bf667d34317d638061d8caa80e23e75ecbf410ff472c6567faf6edb8a5a062268152cdfba2b06141e8f9c27bf0b37d6bc4865e85c70d3e3e0f3b0ba6543b65d81cecb882e5d6f8bb2cdceea007baf7283f1a3e3995a30a85cadb9034f59c11451297534c6dbc380b37db1aa5cc5357a5fc79af852bd5a73fda1264293772d2a1cf4f389300b25bb0d70372c61035154ef380ec11801c3edba5b12c1b5da571b12f5031bf60a03ec3f99fd333d8b9687ec2e5950d2fd621632000cbae1b05ff9abb8ffe85f44b35e7b2a3bfa681d2c6f56b58650a8e91dd6bb79984724a42dc25e628d6231012a9d9d4b10cf27775ba48d4961d6069e03e136711629b35a3e688a108f3956c7f6a2da35bb7cce478fa95021339090ca49dd83d209b57a9220156b37208d3e38ca2d68c1a1d189a46985c1246c9d21c38c3bf6bdd0782d48c705d63d50ed43f78aeb9f66dfbf045db9bf0a8a34e5547c336151edd25ba109c91ffacfe5d9298d3ab361600828f897d20f386f680cb3023fdfc49da65d2a035a80af8a5ffa9e15e9921b8d77e35d31c98a38b369ff59ef0d65e99dbf6c29cebb1a850121a087604289164d2d35d3d4d97470015e496757e6e6c7bda56f6dd263e791818e962491a258184dbc9faae75e28bbf84ddfe7eeef0b94bfd6444cd23c93f2428c444662e12e6c6871a8528b6783bbe4406f81019f9454afc476eb95cfe9705aac52e770e834f39ecaf520bbb1e5eedd876101fd30ec4472acd80bc39ff966009010153b91b68b9317b26d85ae83aaade0d1093cce2489d9bad735cb5bf8f3ae18dae2c9d8e1874cd82614012c76e1e869cfb6fb698a0aa83bd9f55cb300119e76e1d3d7afa5cd2ddcec147e1037155dfa5ff03d6bfb6c7c33f692af492128a79c4792e2a6062c970b959b338af23a47a47afecca70b23d8e86a8201326e86ccc25726f2d60bd0f103d9110db9083a6e40156e310418ca027d7e55bff10666d9be460fad2c95fc5e40d6d587f1315ef9c93d2c93c5b1a6c406911764dae1c68b95cc6675257fccbe7ed486e3ccfb6464438e26292fc41722e108504bf28e636c3a84b5bc8420bd8e7a77b20ceacfe93f6008811d2059c16b2b37d642f01fde88339d6fee17d7e618ac47c5b245e7065c1ee795ec663609f202b41f8c870802d935251e73c79c61e32cb53ceb66266b23bb3c71d97dc0b66da4a91b5e411c88455777
def m85316 : ℕ := m69790 * q85316

set_option maxHeartbeats 4000000 in
lemma cert85316 : added m85316 69790 85316 14 = true := by decide +kernel
lemma verified85316 : Supported m85316 85316 :=
  extend (n:=14) verified69790 q85316 (by decide) cert85316

def q116282 : ℕ := 0x4f08ce4ec34a3285e67b9fc7c25b9eba9496a3c4d44a18bcdb08e548b086a77268ca02f218419d02cda457b951280b39f551e3a552086c6438c29b8d6444e97ae9a0b2a220ef697659a9f5b2cefc918c081c47e254bc158ade5fdab12c87bf1f776d70021866eecea80719a6d145a7f84fa284ccde823a110f1c986dd185df45d519f2c2f3caf35189b279fd7737f170d6205c0e1c5a969ccfe451045a7e41f372de497f86db3cf7bb78f2d0286743c3eeea452448df3e0dfefde029b60db36c4bfb49108fccef3213b268b2656da92ea1ef52e7bd8994b6a35ce9f42faa91eeebd6f8094e3ab6a0dfa516caaeb6fa6cb454a0c15d3bbe84db342a4d5720a6f86e3ff47eebda0b9bec999e3b575b0ecbbb7ce4f0450fd6ee4cfd058a10ee6c2d4d84d923fe0ed914da7069d92a07a345cee998966d45d76a495cfaceead9a5c761f293016f2c996cdecbbb02fdd2bc12e95634fc47c935f6d03120f1153a522844a90941ac42ade066d1458dbc01ea4af155e526e115183cf2dde3dbdab3cf3b4bce6afb1ddda8b89a117f67b457ee3b1f762cda40cd425e0ade8d9f025f134dff9e805d7864337c9f1f7126717bc067a6d4490e1878d870d055fca7f01c3cdf4961d625f00446e3b2fe1a8fb973da38be9a853a8243a9408037911ba866857e083c08a237917d5aa3c9d1493e745ed77f0f1efe3d8c0525dec52f7a47a5724941e03bd258be92fbf62356a394e603c1a71e27b11c02f6cfa1339b129fd9c80c2f40e151fba2a377abc71f11f721a9cd45fa111e829fe367326781228151967c3f3f4c2102a3a212b7993c900a187ddbdd4246dfa6fead0ee1dbe83069a9d7d0a036a93c19dab5ca70d9d403c327627e5e1557480f4456d056af40e6dc07b8b78d29dcbc6688fb70bd1c93b958403d73554ab8b0a20e257124c1f9a85dc9942c8176194f78e0f3dce168403218b54d7fcf78c15b6d7e55a96c4033011155726e2d9794f6a959008ea83a97cd116f5740fba60c63ac7d08e81fd8a6ea2f1d778a76456b7701e7c8c03b95dc06ee599e77b6f410ef11fd495b5b1dc760b0125ebc75976fa6db522579fba3bf69388e407e7b0585dc7158a16eb1109d4fc28e8ab48ca16eb3c2d374cb86201248aef8c01f172c4d983929dbfa5e8f6ad67dd45a82e8f01df059cf1a8ca0aaca5ab833153801e175c116f555e27e1dc55c16019ff3ad3774baf31f6cea15327910405a8e2ef1bea5ea991f7d2754ebe09aa27a3f69e1a8bec898668dd8a9023786cf3577cff998c0a520fa0d6ac3d6412e8663510061bb37708c50d235aafd919f0275a80bd08ad511e55e40df12f2261a9c69ad79cc9ee78f2cf56136507294ef3fa9f7ac7550e8b356d8d6f953c726f4824a97d784a3d08f2f28d56044bfd7d7655701b59fe2e083d85b7acfab6fa9837b3a9d176f0e54c86279dfd4df088d5d330f7ee744d35c5552073d8208a2dfea9767bff3504053be23f95c2e0c5603277e519efd782e8937603174b10c15c5b29a4c0153c63c89e60c9369fac2ee7a537d203d63365db5ec02aa18fb3a6194eb56b2cbc10f3876c74830dc61dd6f51688860b3110b9b31ce645d0fda49b30b5cdc49d93e58ad4c5d028564bd910ed8c4d77d33e4a92b925512a1c4980ee71a25eefe664b45f4c197bcd1eb72bf68701a7fc1e973649f3a1cd45411f4a24127e5de1f8e2fbdeba8c256918a762d4d09a46f341af2fcabb5903e0780c2edccec7473c27d56b658331aa56e3f95c119ebc7455b79e907d1eba0c578cf2ea0a56d7a2ec698e3a55e35c5106919c980df820f5c3e9b4f150adacd2aa927eaf2a1169d706ae54fbf9c61b7474ba846017d48925b22ec32e8470edc4598d4813527ad323e80c864fb1d4b3f4acd52836c6a8afb32bdfd9194b41d8484da92bfe9b314999b19ccc9a2ef924ecd39a1939620be564586ef133ce968669eb356b3f1a37192139aa0556c63b0df60b2c10cde3779a62acfe6c2147656ce8bd42bd0bde4b379897494bad43cbf484b49c3b369b10204953a979926a6cfe302cd3dcd060e2d2e52c540608d1a8f06d06eb4807112f7ac157d9628bdb1ff0e69eb8b4e3d06087cf7a080aff3d5d6ddd1311ed39c381749b2efe52f24c5241db4f462927ea7ab2194a8b3a4050de103c73c8dc9756d4dfdafb3d209211003bcd5d6cb3db1ed4a9c8831e8f75d768bc710eb2ed2c99520cc5571037c152cad0471c1db89549ce5a7b95672db7f99fb4f15cbcdbef91b948d3a1e0a07b82ad2576d5c5cb8ebf6827fd9798ee512f7fcfd680228cb9b6f66fe7699a4ca9ec542919187d7e9f63b7ca28673ffa0d5b946e834809e4b353fabbfe9a0ed21d488d94512d0132333c3d1bf6a0e018901f3497f3c7a8ab40a78931f346854500811b303e10ceffecb86568cec5ef2552b855ed27ddfd01fca4926a1133265521da4071f7c79aab661fceb04e168bb91673f697821081e22de53ae4778136399850be5212a26beec6f03ab674c529959737865aeccb46b652833958549ea910a1c169b1741405fdb8228a896564470c77661473636550bcaf804725372b03c9936f6ff6f2df5164d2565dd579f086687a77b1aee10bd0aff5d6d6087c84db3ae9f6e023f57033bd3e921ebfad7b7b18673161c32192913868dc2cbfd2ff6fdca0c2a0aa5020fa085a841f5770eeb331510dc6fdcd9981bc5abca547cad8ca361e8f0aa71ff12733d39e516d9939fb7eed87edf7eb81514930c5ba6730bd48ace72f57b065c6ea12fbf2c2816821447ac21742630b4f3d026b3a5a30ec9d23168ba0e27d98fd902d14ab5d9c6bd6436d53f54a90ee5f2cbe32ddf01bb84207acbce15938f4591fca0256ef30bc579c1233397b60e993bdb778fd4dcf0fd0d2843115d8c7887c1c21196e949ff7a7f0da63cde08d6bde7aaa3b6f66678e8d31a4a58d52067158399aa61ce06f2bc65fb59c1ddfc890160bd1247bdbfad0ab05bad262f7406580b0ae3923f529f4e93b42b16bddb5cd758be4f0358f30b3221e7f9bd4594259e6e87510da7839fd5cf084aa722e12979535fe0f1f35691510bc275305d26598d863fe479829247a9f11117ee45402633200435a7c3a697c6352effea68bc9f54ad684ce155abcb62d5fe1350367280e060c933d64b76d1d1588127af202ce45be794f85e7c656e7ef3267c5d0330bed73bbb05362352b20c51fb6fe8fdb9f5ccc2db4ce385f668a2f92ad74a6722faaadfa65b34d407200fffc84c8c64654aadf646b171f8f51ed024a15c848061f9dd6ce50152601b1cd8e76b6e7ed511368ee96bc7189c0090088fe599a80c12a2f09405389a0c212c003f51fb91de9129018843c7d133ac40eff02f5e625b2dc57f5352ae4bc25589d19f3b8a47a5e44cf2b02db747c45fcaa970e2b1a92c592dc1b9a5987fa9aee709111403869c5ee5b0287d877a3614143609617331ce7e7c1dd5306ef50028185d57ce3808595b8bf736e1dbe712a896542e5a41d4efa6f108cf90c1bc63759e258637ce227ee3557cb558d6422c200f3a7d37e449afaaf56ff4d0aa9fe16e993c1aedc9c1249a37c260413938f9cf421c3b0ea26407b19a5ee699ad3ddb1b1a9bfdef639a8d8b9c762b917aa38ab8ebb81feecf6d2c0c2a44724aac62355ae53f2d7e83ac097d1709037b16f91d219bd66804dc27f73ddd32c9326e2babbdb0383ea5a806fecbd1402b34e9fc02bedfa8ba0b8e53a22aa7ed1ef94ea9b63248872a087b58565faedbf62377633eda9dd4a5352996369c72822dc40b5629c0bbbb2d6f3949e0fda810615a729c5705f0b5a598f2abf790cba1300ed81836665a53ba261e55f236f13f0d6bd6b7d5dd544033e37ddcf1d1b4bf94fa2ca900f0f1d9aa047394996e6598f75da6e02bdcaa96da10a18208352c7694984cd3b944dc915a60595d628ecec37afc9c0b6aa2784c0c5d2f45c7d282a3d5ac7af21fe5bb39d057869082ea0e6abb445d7cac808441035ff070c3e5f67e7a55fc18a425927d26adba0a4cb73ddce3bd4c2fac1360a790c72f8f115f62f5cd17bddf1f32d7014e74ada5a4da71b356efe858b7078d4f2bba7423742e9d56d14cf152f33f97aa918aad56130c26c4233355ac401949cdabc30d4883ad1c3677767e672288fcf6cb977eaeb64b1abd061cb07c25f1ae1603f043d29ac9461d299a6d423dbc54003f351a77833345c50a181b0d4c5a00bded41f382680c2d3d272ada18ba09409cadc8f20c957a7b66a2636d2e775c47728a890fa44f12c17550e980f883084c8be29dfbe5d6f3303e5577bcf0ca2852af13dee5acd71c9f75ae46485f9260a44f880fc26d7d05c720238ae4dfd8cc01cb6f4b9c19be8160ca2ebadaba032880cfcdbacfdecc9b344aa7bf7264dcad430054cf08d786febbd9d4aab645f27a8afa61e7a1c30f0a794b1507b4f59063bcc9b5e0a287c2f20e525fb402f6f93bf7f9c1a5bd0e4285a342a714a0dcfbb8a3a195d07c5544e32de3ee8c57914e0b7dcf8856cb023077985a338c2c0cf6ce0bb0815f0ca6f5d8114c88c132135466702f392679eba6de869395214777b6b9d86275b0de0c7cd7288ded4dfa2d6ac83e36626c144da51760198343879fa47286229e00b4b0988be2b941c483913593afc1f62fe3ae20dc227b13b6233961257e01d930e0e8da3fffb4eb824667e87913f89f3db01d3cbf10d3b47b7a73addd2a1af4b076be7c67445a03dca8536bb52d4086c12e99e923a5c28776834716fff6c5a86f716ac5db667508f438dd8c2d2d7d7bb0f5b2db75fa93426ed7659ad8d2b87940ce9aeb3f8c189424ec1e4ce14a4989cbc75e7183fa778d4a33f3f104c532bcd7cdc185aa00864e6201410cca5d213c110aff89b6e53489c9e90ae7b516b1e9ef399b0fe59939d3cdd173779d207e785bd352ad7630ee43c3bdc975353596aad58e02d9b13595757702a2619b584d54a48dcf06a7629d5b7298d5e21376e5c4d736a7d2e4328a7cfeee6b00380bee1eee94d967a2e6663f174f781f12045e5aff1f44ce424771d553f9eb43479d82e83589ed9bc8c8eede5b0a6ba6aaafa8e1b76891e8378f65a19ebcb34a158d1e9b524c95e96e6a129bc0a43611b65416c03819232fb5eebaaa107a9e8c7efa154246d9dbd45ca5be758ea7f4e68316407bd2e2c5cd08ab2928b3e7ea9c9a429887d2fcdce7b393b482fbed8a025b0060d0f655519ac157b289034a7ecb2ff561e4f04cebfa2c33e383272c748d49c059c781ccc0e381851675afb089fdbac59f3e189a0e048bcb8f0d07ac664e40fef7d512a4972080ce474e6b192f28e1c5a567d2a0dd465c72becafcb63758a8636d36b830c7ff01d72be65e023c739d124849b702d887cfd45ea4ea5ea5081548b891e17ccbb3b030c3adc40459bf4a14e65014ea689d1c78e6a00de93933212be09555e057895e63633c2807bacb0934340fea4ed6a8014aaeb66e372f17f1536d0573ebc1c3947d97edb740f77ca6d565abc03597ab8c55ba9abc5161a1986585510a6a49c4743a0e6ff636e609f11adcfd3400db092f90da8c746b3a3903481952a599a0c8248448bbb44e1e97c8c209fefdba1af115a340c9ee0d6eef55f4864fd7a56b0a749cbcbbed185a61f8be62d8d2f53a1263dcb8a9235c5e9c27eaa950bc2e30383faca51002e6fa21799775cf65b9e6fe0cdd84433589acdd2ce15893f8f131898c754afa36d358aeeae4e753a71cdf3e29904b6825695199b8cc1cc6bd8d0902acbfb167bd429f5185e16684029373dc25f855b64522d0edd6e9523099111b1ec5566ce4ffe8512a9453655fc19e0ee66a35145608d16aa5a167b24320335f50de9a79b48a053f1e0196d59da0ecc7c62e47e81f76df6fa3fcfad2bee6930126bc2a35abbd64f6f40ae4501e5d8f8bf28ae25bdab16a6073038a0706f9c2150dac32134f29b0716bfe6dd607199bb48e2b655c0a0c09c2f603f22f7ad7aa8497385dc51ae6affc2d15254aeef4f4f21d0c0256930963ab31ff59693e4be27c9baeb07d99c5cc0a9ce95c78cef658ede000f980555172ed423dbba23164cdb0ab066b866f0507007b170c63c503ea2567fc88e87a5f8f0b13633d07182e3f64429e9f6516f2bd016b0215a7aae07c04bfbdaa20adf2e20ab7728ef874790314d530ee2738d6100b717c1f5ba59271669da8ebbf61f8f98830e869b45eaa4634da0f9c1c2edaa06a62650ffb3f85e50a69ea680d69f37d2635a7c81190ea3bff0e6f8004f64c35b7c5b0b730e0f6d7650a975710d00b37f4aa9be7012194292b74745a52add20cfbb6d5a292cf659d51520b2d3f974d288834144fb84b9f27640891f284128150f5f3f9eef9437ea964ad82e5abc96e3e53c0034c408694b0ca30ec36553179f16401dff28c6548dda8fc411bb72b8bf2a55247cfbcb800ae3f18e2d29b1d35499ad8aa0f33162a81a8187058f156bd0daeb5e4de2b528f65cd8cf9ae504f1fc5aa53afb93298a374ad84226af3d8e06cc9cd63b70638bbfdfff4a98c3cf8ee0743a12ee46639314a2b0aba0e6dec90fd9a1c0f219c2dffc51790c75df84f8b4dadbdd320e22e531ef65945d7541b36576de83f721f1898ce6f496f175f5b136c1918db16185a1779e2559c838f1ff64fc7e7b32a9c8972e2b64780fe7531d10fe75225e17c2f6fb5706177b65768ac21d9acc717a114167c8502af09840f17c05acf9cd962d445143ae069a9b7ddf5219f48350b9b5ab5d8e96e104d7cde278dfdb88c37c3c226686d63340104b72ab579a277030deab9a5b348594d23a74dda45275ba5af5548d0e7902095cd1220b2f0f23a24cbec2757de7c5b3e16633cb230c193291814e484a1ae52f35e79dfb077f77d8e0e10114e911ae0e0467c234b68d3d052112236cba32fe6fde736c946952ccb9b8544da22938fe56669c20ac9a4bc8596c28b665206aecd01d5027d921bc283e9a1badde46f55b194582bca3de865e6d9380e3cfe16ff7345f2a5af6372ada4c8e6b472603d4b0d8a6a3ebca7a1fbe05c477907f37592b070d4ea915f814cf990900678c3d6dbdfe07be1f158047b5d13b5c1f3bda8c1f0031c3ba1b9ab74f2c2f95929424cd11ec287ef9db6ea9096ca1a83c2c7b36443c3a1d776f5bfdecb12f6ce6c9ff1baaf786fcd5e4bbf9d114ef22ff2aa95cc2a8048d54ae2ade8eff9fcaa2010840c7b9a4479a57e1637dba6633c982e2b2bacf4600cf1ab22cd4f1e5928735f73be9a5bccb5e65b30e716286e925a154f9adadc4e6f9eb72a36687a62b74f5b93dd0afc7317771469a403eede7fe73f1ca7265b45cbb40eda3341847c30432443d913ff3953ecd6688b08813916f90e963058013af65be89c360d91e114b64b64b3782967c3ac3878248924935b671b4eb25dc9dc6b7355f0c3b8ffd8f19a2ccc20866034d056cabfa2a7f7a0251ab806278a3e6ccaf6c88fb37e9a9ba16027214e8b3f2b6b12bbdd681897a193d50c041cbc2aaaad6d51dc0aa1689275ce6c5b1d69248b6a07347d0611e65a809e4d811bfdcda3c728280b6f9e3bd7055c67d3223280fbe0a5a1baf3860dbffb31c9540a7d5ba88c0f0368b79233582f28ec654dc29c20ecd74c5781f8f82b3d1ee86ccd1ea363dedfae64710a9d3774b677ceed408e1ea5a3c3f6077633534c089a5a9cb9a81bed7dfe131ac234ca4527568d7c35a6879fe8a112b5b31cbf3fcc2f3c2367b1d09470fe8c492cc19acd706ee0d449f02e82d2c3b82ae20a091c1b295cbd1104d71ce87afdce6c41337e09866be3f9fddeba5ef4774c863990a6e84ac3ff409adc7f293b3a13bb3c731178d0982eb43c1060cf7f
def m116282 : ℕ := m85316 * q116282

set_option maxHeartbeats 4000000 in
lemma cert116282 : added m116282 85316 116282 15 = true := by decide +kernel
lemma verified116282 : Supported m116282 116282 :=
  extend (n:=15) verified85316 q116282 (by decide) cert116282

end KaneFinite.Rush
end

/- Source module LiteModB -/
section
namespace KaneFinite.Rush

def q146844 : ℕ := 0x5a56abb199c45a369b48ab032f4c988b70eb7ca780b382eeed2e80d13ad450ad071f858de011a2e4a00b77b9eb47f09b6d512674c33fa2d85fc11066052c41c4233ba89c8022aeaef3e921dffd8a299c62be912074f196a7f232a695c4cb43c182904ba81b09a7c4a07191d19b2e006428837815329898a9cc3622420bd5a769dd2619ea65f97e237fbf415078b86e2ef60c3a47a0353843ffc747e21a60a3a37d365fc0c672d8bee64fec04258ad30f54d2da0ae5cc74b843beeb9de876c5b81b9f91f3a79e680301a5615b6f0f6e4f8162fe6aa3f0e9f02447d6705a07a6d42c0c1118b83eea250484511a9f57ed6fb764fb1c6dcf1129d7bf535749bbcdacb8510727b9ad6ce28d96c33e2f2e4c8e8e80a037270c1ee93489dbda6bad7e8638ee0ff34e9579b805f0ce995e4ceb3b78e5942198e96bc71a6f145855f8060a219525c5cd3f1e2af606b7961cbc96f3852d1bc6920efe14b5f1288b8ac80de91a8dc7f3f043c0c35812a05f034145bf0234c7d02c5cd0b0e1e264e26a19b2b3352925543b2a38ddca35410fc3da32de3e8ff74bfb9be0d32d5c9818de1f49b08ed89c2a613c4f4505a91eaf6366df67d776510e2e63974dbfe19a89d89993e32fa56b92196ece1197b4673533dda4b094b7c9f7afd085549e0237bc1163da804ad8aef8d08f60f7ead18919359274b64cf17e43af155275e543cd2ec4c0754f5a411d335c745c82dea47ca914a89a0d1125d964b54d508dc5aa8eb35a9b19d868508d04a932b42e695339a0d9798621086003e1adedbbf598f28139fc543ea74b5a5ccdfeb99d6b814800f37b38282b2699a42e4cbf4ec243b0e47a787f139dfcd49810958d0116f2e71f19c4d560ce556767e7b23ab9126d09d02fac5f8a9e7b61be00fc1ab2b10351ad2d762cafa9023b274f9d11c83bed25603e36c58c0d6ee720dfd0331e4104cdb0234a167b337fe5d560b36c848939c2abf72e9c9ed291833bf3886610348343de2fa7571077eebddf6705a5cd39d83305534fa9ea2a2651b39ea756b35b33fa46d04c6e98ab3672a5bd8592b70a939147978ebd333902642b2597ba158da81153c548e0d0df975ad1c07f06d424c814ae2372aa2e15ddc791a8b6e833a83147303672c2e019d905f387453b9de2f4702f48d957eaf707295dec8b40dff3a1315a07cf13cd951f596b7816d483ef4d3e2c8e471057fc527e981e57b9f38bc87349d8128a1d6ad5347af27c44ea3430eb59e68bdf12a1173b3a9d2686f38a92900b81048bff09a9b66ccf8228d65ec4e1dc95813159eb097e577fdfacec8b3990e894e9c521f78aff9408c54a6ce2609fbf5ef80e998e504f10134b1b7beee143dcc305f52c5aecbd3acb67c63ea0dfa77367bd9ae0845eb0cbd18d1ab5b77da770a1f9fab151a6871ca39e9ade60c12c0c8d0e3f77096ca26eb760989011a771339080cabd3f21863b6b14f45c47ab6f6a9c163af4577f9df12434afdf4454a2462eb0e699f470e78975e46bf71d2b957af1d570ed6354fcfd0f10d64ff7a8b2477cb2d6b40ab34519dc779d5e54dc16b2bd256d78b8d39fa53c81db487fe814d0d18881cb3e6b27d6fee506d5aa25285019b874b610f461ab2ea8c92700cafddea2b57df99d4db139ac4f8dbfa4f2f26d7bcf67bc8af3423632e8bbf5c742272e2355f98ab0592c81107116a540aaa0c485210f90259232e255838e872319ef4d72f8f98a4667e364a8ec4d95e8be9ca8f55c93f491c87be33e80d6f632e42e8103c837e07c94c56a2b13db6fc8fe8e333f5367d1d94c9f36bf6688a96b75c34a881ff5cf791b5ec71e0770cfe8bf23187a6626cac311075bce3bff637be2ee544ca6eb6c36c8af48f91c9b9a60cf60d7426b4aa755e8a71d7c45d1be984578407964bd332c89ed5ac624c4523cfffb2c3b8867bad4367681df1ca9b79d8ff392252d25f6f422e4dc01be8f0873cc12ba5996b21f1cc89e6192bec49d1373cb8e25f734c36592e73df5e41f8f3a473c69299966936066117d5a7499a40a277721265fa3ef00edefae2905fb74564e2a97036c705bceeabd76ae923e273a66089c3d956e958b3dc095fbc1bcb572494c97c8116d4d5be4395f2ef592ebe0e71eb5741119b35e088596ee064467bffc89a510b6a3f22656b2978b48175fa463212bf6ee0d9b576197738cf6a677f580d06b1ad485ad618c9368d60a77ed0d004ffdd81c365494e225261a86a33fa86bdd8f536985afa8817503a42dd18ce8c0dae2a182c5a77ae6f5f4d9a68f7b91b193c709c9a9ac54191bf54d97ff1ed8d7188bdb1f134880f9b7b273e2135fa0515dd6d779e54f4c21f759bd0732b4f577917fbb89e0be40d22d8c5678efd8263b4e5d37a0b7f99f1f1410f92cc96786cb6726cf6b868d13722b21d9fe50ff57a8d0a71a6a8a516fe4420ca97ab1f6fc3daad00cf98d2d61f4afaebbaf60732e39878b88054e47141d8207f5a526365cd88346ecd3a7c40e8b946380fc90c2505efed66e5e8ed5500228cff2f5b89c73936f01d792d5dacf5c1fb4c4296b39cb633f28535c29761c7e51f1024322a447083f423ab59a74560574c3bb04ab21b130bb13f3db721b7a0ffe433cd23789b158924e0bb170741e74ec9483780ab215cc156c74f27b874be38445eaed5e1f38d5585ea3ddcd0245234193c7db3f49546af30513c3baacb19ba39502b07d0619b8c3f576eaaeee52e90e171cd1c938c6fe716f4453577faeb4f229b5a062dde0a4e7cdee16535c6230c908477597be9b58c7865cd3c7952eccc88dddcf52370b4a94713d72727d478a93ab6ee44bf6233c3ec1006674ec2b5ca110ace3c59f349eb10ae5160449dd671fab5e1ea1d1321240b7fa2e3e74c6a117a8ce69076c95addbea80efbe575791b1458ba5c2903e0c5f13a2a308d61cc7bb26432a2317618563ac1eb32db2732424fb2c3c23293869af4592fc86dd2033030e9a503cd97f9932f5af8c3e5fddd132c8744dd98f617d0f56af8c5249d73f151d515ff5655c1f64bd66df33e09ab613b7cc2dd78e0b36557eca6c21709a4058bd393ded3c7f998885e59123a0bb59f08dcc5d17a4d8443051ecdc3f656de1cacdb3187f645fd0c2ae523bd1a7ea3797e01de9589b92d7ccdafee2da5fe8ea66278907faa681bf23f1051cd29d3d44eb8919c9440eab47b2cb6d850acb6089059f7cac87edcead3217af1d48997169ae359e3a15596a2508ad858dbe60a2435dafc7bf9f6656c6de2d5c5cce94a6502bb89cc164daf15536ae7ed3fa6f6d896a10ee0957ea68765ae15994cba1bfea09de590924022dbe9efa570163321b23786a5b3fa81f9052e7f2ec986c859fd97b40b7e9499a8b82252f0e184874b474e0770c6900d91fab1c78731364c285e5e6ddf5a8e8f99145a0c09fe276ad6d3bc98a102f7114e26901717b5aa31a3eed90ee283737ecc70743397a4398654bc0e7a243156617e204cd2966135e8437027200e5a3dfdafd317acbd8b8cb351bb7d2186437ed38a673d4e7f62c1e6d5d38386d15f16fa3ea61fd52fcb1d987b56869ec4c651462b1a6b9a094deff23fde33558c55302b8fe606e33a8ecac177d4f5584caed49d68b58b75619465a27c85f437f01ec619e14a2b4cd3d0ccf0b9f138de3bb89ee589014561ecbff9358045e42862b96d2d96ee09dd39d88a58860894c4f22ff847ded4dc2f48a40df0dab546a26a0ce21956dd0f2ded8317a0ca7a90aa78e8755d972beb3792925b3c3957dfa1a5197a68a9437b4f406039c7539fefae7ccc8633e2e75136698cd415158fc2a9137e2a725343af4bee0ac815c57d07048be7b465ed93da13795b2b4f01b51675586bd2454b854aa9fe6ad7ba6c64baeb26fd1cc5ed641420b7aebe52c9360108105d2b9ea86612e3bddcf938b4910621fb0f5b1ca5e3183d204b34d0aeaffb17d1b8702012eed116e176887a2c7f29fb33c64a06cdad6f44bddd3426e27e95581e2273933825b57976b9426d088a00d33e4d1e46637b09854533330844f75213e08e4df35a4807e985a63a4669c1962609374ab0e1923887fcde3ca18384f2a53ea7471475f5740a997d51fd2d097a7fac9c571db7d93553683faa03beb141fed5d48ce90458fd6cb338ddf15964926c23e793fbb90f47889acb994527466c7d68030236a07bde44dbd97fd7f1c012b390d14cc4deb78ff179be81fb611c645178811e51ba687264b90086f1f88302bdceaa281ae32bb6392566376a1d3eed946085322e59baeec77729506172f191b004edb31f76c3d9cae43de6a7103c2044658c540965d1ae8b4c2f328f59fa7c2521d19e975e16fce6766a17ecf9e618b6a5341f02775ae0be6a1c8997153018c7f4e2a7c15af486bfd3a8028f22a301d35c423abac425f44c16d50b68c6d330a17c84106bf0608b87daf2279cb3e0218a4a18bbde4d28fcff92e2a157143301445eaffcd183d9405ea898cf940909edff0d87615bce4ed00f9a878502877ac16f5b547a70b71baeca2defbb2ab139c5ed5c3c6cc297e6c5abda4879379334da744e3791856a60791a95d3750ca09e96b7c04554a2011b7c3a3b252cbe200763b296eebf0b42d77d85838686ac30b8d47c73814554086f601c7cb8f0438af0af589af9cf11054731dab1411e6b9c94190ff6fd4960305056fb38e4870a3cdcddcc7d99fecef00efe2fb3f9e1e3ae7153e083cb8b0568f652a831e015a6513801f30df26dadf679b43cd5c60af9296dfced2c26096c0998fb9c06fb3c518911b8854cf8c8813986fb0f15bac297c4e3097e921bd38c350a4ad90edd3e9069484bcf1e894f074baa090c6fb80416c2f770128f9da98cf012dbe82826e839909aeb38b0a31ff6343a9077f6b34e0fa3a4319e57bbe4af0b34eb77a1954dcad9f39b4fc7dcfb87d824e2e12b4a32ab6864c0fe3b4057c7de017b1ff742b2363bae4e4ec0f3728cf4882c819369705638077419378f290e8ec3ba7d0c47b49614ee3fc93567e7257de7fe2834e2254e3c8f07d9084388c2037ce8fe3772dc88b8de8c119f10d12680df1f90774a06acbdd53ede1fca4498521f87fa43914fb6183295f030e214e7d458e18bd7e14f7da6332e508658de3e0e3aafa1f7a86246bee8eae04ae6aafefd8f8da22d72796fa24835682efb740fc37134c4efb9739ea71d4434e7271802456d4f91ec9ffaf05b7cdcff85d9083d549fbd7128793b8e1c9f0c0460216a94e2a9c57514649dddf187268c592ad03323d496702460efbaa24334a356042b73ee7dda44c5b3b4da18df2344f0684e98fad463ca027a77dbc45894e61d0aa5b24c579866964d88ffd5da091af910dbe18e9e8db295852e8ed351094dc30cdfa6c833109ae54acb112d7b4b96dcf88a5418a5951fe4343f08bbf84437455b1888cd5580fd4e2cf481a2b55a7a6b9a203e9baa5ac5f8d18233dff20b802f0588365eb4eedbe16724b2234f65e43042ed358d4e125374677b34dd554c735784c89d5bbae0f4b78e45d5e7ea75b3d61cc8bafb88342ff4489880e513186b63852252170469e5a5bc166da40b7471f2afef50050a1f72539c235b838957862dbcea90f11683bf2b00ea1f3633598d127fc659bf9c073fefc3bf76a20a1003c127a5d3ccf6b36cafd32ff23ebcf78fb71d4cd567ff0194972a5f2a6717dd9e6594090c45dd18a21636c87edc9c2b6b9018e0054ef218ecaf3cfc6d70db96821468be130ae5079ef63fa70889bea9934e7daf2b3cf8f21d159fedd3487a76789315b19cbac732879bb39a9891d955553e3299090aa89d8483afa5953e599415c2f8d1383701597a739122e5a3ccf432caf4403115268028779e6e31e1d2d9ef6706a1869ee5f425e6e1eccaa777691411ed088b33da4ebc2895561619a71b774027097bcde91fbdd8a2cc2082538ca6c285c59ea69d6f7a247d10bbe3f42f6c1441ef56b3e3b41633b89ff4487dff9c2492e70b052deaac8fb94004a94114518cb526a667066e15d91af3f358dbccf5609277ea66cd1d8d2ecf9eb52937b0f7740b65b795ef2f7983552d8f655c6e04dc046c4dda379078039d75aeb9e1cfc8ac6fd31c2d85ac4f729d4a65e6529f3a633ef72201c0df648b198332a27e9913601447a6c6b9d077d2fbfbb9020a5449471d5fac4d0e6ee582bd8d5135c19d1e91509f9bb05ece33ac15ffe7c34d9bbefdeb538944f9c703087aaadfbd3d4ac7b213b0f6be920e1fe9e93f77a26dd74c39c127b617b02754a98a24f5d2777aaea0f6580de0612c9468ac2d6b6f017429852310e6f4c58be2e3ddb2e31025d7c36d588279386d82626e531c74e47a865ee060b4f58c28321ed744b45b832d917c269ed5489f67dd3abf1301c1b41058a489ae914ff76714ff4f2713a81eb319ac8e29d5793d7dad4c6443c87ee649901780755f260822dcdde899b320930a924974f3f5c5df8ecfa8dfd1fc42142349bbd16c02ea55d804168341be32578b2f2c1a6de5510d36bc29d6b02f88090cc723265fa4af3b9f87835ad07e36704a18a0c0e6cd249aecf59c8d1e2f664ef88885f984446e0e91d41a109d15bcdbc1f5c10fc4ad98a5c562a550da6085d9e65b95193985900b5f53c96e4a4b942734b7c0da3fcafbbeb1ead3b873fedd8f7bb6cd324bc2940d0433e2a14c3d2a567a8dd70c1b5f839f5ba4b219f593f5dbd8a80336c584dec78f0f8b8af04e3bc4cab7d25137cc2f5a4d10e24e006d011dbaaefc8a3a50a1d4efca536098e185e928cfac02cdff053ad2dc9ea1256f34a07dc2c9f286855a5d97221902267fd2bc35c04f810d442a5320045175a37d4f209d74346817d9ce68bd9bb6af850df5bf73f7fa519e09b176afb34367b40b2567104422885ce88a0c7fb3da4b881dcbca6a0c3a8cb925ab89334101698a296744341aed9712d06e4325937d9e62b3983e40ff7fe33c7af6306572f73f96e4f0d604b1373054a3c2e4036d12a4660f2fcc03c60eba9db15afa7289081b8352b5236b88249bd986c8f98e8562360802b340f0308cbcad3c942ec2341e719c4d33664b2e1cf289634bcf3a8140639d532ce69fbf6f10ed6829f043351eaf5b4adb00b69d9885dbd329435e96840fe5bf88f074db8cf0e0c128aab25ac0f3bc0a98b4b647cd049e7c11492ae17504449fe028f32d6577056500deec241a11627f94dc4c395eae0c021cddb530209866812d9e97eb17e5a1181bd589923f4a48b063409236a05f2cddf9aefbaf91630f83eb8856c6993af0b08f5ee53e6bcf420e283f9c37c0fb9fb26ed3d94070737ca100882ab502be07db52d077c33421072ce4bba901fa8448240b3c3e37b3213aa6d8d39022e96d167c659850f5324355de1ecad86d37f8df924a739854a85a0d18069176c675089d0fc7816de1d16587905521472fd16be2bf53b761a1d4280c5fc2b270a6d6a9f8440bab3da79aa47846547089f22b84ceb50e8fa574c0006ab5f30e2d82d8ec18aa7a9b515cba8a99a4d5851fb0dfe9a7698798345e5fc5852c0aa2fbfb19484b9aacef5fd01d833023c50e0f3847f04ca6773aeb3a143a9ff81fb625d3937a6d1c4b4ad5120aadbc2319549c609ef03d18ab361f575d428f65a6923457daa9830ab5159ccb84a26426644d0136fa10b08afdd0f4a52288c4496f1ab0c91f10fd1616cd9935e26cd5131d7bd056546443c4fd2f1efb6ec7595a35267310e478b0cde62d7fca8fb39538827d4897b5e302717802de468e84fce3a5c21c356768f2739edb4c0586cfe
def m146844 : ℕ := m116282 * q146844

set_option maxHeartbeats 4000000 in
lemma cert146844 : added m146844 116282 146844 15 = true := by decide +kernel
lemma verified146844 : Supported m146844 146844 :=
  extend (n:=15) verified116282 q146844 (by decide) cert146844

def q189477 : ℕ := 0x804827bac58d5e65f92638e499b17612a711b66d11598548ba4f829ba80d51016ce9e6285b8bdba701a889cdbf67069eb7b154978e646557b49539859d705c05debfa79bee3b897145fcdf5e21eef1eb7cbb253ad2f433b4a9287b336571b2267a01d30fc2e60b43d45501f1a313fa4d12894a7fcc96ade1a671e52e013d3c4fa1f28c00fb09de0cb6e08afcdf49e721dc8a1115ec433988f0d5575dc2e2b6e18d1a1aaded80070c45809aeda055ec7b654ecc99bf0e71e610d94b4f41b0544ff59e37f3e7f3681cf5fbbfcfa51079b956aee7ae07e542823be46e23b45e977cff9b47c34d569a26fe6f1ede0efa955ac453775af64b4f9dc2e2d25f6c259e5485f659ab239d81a5f09675656ba628c076de4a448e8f5f080ffebcafdd65c130d987f5314c023a8d0738117083602518abedb3d8a242bd8714241b0b5088ebe84782570e766c07588e8f8ea4aa7076c59bbcccea974df9e9718ee31f0d941571046ec8f46d77ee4eb8ec3cf0553ad54235dfa133ac908e84611abd5ab1b55c0fb1b8c280dfd64880c764e1e076bfe1d7c6ccc68073cb0213c77120653d234c6177ebd7a708d99835049e0d00e22384da0f3a841794e5f82405d8dfd00cf99ea5abc1c8020f4bd151ece41695759b7d7586032df9b547b531a3813147f6df72cf4b8fef9c3650d0aa3e36e78fa0dc588dc5c2ac4efcd404db46c407e15b62932d55e272d9c9d692d5d1df4bf929d0d67e0d62ed139ca40e08618f72afd4a01f2db3d96da705efa6f758ff41bb9bac4fc3ac00556852834b96affd31982d397ac34a2fdfa1353ef638986fe7eb35f1f0de5f4d1027fa66f000d80632dc233f2c1d612c9c932a99a4a5b23b9cb3ee4ee3ea20342d0132007fe72e76c4de7f3998f758d4bd454cc5c5d7ef702749e2989f2d2b9f3a57596aea2a12576fa686642abd6b43e171d22c2d2a2b82db65b0efa1a6688cecabd53f947d43b5531bb2eb4545c69fcc356ec86b5b93c646dbe6f4b475703957329fb3e20f92aabbd2773532e27b10290c32b245d8cef525e968626e565df42007f3d14b2f0b489ddbf8b19cd2a1e0982bf7a17f7c431053ba0e5be784a87795a56132243833ab66704fd1543dacce6e5268853875f1498c384c0c18ca448904ddab2e8d1ad1f65a570e1c3471196e4484b6aa1e76b4d880b8ee3ce20569bec386b885de47908d1fb07f53f3a794e0b0696e8ec802509e362c3e6041964a9f9e09c636b6e13b62cea5fd00d0a8ccb9695804460cd0dedbe00cba13f34fd2c705d894b11e1f788a56c60ebe4b16ca2227361b10c577b30e9ba12b464e9e40e90113b67095a3f6a1e6489dc08d2faa07e339af7257aad21ad15d2289bc9ef68625f7633f1ba56851686637b1ef7f1323f9e5e534e3bba352aecb27c33b969655a1cb58be7d00cd4eab8c11a61faf487e34a719a66f23ba1fc76429df52b6a60fac5c2bebfd94d5157fdabd0d7d893484b45346eddcd4a4fe662a470cd6bd2074a55d045f2372abff67d1df7f0e691376d3881e2c5b85e8d36ad3e4893bfeb09ddebb9b551336dcd1405bbfce81a414f745131d967053929c3aaa788b81d640a765acf70b566ad9c436ee187d19d6fed881d0ae2c1007f86482da293b5ecdff3966fc24b3d70aa768168c38bcb161a1101c2f528c48e1228dd89dedc7b1f65327e633dff5dbe6871cc7613537c795e4418020cc9c840b08892888f27b989dd915d0f1b47f257d1c89fbb32aa43c3583619317adcbe347dd70d4769517f75056c5741953dd4e41068d369a034ee3e547285614d0ff84474655ad2e0083f75f5d184be74eff044034a3212172269f131c7cbf1b1471feec394348877e58e4fe320a676ed13748b270f76f99493a2a22bf2f44512b83e34a2a65396b7fabd489a3e5188c20d776a0c355e44449ca6c6b8a5477a92a95e17772b1338ea7669690d91d0a1a82b5817d5f7abeac308418333b35cc9f00b56cf9ff6ec00494b0e293b72f4deabcc23b4e91a1c09b436871d7373f186027e5b5f8b47390d1fc38c70b15051e02330ef358dd4907c71488781e5699b67270bbc5d693ce60fc40e8b2514fd14670ff457439fe5001f79a78f5e23389f958f03e4f60a7e90df0911696d5fcb13ac6b64ebba9b56b9e660d22ee32d129e8735e4aaaeedb32c458757e52bf34c70a08d164bb8e98e330da1e4095c971bb23497b220be64804b61b60b210fdba568ef32d453633c5668dacd036ffbafea7973ce44e80e85070eaac04cd5023a755e340cc1954377168f1ba6a3a87e31ab6cd444ebe8a6ee4416c9274f84306b33ae3cf3abae234fb8f12b1b7b8cdb425b79318bf1425424b9cd90ec73ed8e64bc7af3b84c44b350089297399e7f08d15f96220ae1d82d751cb8dcc409cc647c23beb5c6a01382051e91af3ded2afecc6f628d112179814e8556a10388220576b842ba4189232cd8dd8678490e5b6bb5d00571104945cd92ef6f709c3ba176ecd73ea649f03ad0c956d682e3dc99281cf962c86f912dc33114fce1d5731994a7649add091197d368ebed5cdd9a03b3b36830c4078695513f2b10569931d9ae272ff70d29b455054e7d20a6b57329942dfb52702744f3bf2622e5b6755f84f07739f869e65d30a9f0b6e45e07076eb58472ca268dfae39f75f39ce525811e0ed52848dc2d65f18c1b5d6620c108eb4f436c1c342df8ab6d79aad881416887fe35d7bd64e62ba9a2a2dd8a3873cc394383dcecf4a62777b5c32a7dc40cb62d6a9498d796ed84dcf4364b886abbae404f5a313ec6cd460a5be12431ff13e5ab29665bb97353ca8ace56b6b4be7a62e05449bbec8bb670a07ff007c8129243c28c52915b79de9464425f8c442722f485171910d6cc389fd0451c209b9d15e93b8558566d4799e0ebc9a76985d6ea4ee854984626f06dec4b2b6da7eb5d81bb7c787e7f053035216f4fc4148f8849a549d50c036ade891d40435e3187a17fc45780c7437f5e699bb0155d804fa6e17cacf590fa35be6c50dc09b525f59adfb7f491f0897876eaeb21515288e34f112a0f7d4888cc53de2213355e6d78501fcb7eb7ca18215019a9c18678e72bd6445987b8878cae07a1e16c4edbf6cc1a2f5faf03bb3176510dddc4dede082e6ed095babd564dd98fb75877711152fa69c8c1cf01cce1731b9f468a5bd7e3c74be0b09528785396c6dfc3e68b2245ae33ffeae84f6980edca8164bc1a889c69d45d649bfa0ff868c63aa146260d729ff23abab02bcc6c1260092fedf136d09eb86671562b0726f73488bb5ee11873b7956dc284ab76e8efa64338f27248de94c0ab680e7768053a1eb3f6c15352037d9a261376159fd3b48b8b2f6dccc171bdc6cd24abfab00dbe02977d7890a206a81e5afa88c237c3e1bbbbe1c40f171a11e280e811bfb51ef0392e96cbc68ccd44fc1b6caa4254636bd53f8965ffd444900d366ee3e9511d30f823181ed61b95a98c593a48564888526d2941649280ccf7c362e3b4e57df7c5b45017d8758a02a2108daa0ec29c2eef28d7b279d8edd4e30b410b14df2ca1b85b5dead91275cc024b9812ff3e4e3d5bc49a68ccf05a0425f56980167c469776712342fd77c1ecf018798ac4f55ac8a78fdbe87cbb54ce0ec5215b8f06c88cef87134e06eaeb76364a35fb303ce493088cde3a8201dd66306d870c341ad6aac1ab13b116a2e01657b30692497d9bc39b069ed95bb30c967282048bd430888a8d18a6a34fcbacf4c39ba4aec7f7a840b016b4f8ce1e6034b61c8fa38551b1df3e04c42a45963bc73d7c0d8e1a2066d429069b3c6832bc19ab3ac9204a97db77aaf4be5c352cb00d212bfd8bf753387b1962652d63318fdeae30cc5d1506e9106775d90091407479d0c96fc4a3fe98861c9d9dc78bdde78ff2a74371fe9bb75282af1c1bc719363b74119dbf643889eb61e36f6832501a8b566bed58ee7f44667b508777474ba55759dd5bb1e1aaf61b1bb7aa8b70a630ae4c1efbb2b10760070b8534f2a75efd25c48c0fe9985348f976b2aaac919624dad064de2790f6c555022b21722eea8c6a2017b3dc1292c6a260d8ef12b3e65522586772a4bc3d4c3c2feb51b7d6a14cb9ea53e6392289edb8fc737e45d2f46c16be7198536fe8b730c33381f590f970b03295a6c6cc596b99ef0cb4d8a73886ac52ed38a361be64e427b0225df2583e57e65ba47d816110c1c138258dcfdedeead9ede421b417187efae6c316b7a1060ec6df160c77861c848bf83846849e395a180ce0b9b106ba6d8fad6d4c8574e1d5a0f631f86b3146e7f4167bad45021479df53f0f488f9f7c8c99042b14e08564ce5d2a0a7fd045a52b72245e429d2c6501cc674cf77668591668156a2fd735825f1919546cb01a61866c19c2203d2d88563da158989bce5d161635c313d0e8165d324c204e2ec61d17e526fad37b2ff3fdd04a817199819c2a9fd3a324b101f44f6e5ac88ca159d2b9fa2c7ea232106bde8e9535955d72251b6995a74ffcaff90b9f61a8d7f6c1695a5ee98be207e3e300198e87ced6db463a4776f2021485d36a14d34d456f6c222beb5f3c07e260a8b96be2d32b52af5869d65abaf6f7ee5daea65b39a4aa2ce0f1a8f52fa84ce49702bd590c5fdd20c8b7e7ba5a88829006f7bba15b0f8fa4a7ec93a3e68f13318a87c184d055d380275f403b0d2c8815641c53c4205e578acee78c04dbe50f72e17dcbb89526ff499468b174820353a7331d49d6d50d2892a358e632b26a1ae65414b85b748e211e10fb8d259e21fe525e94d242e47cc35eff03b266e05cd1f6d235b3d79a8f47d56952ab965042c940be64b59199cdc88792d2d5c26ba865d71eec79f2d7385d92e1565a32ca15fdcf9dd2bc5c721af79f41f4c75c9401c1108f5a911b23b805c4bb8042f7eab9fc1eb00be2fbec2089c93a076de982bcf89f3b8560baddac15ddb691cc67f10f33ba501fd5777803eddc6b5bae587f0cd24c1edad6f3cd0436451fe182388e274b9cf898e465948ef547029e50c4b3288a5bbb69fb3cc7f0c79225deb4aa72a09c453e3ef9f9eecb0c917ea98aafb7459f617c08cca270edc73f4c50cc7cdaed9d3e447c66b5e102249ab17d0511f256ac1db8adcd25bacaf01c929ac837e1f7a2b1b26f878b1399d6ed2ab5a406aff187b21c55cd9d0ff6c5a8739e054de2bd9400db77a06098e800a4bb006603997de7f10a964267ffd4af449a41957c9e48459b399352c6431e7fefc45331b593c1866a9341495457e37858a186108d6c579931fdbd0b2fea635ebc86ecd2e8e5a08d94e7bdb1dca01670ffedc41be8c547fce9a1f6ded11154091f3d40e7382e1c405e134d33327421f040160797c9a546225ecdc70ed93080fb67433772f525cf1b1c037665535e43cd240f3472c2844fe37790a2c560c3482b5ccbc7b5057b3a2e83e50c72c39365a507010c56fb602149e0750b8a6168ea4499c5b0001e6e005a40dac2f113ca3d15564b5b2c804f3ccc90764c68f9954e7a9939504ac482b17f270366282d8a2a5fbeb957a90de7ac651a36ab1787c3b494918a70aa8889bdcb4cbb5f013eb5d9cebba2eb5104873483034c09cad2a3f0d99dfb014dfacf5fb6724316aaa802ee2389f56d399d302685e05e9e524ac2555fe08e6a9da0e2a560c002327ab02b310b36cafdbecf1ca60466fe09c49073a949f751fd8aebea6a793705c29cd5c38aaa0e583f9a98c6644ca4c67173bc4faf8ad82a214f721a8e577b5d00890168fb54628b91b7a0d91fbf3e249a42b45ee8309189f530eaf9d5fec61409da7c76550aceaaa570336e1ef4489455bc9094fe278916524de48304b7b463383dbe041b869ee54e6fc8923163114049421bf33a6f7d1a7ef05927284b54f25c3de76e02d1c4bf716e9a5cad78c1d6158015dc6810b7fe12a751ff61c57a403b9318e87e2605cb2280a024cfcc0904fa49a988290df9ea0e4e894d551c12730d05cc445a4bb3d789d5b188561a4bd7c873788b30399ae671de6fa248460e94bec65d06f5020024d8a09ae7e7f4c941906a5bf5aed9ad682ca21cf422c90c141c9e99c0d02e1eb6f50ffcb393984e12643e2c67cd5ca12d2eb8a0515d5ddd2d4180e5ef6abb466031607d641cede56124580638d9da9009e0bd98e0fb322a69708d2d9b8aeda5fc003f8b485f0cc925ba2fc2bb926fc39342f2ab4fc3447cbd158fb3c5bc2b16f06bdde2f113d6c277d38c0f9567ce1eb6030112119533b78e8e6bf595529822749d1c14a9b3d0db3eef57b8916567a3d1b3181ebefb1c9b635e33991bed13ecdfebbbd15b3110534fc51144e3f2fe13c514653b340cba358d2982ff9f545c1f8fd694f795119e8b6664f80f4042c1263b3a9c94a3d4d3040126c1ad0babc1284356f8dbadbf4a02baf8529b39950f1a51270748607ce93ba9e7653e53973ff5f2d3a8ed4b3c8e505032bd8d3f44000030137f8e797ee4a5bfc0deb9588b5a44fc26b369e0d213f20ecbe0490fa5cea56bb8cc1d6ae00fececd39ba964c50092ccf9a609872fb423ae21b50f66e8789a50e6a1083c2a15513f460449fc4c8032e207050690f11e26f874b6a653196b789b8c4b59a4314b002118fb051781a2b9cc3b5c0dc3b1975f71ca7f3dfad2d48da03ae424bb5096be89836ef22c91425f415fa0b56e073fb39fa39c8d7004ea294da53537d2377c38b6e3a1efabf4d18b8db7d00872d3dd96ee001a90e949736dcd7024db40b10a0d48881b9f0355fffe675fb54ee61ee798d82d6d37aedbe2171a63f23fca9c510485e200f62cbc8ede58a29a035f6b8f46ae4d76b1ece8f5a0dc095f2c3166424f3839befea9996b26945ea6add8fcfedea4a5182746c36ec4f369092761f8e597bbb8bc6d8ce318f19f34c48fae09791d987b6427e9390b8e3e248dc1cdd8d1423359a3ed54bb12ed7496619750577472fe1cd10ba278e8f7c064f79b33520e1f23263c4582d35bd7f2dcde6206e38184f7858cc1b26f1bc36b63734eecb39a658045a37a7566cd024f0c0b9d644fb993488d65952acc79d6f3d55c652ef874f75428c370edb313c13dbcf744b4077f2c5a4321563ee24e9ddf182620ecc9c05cec2570f5e05b6c560a89e112d075cbac41ef50667759850497bf4cdeb4cbc11eee1a99dc74e3916264d315e1af4f68b29576b12f269a5d94b383eb71ac7c572261cb74049f0578fe32ced5a9845b7383c1e0c3a1c3da4a171f46264da8ba83c2be6526c595fabe8c6f82fee01c9eef2d16324bbbdc2572a9579e122d04cb65888440aa5249ffb3df0266e7006acbbe1005000d1705c0cef009db3541466c7a5aa6e72db3942424600462808cfc136586bfe8320248eb6c46a18115c8d671649f32ec0e9684b36d213aee9190fd55b6618b2a9f96808a530b1be810b2325f4d5eb00492f78aa6aa47f9f7e96bf516fd001eaba61218149559b3799478f36e678609cba84cae6bd21dd9420a7abb709d7ebe53251b7281dc9b12f7343645cb8f30836c1ecf2ce24070556aa6f0882c4bbca822e2c0396e701a07eb0289cc560fc03b7dd081f0de8f26453a90c3171f428a42beee1fae710158bff437ca86df1327200fd344175a5b3f3e80006e9804f24a0bfa95e745d466fdcca4136d5d7e711cc0d145c81116e686bbb2151865dcee90c38003f0f101dbea1b7b9097b9ac50156960b43eced2500bcdc3aec4ae7b4a812d855a68efa7ae358ea30ad828a86874de89cb719acf600213462964104106c9ba04ec34b1298d0bf2ce66696e2be1b1a9ed314a4f8c8095b0260ad4c5201cc8849066b2789077995a7b83bd1c5015f4eba2b343e3878541c124670b319c21c0cf27d7d5e76fb40d854c9964c5f994d3f2f28b1c6b8dd83b80ee572a84f7b4d09c1353c4b03f6789420e537854063ea84e5bfa551f26ff896cf9707edfcdde07265cacb6100e956836412419df8918f77ff9dd85ab33aa754c1e3bcd2ae241000d4353ee2b2b33ae7a558563a430caed1543993a0fb417931ec9b695aa9b015bfc0d8089ebccffcf570de399c8dbe73ca744205af70d67a35ce38190f004eef8e2a91ae5fe0afcaf547dad837efb4dbf06d15ab5810d90899d719bf4f8e79e9659754ea5c6e2f7583abaa6e1cc0dda931501998bb60886a8899541b6298809a48dcce1a74ff76c70a8491a171781362287f9c1df0b85c4e2b48a3133808f1201b87a3b92811634f56773bde252eef4e0792f641bc0fcc9a1bf886d7187a0d790da152c59ea95d49a90386ff544513fa4e88b0135163395bb94a81ab89b81330b8cf7c350fee745eaac4551734a4c6f2462ba48a4275bb166f90d52675d03e2fbc82044db2832b8ff5a2cca7bf79430be1e0f9a2cde7fc428bf71cf9eb81b02661e1006eb17e610473c025666698f496b3429ecd001bd3be109cf5741fe08b3fea3b2a0b87ce5e47f4263a92c87ae96d3eba1f6d69c9a3c8a4b023962e58ba3ce44f755e4167bac462f4e288c86939ddf6d1fb6074a2454493996ec61c5025e435f9dba8392c0262fda96cdc30d9fd62984803dd404170696d5f2969494da295273eb109efbec90a49d67b4d1b3dbb2e813262093628b8cec973514c689cf5a5258a3934400b49e4166e42b0484443f1fe69936647b89789ad0693864e4dc4fca05146c4fe9e6b3872ca647e5d83e03dca1fac3bddd5466a62221710138c6d82c10008d73bbc4fa7bb956482f7f8f1bd16cd94be95ca1cb9f5853c3d4568db9c617923583e4b100a0ccd1205a316a9fb78771aded56d4cdc20fd38bc2a8034a0cfa473eec198511ef3b137aa24b4f02b0593c12c34401fc50ef73c88e53c7129d982666b06ba31deb013443477cce12555d19bf1c3c7f4cbccca7304d62dcc8aedd8519ad8d3dab500a681c0983ba36662e08f2e8e84742155c356dbbce3bd3c01c5f09f10bf98c14fd622f98cd69515e5ec2d4cf0b5379c6115bd0283555a0786a94b472cea28dc3f923fd417b10f94d09b5d8e4bc87f8a43e319fa78e50cd239a8c077673ba3025cf95376f89a7be090177ded1e3a749f5c7abfec31801b28c255c60db9bc036fe3d55840323ff39b1a4f7446ee118fd698ca5294d06a6365d92c4aff68be4263cd499f4d6f65736db63f06800bcc1547427921ece100b68ccefb69936c333d499bfc85f2f8654747e7aac26b8f4932a906bf100b84ccc9cd142517f4ff3a6715c1099406eb4e28d919ecfd70277bea2f0ac7d252f2f5bc3f3b75d2c7dffef3f4ff23a96271f592ebb15fec0e79f46f69a3da3cdbec655db42fd77d45ff4ef4577ae456bee81cf17d761c980c6496e6beb15f7bb36121c107364d71fdfd051830bf456bfa6709818bb2fb67be992d24b6d6006c1f89a82d0c1292db2ff237e64b359eabc2056ecb737bb600c552a3373a31bff1d184f76ddc18aea191b77eeba8662007fc2b0a682cd7afe4e3df726fa89b06c4c7ff3e2656a2480262e96efe29f6d5a90c999cc24bcc16f507df135a8e62b9cd623a7f3d7a49421c96b6ddb9c356cd9bd70abb928c7c67cdd705658f0971f9b4e32c96786e42da6a0b1a21c7dba00c0343068c77d69d1dad784ef64c72184b43978277e67019572e1ea63245290076f69264b8323478a115ce1648bb3673b105014d3b09c34d83b76c1b134f3ab50530ed6fa1a910cbe37f43cd6056dd13d67b4c2baa244afd03e43aff93e9900712d19def5c00036f878281da9c23da846948b01ce78e785878cf8a0a2dbba2360960b0db15494a9650948186541111fd5b55313a89ced144e4614cabbedf34f8eb824ee1084401a887b336792605b5059d8cb5c5c1497084b03448c1b0fe6c57e5f382b70303055896da0a0a664b57acc39aa910785e9818de3e1fd56c109383b810bf73ea969147d573b803b7b6868bbe7a10cea73487f099e8f508bab28251088154ba36ce0ea8554a4e0a0b6b9e79886aaeca8cd721126613e6c1d7802c73e4e88171957926d5d95de2ebfe4359c973ff75b0e62ff7d9435f5785fc575b11371ac2b19f9d13e4b143e937ad00f9d1974ff6a5d57d5bb18f901ef139cef138571a941d953c200bc50a3168accdcaa97538464b8a669d891e9a4717b789eae2d027276de42a9d43b856195173d7d1e3e354315a9041b94232d8be5d0439a60ed2561e6abf9514e8e50b0f48287164f39d90d8b00a884ebc2ca179835dd373145a93bd3fde0c5616283d878f25b292b41688c4746b02f33cacefdec82053c8da0cc0bf5f191a40f4ca17cd8cf7c4c7d11e8da964de95ec73d473b017dd9c1fb2fdd17bff57a8274cf9d84e24e89b7560df999f1d080e8947c83aafb81d9a0e9611d2e43a483c47f03d711c53dae1852918f2b8178cc15635f3c9f8cfdc13ca824ffac00931e2db20e51a9c272f9ed16cc26ff9806bcbbb680d30f9d0ddf709b3bd4fd7d99fd08ddb24423571860d13588ed243181f459aa3e45a04bd2505cd59f39a36ebee94889e7ebea22dc9434f1b1196446de4580d22541d7de5d9394b01e8bec78012a2f0135c735fa2243db10fe4b850f1c158470d39ca31cac49c8580b72cad4da7f53cc777da36fb8c8c12f71a2f43c643208794cbfd01cda4c3ac09d33834f254d32c76279fd4cfe54e2f86722c219f530654c21f950c0f22cc041b54a59d5cf0354b17a8d20d1a288f168d576677208542c26116d2afa9116d4148e0a50fc4208fb9a1b66a7ab33b70c820834176c051b49ea75ac483ad2e553e83f0d4fb231c3ccac7e687e121431aec0927b39887aa28be89799ed6632eb0877813b8acd7ef05e324db5fed7f127787b502c5ea00b13a81d70c511841d9093f7347ed
def m189477 : ℕ := m146844 * q189477

set_option maxHeartbeats 4000000 in
lemma cert189477 : added m189477 146844 189477 16 = true := by decide +kernel
lemma verified189477 : Supported m189477 189477 :=
  extend (n:=16) verified146844 q189477 (by decide) cert189477

end KaneFinite.Rush
end

/- Source module LitePairWindow -/
section
namespace KaneFinite.PairWin

/- The first prime in either of two successive revolutions of the wheel.
   Only the certificates of successful searches are used by the proof. -/
def look (f : ℕ → ℕ) (M : ℕ) : ℕ :=
  let a := scan f M 48 wheel
  bif Nat.ble a 209 then a
    else Nat.add 210 (scan (fun i => f (Nat.add 210 i)) M 48 wheel)

lemma look_ok {f : ℕ → ℕ} {M : ℕ} (short : look f M ≤ 420) :
    Nat.gcd (f (look f M)) M = 1 := by
  unfold look at short ⊢
  dsimp only at short ⊢
  cases e : Nat.ble (scan f M 48 wheel) 209 <;>
    simp only [e, Bool.cond_false, Bool.cond_true] at short ⊢
  · change 210 + scan (fun i => f (Nat.add 210 i)) M 48 wheel ≤ 420 at short
    exact scan_ok (f:=fun i => f (Nat.add 210 i)) (m:=M) (n:=48) (t:=wheel)
      (show scan (fun i => f (Nat.add 210 i)) M 48 wheel < 100000000 by omega)
  exact scan_ok (by omega : scan f M 48 wheel < 100000000)

def join (M x s : ℕ) : ℕ :=
  let a := look (Nat.sub x) M
  let b := look (Nat.add x) M
  (Nat.ble (Nat.add a b) (max (s+89) 420) &&
    Nat.ble a 420 && Nat.ble b 420).toNat

def test (M x s : ℕ) : ℕ :=
  bif Nat.beq (Nat.gcd (Nat.add x 1) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 11) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 13) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 17) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 19) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 23) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 29) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 31) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 37) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 41) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 43) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 47) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 53) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 59) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 61) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 67) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 71) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 73) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 79) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 83) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x 89) M) 1 then 1 else
  join M x s

/- If the central prime is absent, bridge the interval by consecutive primes
   on opposite sides of x. The gap between them is checked in this case. -/
lemma point {M x s L w : ℕ} (lx : 421 < x) (left : x+89 ≤ w)
    (right : w < x+s+89) (sl : max (s+89) 420 ≤ L)
    (ok : test M x s = 1) :
    ∃ y : ℕ, y ≤ w ∧ w < y+L ∧ 1 < y ∧ y ≤ x+420 ∧ Nat.gcd y M = 1 := by
  have sa : s+89 ≤ L := (le_max_left _ _).trans sl
  unfold test at ok
  rcases Rush.branch ok with h|ok
  · exact ⟨x+1,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+11,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+13,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+17,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+19,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+23,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+29,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+31,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+37,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+41,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+43,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+47,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+53,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+59,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+61,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+67,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+71,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+73,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+79,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+83,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact ⟨x+89,by omega,by omega,by omega,by omega,Nat.eq_of_beq_eq_true h⟩
  let a := look (Nat.sub x) M
  let b := look (Nat.add x) M
  have good : (Nat.ble (Nat.add a b) (max (s+89) 420) &&
      Nat.ble a 420 && Nat.ble b 420) = true := by
    cases e : (Nat.ble (Nat.add a b) (max (s+89) 420) &&
        Nat.ble a 420 && Nat.ble b 420)
    · change (Nat.ble (Nat.add a b) (max (s+89) 420) &&
        Nat.ble a 420 && Nat.ble b 420).toNat = 1 at ok
      rw [e] at ok
      contradiction
    rfl
  simp only [Bool.and_eq_true] at good
  have pa : a ≤ 420 := Nat.le_of_ble_eq_true good.1.2
  have pb : b ≤ 420 := Nat.le_of_ble_eq_true good.2
  have gap : a+b ≤ L := le_trans (Nat.le_of_ble_eq_true good.1.1) sl
  by_cases late : x+b ≤ w
  · exact ⟨x+b,late,by omega,by omega,by omega,look_ok (f:=Nat.add x) pb⟩
  exact ⟨x-a,by omega,by omega,by omega,by omega,look_ok (f:=Nat.sub x) pa⟩

def block (n M s d : ℕ) : Bool :=
  Nat.beq (tree (fun i => test M (tick s d i) s) n 0) 1

theorem cover {B M n s d L : ℕ} (good : Rush.Supported M B)
    (sp : 0 < s) (sl : max (s+89) 420 ≤ L) (_sz : L < 100000000)
    (lo : 421 < s*d) (hi : s*(d+2^n)+420 ≤ B^2)
    (cert : block n M s d = true) :
    Windows (s*d+89) (s*(d+2^n)+89) L := by
  intro w l h
  let r := w-89
  have e : w = r + 89 := by unfold r; omega
  have p : d ≤ r/s := (Nat.le_div_iff_mul_le sp).mpr (by rw [Nat.mul_comm];omega)
  have q : r/s < d+2^n := (Nat.div_lt_iff_lt_mul sp).mpr (by rw [Nat.mul_comm];omega)
  have ev : tree (fun i => test M (tick s d i) s) n 0 = 1 := Nat.eq_of_beq_eq_true cert
  have dd : test M (tick s d (r/s-d)) s ∣ 1 := ev ▸
    (tree_dvd (f:=fun i => test M (tick s d i) s) (n:=n) (Nat.zero_le (r/s-d)) (by omega))
  have at_tick : tick s d (r/s-d) = s*(r/s) := congrArg (s*·) (by omega : d+(r/s-d) = r/s)
  rw [at_tick] at dd
  let x := s*(r/s)
  have hx : x ≤ r := Nat.mul_div_le _ _
  have xl : r < x+s := by
    have a := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self (r/s))
    rw [Nat.succ_mul, Nat.mul_comm (r/s)] at a
    exact a
  have large : 421 < x := lo.trans_le (Nat.mul_le_mul_left _ p)
  have below : x ≤ s*(d+2^n) := Nat.mul_le_mul_left _ q.le
  obtain ⟨y,ya,yb,one,small,cop⟩ :=
    point (w:=w) large (by omega) (by omega) sl (Nat.eq_one_of_dvd_one dd)
  exact ⟨y,by omega,ya,Rush.sound good one (by omega) cop⟩

end KaneFinite.PairWin
end

/- Source module LiteQuick -/
section
namespace KaneFinite.Quick

def strideInv (s : ℕ) : ℕ := Nat.mul (Nat.div 80015040000 s) 0x221b27b9bfd44e1f143e2afde8fa72e7e75e3925146a767393ce73cb32e4fc3e80c90540912413a1edd5d2c1c5ec44155ee7846a8340a12c07991a64ddc235d8954bed3dd1843d5969bdcbcc642b2848a225cf63ec5d5c42ed3a6aa05f2d12229827d9065f5b7069f9eb9f2918d9fa9dc355403b6fec06f35fb394a5478431273edbca764669e16703a6264e3323c639572168c61d3fb885ffd27b666e4d6435ff7a019453249acfaede21f70d60b4f645cf7a59cd172295fa1719497958a085000fb0d7596b3cc5905a956e3d17672a997a6823833d57129e57bebc62b825b01c771c8cc6602a547d8ac5fbe709ee6f457cee52b82847c6dd939d2b8859be2fa0b3a537a67c7e57405a715bbb0d9844f190a5a6444fde421cefbe20064b85bfe8479762424fb9d307ca3d68bf6e1cb4c90b4ed4b4b61460aefc55b931037913aa102e55931fa329d0343410fb0ac77322252ef9456b6bdacba13c8c13725e38d11b951f793f0d03bc34ca25e1d4022921e81bc1e3b394bbb68c0b5ab1e25391501fa8d54ecbb3ffdc18b5773ad036dfbc9c915ae43810ad141be2a6c4cc5a974802d2891c4211ba6989248eda91454d483c2d9e6f64d3560a435da6b26deaaa607466f2e944c9beb916bd32403f5e882ff17d942e1a9757ebbd5927cda5662f546cd6dd0d19e5c77efa1f0593c8634696dc59acb68c7d698ce961dc08f46057bb9eae7c4581941d96afcf7450edf58d92ad81fb69d34626c6957b58e0de0678d6a9469f06b7b5faa3de64d784f4f510e121bb08e5ef50750ac79fcb8948553b4ddac6fe5318ebfbf108767b9c3743e8a9f2b91d11c0c74ced352855d12b33682e0a340b2cddae877c9d4de66e4f239c724624f490273e375664a76ca768efa0ff7c3a80fe8e87bdc0abd92b42cf9db005b62e8ad2a1d370b577b1edd79a35762433945db76c22cc94b2a7863ebf8426574c751df3407b8c0ed2675e46f258d07df671656961d8984d10312d899d04dc4e6767809dc4d386bf45954dfe1c30864b11d02e167567bf9aa2a7c6d449b67e143d7f0f375f24bcfff2c39e84251c0eb4bce95cf426ccdf5fb8ca83a52ad2a259578cd1a2d0221ee2d88a75f15af7d224e0078224994a0b169c1500556d63da769be989947ceaa5990633c5882dfd8

def units (n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n 8)) 1) 255

def maskp (n d inv k p : ℕ) : ℕ :=
  Nat.shiftRight
    (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.add n p)) 1)
      (Nat.sub (Nat.shiftLeft 1 p) 1))
    (Nat.mod (Nat.add (Nat.add n d) (Nat.mul inv k)) p)

def comb0 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 11) (Nat.lor (maskp n d inv k 13) (maskp n d inv k 17))) (Nat.lor (maskp n d inv k 19) (Nat.lor (maskp n d inv k 23) (maskp n d inv k 29)))) (Nat.lor (Nat.lor (maskp n d inv k 31) (Nat.lor (maskp n d inv k 37) (maskp n d inv k 41))) (Nat.lor (maskp n d inv k 43) (Nat.lor (maskp n d inv k 47) (maskp n d inv k 53))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 59) (Nat.lor (maskp n d inv k 61) (maskp n d inv k 67))) (Nat.lor (maskp n d inv k 71) (Nat.lor (maskp n d inv k 73) (maskp n d inv k 79)))) (Nat.lor (Nat.lor (maskp n d inv k 83) (Nat.lor (maskp n d inv k 89) (maskp n d inv k 97))) (Nat.lor (Nat.lor (maskp n d inv k 101) (maskp n d inv k 103)) (Nat.lor (maskp n d inv k 107) (maskp n d inv k 109)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 113) (Nat.lor (maskp n d inv k 127) (maskp n d inv k 131))) (Nat.lor (maskp n d inv k 137) (Nat.lor (maskp n d inv k 139) (maskp n d inv k 149)))) (Nat.lor (Nat.lor (maskp n d inv k 151) (Nat.lor (maskp n d inv k 157) (maskp n d inv k 163))) (Nat.lor (maskp n d inv k 167) (Nat.lor (maskp n d inv k 173) (maskp n d inv k 179))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 181) (Nat.lor (maskp n d inv k 191) (maskp n d inv k 193))) (Nat.lor (maskp n d inv k 197) (Nat.lor (maskp n d inv k 199) (maskp n d inv k 211)))) (Nat.lor (Nat.lor (maskp n d inv k 223) (Nat.lor (maskp n d inv k 227) (maskp n d inv k 229))) (Nat.lor (Nat.lor (maskp n d inv k 233) (maskp n d inv k 239)) (Nat.lor (maskp n d inv k 241) (maskp n d inv k 251))))))

def comb50 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 257) (Nat.lor (maskp n d inv k 263) (maskp n d inv k 269))) (Nat.lor (maskp n d inv k 271) (Nat.lor (maskp n d inv k 277) (maskp n d inv k 281)))) (Nat.lor (Nat.lor (maskp n d inv k 283) (Nat.lor (maskp n d inv k 293) (maskp n d inv k 307))) (Nat.lor (maskp n d inv k 311) (Nat.lor (maskp n d inv k 313) (maskp n d inv k 317))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 331) (Nat.lor (maskp n d inv k 337) (maskp n d inv k 347))) (Nat.lor (maskp n d inv k 349) (Nat.lor (maskp n d inv k 353) (maskp n d inv k 359)))) (Nat.lor (Nat.lor (maskp n d inv k 367) (Nat.lor (maskp n d inv k 373) (maskp n d inv k 379))) (Nat.lor (Nat.lor (maskp n d inv k 383) (maskp n d inv k 389)) (Nat.lor (maskp n d inv k 397) (maskp n d inv k 401)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 409) (Nat.lor (maskp n d inv k 419) (maskp n d inv k 421))) (Nat.lor (maskp n d inv k 431) (Nat.lor (maskp n d inv k 433) (maskp n d inv k 439)))) (Nat.lor (Nat.lor (maskp n d inv k 443) (Nat.lor (maskp n d inv k 449) (maskp n d inv k 457))) (Nat.lor (maskp n d inv k 461) (Nat.lor (maskp n d inv k 463) (maskp n d inv k 467))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 479) (Nat.lor (maskp n d inv k 487) (maskp n d inv k 491))) (Nat.lor (maskp n d inv k 499) (Nat.lor (maskp n d inv k 503) (maskp n d inv k 509)))) (Nat.lor (Nat.lor (maskp n d inv k 521) (Nat.lor (maskp n d inv k 523) (maskp n d inv k 541))) (Nat.lor (Nat.lor (maskp n d inv k 547) (maskp n d inv k 557)) (Nat.lor (maskp n d inv k 563) (maskp n d inv k 569))))))

def comb100 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 571) (Nat.lor (maskp n d inv k 577) (maskp n d inv k 587))) (Nat.lor (maskp n d inv k 593) (Nat.lor (maskp n d inv k 599) (maskp n d inv k 601)))) (Nat.lor (Nat.lor (maskp n d inv k 607) (Nat.lor (maskp n d inv k 613) (maskp n d inv k 617))) (Nat.lor (maskp n d inv k 619) (Nat.lor (maskp n d inv k 631) (maskp n d inv k 641))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 643) (Nat.lor (maskp n d inv k 647) (maskp n d inv k 653))) (Nat.lor (maskp n d inv k 659) (Nat.lor (maskp n d inv k 661) (maskp n d inv k 673)))) (Nat.lor (Nat.lor (maskp n d inv k 677) (Nat.lor (maskp n d inv k 683) (maskp n d inv k 691))) (Nat.lor (Nat.lor (maskp n d inv k 701) (maskp n d inv k 709)) (Nat.lor (maskp n d inv k 719) (maskp n d inv k 727)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 733) (Nat.lor (maskp n d inv k 739) (maskp n d inv k 743))) (Nat.lor (maskp n d inv k 751) (Nat.lor (maskp n d inv k 757) (maskp n d inv k 761)))) (Nat.lor (Nat.lor (maskp n d inv k 769) (Nat.lor (maskp n d inv k 773) (maskp n d inv k 787))) (Nat.lor (maskp n d inv k 797) (Nat.lor (maskp n d inv k 809) (maskp n d inv k 811))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 821) (Nat.lor (maskp n d inv k 823) (maskp n d inv k 827))) (Nat.lor (maskp n d inv k 829) (Nat.lor (maskp n d inv k 839) (maskp n d inv k 853)))) (Nat.lor (Nat.lor (maskp n d inv k 857) (Nat.lor (maskp n d inv k 859) (maskp n d inv k 863))) (Nat.lor (Nat.lor (maskp n d inv k 877) (maskp n d inv k 881)) (Nat.lor (maskp n d inv k 883) (maskp n d inv k 887))))))

def comb150 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 907) (Nat.lor (maskp n d inv k 911) (maskp n d inv k 919))) (Nat.lor (maskp n d inv k 929) (Nat.lor (maskp n d inv k 937) (maskp n d inv k 941)))) (Nat.lor (Nat.lor (maskp n d inv k 947) (Nat.lor (maskp n d inv k 953) (maskp n d inv k 967))) (Nat.lor (maskp n d inv k 971) (Nat.lor (maskp n d inv k 977) (maskp n d inv k 983))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 991) (Nat.lor (maskp n d inv k 997) (maskp n d inv k 1009))) (Nat.lor (maskp n d inv k 1013) (Nat.lor (maskp n d inv k 1019) (maskp n d inv k 1021)))) (Nat.lor (Nat.lor (maskp n d inv k 1031) (Nat.lor (maskp n d inv k 1033) (maskp n d inv k 1039))) (Nat.lor (Nat.lor (maskp n d inv k 1049) (maskp n d inv k 1051)) (Nat.lor (maskp n d inv k 1061) (maskp n d inv k 1063)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1069) (Nat.lor (maskp n d inv k 1087) (maskp n d inv k 1091))) (Nat.lor (maskp n d inv k 1093) (Nat.lor (maskp n d inv k 1097) (maskp n d inv k 1103)))) (Nat.lor (Nat.lor (maskp n d inv k 1109) (Nat.lor (maskp n d inv k 1117) (maskp n d inv k 1123))) (Nat.lor (maskp n d inv k 1129) (Nat.lor (maskp n d inv k 1151) (maskp n d inv k 1153))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1163) (Nat.lor (maskp n d inv k 1171) (maskp n d inv k 1181))) (Nat.lor (maskp n d inv k 1187) (Nat.lor (maskp n d inv k 1193) (maskp n d inv k 1201)))) (Nat.lor (Nat.lor (maskp n d inv k 1213) (Nat.lor (maskp n d inv k 1217) (maskp n d inv k 1223))) (Nat.lor (Nat.lor (maskp n d inv k 1229) (maskp n d inv k 1231)) (Nat.lor (maskp n d inv k 1237) (maskp n d inv k 1249))))))

def comb200 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1259) (Nat.lor (maskp n d inv k 1277) (maskp n d inv k 1279))) (Nat.lor (maskp n d inv k 1283) (Nat.lor (maskp n d inv k 1289) (maskp n d inv k 1291)))) (Nat.lor (Nat.lor (maskp n d inv k 1297) (Nat.lor (maskp n d inv k 1301) (maskp n d inv k 1303))) (Nat.lor (maskp n d inv k 1307) (Nat.lor (maskp n d inv k 1319) (maskp n d inv k 1321))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1327) (Nat.lor (maskp n d inv k 1361) (maskp n d inv k 1367))) (Nat.lor (maskp n d inv k 1373) (Nat.lor (maskp n d inv k 1381) (maskp n d inv k 1399)))) (Nat.lor (Nat.lor (maskp n d inv k 1409) (Nat.lor (maskp n d inv k 1423) (maskp n d inv k 1427))) (Nat.lor (Nat.lor (maskp n d inv k 1429) (maskp n d inv k 1433)) (Nat.lor (maskp n d inv k 1439) (maskp n d inv k 1447)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1451) (Nat.lor (maskp n d inv k 1453) (maskp n d inv k 1459))) (Nat.lor (maskp n d inv k 1471) (Nat.lor (maskp n d inv k 1481) (maskp n d inv k 1483)))) (Nat.lor (Nat.lor (maskp n d inv k 1487) (Nat.lor (maskp n d inv k 1489) (maskp n d inv k 1493))) (Nat.lor (maskp n d inv k 1499) (Nat.lor (maskp n d inv k 1511) (maskp n d inv k 1523))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1531) (Nat.lor (maskp n d inv k 1543) (maskp n d inv k 1549))) (Nat.lor (maskp n d inv k 1553) (Nat.lor (maskp n d inv k 1559) (maskp n d inv k 1567)))) (Nat.lor (Nat.lor (maskp n d inv k 1571) (Nat.lor (maskp n d inv k 1579) (maskp n d inv k 1583))) (Nat.lor (Nat.lor (maskp n d inv k 1597) (maskp n d inv k 1601)) (Nat.lor (maskp n d inv k 1607) (maskp n d inv k 1609))))))

def comb250 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1613) (Nat.lor (maskp n d inv k 1619) (maskp n d inv k 1621))) (Nat.lor (maskp n d inv k 1627) (Nat.lor (maskp n d inv k 1637) (maskp n d inv k 1657)))) (Nat.lor (Nat.lor (maskp n d inv k 1663) (Nat.lor (maskp n d inv k 1667) (maskp n d inv k 1669))) (Nat.lor (maskp n d inv k 1693) (Nat.lor (maskp n d inv k 1697) (maskp n d inv k 1699))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1709) (Nat.lor (maskp n d inv k 1721) (maskp n d inv k 1723))) (Nat.lor (maskp n d inv k 1733) (Nat.lor (maskp n d inv k 1741) (maskp n d inv k 1747)))) (Nat.lor (Nat.lor (maskp n d inv k 1753) (Nat.lor (maskp n d inv k 1759) (maskp n d inv k 1777))) (Nat.lor (Nat.lor (maskp n d inv k 1783) (maskp n d inv k 1787)) (Nat.lor (maskp n d inv k 1789) (maskp n d inv k 1801)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1811) (Nat.lor (maskp n d inv k 1823) (maskp n d inv k 1831))) (Nat.lor (maskp n d inv k 1847) (Nat.lor (maskp n d inv k 1861) (maskp n d inv k 1867)))) (Nat.lor (Nat.lor (maskp n d inv k 1871) (Nat.lor (maskp n d inv k 1873) (maskp n d inv k 1877))) (Nat.lor (maskp n d inv k 1879) (Nat.lor (maskp n d inv k 1889) (maskp n d inv k 1901))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 1907) (Nat.lor (maskp n d inv k 1913) (maskp n d inv k 1931))) (Nat.lor (maskp n d inv k 1933) (Nat.lor (maskp n d inv k 1949) (maskp n d inv k 1951)))) (Nat.lor (Nat.lor (maskp n d inv k 1973) (Nat.lor (maskp n d inv k 1979) (maskp n d inv k 1987))) (Nat.lor (Nat.lor (maskp n d inv k 1993) (maskp n d inv k 1997)) (Nat.lor (maskp n d inv k 1999) (maskp n d inv k 2003))))))

def comb300 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2011) (Nat.lor (maskp n d inv k 2017) (maskp n d inv k 2027))) (Nat.lor (maskp n d inv k 2029) (Nat.lor (maskp n d inv k 2039) (maskp n d inv k 2053)))) (Nat.lor (Nat.lor (maskp n d inv k 2063) (Nat.lor (maskp n d inv k 2069) (maskp n d inv k 2081))) (Nat.lor (maskp n d inv k 2083) (Nat.lor (maskp n d inv k 2087) (maskp n d inv k 2089))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2099) (Nat.lor (maskp n d inv k 2111) (maskp n d inv k 2113))) (Nat.lor (maskp n d inv k 2129) (Nat.lor (maskp n d inv k 2131) (maskp n d inv k 2137)))) (Nat.lor (Nat.lor (maskp n d inv k 2141) (Nat.lor (maskp n d inv k 2143) (maskp n d inv k 2153))) (Nat.lor (Nat.lor (maskp n d inv k 2161) (maskp n d inv k 2179)) (Nat.lor (maskp n d inv k 2203) (maskp n d inv k 2207)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2213) (Nat.lor (maskp n d inv k 2221) (maskp n d inv k 2237))) (Nat.lor (maskp n d inv k 2239) (Nat.lor (maskp n d inv k 2243) (maskp n d inv k 2251)))) (Nat.lor (Nat.lor (maskp n d inv k 2267) (Nat.lor (maskp n d inv k 2269) (maskp n d inv k 2273))) (Nat.lor (maskp n d inv k 2281) (Nat.lor (maskp n d inv k 2287) (maskp n d inv k 2293))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2297) (Nat.lor (maskp n d inv k 2309) (maskp n d inv k 2311))) (Nat.lor (maskp n d inv k 2333) (Nat.lor (maskp n d inv k 2339) (maskp n d inv k 2341)))) (Nat.lor (Nat.lor (maskp n d inv k 2347) (Nat.lor (maskp n d inv k 2351) (maskp n d inv k 2357))) (Nat.lor (Nat.lor (maskp n d inv k 2371) (maskp n d inv k 2377)) (Nat.lor (maskp n d inv k 2381) (maskp n d inv k 2383))))))

def comb350 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2389) (Nat.lor (maskp n d inv k 2393) (maskp n d inv k 2399))) (Nat.lor (maskp n d inv k 2411) (Nat.lor (maskp n d inv k 2417) (maskp n d inv k 2423)))) (Nat.lor (Nat.lor (maskp n d inv k 2437) (Nat.lor (maskp n d inv k 2441) (maskp n d inv k 2447))) (Nat.lor (maskp n d inv k 2459) (Nat.lor (maskp n d inv k 2467) (maskp n d inv k 2473))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2477) (Nat.lor (maskp n d inv k 2503) (maskp n d inv k 2521))) (Nat.lor (maskp n d inv k 2531) (Nat.lor (maskp n d inv k 2539) (maskp n d inv k 2543)))) (Nat.lor (Nat.lor (maskp n d inv k 2549) (Nat.lor (maskp n d inv k 2551) (maskp n d inv k 2557))) (Nat.lor (Nat.lor (maskp n d inv k 2579) (maskp n d inv k 2591)) (Nat.lor (maskp n d inv k 2593) (maskp n d inv k 2609)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2617) (Nat.lor (maskp n d inv k 2621) (maskp n d inv k 2633))) (Nat.lor (maskp n d inv k 2647) (Nat.lor (maskp n d inv k 2657) (maskp n d inv k 2659)))) (Nat.lor (Nat.lor (maskp n d inv k 2663) (Nat.lor (maskp n d inv k 2671) (maskp n d inv k 2677))) (Nat.lor (maskp n d inv k 2683) (Nat.lor (maskp n d inv k 2687) (maskp n d inv k 2689))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2693) (Nat.lor (maskp n d inv k 2699) (maskp n d inv k 2707))) (Nat.lor (maskp n d inv k 2711) (Nat.lor (maskp n d inv k 2713) (maskp n d inv k 2719)))) (Nat.lor (Nat.lor (maskp n d inv k 2729) (Nat.lor (maskp n d inv k 2731) (maskp n d inv k 2741))) (Nat.lor (Nat.lor (maskp n d inv k 2749) (maskp n d inv k 2753)) (Nat.lor (maskp n d inv k 2767) (maskp n d inv k 2777))))))

def comb400 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2789) (Nat.lor (maskp n d inv k 2791) (maskp n d inv k 2797))) (Nat.lor (maskp n d inv k 2801) (Nat.lor (maskp n d inv k 2803) (maskp n d inv k 2819)))) (Nat.lor (Nat.lor (maskp n d inv k 2833) (Nat.lor (maskp n d inv k 2837) (maskp n d inv k 2843))) (Nat.lor (maskp n d inv k 2851) (Nat.lor (maskp n d inv k 2857) (maskp n d inv k 2861))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2879) (Nat.lor (maskp n d inv k 2887) (maskp n d inv k 2897))) (Nat.lor (maskp n d inv k 2903) (Nat.lor (maskp n d inv k 2909) (maskp n d inv k 2917)))) (Nat.lor (Nat.lor (maskp n d inv k 2927) (Nat.lor (maskp n d inv k 2939) (maskp n d inv k 2953))) (Nat.lor (Nat.lor (maskp n d inv k 2957) (maskp n d inv k 2963)) (Nat.lor (maskp n d inv k 2969) (maskp n d inv k 2971)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 2999) (Nat.lor (maskp n d inv k 3001) (maskp n d inv k 3011))) (Nat.lor (maskp n d inv k 3019) (Nat.lor (maskp n d inv k 3023) (maskp n d inv k 3037)))) (Nat.lor (Nat.lor (maskp n d inv k 3041) (Nat.lor (maskp n d inv k 3049) (maskp n d inv k 3061))) (Nat.lor (maskp n d inv k 3067) (Nat.lor (maskp n d inv k 3079) (maskp n d inv k 3083))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3089) (Nat.lor (maskp n d inv k 3109) (maskp n d inv k 3119))) (Nat.lor (maskp n d inv k 3121) (Nat.lor (maskp n d inv k 3137) (maskp n d inv k 3163)))) (Nat.lor (Nat.lor (maskp n d inv k 3167) (Nat.lor (maskp n d inv k 3169) (maskp n d inv k 3181))) (Nat.lor (Nat.lor (maskp n d inv k 3187) (maskp n d inv k 3191)) (Nat.lor (maskp n d inv k 3203) (maskp n d inv k 3209))))))

def comb450 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3217) (Nat.lor (maskp n d inv k 3221) (maskp n d inv k 3229))) (Nat.lor (maskp n d inv k 3251) (Nat.lor (maskp n d inv k 3253) (maskp n d inv k 3257)))) (Nat.lor (Nat.lor (maskp n d inv k 3259) (Nat.lor (maskp n d inv k 3271) (maskp n d inv k 3299))) (Nat.lor (maskp n d inv k 3301) (Nat.lor (maskp n d inv k 3307) (maskp n d inv k 3313))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3319) (Nat.lor (maskp n d inv k 3323) (maskp n d inv k 3329))) (Nat.lor (maskp n d inv k 3331) (Nat.lor (maskp n d inv k 3343) (maskp n d inv k 3347)))) (Nat.lor (Nat.lor (maskp n d inv k 3359) (Nat.lor (maskp n d inv k 3361) (maskp n d inv k 3371))) (Nat.lor (Nat.lor (maskp n d inv k 3373) (maskp n d inv k 3389)) (Nat.lor (maskp n d inv k 3391) (maskp n d inv k 3407)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3413) (Nat.lor (maskp n d inv k 3433) (maskp n d inv k 3449))) (Nat.lor (maskp n d inv k 3457) (Nat.lor (maskp n d inv k 3461) (maskp n d inv k 3463)))) (Nat.lor (Nat.lor (maskp n d inv k 3467) (Nat.lor (maskp n d inv k 3469) (maskp n d inv k 3491))) (Nat.lor (maskp n d inv k 3499) (Nat.lor (maskp n d inv k 3511) (maskp n d inv k 3517))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3527) (Nat.lor (maskp n d inv k 3529) (maskp n d inv k 3533))) (Nat.lor (maskp n d inv k 3539) (Nat.lor (maskp n d inv k 3541) (maskp n d inv k 3547)))) (Nat.lor (Nat.lor (maskp n d inv k 3557) (Nat.lor (maskp n d inv k 3559) (maskp n d inv k 3571))) (Nat.lor (Nat.lor (maskp n d inv k 3581) (maskp n d inv k 3583)) (Nat.lor (maskp n d inv k 3593) (maskp n d inv k 3607))))))

def comb500 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3613) (Nat.lor (maskp n d inv k 3617) (maskp n d inv k 3623))) (Nat.lor (maskp n d inv k 3631) (Nat.lor (maskp n d inv k 3637) (maskp n d inv k 3643)))) (Nat.lor (Nat.lor (maskp n d inv k 3659) (Nat.lor (maskp n d inv k 3671) (maskp n d inv k 3673))) (Nat.lor (maskp n d inv k 3677) (Nat.lor (maskp n d inv k 3691) (maskp n d inv k 3697))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3701) (Nat.lor (maskp n d inv k 3709) (maskp n d inv k 3719))) (Nat.lor (maskp n d inv k 3727) (Nat.lor (maskp n d inv k 3733) (maskp n d inv k 3739)))) (Nat.lor (Nat.lor (maskp n d inv k 3761) (Nat.lor (maskp n d inv k 3767) (maskp n d inv k 3769))) (Nat.lor (Nat.lor (maskp n d inv k 3779) (maskp n d inv k 3793)) (Nat.lor (maskp n d inv k 3797) (maskp n d inv k 3803)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3821) (Nat.lor (maskp n d inv k 3823) (maskp n d inv k 3833))) (Nat.lor (maskp n d inv k 3847) (Nat.lor (maskp n d inv k 3851) (maskp n d inv k 3853)))) (Nat.lor (Nat.lor (maskp n d inv k 3863) (Nat.lor (maskp n d inv k 3877) (maskp n d inv k 3881))) (Nat.lor (maskp n d inv k 3889) (Nat.lor (maskp n d inv k 3907) (maskp n d inv k 3911))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 3917) (Nat.lor (maskp n d inv k 3919) (maskp n d inv k 3923))) (Nat.lor (maskp n d inv k 3929) (Nat.lor (maskp n d inv k 3931) (maskp n d inv k 3943)))) (Nat.lor (Nat.lor (maskp n d inv k 3947) (Nat.lor (maskp n d inv k 3967) (maskp n d inv k 3989))) (Nat.lor (Nat.lor (maskp n d inv k 4001) (maskp n d inv k 4003)) (Nat.lor (maskp n d inv k 4007) (maskp n d inv k 4013))))))

def comb550 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4019) (Nat.lor (maskp n d inv k 4021) (maskp n d inv k 4027))) (Nat.lor (maskp n d inv k 4049) (Nat.lor (maskp n d inv k 4051) (maskp n d inv k 4057)))) (Nat.lor (Nat.lor (maskp n d inv k 4073) (Nat.lor (maskp n d inv k 4079) (maskp n d inv k 4091))) (Nat.lor (maskp n d inv k 4093) (Nat.lor (maskp n d inv k 4099) (maskp n d inv k 4111))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4127) (Nat.lor (maskp n d inv k 4129) (maskp n d inv k 4133))) (Nat.lor (maskp n d inv k 4139) (Nat.lor (maskp n d inv k 4153) (maskp n d inv k 4157)))) (Nat.lor (Nat.lor (maskp n d inv k 4159) (Nat.lor (maskp n d inv k 4177) (maskp n d inv k 4201))) (Nat.lor (Nat.lor (maskp n d inv k 4211) (maskp n d inv k 4217)) (Nat.lor (maskp n d inv k 4219) (maskp n d inv k 4229)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4231) (Nat.lor (maskp n d inv k 4241) (maskp n d inv k 4243))) (Nat.lor (maskp n d inv k 4253) (Nat.lor (maskp n d inv k 4259) (maskp n d inv k 4261)))) (Nat.lor (Nat.lor (maskp n d inv k 4271) (Nat.lor (maskp n d inv k 4273) (maskp n d inv k 4283))) (Nat.lor (maskp n d inv k 4289) (Nat.lor (maskp n d inv k 4297) (maskp n d inv k 4327))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4337) (Nat.lor (maskp n d inv k 4339) (maskp n d inv k 4349))) (Nat.lor (maskp n d inv k 4357) (Nat.lor (maskp n d inv k 4363) (maskp n d inv k 4373)))) (Nat.lor (Nat.lor (maskp n d inv k 4391) (Nat.lor (maskp n d inv k 4397) (maskp n d inv k 4409))) (Nat.lor (Nat.lor (maskp n d inv k 4421) (maskp n d inv k 4423)) (Nat.lor (maskp n d inv k 4441) (maskp n d inv k 4447))))))

def comb600 (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4451) (Nat.lor (maskp n d inv k 4457) (maskp n d inv k 4463))) (Nat.lor (Nat.lor (maskp n d inv k 4481) (maskp n d inv k 4483)) (Nat.lor (maskp n d inv k 4493) (maskp n d inv k 4507)))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4513) (maskp n d inv k 4517)) (Nat.lor (maskp n d inv k 4519) (maskp n d inv k 4523))) (Nat.lor (Nat.lor (maskp n d inv k 4547) (maskp n d inv k 4549)) (Nat.lor (maskp n d inv k 4561) (maskp n d inv k 4567))))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4583) (Nat.lor (maskp n d inv k 4591) (maskp n d inv k 4597))) (Nat.lor (Nat.lor (maskp n d inv k 4603) (maskp n d inv k 4621)) (Nat.lor (maskp n d inv k 4637) (maskp n d inv k 4639)))) (Nat.lor (Nat.lor (Nat.lor (maskp n d inv k 4643) (maskp n d inv k 4649)) (Nat.lor (maskp n d inv k 4651) (maskp n d inv k 4657))) (Nat.lor (Nat.lor (maskp n d inv k 4663) (maskp n d inv k 4673)) (Nat.lor (maskp n d inv k 4679) (maskp n d inv k 4691)))))

def sieve (n d inv k : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (comb0 n d inv k) (Nat.lor (comb50 n d inv k) (comb100 n d inv k))) (Nat.lor (comb150 n d inv k) (Nat.lor (comb200 n d inv k) (comb250 n d inv k)))) (Nat.lor (Nat.lor (comb300 n d inv k) (Nat.lor (comb350 n d inv k) (comb400 n d inv k))) (Nat.lor (Nat.lor (comb450 n d inv k) (comb500 n d inv k)) (Nat.lor (comb550 n d inv k) (comb600 n d inv k))))

def expandStage (N d x : ℕ) : ℕ :=
  Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul 7 d)))
    (Nat.mul
      (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 N)) 1)
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 d)) 1))
      (Nat.sub (Nat.shiftLeft 1 d) 1))

def expand (n x : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) (fun u => u)
    (fun d f u => f (expandStage n (Nat.shiftLeft 1 d) u)) (Nat.log2 n) x

def c0_0 (n d inv : ℕ) := Nat.land (Nat.sub (Nat.shiftLeft 1 n) 1) (sieve n d inv 1)

def c0_1 (n d inv : ℕ) := Nat.land (c0_0 n d inv) (sieve n d inv 11)

def c1_1 (n d inv : ℕ) := Nat.lor (c0_0 n d inv) (Nat.land (Nat.sub (Nat.shiftLeft 1 n) 1) (sieve n d inv 11))

def c0_2 (n d inv : ℕ) := Nat.land (c0_1 n d inv) (sieve n d inv 13)

def c1_2 (n d inv : ℕ) := Nat.lor (c0_1 n d inv) (Nat.land (c1_1 n d inv) (sieve n d inv 13))

def c2_2 (n d inv : ℕ) := Nat.lor (c1_1 n d inv) (Nat.land (Nat.sub (Nat.shiftLeft 1 n) 1) (sieve n d inv 13))

def c0_3 (n d inv : ℕ) := Nat.land (c0_2 n d inv) (sieve n d inv 17)

def c1_3 (n d inv : ℕ) := Nat.lor (c0_2 n d inv) (Nat.land (c1_2 n d inv) (sieve n d inv 17))

def c2_3 (n d inv : ℕ) := Nat.lor (c1_2 n d inv) (Nat.land (c2_2 n d inv) (sieve n d inv 17))

def c3_3 (n d inv : ℕ) := Nat.lor (c2_2 n d inv) (Nat.land (Nat.sub (Nat.shiftLeft 1 n) 1) (sieve n d inv 17))

def c0_4 (n d inv : ℕ) := Nat.land (c0_3 n d inv) (sieve n d inv 19)

def c1_4 (n d inv : ℕ) := Nat.lor (c0_3 n d inv) (Nat.land (c1_3 n d inv) (sieve n d inv 19))

def c2_4 (n d inv : ℕ) := Nat.lor (c1_3 n d inv) (Nat.land (c2_3 n d inv) (sieve n d inv 19))

def c3_4 (n d inv : ℕ) := Nat.lor (c2_3 n d inv) (Nat.land (c3_3 n d inv) (sieve n d inv 19))

def c0_5 (n d inv : ℕ) := Nat.land (c0_4 n d inv) (sieve n d inv 23)

def c1_5 (n d inv : ℕ) := Nat.lor (c0_4 n d inv) (Nat.land (c1_4 n d inv) (sieve n d inv 23))

def c2_5 (n d inv : ℕ) := Nat.lor (c1_4 n d inv) (Nat.land (c2_4 n d inv) (sieve n d inv 23))

def c3_5 (n d inv : ℕ) := Nat.lor (c2_4 n d inv) (Nat.land (c3_4 n d inv) (sieve n d inv 23))

def c0_6 (n d inv : ℕ) := Nat.land (c0_5 n d inv) (sieve n d inv 29)

def c1_6 (n d inv : ℕ) := Nat.lor (c0_5 n d inv) (Nat.land (c1_5 n d inv) (sieve n d inv 29))

def c2_6 (n d inv : ℕ) := Nat.lor (c1_5 n d inv) (Nat.land (c2_5 n d inv) (sieve n d inv 29))

def c3_6 (n d inv : ℕ) := Nat.lor (c2_5 n d inv) (Nat.land (c3_5 n d inv) (sieve n d inv 29))

def c0_7 (n d inv : ℕ) := Nat.land (c0_6 n d inv) (sieve n d inv 31)

def c1_7 (n d inv : ℕ) := Nat.lor (c0_6 n d inv) (Nat.land (c1_6 n d inv) (sieve n d inv 31))

def c2_7 (n d inv : ℕ) := Nat.lor (c1_6 n d inv) (Nat.land (c2_6 n d inv) (sieve n d inv 31))

def c3_7 (n d inv : ℕ) := Nat.lor (c2_6 n d inv) (Nat.land (c3_6 n d inv) (sieve n d inv 31))

def c0_8 (n d inv : ℕ) := Nat.land (c0_7 n d inv) (sieve n d inv 37)

def c1_8 (n d inv : ℕ) := Nat.lor (c0_7 n d inv) (Nat.land (c1_7 n d inv) (sieve n d inv 37))

def c2_8 (n d inv : ℕ) := Nat.lor (c1_7 n d inv) (Nat.land (c2_7 n d inv) (sieve n d inv 37))

def c3_8 (n d inv : ℕ) := Nat.lor (c2_7 n d inv) (Nat.land (c3_7 n d inv) (sieve n d inv 37))

def c0_9 (n d inv : ℕ) := Nat.land (c0_8 n d inv) (sieve n d inv 41)

def c1_9 (n d inv : ℕ) := Nat.lor (c0_8 n d inv) (Nat.land (c1_8 n d inv) (sieve n d inv 41))

def c2_9 (n d inv : ℕ) := Nat.lor (c1_8 n d inv) (Nat.land (c2_8 n d inv) (sieve n d inv 41))

def c3_9 (n d inv : ℕ) := Nat.lor (c2_8 n d inv) (Nat.land (c3_8 n d inv) (sieve n d inv 41))

def c0_10 (n d inv : ℕ) := Nat.land (c0_9 n d inv) (sieve n d inv 43)

def c1_10 (n d inv : ℕ) := Nat.lor (c0_9 n d inv) (Nat.land (c1_9 n d inv) (sieve n d inv 43))

def c2_10 (n d inv : ℕ) := Nat.lor (c1_9 n d inv) (Nat.land (c2_9 n d inv) (sieve n d inv 43))

def c3_10 (n d inv : ℕ) := Nat.lor (c2_9 n d inv) (Nat.land (c3_9 n d inv) (sieve n d inv 43))

def c0_11 (n d inv : ℕ) := Nat.land (c0_10 n d inv) (sieve n d inv 47)

def c1_11 (n d inv : ℕ) := Nat.lor (c0_10 n d inv) (Nat.land (c1_10 n d inv) (sieve n d inv 47))

def c2_11 (n d inv : ℕ) := Nat.lor (c1_10 n d inv) (Nat.land (c2_10 n d inv) (sieve n d inv 47))

def c3_11 (n d inv : ℕ) := Nat.lor (c2_10 n d inv) (Nat.land (c3_10 n d inv) (sieve n d inv 47))

def c0_12 (n d inv : ℕ) := Nat.land (c0_11 n d inv) (sieve n d inv 53)

def c1_12 (n d inv : ℕ) := Nat.lor (c0_11 n d inv) (Nat.land (c1_11 n d inv) (sieve n d inv 53))

def c2_12 (n d inv : ℕ) := Nat.lor (c1_11 n d inv) (Nat.land (c2_11 n d inv) (sieve n d inv 53))

def c3_12 (n d inv : ℕ) := Nat.lor (c2_11 n d inv) (Nat.land (c3_11 n d inv) (sieve n d inv 53))

def c0_13 (n d inv : ℕ) := Nat.land (c0_12 n d inv) (sieve n d inv 59)

def c1_13 (n d inv : ℕ) := Nat.lor (c0_12 n d inv) (Nat.land (c1_12 n d inv) (sieve n d inv 59))

def c2_13 (n d inv : ℕ) := Nat.lor (c1_12 n d inv) (Nat.land (c2_12 n d inv) (sieve n d inv 59))

def c3_13 (n d inv : ℕ) := Nat.lor (c2_12 n d inv) (Nat.land (c3_12 n d inv) (sieve n d inv 59))

def c0_14 (n d inv : ℕ) := Nat.land (c0_13 n d inv) (sieve n d inv 61)

def c1_14 (n d inv : ℕ) := Nat.lor (c0_13 n d inv) (Nat.land (c1_13 n d inv) (sieve n d inv 61))

def c2_14 (n d inv : ℕ) := Nat.lor (c1_13 n d inv) (Nat.land (c2_13 n d inv) (sieve n d inv 61))

def c3_14 (n d inv : ℕ) := Nat.lor (c2_13 n d inv) (Nat.land (c3_13 n d inv) (sieve n d inv 61))

def c0_15 (n d inv : ℕ) := Nat.land (c0_14 n d inv) (sieve n d inv 67)

def c1_15 (n d inv : ℕ) := Nat.lor (c0_14 n d inv) (Nat.land (c1_14 n d inv) (sieve n d inv 67))

def c2_15 (n d inv : ℕ) := Nat.lor (c1_14 n d inv) (Nat.land (c2_14 n d inv) (sieve n d inv 67))

def c3_15 (n d inv : ℕ) := Nat.lor (c2_14 n d inv) (Nat.land (c3_14 n d inv) (sieve n d inv 67))

def c0_16 (n d inv : ℕ) := Nat.land (c0_15 n d inv) (sieve n d inv 71)

def c1_16 (n d inv : ℕ) := Nat.lor (c0_15 n d inv) (Nat.land (c1_15 n d inv) (sieve n d inv 71))

def c2_16 (n d inv : ℕ) := Nat.lor (c1_15 n d inv) (Nat.land (c2_15 n d inv) (sieve n d inv 71))

def c3_16 (n d inv : ℕ) := Nat.lor (c2_15 n d inv) (Nat.land (c3_15 n d inv) (sieve n d inv 71))

def h0 (n d inv : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (expand n (c0_16 n d inv))) (Nat.add (Nat.mul 4 (expand n (c0_15 n d inv))) (Nat.add (Nat.mul 6 (expand n (c0_14 n d inv))) (Nat.add (Nat.mul 2 (expand n (c0_13 n d inv))) (Nat.add (Nat.mul 6 (expand n (c0_12 n d inv))) (Nat.add (Nat.mul 6 (expand n (c0_11 n d inv))) (Nat.add (Nat.mul 4 (expand n (c0_10 n d inv))) (Nat.add (Nat.mul 2 (expand n (c0_9 n d inv))) (Nat.add (Nat.mul 4 (expand n (c0_8 n d inv))) (Nat.add (Nat.mul 6 (expand n (c0_7 n d inv))) (Nat.add (Nat.mul 2 (expand n (c0_6 n d inv))) (Nat.add (Nat.mul 6 (expand n (c0_5 n d inv))) (Nat.add (Nat.mul 4 (expand n (c0_4 n d inv))) (Nat.add (Nat.mul 2 (expand n (c0_3 n d inv))) (Nat.add (Nat.mul 4 (expand n (c0_2 n d inv))) (Nat.add (Nat.mul 2 (expand n (c0_1 n d inv))) (Nat.add (Nat.mul 10 (expand n (c0_0 n d inv))) (Nat.mul 1 (units n))))))))))))))))))

def h1 (n d inv : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (expand n (c1_16 n d inv))) (Nat.add (Nat.mul 4 (expand n (c1_15 n d inv))) (Nat.add (Nat.mul 6 (expand n (c1_14 n d inv))) (Nat.add (Nat.mul 2 (expand n (c1_13 n d inv))) (Nat.add (Nat.mul 6 (expand n (c1_12 n d inv))) (Nat.add (Nat.mul 6 (expand n (c1_11 n d inv))) (Nat.add (Nat.mul 4 (expand n (c1_10 n d inv))) (Nat.add (Nat.mul 2 (expand n (c1_9 n d inv))) (Nat.add (Nat.mul 4 (expand n (c1_8 n d inv))) (Nat.add (Nat.mul 6 (expand n (c1_7 n d inv))) (Nat.add (Nat.mul 2 (expand n (c1_6 n d inv))) (Nat.add (Nat.mul 6 (expand n (c1_5 n d inv))) (Nat.add (Nat.mul 4 (expand n (c1_4 n d inv))) (Nat.add (Nat.mul 2 (expand n (c1_3 n d inv))) (Nat.add (Nat.mul 4 (expand n (c1_2 n d inv))) (Nat.add (Nat.mul 2 (expand n (c1_1 n d inv))) (Nat.mul 11 (units n)))))))))))))))))

def h2 (n d inv : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (expand n (c2_16 n d inv))) (Nat.add (Nat.mul 4 (expand n (c2_15 n d inv))) (Nat.add (Nat.mul 6 (expand n (c2_14 n d inv))) (Nat.add (Nat.mul 2 (expand n (c2_13 n d inv))) (Nat.add (Nat.mul 6 (expand n (c2_12 n d inv))) (Nat.add (Nat.mul 6 (expand n (c2_11 n d inv))) (Nat.add (Nat.mul 4 (expand n (c2_10 n d inv))) (Nat.add (Nat.mul 2 (expand n (c2_9 n d inv))) (Nat.add (Nat.mul 4 (expand n (c2_8 n d inv))) (Nat.add (Nat.mul 6 (expand n (c2_7 n d inv))) (Nat.add (Nat.mul 2 (expand n (c2_6 n d inv))) (Nat.add (Nat.mul 6 (expand n (c2_5 n d inv))) (Nat.add (Nat.mul 4 (expand n (c2_4 n d inv))) (Nat.add (Nat.mul 2 (expand n (c2_3 n d inv))) (Nat.add (Nat.mul 4 (expand n (c2_2 n d inv))) (Nat.mul 13 (units n))))))))))))))))

def h3 (n d inv : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (expand n (c3_16 n d inv))) (Nat.add (Nat.mul 4 (expand n (c3_15 n d inv))) (Nat.add (Nat.mul 6 (expand n (c3_14 n d inv))) (Nat.add (Nat.mul 2 (expand n (c3_13 n d inv))) (Nat.add (Nat.mul 6 (expand n (c3_12 n d inv))) (Nat.add (Nat.mul 6 (expand n (c3_11 n d inv))) (Nat.add (Nat.mul 4 (expand n (c3_10 n d inv))) (Nat.add (Nat.mul 2 (expand n (c3_9 n d inv))) (Nat.add (Nat.mul 4 (expand n (c3_8 n d inv))) (Nat.add (Nat.mul 6 (expand n (c3_7 n d inv))) (Nat.add (Nat.mul 2 (expand n (c3_6 n d inv))) (Nat.add (Nat.mul 6 (expand n (c3_5 n d inv))) (Nat.add (Nat.mul 4 (expand n (c3_4 n d inv))) (Nat.add (Nat.mul 2 (expand n (c3_3 n d inv))) (Nat.mul 17 (units n)))))))))))))))

def sectionOf (v k : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight v (Nat.shiftLeft k 9)) (Nat.sub (Nat.shiftLeft 1 512) 1)

def slot (a i : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight a (Nat.mul i 8)) 255) 90

def draw (M x i a0 a1 a2 a3 rest : ℕ) : ℕ :=
  bif Nat.beq (Nat.gcd (Nat.add x (slot a0 i)) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x (slot a1 i)) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x (slot a2 i)) M) 1 then 1 else
  bif Nat.beq (Nat.gcd (Nat.add x (slot a3 i)) M) 1 then 1 else
  rest

def run (M s d k a0 a1 a2 a3 : ℕ) (rest : ℕ → ℕ) : ℕ :=
  tree (fun i => let x := tick s d (Nat.add (Nat.shiftLeft k 6) i)
                 draw M x i a0 a1 a2 a3 (rest x)) 6 0

def piece (n M s d : ℕ) (rest : ℕ → ℕ) (k : ℕ) : ℕ :=
  run M s d k
    (sectionOf (h0 (Nat.shiftLeft 1 n) d (strideInv s)) k)
    (sectionOf (h1 (Nat.shiftLeft 1 n) d (strideInv s)) k)
    (sectionOf (h2 (Nat.shiftLeft 1 n) d (strideInv s)) k)
    (sectionOf (h3 (Nat.shiftLeft 1 n) d (strideInv s)) k) rest

def route (n M s d : ℕ) (rest : ℕ → ℕ) : Bool :=
  Nat.beq (tree (piece n M s d rest) (Nat.sub n 6) 0) 1

def block (n M s d : ℕ) : Bool :=
  route n M s d (fun x => PairWin.test M x s)

def low (n M s d D R : ℕ) : Bool :=
  route n M s d (fun x => Rush.sprint M x D R)

lemma slot_le (a i : ℕ) : slot a i ≤ 89 := by
  have h := Nat.mod_lt (Nat.land (Nat.shiftRight a (Nat.mul i 8)) 255) (show 0 < 90 by decide)
  exact Nat.le_of_lt_succ h

lemma draw_spec {M x i a0 a1 a2 a3 rest : ℕ} (ok : draw M x i a0 a1 a2 a3 rest = 1) :
    (∃ y, x ≤ y ∧ y ≤ x+89 ∧ Nat.gcd y M = 1) ∨ rest = 1 := by
  unfold draw at ok
  rcases Rush.branch ok with h|ok
  · exact Or.inl ⟨x+slot a0 i, Nat.le_add_right _ _, Nat.add_le_add_left (slot_le a0 i) x,
      Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact Or.inl ⟨x+slot a1 i, Nat.le_add_right _ _, Nat.add_le_add_left (slot_le a1 i) x,
      Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact Or.inl ⟨x+slot a2 i, Nat.le_add_right _ _, Nat.add_le_add_left (slot_le a2 i) x,
      Nat.eq_of_beq_eq_true h⟩
  rcases Rush.branch ok with h|ok
  · exact Or.inl ⟨x+slot a3 i, Nat.le_add_right _ _, Nat.add_le_add_left (slot_le a3 i) x,
      Nat.eq_of_beq_eq_true h⟩
  exact Or.inr ok

lemma run_spec {M s d k i a0 a1 a2 a3 : ℕ} {rest : ℕ → ℕ} (ok : run M s d k a0 a1 a2 a3 rest = 1)
    (hi : i < 64) :
    let x := tick s d (64*k+i)
    (∃ y, x ≤ y ∧ y ≤ x+89 ∧ Nat.gcd y M = 1) ∨ rest x = 1 := by
  let g := fun j => let x := tick s d (Nat.add (Nat.shiftLeft k 6) j)
                    draw M x j a0 a1 a2 a3 (rest x)
  have ec : tree g 6 0 = 1 := ok
  have h : g i ∣ 1 := ec ▸
    (tree_dvd (f:=g) (n:=6) (Nat.zero_le i) (by simpa using hi))
  have v := draw_spec (M:=M) (x:=tick s d (Nat.add (Nat.shiftLeft k 6) i))
      (i:=i) (a0:=a0) (a1:=a1) (a2:=a2) (a3:=a3)
      (rest:=rest (tick s d (Nat.add (Nat.shiftLeft k 6) i))) (Nat.eq_one_of_dvd_one h)
  rw [show Nat.add (Nat.shiftLeft k 6) i = 64*k+i by
    change (k <<< 6) + i = 64*k+i
    rw [Nat.shiftLeft_eq, Nat.mul_comm k]] at v
  exact v

lemma route_spec {n M s d i : ℕ} {rest : ℕ → ℕ}
    (ok : route n M s d rest = true) (hi : i < 2^n) :
    let x := tick s d i
    (∃ y, x ≤ y ∧ y ≤ x+89 ∧ Nat.gcd y M = 1) ∨ rest x = 1 := by
  have ec : tree (piece n M s d rest) (n-6) 0 = 1 := Nat.eq_of_beq_eq_true ok
  have big : 2^n ≤ 64 * 2^(n-6) := by
    have u : 2^n ≤ (2:ℕ)^(6+(n-6)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at u
    exact u
  have kk : i / 64 < 0 + 2^(n-6) := by omega
  have h : piece n M s d rest (i/64) ∣ 1 := ec ▸
    (tree_dvd (f:=piece n M s d rest) (n:=n-6) (Nat.zero_le _) kk)
  unfold piece at h
  have v := run_spec (i:=i%64) (Nat.eq_one_of_dvd_one h) (Nat.mod_lt _ (by decide))
  dsimp only at v
  rw [Nat.div_add_mod] at v
  exact v

theorem cover {B M n s d L : ℕ} (good : Rush.Supported M B)
    (sp : 0 < s) (sl : max (s+89) 420 ≤ L) (_sz : L < 100000000)
    (lo : 421 < s*d) (hi : s*(d+2^n)+420 ≤ B^2)
    (cert : block n M s d = true) :
    Windows (s*d+89) (s*(d+2^n)+89) L := by
  intro w l h
  let r := w-89
  have e : w = r + 89 := by unfold r; omega
  have p : d ≤ r/s := (Nat.le_div_iff_mul_le sp).mpr (by rw [Nat.mul_comm];omega)
  have q : r/s < d+2^n := (Nat.div_lt_iff_lt_mul sp).mpr (by rw [Nat.mul_comm];omega)
  unfold block at cert
  have u := route_spec (i:=r/s-d) cert (by omega)
  dsimp only at u
  have at_tick : tick s d (r/s-d) = s*(r/s) := congrArg (s*·) (by omega : d+(r/s-d) = r/s)
  rw [at_tick] at u
  let x := s*(r/s)
  have hx : x ≤ r := Nat.mul_div_le _ _
  have xl : r < x+s := by
    have a := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self (r/s))
    rw [Nat.succ_mul, Nat.mul_comm (r/s)] at a
    exact a
  have large : 421 < x := lo.trans_le (Nat.mul_le_mul_left _ p)
  have below : x ≤ s*(d+2^n) := Nat.mul_le_mul_left _ q.le
  rcases u with ⟨y,ya,yb,cop⟩ | v
  · exact ⟨y,by omega,by omega,Rush.sound good (by omega) (by omega) cop⟩
  obtain ⟨y,ya,yb,one,small,cop⟩ := PairWin.point (w:=w) large (by omega) (by omega) sl v
  exact ⟨y,by omega,ya,Rush.sound good one (by omega) cop⟩

theorem low_cover {B M n s d L D R : ℕ} (good : Rush.Supported M B) (right : 89 ≤ R)
    (sp : 0 < s) (sl : s+D+R ≤ L) (sz : L < 100000000)
    (lo : D+1 < s*d) (hi : s*(d+2^n)+R ≤ B^2)
    (cert : low n M s d D R = true) :
    Windows (s*d+R) (s*(d+2^n)+R) L := by
  intro w l h
  let r := w-R
  have e : w = r + R := by unfold r; omega
  have p : d ≤ r/s := (Nat.le_div_iff_mul_le sp).mpr (by rw [Nat.mul_comm];omega)
  have q : r/s < d+2^n := (Nat.div_lt_iff_lt_mul sp).mpr (by rw [Nat.mul_comm];omega)
  unfold low at cert
  have u := route_spec (i:=r/s-d) cert (by omega)
  dsimp only at u
  have at_tick : tick s d (r/s-d) = s*(r/s) := congrArg (s*·) (by omega : d+(r/s-d) = r/s)
  rw [at_tick] at u
  let x := s*(r/s)
  have hx : x ≤ r := Nat.mul_div_le _ _
  have xl : r < x+s := by
    have a := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self (r/s))
    rw [Nat.succ_mul, Nat.mul_comm (r/s)] at a
    exact a
  have large : D+1 < x := lo.trans_le (Nat.mul_le_mul_left _ p)
  have below : x ≤ s*(d+2^n) := Nat.mul_le_mul_left _ q.le
  rcases u with ⟨y,ya,yb,cop⟩ | v
  · exact ⟨y,by omega,by omega,Rush.sound good (by omega) (by omega) cop⟩
  obtain ⟨y,ya,yb,cop⟩ := Rush.locate right (by omega : D+R < 100000000) v
  exact ⟨y,by omega,by omega,Rush.sound good (by omega) (by omega) cop⟩

end KaneFinite.Quick
end

/- Source module Tick4096 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_0 : Quick.low 16 Rush.m32747 1680 114000 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_1 : Quick.low 16 Rush.m32747 1680 179536 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_2 : Quick.low 16 Rush.m32747 1680 245072 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_3 : Quick.low 16 Rush.m32747 1680 310608 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_4 : Quick.low 16 Rush.m32747 1680 376144 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_5 : Quick.low 16 Rush.m32747 1680 441680 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_6 : Quick.low 16 Rush.m32747 1680 507216 110 210 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma tick_4096_7 : Quick.low 16 Rush.m32747 1680 572752 110 210 = true := by decide +kernel

theorem windows_4096 : Windows 420 1072324050 2000 := by
  have u0 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_0
  have u1 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_1
  have u2 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_2
  have u3 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_3
  have u4 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_4
  have u5 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_5
  have u6 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_6
  have u7 := Quick.low_cover (L:=2000) Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tick_4096_7
  have z := windows_2048.relax (by decide : 990 ≤ 2000)
  have z := z.chain u0 (by decide)
  have z := z.chain u1 (by decide)
  have z := z.chain u2 (by decide)
  have z := z.chain u3 (by decide)
  have z := z.chain u4 (by decide)
  have z := z.chain u5 (by decide)
  have z := z.chain u6 (by decide)
  have z := z.chain u7 (by decide)
  exact z

end KaneFinite
end

/- Source module TickRange4 -/
section
namespace KaneFinite

theorem small_4096 {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 256 ≤ H) (cap : H ≤ 4096) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3) :
    c.descFactorial H ≠ w.descFactorial h := by
  by_cases short : H ≤ 2048
  · exact small_2048 pa span low short ph hs sep bound cube
  intro eq
  have hw := KaneRange.ceiling pa span low (by omega) ph hs sep bound cube eq
  have z : w < 2^62 := hw.trans (by decide)
  by_cases left0 : H ≤ 3456
  · have cc : c < 540000000 :=
      KaneRange.endpoint (m:=29) left0 span cube (by decide) (by decide)
    exact cut_window (E:=2048) (M:=31) (K:=32) windows_4096
      (by omega) sep ph hs (by decide) (by omega) z cc
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) eq
  have cc : c < 860000000 :=
    KaneRange.endpoint (m:=29) cap span cube (by decide) (by decide)
  exact cut_window (E:=3456) (M:=31) (K:=32) windows_4096
    (by omega) sep ph hs (by decide) (by omega) z cc
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) eq

end KaneFinite
end

/- Source module LiteMidBrace -/
section
namespace KaneFinite.Mid

/- A defect of at least 23 forces the upper factorial interval to contain
   a multiple of 2^22. Bracket half this multiple by two small prime offsets.
   The two doubled primes cannot both miss the upper interval. -/
def center (k : ℕ) : ℕ :=
  Nat.mul 210 (Nat.div (Nat.mul 2097152 k) 210)

def probe (k : ℕ) : Bool :=
  let q := center k
  Nat.ble (PairWin.look (Nat.sub q) Rush.m189477) 420 &&
  Nat.ble (PairWin.look (Nat.add (Nat.add q 210)) Rush.m189477) 420

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
lemma probes : Nat.beq (tree (fun i => (probe (Nat.succ i)).toNat) 14 0) 1 =
    true := by decide +kernel

lemma bracket {k : ℕ} (lo : 0 < k) (hi : k < 2^14) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      2*p ≤ 2^22*k ∧ 2^22*k ≤ 2*q ∧ q ≤ p+1050 := by
  have ok := all_true (f:=fun i => probe (Nat.succ i)) (i:=k-1) probes (by omega)
  rw [show (k-1).succ = k by omega] at ok
  have checks := Bool.and_eq_true_iff.mp ok
  let y := center k
  have pos : y ≤ 2097152*k ∧ 2097152*k < y+210 := by
    change 210*(2097152*k/210) ≤ 2097152*k ∧ 2097152*k < 210*(2097152*k/210)+210
    omega
  let a := PairWin.look (Nat.sub y) Rush.m189477
  let b := PairWin.look (Nat.add (y+210)) Rush.m189477
  have ha : a ≤ 420 := Nat.le_of_ble_eq_true checks.1
  have hb : b ≤ 420 := Nat.le_of_ble_eq_true checks.2
  have ca : Nat.gcd (y-a) Rush.m189477 = 1 := PairWin.look_ok (f:=Nat.sub y) ha
  have cb : Nat.gcd (y+210+b) Rush.m189477 = 1 := PairWin.look_ok (f:=Nat.add (y+210)) hb
  exact ⟨y-a,y+210+b, Rush.sound Rush.verified189477 (by omega) (by omega) ca,
    Rush.sound Rush.verified189477 (by omega) (by omega) cb, by omega, by omega, by omega⟩

lemma contains {c H w h : ℕ} (ph : 0<h) (hw : h≤w) (hs : h≤H)
    (eq : c.descFactorial H = w.descFactorial h) (gap : h+23 ≤ H) :
    ∃ x : ℕ, w-h < x ∧ x ≤ w ∧ 2^22 ∣ x := by
  by_cases wide : 2^22 ≤ h
  · exact ⟨2^22*(w/2^22),by omega,by omega,dvd_mul_right _ _⟩
  have e : KaneRange.binary 24 = 22 := by decide
  simpa only [e] using KaneDyadic.high_deficit (B:=24) ph hw hs (by omega)
    eq (by decide) (by rw [e]; omega)

end KaneFinite.Mid
end

/- Source module LiteMidLag -/
section
namespace KaneFinite.Mid
set_option maxRecDepth 8192 in
theorem tight {c H w h : ℕ} (hc : H ≤ c) (low : 4096 < H) (cap : H ≤ 8500000)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (start : 1072324050 ≤ w) (top : w < 2^36)
    (eq : c.descFactorial H = w.descFactorial h) : H ≤ h+22 := by
  have hw : h ≤ w := by omega
  have lag : H ≤ h+39 := by
    have k : H < h+40 := KaneRange.deficit hw hs eq top (by decide) (by decide) (by decide)
    omega
  have cut : 344930000000 + 9828*(w+1) ≤ 40580*(w/3) := by
    have div : w ≤ 3*(w/3)+2 := by omega
    linarith only [div,start]
  have size : w-(c-H) ≤ w/3 :=
    gap_from_lag (B:=w+1) (W:=36) hc (by omega) (by omega) hs eq cap low
      (by omega) (by omega) lag (by decide) cut
  by_contra! fail
  obtain ⟨x,l,r,k,rfl⟩ := contains ph hw hs eq (by omega)
  obtain ⟨p,q,pp,pq,le,ge,near⟩ := bracket (k:=k) (by omega) (by omega)
  by_cases hit : w-h < 2*p
  · have bad := no_large_prime (k:=2) hc sep eq pp hit (by omega)
    omega
  have bad := no_large_prime (k:=2) hc sep eq pq (by omega) (by omega)
  omega

end KaneFinite.Mid
end

/- Source module LiteMidAdvance -/
section
namespace KaneFinite

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5000 in
theorem after_4096_from {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 4096 < H) (cap : H ≤ 8500000) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h)
    (root : Windows 420 1072324050 2000)
    (r0 : Windows 260000509 325000509 509)
    (r1 : Windows 611000509 698286224 509)
    (r2 : Windows 698286644 733200929 929)
    (r3 : Windows 1536000509 1675636873 509)
    (r4 : Windows 1675637293 1728000929 929)
    (r5 : Windows 1728001139 1755429711 1139) : 16384 < H ∧ 49043411741 ≤ w := by
  have hc : H ≤ c := by omega
  have cp : 0 < c := by omega
  have hw : h ≤ w := by omega
  have fit := KaneRange.power hc (by omega : c ≤ w) hs eq
  by_cases high : 2^36 ≤ w
  · have ans : 16384 < H := by
        by_contra! short
        have hw' := KaneRange.ceiling pa span (by omega) cap ph hs sep bound cube eq
        have lag : H < h+64 :=
          KaneRange.deficit hw hs eq (hw'.trans (show 3900000000000000000 < 2^62 by decide))
            (by decide) (by decide) (by decide)
        have cc : c < 45528448176 :=
          KaneRange.endpoint (m:=35) short span cube (by decide) (by decide)
        exact high.not_gt (shrink (E:=4096) fit cp ph hs low.le lag cc
          (by decide) (by decide) (by decide +kernel))
    exact ⟨ans,(by decide : 49043411741 ≤ 2^36).trans high⟩
  have top := Nat.lt_of_not_ge high
  have lag : H ≤ h+39 := by
    have k : H < h+40 := KaneRange.deficit hw hs eq top (by decide) (by decide) (by decide)
    omega
  have start : 1072324050 ≤ w := by
    by_contra! b
    obtain ⟨p,pl,pr,pp⟩ := root w (by omega) b
    exact KaneRange.prime_free hc hw sep eq p (by omega) pr pp
  have lag := Mid.tight hc low cap ph hs sep start top eq
  have z : 4096 < H ∧ 1072324050 ≤ w := ⟨low,start⟩
  have w0 := r0
  have w1 := r1
  have w2 := fast_widen (U:=611000000) (T:=87285715) (V:=122200000)
    (L:=509) (R:=929) w1 (by decide) r2
  have w3 := r3
  have w4 := fast_widen (U:=1536000000) (T:=139636364) (V:=192000000)
    (L:=509) (R:=929) w3 (by decide) r4
  have w5 := fast_widen (U:=1536000000) (T:=192000000) (V:=219428572)
    (L:=929) (R:=1139) w4 (by decide) r5
  have z : 4400 < H ∧ 1190824127 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=4) (M:=4)
      (W:=31) (C:=1064272267) (f:=29) (t:=185)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 4664 < H ∧ 1361183025 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=4) (M:=5)
      (W:=31) (C:=1225312719) (f:=30) (t:=199)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 4944 < H ∧ 1613016387 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=5) (M:=6)
      (W:=31) (C:=1459508138) (f:=30) (t:=211)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 5241 < H ∧ 1912711136 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=6) (M:=7)
      (W:=31) (C:=1738655151) (f:=30) (t:=223)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 5556 < H ∧ 2267601017 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=7) (M:=8)
      (W:=32) (C:=2071369320) (f:=30) (t:=237)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 5890 < H ∧ 2602789422 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=8) (M:=10)
      (W:=32) (C:=2388230166) (f:=31) (t:=251)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 6244 < H ∧ 3087881750 ≤ w :=
    fast_advance (U:=260000000) (T:=65000000) (L:=509) (m:=9) (M:=11)
      (W:=32) (C:=2845239704) (f:=31) (t:=266)
      span cube hc cp ph hs sep eq cap lag z w0 (by decide +kernel)
  have z : 6619 < H ∧ 3663548303 ≤ w :=
    fast_advance (U:=611000000) (T:=122200000) (L:=929) (m:=5) (M:=5)
      (W:=32) (C:=3389278179) (f:=31) (t:=282)
      span cube hc cp ph hs sep eq cap lag z w2 (by decide +kernel)
  have z : 7017 < H ∧ 4348226070 ≤ w :=
    fast_advance (U:=611000000) (T:=122200000) (L:=929) (m:=5) (M:=7)
      (W:=33) (C:=4038168237) (f:=31) (t:=299)
      span cube hc cp ph hs sep eq cap lag z w2 (by decide +kernel)
  have z : 7439 < H ∧ 4999071528 ≤ w :=
    fast_advance (U:=611000000) (T:=87285715) (L:=509) (m:=7) (M:=8)
      (W:=33) (C:=4661066605) (f:=32) (t:=318)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 7886 < H ∧ 5935090426 ≤ w :=
    fast_advance (U:=611000000) (T:=87285715) (L:=509) (m:=8) (M:=9)
      (W:=33) (C:=5552797996) (f:=32) (t:=337)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 8360 < H ∧ 7048048650 ≤ w :=
    fast_advance (U:=611000000) (T:=87285715) (L:=509) (m:=9) (M:=11)
      (W:=33) (C:=6615464158) (f:=32) (t:=357)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 8862 < H ∧ 8368524638 ≤ w :=
    fast_advance (U:=611000000) (T:=87285715) (L:=509) (m:=11) (M:=13)
      (W:=33) (C:=7880189568) (f:=32) (t:=379)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 9394 < H ∧ 9637509680 ≤ w :=
    fast_advance (U:=611000000) (T:=87285715) (L:=509) (m:=13) (M:=15)
      (W:=34) (C:=9101837842) (f:=33) (t:=401)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 9958 < H ∧ 11445909320 ≤ w :=
    fast_advance (U:=611000000) (T:=87285715) (L:=509) (m:=15) (M:=18)
      (W:=34) (C:=10841609057) (f:=33) (t:=426)
      span cube hc cp ph hs sep eq cap lag z w1 (by decide +kernel)
  have z : 10556 < H ∧ 13598616111 ≤ w :=
    fast_advance (U:=1536000000) (T:=219428572) (L:=1139) (m:=7) (M:=8)
      (W:=34) (C:=12914436991) (f:=33) (t:=451)
      span cube hc cp ph hs sep eq cap lag z w5 (by decide +kernel)
  have z : 11190 < H ∧ 16157695165 ≤ w :=
    fast_advance (U:=1536000000) (T:=192000000) (L:=929) (m:=8) (M:=10)
      (W:=34) (C:=15383939155) (f:=33) (t:=478)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 11862 < H ∧ 18633875175 ≤ w :=
    fast_advance (U:=1536000000) (T:=192000000) (L:=929) (m:=10) (M:=12)
      (W:=35) (C:=17786317872) (f:=34) (t:=507)
      span cube hc cp ph hs sep eq cap lag z w4 (by decide +kernel)
  have z : 12574 < H ∧ 22142466481 ≤ w :=
    fast_advance (U:=1536000000) (T:=139636364) (L:=509) (m:=12) (M:=14)
      (W:=35) (C:=21185202848) (f:=34) (t:=538)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 13329 < H ∧ 26318071693 ≤ w :=
    fast_advance (U:=1536000000) (T:=139636364) (L:=509) (m:=14) (M:=17)
      (W:=35) (C:=25235094428) (f:=34) (t:=570)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 14129 < H ∧ 31281968470 ≤ w :=
    fast_advance (U:=1536000000) (T:=139636364) (L:=509) (m:=17) (M:=20)
      (W:=35) (C:=30057058766) (f:=34) (t:=604)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 14977 < H ∧ 36119575035 ≤ w :=
    fast_advance (U:=1536000000) (T:=139636364) (L:=509) (m:=20) (M:=23)
      (W:=36) (C:=34777435193) (f:=35) (t:=641)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 15876 < H ∧ 42942062852 ≤ w :=
    fast_advance (U:=1536000000) (T:=139636364) (L:=509) (m:=23) (M:=27)
      (W:=36) (C:=41423454193) (f:=35) (t:=679)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  have z : 16384 < H ∧ 49043411741 ≤ w :=
    fast_advance (U:=1536000000) (T:=139636364) (L:=509) (m:=27) (M:=31)
      (W:=36) (C:=45528448176) (f:=35) (t:=720)
      span cube hc cp ph hs sep eq cap lag z w3 (by decide +kernel)
  exact ⟨z.1,le_trans (by decide) z.2⟩

end KaneFinite
end

/- Source module LiteMidStrip0 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_0 : Quick.block 16 Rush.m24523 420 619048 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_1 : Quick.block 16 Rush.m24523 420 684584 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_2 : Quick.block 14 Rush.m24523 420 750120 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_3 : Quick.block 12 Rush.m24523 420 766504 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_4 : Quick.block 11 Rush.m24523 420 770600 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_5 : Quick.block 10 Rush.m24523 420 772648 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_0_6 : Quick.block 10 Rush.m24523 420 773672 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma mid_frame_0
    (e0 : Quick.block 16 Rush.m24523 420 619048 = true)
    (e1 : Quick.block 16 Rush.m24523 420 684584 = true)
    (e2 : Quick.block 14 Rush.m24523 420 750120 = true)
    (e3 : Quick.block 12 Rush.m24523 420 766504 = true)
    (e4 : Quick.block 11 Rush.m24523 420 770600 = true)
    (e5 : Quick.block 10 Rush.m24523 420 772648 = true)
    (e6 : Quick.block 10 Rush.m24523 420 773672 = true) :
    Windows 260000509 325000509 509 := by
  have w0 := Quick.cover (n:=16) (s:=420) (d:=619048) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=420) (d:=684584) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=14) (s:=420) (d:=750120) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=12) (s:=420) (d:=766504) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=11) (s:=420) (d:=770600) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=10) (s:=420) (d:=772648) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  have w6 := Quick.cover (n:=10) (s:=420) (d:=773672) (L:=509)
    Rush.verified24523 (by decide) (by decide) (by decide) (by decide) (by decide) e6
  have joined := Windows.chain joined w6 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma mid_strip_0 : Windows 260000509 325000509 509 :=
  mid_frame_0 mid_unit_0_0 mid_unit_0_1 mid_unit_0_2 mid_unit_0_3 mid_unit_0_4 mid_unit_0_5 mid_unit_0_6

end KaneFinite
end

/- Source module LiteMidStrip1 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_1_0 : Quick.block 16 Rush.m26413 420 1454762 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_1_1 : Quick.block 16 Rush.m26413 420 1520298 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_1_2 : Quick.block 16 Rush.m26413 420 1585834 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_1_3 : Quick.block 13 Rush.m26413 420 1651370 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_1_4 : Quick.block 11 Rush.m32747 420 1659562 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_1_5 : Quick.block 10 Rush.m32747 420 1661610 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma mid_frame_1
    (e0 : Quick.block 16 Rush.m26413 420 1454762 = true)
    (e1 : Quick.block 16 Rush.m26413 420 1520298 = true)
    (e2 : Quick.block 16 Rush.m26413 420 1585834 = true)
    (e3 : Quick.block 13 Rush.m26413 420 1651370 = true)
    (e4 : Quick.block 11 Rush.m32747 420 1659562 = true)
    (e5 : Quick.block 10 Rush.m32747 420 1661610 = true) :
    Windows 611000509 698286224 509 := by
  have w0 := Quick.cover (n:=16) (s:=420) (d:=1454762) (L:=509)
    Rush.verified26413 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=420) (d:=1520298) (L:=509)
    Rush.verified26413 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=16) (s:=420) (d:=1585834) (L:=509)
    Rush.verified26413 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=13) (s:=420) (d:=1651370) (L:=509)
    Rush.verified26413 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=11) (s:=420) (d:=1659562) (L:=509)
    Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=10) (s:=420) (d:=1661610) (L:=509)
    Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma mid_strip_1 : Windows 611000509 698286224 509 :=
  mid_frame_1 mid_unit_1_0 mid_unit_1_1 mid_unit_1_2 mid_unit_1_3 mid_unit_1_4 mid_unit_1_5

end KaneFinite
end

/- Source module LiteMidStrip2 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_2_0 : Quick.block 15 Rush.m32747 840 831293 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_2_1 : Quick.block 13 Rush.m32747 840 864061 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_2_2 : Quick.block 10 Rush.m32747 840 872253 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma mid_frame_2
    (e0 : Quick.block 15 Rush.m32747 840 831293 = true)
    (e1 : Quick.block 13 Rush.m32747 840 864061 = true)
    (e2 : Quick.block 10 Rush.m32747 840 872253 = true) :
    Windows 698286644 733200929 929 := by
  have w0 := Quick.cover (n:=15) (s:=840) (d:=831293) (L:=929)
    Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=13) (s:=840) (d:=864061) (L:=929)
    Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=10) (s:=840) (d:=872253) (L:=929)
    Rush.verified32747 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma mid_strip_2 : Windows 698286644 733200929 929 :=
  mid_frame_2 mid_unit_2_0 mid_unit_2_1 mid_unit_2_2

end KaneFinite
end

/- Source module LiteMidStrip3 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_0 : Quick.block 16 Rush.m48328 420 3657143 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_1 : Quick.block 16 Rush.m48328 420 3722679 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_2 : Quick.block 16 Rush.m48328 420 3788215 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_3 : Quick.block 16 Rush.m48328 420 3853751 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_4 : Quick.block 16 Rush.m48328 420 3919287 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_5 : Quick.block 12 Rush.m48328 420 3984823 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_3_6 : Quick.block 10 Rush.m48328 420 3988919 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma mid_frame_3
    (e0 : Quick.block 16 Rush.m48328 420 3657143 = true)
    (e1 : Quick.block 16 Rush.m48328 420 3722679 = true)
    (e2 : Quick.block 16 Rush.m48328 420 3788215 = true)
    (e3 : Quick.block 16 Rush.m48328 420 3853751 = true)
    (e4 : Quick.block 16 Rush.m48328 420 3919287 = true)
    (e5 : Quick.block 12 Rush.m48328 420 3984823 = true)
    (e6 : Quick.block 10 Rush.m48328 420 3988919 = true) :
    Windows 1536000509 1675636873 509 := by
  have w0 := Quick.cover (n:=16) (s:=420) (d:=3657143) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=420) (d:=3722679) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=16) (s:=420) (d:=3788215) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=16) (s:=420) (d:=3853751) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=16) (s:=420) (d:=3919287) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=12) (s:=420) (d:=3984823) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  have w6 := Quick.cover (n:=10) (s:=420) (d:=3988919) (L:=509)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e6
  have joined := Windows.chain joined w6 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma mid_strip_3 : Windows 1536000509 1675636873 509 :=
  mid_frame_3 mid_unit_3_0 mid_unit_3_1 mid_unit_3_2 mid_unit_3_3 mid_unit_3_4 mid_unit_3_5 mid_unit_3_6

end KaneFinite
end

/- Source module LiteMidStrip4 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_4_0 : Quick.block 15 Rush.m48328 840 1994806 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_4_1 : Quick.block 14 Rush.m48328 840 2027574 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_4_2 : Quick.block 13 Rush.m48328 840 2043958 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_4_3 : Quick.block 12 Rush.m48328 840 2052150 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_4_4 : Quick.block 10 Rush.m48328 840 2056246 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma mid_frame_4
    (e0 : Quick.block 15 Rush.m48328 840 1994806 = true)
    (e1 : Quick.block 14 Rush.m48328 840 2027574 = true)
    (e2 : Quick.block 13 Rush.m48328 840 2043958 = true)
    (e3 : Quick.block 12 Rush.m48328 840 2052150 = true)
    (e4 : Quick.block 10 Rush.m48328 840 2056246 = true) :
    Windows 1675637293 1728000929 929 := by
  have w0 := Quick.cover (n:=15) (s:=840) (d:=1994806) (L:=929)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=14) (s:=840) (d:=2027574) (L:=929)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=13) (s:=840) (d:=2043958) (L:=929)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=12) (s:=840) (d:=2052150) (L:=929)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=10) (s:=840) (d:=2056246) (L:=929)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma mid_strip_4 : Windows 1675637293 1728000929 929 :=
  mid_frame_4 mid_unit_4_0 mid_unit_4_1 mid_unit_4_2 mid_unit_4_3 mid_unit_4_4

end KaneFinite
end

/- Source module LiteMidStrip5 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_5_0 : Quick.block 14 Rush.m48328 1050 1645715 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_5_1 : Quick.block 13 Rush.m48328 1050 1662099 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_5_2 : Quick.block 10 Rush.m48328 1050 1670291 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma mid_unit_5_3 : Quick.block 10 Rush.m48328 1050 1671315 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma mid_frame_5
    (e0 : Quick.block 14 Rush.m48328 1050 1645715 = true)
    (e1 : Quick.block 13 Rush.m48328 1050 1662099 = true)
    (e2 : Quick.block 10 Rush.m48328 1050 1670291 = true)
    (e3 : Quick.block 10 Rush.m48328 1050 1671315 = true) :
    Windows 1728001139 1755429711 1139 := by
  have w0 := Quick.cover (n:=14) (s:=1050) (d:=1645715) (L:=1139)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=13) (s:=1050) (d:=1662099) (L:=1139)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=10) (s:=1050) (d:=1670291) (L:=1139)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=10) (s:=1050) (d:=1671315) (L:=1139)
    Rush.verified48328 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma mid_strip_5 : Windows 1728001139 1755429711 1139 :=
  mid_frame_5 mid_unit_5_0 mid_unit_5_1 mid_unit_5_2 mid_unit_5_3

end KaneFinite
end

/- Source module LiteMidSum -/
section
namespace KaneFinite

theorem after_4096 {a c w H h : ℕ} (pa : 0 < a) (span : H = c-a)
    (low : 4096 < H) (cap : H ≤ 8500000) (ph : 0 < h) (hs : h ≤ H)
    (sep : c ≤ w-h) (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h) : 16384 < H ∧ 49043411741 ≤ w :=
  after_4096_from pa span low cap ph hs sep bound cube eq windows_4096
    mid_strip_0 mid_strip_1 mid_strip_2 mid_strip_3 mid_strip_4 mid_strip_5

end KaneFinite
end

/- Source module LiteHalfBound -/
section
/-!
Two endpoint scales, one for all lengths at low height, one for the
largest lengths up to 262144. The second scale uses a multiple of
3^14 in the same upper block to restrict the dyadic witnesses.
-/
namespace KaneDyadic
open Real KaneRange KaneFinite

lemma very_close {H h c w r : ℕ} (fit : r*1734 ≤ h)
    (low : 16384 < H) (hc : H ≤ c) (cw : c ≤ w) (hs : h ≤ H)
    (cut : H < h+52) (upper : w < 2^48)
    (eq : c.descFactorial H = w.descFactorial h) : r*(w-c) ≤ w := by
  have cp : 0 < c := by omega
  have space := (KaneProjection.spacing_logs hc cp cw hs eq).2
  have top : log c ≤ 34 := by
    have q := log_le_log (by positivity : 0 < (c:ℝ))
      (show (c:ℝ) ≤ 2^48 by exact_mod_cast (cw.trans upper.le))
    rw [log_pow] at q
    norm_num only [Nat.cast_ofNat] at q
    linarith only [q,log_two_lt_d9]
  have g : ((r:ℝ)*1734)*((w:ℝ)-c) ≤ 51*34*w := calc
    _ ≤ (h:ℝ)*((w:ℝ)-c) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast fit)
      (sub_nonneg.mpr (by exact_mod_cast cw))
    _ ≤ _ := space.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by
        rw [sub_le_iff_le_add]
        exact_mod_cast (show H ≤ 51+h by omega))
        top (log_nonneg (by exact_mod_cast (show 1 ≤ c by omega))) (by norm_num))
      (Nat.cast_nonneg w))
  have close : (r:ℝ)*((w:ℝ)-c) ≤ w := by linarith only [g]
  rw [← Nat.cast_sub cw] at close
  exact_mod_cast close


lemma upper_endpoint {a c H : ℕ} (cap : H ≤ 262144) (span : H = c-a)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) : c < 138570000000000 := by
  by_contra! bad
  have lb : (138569999737856:ℝ) ≤ (a:ℝ)+1 := by
    exact_mod_cast (show 138569999737856 ≤ a+1 by omega)
  have zpow : (2:ℝ)^469 ≤ ((a:ℝ)+1)^10 := le_trans
    (by exact_mod_cast (show 2^469 ≤ (138569999737856:ℕ)^10 by
      rw [show 469 = 234+235 by rfl,pow_add]
      decide))
    (pow_le_pow_left₀ (by norm_num) lb 10)
  have L := log_le_log (by positivity) zpow
  rw [log_pow,log_pow] at L
  norm_num only [Nat.cast_ofNat] at L
  have ml : (469:ℝ)*693/10000 ≤ log ((a:ℝ)+1) := by
    linarith only [L,log_two_gt_d9]
  have h2 : 4*(138569999737856:ℝ)*(469*693/10000) ≤ (262144:ℝ)^3 := calc
    _ ≤ 4*((a:ℝ)+1)*log ((a:ℝ)+1) := by gcongr
    _ ≤ (H:ℝ)^3 := cube
    _ ≤ _ := by gcongr; exact_mod_cast cap
  norm_num at h2

theorem low_height {c w H h : ℕ} (hc : H ≤ c)
    (low : 16384 < H) (cap : H ≤ 8500000)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (up : w < 2^44)
    (eq : c.descFactorial H = w.descFactorial h) :
    H ≤ h+30 := by
  have cw : c ≤ w := by omega
  have hw : h ≤ w := by omega
  have cut : H < h+52 := deficit hw hs eq up (by decide) (by decide) (by decide)
  have g := very_close (r:=9) (by omega) low hc cw hs cut (by omega) eq
  by_contra! fail
  obtain ⟨x,l,u,v⟩ := high_deficit (B:=32) ph hw hs (by omega) eq (by decide)
    (by rw [show binary 32=31 by decide]; omega)
  rw [show binary 32=31 by decide] at v
  have xb := Nat.le_of_dvd (show 0 < x by omega) v
  obtain ⟨p,pp,a1,a2⟩ := PrimeStrip.near8 PrimeStrip.checked_pairs (by omega) up l u v
  have gap := KaneFinite.no_large_prime hc sep eq pp a1 a2
  omega

theorem thirty {a c w H h : ℕ} (pa : 0 < a) (span : H=c-a)
    (low : 16384 < H) (cap : H ≤ 262144)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h) :
    H ≤ h+30 := by
  have cp : 0 < c := by omega
  have hc : H ≤ c := by omega
  have cw : c ≤ w := by omega
  have hw : h ≤ w := by omega
  have ww := ceiling pa span (by omega) (by omega) ph hs sep bound cube eq
  have w62 : w < 2^62 := ww.trans (by decide)
  have kh : H < h+64 := deficit hw hs eq w62 (by decide) (by decide) (by decide)
  have cc : c < 150000000000000 := endpoint (m:=47) cap span cube (by decide) (by decide)
  have up : w < 2^48 :=
    improve (power hc cw hs eq) cp ph cc (by decide : 0<65)
      (by omega : 64*H ≤ 65*h) (by decide)
  have cut : H < h+52 := deficit hw hs eq up (by decide) (by decide) (by decide)
  by_cases small : H ≤ 115000
  · have ce : c < 14300000000000 := endpoint (m:=43) small span cube (by decide) (by decide)
    have g := very_close (r:=9) (by omega) low hc cw hs cut up eq
    exact low_height hc low (by omega) ph hs sep (by omega) eq
  have g := very_close (r:=65) (by omega) low hc cw hs cut up eq
  have ce := upper_endpoint cap span cube
  have up' : w < 2^47 := by omega
  by_contra! fail
  obtain ⟨x,l,u,v⟩ := high_deficit (B:=32) ph hw hs (by omega) eq (by decide)
    (by rw [show binary 32=31 by decide]; omega)
  rw [show binary 32=31 by decide] at v
  have xb := Nat.le_of_dvd (show 0 < x by omega) v
  have vd : 3^14 ∣ h*w.choose h :=
    dvd_trans (by decide : 3^14 ∣ (32:ℕ).factorial) (next_factorial ph hs (by omega) eq)
  have need : 14 ≤ (h*w.choose h).factorization 3 := by
    have a3 := (Nat.factorization_le_iff_dvd (by decide : (3:ℕ)^14 ≠ 0)
      (Nat.mul_ne_zero ph.ne' (Nat.choose_ne_zero hw))).mpr vd 3
    rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same] at a3
    exact a3
  obtain ⟨y,yl,yu,yv⟩ := shifted Nat.prime_three ph hw (by omega : h < 3^14) need
  obtain ⟨p,pp,a1,a2⟩ := PrimeStrip.near64 PrimeStrip.checked_pairs (by omega) (by omega) up' l u v yl yu yv
  have gap := KaneFinite.no_large_prime hc sep eq pp a1 a2
  omega

theorem from_strips {a c w H h : ℕ} (pa : 0 < a) (span : H=c-a)
    (low : 256 ≤ H) (cap : H ≤ 8500000)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h)
    (r0 : Windows 4850000509 5135294627 509)
    (r1 : Windows 5135294837 5196429291 719)
    (r2 : Windows 5196429711 5223078063 1139)
    (r3 : Windows 5223078273 5335001349 1349)
    (r4 : Windows 20414000509 20973288181 509)
    (r5 : Windows 20973288391 21170074794 719)
    (r6 : Windows 21170075424 21341910440 1349)
    (r7 : Windows 21341910650 21548112671 1559)
    (r8 : Windows 21548112881 21689876769 1769)
    (r9 : Windows 21689876979 21872144837 1979) :
    65536 < H ∧ 2520994705244 ≤ w ∧ (H ≤ 262144 → H ≤ h+30) := by
  have hh : 4096 < H := lt_of_not_ge (fun z =>
    small_4096 pa span low z ph hs sep bound cube eq)
  obtain ⟨start,lower⟩ := after_4096 pa span hh cap ph hs sep bound cube eq
  have gap := fun cap' : H ≤ 262144 => thirty pa span start cap' ph hs sep bound cube eq
  have go := fun q : H ≤ h+30 =>
    after_16384_from span start cap ph hs sep cube eq q lower r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  by_cases ht : H ≤ 262144
  · have p := go (gap ht)
    exact ⟨p.1,p.2,gap⟩
  refine ⟨by omega,?_,gap⟩
  by_contra! hlow
  have p := go (low_height (by omega) start cap ph hs sep (by omega) eq)
  omega

end KaneDyadic
end

/- Source module LiteHighStrip0 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_0 : Quick.block 16 Rush.m85316 420 11547620 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_1 : Quick.block 16 Rush.m85316 420 11613156 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_2 : Quick.block 16 Rush.m85316 420 11678692 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_3 : Quick.block 16 Rush.m85316 420 11744228 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_4 : Quick.block 16 Rush.m85316 420 11809764 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_5 : Quick.block 16 Rush.m85316 420 11875300 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_6 : Quick.block 16 Rush.m85316 420 11940836 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_7 : Quick.block 16 Rush.m85316 420 12006372 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_8 : Quick.block 16 Rush.m85316 420 12071908 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_9 : Quick.block 16 Rush.m85316 420 12137444 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_10 : Quick.block 14 Rush.m85316 420 12202980 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_11 : Quick.block 12 Rush.m85316 420 12219364 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_12 : Quick.block 11 Rush.m85316 420 12223460 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_13 : Quick.block 10 Rush.m85316 420 12225508 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_0_14 : Quick.block 10 Rush.m85316 420 12226532 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_0
    (e0 : Quick.block 16 Rush.m85316 420 11547620 = true)
    (e1 : Quick.block 16 Rush.m85316 420 11613156 = true)
    (e2 : Quick.block 16 Rush.m85316 420 11678692 = true)
    (e3 : Quick.block 16 Rush.m85316 420 11744228 = true)
    (e4 : Quick.block 16 Rush.m85316 420 11809764 = true)
    (e5 : Quick.block 16 Rush.m85316 420 11875300 = true)
    (e6 : Quick.block 16 Rush.m85316 420 11940836 = true)
    (e7 : Quick.block 16 Rush.m85316 420 12006372 = true)
    (e8 : Quick.block 16 Rush.m85316 420 12071908 = true)
    (e9 : Quick.block 16 Rush.m85316 420 12137444 = true)
    (e10 : Quick.block 14 Rush.m85316 420 12202980 = true)
    (e11 : Quick.block 12 Rush.m85316 420 12219364 = true)
    (e12 : Quick.block 11 Rush.m85316 420 12223460 = true)
    (e13 : Quick.block 10 Rush.m85316 420 12225508 = true)
    (e14 : Quick.block 10 Rush.m85316 420 12226532 = true) :
    Windows 4850000509 5135294627 509 := by
  have w0 := Quick.cover (n:=16) (s:=420) (d:=11547620) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=420) (d:=11613156) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=16) (s:=420) (d:=11678692) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=16) (s:=420) (d:=11744228) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=16) (s:=420) (d:=11809764) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=16) (s:=420) (d:=11875300) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  have w6 := Quick.cover (n:=16) (s:=420) (d:=11940836) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e6
  have joined := Windows.chain joined w6 (by decide)
  have w7 := Quick.cover (n:=16) (s:=420) (d:=12006372) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e7
  have joined := Windows.chain joined w7 (by decide)
  have w8 := Quick.cover (n:=16) (s:=420) (d:=12071908) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e8
  have joined := Windows.chain joined w8 (by decide)
  have w9 := Quick.cover (n:=16) (s:=420) (d:=12137444) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e9
  have joined := Windows.chain joined w9 (by decide)
  have w10 := Quick.cover (n:=14) (s:=420) (d:=12202980) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e10
  have joined := Windows.chain joined w10 (by decide)
  have w11 := Quick.cover (n:=12) (s:=420) (d:=12219364) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e11
  have joined := Windows.chain joined w11 (by decide)
  have w12 := Quick.cover (n:=11) (s:=420) (d:=12223460) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e12
  have joined := Windows.chain joined w12 (by decide)
  have w13 := Quick.cover (n:=10) (s:=420) (d:=12225508) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e13
  have joined := Windows.chain joined w13 (by decide)
  have w14 := Quick.cover (n:=10) (s:=420) (d:=12226532) (L:=509)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e14
  have joined := Windows.chain joined w14 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_0 : Windows 4850000509 5135294627 509 :=
  fast_frame_0 fast_block_0_0 fast_block_0_1 fast_block_0_2 fast_block_0_3 fast_block_0_4 fast_block_0_5 fast_block_0_6 fast_block_0_7 fast_block_0_8 fast_block_0_9 fast_block_0_10 fast_block_0_11 fast_block_0_12 fast_block_0_13 fast_block_0_14

end KaneFinite
end

/- Source module LiteHighStrip1 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_1_0 : Quick.block 16 Rush.m85316 630 8151261 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_1_1 : Quick.block 14 Rush.m85316 630 8216797 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_1_2 : Quick.block 13 Rush.m85316 630 8233181 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_1_3 : Quick.block 12 Rush.m85316 630 8241373 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_1_4 : Quick.block 11 Rush.m85316 630 8245469 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_1_5 : Quick.block 10 Rush.m85316 630 8247517 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_1
    (e0 : Quick.block 16 Rush.m85316 630 8151261 = true)
    (e1 : Quick.block 14 Rush.m85316 630 8216797 = true)
    (e2 : Quick.block 13 Rush.m85316 630 8233181 = true)
    (e3 : Quick.block 12 Rush.m85316 630 8241373 = true)
    (e4 : Quick.block 11 Rush.m85316 630 8245469 = true)
    (e5 : Quick.block 10 Rush.m85316 630 8247517 = true) :
    Windows 5135294837 5196429291 719 := by
  have w0 := Quick.cover (n:=16) (s:=630) (d:=8151261) (L:=719)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=14) (s:=630) (d:=8216797) (L:=719)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=13) (s:=630) (d:=8233181) (L:=719)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=12) (s:=630) (d:=8241373) (L:=719)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=11) (s:=630) (d:=8245469) (L:=719)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=10) (s:=630) (d:=8247517) (L:=719)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_1 : Windows 5135294837 5196429291 719 :=
  fast_frame_1 fast_block_1_0 fast_block_1_1 fast_block_1_2 fast_block_1_3 fast_block_1_4 fast_block_1_5

end KaneFinite
end

/- Source module LiteHighStrip2 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_2_0 : Quick.block 14 Rush.m85316 1050 4948980 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_2_1 : Quick.block 13 Rush.m85316 1050 4965364 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_2_2 : Quick.block 10 Rush.m85316 1050 4973556 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_2
    (e0 : Quick.block 14 Rush.m85316 1050 4948980 = true)
    (e1 : Quick.block 13 Rush.m85316 1050 4965364 = true)
    (e2 : Quick.block 10 Rush.m85316 1050 4973556 = true) :
    Windows 5196429711 5223078063 1139 := by
  have w0 := Quick.cover (n:=14) (s:=1050) (d:=4948980) (L:=1139)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=13) (s:=1050) (d:=4965364) (L:=1139)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=10) (s:=1050) (d:=4973556) (L:=1139)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_2 : Windows 5196429711 5223078063 1139 :=
  fast_frame_2 fast_block_2_0 fast_block_2_1 fast_block_2_2

end KaneFinite
end

/- Source module LiteHighStrip3 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_3_0 : Quick.block 16 Rush.m85316 1260 4145300 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_3_1 : Quick.block 14 Rush.m85316 1260 4210836 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_3_2 : Quick.block 12 Rush.m85316 1260 4227220 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_3_3 : Quick.block 11 Rush.m85316 1260 4231316 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_3_4 : Quick.block 10 Rush.m85316 1260 4233364 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_3
    (e0 : Quick.block 16 Rush.m85316 1260 4145300 = true)
    (e1 : Quick.block 14 Rush.m85316 1260 4210836 = true)
    (e2 : Quick.block 12 Rush.m85316 1260 4227220 = true)
    (e3 : Quick.block 11 Rush.m85316 1260 4231316 = true)
    (e4 : Quick.block 10 Rush.m85316 1260 4233364 = true) :
    Windows 5223078273 5335001349 1349 := by
  have w0 := Quick.cover (n:=16) (s:=1260) (d:=4145300) (L:=1349)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=14) (s:=1260) (d:=4210836) (L:=1349)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=12) (s:=1260) (d:=4227220) (L:=1349)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=11) (s:=1260) (d:=4231316) (L:=1349)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=10) (s:=1260) (d:=4233364) (L:=1349)
    Rush.verified85316 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_3 : Windows 5223078273 5335001349 1349 :=
  fast_frame_3 fast_block_3_0 fast_block_3_1 fast_block_3_2 fast_block_3_3 fast_block_3_4

end KaneFinite
end

/- Source module LiteHighStrip4 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_0 : Quick.block 16 Rush.m146844 420 48604762 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_1 : Quick.block 16 Rush.m146844 420 48670298 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_2 : Quick.block 16 Rush.m146844 420 48735834 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_3 : Quick.block 16 Rush.m146844 420 48801370 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_4 : Quick.block 16 Rush.m146844 420 48866906 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_5 : Quick.block 16 Rush.m146844 420 48932442 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_6 : Quick.block 16 Rush.m146844 420 48997978 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_7 : Quick.block 16 Rush.m146844 420 49063514 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_8 : Quick.block 16 Rush.m146844 420 49129050 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_9 : Quick.block 16 Rush.m146844 420 49194586 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_10 : Quick.block 16 Rush.m146844 420 49260122 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_11 : Quick.block 16 Rush.m146844 420 49325658 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_12 : Quick.block 16 Rush.m146844 420 49391194 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_13 : Quick.block 16 Rush.m146844 420 49456730 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_14 : Quick.block 16 Rush.m146844 420 49522266 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_15 : Quick.block 16 Rush.m146844 420 49587802 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_16 : Quick.block 16 Rush.m146844 420 49653338 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_17 : Quick.block 16 Rush.m146844 420 49718874 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_18 : Quick.block 16 Rush.m146844 420 49784410 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_19 : Quick.block 16 Rush.m146844 420 49849946 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_20 : Quick.block 14 Rush.m146844 420 49915482 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_21 : Quick.block 12 Rush.m146844 420 49931866 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_4_22 : Quick.block 10 Rush.m146844 420 49935962 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_4
    (e0 : Quick.block 16 Rush.m146844 420 48604762 = true)
    (e1 : Quick.block 16 Rush.m146844 420 48670298 = true)
    (e2 : Quick.block 16 Rush.m146844 420 48735834 = true)
    (e3 : Quick.block 16 Rush.m146844 420 48801370 = true)
    (e4 : Quick.block 16 Rush.m146844 420 48866906 = true)
    (e5 : Quick.block 16 Rush.m146844 420 48932442 = true)
    (e6 : Quick.block 16 Rush.m146844 420 48997978 = true)
    (e7 : Quick.block 16 Rush.m146844 420 49063514 = true)
    (e8 : Quick.block 16 Rush.m146844 420 49129050 = true)
    (e9 : Quick.block 16 Rush.m146844 420 49194586 = true)
    (e10 : Quick.block 16 Rush.m146844 420 49260122 = true)
    (e11 : Quick.block 16 Rush.m146844 420 49325658 = true)
    (e12 : Quick.block 16 Rush.m146844 420 49391194 = true)
    (e13 : Quick.block 16 Rush.m146844 420 49456730 = true)
    (e14 : Quick.block 16 Rush.m146844 420 49522266 = true)
    (e15 : Quick.block 16 Rush.m146844 420 49587802 = true)
    (e16 : Quick.block 16 Rush.m146844 420 49653338 = true)
    (e17 : Quick.block 16 Rush.m146844 420 49718874 = true)
    (e18 : Quick.block 16 Rush.m146844 420 49784410 = true)
    (e19 : Quick.block 16 Rush.m146844 420 49849946 = true)
    (e20 : Quick.block 14 Rush.m146844 420 49915482 = true)
    (e21 : Quick.block 12 Rush.m146844 420 49931866 = true)
    (e22 : Quick.block 10 Rush.m146844 420 49935962 = true) :
    Windows 20414000509 20973288181 509 := by
  have w0 := Quick.cover (n:=16) (s:=420) (d:=48604762) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=420) (d:=48670298) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=16) (s:=420) (d:=48735834) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=16) (s:=420) (d:=48801370) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=16) (s:=420) (d:=48866906) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=16) (s:=420) (d:=48932442) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  have w6 := Quick.cover (n:=16) (s:=420) (d:=48997978) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e6
  have joined := Windows.chain joined w6 (by decide)
  have w7 := Quick.cover (n:=16) (s:=420) (d:=49063514) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e7
  have joined := Windows.chain joined w7 (by decide)
  have w8 := Quick.cover (n:=16) (s:=420) (d:=49129050) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e8
  have joined := Windows.chain joined w8 (by decide)
  have w9 := Quick.cover (n:=16) (s:=420) (d:=49194586) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e9
  have joined := Windows.chain joined w9 (by decide)
  have w10 := Quick.cover (n:=16) (s:=420) (d:=49260122) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e10
  have joined := Windows.chain joined w10 (by decide)
  have w11 := Quick.cover (n:=16) (s:=420) (d:=49325658) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e11
  have joined := Windows.chain joined w11 (by decide)
  have w12 := Quick.cover (n:=16) (s:=420) (d:=49391194) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e12
  have joined := Windows.chain joined w12 (by decide)
  have w13 := Quick.cover (n:=16) (s:=420) (d:=49456730) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e13
  have joined := Windows.chain joined w13 (by decide)
  have w14 := Quick.cover (n:=16) (s:=420) (d:=49522266) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e14
  have joined := Windows.chain joined w14 (by decide)
  have w15 := Quick.cover (n:=16) (s:=420) (d:=49587802) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e15
  have joined := Windows.chain joined w15 (by decide)
  have w16 := Quick.cover (n:=16) (s:=420) (d:=49653338) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e16
  have joined := Windows.chain joined w16 (by decide)
  have w17 := Quick.cover (n:=16) (s:=420) (d:=49718874) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e17
  have joined := Windows.chain joined w17 (by decide)
  have w18 := Quick.cover (n:=16) (s:=420) (d:=49784410) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e18
  have joined := Windows.chain joined w18 (by decide)
  have w19 := Quick.cover (n:=16) (s:=420) (d:=49849946) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e19
  have joined := Windows.chain joined w19 (by decide)
  have w20 := Quick.cover (n:=14) (s:=420) (d:=49915482) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e20
  have joined := Windows.chain joined w20 (by decide)
  have w21 := Quick.cover (n:=12) (s:=420) (d:=49931866) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e21
  have joined := Windows.chain joined w21 (by decide)
  have w22 := Quick.cover (n:=10) (s:=420) (d:=49935962) (L:=509)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e22
  have joined := Windows.chain joined w22 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_4 : Windows 20414000509 20973288181 509 :=
  fast_frame_4 fast_block_4_0 fast_block_4_1 fast_block_4_2 fast_block_4_3 fast_block_4_4 fast_block_4_5 fast_block_4_6 fast_block_4_7 fast_block_4_8 fast_block_4_9 fast_block_4_10 fast_block_4_11 fast_block_4_12 fast_block_4_13 fast_block_4_14 fast_block_4_15 fast_block_4_16 fast_block_4_17 fast_block_4_18 fast_block_4_19 fast_block_4_20 fast_block_4_21 fast_block_4_22

end KaneFinite
end

/- Source module LiteHighStrip5 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_0 : Quick.block 16 Rush.m146844 630 33290933 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_1 : Quick.block 16 Rush.m146844 630 33356469 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_2 : Quick.block 16 Rush.m146844 630 33422005 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_3 : Quick.block 16 Rush.m146844 630 33487541 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_4 : Quick.block 15 Rush.m146844 630 33553077 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_5 : Quick.block 14 Rush.m146844 630 33585845 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_6 : Quick.block 10 Rush.m146844 630 33602229 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_5_7 : Quick.block 10 Rush.m146844 630 33603253 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_5
    (e0 : Quick.block 16 Rush.m146844 630 33290933 = true)
    (e1 : Quick.block 16 Rush.m146844 630 33356469 = true)
    (e2 : Quick.block 16 Rush.m146844 630 33422005 = true)
    (e3 : Quick.block 16 Rush.m146844 630 33487541 = true)
    (e4 : Quick.block 15 Rush.m146844 630 33553077 = true)
    (e5 : Quick.block 14 Rush.m146844 630 33585845 = true)
    (e6 : Quick.block 10 Rush.m146844 630 33602229 = true)
    (e7 : Quick.block 10 Rush.m146844 630 33603253 = true) :
    Windows 20973288391 21170074794 719 := by
  have w0 := Quick.cover (n:=16) (s:=630) (d:=33290933) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=630) (d:=33356469) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=16) (s:=630) (d:=33422005) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=16) (s:=630) (d:=33487541) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=15) (s:=630) (d:=33553077) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=14) (s:=630) (d:=33585845) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  have w6 := Quick.cover (n:=10) (s:=630) (d:=33602229) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e6
  have joined := Windows.chain joined w6 (by decide)
  have w7 := Quick.cover (n:=10) (s:=630) (d:=33603253) (L:=719)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e7
  have joined := Windows.chain joined w7 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_5 : Windows 20973288391 21170074794 719 :=
  fast_frame_5 fast_block_5_0 fast_block_5_1 fast_block_5_2 fast_block_5_3 fast_block_5_4 fast_block_5_5 fast_block_5_6 fast_block_5_7

end KaneFinite
end

/- Source module LiteHighStrip6 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_6_0 : Quick.block 16 Rush.m146844 1260 16801647 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_6_1 : Quick.block 16 Rush.m146844 1260 16867183 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_6_2 : Quick.block 12 Rush.m146844 1260 16932719 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_6_3 : Quick.block 10 Rush.m146844 1260 16936815 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_6_4 : Quick.block 10 Rush.m146844 1260 16937839 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_6
    (e0 : Quick.block 16 Rush.m146844 1260 16801647 = true)
    (e1 : Quick.block 16 Rush.m146844 1260 16867183 = true)
    (e2 : Quick.block 12 Rush.m146844 1260 16932719 = true)
    (e3 : Quick.block 10 Rush.m146844 1260 16936815 = true)
    (e4 : Quick.block 10 Rush.m146844 1260 16937839 = true) :
    Windows 21170075424 21341910440 1349 := by
  have w0 := Quick.cover (n:=16) (s:=1260) (d:=16801647) (L:=1349)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=1260) (d:=16867183) (L:=1349)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=12) (s:=1260) (d:=16932719) (L:=1349)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=10) (s:=1260) (d:=16936815) (L:=1349)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=10) (s:=1260) (d:=16937839) (L:=1349)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_6 : Windows 21170075424 21341910440 1349 :=
  fast_frame_6 fast_block_6_0 fast_block_6_1 fast_block_6_2 fast_block_6_3 fast_block_6_4

end KaneFinite
end

/- Source module LiteHighStrip7 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_7_0 : Quick.block 16 Rush.m146844 1470 14518306 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_7_1 : Quick.block 16 Rush.m146844 1470 14583842 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_7_2 : Quick.block 13 Rush.m146844 1470 14649378 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_7_3 : Quick.block 10 Rush.m146844 1470 14657570 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_7
    (e0 : Quick.block 16 Rush.m146844 1470 14518306 = true)
    (e1 : Quick.block 16 Rush.m146844 1470 14583842 = true)
    (e2 : Quick.block 13 Rush.m146844 1470 14649378 = true)
    (e3 : Quick.block 10 Rush.m146844 1470 14657570 = true) :
    Windows 21341910650 21548112671 1559 := by
  have w0 := Quick.cover (n:=16) (s:=1470) (d:=14518306) (L:=1559)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=16) (s:=1470) (d:=14583842) (L:=1559)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=13) (s:=1470) (d:=14649378) (L:=1559)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=10) (s:=1470) (d:=14657570) (L:=1559)
    Rush.verified146844 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_7 : Windows 21341910650 21548112671 1559 :=
  fast_frame_7 fast_block_7_0 fast_block_7_1 fast_block_7_2 fast_block_7_3

end KaneFinite
end

/- Source module LiteHighStrip8 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_8_0 : Quick.block 16 Rush.m189477 1680 12826257 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_8_1 : Quick.block 14 Rush.m189477 1680 12891793 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_8_2 : Quick.block 11 Rush.m189477 1680 12908177 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_8_3 : Quick.block 10 Rush.m189477 1680 12910225 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_8
    (e0 : Quick.block 16 Rush.m189477 1680 12826257 = true)
    (e1 : Quick.block 14 Rush.m189477 1680 12891793 = true)
    (e2 : Quick.block 11 Rush.m189477 1680 12908177 = true)
    (e3 : Quick.block 10 Rush.m189477 1680 12910225 = true) :
    Windows 21548112881 21689876769 1769 := by
  have w0 := Quick.cover (n:=16) (s:=1680) (d:=12826257) (L:=1769)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=14) (s:=1680) (d:=12891793) (L:=1769)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=11) (s:=1680) (d:=12908177) (L:=1769)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=10) (s:=1680) (d:=12910225) (L:=1769)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_8 : Windows 21548112881 21689876769 1769 :=
  fast_frame_8 fast_block_8_0 fast_block_8_1 fast_block_8_2 fast_block_8_3

end KaneFinite
end

/- Source module LiteHighStrip9 -/
section
namespace KaneFinite

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_9_0 : Quick.block 16 Rush.m189477 1890 11476125 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_9_1 : Quick.block 14 Rush.m189477 1890 11541661 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_9_2 : Quick.block 13 Rush.m189477 1890 11558045 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_9_3 : Quick.block 12 Rush.m189477 1890 11566237 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_9_4 : Quick.block 11 Rush.m189477 1890 11570333 = true := by decide +kernel

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 5000 in
lemma fast_block_9_5 : Quick.block 10 Rush.m189477 1890 11572381 = true := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
lemma fast_frame_9
    (e0 : Quick.block 16 Rush.m189477 1890 11476125 = true)
    (e1 : Quick.block 14 Rush.m189477 1890 11541661 = true)
    (e2 : Quick.block 13 Rush.m189477 1890 11558045 = true)
    (e3 : Quick.block 12 Rush.m189477 1890 11566237 = true)
    (e4 : Quick.block 11 Rush.m189477 1890 11570333 = true)
    (e5 : Quick.block 10 Rush.m189477 1890 11572381 = true) :
    Windows 21689876979 21872144837 1979 := by
  have w0 := Quick.cover (n:=16) (s:=1890) (d:=11476125) (L:=1979)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e0
  have w1 := Quick.cover (n:=14) (s:=1890) (d:=11541661) (L:=1979)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e1
  have joined := Windows.chain w0 w1 (by decide)
  have w2 := Quick.cover (n:=13) (s:=1890) (d:=11558045) (L:=1979)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e2
  have joined := Windows.chain joined w2 (by decide)
  have w3 := Quick.cover (n:=12) (s:=1890) (d:=11566237) (L:=1979)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e3
  have joined := Windows.chain joined w3 (by decide)
  have w4 := Quick.cover (n:=11) (s:=1890) (d:=11570333) (L:=1979)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e4
  have joined := Windows.chain joined w4 (by decide)
  have w5 := Quick.cover (n:=10) (s:=1890) (d:=11572381) (L:=1979)
    Rush.verified189477 (by decide) (by decide) (by decide) (by decide) (by decide) e5
  have joined := Windows.chain joined w5 (by decide)
  intro z l u
  exact joined z (le_trans (by decide) l) (lt_of_lt_of_le u (by decide))

lemma fast_strip_9 : Windows 21689876979 21872144837 1979 :=
  fast_frame_9 fast_block_9_0 fast_block_9_1 fast_block_9_2 fast_block_9_3 fast_block_9_4 fast_block_9_5

end KaneFinite
end

/- Source module FastCenter -/
section
namespace KaneFinite
open Real

lemma fast_drift {c w H h k p : ℕ} (hc : H ≤ c) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h) (pp : Nat.Prime p)
    (lo : w-h < k*p) (hi : k*p ≤ w) (large : 20414000000 < p)
    (close : w-(c-H) ≤ 80000000000) :
    (w-h < c+p ∧ p < w-(c-H)) ∨
      (w-h < c+2*p ∧ 2*p < w-(c-H)) ∨ (w-h < c+3*p ∧ 3*p < w-(c-H)) := by
  obtain ⟨r,_,rk,rl,ru⟩ := paired_entry hc sep eq pp lo hi
  have b : k < r+4 := by
    by_contra! big
    have a := Nat.mul_le_mul_right p big
    rw [Nat.add_mul] at a
    omega
  rcases (show k = r+1 ∨ k = r+2 ∨ k = r+3 by omega) with e|e|e
  · rw [e,Nat.add_mul,one_mul] at lo hi
    omega
  · rw [e,Nat.add_mul] at lo hi
    omega
  rw [e,Nat.add_mul] at lo hi
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
lemma fast_center_pair {c w H h k j : ℕ} (hc : H ≤ c) (cap : H ≤ 8500000) (hs : h ≤ H)
    (sep : c ≤ w-h) (eq : c.descFactorial H = w.descFactorial h)
    (close : w-(c-H) ≤ 80000000000)
    (win : Windows 20414000509 20973288181 509)
    (kp : 0 < k) (fit : (k+j)*509 ≤ h)
    (lo : (k+j)*20414000000 ≤ w-h) (hi : w-h < (k+j+1)*20414000000)
    (room : (j+1)*20414000000 ≤ k*559287672)
    (dist : k*17000000+8500000 ≤ j*20414000000) : False := by
  obtain ⟨p,q,pl,pu,pp,lp,hp,ql,qu,pq,lq,hq⟩ :=
    fast_pair_window (U:=20414000000) (T:=559287672) (L:=509)
      (by omega) win kp fit lo hi room
  have gap : q + (H+h) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [Nat.mul_add]
    rw [Nat.add_mul] at qu
    have f := Nat.mul_le_mul_left j lq.le
    have g := Nat.mul_le_mul_left k (show H+h ≤ 17000000 by omega)
    omega
  have pd := fast_drift hc sep eq pp pl pu lp close
  have qd := fast_drift hc sep eq pq ql qu lq close
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
theorem forty_million {c w H h : ℕ} (hc : H ≤ c) (low : 262144 ≤ H)
    (cap : H ≤ 8500000) (hs : h ≤ H) (sep : c ≤ w-h)
    (eq : c.descFactorial H = w.descFactorial h) (start : 2520994705244 ≤ w)
    (win : Windows 20414000509 20973288181 509) :
    40000000 * H ≤ w := by
  by_contra! bad
  have upper : 40000000 * H ≤ 2^49 := by omega
  have lag : H ≤ h+51 :=
    lag_from_low (by omega) hs eq bad upper (by decide) (by decide) (by decide)
  have close : w-(c-H) ≤ 80000000000 :=
    gap_from_lag (E:=H-1) hc (by omega) (by omega) hs eq cap (by omega)
      bad upper lag (by omega) (by omega)
  let k := (w-h)/20414000000
  have lo : k*20414000000 ≤ w-h := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hi : w-h < (k+1)*20414000000 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 20414000000)).mp (Nat.lt_succ_self k)
  have kp : 123 ≤ k := by omega
  have ku : k ≤ 16656 := by omega
  have fit : k*509 ≤ h := by omega
  by_cases cut : k ≤ 1200
  · have e : k-1+1=k := by omega
    have spread := Nat.mul_le_mul_right 559287672 (by omega : 122 ≤ k-1)
    have dist := Nat.mul_le_mul_right 17000000 (by omega : k-1 ≤ 1199)
    exact fast_center_pair (k:=k-1) (j:=1) hc cap hs sep eq close win
      (by omega) ((Nat.mul_le_mul_right 509 e.le).trans fit)
      ((Nat.mul_le_mul_right 20414000000 e.le).trans lo)
      (hi.trans_le (Nat.mul_le_mul_right 20414000000 (Nat.add_le_add_right e.ge 1)))
      (le_trans (by decide) spread) (le_trans (Nat.add_le_add_right dist _) (by decide))
  have e : k-15+15=k := by omega
  have spread := Nat.mul_le_mul_right 559287672 (by omega : 1186 ≤ k-15)
  have dist := Nat.mul_le_mul_right 17000000 (by omega : k-15 ≤ 16641)
  exact fast_center_pair (k:=k-15) (j:=15) hc cap hs sep eq close win
    (by omega) ((Nat.mul_le_mul_right 509 e.le).trans fit)
    ((Nat.mul_le_mul_right 20414000000 e.le).trans lo)
    (hi.trans_le (Nat.mul_le_mul_right 20414000000 (Nat.add_le_add_right e.ge 1)))
    (le_trans (by decide) spread) (le_trans (Nat.add_le_add_right dist _) (by decide))

theorem large_entries (r4 : Windows 20414000509 20973288181 509)
    (a c w H h : ℕ) (pa : 0 < a) (span : H = c-a)
    (low : 262144 < H) (cap : H ≤ 8500000)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h)
    (start : 2520994705244 ≤ w) : H ≤ h+63 ∧ 40000000*H ≤ w := by
  have big : 256 ≤ H := by omega
  have wh := KaneRange.ceiling pa span big cap ph hs sep bound cube eq
  have lag : H ≤ h+63 :=
    lag_from_low (W:=62) (by omega) hs eq wh (by decide) (by decide) (by decide) (by decide)
  exact ⟨lag,forty_million (by omega) low.le cap hs sep eq start r4⟩

end KaneFinite
end

/- Source module FastCaps -/
section
namespace KaneDyadic
open Real KaneFinite

theorem upper_entries {a c w H h : ℕ} (pa : 0 < a) (span : H=c-a)
    (low : 256 ≤ H) (cap : H ≤ 8500000)
    (ph : 0 < h) (hs : h ≤ H) (sep : c ≤ w-h)
    (bound : w < 2*c^(Nat.log 2 H+1))
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial h) :
    65536 < H ∧ 2520994705244 ≤ w ∧ (H ≤ 262144 → H ≤ h+30) :=
  from_strips pa span low cap ph hs sep bound cube eq
    fast_strip_0 fast_strip_1 fast_strip_2 fast_strip_3 fast_strip_4 fast_strip_5 fast_strip_6 fast_strip_7 fast_strip_8 fast_strip_9

end KaneDyadic
end

theorem OMA.solution : OMA.R_oeis_a108069_R2_H3_R3.H2 := by
  intro a c w H h pa span low cap ph hs sep bound cube eq
  obtain ⟨en,wh,lag⟩ := @KaneDyadic.upper_entries a c w H h pa span low cap ph hs sep bound cube eq
  refine ⟨en,wh,lag,?_⟩
  intro big
  exact KaneFinite.large_entries KaneFinite.fast_strip_4
    a c w H h pa span big cap ph hs sep bound cube eq wh
