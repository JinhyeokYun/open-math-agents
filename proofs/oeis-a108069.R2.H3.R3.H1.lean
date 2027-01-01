import OMAReductions.R_oeis_a108069_R2_H3_R3
import Mathlib

/-!
# A108069, minimum span and logarithmic bound for nested equalities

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

section
namespace KaneProjection

open Finset

lemma carry {t n p i : ℕ} (h : n ≤ t) (hp : 0 < p) :
    p^i ≤ n % p^i + (t-n) % p^i ↔ t / p^i = n / p^i + (t-n) / p^i + 1 := by
  have hdiv := Nat.add_div (a:=n) (b:=t-n) (pow_pos hp i)
  rw [Nat.add_sub_of_le h] at hdiv
  split at hdiv <;> omega

end KaneProjection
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

end KaneDyadic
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

end KaneFinite
end

/- Source module KaneBase -/
section
namespace KaneBlockReview

def facts (p : Nat) : Nat → Nat :=
  Nat.rec 1 fun i a =>
    Nat.lor (Nat.shiftLeft a 11) (Nat.mod (Nat.mul (Nat.land a 2047) (Nat.succ i)) p)

def fac (p : Nat) : Nat := facts p (Nat.sub p 1)

def atFac (p a t : Nat) : Nat :=
  Nat.land 2047 (Nat.shiftRight a (Nat.mul (Nat.sub p (Nat.succ t)) 11))

def inverse (a t p : Nat) : Nat :=
  let v := Nat.land 2047 (Nat.shiftRight a (Nat.mul t 11))
  if Nat.mod t 2 = 0 then Nat.sub p v else v

def prod (p h a j : Nat) : Nat :=
  let t := Nat.sub (Nat.sub p h) (Nat.succ j)
  Nat.mod (Nat.mul (Nat.land 2047 (Nat.shiftRight a (Nat.mul j 11))) (inverse a t p)) p

def all (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 1 (fun i z => Nat.land z (f i)) n

def invcheck (p : Nat) : Nat :=
  let a := fac p
  all p fun t =>
    if Nat.mod (Nat.mul (atFac p a t) (inverse a t p)) p = 1 then
      if atFac p a t = (match t with
          | 0 => 1
          | n+1 => Nat.mod (Nat.mul (Nat.succ n) (atFac p a n)) p)
      then 1 else 0
    else 0

def imagecheck (p lo w b : Nat) : Nat :=
  let a := fac p
  all w fun k =>
    let h := Nat.add lo k
    Nat.land (Nat.shiftRight b k) (all (Nat.sub p h) fun j =>
      Nat.shiftRight b (Nat.add (Nat.mul w (prod p h a j)) k))

def ones (w : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 w) 1

def part (p H m a b w start : Nat) : Nat → Nat :=
  Nat.rec (ones (Nat.mul m (Nat.sub H 1))) fun j acc =>
    Nat.lor (Nat.shiftLeft acc m)
      (Nat.land (ones m)
        (Nat.shiftRight b (Nat.add (Nat.mul w (prod p H a j)) start)))

def single (p H m b w start : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (part p H m (fac p) b w start (Nat.sub p H)) m) (ones m)

def rep (r a : Nat) : Nat → Nat :=
  Nat.rec a fun k b => Nat.lor b (Nat.shiftLeft b (Nat.shiftLeft r k))

lemma all_ok {n : Nat} {f : Nat → Nat} (ok : (all n f).testBit 0 = true)
    {i : Nat} (hi : i < n) : (f i).testBit 0 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((all n f) &&& f n).testBit 0 = true at ok
    rw [Nat.testBit_and, Bool.and_eq_true] at ok
    by_cases h : i = n
    · subst i
      exact ok.2
    exact ih ok.1 (by omega)

lemma inv_ok {p : Nat} (ok : (invcheck p).testBit 0 = true) {t : Nat} (ht : t < p) :
    (atFac p (fac p) t * inverse (fac p) t p) % p = 1 ∧
    atFac p (fac p) t = (match t with
      | 0 => 1
      | n+1 => (n+1) * atFac p (fac p) n % p) := by
  unfold invcheck at ok
  dsimp only at ok
  have z := all_ok ok ht
  split_ifs at z with h e
  · exact ⟨h, by cases t <;> exact e⟩
  · simp at z
  · simp at z

lemma fac_ok {p : Nat} (hp : 1 < p) (ok : (invcheck p).testBit 0 = true)
    {t : Nat} (ht : t < p) : atFac p (fac p) t = t.factorial % p := by
  induction t with
  | zero => simpa only [Nat.factorial_zero, Nat.mod_eq_of_lt hp] using (inv_ok ok ht).2
  | succ t ih =>
    have e := (inv_ok ok ht).2
    change _ = (t+1) * atFac p (fac p) t % p at e
    rw [e, ih (by omega), Nat.mul_mod_mod, Nat.factorial_succ]

lemma prod_ok {p h j : Nat} (hp : 1 < p) (ok : (invcheck p).testBit 0 = true)
    (hj : j < p - h) : prod p h (fac p) j = (p-h-j).ascFactorial h % p := by
  let t := p-h-(j+1)
  have ht : t < p := by dsimp [t]; omega
  have hh : t+h < p := by dsimp [t]; omega
  have x : Nat.sub p (t+h).succ = j := by change p - (t+h+1) = j; dsimp [t]; omega
  have y : p-h-j = t+1 := by dsimp [t]; omega
  have e : prod p h (fac p) j = (atFac p (fac p) (t+h) * inverse (fac p) t p) % p := by
    unfold atFac
    rw [x]
    rfl
  have v := (inv_ok ok ht).1
  rw [fac_ok hp ok ht, Nat.mod_mul_mod] at v
  rw [e, fac_ok hp ok hh, Nat.mod_mul_mod, y, ← Nat.factorial_mul_ascFactorial]
  rw [Nat.mul_right_comm, ← Nat.mod_mul_mod, v, one_mul]

lemma block_mod (p z h : Nat) :
    z.ascFactorial h % p = (z%p).ascFactorial h % p := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.mul_mod, ih,
      ← Nat.mod_add_mod z p h, ← Nat.mul_mod]

lemma no_wrap {p z h : Nat} (hp : 1 < p) (hh : 0 < h)
    (hn : z.ascFactorial h % p ≠ 0) :
    0 < z%p ∧ z%p + h ≤ p := by
  rw [block_mod] at hn
  constructor
  · by_contra! e
    have hz : z%p = 0 := by omega
    cases h with
    | zero => omega
    | succ h => simp [hz, Nat.zero_ascFactorial] at hn
  · by_contra! e
    have hp' : z%p < p := Nat.mod_lt _ (by omega)
    have hh' : h = (p-z%p) + (1+(h-(p-z%p+1))) := by omega
    rw [hh', ← Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hp'.le,
      Nat.add_comm 1, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial] at hn
    exact hn (by rw [Nat.mul_mod, Nat.mul_mod p, Nat.mod_self, zero_mul, Nat.zero_mod, mul_zero, Nat.zero_mod])

lemma image_ok {p lo w b h y : Nat} (hp : 1 < p) (ok : (invcheck p).testBit 0 = true)
    (img : (imagecheck p lo w b).testBit 0 = true) (hh : 0 < h)
    (hl : lo ≤ h) (hw : h < lo+w) :
    b.testBit (w * (y.ascFactorial h % p) + (h-lo)) = true := by
  let k := h-lo
  have hk : k < w := by dsimp [k]; omega
  have he : Nat.add lo k = h := Nat.add_sub_of_le hl
  unfold imagecheck at img
  dsimp only at img
  have z := all_ok img hk
  change ((b >>> k) &&& all (p-(Nat.add lo k)) (fun j =>
    b >>> (w * prod p (Nat.add lo k) (fac p) j + k))).testBit 0 = true at z
  rw [he, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_zero] at z
  by_cases e : y.ascFactorial h % p = 0
  · rw [e, Nat.mul_zero, Nat.zero_add]
    exact z.1
  obtain ⟨hy, le⟩ := no_wrap hp hh e
  let j := p-h-y%p
  have hj : j < p-h := by dsimp [j]; omega
  have hj' : p-h-j = y%p := by dsimp [j]; omega
  have q := all_ok z.2 hj
  rw [Nat.testBit_shiftRight, Nat.add_zero, prod_ok hp ok hj, hj'] at q
  rw [block_mod p y]
  exact q

lemma ones_ok {m k : Nat} (hk : k < m) : (ones m).testBit k = true := by
  change ((1 <<< m)-1 : Nat).testBit k = true
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hk]

lemma left_or {u v m k : Nat} (hk : k ≥ m) (ok : u.testBit (k-m) = true) :
    (Nat.lor (Nat.shiftLeft u m) v).testBit k = true := by
  change ((u <<< m) ||| v).testBit k = true
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_true hk, ok]
  rfl

lemma right_or {u v k : Nat} (ok : v.testBit k = true) :
    (Nat.lor u v).testBit k = true := by
  change (u ||| v).testBit k = true
  simp only [Nat.testBit_or, ok, Bool.or_true]

lemma part_ok {p H m b w lo start h k y : Nat}
    (hp : 1 < p) (ok : (invcheck p).testBit 0 = true)
    (img : (imagecheck p lo w b).testBit 0 = true)
    (hh : 0 < h) (hw : start + m ≤ w)
    (hk : k < m) (hdef : h = lo + start + k)
    {n t : Nat} (hn : n ≤ p - H) (ht : t < H-1+n)
    (eq : (p-H-n+t+1).ascFactorial H % p = y.ascFactorial h % p) :
    (part p H m (fac p) b w start n).testBit (t*m+k) = true := by
  induction n generalizing t with
  | zero =>
    change (ones (m * (H-1))).testBit (t*m+k) = true
    apply ones_ok
    have l := Nat.mul_le_mul_right m (show t+1 ≤ H-1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at l
    rw [Nat.mul_comm m]
    omega
  | succ n ih =>
    change (Nat.lor (Nat.shiftLeft (part p H m (fac p) b w start n) m)
      (Nat.land (ones m)
        (Nat.shiftRight b (w * prod p H (fac p) n + start)))).testBit (t*m+k) = true
    cases t with
    | zero =>
      apply right_or
      change ((ones m) &&& (b >>> (w * prod p H (fac p) n + start))).testBit (0*m+k) = true
      rw [Nat.zero_mul, Nat.zero_add, Nat.testBit_and, ones_ok hk,
        Bool.true_and, Nat.testBit_shiftRight, prod_ok hp ok (by omega)]
      rw [show p-H-(n+1)+0+1 = p-H-n by omega] at eq
      rw [eq, Nat.add_assoc, show start+k = h-lo by omega]
      exact image_ok hp ok img hh (by omega) (by omega)
    | succ t =>
      rw [Nat.succ_mul]
      apply left_or (by omega)
      rw [show t*m+m+k-m = t*m+k by omega]
      apply ih (by omega) (by omega)
      rwa [show p-H-n+t+1 = p-H-(n+1)+(t+1)+1 by omega]

lemma single_ok {p H m b w lo start h k z y : Nat}
    (hp : 1 < p) (ok : (invcheck p).testBit 0 = true)
    (img : (imagecheck p lo w b).testBit 0 = true)
    (hh : 0 < h) (hH : 0 < H) (hP : H < p) (hw : start+m ≤ w)
    (hk : k < m) (hdef : h = lo + start + k)
    (eq : z.ascFactorial H = y.ascFactorial h) :
    (single p H m b w start).testBit (z%p*m+k) = true := by
  have mod := Nat.mod_lt z (show 0<p by omega)
  have q : (z%p).ascFactorial H % p = y.ascFactorial h % p := by rw [← block_mod,eq]
  cases e : z%p with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact right_or (ones_ok hk)
  | succ t =>
    rw [Nat.succ_mul]
    apply left_or (by omega)
    rw [show t*m+m+k-m = t*m+k by omega]
    apply part_ok (y:=y) hp ok img hh hw hk hdef (Nat.le_refl _) (by omega)
    rw [Nat.sub_self, Nat.zero_add, ← e]
    exact q

lemma rep_ok {m p k z b t : Nat} (hz : z < p*2^t)
    (ok : b.testBit (z%p*m+k) = true) :
    (rep (p*m) b t).testBit (z*m+k) = true := by
  induction t generalizing z with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at hz
    rw [Nat.mod_eq_of_lt hz] at ok
    exact ok
  | succ t ih =>
    change (rep (p*m) b t ||| (rep (p*m) b t <<< ((p*m) <<< t))).testBit (z*m+k) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases c : z < p*2^t
    · exact Or.inl (ih c ok)
    right
    let u := z-p*2^t
    have de : z = u+p*2^t := by dsimp [u]; omega
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hz
    have lt : u < p*2^t := by omega
    have mo : z%p = u%p := by rw [de,Nat.add_mul_mod_self_left]
    rw [mo] at ok
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.mul_right_comm p m, de,
      Nat.add_mul, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨by omega, by rw [show u*m+p*2^t*m+k-p*2^t*m=u*m+k by omega]; exact ih lt ok⟩

abbrev Chart := Nat × Nat

def stamp (lo w : Nat) (d : Chart) : Nat :=
  if 256 < d.1 then
    Nat.land (invcheck d.1) (imagecheck d.1 lo w d.2)
  else 0

def Good (lo w : Nat) (bank : List Chart) : Prop :=
  ∀ d ∈ bank, stamp lo w d = 1

lemma good_nil (lo w : Nat) : Good lo w [] := by simp [Good]

lemma good_cons {lo w : Nat} {bank : List Chart} {a : Chart}
    (hd : stamp lo w a = 1) (hb : Good lo w bank) : Good lo w (a :: bank) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact hd
  · exact hb c h

def cap (H : Nat) : Nat := max 1024 (H^3/24)

def initial (H m : Nat) : Nat :=
  Nat.shiftLeft (ones (Nat.mul (Nat.sub (cap H) 1) m)) (Nat.mul 2 m)

def screen (bank : List Chart) (w H m offset t : Nat) : Nat :=
  bank.foldr (fun d a => Nat.land a
    (rep (Nat.mul d.1 m) (single d.1 H m d.2 w offset) t)) (initial H m)

lemma initial_ok {H m z k : Nat} (hz : 2 ≤ z) (bound : z ≤ cap H) (hk : k < m) :
    (initial H m).testBit (z*m+k) = true := by
  change (ones ((cap H - 1)*m) <<< (2*m)).testBit (z*m+k) = true
  have l := Nat.mul_le_mul_right m hz
  have le := Nat.mul_le_mul_right m (show z+1 ≤ cap H - 1+2 by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at le
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
  exact ⟨by omega, ones_ok (by omega)⟩

lemma screen_ok {lo w H m offset t z h k y : Nat} {bank : List Chart}
    (bankok : Good lo w bank)
    (ht : cap H < 257*2^t)
    (hz : 2 ≤ z) (bound : z ≤ cap H) (hH : 0 < H) (up : H < 256)
    (hh : 0 < h) (hw : offset + m ≤ w) (hk : k < m)
    (de : h = lo + offset + k) (eq : z.ascFactorial H = y.ascFactorial h) :
    (screen bank w H m offset t).testBit (z*m+k) = true := by
  induction bank with
  | nil => exact initial_ok hz bound hk
  | cons d ds ih =>
    have hd := bankok d List.mem_cons_self
    unfold stamp at hd
    split at hd
    next gt =>
      have v := congrArg (fun b : Nat => b.testBit 0) hd
      change ((invcheck d.1) &&& (imagecheck d.1 lo w d.2)).testBit 0 = true at v
      rw [Nat.testBit_and,Bool.and_eq_true] at v
      change ((screen ds w H m offset t) &&&
         (rep (d.1*m) (single d.1 H m d.2 w offset) t)).testBit (z*m+k) = true
      rw [Nat.testBit_and,Bool.and_eq_true]
      refine ⟨ih (fun e he => bankok e (List.mem_cons_of_mem d he)), ?_⟩
      have lt := Nat.mul_le_mul_right (2^t) (show 257 ≤ d.1 by omega)
      apply rep_ok (by omega)
      exact single_ok (by omega) v.1 v.2 hh hH (by omega) hw hk de eq
    next => contradiction

end KaneBlockReview
end

/- Source module KaneFinish -/
section
namespace KaneBlockReview

abbrev Survivor := Nat × Nat × Nat

def Endpoints (z H y h : Nat) : Prop :=
  z = 8 ∧ H = 7 ∧ y = 63 ∧ h = 4

def between (z H y h : Nat) : Bool :=
  if z = 8 ∧ H = 7 ∧ h = 4 then true
  else if y = 0 then decide (z.ascFactorial H < (z+H).ascFactorial h)
  else decide (y.ascFactorial h < z.ascFactorial H ∧ z.ascFactorial H < (y+1).ascFactorial h)

lemma increasing {x y h : Nat} (hxy : x < y) (hh : 0 < h) :
    x.ascFactorial h < y.ascFactorial h := by
  cases h with
  | zero => omega
  | succ h =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    have hy : 0 < y.ascFactorial h := by
      cases y with
      | zero => omega
      | succ y => exact Nat.ascFactorial_pos y h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.ascFactorial_le h hxy.le))
      (Nat.mul_lt_mul_of_pos_right (by omega) hy)

lemma finish_ok {z H h v y : Nat}
    (fit : between z H v h = true)
    (low : z+H ≤ y) (hh : 0 < h)
    (eq : z.ascFactorial H = y.ascFactorial h) : Endpoints z H y h := by
  unfold between at fit
  split_ifs at fit with e ev
  · obtain ⟨rfl, rfl, rfl⟩ := e
    have hit : Nat.ascFactorial 8 7 = Nat.ascFactorial 63 4 := by decide +kernel
    rw [hit] at eq
    have : y = 63 := by
      rcases Nat.lt_trichotomy y 63 with l|l|l
      · exact False.elim ((ne_of_lt (increasing l hh)) eq.symm)
      · exact l
      · exact False.elim ((ne_of_lt (increasing l hh)) eq)
    exact ⟨rfl,rfl,this,rfl⟩
  · have bad := of_decide_eq_true fit
    rw [eq] at bad
    exact False.elim ((not_lt_of_ge (Nat.ascFactorial_le h low)) bad)
  · obtain ⟨a,b⟩ := of_decide_eq_true fit
    rw [eq] at a b
    rcases Nat.lt_or_ge v y with l | l
    · exact False.elim ((not_lt_of_ge (Nat.ascFactorial_le h (show v+1 ≤ y by omega))) b)
    exact False.elim ((not_lt_of_ge (Nat.ascFactorial_le h l)) a)

def residual (start m : Nat) (cases : List Survivor) : Nat :=
  cases.foldr (fun v n => Nat.lor (Nat.shiftLeft 1 (v.1*m+(v.2.1-start))) n) 0

def justify (H start m : Nat) (v : Survivor) : Bool :=
  decide (start ≤ v.2.1 ∧ v.2.1 < start+m) && between v.1 H v.2.2 v.2.1

lemma address {a b m i j : Nat} (hi : i < m) (hj : j < m) (e : a*m+i = b*m+j) :
    a = b ∧ i = j := by
  rcases Nat.lt_trichotomy a b with l | l | l
  · have g := Nat.mul_le_mul_right m (show a+1 ≤ b by omega)
    rw [Nat.succ_mul] at g
    omega
  · subst b
    exact ⟨rfl, by omega⟩
  · have g := Nat.mul_le_mul_right m (show b+1 ≤ a by omega)
    rw [Nat.succ_mul] at g
    omega

lemma residual_ok {H m z k y start : Nat} {cases : List Survivor}
    (hz : z+H ≤ y) (hk : k < m) (hh : 0 < start+k)
    (ok : cases.all (justify H start m) = true)
    (bit : (residual start m cases).testBit (z*m+k) = true)
    (eq : z.ascFactorial H = y.ascFactorial (start+k)) : Endpoints z H y (start+k) := by
  induction cases with
  | nil =>
    change Nat.testBit 0 _ = true at bit
    simp at bit
  | cons v vs ih =>
    change ((1 <<< (v.1*m+(v.2.1-start))) ||| residual start m vs).testBit (z*m+k) = true at bit
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff] at bit
    rcases bit with h | h
    · have p := ok.1
      rw [justify, Bool.and_eq_true, decide_eq_true_iff] at p
      obtain ⟨r,s⟩ := address (show v.2.1-start < m by omega) hk h
      have c : v.2.1 = start+k := by omega
      have vfit := p.2
      rw [r,c] at vfit
      exact finish_ok vfit hz hh eq
    exact ih ok.2 h

def base (g : Bool) : Nat := if g then 22 else 4
def span (g : Bool) : Nat := if g then 232 else 18
def beginAt (g : Bool) (H : Nat) : Nat :=
  if g then (if H < 64 then 22 else H-24) else 4
def size (g : Bool) (H : Nat) : Nat :=
  if g then H-beginAt g H-1 else min 18 (H-5)

def confirm (g : Bool) (bank : List Chart) (H n t : Nat) (rest : List Survivor) : Bool :=
  let start := beginAt g H
  let m := size g H
  decide (cap H < 257 * 2^t ∧ base g ≤ start ∧ start+m ≤ base g + span g) &&
  rest.all (justify H start m) &&
  (screen (bank.take n) (span g) H m (start-base g) t == residual start m rest)

def Solved (g : Bool) (H : Nat) : Prop :=
  ∀ z y h : Nat, 2 ≤ z → z ≤ cap H → z+H ≤ y → 0 < h → 0 < H → H < 256 →
    beginAt g H ≤ h → h < beginAt g H + size g H →
    z.ascFactorial H = y.ascFactorial h → Endpoints z H y h

lemma sound {g : Bool} {bank : List Chart} (good : Good (base g) (span g) bank)
    {H n t : Nat} {rest : List Survivor} (cf : confirm g bank H n t rest = true) :
    Solved g H := by
  intro z y h hz bound low hh hH up hl hu eq
  unfold confirm at cf
  dsimp only at cf
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at cf
  obtain ⟨⟨⟨ht,hlo,hhi⟩,oks⟩,bits⟩ := cf
  have good' : Good (base g) (span g) (bank.take n) :=
    fun d hd => good d (List.mem_of_mem_take hd)
  let k := h-beginAt g H
  have hk : k < size g H := by dsimp [k]; omega
  have ha : h = beginAt g H + k := by dsimp [k]; omega
  have bit := screen_ok (offset:=beginAt g H-base g)
    good' ht hz bound hH up hh (by omega) hk (by omega) eq
  rw [bits] at bit
  rw [ha] at hh eq ⊢
  exact residual_ok low hk hh oks bit eq

def RangeSolved (g : Bool) (lo hi : Nat) : Prop :=
  ∀ H : Nat, lo ≤ H → H < hi → Solved g H

lemma combine {g : Bool} {lo mid hi : Nat}
    (a : RangeSolved g lo mid) (b : RangeSolved g mid hi) :
    RangeSolved g lo hi := by
  intro H l h
  rcases Nat.lt_or_ge H mid with t|t
  · exact a H l t
  exact b H t h

lemma cell {g : Bool} {H : Nat} (s : Solved g H) : RangeSolved g H (H+1) := by
  intro n l h
  have hn : n = H := by omega
  rwa [hn]
end KaneBlockReview
end

/- Source module KaneGlue -/
section
namespace KaneBlockReview

/-- Legendre for factorial arguments below 256. -/
def trimOrder (n : ℕ) : ℕ :=
  n/2+n/4+n/8+n/16+n/32+n/64+n/128

lemma trim_factorial {n : ℕ} (hn : n < 256) :
    n.factorial.factorization 2 = trimOrder n := by
  have bound : Nat.log 2 n < 8 :=
    Nat.log_lt_of_lt_pow' (by decide) (by norm_num; omega)
  rw [Nat.factorization_factorial Nat.prime_two bound,
    show Finset.Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
  norm_num [trimOrder]
  omega

def trimAll (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun j ok => f j && ok) n

lemma trim_of_all {f : ℕ → Bool} {n : ℕ} (a : trimAll f n = true)
    {j : ℕ} (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && trimAll f n) = true at a
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact ih c hj
    · exact b

def trimCell (H h : ℕ) : Bool :=
  Nat.ble ((max 1024 (H^3/24)+2*H)^H + 1)
    (2 ^ ((trimOrder H - trimOrder h)*h))

def trimRow (H : ℕ) : Bool :=
  trimAll (fun j => trimCell H (j+22)) (H-46)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma trimTable : trimAll (fun i => trimRow (i+64)) 192 = true := by
  decide +kernel

lemma trim_grid {H h : ℕ} (lo : 64 ≤ H) (hi : H < 256) (n : 22 ≤ h)
    (wide : h+24 < H) :
    (max 1024 (H^3/24)+2*H)^H < 2^((trimOrder H-trimOrder h)*h) := by
  have row : trimRow H = true := by
    have g := trim_of_all trimTable (j := H-64) (by omega)
    simpa only [Nat.sub_add_cancel lo] using g
  have good : trimCell H h = true := by
    unfold trimRow at row
    have g := trim_of_all row (j := h-22) (by omega)
    simpa only [Nat.sub_add_cancel n] using g
  exact Nat.le_of_ble_eq_true good

/-- Kummer bounds the 2-part of the binomial quotient by the
right endpoint of the upper interval. -/
lemma trim_lower {z y H h : ℕ} (hy : 0 < y)
    (hh : 0 < h) (ht : h < H) (bound : H < 256)
    (eq : z.ascFactorial H = y.ascFactorial h) :
    2^(trimOrder H - trimOrder h) ≤ y+h-1 := by
  have dv : H.factorial ∣ y.ascFactorial h := eq ▸ Nat.factorial_dvd_ascFactorial z H
  rw [← Nat.add_descFactorial_eq_ascFactorial', Nat.descFactorial_eq_factorial_mul_choose] at dv
  have pos := Nat.choose_ne_zero (show h ≤ y+h-1 by omega)
  have k := Nat.factorization_le_factorization_of_dvd_right (a := 2) dv
    (Nat.factorial_ne_zero _) (mul_ne_zero (Nat.factorial_ne_zero _) pos)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) pos, Finsupp.add_apply,
    trim_factorial bound, trim_factorial (lt_trans ht bound)] at k
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show trimOrder H - trimOrder h ≤ ((y+h-1).choose h).factorization 2 by omega)).trans
      (Nat.pow_factorization_choose_le (by omega))

/-- Shift the endpoint of the upper interval by scaling both geometric
means. This avoids a factor of two lost to rounding the binary logarithm. -/
lemma trim_upper {z y H h : ℕ} (hz : 0 < z) (lo : z+H ≤ y)
    (hs : h ≤ H) (cap : z ≤ max 1024 (H^3/24))
    (eq : z.ascFactorial H = y.ascFactorial h) :
    (y+h-1)^h ≤ (max 1024 (H^3/24)+2*H)^H := by
  let C := z+H
  have hc : 0 < C := by unfold C; omega
  have upper : z.ascFactorial H ≤ C^H := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hz)
    exact (Nat.ascFactorial_le_pow_add a H).trans
      (Nat.pow_le_pow_left (show a+H ≤ C by unfold C; omega) _)
  have power : y^h ≤ C^H := (Nat.pow_succ_le_ascFactorial y h).trans (eq.symm ▸ upper)
  have shift : C*(y+h-1) ≤ y*(C+H) := by
    have comm := Nat.mul_le_mul lo hs
    change C*h ≤ y*H at comm
    have kd := Nat.mul_le_mul_left C (Nat.sub_le (y+h) 1)
    rw [mul_add] at kd
    rw [mul_add, mul_comm y C]
    exact kd.trans (Nat.add_le_add_left comm _)
  suffices (y+h-1)^h ≤ (C+H)^H by
    exact this.trans (Nat.pow_le_pow_left (by unfold C; omega) _)
  apply le_of_mul_le_mul_left _ (pow_pos hc h)
  calc
    C^h * (y+h-1)^h = (C*(y+h-1))^h := (mul_pow ..).symm
    _ ≤ (y*(C+H))^h := Nat.pow_le_pow_left shift _
    _ = y^h * (C+H)^h := mul_pow ..
    _ ≤ C^H * (C+H)^h := Nat.mul_le_mul_right _ power
    _ ≤ C^h * (C+H)^H := by
      have rest := Nat.pow_le_pow_left (Nat.le_add_right C H) (H-h)
      have split (r : ℕ) : r^H = r^h * r^(H-h) := by rw [← pow_add, Nat.add_sub_of_le hs]
      rw [split C, split (C+H), mul_assoc, mul_comm (C^(H-h))]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rest)

lemma trim {z y H h : ℕ} (hz : 0<z) (hH : H<256) (hsep : z+H≤y)
    (hh : 4≤h) (gap : h+2≤H) (cap : z ≤ max 1024 (H^3/24))
    (eq : z.ascFactorial H = y.ascFactorial h) :
    H<64 ∨ h≤21 ∨ H≤h+24 := by
  by_contra! bad
  have pos : 0 < h := lt_of_lt_of_le (by decide : 0 < 4) hh
  have short : h < H := lt_of_lt_of_le (by omega : h < h+2) gap
  have lower := trim_lower (by omega) pos short hH eq
  have lifted := Nat.pow_le_pow_left lower h
  rw [← pow_mul] at lifted
  have upper := trim_upper hz hsep short.le cap eq
  exact (not_lt_of_ge (lifted.trans upper)) (trim_grid (by omega) hH (by omega) (by omega))

end KaneBlockReview

namespace KaneBlockReview

lemma from_grid (lowDone : RangeSolved false 6 256) (highDone : RangeSolved true 24 256)
    (a c u w : ℕ) (ha : 0 < a) (hn : c-a < 256) (hc : c ≤ u)
    (hw : 4 ≤ w-u) (gap : w-u+2 ≤ c-a) (bound : a+1 ≤ max 1024 ((c-a)^3/24))
    (_limit : w ≤ c^(c-a))
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u)) :
    a = 7 ∧ c = 14 ∧ u = 62 ∧ w = 66 := by
  have eq' : (a+1).ascFactorial (c-a) = (u+1).ascFactorial (w-u) := by
    rw [← Nat.add_descFactorial_eq_ascFactorial, ← Nat.add_descFactorial_eq_ascFactorial,
        Nat.add_sub_of_le (show a ≤ c by omega), Nat.add_sub_of_le (show u ≤ w by omega)]
    exact eq
  have sep : a+1+(c-a) ≤ u+1 := by omega
  have cut := trim (by omega : 0<a+1) hn sep hw gap bound eq'
  have done : Endpoints (a+1) (c-a) (u+1) (w-u) := by
    by_cases low : w-u ≤ 21
    · apply lowDone (c-a) (by omega) hn _ _ _ (by omega) bound sep (by omega) (by omega) hn _ _ eq'
      · simp [beginAt]; omega
      · simp [size,beginAt]; omega
    · apply highDone (c-a) (by omega) hn _ _ _ (by omega) bound sep (by omega) (by omega) hn _ _ eq'
      · simp [beginAt]
        split <;> omega
      · simp [size,beginAt]
        split <;> omega
  unfold Endpoints at done
  omega

end KaneBlockReview
end

/- Source module LiteBase -/
section
namespace KaneBlockReview.Lite

def repeatTo (d a N : Nat) : Nat := rep d a (Nat.succ (Nat.log2 (Nat.div N d)))

def shade (N d : Nat) : Nat :=
  repeatTo d (Nat.shiftLeft 1 (Nat.add d d)) N

def sieve (N : Nat) : Nat → Nat :=
  Nat.rec 0 fun j z =>
    let d := Nat.add j 2
    if d ≤ 41 ∨ Nat.gcd d (Nat.factorial 41) = 1 then
      Nat.lor z (shade N d)
    else z

def hit (N d h : Nat) : Nat :=
  repeatTo d (ones h) N

def runMask (m : Nat) : Nat → Nat := Nat.rec m fun i a =>
  Nat.land a (Nat.shiftLeft m (Nat.succ i))

def line (N r h d : Nat) : Nat :=
  Nat.land (ones (Nat.succ N))
    (Nat.land (hit N d h) (runMask (sieve N r) (Nat.sub h 1)))

lemma repeated {d N b n k : Nat} (pd : 0 < d) (hn : n ≤ N)
    (ok : b.testBit (n%d + k) = true) :
    (repeatTo d b N).testBit (n+k) = true := by
  have hz : n < d * 2^((N/d).log2 + 1) := by
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt hn ((Nat.div_lt_iff_lt_mul pd).mp Nat.lt_log2_self)
  have tagged := rep_ok (m:=1) (k:=k) hz (b:=b) (by simpa using ok)
  rw [Nat.mul_one, Nat.mul_one] at tagged
  exact tagged

lemma shade_ok {d N n : Nat} (pd : 0 < d) (hn : n ≤ N)
    (dv : d ∣ n) (lo : d + d ≤ n) : (shade N d).testBit n = true := by
  have divides : d ∣ n - (d+d) := Nat.dvd_sub dv (dvd_add (dvd_refl d) (dvd_refl d))
  have t := repeated (b:=1 <<< (d+d)) (k:=d+d) pd ((Nat.sub_le n (d+d)).trans hn)
    (by rw [Nat.mod_eq_zero_of_dvd divides, zero_add, Nat.testBit_shiftLeft]; simp)
  rw [Nat.sub_add_cancel lo] at t
  exact t

lemma blend {d N r n : Nat} (gd : d ≤ 41 ∨ Nat.gcd d (Nat.factorial 41) = 1)
    (lo : 2 ≤ d) (bound : d ≤ r+1) (hit0 : (shade N d).testBit n = true) :
    (sieve N r).testBit n = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    change (if r+2 ≤ 41 ∨ Nat.gcd (r+2) (Nat.factorial 41) = 1 then
      sieve N r ||| shade N (r+2) else sieve N r).testBit n = true
    by_cases e : d = r+2
    · subst d
      rw [if_pos gd, Nat.testBit_or, hit0, Bool.or_true]
    have h := ih (by omega)
    split
    · rw [Nat.testBit_or, h, Bool.true_or]
    exact h

lemma sieve_ok {N r n : Nat} (stop : N ≤ r^2)
    (lo : 2 ≤ n) (hi : n ≤ N) (comp : ¬ n.Prime) :
    (sieve N r).testBit n = true := by
  have pp := Nat.minFac_prime (show n ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (show 0 < n by omega) comp
  have lim : n.minFac ≤ r := by
    by_contra! e
    exact (not_lt_of_ge (sq.trans (hi.trans stop))) (Nat.pow_lt_pow_left e (by decide))
  have gd : n.minFac ≤ 41 ∨ Nat.gcd n.minFac (Nat.factorial 41) = 1 := by
    by_cases e : n.minFac ≤ 41
    · exact Or.inl e
    exact Or.inr (pp.coprime_iff_not_dvd.mpr (fun dv => e (pp.dvd_factorial.mp dv)))
  apply blend gd pp.two_le (by omega)
  apply shade_ok pp.pos hi (Nat.minFac_dvd n)
  have twice := Nat.mul_le_mul_right n.minFac pp.two_le
  rw [two_mul, ← pow_two] at twice
  exact twice.trans sq

lemma run_ok {m n t : Nat} (ht : t ≤ n)
    (ticks : ∀ i, n-t ≤ i → i ≤ n → m.testBit i = true) :
    (runMask m t).testBit n = true := by
  induction t with
  | zero => exact ticks n (by omega) le_rfl
  | succ t ih =>
    change (runMask m t &&& (m <<< (t+1))).testBit n = true
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_iff]
    exact ⟨ih (by omega) (fun i hi => ticks i (by omega)), ht,
      ticks _ (by omega) (by omega)⟩

lemma hit_ok {d h n N : Nat} (pd : 0 < d) (hi : n ≤ N)
    (dv : n%d < h) : (hit N d h).testBit n = true :=
  repeated (k:=0) pd hi (ones_ok dv)

lemma line_ok {d h n r N : Nat} (stop : N ≤ r^2) (pd : 0 < d)
    (lo : h < n) (hi : n ≤ N) (dv : n%d < h)
    (allComp : ∀ i, n-h < i → i ≤ n → ¬ i.Prime) :
    (line N r h d).testBit n = true := by
  have hh : 0 < h := by omega
  change ((ones (N+1)) &&& (hit N d h &&& runMask (sieve N r) (h-1))).testBit n = true
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨ones_ok (Nat.lt_succ_of_le hi),hit_ok pd hi dv,run_ok (by omega) ?_⟩
  intro i l u
  exact sieve_ok stop (by omega) (u.trans hi) (allComp _ (by omega) u)

end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

def tri (n : Nat) : Nat := n/3+n/9+n/27+n/81+n/243

lemma tri_eq {n : ℕ} (hn : n < 256) :
    n.factorial.factorization 3 = tri n := by
  have bound : Nat.log 3 n < 6 :=
    Nat.log_lt_of_lt_pow' (by decide) (by norm_num; omega)
  rw [Nat.factorization_factorial Nat.prime_three bound,
    show Finset.Ico 1 6 = ({1,2,3,4,5} : Finset ℕ) by decide]
  norm_num [tri]
  omega

def debit (H : Nat) : Nat := (cap H + 2*H)^H
def power2 (H h : Nat) : Nat := 2^(trimOrder H-trimOrder (h-1))
def power3 (H h : Nat) : Nat := 3^(tri H-tri (h-1))

structure Trial (H h w : ℕ) : Prop where
  hh : 22 ≤ h
  gap : h+2 ≤ H
  pos : h < w
  limit : w^h ≤ debit H
  two : w % power2 H h < h
  three : w % power3 H h < h
  absent : ∀ i, w-h < i → i ≤ w → ¬ i.Prime
  product : ∃ z : ℕ, z.ascFactorial H = (w-h+1).ascFactorial h

lemma factorResidue {c H w h p : ℕ} (pp : p.Prime)
    (ph : 0 < h) (hw : h ≤ w) (eq : c.descFactorial H = w.descFactorial h) :
    w % (p^(H.factorial.factorization p - (h-1).factorial.factorization p)) < h := by
  let e := H.factorial.factorization p - (h-1).factorial.factorization p
  change w % (p^e) < h
  by_cases sm : p^e ≤ h
  · exact (Nat.mod_lt _ (pow_pos pp.pos _)).trans_le sm
  have dv : H.factorial ∣ (h-1).factorial * (h*w.choose h) := by
    have fact : h.factorial=(h-1).factorial*h := by
      conv => lhs; rw [← Nat.sub_add_cancel ph]
      rw [Nat.factorial_succ,Nat.sub_add_cancel ph,Nat.mul_comm]
    rw [← mul_assoc, ← fact, ← Nat.descFactorial_eq_factorial_mul_choose, ← eq,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_right _ _
  have k := Nat.factorization_le_factorization_of_dvd_right (a:=p) dv
    (Nat.factorial_ne_zero _)
    (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.mul_ne_zero ph.ne' (Nat.choose_ne_zero hw)))
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.mul_ne_zero ph.ne' (Nat.choose_ne_zero hw)),
    Finsupp.add_apply] at k
  obtain ⟨x,l,u,md⟩ := KaneDyadic.shifted pp ph hw (lt_of_not_ge sm)
    (show e ≤ (h*w.choose h).factorization p by unfold e; omega)
  have r := Nat.mod_eq_zero_of_dvd md
  have small : w-x < p^e := by omega
  rw [← Nat.sub_add_cancel u,Nat.add_mod,r,Nat.mod_eq_of_lt small,Nat.add_zero,Nat.mod_eq_of_lt small]
  omega

lemma makeTrial {z H h y : ℕ} (hz : 2 ≤ z) (lim : z ≤ cap H)
    (sep : z+H ≤ y) (top : H < 256) (hh : 22 ≤ h) (gap : h+2 ≤ H)
    (eq : z.ascFactorial H = y.ascFactorial h) : Trial H h (y+h-1) := by
  have lifted := trim_upper (by omega : 0 < z) sep (by omega) lim eq
  have original := eq
  rw [← Nat.add_descFactorial_eq_ascFactorial', ← Nat.add_descFactorial_eq_ascFactorial'] at eq
  refine ⟨hh,gap,by omega,lifted,?_,?_,?_,z,?_⟩
  · have r := factorResidue Nat.prime_two (by omega) (by omega) eq
    rw [trim_factorial top,trim_factorial (show h-1 < 256 by omega)] at r
    exact r
  · have r := factorResidue Nat.prime_three (by omega) (by omega) eq
    rw [tri_eq top,tri_eq (show h-1 < 256 by omega)] at r
    exact r
  · intro i l u prime
    obtain ⟨k,v,o,_⟩ := KaneFinite.paired_entry (k:=1) (by omega) (by omega) eq prime
      (by simpa using l) (by simpa using u)
    omega
  · rwa [show y+h-1-h+1 = y by omega]

lemma Trial.small {H h w q : ℕ} (a : Trial H h w)
    (r : w % q < h) : q^h ≤ debit H := by
  suffices q ≤ w from (Nat.pow_le_pow_left this _).trans a.limit
  by_contra! b
  rw [Nat.mod_eq_of_lt b] at r
  exact r.not_ge a.pos.le

lemma Trial.less {H h w q : ℕ} (a : Trial H h w)
    (s : debit H < q^h) : w < q := by
  by_contra! b
  exact s.not_ge ((Nat.pow_le_pow_left b _).trans a.limit)

end KaneBlockReview.Lite

namespace KaneBlockReview.Lite
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6500 in
lemma band2 : line 155921 395 72 1 = 0 := by decide +kernel
end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

abbrev Zone := ℕ × ℕ × ℕ

def zones : List Zone :=
  [(114,0,1349533), (82,14,2600000), (72,0,155921), (66,10,448451),
   (42,15,982981), (62,8,203461), (118,10,1895359), (68,7,186481), (70,8,212701)]

def safe (Z : Zone) : Prop :=
  0 < Z.1 ∧ ∃ r, Z.2.2 ≤ r^2 ∧ line Z.2.2 r Z.1 (2^Z.2.1) = 0

def fits (H h : ℕ) (Z : Zone) : Bool :=
  decide (Z.1 ≤ h ∧ Z.2.1 ≤ trimOrder H - trimOrder (h-1) ∧ debit H < (Z.2.2+1)^h)

lemma narrow {w h u d : ℕ} (pos : h < w) (p : 0 < u) (cap0 : u ≤ h)
    (md : w % d < h) :
    ∃ n, u < n ∧ w-h ≤ n-u ∧ n ≤ w ∧ n % d < u := by
  let x := w-w%d
  let n := max x (w-h+u)
  have hx : x % d = 0 := by
    have q : x = d*(w/d) := by dsimp [x]; have := Nat.mod_add_div w d; omega
    rw [q,Nat.mul_mod_right]
  have xn : x ≤ n := le_max_left ..
  have wn : w-h+u ≤ n := le_max_right ..
  have nw : n ≤ w := max_le (Nat.sub_le _ _) (by omega)
  have s : n-x < u := by dsimp [n,x]; omega
  refine ⟨n,by omega,by omega,nw,?_⟩
  calc
    n%d = (n-x)%d := by
      conv => lhs; rw [← Nat.sub_add_cancel xn,Nat.add_mod,hx,Nat.add_zero,Nat.mod_mod]
    _ ≤ n-x := Nat.mod_le _ _
    _ < u := s

lemma zoneBlocks {H h w : ℕ} (a : Trial H h w) {Z : Zone}
    (clear : safe Z) (ok : fits H h Z = true) : False := by
  unfold fits at ok
  obtain ⟨l,e,u⟩ := of_decide_eq_true ok
  obtain ⟨pos,r,capr,cert⟩ := clear
  have hi : w ≤ Z.2.2 := Nat.lt_succ_iff.mp (a.less u)
  have dv : 2^Z.2.1 ∣ power2 H h := pow_dvd_pow 2 e
  have m : w%(2^Z.2.1) < h := by
    rw [← Nat.mod_mod_of_dvd w dv]
    exact (Nat.mod_le ..).trans_lt a.two
  obtain ⟨n,pn,begin0,en,mn⟩ := narrow a.pos pos l m
  have bad := line_ok capr (by positivity : 0 < 2^Z.2.1) pn (en.trans hi) mn
    (fun i b t => a.absent i (begin0.trans_lt b) (t.trans en))
  simp [cert] at bad

def upperPair (H h : Nat) : Bool :=
  Nat.ble (Nat.succ (debit H)) ((power2 H h)^h) || zones.any (fits H h)

def upperRow (H : Nat) : Bool :=
  trimAll (fun i => upperPair H (H-24+i)) 23

lemma upper_ok (grid : trimAll (fun i => upperRow (78+i)) 178 = true)
    (bands : ∀ Z ∈ zones, safe Z)
    {H h w : ℕ} (lo : 78 ≤ H) (up : H < 256) (near : H-24 ≤ h) (a : Trial H h w) :
    False := by
  have row : upperRow H = true := by
    have r := trim_of_all grid (j:=H-78) (by omega)
    rwa [Nat.add_sub_of_le lo] at r
  have cell : upperPair H h = true := by
    have lim := a.gap
    have t := trim_of_all row (j:=h-(H-24)) (by omega)
    rwa [Nat.add_sub_of_le near] at t
  unfold upperPair at cell
  rcases Bool.or_eq_true_iff.mp cell with ex | rest
  · exact (Nat.not_lt_of_ge (a.small a.two)) (Nat.le_of_ble_eq_true ex)
  obtain ⟨z,hz,zfit⟩ := List.any_eq_true.mp rest
  exact zoneBlocks a (bands z hz) zfit

end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

def seek (H goal : ℕ) : ℕ := Nat.rec 0 (fun j z =>
  let c := Nat.add z (Nat.shiftLeft 1 (Nat.sub 15 j))
  if Nat.ble (c.ascFactorial H) goal then c else z) 16

def leaf (H h w : ℕ) : Bool :=
  Nat.ble (Nat.succ (debit H)) (w^h) ||
    let y := (w-h+1).ascFactorial h
    let z := seek H y
    Nat.ble (Nat.succ (z.ascFactorial H)) y &&
    Nat.ble (Nat.succ y) ((z+1).ascFactorial H)

def resolve (H h : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun n => Nat.beq n 0) fun _ recu n =>
    if Nat.beq n 0 then true
    else
      let w := Nat.log2 n
      leaf H h w && recu (Nat.land n (ones w))

lemma leaf_ok {H h w : ℕ} (a : Trial H h w) (ok : leaf H h w = true) : False := by
  unfold leaf at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with left | right
  · exact a.limit.not_gt (Nat.le_of_ble_eq_true left)
  dsimp only at right
  rw [Bool.and_eq_true] at right
  have l := Nat.le_of_ble_eq_true right.1
  have g := Nat.le_of_ble_eq_true right.2
  obtain ⟨z,hz⟩ := a.product
  rcases Nat.lt_or_ge (seek H ((w-h+1).ascFactorial h)) z with e|e
  · have le := Nat.ascFactorial_le H (show seek H ((w-h+1).ascFactorial h)+1 ≤ z from e)
    rw [hz] at le
    exact le.not_gt g
  have le := Nat.ascFactorial_le H e
  rw [hz] at le
  exact le.not_gt l

lemma resolve_ok {H h w n t : ℕ} (a : Trial H h w)
    (bit : n.testBit w = true) (ok : resolve H h t n = true) : False := by
  induction t generalizing n with
  | zero =>
    change Nat.beq n 0 = true at ok
    have e : n = 0 := Nat.eq_of_beq_eq_true ok
    simp [e] at bit
  | succ t ih =>
    change (if Nat.beq n 0 then true else
      leaf H h n.log2 && resolve H h t (n &&& ones n.log2)) = true at ok
    split at ok
    next e =>
      have q : n = 0 := Nat.eq_of_beq_eq_true e
      simp [q] at bit
    rw [Bool.and_eq_true] at ok
    rcases lt_trichotomy w n.log2 with l|e|g
    · apply ih _ ok.2
      rw [Nat.testBit_and,bit,ones_ok l]
      rfl
    · rw [← e] at ok
      exact leaf_ok a ok.1
    · have r := Nat.lt_log2_self (n:=n)
      have lt := Nat.pow_le_pow_right (by decide : 0 < 2) g
      rw [Nat.testBit_lt_two_pow (r.trans_le lt)] at bit
      contradiction

def capMask (H h : Nat) : Nat :=
  Nat.shiftLeft 1 (Nat.succ (Nat.div (Nat.log2 (debit H)) h))

def small (H h : Nat) : Bool :=
  let t := capMask H h
  Nat.ble t 262144 && Nat.ble (Nat.succ (debit H)) (t^h) &&
  resolve H h 36 (Nat.land (ones t)
    (Nat.land (hit t (power2 H h) h)
    (Nat.land (hit t (power3 H h) h)
      (runMask (sieve 262144 512) (Nat.sub h 1)))))

lemma small_ok {H h w : ℕ} (a : Trial H h w)
    (ok : small H h = true) : False := by
  let t := capMask H h
  change (Nat.ble t 262144 && Nat.ble (Nat.succ (debit H)) (t^h) &&
    resolve H h 36 (ones t &&& (hit t (power2 H h) h &&&
      (hit t (power3 H h) h &&& runMask (sieve 262144 512) (h-1))))) = true at ok
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  have lim := Nat.le_of_ble_eq_true ok.1.1
  have hi : w < t := a.less (Nat.le_of_ble_eq_true ok.1.2)
  have l := a.pos
  have hh := a.hh
  apply resolve_ok a _ ok.2
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true]
  refine ⟨ones_ok hi, hit_ok (by unfold power2; positivity) hi.le a.two,
    hit_ok (by unfold power3; positivity) hi.le a.three, run_ok (by omega) ?_⟩
  intro i lb ub
  exact sieve_ok (by decide) (by omega) (by omega) (a.absent i (by omega) ub)

end KaneBlockReview.Lite
end

/- Source module LiteGrids -/
section
namespace KaneBlockReview.Lite

def box (H h : ℕ) : Bool :=
  let q := power2 H h
  let r := power3 H h
  Nat.ble (Nat.succ (debit H)) ((10*q)^h) &&
    trimAll (fun j => trimAll (fun i =>
      let w := (j+1)*q+i
      Nat.ble h (w%r) || Nat.ble (Nat.succ (debit H)) (w^h)) h) 9

lemma box_ok {H h w : ℕ} (a : Trial H h w) (ok : box H h = true) : False := by
  let q := power2 H h
  have pq : 0 < q := by unfold q power2; positivity
  have l : q ≤ w := by
    by_contra! b
    have := a.two
    rw [Nat.mod_eq_of_lt b] at this
    exact this.not_ge a.pos.le
  unfold box at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  have u : w < 10*q := a.less (Nat.le_of_ble_eq_true ok.1)
  have up := (Nat.div_lt_iff_lt_mul pq).mpr u
  have low : 1 ≤ w/q := (Nat.le_div_iff_mul_le pq).mpr (by simpa)
  have row := trim_of_all ok.2 (j:=w/q-1) (by omega)
  have cell := trim_of_all row (j:=w%q) a.two
  change (Nat.ble h (((w/q-1+1)*q+w%q)%power3 H h) ||
    Nat.ble (Nat.succ (debit H)) (((w/q-1+1)*q+w%q)^h)) = true at cell
  rw [Nat.sub_add_cancel low,Nat.div_add_mod',Bool.or_eq_true] at cell
  exact cell.elim (fun e => a.three.not_ge (Nat.le_of_ble_eq_true e))
    (fun e => a.limit.not_gt (Nat.le_of_ble_eq_true e))

def lowPair (H h : Nat) : Bool :=
  Nat.ble (Nat.succ (debit H)) (power2 H h ^ h) ||
  Nat.ble (Nat.succ (debit H)) (power3 H h ^ h) ||
  if Nat.ble (262144^h) (debit H) then box H h else small H h

def lowRow (H : ℕ) : Bool :=
  trimAll (fun i => lowPair H (beginAt true H+i)) (size true H)

lemma low_ok {H h w : ℕ} (grid : lowRow H = true)
    (from0 : beginAt true H ≤ h) (until0 : h < beginAt true H + size true H)
    (a : Trial H h w) : False := by
  have g := trim_of_all grid (j:=h-beginAt true H) (by omega)
  rw [Nat.add_sub_of_le from0,lowPair,Bool.or_eq_true,Bool.or_eq_true] at g
  rcases g with (x|y)|r
  · exact (a.small a.two).not_gt (Nat.le_of_ble_eq_true x)
  · exact (a.small a.three).not_gt (Nat.le_of_ble_eq_true y)
  split at r
  · exact box_ok a r
  exact small_ok a r

lemma highRange (lower : ∀ H : ℕ, 24 ≤ H → H < 78 → lowRow H = true)
    (wide : trimAll (fun i => upperRow (78+i)) 178 = true)
    (bands : ∀ Z ∈ zones, safe Z) :
    RangeSolved true 24 256 := by
  intro H lo hi z y h hz lim sep hh _ _ l u eq
  have t := makeTrial hz lim sep hi
    (by simp only [beginAt, if_true] at l; split at l <;> omega)
    (by simp only [size, if_true] at u; omega) eq
  by_cases e : H < 78
  · exact False.elim (low_ok (lower H lo e) l u t)
  exact False.elim (upper_ok wide bands (by omega) hi
    (by simp only [beginAt, if_true] at l; split at l <;> omega) t)

end KaneBlockReview.Lite

namespace KaneBlockReview.Lite

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6400 in
lemma wideProof : trimAll (fun i => upperRow (78+i)) 178 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6400 in
lemma lower0 : trimAll (fun i => lowRow (24+i)) 4 = true := by decide +kernel

end KaneBlockReview.Lite
end

/- Source module LiteStart -/
section
namespace KaneBlockReview.Lite

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
lemma rows28 : trimAll (fun i => lowRow (28+i)) 2 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
lemma rows30 : trimAll (fun i => lowRow (30+i)) 2 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
lemma rows32 : trimAll (fun i => lowRow (32+i)) 2 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
lemma rows34 : trimAll (fun i => lowRow (34+i)) 2 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
lemma rows36 : trimAll (fun i => lowRow (36+i)) 2 = true := by decide +kernel

lemma lower1 (H : ℕ) (l : 28 ≤ H) (u : H < 38) : lowRow H = true := by
  by_cases b28 : H < 30
  · have r := trim_of_all rows28 (j:=H-28) (by omega)
    rwa [Nat.add_sub_of_le (show 28 ≤ H by omega)] at r
  by_cases b30 : H < 32
  · have r := trim_of_all rows30 (j:=H-30) (by omega)
    rwa [Nat.add_sub_of_le (show 30 ≤ H by omega)] at r
  by_cases b32 : H < 34
  · have r := trim_of_all rows32 (j:=H-32) (by omega)
    rwa [Nat.add_sub_of_le (show 32 ≤ H by omega)] at r
  by_cases b34 : H < 36
  · have r := trim_of_all rows34 (j:=H-34) (by omega)
    rwa [Nat.add_sub_of_le (show 34 ≤ H by omega)] at r
  have r := trim_of_all rows36 (j:=H-36) (by omega)
  rwa [Nat.add_sub_of_le (show 36 ≤ H by omega)] at r

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9200 in
lemma band4 : line 982981 992 42 32768 = 0 := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9200 in
lemma band5 : line 203461 452 62 256 = 0 := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9200 in
lemma band7 : line 186481 432 68 128 = 0 := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9200 in
lemma band8 : line 212701 462 70 256 = 0 := by decide +kernel

end KaneBlockReview.Lite
end

/- Source module LiteSide -/
section
namespace KaneBlockReview.Lite

def side : List Zone := [
  (34,10,104450),
  (36,0,15718),
  (52,0,31448),
  (30,13,262143),
  (40,8,58879),
  (36,7,25506),
  (54,7,58884),
  (30,12,167946),
  (34,8,33280),
  (34,0,9584),
  (44,0,19652),
  (34,7,18836)]

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side0 : line 104450 324 34 1024 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side1 : line 15718 126 36 1 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side2 : line 31448 178 52 1 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side3 : line 262143 512 30 8192 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side4 : line 58879 243 40 256 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side5 : line 25506 160 36 128 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side6 : line 58884 243 54 128 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side7 : line 167946 410 30 4096 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side8 : line 33280 183 34 256 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side9 : line 9584 98 34 1 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side10 : line 19652 141 44 1 = 0 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6500 in
lemma side11 : line 18836 138 34 128 = 0 := by decide +kernel

lemma safe_side : ∀ z ∈ side, safe z := by
  intro z hz
  simp only [side,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,324,by decide,side0⟩
  · exact ⟨by decide,126,by decide,side1⟩
  · exact ⟨by decide,178,by decide,side2⟩
  · exact ⟨by decide,512,by decide,side3⟩
  · exact ⟨by decide,243,by decide,side4⟩
  · exact ⟨by decide,160,by decide,side5⟩
  · exact ⟨by decide,243,by decide,side6⟩
  · exact ⟨by decide,410,by decide,side7⟩
  · exact ⟨by decide,183,by decide,side8⟩
  · exact ⟨by decide,98,by decide,side9⟩
  · exact ⟨by decide,141,by decide,side10⟩
  · exact ⟨by decide,138,by decide,side11⟩

def board (H : Nat) : Bool :=
  trimAll (fun i =>
    let h := beginAt true H + i
    side.any (fits H h) || zones.any (fits H h) || lowPair H h)
    (size true H)

lemma board_ok (bands : ∀ z ∈ zones, safe z) {H h w : ℕ} (g : board H = true)
    (l : beginAt true H ≤ h) (u : h < beginAt true H + size true H)
    (a : Trial H h w) : False := by
  have t := trim_of_all g (j:=h-beginAt true H) (by omega)
  dsimp only at t
  rw [Nat.add_sub_of_le l,Bool.or_eq_true,Bool.or_eq_true] at t
  rcases t with (left|right)|base0
  · obtain ⟨z,hz,e⟩ := List.any_eq_true.mp left
    exact zoneBlocks a (safe_side z hz) e
  · obtain ⟨z,hz,e⟩ := List.any_eq_true.mp right
    exact zoneBlocks a (bands z hz) e
  rw [lowPair,Bool.or_eq_true,Bool.or_eq_true] at base0
  rcases base0 with (x|y)|r
  · exact (a.small a.two).not_gt (Nat.le_of_ble_eq_true x)
  · exact (a.small a.three).not_gt (Nat.le_of_ble_eq_true y)
  split at r
  · exact box_ok a r
  exact small_ok a r

end KaneBlockReview.Lite
end

/- Source module LiteClip -/
section
namespace KaneBlockReview.Lite

def gaps : List ℕ := [75797,86017,96233,129023,129049]

lemma gaps_prime : ∀ p ∈ gaps, Nat.Prime p := by
  intro p hp
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;>
    exact KaneFinite.prime (m:=9) (by decide) (by decide) (by decide +kernel)

def checkPoint (H h r w : ℕ) : Bool :=
  Nat.ble h (w%r) || Nat.ble (Nat.succ (debit H)) (w^h) || Nat.ble w 65535 ||
    gaps.any (fun p => Nat.ble p w && Nat.ble (w+1) (p+h))

def gapGuard (H h x r : ℕ) : Bool :=
  Nat.ble (x+h) 65536 || (Nat.ble h (x%r) && Nat.ble (x%r+h) r) ||
  Nat.ble (Nat.succ (debit H)) (x^h) ||
  trimAll (fun i => checkPoint H h r (x+i)) h

def clips (H h : ℕ) : Bool :=
  Nat.ble (Nat.succ (debit H)) (65536^h) ||
  (Nat.ble (Nat.succ (debit H)) ((77*power2 H h)^h) &&
    trimAll (fun j => gapGuard H h ((j+1)*power2 H h) (power3 H h)) 76)

lemma guard_ok {H h w x i : ℕ} (a : Trial H h w)
    (ok : gapGuard H h x (power3 H h) = true) (lo : i < h) (eq : x+i=w) :
    w < 65536 := by
  let r := power3 H h
  have md : (x+i)%r < h := by rw [eq]; exact a.three
  unfold gapGuard at ok
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at ok
  rcases ok with ((small0|miss)|top)|every
  · have := Nat.le_of_ble_eq_true small0
    omega
  · rw [Bool.and_eq_true] at miss
    have left : h ≤ x%r := Nat.le_of_ble_eq_true miss.1
    have right : x%r+h ≤ r := Nat.le_of_ble_eq_true miss.2
    have m : i < r := by omega
    have v : x%r+i < r := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt v] at md
    omega
  · have lt := a.less (Nat.le_of_ble_eq_true top)
    omega
  have hit := trim_of_all every lo
  rw [eq,checkPoint,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at hit
  rcases hit with ((miss|b)|cut)|touch
  · exact False.elim (a.three.not_ge (Nat.le_of_ble_eq_true miss))
  · exact False.elim (a.limit.not_gt (Nat.le_of_ble_eq_true b))
  · exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true cut)
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp touch
  rw [Bool.and_eq_true] at e
  have low := Nat.le_of_ble_eq_true e.2
  have := a.pos
  exact False.elim (a.absent p (by omega) (Nat.le_of_ble_eq_true e.1) (gaps_prime p hp))

lemma clips_ok {H h w : ℕ} (a : Trial H h w) (ok : clips H h = true) :
    w < 65536 := by
  unfold clips at ok
  rw [Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with small0|⟨up,g⟩
  · exact a.less (Nat.le_of_ble_eq_true small0)
  let q := power2 H h
  have pq : 0 < q := by unfold q power2; positivity
  have small : q ≤ w := by
    by_contra! b
    have := a.two
    rw [Nat.mod_eq_of_lt b] at this
    exact this.not_ge a.pos.le
  have cap0 : w < 77*q := a.less (Nat.le_of_ble_eq_true up)
  have upper := (Nat.div_lt_iff_lt_mul pq).mpr cap0
  have lower : 1 ≤ w/q := (Nat.le_div_iff_mul_le pq).mpr (by simpa)
  have row := trim_of_all g (j:=w/q-1) (by omega)
  rw [Nat.sub_add_cancel lower] at row
  exact guard_ok a row a.two (Nat.div_add_mod' w q)

def farCase (H h : Nat) : Bool :=
  let q := power2 H h
  let r := power3 H h
  Nat.ble (Nat.succ (debit H)) ((10*q)^h) &&
  trimAll (fun j =>
    let x := (j+1)*q
    Nat.ble (Nat.succ (debit H)) (x^h) ||
      (Nat.ble h (x%r) && Nat.ble (x%r+h) r)) 9

lemma far_ok {H h w : ℕ} (a : Trial H h w)
    (ok : farCase H h = true) : False := by
  let q := power2 H h
  let r := power3 H h
  have pq : 0 < q := by unfold q power2; positivity
  have sm : q ≤ w := by
    by_contra! b
    have := a.two
    rw [Nat.mod_eq_of_lt b] at this
    exact this.not_ge a.pos.le
  unfold farCase at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  have cap0 : w < 10*q := a.less (Nat.le_of_ble_eq_true ok.1)
  have upper := (Nat.div_lt_iff_lt_mul pq).mpr cap0
  have lower : 1 ≤ w/q := (Nat.le_div_iff_mul_le pq).mpr (by simpa)
  have row := trim_of_all ok.2 (j:=w/q-1) (by omega)
  let x := w/q*q
  have e : x+w%q=w := Nat.div_add_mod' w q
  rw [Nat.sub_add_cancel lower] at row
  change (Nat.ble (Nat.succ (debit H)) (x^h) ||
    (Nat.ble h (x%r) && Nat.ble (x%r+h) r)) = true at row
  rw [Bool.or_eq_true,Bool.and_eq_true] at row
  rcases row with up|⟨l,u⟩
  · have := a.less (Nat.le_of_ble_eq_true up)
    omega
  have left : h ≤ x%r := Nat.le_of_ble_eq_true l
  have right : x%r+h ≤ r := Nat.le_of_ble_eq_true u
  have low : w%q < h := a.two
  have hit : (x+w%q)%r < h := by rw [e]; exact a.three
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : w%q < r),
    Nat.mod_eq_of_lt (by omega : x%r+w%q < r)] at hit
  omega

end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

def passed (x : ℕ) : Bool :=
  Nat.ble 2 x && (if Nat.ble x 4096 then
    Nat.beq (Nat.gcd x (KaneFinite.tree Nat.succ 6 0)) 1
  else Nat.ble x 4194304 && Nat.beq (Nat.gcd x (KaneFinite.tree Nat.succ 11 0)) 1)

lemma passed_ok {x : ℕ} (e : passed x = true) : Nat.Prime x := by
  rw [passed,Bool.and_eq_true] at e
  obtain ⟨p,r⟩ := e
  have h := Nat.le_of_ble_eq_true p
  split at r
  next a =>
    exact KaneFinite.prime (m:=6) h (Nat.le_of_ble_eq_true a) (Nat.eq_of_beq_eq_true r)
  rw [Bool.and_eq_true] at r
  exact KaneFinite.prime (m:=11) h (Nat.le_of_ble_eq_true r.1) (Nat.eq_of_beq_eq_true r.2)

def stepCode (key : ℕ) : ℕ :=
  Nat.land 255 (Nat.shiftRight 0x1824272a2d3031153334353637383900
    (Nat.shiftLeft (Nat.land 15 key) 3))

def jump (x key : ℕ) : ℕ :=
  let y := x + min 114 (Nat.shiftLeft (stepCode key) 1)
  if passed y then y else 0

def hike : ℕ → ℕ → ℕ → ℕ := Nat.rec jump fun n prev x key =>
  let width := Nat.shiftLeft 4 n
  prev (prev x (Nat.land key (ones width))) (Nat.shiftRight key width)

lemma hike_ok {n w x : ℕ} (key : ℕ) (hx : x ≤ w-114) (hw : 114 < w)
    (absent : ∀ i, w-114 < i → i ≤ w → ¬i.Prime) :
    hike n x key ≤ w-114 := by
  induction n generalizing x key with
  | zero =>
    change jump x key ≤ w-114
    unfold jump
    dsimp only
    split
    next e =>
      by_contra! bad
      exact absent _ bad (by omega) (passed_ok e)
    omega
  | succ n ih =>
    exact ih _ (ih _ hx)

def rich (Z : Zone) : Prop :=
  0 < Z.1 ∧ ∀ n : ℕ, Z.1 < n → n ≤ Z.2.2 → n%(2^Z.2.1) < Z.1 →
    (∀ i, n-Z.1 < i → i ≤ n → ¬i.Prime) → False

lemma safe_rich {Z : Zone} (ok : safe Z) : rich Z := by
  obtain ⟨p,r,capr,cert⟩ := ok
  refine ⟨p,?_⟩
  intro n lo up md miss
  have t := line_ok capr (by positivity : 0 < 2^Z.2.1) lo up md miss
  simp [cert] at t

lemma route_ok {key : ℕ} (cert : 1349533 ≤ hike 14 155807 key) :
    rich (114,0,1349533) := by
  refine ⟨by decide,?_⟩
  change ∀ n : ℕ, 114 < n → n ≤ 1349533 → n%1 < 114 →
    (∀ i, n-114 < i → i ≤ n → ¬i.Prime) → False
  intro n lo up _ miss
  by_cases sm : n ≤ 155921
  · have u := line_ok (r:=395) (h:=72) (d:=1) (by decide : 155921 ≤ 395^2)
      (by decide) (by omega) sm (by omega) (fun i l r => miss i (by omega) r)
    simp [band2] at u
  have := cert.trans (hike_ok key (by omega) lo miss)
  omega

end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

def nearPair (h a b d : Nat) : Bool :=
  Nat.ble (a+b) h && passed (d-a) && passed (d+b)

def packedPair (h d code k : Nat) : Bool :=
  let pair := Nat.shiftRight code (Nat.shiftLeft k 4)
  nearPair h (Nat.land pair 255) (Nat.land (Nat.shiftRight pair 8) 255) (Nat.mul k d)

lemma near_ok {h a b d w : ℕ} (ok : nearPair h a b d = true)
    (hw : h < w) (lt : w-h < d) (le : d ≤ w)
    (absent : ∀ i, w-h < i → i ≤ w → ¬i.Prime) : False := by
  unfold nearPair at ok
  repeat rw [Bool.and_eq_true] at ok
  obtain ⟨⟨u,left⟩,right⟩ := ok
  have hh := Nat.le_of_ble_eq_true u
  by_cases l : w-h < d-a
  · exact absent _ l (by omega) (passed_ok left)
  exact absent (d+b) (by omega) (by omega) (passed_ok right)

lemma packed_ok {N h d code w : ℕ}
    (lo : h < w) (top : w ≤ N) (md : w%d < h)
    (absent : ∀ i, w-h < i → i ≤ w → ¬i.Prime)
    (ok : trimAll (fun j => packedPair h d code (j+1)) (N/d) = true) : False := by
  have low : 1 ≤ w/d := by
    by_contra! bad
    have := Nat.div_add_mod' w d
    rw [show w/d=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad),zero_mul,zero_add] at this
    omega
  have up : w/d ≤ N/d := Nat.div_le_div_right top
  have tick := trim_of_all ok (j:=w/d-1) (by omega)
  rw [Nat.sub_add_cancel low] at tick
  unfold packedPair at tick
  dsimp only at tick
  have e := Nat.div_add_mod' w d
  exact near_ok tick lo (by change w-h < w/d*d; omega) (Nat.div_mul_le_self w d) absent

end KaneBlockReview.Lite
end

/- Source module LiteMap -/
section
namespace KaneBlockReview.Lite

def quick (H h w : Nat) : Bool :=
  let y := (w-h+1).ascFactorial h
  let z : ℕ := if H=58 then 7464 else 6412
  Nat.ble (Nat.succ (debit H)) (w^h) ||
    Nat.ble 1 (Nat.mod y H.factorial) ||
    (Nat.ble (Nat.succ (z.ascFactorial H)) y &&
     Nat.ble (Nat.succ y) ((z+1).ascFactorial H))

lemma quick_ok {H h w : ℕ} (a : Trial H h w) (ok : quick H h w = true) : False := by
  let r := if H=58 then 7464 else 6412
  dsimp only [quick] at ok
  rw [Bool.or_eq_true,Bool.or_eq_true] at ok
  rcases ok with (a0|a0)|a0
  · exact a.limit.not_gt (Nat.le_of_ble_eq_true a0)
  · obtain ⟨z,hz⟩ := a.product
    have dv : H.factorial ∣ (w-h+1).ascFactorial h := hz ▸ Nat.factorial_dvd_ascFactorial z H
    have md := Nat.le_of_ble_eq_true a0
    change 1 ≤ (w-h+1).ascFactorial h % H.factorial at md
    rw [Nat.mod_eq_zero_of_dvd dv] at md
    omega
  rw [Bool.and_eq_true] at a0
  obtain ⟨z,hz⟩ := a.product
  rcases Nat.lt_or_ge r z with e|e
  · have le := Nat.ascFactorial_le H (show r+1 ≤ z from e)
    rw [hz] at le
    exact le.not_gt (Nat.le_of_ble_eq_true a0.2)
  have le := Nat.ascFactorial_le H e
  rw [hz] at le
  exact le.not_gt (Nat.le_of_ble_eq_true a0.1)

def marks (H h : Nat) : Nat :=
  Nat.land 4095 (Nat.shiftRight 0xd010000000000003438810000000002c1000000000000000000000000000b84ae50000000003bb000000000000000000000d210000000000000008a50003010002e1000000000000000000000000c03000000000000000701000041021001000000000000000000000000000000967000000000000000000000000000000cc2c63000000000861841729000092061000000000000000000000000941a45000000000000321000000000000000000 (12*((H*83+h)%116)))

def point (j : Nat) : Nat :=
  Nat.land 65535 (Nat.shiftRight 0x7aec7aec7aec7aeb7aec7aeb7aea7aec7aeb7aea7aec7aeb7aea7ae97aec7aeb7aea7ae97ae87aec7aeb7aea7ae97ae87aec7aeb7aea7ae97ae87ae77ae69d969d969d959d948b9063b263b263b263b19d969d959d949d939d928b908b8f8b8e63b063b07cd47aec7aeb7aea7ae97ae87ae77ae67ae57ae47ae37ae27ae17ae07adf7ade7add7adc7adb7ada7ad97ad87ad77ad663b263b163b0e608e607961e961a32582e002e003d6e3d6d3d6c3d6b3d6a3d693d683d673d663d653d643258325732562e002572257125702e0005502e002e00 (16*j))

def upperBits (H h from0 : Nat) : Nat → Nat :=
  Nat.rec 0 fun j z =>
    let w := point (from0+j)
    if quick H h w then Nat.lor z (Nat.shiftLeft 1 w) else z

lemma upperBits_ok {H h w from0 t : ℕ} (a : Trial H h w)
    (ok : (upperBits H h from0 t).testBit w = true) : False := by
  induction t with
  | zero =>
    change Nat.testBit 0 w = true at ok
    simp at ok
  | succ t ih =>
    let k := point (from0+t)
    let b := upperBits H h from0 t
    change (if quick H h k then b ||| (1 <<< k) else b).testBit w = true at ok
    split at ok
    next yes =>
      rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq] at ok
      rcases ok with one|e
      · exact ih one
      rw [e] at yes
      exact quick_ok a yes
    exact ih ok

def filterMask (H h n : Nat) : Bool :=
  let t := marks H h
  let r := upperBits H h (Nat.shiftRight t 5) (Nat.land 31 t)
  Nat.beq (n &&& r) n

lemma filterMask_ok {H h w n : ℕ} (a : Trial H h w)
    (bit : n.testBit w = true) (ok : filterMask H h n = true) : False := by
  dsimp only [filterMask] at ok
  have r := Nat.eq_of_beq_eq_true ok
  rw [← r, Nat.testBit_and, Bool.and_eq_true] at bit
  exact upperBits_ok a bit.2

def shortBits : Nat := ones 65536 &&& sieve 65536 256

lemma bits_ok : ones 65536 &&& sieve 65536 256 = shortBits := rfl

def shortCheck (H h : Nat) : Bool :=
  let t := capMask H h
  let r := min t 65536
  Nat.ble (Nat.succ (debit H)) (t^h) &&
  filterMask H h (Nat.land (ones r)
    (Nat.land (hit r (power2 H h) h)
    (Nat.land (hit r (power3 H h) h)
      (runMask shortBits (Nat.sub h 1)))))

lemma short_ok {H h w : ℕ} (a : Trial H h w) (bd : w < 65536)
    (ok : shortCheck H h = true) : False := by
  let t := capMask H h
  let r := min t 65536
  change (Nat.ble (Nat.succ (debit H)) (t^h) &&
    filterMask H h (ones r &&& (hit r (power2 H h) h &&&
      (hit r (power3 H h) h &&& runMask shortBits (h-1))))) = true at ok
  rw [Bool.and_eq_true] at ok
  have hi : w < r := lt_min (a.less (Nat.le_of_ble_eq_true ok.1)) bd
  have l := a.pos
  have hh := a.hh
  apply filterMask_ok a _ ok.2
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true]
  refine ⟨ones_ok hi, hit_ok (by unfold power2; positivity) hi.le a.two,
    hit_ok (by unfold power3; positivity) hi.le a.three, run_ok (by omega) ?_⟩
  intro i lb ub
  rw [← bits_ok,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨ones_ok (by omega),sieve_ok (by decide) (by omega) (by omega) (a.absent i (by omega) ub)⟩

def shortPair (H h : Nat) : Bool :=
  Nat.ble (Nat.succ (debit H)) (power2 H h ^ h) ||
  Nat.ble (Nat.succ (debit H)) (power3 H h ^ h) ||
  if Nat.ble (262144^h) (debit H) then farCase H h else clips H h && shortCheck H h

def phase (H i : Nat) : Nat :=
  Nat.land 31 (Nat.shiftRight 0x84e754d38c41118c6384210856b5000000000000000000000084ea98c48800318c6384210856b50000000000000000000000842ad4c68c40318c6384210856b50000000000000000000000842a98c48800318c6384210856b50000000000000000000000842ad4c60000318c6384210856b50000000000000000000000842a98c00000318c6384210856b50000000000000000000000842154000000318c6384210856b50000000000000000000000842100000000318c6384210856b50000000000000000000000842110000000018c6384210856b50000000000000000000000842100000000018c6384210856b50000000000000000000000842110000000018c6384210856b50000000000000000000000842100000000018c6384210856b50000000000000000000000442108000000018c6384210ad6b50000000000000000000000442100000000018c6384210ad6b508842118c4a8015a8c7084215ad6b5ad6b5ad6b5ad6b5ad6b500442108c420000a8c6384210ad6b5ad6b5ad6b5ad6b5ad6b50002110842a908000c631c210ad6b5ad6b5ad6b5ad6b5ad6b50000108842110800006318e10ad6b5ad6b5ad6b5ad6b5ad6b5000000844210aa42000318c70ad6b5ad6b5ad6b5ad6b5ad6b5000000042210aa42000018c63ad6b5ad6b5ad6b5ad6b5ad6b5000000002108ab5a800000c631d6b5ad6b5ad6b5ad6b5ad6b5000000000108545a8000000631d6b5ad6b5ad6b5ad6b5ad6b500000000000842aa90842000738eb5ad6b5ad6b5ad6b5ad6b5000000000000421510842000038c75ad6b5ad6b5ad6b5ad6b5000000000000021084a42000000c63ad6b5ad6b5ad6b5ad6b50000000000000010842420000000631d6b5ad6b5ad6b5ad6b500000000000000008421510842000318eb5ad6b5ad6b5ad6b500000000000000000421090842000018c75ad6b5ad6b5ad6b500000000000000000021084a42000000c63ad6b5ad6b5ad6b5000000000000000000010842420000000631d6b5ad6b5ad6b50000000000000000000008421094a8a8015a8eb5ad6b5ad6b50000000000000000000000421084a540000a8c75ad6b5ad6b50000000000000000000000021084252a2a0a8c63ad6b5ad6b500000000000000000000000010842129500a8c63ad6b5ad6b5000000000000000000000000008421096a8a8c63ad6b5ad6b500000000000000000000000000042108568a8c63ad6b5ad6b5000000000000000000000000000021086aba9ce3ad6b5ad6b50000000000000000000000000000010852ba9ce3ad6b5ad6b500000000000000000000000000000008529ad6b5ad6b5ad6b500000000000000000000000000000000529ad6b5ad6b5ad6b5 (((H-38)*40+i)*5))

def pick (H h n : Nat) : Bool :=
  match side[n]? with
  | some Z => fits H h Z
  | none =>
    match zones[n-12]? with
    | some Z => fits H h Z
    | none => shortPair H h

def panel (H : Nat) : Bool :=
  trimAll (fun i => pick H (beginAt true H+i) (phase H i)) (size true H)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range38 : trimAll (fun i => panel (38+i)) 5 = true := by decide +kernel
set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range73 : trimAll (fun i => panel (73+i)) 5 = true := by decide +kernel

end KaneBlockReview.Lite
end

/- Source module LiteMap43 -/
section
namespace KaneBlockReview.Lite

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range43 : trimAll (fun i => panel (43+i)) 5 = true := by decide +kernel

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range48 : trimAll (fun i => panel (48+i)) 5 = true := by decide +kernel

end KaneBlockReview.Lite
end

/- Source module LiteMap53 -/
section
namespace KaneBlockReview.Lite

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range53 : trimAll (fun i => panel (53+i)) 5 = true := by decide +kernel

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range58 : trimAll (fun i => panel (58+i)) 5 = true := by decide +kernel

end KaneBlockReview.Lite
end

/- Source module LiteMap63 -/
section
namespace KaneBlockReview.Lite

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range63 : trimAll (fun i => panel (63+i)) 5 = true := by decide +kernel

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 9000 in
lemma range68 : trimAll (fun i => panel (68+i)) 5 = true := by decide +kernel

lemma allPanel (H : ℕ) (lo : 38 ≤ H) (hi : H < 78) : panel H = true := by
  by_cases u38 : H < 43
  · have r := trim_of_all range38 (j:=H-38) (by omega)
    rwa [Nat.add_sub_of_le (show 38 ≤ H by omega)] at r
  by_cases u43 : H < 48
  · have r := trim_of_all range43 (j:=H-43) (by omega)
    rwa [Nat.add_sub_of_le (show 43 ≤ H by omega)] at r
  by_cases u48 : H < 53
  · have r := trim_of_all range48 (j:=H-48) (by omega)
    rwa [Nat.add_sub_of_le (show 48 ≤ H by omega)] at r
  by_cases u53 : H < 58
  · have r := trim_of_all range53 (j:=H-53) (by omega)
    rwa [Nat.add_sub_of_le (show 53 ≤ H by omega)] at r
  by_cases u58 : H < 63
  · have r := trim_of_all range58 (j:=H-58) (by omega)
    rwa [Nat.add_sub_of_le (show 58 ≤ H by omega)] at r
  by_cases u63 : H < 68
  · have r := trim_of_all range63 (j:=H-63) (by omega)
    rwa [Nat.add_sub_of_le (show 63 ≤ H by omega)] at r
  by_cases u68 : H < 73
  · have r := trim_of_all range68 (j:=H-68) (by omega)
    rwa [Nat.add_sub_of_le (show 68 ≤ H by omega)] at r
  have r := trim_of_all range73 (j:=H-73) (by omega)
  rwa [Nat.add_sub_of_le (show 73 ≤ H by omega)] at r

end KaneBlockReview.Lite
end

/- Source module LitePrime -/
section
namespace KaneBlockReview.Lite

def routeCode : Nat := 0x353d2da3129ab234211cd6a15315418618112344412435c32951835323292a1c13513f14b7451a1a314721a312118413a123bad15834214a1929721b71a1342c642344e1513151a6a1c5181ab1acb6482132644b14b2441a6cb1576574771b621626ce53b15418315677a2e324aa4748432311db1129549e26144b15a61b2921191ac516511411777974442b6c2144e35ac13571165b1974756216235194d2117323b4d2131b5ac113a2843b1531b117ac534a123142165a9427951b4735621134ea12131a231153451434b291429be234756de57d3283bbb1cd156c2374c11216a211317126d24731231ded712347481574314a14775bc3a27c3142416745a746ac56c297d21164292ae414377d8a112117612135111ead171312353426a1123b8234a72353123f7bc265342323211811d31b573211438292114117c61a5b186ca421a1a626121181627a64e213129d2a621c7b1149723411126a51446429235476b1b72321a4e65d34f544342111b9c121a6bd47a1513a26b1c531427441446ab1123c184273411241413561123c1d424143142d942111ba1d95b357731513a1b71532342a68112b62378d4b1513ae295713b42615641441a45a617276c5173a4875173b42a1311b4472aa312d651747924711947b14e1a1e1a1b538517a791ac153531a1a142c3124321a62744a131a71c12481315c4b11137ba297211a734729157483211413d4232a9cd4141deac129562347271314c531b11562135942a13513aeca153243d2bb1bb1657116fb1442321641c2348244743ad2a41d77a3115178a371a1537dd21474341ba823c2984727a3cb4211b798421354aba6c4235abc134821b6235b917421e3158ba1384423ac5641118577c6571621b65137274375165481135abd32162435656b292432a414642167b51cab4974142c64723458b111341531bd2b13ab1ebb156519d1d2434bd7157ba13a142323441bb1216e273d513414a1e1141d24324ba1924923e5c431451d41e4414eb9a234535615a77d37f7b4857717b13b4e5462b34742171318b1456216f11279235134276142b414a3cb21135132f4c114314249b1112612c197424732ccdb6511a65c37741b4513231265c44b13d2929235d324c329213b157147a161218131c519751923577353124431c17a14a126a17c513514b3a747151357d3153b4b51323b1c5ba327621d9421a1f911b5132329273a112ca9724131144b513121e923723c21cb1716441a7829a14427434547137cc2b1342351359ab54a3ba147d2443c1216156234243b2432a135744143117247a3147531754777a3b29b23842a431235347147511171312113a1424774b416a44e234414aa1c2167121f341cc4e7a2a147a14117324476bc531711a56d42438423294451c384292623157e95b621731126b5db716b1b243aa424323c56513742773112473bd51323531f7a1426782ad7116745a3156bc24b71143b7744ca41811d4171a5b4713a11232341118c247c113a1513dc42a1c1464216292d3a8c4513f27623472d1138244a1b377b217161bb7424abc431531442321a1b3246747112356a156a74426fd234d2c3519744b42784b32941b54e6a41248c629753274a76451a73232659217743c1742113126171aa283b5b4144135813b15926211144cf1cb1356447421171b1b171324a35b11141653112a11b6a12a31a2326eb1f24731153711531a112137b721321612342c3231153a7f7b2311234535981ed5678294c1ba112a645b71b13c423565a16295716a54bc3243578323114775654b13d1a459a21311db292984147456292b49756472311a5fdd1326e7247492927a111f16511323424aa11b9e23531475311121353c5132cb11356231bbe1115737213cd1159297f23a471421731583a153243a5311acb21614cae21176c41426151374b44811ab1238247347519a513151d431ab17d7a11727114b915731c513126c4741151317c12c84326d21834b181562b1a95621353c171534aa243154713151b3126175117e7c1ab1f7461123421c7bb483f216a26d7bc2323ac21a119b456234e1a723421321d915b1623472a13211474dbc7975431b2612113d1ba1d2a9273571113b42794de1c12165651b79db741182324a74cb478a7713c474d17538235347115131565b81bcce342659247a4732ae14419b21317c1f23475179753112d78321ab444831a24327a3273b4231c42321e13444c745843156711244413dd175b43a112612c657d13562117a14411732894cc23729234565c3213213121a654ba956235113a129121314ca11874741acb457971c23b2bd113711231424813723235951326d217982d111323153172e16577a176e1b513151312b13a453124341583b441514917513ba72178441411b87b3218473b29da4b42321a1317a147156513124ab13d2432432711431c144b729d7423721aac47317235ba132116211375131baa2e1c43cb1ab117b12b65da94412357ea37243213b1213c213b17a246a45432a951ba4357413211915165623247e3421323d51141131b477a1c14d51321315b47137b721e612143538117ebbbd4295473178243535b1b381a7a2972a647fb2a7c6b1243a5a31a23213a12ea731171532b7cc32af37c1aa14a121147a143cc1b23b18ca1a11231c7142435132138c4a23c54737234715118942474611751626514b38b45b731bb153114142672b71135b183519842c642d6c2743723b513a15324b6112a1923127b7a645135192a642f1176532b7ba1ba7a3246211342431a1513f74531a21b948aac2113123b4211abb14b657b73511779284321351132b3123b15832315164741b592bb161217131234a11517a413247b16712431a1211743b5a1ab491a4129e42656246415f19412a374d774243153292353511353153be421b951432323c543d4273b44aa1421b314145aa3289715317e234b5134153c57929d51c942464118232a1131414b51321a113bb715a6a2448323517a1d7a1449511e62743247ba73723b12d6a273a121747e7956e112312794517113aae56231121784b14461a126d7d5a43531445a32a79b53153127a623b126b12615c312a13543c415b73751651326cc24a641474265311753286124765ab918114117472923265caa1c873216571351953b23cd474298a1531e1243531824c3123c121651831db414424b111b92713213a1112345b171ba624b171176216175c345c3217b116532195174341b4235413742a841342c31537723a8474b41574891262417ad179f273a4a151191b1a56b4424744132113a14421d4c11a35c135141db43e23c21b44311ba51f41654f31d2b31b723a53ad174b42477312327483172a62ba9c211413181592311b5491a4234a1ad513a232d9513ad47aab423426e414b23d4241b73db53123564b751d46a1d2bca471a444132a982357642b132413715a31c56aba14b23a42131b2345318241a8731c2476ac5d9115447414326241945483447b41bc77411273213ec5bc4fc43b2bba4681c57131594741b423123b82131262734cb45b3247732a131724135b32f11ac13234568bd2135b162b3172321e134b23d53147ab1231214f41473531b217413759ab5431243b8421132672371153a54a1312119284b4134751ab792414413d51323d532b165624b1a372a13231291b2359a4247974514d35621d4471113753721147a147357372c7b131b23b42924a13231ba8b7451924311562162732443234112116ba142413121481371c2147311424b19244644b23427119b4277b437a1da246bd721149741a5435141113a234c576c12312ef654741831237574146151191c2b746ae234a261b12353117c54146534c7121113d1a4295b344f2327167453153174b7b4295674742131b5191a7234751c173151a132c13185116a534472a1a6537532b1ca1315132312375641447b2471314fa4fbe7513ba115137281b17351614234111243244413531d87b1231541374a81182341c2113234513513231a118274411134dac5d3429142b11356411a54743151e3516147472614291ccd23a5cbc461231578a1135353756564c564bec729244317531a77583211323a1541e9bd2351353b2131b1576112353415179747421a47437c12132732357443c23516a474a1a2741c315b3727ad1321354795189415c315311e56126561a5347c4a2b31123b47774e1b123154497241a7d111321315132612a431bb5132312148131217e7315432ac1314418b154d14974c1241972614284473562351117432bbc8144329d724147624732342a192f4134be4111b262314ab15314112113543513b8c53153423b53273c171711a121113fe2956583471519231237517311445923513c543244923232348153bb1b7417421623cadba1a81159eb421314112192975c1b14654761a56423543142d92ca41945b4711b974232651a132431a74b51713129aa234c1a5923724413b44b27434112329d82b713123546218147471a34216d23211321a95315732a3a1aba41a51323ea54419a246b47478429517441acb3471141156a171a29b117c114844213d26a47a271621c7a111767276123546532b195b711834b51c43b151114c13123115132a195a621311e4531231c74b21141353412d7ac135612311a1742131e4a742372345171141a6121b117659297b453a1a12413f232953171214326231b574779297d5b147a3b1423213a4717115672b432ba176261a426a42353b2929b41ae11a4b535921cba13b23124711c71132b618121c74317c565c3e14211341b172492476b442be16234411231475131c4757113144213513511a173f1742315a41347a2b4b3b126517b117414d6297a246d812615481813112a1c13a1a121b641b441b531453e235171318b1121312473156247431211a1831a4b243211374562d3a21651326424d6c14453a751aa476211675117654318b44b2a3241861a1415779573753a595614156a417c21479514111dd3aa2718414467564297513112615384141b42311a21fd642d35c97216b71142491a2615b491de1121a165c32a1131bb4232135174713d51329dd211ad71e32461274746ae23cc53745672a13213246231511323b511372351b32ad18b13123421134144d1519723a7e441ba112324743111b71c472131427432a6d217431211d91535114117c6543211e446423a281317c21951323112b4a134453bb53d71121356561b2385e923246511b651371727d9292446754b312432135926216247323294244a31151e35b37756126a7a14b741123bcb456d2744113148a23b1421374241321141317b2465b34231441127431c51629817156a11121176124713aa1a2b4d64e4248a647211374b26126126231a11ba17b2ac4741119d711237423751b6123a77475e911a5e71135b143151162a32a71315b441924b74792a131715984123423b1c5714a6ea1511134232971141bf211924747942323759156e11a153534532d64c1729721719a592b16514311141a7429c12d64726153129411b543aa516211134bca723bb12324b837f56211e31123423b1513ed171c4232135b164d7147117b15975131234232357111477c135ac74148443124e43d23267292477162b174a4326c42a312a1353821312171c1a1446e1283249b2a1a3ba112ad7384744c41153b51b474d1a4a6213c592446d4ca474211a3c823711441a21443471a15647a2464519235c347517db4b9a11472312b9a1123a2432321192b38127d6519e15432a9232329a54744647a1511624323112113217d14956772165377a1b7151e657e975b11314424743185135311274419241162483ac11712d35a462132117437f72b972447a6d1547131121711317a241974aab5135d141162da3b516d781126544b1621353417a1474211414b3a211315183c1231a11231232a623448d2a143111244113121186121329123532aa114147181a16231561b5131576d21e43adb2d351342a3185111329513d246442326ac82413dbd4ba56531bd5321b6a51342312474731b1246249117826531a15bd923535974535113b538112342794517d174865b113b514741a135419147a1a41751181b1644e1574b464112162d351354492131278311f23dc51443b472441aa47131517c191421c37421a1e41321351626121314784b56a2382ba34c247471197a219bdf15a4a3543856531424b9b729e56423442411e43264265926a4a147e12131241348a2912162353154731a234d53d7123774b44544c61513f235144a6297412b61297a14574b317c21135176fa15134274aa3ab414142c6211353b29295b1a4734261247a14911b516a211191c5a1181a64ea24642654d615d41167441a77b58927b623d12924411748116b29b292951413481a1ab591a1a175b1c76516126129217612143216213124381243265c4d311121315312494a4a1a21132b7813b2912135b315b3c594758131c2612119144115623111b718154b141d972aca64532d831115b315eb13159213b592a37a12443153723a7247923471c2113411a112b6c21321c6a54374711d1a232315318234145b19bf211e327cc4113232342e9bd2b41a311142413114426b4213723517132431711414297174243e144b414424738472a77183b246441a72132323589156248a74417c31d721a31b2315327162113d241348b126126b53243b2321b17c143232135924356532b19b51411312131427479ab2315314d23213774241a31153c153142321774489231153121af31a51171a44d31a12315a465743213a147a1a15746151132489531a142d116235117653423721134c424324321b71162473a2e9a72767241c813a723db41123417424711a1a1321651323a238541323b4474d71d23a4b26429756d56423e1c247ac446a4531124bb911241a731154767b145caa624321118473a7423e4b2176516c2131244b951e13ca1241413513126114286a4532bb4315713cc2132113292f3561414f2341112135189232348414415342841137151443417429d1a24611213c47a219216218972432f192474443283a714211321653123b5ea3151413114271813a23a2741117357434295a73e511312471a11414e1144658161234231742654132fe13123dba5f3472a6a453174531151321cd431567579232491b4d273bc2311ad21173511374c2671578434237a2a317573ea1154d113147ac41123bd211651924cc3b592312642df7321a1b1326265651923a2a32315419b11b27984234142bb1c71a34445b3bf71231d751118a413441441262161211a314bbc1c75da3a2ac71a3a4a531d23182b32b432621356421623b53c45c32345a13c23115173d23471531241321179424732a4135671126bca7747474414273115143456b121732a198234751b13141154b73441172a1432911543e54b143274353121312617a11715329d213c7279b5a47354a1743a561b5d92a13472942441a146124c911156711217483154315132b97171531c544311c211324a135312342a43be75132434bb29871a54a43216411549112b31451716535441617a1d47472113a51312c3518113121312432114741a14326c753d5353142434241cb6429b244c4f312119414474597b423de172324a315cb35132a14924465711191b1a1a117127b341a28131531531717117c5612b1311aa127816b474741c27d143244134261243b2621623284323ba142953216b1d27311531472479424c628356211e117624c91ba14213742134b41c214411132492744c65b1353151a1a35314513244921b1b14d1a13b75147137781a17723a14e511a311427a131211c323154351717da11357131141123bf123c21941564baa127342747612315492975c941211d1356b11249ee421814341115ce13c2131751446a11129231a1723535a741c323112192312d14642b621113aa1151321b14734b42c117cb1342ba132a6b54a67156a2b91124792611745137112162d3a141453151413121491
set_option maxHeartbeats 9200000 in
set_option maxRecDepth 8000 in
lemma reach : 1349533 ≤ hike 14 155807 routeCode := by decide +kernel

end KaneBlockReview.Lite
end

/- Source module LitePairs -/
section
namespace KaneBlockReview.Lite

def pairCode1 : Nat := 0x90101090707090103030717091f0d05071f05070105350b03070709071d152b190b0d070b0301091119031313032b13050d19091d0703011f111f0d110909050505030737052313210903112b010b27130b0b070901211b070509010905070715010103011f05130703010d052107031707032d1f2f17072d010109050b0b070d09190529070903130103070f1513250307090901131d01030907050301031b05290301030f250b0b0f010301070901010301190501010b070711030703010105270723173b03030903050509010d0907131103030b07191d0d0d05010105010d05010103090905051109010d0301050b0f0f1b050d0b03010f052b150103030711051b25051d0103070903190705090909130b0907030307010f1903050b0111030705050b0903011501051d0101090d050901010f050d03131b030000
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9500 in
lemma touch1 : trimAll (fun j => packedPair 82 16384 pairCode1 (j+1)) (2600000/16384) = true :=
  by decide +kernel
lemma peak1 : rich (82,14,2600000) := by
  refine ⟨by decide,?_⟩
  intro w lo hi md ab
  exact packed_ok lo hi md ab touch1

def pairCode3 : Nat := 0x150709030707050d0f031d0105190909070709010f0507071509030923010907030501131b0d01050507030701150d050b01032923052109030301131d070f0f010b0f072d051307050109031f0d0f19030b110503131b110b0d030107031307030d19090513090301111907090f090507191503030f05010301030b010d030f1903010b0501030b110505091909050111030303070d0501090307070503012d01011b0103171917090309091105111b01112301030703030d110b07190305110301030b050505010115130b0b031517070d17090f111d010309070f0d052103030901070f0301050511090701170b01090f07030b010b1b011d010503070d03070d0f031f0907010b070303011d03071905010b0f07390517010f071f1b01050b090309050d0913011b07010519030f0d07050d2d030501030d01090117090d150925070913070f01010f190905070d0303090919290f0103030107051f0305070515010f09130d0301030507130f071b270d111d07130b0105110109090d01090901030705030903030b010b0339030107030101090705230103050511030103170523030907051f071103010b2319031507110505090327090d0b030907030501170707030b2f050707050113110107030b0505031f150d0103030d0301010313090507010309090b050b090309110517110d030f073717010109010509190f11010b0307070b05050903031b07070f15010519010b01030311010f01031b1111111307030d011119011505190f090d0b13050b151911050105151303070b1509010305050f01030901050509090917011b0315090701090703170101030701030511090f010307191d0103050d0115030d09070b17090711070b0b030103010b031b030305050f13010913070313070505050b0109032b0b050913050b1f1b010703010d0509130b0d050315031701010b0103050d07030709050d01051b010301051101011d130509010121010505090f0b011305030705170103030d0901111509030b05050907010f010d0501030501170b0301050101030d0d091105050313090d0103010111050d0307070b0b070503090305050f01010b01070509010907070b0103090501031307030707150d0f030501031b010b1105050303110d0103010109010509071b0301010509010301070903031105071101090907011b0103030705050907030000
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9500 in
lemma touch3 : trimAll (fun j => packedPair 66 1024 pairCode3 (j+1)) (448451/1024) = true :=
  by decide +kernel
lemma peak3 : rich (66,10,448451) := by
  refine ⟨by decide,?_⟩
  intro w lo hi md ab
  exact packed_ok lo hi md ab touch3

def pairCode6 : Nat := 0xb03010301170509090507070b030f03170b1101211b1107050d15051d2509311b030729030909032f1f0f07071505130f01071707050501010907010303030905011519130f0d070b0301050d19171903290b170901010b050b0309010f0b0b17131311010b0b03010b2b05110d070b051d090109052f01090d03030b0117090311170b03091b0505071b073d110b050501030b070703130709050503130d051d17110d010905050f07010305050f090f0f1d05150107030701050f070b290b03191305010717010d090d071501031107051d0d010301190507070f0b11231331031f05170313030d050909032d0d0d0b0d0103011f1707030329011b07190335050507095d05171101010f071f0b131903013105130d2101011503011d0111030f01091f0509010d05110d0b070f091f0d05250703010711090709010b050d0709070d0f010305070b17150103191705090305010d03030905230711070d1701050f1301330d010303150901173b130d0b010705210f090b07350d0d03051105152127070703030f0507050b011b03012f030307031301110101030b171109030511070b0901050b190f070905131f1507073f1707110f0111110705130d0505010903010f010d0f07090b0d07052d07030101032d030b01050b130f0f0707391b010f110b2107032f1307110d010f0d01030f1f2f05050b09010b050b2703031d0b1723090d0f01070b030f03231d0507070b17071b030f0b0d01031b010513010b1f070b1713050301330b0b03010111070d2d01010b0d0b1d070703071d1513250f0107111b0103131d05030127111315010109070d15030f0f31050901030b010105030905010703150d03191105271309050b09011523010503010f0f0b2f2903070f0111170d01030d0715030d0505050b070d1b070d050109030b111709071d130b030301090125090f0123230717010d0901130909030b0b0d03070105010b05071f090705150103051725030d1b1d19050307070f0d0103091f030101030d150b01070f131f110501110701051f1d29070d110b010b0901330105090715030d0d090f0f1b050517150323011709010903110b0519010513011d03033b0b0d0b090309050d210107110701211b031113010f031b050b0117031b030b0d05010327071f1715072129172325090b0717030709031d010f0f0109010d0f3f1f052301170d0d17050b2101092911010b130f1505050501010b0105151509110d0103090111050d0f0703170b071703190313250f0f01151f2b0503030505010301011b05050b19250f0b0d0b031b0b01050307070307111b0d09091101030701211f0b050f390301110f0d1b0f0b05110109090b13091301092b3d0b03030505011d0f09171307051b190b19070f03010b011305090115050b0b15010f0101091f070b110d030713150b051707090907071d01090b13010b250105190b050f2d23110d150913630b0b030f0715011d2f030309191f0303030507010301070b0d2f1707012105111b07072f011309090f11070509090709011909070d03010d0f0301091d010521090305070515011d050b0301030513170307091707010519010b2323030707030105232d0305070d090d031b05050507070f111f0f030105050503190903230d0b03030f052317030741052915011b051301170d01050501210d250305050b011f0b110703210d09190503010303070b0f091309011303031b17011d05090105050715070f030b010501030f0707050307054701111901110717090d0915072b030d0d03010d0f130311250b15070f0b01010501032f0b0509010f0917070b0101031105091907050b010b0f01030111030715110b050509031113050b070717010b0b130d0f0107030f01030d0b050d0709010d0b0103092307170115030501170109051111030f130b01070901091d0713091f030907170b0d0705052303070d171f011707250923010901030b010d0f0d130f11050b09010919010301030317010b031309050711010103110705090105050109030d0f01190f070305070703030f050b111103030b0119050d030f130d1501030f010115013f110d130f1309050b050f07031b3505050101050d07030903030119151f090517010307010905010f0d07030705230f010b17010b09011701291507070311070f0d07171d0105030309070d110101110707090901053b19290f0d0b010d2f0901050119112501111f05050d0109110511031909010109070303070705070f0b051d1b030103010515090105070d0301070307011d01030b1d010b0307050d2303031b090107050903110d010901071b0101150709171307030719050d0505031509010d0921030f170109010105072b0527030507130f03070f1d01050d13171f0711030d0f0707170307031305051307230b010307091701010301030b07071d03031b2f0b27030709010b09091305173b0521071d0113030d03170d0d0b03010b0d011701070919050f0709050d0d030307090113110301110b05090d010911053b070d0f2901090103031d07030d0903050517250303010d1b01090517070b01250f23010301070f07072321070305050f01090301250f0101411301150d01110b0b05070305010b210f0715011f0901150317050b03090b07110301191d050b1d01030513070b03010b0b0523030d09070533030f0f1905030d1503250d05090305010d0f1b19050b310907091707130909091d05011525010901130501190f01012909190305070f1f0309050511030909050b1513150513010b0107114f112d0f01090b050903130901110503030b070103030d030b010307090f2917030d07050d0105010d0b01171b01012307190921011b070d0f1b0d0f0d290f0719030b05030113210d0d050d0f2707011d0d0d03010103071329010b050701151d130901010305050509030b0d0709150d0511010509090307070507010f0101111f0109050d09090105070b11010d090101051f03050101030709032301030f010305070909150505011b0301050117050109050d2b17090103131903030d03051709130d0905010307030905050f250d050b010b030715130b17030115010d050103111701090719030701030109030101030707150d010507090305131b01330f05110913070301010501130b010b0309152117011107090b01171501092f07070b01070f111721072b0b010d170309050111050d0315071709090309071103030103010109190f031f010b0d0f0b0511030307170105050f0d050d010b010f031d05031f130301010b0301050b01090107090507050101050d11030903050505030109150d1f0b03010f050505070d03070d090103050707150d01210701150703290b170507010b01231b1f07030105470d0309050b0b091517071309130d2f070d110f090305012101032101190b0f0f1b050d11090d2101010b09030b0d0d050913030505170303030d2b110d0f1b07070b570d0319010509070b1d11210927050d01090d0d11011309091309050d0b150d03110b0501030511071507070f13010301031701050b0301090d190b030111050b050919151d11171301270b01031b13030507092b09051305030d010f0505151f07030b2b0f031903170505030909192323010309191f03010303052b050719030b01110d13050111052d091b01490b03030f070111071f1d010d150121030b010f0f012919070907091d1f050f1f011b070709030d2107050309030307070b21130b0b050303091d05070501010907011d09010311010501071507110303070f0b07030107030705090d09050517111f1f2f0701050119150711051b070b013d030101210517110909050719090301110105030713050d070f0d25050b111707011511130501030b11050303073f073d150709030707050d0f031d0105190909070709010f0507071509030923010907030501131b0d01050507030701150d050b01032923052109030301131d070f0f010b0f072d051307050109031f0d0f19030b110503131b110b0d030107031307030d19090513090301111907090f090507191503030f05010301030b010d030f1903010b0501030b110505091909050111030303070d0501090307070503012d01011b0103171917090309091105111b01112301030703030d110b07190305110301030b050505010115130b0b031517070d17090f111d010309070f0d052103030901070f0301050511090701170b01090f07030b010b1b011d010503070d03070d0f031f0907010b070303011d03071905010b0f07390517010f071f1b01050b090309050d0913011b07010519030f0d07050d2d030501030d01090117090d150925070913070f01010f190905070d0303090919290f0103030107051f0305070515010f09130d0301030507130f071b270d111d07130b0105110109090d01090901030705030903030b010b0339030107030101090705230103050511030103170523030907051f071103010b2319031507110505090327090d0b030907030501170707030b2f050707050113110107030b0505031f150d0103030d0301010313090507010309090b050b090309110517110d030f073717010109010509190f11010b0307070b05050903031b07070f15010519010b01030311010f01031b1111111307030d011119011505190f090d0b13050b151911050105151303070b1509010305050f01030901050509090917011b0315090701090703170101030701030511090f010307191d0103050d0115030d09070b17090711070b0b030103010b031b030305050f13010913070313070505050b0109032b0b050913050b1f1b010703010d0509130b0d050315031701010b0103050d07030709050d01051b010301051101011d130509010121010505090f0b011305030705170103030d0901111509030b05050907010f010d0501030501170b0301050101030d0d091105050313090d0103010111050d0307070b0b070503090305050f01010b01070509010907070b0103090501031307030707150d0f030501031b010b1105050303110d0103010109010509071b0301010509010301070903031105071101090907011b0103030705050907030000
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9500 in
lemma touch6 : trimAll (fun j => packedPair 118 1024 pairCode6 (j+1)) (1895359/1024) = true :=
  by decide +kernel
lemma peak6 : rich (118,10,1895359) := by
  refine ⟨by decide,?_⟩
  intro w lo hi md ab
  exact packed_ok lo hi md ab touch6

end KaneBlockReview.Lite
end

/- Source module LiteJoin -/
section
namespace KaneBlockReview.Lite

lemma routeBlocks {H h w : ℕ} (a : Trial H h w) {Z : Zone}
    (clear : rich Z) (ok : fits H h Z = true) : False := by
  unfold fits at ok
  obtain ⟨l,e,u⟩ := of_decide_eq_true ok
  obtain ⟨pos,cert⟩ := clear
  have hi : w ≤ Z.2.2 := Nat.lt_succ_iff.mp (a.less u)
  have dv : 2^Z.2.1 ∣ power2 H h := pow_dvd_pow 2 e
  have m : w%(2^Z.2.1) < h := by
    rw [← Nat.mod_mod_of_dvd w dv]
    exact (Nat.mod_le ..).trans_lt a.two
  obtain ⟨n,pn,begin0,en,mn⟩ := narrow a.pos pos l m
  exact cert n pn (en.trans hi) mn
    (fun i b t => a.absent i (begin0.trans_lt b) (t.trans en))

lemma upper_alt (grid : trimAll (fun i => upperRow (78+i)) 178 = true)
    (bands : ∀ Z ∈ zones, rich Z)
    {H h w : ℕ} (lo : 78 ≤ H) (up : H < 256) (near : H-24 ≤ h) (a : Trial H h w) :
    False := by
  have row : upperRow H = true := by
    have r := trim_of_all grid (j:=H-78) (by omega)
    rwa [Nat.add_sub_of_le lo] at r
  have cell : upperPair H h = true := by
    have lim := a.gap
    have t := trim_of_all row (j:=h-(H-24)) (by omega)
    rwa [Nat.add_sub_of_le near] at t
  unfold upperPair at cell
  rcases Bool.or_eq_true_iff.mp cell with ex | rest
  · exact (Nat.not_lt_of_ge (a.small a.two)) (Nat.le_of_ble_eq_true ex)
  obtain ⟨z,hz,zfit⟩ := List.any_eq_true.mp rest
  exact routeBlocks a (bands z hz) zfit

lemma board_alt (bands : ∀ z ∈ zones, rich z) {H h w : ℕ} (g : panel H = true)
    (l : beginAt true H ≤ h) (u : h < beginAt true H + size true H)
    (a : Trial H h w) : False := by
  have t := trim_of_all g (j:=h-beginAt true H) (by omega)
  rw [Nat.add_sub_of_le l,pick] at t
  split at t
  next z hz => exact zoneBlocks a (safe_side z (List.mem_of_getElem? hz)) t
  split at t
  next z hz => exact routeBlocks a (bands z (List.mem_of_getElem? hz)) t
  have base0 := t
  rw [shortPair,Bool.or_eq_true,Bool.or_eq_true] at base0
  rcases base0 with (x|y)|r
  · exact (a.small a.two).not_gt (Nat.le_of_ble_eq_true x)
  · exact (a.small a.three).not_gt (Nat.le_of_ble_eq_true y)
  split at r
  · exact far_ok a r
  rw [Bool.and_eq_true] at r
  exact short_ok a (clips_ok a r.1) r.2

lemma hold_alt (bands : ∀ z ∈ zones, rich z) : RangeSolved true 24 256 := by
  intro H lo hi z y h hz lim sep hh _ _ l u eq
  have t := makeTrial hz lim sep hi
    (by simp only [beginAt, if_true] at l; split at l <;> omega)
    (by simp only [size, if_true] at u; omega) eq
  by_cases tiny : H < 28
  · have e := trim_of_all lower0 (j:=H-24) (by omega)
    rw [Nat.add_sub_of_le lo] at e
    exact False.elim (low_ok e l u t)
  by_cases short : H < 38
  · exact False.elim (low_ok (lower1 H (by omega) short) l u t)
  by_cases mid : H < 78
  · exact False.elim (board_alt bands (allPanel H (by omega) mid) l u t)
  exact False.elim (upper_alt wideProof bands (by omega) hi
    (by simp only [beginAt, if_true] at l; split at l <;> omega) t)

lemma zone_clear : ∀ z ∈ zones, rich z := by
  intro z hz
  simp only [zones,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact route_ok reach
  · exact peak1
  · exact safe_rich ⟨by decide,395,by decide,band2⟩
  · exact peak3
  · exact safe_rich ⟨by decide,992,by decide,band4⟩
  · exact safe_rich ⟨by decide,452,by decide,band5⟩
  · exact peak6
  · exact safe_rich ⟨by decide,432,by decide,band7⟩
  · exact safe_rich ⟨by decide,462,by decide,band8⟩

end KaneBlockReview.Lite

namespace KaneBlockReview

theorem highDone : RangeSolved true 24 256 :=
  Lite.hold_alt Lite.zone_clear

end KaneBlockReview
end

/- Source module LiteCRT -/
section
namespace KaneBlockReview.Lite

def floorPower (p A b : ℕ) : ℕ :=
  p^((∑ i ∈ Finset.Ico 1 8, A / p^i) - (∑ i ∈ Finset.Ico 1 8, (b-1) / p^i))

lemma order_lower {p A b c H w h : ℕ} (prime : p.Prime)
    (ph : 0 < h) (hw : h ≤ w) (lo : A ≤ H) (up : H < 256)
    (hb : h ≤ b) (bb : b < 256) (eq : c.descFactorial H = w.descFactorial h) :
    w % floorPower p A b < h := by
  have c0 := factorResidue prime ph hw eq
  have orders (n : ℕ) (hn : n < 256) : n.factorial.factorization p =
      ∑ i ∈ Finset.Ico 1 8, n / p^i := by
    apply Nat.factorization_factorial prime
    exact Nat.log_lt_of_lt_pow' (by decide)
      (hn.trans_le (show 256 ≤ p^8 from Nat.pow_le_pow_left prime.two_le 8))
  have lift {r s : ℕ} (hs : r ≤ s) :
      r.factorial.factorization p ≤ s.factorial.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_factorial hs)
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have dv : floorPower p A b ∣ p^(H.factorial.factorization p-(h-1).factorial.factorization p) := by
    unfold floorPower
    rw [← orders A (by omega),← orders (b-1) (by omega)]
    apply pow_dvd_pow
    have v := lift lo
    have vv := lift (show h-1 ≤ b-1 by omega)
    omega
  rw [← Nat.mod_mod_of_dvd w dv]
  exact (Nat.mod_le ..).trans_lt c0

def allOffsets (d a : Nat) (P : Nat → Bool) : Bool :=
  if a = 0 then P 0 else trimAll (fun j => P (Nat.mul a j)) (Nat.succ (Nat.mul 2 d))

lemma allOffsets_ok {d a i : ℕ} {P : ℕ → Bool}
    (ok : allOffsets d a P = true) (hi : i ≤ 2*d) :
    P (a*i) = true := by
  unfold allOffsets at ok
  split at ok
  next e => rwa [e,zero_mul]
  exact trim_of_all ok (by omega : i < 2*d+1)

def avoid (d M A B C L : Nat) : Bool :=
  let k := Nat.mul (Nat.add (Nat.add A B) C) (Nat.sub M d)
  allOffsets d A fun x => allOffsets d B fun y => allOffsets d C fun z =>
    let j := Nat.mod (Nat.add (Nat.add (Nat.add k x) y) z) M
    Nat.beq j 0 || Nat.ble L j

lemma residue (w d i M r a : ℕ) (h : M ∣ a*r) (hi : i ≤ d) (hd : d ≤ M) :
    a * (M-d) + a * (w%r+d-i) + a*i ≡ a*w [MOD M] := by
  have v := Nat.ModEq.of_dvd h ((Nat.mod_modEq w r).mul_left' a)
  rw [← mul_add,← mul_add,show M-d+(w%r+d-i)+i=M+w%r by omega,mul_add]
  have off : a*M ≡ 0 [MOD M] := (dvd_mul_left _ _).modEq_zero_nat
  simpa only [zero_add] using off.add v

lemma avoid_ok {d M A B C L q w r s t : ℕ}
    (hd : d ≤ M) (req : L ≤ M)
    (ha : M ∣ A*r) (hb : M ∣ B*s) (hc : M ∣ C*t)
    (inv : (A+B+C)*q ≡ 1 [MOD M])
    (gt : d < w)
    (hq : w%q ≤ d) (hr : w%r ≤ d) (hs : w%s ≤ d) (ht : w%t ≤ d)
    (ok : avoid d M A B C L = true) :
    L*q ≤ w := by
  let i := w%q
  let k := w/q
  have ki : k*q+i=w := Nat.div_add_mod' w q
  have pk : 0 < k := by
    by_contra fail
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fail),zero_mul,zero_add] at ki
    exact gt.not_ge (ki ▸ (show i ≤ d from hq))
  let n := (A+B+C)*(M-d)+A*(w%r+d-i)+B*(w%s+d-i)+C*(w%t+d-i)
  have kn : n ≡ k [MOD M] := by
    have e := ((residue w d i M r A ha hq hd).add
      (residue w d i M s B hb hq hd)).add (residue w d i M t C hc hq hd)
    apply Nat.ModEq.add_right_cancel' ((A+B+C)*i)
    calc
      _ = (A*(M-d)+A*(w%r+d-i)+A*i)+(B*(M-d)+B*(w%s+d-i)+B*i)+
          (C*(M-d)+C*(w%t+d-i)+C*i) := by unfold n; ring
      _ ≡ A*w+B*w+C*w [MOD M] := e
      _ = (A+B+C)*q*k+(A+B+C)*i := by
        rw [← ki]; ring
      _ ≡ k+(A+B+C)*i [MOD M] := by
        simpa only [one_mul] using (inv.mul_right k).add_right ((A+B+C)*i)
  dsimp only [avoid] at ok
  have hr' := allOffsets_ok (d:=d) (a:=A) (i:=w%r+d-i) ok (by omega)
  have hs' := allOffsets_ok (d:=d) (a:=B) (i:=w%s+d-i) hr' (by omega)
  have h0 := allOffsets_ok (d:=d) (a:=C) (i:=w%t+d-i) hs' (by omega)
  change (Nat.beq (n % M) 0 || Nat.ble L (n % M)) = true at h0
  change n % M = k % M at kn
  rw [kn,Bool.or_eq_true] at h0
  have bound : L ≤ k := by
    by_cases big : M ≤ k
    · exact req.trans big
    rw [Nat.mod_eq_of_lt (lt_of_not_ge big)] at h0
    rcases h0 with h0|h0
    · exact False.elim (pk.ne' (Nat.eq_of_beq_eq_true h0))
    exact Nat.le_of_ble_eq_true h0
  exact (Nat.mul_le_mul_right q bound).trans (Nat.div_mul_le_self _ _)

end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

abbrev Card := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def certificate (m b : ℕ) (full : Bool) (z : Card) : Bool :=
  let x := z.1
  let q := floorPower 2 x b
  let r := floorPower 3 x b
  let s := floorPower 5 x b
  let t := if full then floorPower 7 x b else 1
  let M := r*s*t
  let A := z.2.2.1*s*t
  let B := z.2.2.2.1*r*t
  let C := z.2.2.2.2.1*r*s
  let L := z.2.2.2.2.2
  decide (b-1 ≤ M ∧ L ≤ M ∧ ((A+B+C)*q) % M = 1 % M ∧ debit z.2.1 < (L*q)^m)
    && avoid (b-1) M A B C L

lemma debit_mono {H U : ℕ} (le : H ≤ U) : debit H ≤ debit U := by
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by unfold cap; omega : 0 < cap U+2*U) le)
  apply Nat.pow_le_pow_left
  unfold cap
  have : H^3/24 ≤ U^3/24 := Nat.div_le_div_right (Nat.pow_le_pow_left le 3)
  omega

lemma certificate_ok {H h c w m b : ℕ} {full : Bool} {z : Card}
    (hh : 0 < h) (bw : b < w) (pos : h < w) (ub : H < 256) (bb : b < 256)
    (mh : m ≤ h) (hb : h ≤ b)
    (lo : z.1 ≤ H) (hi : H ≤ z.2.1)
    (eq : c.descFactorial H = w.descFactorial h) (cap0 : w^h ≤ debit H)
    (ok : certificate m b full z = true) : False := by
  let q := floorPower 2 z.1 b
  let r := floorPower 3 z.1 b
  let s := floorPower 5 z.1 b
  let t := if full then floorPower 7 z.1 b else 1
  let M := r*s*t
  let A := z.2.2.1*s*t
  let B := z.2.2.2.1*r*t
  let C := z.2.2.2.2.1*r*s
  let L := z.2.2.2.2.2
  change (decide (b-1 ≤ M ∧ L ≤ M ∧ ((A+B+C)*q)%M = 1%M ∧ debit z.2.1 < (L*q)^m)
    && avoid (b-1) M A B C L) = true at ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hd,req,inv,strict⟩,good⟩ := ok
  have ha : M ∣ A*r := ⟨z.2.2.1,by unfold M A; ring⟩
  have hv : M ∣ B*s := ⟨z.2.2.2.1,by unfold M B; ring⟩
  have hc : M ∣ C*t := ⟨z.2.2.2.2.1,by unfold M C; ring⟩
  have md {p : ℕ} (pp : p.Prime) : w%floorPower p z.1 b ≤ b-1 := by
    have := order_lower pp hh pos.le lo ub hb bb eq
    omega
  have qt : w%q ≤ b-1 := md Nat.prime_two
  have rt : w%r ≤ b-1 := md Nat.prime_three
  have st : w%s ≤ b-1 := md (show Nat.Prime 5 by decide)
  have tt : w%t ≤ b-1 := by
    unfold t
    split
    · exact md (show Nat.Prime 7 by decide)
    rw [Nat.mod_one]
    exact Nat.zero_le _
  have gt : b-1 < w := by omega
  have lower := avoid_ok hd req ha hv hc inv gt qt rt st tt good
  exact strict.not_ge (((Nat.pow_le_pow_left lower m).trans
    (Nat.pow_le_pow_right (by omega : 0 < w) mh)).trans (cap0.trans (debit_mono hi)))

end KaneBlockReview.Lite


namespace KaneBlockReview.Lite

def Chain (m b : ℕ) (full : Bool) : ℕ → List Card → Bool
  | i, [] => Nat.ble 256 i
  | i, z::zs => Nat.ble z.1 i && certificate m b full z && Chain m b full (z.2.1+1) zs

lemma Chain.blocks {H h c w m b i : ℕ} {full : Bool} {zs : List Card}
    (hh : 0 < h) (bw : b < w) (pos : h < w) (ub : H < 256) (bb : b < 256)
    (mh : m ≤ h) (hb : h ≤ b) (lb : i ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) (cap0 : w^h ≤ debit H)
    (ok : Chain m b full i zs = true) : False := by
  induction zs generalizing i with
  | nil =>
    have stop := Nat.le_of_ble_eq_true (show Nat.ble 256 i = true from ok)
    omega
  | cons z zz ih =>
    rw [Chain,Bool.and_eq_true,Bool.and_eq_true] at ok
    have left := Nat.le_of_ble_eq_true ok.1.1
    by_cases up : H ≤ z.2.1
    · exact certificate_ok hh bw pos ub bb mh hb (left.trans lb) up eq cap0 ok.1.2
    exact ih (by omega) ok.2

end KaneBlockReview.Lite
end

/- Source module LiteCards -/
section
namespace KaneBlockReview.Lite

def pieces21 : List Card := [
  (60,62,1545282769,4683804,0,26357743460915),
  (63,64,26923524392,6770628,0,239610511514837),
  (65,69,14990139328,43440752,0,1886629244758270),
  (70,74,19016012507,173912783,0,78544394357935474),
  (75,81,4273912500830,434995494,0,47516495923183546313),
  (82,91,477020206668289,7303857143,0,59506707524169359197107),
  (92,101,60204518435797706,298662862169,0,166838831611985686080122199),
  (102,112,24154230594985770997,74948975675217,0,446730997109995331514828468581),
  (113,123,287083557953648419472,1274944537150028,0,1106259044116260099028390588697769),
  (124,135,1624836917353769725667870,23199403761515229,0,31846606114072445409579541411507017992),
  (136,151,306318520876454401026516497,91768345614425761794,0,35710683773735639394522906376368026318644635),
  (152,169,3349916924478945567965965658248,86971144280873125210902,0,284890913088667063686237812628171133801789494680972),
  (170,187,11869501225176181187057534360439131,36442509028959874919611434,0,5428861648558331091302221626095561657723324847240374690351),
  (188,205,50293921326238256535530956458612664951,2285189352730715236641956452,0,28589588653781392429694238049231991128771143415585000345981752896),
  (206,224,24522260217489889412923986500929651676484788,42531368611234330409732634273051,0,1300449146993156913218355085635435481954254502810644827152153649758497867),
  (225,245,2267068983107670603427190421937035312564808599538,390131831530146480813757093594187783,0,860869186482903289474454547631093308649924522272756958903342649175591617967085018),
  (246,255,1518216846489504303232346608694381134467623147708674904,24997015934151515681980634524843045551,0,842160366087002243389820452148530822320960674828291129601559162477206648491107101571898278)]
set_option maxHeartbeats 6900000 in
set_option maxRecDepth 9500 in
lemma valid21 : Chain 10 21 false 60 pieces21 = true := by decide +kernel

def pieces9 : List Card := [
  (60,74,2260343704039,1078466737,4567513,4758661441022375809977631),
  (75,91,4533565044009347,571494323343,19917675,386913602656795319694693774309112),
  (92,110,14943919516748634404,11140298373326,69302357042,193682662938774033527460840071878672794299),
  (111,131,4047754472502798258551090,61635563850583419,1604707696163,13914484866329086534979905511188530515033383690975851),
  (132,154,14794551486515242908138936376,3899179117382998097618,2303986065350145,2487382885746276358887082459488176526773694160935503231526285213),
  (155,177,2750854535337756223657600235168539,59699249645767456479187567,171940169891678478093,6156531066739355102264144073095871175370514737285226447363532860567140418765),
  (178,200,248405353782332106239411664342900242702,159397431741950257048753088124,4021730678723398751756,38263514250627490374940359769790212671914180593689941471999733334428821511486684221345198),
  (201,223,1652592342252654585189218505414830117580289744,610224936396525644981370414528133,128418314017191558100491818,61949752354702735272160123226360954766225296329526675026378146435821736739628531088804152826115304072),
  (224,245,201526981562191230191326180070138294091942043611550,393362721790203405662709798759516587,334785750701323554221198843146,83869979470085820191509719093774582287885222921180015036139169735170217252513076562970134100366074388263927831319),
  (246,255,1453190498518130759492118146026289750062705410996401523152,23172064180206396903130123688116746717846,272690882324168316167958948191169,2976770917987744289713530350002186503913425717851858677847588549671375937731708413883745763903874546172947266851777455732183576)]
set_option maxHeartbeats 6900000 in
set_option maxRecDepth 9500 in
lemma valid9 : Chain 8 9 true 60 pieces9 = true := by decide +kernel

theorem short_four {z y H h : ℕ} (hz : 2 ≤ z) (lim : z ≤ cap H)
    (sep : z+H ≤ y) (lo : 60 ≤ H) (top : H < 256) (ph : 0 < h)
    (ub : h ≤ 21) (eq : z.ascFactorial H = y.ascFactorial h) : h ≤ 7 := by
  have lifted := trim_upper (by omega : 0 < z) sep (by omega) lim eq
  rw [← Nat.add_descFactorial_eq_ascFactorial', ← Nat.add_descFactorial_eq_ascFactorial'] at eq
  by_contra! bad
  by_cases big : 10 ≤ h
  · exact Chain.blocks ph (by omega) (by omega) top (by decide) big ub lo eq lifted valid21
  exact Chain.blocks ph (by omega) (by omega) top (by decide) (by omega) (by omega) lo eq
    lifted valid9

end KaneBlockReview.Lite
end

/- Source module LiteBankWide -/
section
namespace KaneBlockReview.Lite

section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W0 : Chart := (257,0xd170a8aa643921e6ebadb3042a13ee82b0cb37ef813a72aba12bad92628a2ae2af6702313a0b29bd4eeabed97b3fa0e0aa285ab6fe38aa98f16ecce8ba5f2a82ba6d8020b1a0f48ef076ba0b84c2f6e9ae8fa7ab3a8b89ae41986e6676e8b5b137ba7a83e56ba6aadfd8f34adaa829a2c28af3993ac0a1006903fe2a88a8ac869dbee0aa9c912f2ee7b28b76481d8e2058ac7bce3baf28722400afc21222ea1be8ba2347abb0f36ce0a8285c5a32aa0d8aa7aca2641ae9d458820bb988eea799e8a8bb248852ea8b162b4940a0abb32e8d2e2f9186a8730eb82aa3b2100917a0b7ba5f6622ab91ef1528ac6d67e52ba060abb93c2e2cdf3bec42839a87c8b1c52abfac83603eab83e96ba8fd53abfe84b9e8efa8226aaeaa69e8a81232ae8bb2b3b8088bef7a0aadf08baaebf0fb6b7aaa5710bbefb7e0bb01beee60ddbeebb8354b0e24f1f7abe01f32d5f1e92bbaef909cb942a4e2c01eae52cc98abb839f96810317ded8ea1ae4d82020b9bdbf8ab203eac7046818b8aae287211e2f9a32a67badaba36334d7b314c8468aa79333a8caa9031382a0ac8a6baac698d0aaa2b8ba824848147ef08d8eae88aa79027b3728898302db3cdae8a614bc2ab677ab2a21ef36a0aa8955b4b0390e64a5e3a8e68eb7fa32cd3ef2f0ab8ab0e80bb9a8294ddeb61bcda85363b66ae8eee6ec8fb3a034ffac3fe80cc386282c3ca315b4aaf879b22f6bc5fa3ab71af9fe16eb82b9cbac3a70f2fbf8e2e04ac3d818d9ea8e3caa25c984ebb8aaab00a99dae8a9630aba514acbe29928fed1f0fa3ec301c7ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW0 : stamp 4 18 W0 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W1 : Chart := (263,0x3ee0a28be0bb3821ea0d726aafcce48aa2407eade98abae08bbee68c30a08a8ae1198a9dbbb823b98ab08afdea64a49b3006fe9ac8ab97aeca96b21c8c3e298fabbaaee7ab38a0a6ab6bcb0efab8786bba0bbb2f562a68e9420bb701b95894c81b00398eb26302ee8aac2ac646eaaa6fbbb22ec848b3dfe9b1946a9612a1fd2c8aea99a283224ef870623d60f9a49acf84b948232e0ab8ac4bff72606300cda067ab29ac4aafd7e8c24992b4e4be3ca420f08034d299bf844ab95a88f795160af035b108972598a5ec3a2a2cad3937728ae83bd20a3fb613ab1a285de43cfa8acb2e98a823adcb969caab9b92fb6b2a9ae1aa060aaeac7b9b77a94202cabbd98e48d9b6edaf92b9ddaea14aca699b25b3fb0b84a4a6cb4610e0bb36ce2a8f88aa3ceaa67a2ce47e790ed9ac8a2aae73f7daa3bc9a90791a2d04283aa92ec87cf9f23c13f337bea5fe0fe2b2623a3368a6faa01906c9aaf5efc3ab82a81ba6fea8b8b6a4b36ee26a0e1cefbf32b6a781f6eb0729bc29f991ec29bf4fa1cb2a8a4c98a2f71e8a36c3a099229136fd1c040d623daab53af0030e66b4182596c28f3883828225abe30bfba0f6b01cfec632944c90e888ee42bc2be60cda13a072b2a6b3c5ca08a484c887b2da5afff6a0e204ec24ab1b38209a3bf7122ecdafcbbf4bbacbb0da3ba191aa6bc8d01f26243e53358c139092ecb6b2d4cb3bb98eaa9ab4b782abb8aa6928aea8b6baad3fff9f8f286222a0fd5aeb726bfebb7f8c5182c76a2a8e8328ae32ebf5f2e37ec52126a630d2bea8fe963a26ababa3a9c053d23eeaa6209c8c6e82a9e4b2e9aac6bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW1 : stamp 4 18 W1 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W2 : Chart := (269,0x2fa3d60ee6d9f22b0c2a132b362ca80eefe623c86eef9e56381478f18e6cbffa944ed482a2fabc6eb2428a392e0cb9be8dca170a1e0044bc968a8e4bda99febc3de70be002dba7981a2962afa88b8b2aa3b8493edd9026ffa89ebe2fcfd0ea320e8e9c7e30f30b85aaf098e842beef36a68fa0a2788f28b61045bdb3e8daca243d9ae5e3b373e8abef6b8b9c365922faa3b4f482a76ec6be3b96e6a47982ccad29b8b938ebf84fb0d4aba0ba33c9a2c3dcafeff9724310fe3398aaaf328c1f30aad8a7268aa2eea68e6b86c9e8232ba98909aeb6ae8ea7ae9eb8be4386b5f28d7ea58af925e8a0aa3248e2238e2aada87287d6b2b2caaf009bba2867bba2c228022a3a38bac0cbcb83a3702d9b40cf8069233bea98aa88802baa936fadb92cbbd482aaa5e388a01a60e84aaadcb2a36ce03b82883a6682fd68160a9a2aabe2f2a49b15beeee22baf62489e6b00a2c039d4a7f0f9062e4b2ba9adf9de45eb9e0b0ca66aabbbd4db8a24a1a3a09bdaeec8cf19d22792fa083b926bb71baa839e95f06ae7bdbbabba7b2ea8a721089bfa76a69ba0fa8f22adf288892fa32069aa8dae23ec6adc995c2aee1a62ae2ca1adcf6fa86ec603ea06e0a38e7f7f32a10b201bcaef8ba9ef0824adda83d8aaf18926a6e2eeadcdeb228a8a32ac69c5ef76a6f28d814128f2edca2e2ad788ec0bbaa76e12ba8082e5b9c2a3b358d87ea16fbdaa2a32a08faaa230e1719ae8b26f28faba3da0fca3005f68d3acb1a3e36aad6f29a3e242f702905c186fe26732f68a0ad95a6e1ee8cfaeb435ea003f2bae823dd44e7848f3aae38e24aae8c6a13a98daa809dbd64a22ddd2a8aece3ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW2 : stamp 4 18 W2 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W3 : Chart := (271,0x2b93ea902ab2a2d9b4643670ef2a623a89a8aea80b09beafe92360ead0e9ab8c818869fdfae82e2f999ee207aebe66e9b40292ae6afc829e3c3a288ec2267c49e6cfa8cd80f016a348f20ea9adaa2fa038fb8828f99b873b32022ba2a7f808005a81af628cc1a0a692cf38c5de03ac2aae94a0687c39bca7bb9a9fbde8eba9f27aab1a71cba05aeebf4adb17a3aaa9eaebfaeab98b0fbe71caea8ee392ba33ac1e23a28c32aefe99623f2d2691ba92aa472eb8cbe43aab89866dc8159aea08bcc0ac2b799ec8ba5c2ba2188a0e1b8bfbbfb7a921a83cb286e9c2838ce77be696618a2e02f9faaa140931ab46ed233b6c883a3e853d25eacb6008faacbaa82de17e7266f6e74be3beaa6723b873abc99992b82f844d8d1d9be8e02fba3448b9e69818a2aaa8289e832eebf9fbae8a04a3856abeaebbaa2e5daa5a639aeea20323b7da9816c5ea27ae62653aa0160ea4a622358eb999baeaa986ad8b8f8f8899e2d06aaf22afa29c0482feb00a64a9ab8f72b58c2e95d0608bee811fa3228a8b4889daee4b67ba61a79a4c2a5adfb0baeebc3b622290be982e87627e7f1aceb243fa83341624ca22ee23ec0eeee67a848aea5b4cb149acbba7499aaab9a220298fd8eedf1aebb2e89223c6aeafb3bffbaba7a0a8fd6f2dbbafffc0728920beecbb7da6b2f6e2fa9beb1f2f14e1fbb12aa5ee66c1fcb718a4f2139299a63b02b600068ea49feda88817e588a6e36be23ec5fa2f9d6ba3d228c01fc2643a2be702388899ea76b5f1a820f2a9aef1a0baf280eaccc85fa666a8fcba6ffa30e7b63023e6ba2af06489cffbe82d276bfe7f22fed99cc6fd0c1d8b669afcaebe100eb0fffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW3 : stamp 4 18 W3 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W4 : Chart := (277,0x29dac822e9d03c9f7d47aad7a0aa3fca34bcd67944deedaacb22c22c68beec6f8f3e9ef8aea422e38a8b2ac3ab32e8c02cfd666b3ebe22c0efa7b67c7ec104d79e28fc6ee31bc408b00a2abb89e9918aa8bad7ebbb2029b0aca1c3725d723ca82a42b02a85a0f309dfca3b53fa3a351eb6abe2b69e306b5ae260fcaeab6298886e8e2e893e9e9176b96677a9c8913d7f8647a8ef28e82d30a4e8aae15a876ee9a3aee91b259abbcec9ebc9b244af4c41128ef8a8fa8fed26ea0be6feeb7aa9b820ce7ba6b8134d28e7e9029bfbb08b7ff4daeaa8acf649eeb8e2c48e21b8127a7e0d283fd0f8a01f28b4a9ab812b8892a1a2c9b486fae862b7663b058aab1a0e44e6aeb0f393c89ce62798a4ce02bddb5e8ce24bb3c1a8eb78a6acab8ae8a4aa0e85e93a20a129ffcee261e5f2d22a88e3ab2d3b3222e09cbcb1ecacef89fb2539a0d8d2aae6a2d4e21a897e03bc7fce3be0ef2ab8e2a16b293a9be26de27d2795ba73c72c980a772929e3cebe87846aa90b843ac9ceaf18824aaca7634b904be6b6af1a3c23812ba53a30b18adec3e008368ca28b066ae6b6cbbebebf8629278e3bfcba0120b2fe009dfb9e1937baa3efbe992b8e48efea2eae3e700f2a8304c812abe26e2f2067eba12cf8aaa8efb002e4b6bad92d26f4a22a8b184fca4ba26654c9fb9af5f2a40a31aaa3cb7225aa99f2b6ebf88d81ac39e68aab8c02fce9ac8f85b32e2c6883be0780ec03a0ba489a08d83a3d31e386aacdef5aa3ae62a256eaa29128f0566ec97b6b0a1a7ce0147ce4eaaca89b039aaa9499f85a2a9ff770ae8a7cf8aca3aa80a6aa6e7ceeaa0ef5b298e0d3ae3c32fa48b4482e7cbe79bc6a1bfb27ca4605e64cbbe32e3ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW4 : stamp 4 18 W4 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W5 : Chart := (281,0xb7aba482ee7e96920028a7bb4e7072ead3fdfeea209cc72f9aa96389d428a62cb3bea1b391fbfbe7e278ffaab30e9226a3aff46900c87dba1ff0ca8a68e22a6eb340a8e818821bcfa8ea9f9b8b1ea96bdc76a70beb863ec2c9bf62f5bdf4bb006388af3428a305a03ba68a6208c21b162faa0e46cb3cf8aa94eb31c98ad00e987036ebb0dbe69373ee3b6ba7893becd4bac95a01106a5a26a28e6763ca608dd9b9f83b90c2d2a0eba8a5a337a8d3888397c2e2f0dd42e858d8e069e22222dcc41291adb60c6ae280a02297b77631620af8c58820bf27bfbbb88e8e8e8c9c9f1d61f43bb023e2df864822e836a92332ad99b94beeeaa13cd0aecaeea488bb03002cbf2cbc52039bf31c88aabe63ae2980814edaa36de3dd12a3cbbee8ebba599b3aefaef48e92a9e7b968eaab98090262a9ab71cfa6eae9a2bedae2b2aca3caf8abad926cbe2b711ceaf345b2fa68be6a0afba86caaab9336b6fbe2abe50edf79e33b9ca112bdb6528cbb62eaa8c63c1e2f2a44f2a880c50732beffe852bb6c4e3bfeea2a538ea23b598eb5cd930ccf6b2908e390fb9709626363f3eea778ebee86a9a0330c7ba08d0c0ec8a919ee8e04970e06b2a140e88a2638dd6280ab07276018ecad1b5b71a639deb66828d6fba5f0a0aa032a6a932249a68b2c9f88a850ac42d042ae76af708e608e9be99bfbe8b0afc20c1df53b2676a5e8c23eb468a2e2d5e3fbb80680c8224ca3cdd5fbbc906980b0b22ba954ba39299fc0a36a08ae06efb08a9a5aa62c6be6e2fea6e883f2a476506e3caa9b2c9a7a3dc6e820e3aa0563bbc489b8e83e0abaecdca2eafcab53abfc28a38a9a2cce2607ba0808ab082222babfb1fb908aee8795a6d8e4c5bdab2d25e38fafffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW5 : stamp 4 18 W5 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W6 : Chart := (283,0xf7b2356aadd63e85fc8fd8a87c7cecafa3889fed97a7bc2f8b8ee33ce94e8aa2d837e2e36e82b2def0a93a184ea80f8a2c81eda4ced87e0a2cc0b2eab272aae8de7ac287613c36382e03127b47acc0ac8eeb281feaff2b0c86a268fa103e156a4f832ca9ae623be74a837e3a818aacaa86edf82399689660cb483f69d3bc4ba34a073d683bad91ae2ce392aaca0a8baad2e04220736da6585f31662aa53aeceae13b5afb7dae1e9e2c88a341ad9e80bb97ae9471ea43c8b18bcd5ecda3a2b6cd29aace662884cdb12ee20abaafae2a0a7822ceacd8a83a12132883882eec72a7fb8e368afba39dfdb1c284891ba037fb288a94b06fd20e60f28994fa0a2a2cea9b60d08afe8baca6d38ac7be2effb89b8a6da510b9c92ebeadba34f86b2d9e53e9068ce89350a2b6ee4bb393be4f2eaaaa822bd2f0f0a28aa4ccfe9266a5cc9626f9a3aa9382cae0feaf129bee0ef8d6fccf8fe1d06b76f6fe10e2791e1a9aac82abab3720e8002b69a6bb32acaaf7b4aa9a0eb3ba067ef68c30a2ee83cba202bd78e61869790fa22f08eb897bc0b02272861da32a3efbb6c99e9abaee4e0a2590db21ac5e336c9b2ac28b6aeca6aaa8fb8963394ca74ae6ca60b2b8e8ba2297a30326866f85aa049af0aa3a56c13e732692f298e2f887affa85fabe38ba81881ccd74298a390890b0bd3a3baae6868a1b2f8f6bb74a1a4c380907b9a34af61ed883384a34b0ca61ee2ab6afb03399a9e983f098aa3b7aba09a01ac444acce6bf20edbcfc46feeab8b43b765fe3409ac0a90f4d8e5cc18ff0eae238ccefdaaa8f6021bc2863a356b2e6cf7ae06a934682e4a8f3a8fb48a8bcca3587a2f9e6e2e7acb0bb35fcb67af7bda2e3e7ab1a122a36a02ea658d91aa28a9bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW6 : stamp 4 18 W6 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W7 : Chart := (293,0x98e68ae0e2fbce308298f7cfc60a6acadb306af60c80603afbaaaa8a6e883ea46852caf5a82b8708da8e2e3ab8e688d0f4a784a0a7a1a22fc232ae21c0f6f0fa1ec766ab1d8f8a87a70e2e82ab888e240a20c928a84cc39844253ce7acaa142ae4a03fc9a6d1f2239b3af8b2db30e69f4eb3236620bc8e81a70b2e6aee8780bfccbfee82de2038da57ea306aaca521eb86eb281a52794998bf8c2b81aaedd88f13267aaaafe6992ba8aa31abb4fe6a5a418b3988ba3ea0a83a79b3ba869d1739a2338fcaaeae05855b101b8d9a52a92476caf9aae1becabc2abfbee8f0a702eaeb16c02f5a9ad3b9865b3bf49f2ca52062a7e9e2828abbc182c1fbaadf8eccb7b0a6268a2a2762ef0faa4a87a90a2d7632b88ccb42c013e8872bb387ea3b42aa0316399c20ef868f7ac8e31b8fc4326808ee99ce38244a360efbe80e7b9ec8fafe4f23a9da7ebabeaaabe268eb8dbfaaa866e3243caaaaeb29c94a084f332a423b149c93b6eb36c8e69bd3ef0f620c080b94be1afc9ebcafa20ca510363c4cab7db0d9bb07ac2f2ad2e889c8b3cac388a339ba6f783aee524b27aaa2da18fdbbd084b39b6cfec324922a4bcad2a80f05ebfa93c87afa20bafaa3afbb83e6eb3491da80aa6a2302c41d1316bafe8a2a0e2d9e2119efe0a8e2e82b17fdaaca2338072eca82fe826a8c20afbea8a8eaea918df626313bbf31aa723b1de05e129a1ba81d7beaa2fb8803381a890bef0b626aaa42babaa569ace079d3a23c889d7a8cadb28e6993ae799b79a5288f63cc380a51aaaf2ec1e38a150c360b5e2a19c3268c43ab720af4ba9d7bb2f5ad6625c8b2ed783cbcfd9621d8e28dac69b9de52e02c22cb36caff2f6db0c626e5a9e3e990e5621bff68aeabae95fe827100be8fa2c929bb26b1cb378b8824cabe33b863228bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW7 : stamp 4 18 W7 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W8 : Chart := (307,0x6becba26a23a9b898f12eacfb887a462d3d3a88f239a33c9a4f3e91bbd22e2b4b29aa1fab522e4a0a8eb69a5c20b6db99200f33a8dc6e9f8593ca9258aea4e2ce4f0542eafd9094da2bbbaef9aa2e8868d0444c07aa4cfbe2aa9af86b7480fbe874bae81da98abf0ee681a9623202fe8aa0036988f01237d3a982c01eaafeaedda2a83b6af978c3fc4b6f36eebeb310baaaed6ea2b03086229263ea3be9bb8ef7a51aa9b6fe2adbe39b33ba622a8599b8bf57a8ae4abb5e22b9f9a0efa23ca4f63eaea2ee12b8ab9f193378cabb8ee8fbb4ee382108b3fde3ebc229a80b8cac29a2a36bff78bc5e8fa80a28082bbb3dbf3a820aca9be2a293cec8bacba620a79003accace045f97ab9598283ac3bcab87c3a38e0a4484e22c4bea77d816beaaa6fd7f061a3adfaafbe72f96baab662eaf8128b81f8a69237bb0441c3cb2a9bbb0fc12cb2a2e67228a209281bb60b20a0b62aaf6e828ef64aac83aa0f7bbedb92989788657e98935888b2f8fcc1b69e82a4fb2a70a2b90014c8aaa28ae6f53bb50999b8ababd8aa6aeae9ea2a84c28ba1afbbff744bbb8d88e104212e2c38e5f8b7ab0fb0b624a0bab1016b62a2800fa039e53b98e23abf1f2ee8f86e2b1aa0d9a2ea1bee39b023ee02a07efacf9adcbb0e646a259a6bcbbe3cea7080346b9aa7abfaa3f9e33a8748b6ab6ac0beaec82d8fc8a2e83aeaf2a2d28dec2a84fb76a7aaf033edc8b689fa3e88bf8a2bb6a9a903ee2acbbb088fe1d9aed0860ea8ebaee8c03babfe8ec90ff06a1e20a8aa2caaefbe52baa70a41b0fec41dca727fd408aaa68889207e1d3eca22eea423d92ae2beb689342be0fcabf973ee44be4504271e32a8ebafee39eaa4656afba384509a293ba82a182535e2ba7b3a62106dcbb608868e36d30b3fca9793ad08ab96fd28a1cadb57bf02ceaca239ce6dbe63de5a15a85a3ef394fafa222c8fe6e8ca0abb3ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW8 : stamp 4 18 W8 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W9 : Chart := (311,0x30ee9e60b1a22c6cb8902e8adaebdb243ba6a72ee4b020ee7a7ea6e4b422e8f8a4f6278f22b7ad7687322aefb29202ae8e097abba886ffbf420b008a82eaa6262cebe8766d9e2de29adb4e832f0885ab3289f28aac8f674f3ed30aa289982e3eaaad790ea29a39eb213a4ece8eeb4fb33b80aabc19a3fb8b7a93bb1ebad6eadfec92a4781a862f8ac5a8bc6e87fbe2ba28ab8e11abebfbb22b1dd44ba8c2ee661c76ea0fa04aba156d9b363bba329f5a8b9ca6bc8fa98a26ab09e73b20baf88218e6c2e97a8f6fef70828a39208aaea898d792272b9a80a661e06b44be6ef895388bdb2fabf7a74bb09fdbb92a8f6964489ea0988e269fe81599bf2e79896d2eba78bb4a28ea462da23802a220c092caa41e6bb885ad26caaafcc0ba7b0e89f80483ea801ff79428e8dc0d1b899eaeaebc2d8cac182ce216ec5b9992fde2838b95a2f6e5caa3233aa0faa83354aa8a84c236a58adf94caf722ab8e39438e41cafb22bc9b3a42a93686488bb3b4c9522eab0cafd6a88edb86e438cb5b25ae282b63d1ea24b7863b52a1e2fbaebe72765205a7a2fda53e112160ee63b48b86f306b6aaaea48faa31002ca0f6a8c60711b8b2ccafc59868f78b7aa0abab220af8fd41674b7aa6279a3a870c436a2cb6fa4fc32bf882ffaa82e38a45f68aeb7907e83c5a42c88aa6cb088b73262aaaca09121a3ebb89be2cf4bb0d768abe60ec82866de8cab2bb72dab3a6e30a286bbe8f3c8c941a056abec2a9608baf8caff3023506ccbcbaaeac03aa2ea3dbfdf1bbb7a0b2e12b0daa1a42e21aceb7bbbb4eeac7e8ab48afa6b067b46bab89e6bb853e2bcd0ee8b6f7e8a2b1a18aabb734a7a9a4af5cd8c6abf33379e2a88e97716f0cb2e2d0e68aca63fee1c89a7ebe8832e1d82d1bef87a25b5feafa396080baaacb89cee1cb48acadda287838dab3a87c4cfaca2e9a8684cc9fbdba9af29c3a3ab00bb0b3b3288e6882982aa7ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW9 : stamp 4 18 W9 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W10 : Chart := (313,0x34b208144fc6aeb3fafba05ea9b8ff29c3a2aa7df012ad2b3aeaa6fc2a58aff6bb588cbb8da1c2a99bb573b8a962ebca6ae0da2b68ae28b22e23ae2db16e1e388a8cffc1b88ef4a3a0c9366ca5e22e22e67a06edac82eeebaafd6c2b2bd2d2381e8a0b2533be184022a20a08bef9f0240561f2439aa9bab90caaaaafe8a307b98feba3e2e57aba1ab904031b8e0a9afc2e7830ac2a80739aee0d872fadcad893a49bffaa666cb08de420ae322852ef6a99bf1aa8c979cea83d80aab12e5d82860e0c1eeeafe3ca838a9f3a5f3204060fe88af9cb037aa7e2a358a827ffaee14e0e2a4e3fc3a93cea2fbaa0ae37cea422a613b24af83bcaa0a9489cfe94fea2c00c2a7b37b1ecabba53abe0dcac23fadd2ee9aeb0e093a9ba4eeaf1aadb80c04d8b879be7fab626b3a42ed627cab033a4522b0ba9a8a7508eb6eaa8f3789387a1ae0dae8edbb87e321aebba0bb66c36a5e29ba69848826cee9ba7580bdad4187512543a3ee983f6aa07208a8b2028f2e09ac2edcabffa89d37ae0aea2a6ac30a0ac9da77efa666adf68916af295ded4ca80b3a8ae0ca8a84f8c9abcaa2e4b20026e2f56b83aa82aa4fa6ad6c3ee6ebe25ab0cfb9322c0bee6ee98ad31adfde04702efa27ab6b133e2ac3ee180bd848bccb2a9c3a99eabb5f6bea1bfad6c8783cfebd718eec922f8adf80ceeab663aa60400c87cdae2de7e4a3ab8e46bad82d3320b2d1fc647aabe1b31b617eb6a66b9aacb8ca40d3e8637c4cf69aeb8bd22ae225fba233308a2ea8a50883f1eadb0f2ee4a792d55c27be01efb8fda82aaf81bf27e388bfeea427ab2ab80f6e1c2cd0810aaa2c3c3308b8e8604c0ceb79288b13ef1a4a1fdbbfb0faafb3b64ad0bc8b98388fcda2dd364bc6cf2b63b3eb4a33e1ac29cb382c8aba788df3ad269becff8ceef6b6a0a8188af633396272aaba9262ea8e1bc2fe8b5b9ec51fee8f2a0aca2a8a6ea2abec129eaae4aae4503d2887ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW10 : stamp 4 18 W10 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W11 : Chart := (317,0x203e2ac22621a46dfbb2aa99e2094d36f1484fb2e93806f7bba3ea6abeefab2926aac86edf5efa6ef2bfeaba8aa2a9aa4bf94ac0ea9a6abdb23716a3ba3823a2aeb88a8ac8be3ab761afe0b80ac3e29acb18ae955a952c3bb26b6ab0b0cd814a92306d68799225b86e0280262d3ea92a8ab3807eeb3be0a812cebbbb1e53b22448c15e9ea5baa2ec92a0fa7713ca09b3a3e3b0a7ac0e0f4caae9e2627f31e48ebe388afde0e11c8f8083931c484920a56db026abd83ac26aca8be9280daafbc8aa2c9010b767899fed8eacb8b9da623b93fbec22e92d8e88b47b63eb2393caa59a6b7e03f626e24c7bb3ed7bee886ea9deab3f843b447293ac4582269d6f520c7f863abc76baca059bcbea7c3eb482ef049805f226aa8d54197f88c222eeafefba3aad013b2192aacd76ada2ac6280ae28a2aab07faabaaebb9da8ad86c2acf5e2fb819b23f0c508dfedb42e2f9067b9629e8d4df22ca3b8fa09a9b6268aaeb9afba658a9c66b3aaa6abf7c89e862a8aa3ac8f2e312648a2009a9e8bfee2945336db822462928beceb68e61b666a3ffbaaaaeabf809f78aa12acea0ddbb6bbb20cc24a500bacaaaaeaad8febe6204420aea202c8cc76111fac0aa93fa9e022a6ab792b0cae48f8820a20b821c8bee14458b404e86b9babf27bb71ae0bb8ea9ab9820ac99ecbc2d628f0b78be9895fca7e22fa1b6eb09aa5af3d8c2e3e263ba263ee99ce641132e8fbeaa1b532e2fe08aa370ae49aff0a2c24d2d603124e1c33a402c063aa2aaca3396388b98e7c9922aa03c6829af8e8ac36cac5f2d6ed9a75faef8bb2a936417d8915285fbefaa15b2ead68eef9a9b024ef7a0aab01890ac09896ae4b7080e406f5c2621ab82f8da81f1ac46e123ea62e38f4f887f16d2fedaf88e73aa67b78abb9a1cea8aecc9d0ebe2faa7906a0797aecbb3bfa7abbafb8bbc687aa30ba48abfaacfaaeab8bbcacaba1b052e9fa95214609b2c939bba4a2ae883d3b4ccc1b9bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW11 : stamp 4 18 W11 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W12 : Chart := (331,0x202a11a5b2c849ecbac215633e910b9c284e526a93db8966ab8e834f1a3ebe3f1a6c6047a91d28b830bc6eaaa3b452c8e07340f6aa604aa06b110b682abccc2abb7f29bfb034e63e89f0d32a0aee61bc8ae9aa85cbcdba384af8a237b1ae2d35430ee29352f3bb09a2e492664ca172be2b623e7edaddab3e972a10baa4b2f6cbabb3dd607eea2ae9202e8fe4abbb366be30a4b28eeb26c1180bac202a628b62ee8eb22ceb22f2c60cabb8a549e0919c9ae2bfbf310a0afba308936fc8830be8da46992baa315a25f0804a28a6e2baea82f6d2abe398a9aa239bfc1c632beea7edef065aa2e8cae34a0799eea2e1fb9fa9ba1f8aba93bc8583832baeaa2e99e389aa3f8c026e281906a64ae2ad37ef84c200e8a0daea0adabe8aee80906a2ae71b926bae844482c10762aafe16f286d4502b5f3bbb14eb4a5a19c2abf795923eb6ba93338a05e499b869258d6c8eaa0eb59aa4fb8e9f30d2e31ec8bf120aade0eaacb84cb18e9e2aa6ab8f9af8bf01728a4b8878b25a0a6c7e944a3ab3aaf2a8be9976a2b4322baf2ea78ec1807a7775a9ae2c8c6aa3832abb86f0e72f5c2263e090680d8a68aea60dbfada1234ab2d28146ac9efa94bd24e1100fcefbaa944c8170a6bb41b08beb89601ecaab13bab3ec2e3867fc06e3b121f5caf3f9bc4a8c8b423008aa8af28e228aa26beae1a1cba207eaa4e86e32ba6ac3fe7aaca84b37ac828ee381d6cee2abebbc25c8e2ef33eccdb32a1fbff1fccfefaa3dba4478dc6938d5631aef295fc7fe2f2242608bba9c4782faacc6acfa036206783ae691863ddbce8e2aef3ac78cf9f88baa4841707a99a69a6bc969088ae6fbeeb7b8a580ba9ae094fbf8a68a2bf92ce812baf1ca22b8cab6f888b8aaca27c0b499d28b81eb820c5ed6e9f1c1186acf988a86ee67b9f032e3e2ab3b27aef8c19e966296388affd4c3da3aebb9eb6349f1fbc5466ac4fad85856df2c48c40a7badb3e4be2e09e5718c01a928f6ba8a3d28e2b1c1cae8a6a219ae0e43d03e309ba04811fa2bab7034382c85e83ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW12 : stamp 4 18 W12 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W13 : Chart := (337,0x2be0cf483ac06966bada02b88aeae9bbe38db2de75bc3ebbcc1ce4bbef570898e8af5a9aa5ca79ac41248366bea946eba9fc2aae01f0288acca82daf8ba4a660adb98c524ae6aeeb2b3c3a8630c8a603da9d32bb6e37ca3aaaea299ae37c09a9252c0bb3a4239ab98a0ee666800871eba7c613e346a2a9fae52af6fbabbeecbe158e22e9faa1aba6eaa939c3b90e360deb9ad88042e3c899b0922bc693a2aba822f304affbaca3cac9bcabbe182a83217468e3fee6d6cfaea0fa4fb4aa82cb9736ae68b7b8ee9e2a8c36089722f0a0d10a2b33c8fa6ebf22cfb2bf12aa94df62ad0466d3ae5860eaa283668a92479bdefe9b4ebd7a32896b2ae2f67bccb4f7fa32aabeb10b6ec52a0ee6ac5299aeb96c8e4efdb304fcb94fbb674f789a333876a70f98baaea714dba2eaaf692e28de8aa96a28ea0aba8fbb3262a8a0a78ae028801eb6a83dd8f7b23a0d7cd32b20f1fafb281bd159aa8a8b0c64e03bb204dacaaa32bab8a3d10faba64aa5e45bfadda2889f2e26516d2a2a02ead0aeb4fcadd01b2da8a9b67eee347c029c3f93bfa6ca51abfa2aadc026a4facb18793a69033ee12a02aeda82d7a09ed925f4b89ef362a8aa12012ef94a82cf0dfa2aa88babe2b2b93a4f962a3a4e8eaba8b2acea98127efac82e0b19b27989939a2bf8ea7e06881287bfe1b6322afab14bc6bcae10a8529afaf9ba8922c7a88fecaa8cb64fe0e9f3c2af3bec81f6cb6e2ca4c182fcef87159b1cff0a522bd1be2a8afa9ca7fcae88a2013cf82c2758cb5c832ceb2a2ae8b2c9c9ae4a2b683ab6b87ffba88a1e69aab080b3a48de874ee3baa6e23ef2856ae9dad8aeee4f0ac58ae333c2bcb726040ab3a18836bb16e1a718fefa87aabf2f872c8e3e83bbeaedeeea91b8bb2a8d1ea084c6ee80421e8d8a37c3da2ef8a918a02e6e0809e17e26eabba9a29facb8930cb81a3f3328bb4dce8e0aabacd7acf270082e6b82983ea3e3e1be73e406d14abbeba2ea01b88aaa0830a3a14862886e2e2a6ad8232baa853283aae646e4e8f7daca27ab2ab66eb680acdaaab14e7931fea933ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW13 : stamp 4 18 W13 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W14 : Chart := (347,0x82a262283e61f75eda4abeea0ac2628032a0a8e7a9a29570cb3c3b253c23891da82acb8ca882a4524ea8de9aa8e609e7c8d608627379fbffbb4faba990abfaf23b3bdba9acabd429deaf53e9bab26a8d23b8b0ca6dbb7b82e879b37e68e6e2a2a2b9ea03aab0aac802e83ceaeea291e10e692aef398c2ade86b8aa3d402e8aa82e78feccb58a0152edafcc12fb38981b29d2410ee8af0008b321334218ed905b0abb29232cffaca28fa1ead28ba282eabb5abbae8809569d93e8ae8edbf9b8b8558e4a808a628729df85b5e72aa67aeb91a48a967ea38580aeefeeaed0abbe3c2adde8b4a0eb0809ab61e8f1cc8b2bca5a6a82ce2a3c9ab0cd6382666828a30aa8ccac803a78ac82c88aec9ad6ea22aeb3ca2e8a925faeb76a3afb6ec268aae3432f2909087802b621b59caf93b698b736eff34afa092cd6e26ab88e443ca2b3f9b29db2089eaea91acff33bcbe8f328b83aaa5a0ba701f8893b740bcbeaecfefe8e8c32c723b282b3622c7213e6f4bb2d9b5f6aaab02dd43a4063ee9af48fa8916eb6aaa6eae991ab93fb623bd648ba80bd190f70fabe638393a8e4ece9b0ccfc889eca19e1df2a612bebeeaefd02a730a8816a697a8afbc4e3b0ea2889aa72f6bbafa1c7628e268caa7ca6df26c00cfeab21bea820e992888abde62aaa4e68321ed8925e14a574c08aa7be9aa1d8afe8a98fdc7eeaa2e68a2cddaaab5ef3bb671a27ce3a2211fe262f896acb4b5a18d92349b63ae29fe9aa0fe2d626282b2836b89a8243d386a62e7da1e06afaafee7afe9b5241caaa826baea17b8db86cda3a42b08a42799286a2a007ab2f2a2b20ab280a73a6176abfefba838e5aa0a6bb83af69a0a6fade1cad3fff24415873d91990778e2f81556ade24a32024ae9aba2404be02290ff228f9a7f2aa2510af3b8e2a0e260faeacf38b5e47d0aeeca0e6b751ae92ea90abcbb3ace9acf28f3dcbdba0ab8bf62df2fa7c7e61cfa89c0ba737ffea54bf2f78bf6bb8dec7bbbbaf33bc3e3abb89d8f0c34a9b726c932e6ae2be6291187f60ba2a226b098e24880f68b5b11936a78f2a7cc1cad089a2ec3ac3ab883b6a993d9cf130adbffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW14 : stamp 4 18 W14 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W15 : Chart := (349,0x2c329105e1493eebaba2da1a8a2e6de220ebadfc8c768e708e0ae18afebbea312eba99a178a8da93aeb34a20b16722d45aeaf229b7ffd63da35cbd37a09ac5e0f8c82a4ebf3e7a206e47eba7ba6ae03bdbaea8d3adbea67a2bbab6aaa8eb88286b361a30ef8ef01ec2c4126a18ae3e86aef4fa778d723b023600a63efbda89c693b23e78a209b2932bf49ac8dcb4a5a2a86e33a2202f658de4fca1e02864fe3d8ad0123b682f8ee6e237fceaade6fba6a62b3a1e0ab98f991deace96167f14aa6be626bc0208c23e6ced9936ae7835dc8a9b89749b2d282a5e9fe7a22280ae52818b3f7a27c2b01ab2ee83869c48e2a0398af7a6c0131bae88ef8ebe9e62ada3a28d8af3f8ef72bb0ad06e91b6cba0e8e0aea6b78b910a4f328ecabf8029a93d808a8f2aaab0abf2b920e86c23f90888cb382e06acccc0929cfaf8aac82d6e62fb9f4347e21bb4336e2c96a45afb3f76aa83ea9a8e8e66924bd3a73aa2fa9a7acda1340a2fe7c0a1b8adc2e9bba88a63c688a36f2f0138ea6df2a686beeba5c022534cda8ac3005981163f3a04c62610caaee88f4a8a38b4b3eecbc0269998b0aaa22def3ee2a6202829ee980d06aa33abf69cbfdbf1ed8e5923e29aeb38aae5bdf8a902e8a618199f892e85c5aaba6b0f89ff60abaf224b322661a84eb3cf44323309ffd2a0bdaa4a86eb8eba032b7a0f6e55e2f3be29da60429a9a683bac83f2e8a2f1bb53c7e0a8caa9ee2e266b2dac2cdfa7baae62b9c2abce0172a9eec5a652280a0f68baeac03ad9a028e881b02a12aceccc3a2f8e4fc269e3f309222a1e1c34deab2a331ce884872ccae6daacb802b19593be3af7026fe31bc29eddaceeaceae7dcea3eca9b4be318b9b3b116eda11a08a283f22830e8c4f8dda5eca969a676c562b64daa9238e8a78df99e661a3ee7b288ed8d84c9bc0de24e83baa1ab22fc84cf9a5e07ec46c3ff0cd690b4fa3bb2daea9afaaa88e8fa2eabe31ba3bdbb96ecaea90e8ac90ee8ba0a86c3f623a530cad1922b09f3f8eabb88f057afc8da083d0f892ef0baa6b7272c10faebfe8d7eabc3a82c827f0da2b6e2082ef9e2caa28e9a2d2ebeb034ed4128e4ce3ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW15 : stamp 4 18 W15 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W16 : Chart := (353,0x432e82ab8b6efcdac3371f132ea0caa8de6b7a9a32fdc7b9ce74ed82aace37997acfa15ca30fbff0d83970aef692d27bee8e7bd25aaf38083ab5227f6d9c8a6aae8a8629423aacb8a9975b66a2e8b9ecf38deb2f710142c3799caac24e8aa4cbd0fee4a8cbbe9d19b5b34ca448262fee6488beb77a61b2d2142fd60f722b1f9a6b2b13b2f6ee2beaf78db17ab8a9c8a2e231eae1ccd3e28ce35a517de68a42931e53a2df2999f38227feaa4e87e36bb91a1b0cb8f9202222a40bf327ffaaebf2389cbf7969c179ec4380a549c18ee4a29deb8c43a9baca2bac72ea3b0be8ea27882ebea6a1aae22b08612740326ab67fea820a68ba98b2a3828da11eb9a8ae48fd9aaee6e81236bcbaa062283ae9aa63aaf2d7a25a022a252e489291eead26e517eba4feae40da7efc5ab86ee2a9364a847ca1a3aa28bc8fae80a28153be3fb3930af7fa703b5e9c0e0cda29838ee88eca2b3febe6e98eeb64bd782966a8a68b320ae6cc38a8aa13dbeebea5b3efe40a12cfeb6a2378bb3dd3b6ceca6c70f284027bbdfbaafa2a8db1aa65b2882c66d2facae2fbb88eaa9e144f5c3e2e3a21f9f6bcdb8d9a2eac57c1dbeebee96e7aaf6f9421b687bdbb2d88ab38f4e5c83a122ebaf8bfecaaa2b68f2ba28b202d6606a20880aea8baca086ecaeb111ab128a27fea9a26c78af00ab4cd5ba9f43ae2cebaf907293bf40aee09fc43fec730ac84fa80ce0a893af8e2f8ca1aab85dcea7aa0189aacfee72eea826eb2b27c129a0a2728bdf6abe0c288bb88daa1c943c218ea98acbd60aaaadce26af6fa8edeb0dff29b5aa2bbb6478b2422fd803210e164a3b35f2462aca88b2bffe88dfa952ad8ccb3b487c63bb129298fac2b08feea8b09da326ada28c3c52c0e4a3cac3810a628731abab96b9d823368baa2a76c0ebe89ea8f0b8bdb9bc82b7ecc8abb1925854c82dab88ac3628aaa84208c836d73d2bbb742e67c3aa8c22a42a2a6ba4dda27500f0a8c1e22af2b6c8aa3c6ccb7b65aba6ab449e6e0c9fafe222299e99aac0ce16093bf28bb1baefe1b0c6afd34f0bbe933d96fec0370fe62dcf30eaa8c2a1be31cba7cfb6b32dbc23ad08eac882b22a439eaa0ebe15cbfffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW16 : stamp 4 18 W16 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W17 : Chart := (359,0x263eb5ef8aa798b0ee8b93a2b038388e9ceaff2bee70a36dd6ce8e08baeca26e68bbaa238afaa83802568ef0d9cc792ca91ca3186029244f2b2ef277e80b8a1e49ba82168face094df82aaa2236860872f657e8f2beafa8d76f85c39a9b9ba8266a090dd20aa36717b9a88cc02ef6a288b87f02f632fcaba33df31da9d213b8c122c762974aa944caac887ab5b2fa8ad6868ceaf8eba0edae9eeb3a14a9af39b63bcfd5869a4e3f2686b109aa63ef989ab3283e4a7c68e2a83bafafa60abf82eb863aa019e9c8184ef32be779a8bf7aa5ee4ffae52be8a7fe834e4bb2626ca2d80062623eab0aede22bccabbf3b6b56a853e838c19a20e2e0b80fa769aa488878fe12b6ab882b87b573e7c132a3dea698e2fdbb2909c2a308feb4a8b21ea429e18aaa262ef18edc78eae82c85bbbabaab90606206f84d5a8be8a8b5339bf9dfa8abbb6c8eb23c2aeea8d8ee22ab65aa37329be7c2eafbe28e8d6e8aaa7a122cabf82a875e2ac8640e2baa8863ae3e29830ab766e638922c3e2eb13b280abba6aeca125ef22aa7e5093a0a6ab634beb8aa4ec2f3e0eab6b8dc3aa8ae820e929bd0a89eb81c38aae12baa4b9a69fac18b4a88a6e8d9a24c3ece9e608acafae0d0629eb4eb482eaa2c18e6bbda64fee9a69aaaf2edf1c8cb9c6abc8abe7729aebbfcce29a62b6eaeb23a08a6b2a692b3aaa4240cd4fe54cabaaa07fbfb0e21a2fc23f499af73fa85b78d93af82a7862bb31bdeda429eb7e9a31fca38f50f908a0ea09ffe2ac5ab20e73b872b8dac3a4087de3037dae0e0fe51a9fc2eeb9dbb23ba29aba84d889e65088e7c2ac9a196f28ee91aad3faafd2be2a8a89f3f89bb0212f6f26ba906fe1cfab4aa982abbea8aa49b0e34ed72ed8fea732a8c8e802ac9f32c29e421d9be3bce6c03e6aa9aa7aa7abd6fbaa6f0b72f7b4828af34be32bb2fe00ce0c58f58bf70270d4c867ad8f3be3fcb8ccf5a828a330fe9a76211af6e98897592e9703e0dce6a2e30a688ae1aae379eaed5ef218bd8f586ec886a1ae8643e3ab7b5d43c73c2b688dee38ef9d139980f17cd363a0371e0f8622c0e6b0f403abaffcdb9b3eb2c9f32abb3e289a24a9929b9aae33ab0a269bc5a2b1fe82bbf8a212ab7dcabfffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW17 : stamp 4 18 W17 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W18 : Chart := (367,0x2d4e869b52b5a66e3f2e22e7b55d42af2b9eba6b682be87a85900be2beb8b97aa1cade23bef36b8a3beaa6327afd12e0e608c087bb202e68d6b6580af637216f364e23daeabeb6ea28ffa6dbabbaa99ac863a80a0ea12e8daecb6bbbfc99dba92903d32918beeac7ae76293403f3a1e97848ea05cea82a04f3ab0f03b8749aef0b9b3879cd5a83b4aba8e4fb8afea9a6a8d2e44816762ede8eab2b9aa3abb3b3982f4923a58e612ae63ff29abc32a8a422ef99c98ea405a86b4abecfd78e02ee5bba1ecb36f12ca956cde0a926e912a21ea448672c7649182225b2997c8cca61b7ee33ee6b11f6ca1aaf6285eb1daa0bb4f9c8be2e3fa2e4b0260c68a69baa998a5692233a78e9aaada3414aaa2cc3352d1c814064262bcba38daf2e9bfc80b860f6c9eb88a7882a0b72bac2308e8dbc32e4b988d3b04a0afa83aa8fec903ae42c6a9ee6f569a69b8aaffa2429c0a3cceac14aaf55a42aa2bab7adba4903d7e4a0adcc8ec8d592faea03b3f42232cae0eaffec66a6771c10c4a0f8aa4716299aa80f8e6cca38baaa87868a8d8be7fb8199abdceaa8ecfa1ca0b123904cf067d2ca6ec3aea36eb32a1726edea2a32b5e0b2aefe26cd7a2933ee091caf2e8646d7c6141e8d8aef1e82ae89a3ca948fc5fa5bebb7602232287c784e4a2b863e9faaacb906c053aea2aa513ce081a2eaae8f3a281a2e6f8b5e0ad0abc3aa324baa83ba8a956a7220cb93b72b0cd379aab5a82828a766aa6829f207a5a7af63fda3e8a08dea4109602745cd0ebcb7d406ebe38f7a2d88a880e4be6268b2f821b2380ceb8aca9acfb622c6e93c33b8a1286aa92ca3b9b84a88a8d7cf6632de21e8997c6024db4d85218993ebf40a2f1cdf738a7b01cf8187e2b86af6c5ea2f1b93fa92f4b2e952263309aa8ab2c6ea09ab9a1fed867c8308ae24f9bcedff8eae8bf26e6e9dcf81215a61aea29aa2aef796b92aad7b1b1e633e2ce2ebc2a1c39785d79eba0e81163f427ac7e0b5f8acf0d1eedcaeaa1a03281a18ba1a32326ebafaae6d1aa2393e8caa432f21afae4a2eaf7ebacee9bbbaf9ca7ac8c0d99412b9da9d6e8a62a885657093997e41e98deeaab8ab28abfc9a2c9ead22f2a4fcaaae116b0eb020fbaaca88ee7a44eadac13ecce9b8bcac29de684e02a7ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW18 : stamp 4 18 W18 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W19 : Chart := (373,0x2b226efeff6128a9890a7abb19ba1aae786a7eab49907daaa506903638b16ed7ae56c4fdbaa1f8ea0ca40600b898afee00de0b22a35f830bee0ebe583a3a86daca58fe0326892ab311d729b22014386c4aab03f34d26e2ab9d424732bce26f8e0c1096b7d9043c3b92ada6a286efd22a28fadaaafe4800e98cdaef9e5d325e182a7c899aa8ec82dcf847b57be2f02c5971f8281eaa9cebab8987b5bb2a99ed23ae2adb5fe868b70de20abd22ce65d71b2ebaf46638c4aa0f649ef296ccd673b363ba2ecbdeae2e996d8b8da53a6482710fa88086acba260cf0a7aa6d62aaf6a9b6988814aa3667faecb9835b2d8240ee86ab28e0082ebefc2aaeaa8c90a890adaa2eba283acfcec12a6762ca6bde86925aeedf882bedd4748f8e6419a2e8310aa837c638a29eafaa4b1eece574a2ff0fec892f89aa9f04aa99eb26a86beecac182b0e6e92a381ba83b75a29d777f07f22b290beec9d722829daba8ebee6ceaa289682ea3eb51e0e02fba9d4b7ae748acd4aaa4f818a6c63a8b3c8596c1fabd3ecb2838abd2aaea2b88b071acc58a0b8bdeb6f0b00a37fac2bfbeca6a92ab2d8258f9a37b6cf20925bb8a79adbeaeceea38029fdbd2a3a3427c192b6b37d2ab8ffa0b8a0a24fa682aaa035b22da2e08eb4338bb93aa352acc33538eaebb38280fed074fa88b60df2fa2afaf3aaa8b0f6761946eedcadaa84ab218c9c2defe5aade439ea475b92b6a0b4baaa88a6be32b294ba32ea624bad384c282ea6ea978a2bf99f28f19b4817e29af39c06826b2f340a20baaab30a1c5ae7b88f780a897b2a0b1bb8afac3a2f03a76ea620abafaaff9164aa8e76ef4f61d14c7daa7b6dcaa82edd27202f28faea9a8e0c879a9cc26aa6aa2421d56acc21d690ea23b7be64f3bad8ba6c98ef588be1b2236bcf9788a246ad49d9feb820d2ca2c93ae48229b4a296c2eba8eb3a08a9ee30ad6fee32f36ee43ea82b09e120b9a84e81f73f13e30a36ba3cf236c30835c8afa6a32366442aaba82bb2dca9f1aab28a9ae4ab45b0a8f205420ee3c22288a1ddab2149acbbc970da85acb07a140b7288c42488ae98c8e332bc13f6d5bf1e864ee83ef196ba882bd289bc52262ea913b32951a2bd6ba97a12e3abd5c4aa488f284a057ea86254aaaf85a4f9c2eaa823a28bfab320980f6abafec8dbffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW19 : stamp 4 18 W19 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W20 : Chart := (379,0x23f750ea2888273edb5ffda0a3e829beae694c8e9ee0032ea2b9e0e48bc2aeadeaec2a3a6a9f26ae264fa71c2b26916725987d3a5068359ae45b8aaa468cda6f20c9a77baafecbde48697bac308b8e2bb648ef6f113aa8dfce32b173daf8a20fd59b00d008bc89ab4cd726d9804ad030bb9362bdaa1259fbb49df97018a8dbb94a988eb274e4a2a9aedac4e81a7a36397b31ee3a9fb2ebeecb8e28fb16236ac298ee4a32f16f28bb914a2f42f962589360b3e9e3b8530b136aaab17f76a4a86af23cbe2aeabba0cce978c51ad14bdf1e3d283d217fa8e8a8bcb66bf2a3a0bfe76d9bf2eb8ad8eed08a6b9b20aa906a34eab897b3b01ba2acb6acb3ad72ebd05c9f839aaa8e086ad8a02c573ce224ba0ee2e07bd2e9afba4efe20ea4ba63ef5fcbe36aa302b92a2e4eae48a2c5aee007dae3973be890978ae0aea83a0d8fe40a03422ea2e0f0bea0135ae8226d28ceeeeef2288ba4e2c2cb8d2126f3a630b68ecb0edac9eb8e7d30b9264b41aaad8898b296274e97aeaa6ab9b6809eb379a8a4acc969ea4b4ba4fb812ee0ca8f593f5a6fa0e72faba0a1a406af2efbbaa88e2e5a2cb1a3acb1ef4138ea5f3b97e91dab69b7d3cac7bbf32beba91ee82c7c2bea8c78993cfb820fc23e601bbac3aac692a0a6a86a20b7e362b9f29f1bcefa1efb8cc6a2ce1a366047ba49d3b1c3eee39b7e23a6c6839b28a98d818ab6a6028e0e27aaaa8836badcf1b7be4f8518687aee8ec1949fc539c236ebe1f2ad7a021bcafa2e8b4d11b603aad73cac2eeb5a9e891aac8fec7e3b88e92a926ba8fabf9a0ba1a85ea82aadc8340de6281a30ae6bb6ce1f3912679aef6dae028ea3adbedac56e34ad86fab51b2986e29af7ae13b7f32edba8da2a87afada8b388af6f60aba75e5c6ca1d2e6d03a564a21c227aebea6e8aee99bc2a0cb99eeaf86d1cba4093e2cbdc68cc6650ba5978bd2fe045a8a398bb66a8cba4ac4d829e6fae2ea9eba9ee3a8d698da0128eee02ee2ee393cbed893a7323aa4462a66a092a8660d77ef3b8f1c980c3b003b18e238774a722a4036b3843c6b12aa68908a228cafe36ac00e76a88ebd822a2aea1c34e5b6f6caeeba6dceed8362238eac4942b2c22a904a50f0a88c338e05c20a9d6a88ba89ee298ada87aea4afae963e3a2c2cea9ba810263e2acb51e2a97cea7bb79ba682309d3e9a8b8d3ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW20 : stamp 4 18 W20 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W21 : Chart := (383,0x6a4ef8c481ce839df9bfa67accf21681ab22af6a14a28aa5deeaafba48bb9ef9e84e59b55c06a78183e96bdea2e2a18626a32df24782231e64b89ccb280200641cea52a4b8ba7efbb232aafbe2742ed1c59b22ea23ef22c059ad8bbb0afe6cafab1e9a798332fbe690e32aa5beba9a8aaeb98d2a52e3abaffa52eb68769b84da348ba1ee4ddeb928eb3a8ca8832a42e91a7ab320b88398baf8af2a29a3aaaa54e92b9aa270628190da832a6b2eca345393ab54ae4da332841fa29f0463a08c0602fa582a888aeab2a81ae3ea3a6aa6fb789af391927ddecf99f229d0d03ca6a66cab8269de2c76abef63eefde1e922aad2ffb12e5aac24f08faa988681f2abbeaf8de3ac0c2eaed3b9f4ff39f83bf095a21a8c8bd82b5f8166cbb0d8fea8bade222e2a1bb2ce8277bf9fe5a88c941fcf5584a022e6b68ab3e39fe281682c2b6aca028b8bf03a8d0fdb8ec9ebabfa09e98c8e7eaefa8feebaaaea9aead4598e68f3696365a2b9aae4880b2a8e963e86ba06a279ba1aaca9b8a91ed0fa4a3aa22c289a69af00a0888fffa408d88bf93ecfc41a90bbced48aa99bea9cfee7babe48eb1a05a4c1bafb7b1bd8efb3e0b8b83e72ae8a8797abf02d63ac2caa826acaabf32ea37ef03293ef2402e0eb6e37eb103662ebab92266f806729b98b0d2cbae12bb2b57a2a3ba82eb9cf0bbc148ba1ba7e7252b6ae8c6cf8a498ce39853222baf3bfeeaeeeaebe629feba732fe8323bbb2f7b2256fb90b9f3e2af790a5a9e00b5b2ac6a8bbce9b384dec425003f3a666e3ad4cdabcb7b0b83ed9dea6af372aaf6f96f159f1bd6226e2c83ee82522b5f82a8b4ea60ffe8ea46fe76fabaea12cfb721d27efb1d61a86dffac9aff692f0baee2bec8b19a8f72d2aa4da8cb11a2db642e238a22b25708e3b8aee9a28ab88ae8ef13aaeacba622bc608580ee9737c00c3acb58b008629ac06a0b4ab39948fceba48e0257490cba6a892a1ebfa85e28a6adab2eabb74a6dd96468bac4bea61c8ab230b3be22aa86b80923eb522e09a34af8bfbbcacbae1a84bfe222a2f6fabd8bb88f47dcaaa8a21a93a2e3ba83bed72ea9067efd9a2b8ca668cef120ccc1ffbbaad88ecbba92b3ae95b495631081737cc82b39dc39c4a1cca3e1c8ba8ac3e2ac1ab4a9a430210ed738b2e07ff2eafd63babe3ec2547daaadf83a99880f4aa332ea9de76a022a3e2131a82fffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW21 : stamp 4 18 W21 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W22 : Chart := (389,0x12cb53e2962b68c688a2d93195afb8a6f2ca3a846eaae5b3b05bb3eeafa5abe680a0eb4d263afb492d33bae28e6ae7a9c8cb0eba9f488a9a3ea4b8aad6e0ca3a3f9a8822e3cb0a332a5b679b28e8e02e6a9b8af786f8beb89926ac3ea8a496282aa8aa23927aa7a5b97c4b233a2342c6ad9b22bcbca0aee512222832b6ab8bdbaba93bae98bb19e2b6ca1f6bcec9878367c9dbb63ea8abf8c5d9a5daa8c46a30fdaf0cbe4b5c4eb38b66a42ebf8e8a0fcc9bf7afab73b263b7e662f2b8a2a00177ae0ccdace5ea452c26a96b68b73eebaf6fa19f7eb9802bc86d0aea6dc8c693eafb085e9e29d2edeb88aab446b8e1302bedf0b3eb689ffa7ab29b130678dac1cdf20f67a93bd0a81ba5b2e607a8a0287b6343cbdba9f8b8aaafb8a62dcaab101baa8ce5bb8b00842f190ea22e1cbfccac8e846a6d8d60aa8a8a84a8b9c0f6a698aba31aeeaa9130eaa6a87de82c8a612aabca0d6002b8bbca2b7f7c2a0cf0abbf09bb85c2a682ac4308ab125a47bed97a0aba578b691bbbcb1c809eb3b9a62fd29853d2a3628c6ca4a22422aaa6fb328898ef60021afe5b2fdceba20abda9eab9d7a92abaa2ffe9a82b89e3bc1ab2baa6a1023e089e828b8029aebbe52af638a6b0a9aee1baaa60afa2bf86ae22ebca8aa77ea81911d223bf88e7fa8bc81de3c6cda60a0acda605acbb19af79132fa283642aaca28e3aec631a8c0aae81c20c67a0af020acb2aa5aaf802292ce1ba9e9ee3ab1901fb6d600feea379da2a4bcea11d2aeeea3d86aa22a82dadb7b232b036ea6e661c15f9ab63f3bb218f86216ea40f9b68133d2e6abb3a9108b73bfe2da6beaa2b3a7b2a8c9494e1d4fa328fce42f8eb528cea53987ab52218f673809dea8e26ab8aa8aa2c2090a9fa2cae946ae7224ba2a3daf96165bea7760efe9f64b0310bbcaba6ec73fab9ed8ba0e8b30cfea811ab382823315cab8a903cea3ac89999acb88fbcabbb633ea393abba48b81f8a2bc20226fd7f7ad0add3ba3023d62a757eb6beb99a9a6664b0da2e6286cbdacb6e862aee23be0b3f2ab8abe9a499418dd2aaea7f62699cb4baf9d9038887e1b2f8fc9f4dbb6a98e4ab2934e0ebf348f3bea0e0aa6b6e8f9fa7b7c4a6cfac6c82cd8f8a6af618a9ae2933c6fb0fec6a6b29a6d3387eba2222eb9ebcb2808abe825b98efaa925a42842be8baee82bca68e93ebbdbe00b9a2dbb689642bcb35e1b369f9a5a8b40e683ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW22 : stamp 4 18 W22 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W23 : Chart := (397,0x28aee89636abc8aa737636fa2acba3dacc12aaa42295e57b6bbdde1097176012e588d28e22a2d2bee81b2c931a78bbcd218b52a6aa838e0fcac90fab9e0f10f32da362ef0c03a078ab8fe4aedfe2eda3706eea99fb67ad98b080b3aa791a6b9aced223c527f6e6bba192b8ea6ea0f3b3d5c2ee4daa318a223c10a1a2b98b1481625806afca71888d4e628c20a99ee836860ed2d869aede2ca2f90806ececcabae69a8aeaa0cafd1a30ac8ebb0bd0db329c8a7ca2f06a8a675fe3ad0fd06ae360ba362bacbbbedecd81eeaa89dfa6890e1c6b2ab8e1eead2aabf20864d6b60a49b86aae68bb9182a93e629aaa79adbf2e7b36e64132b03f9a1befd328ea06abb8db82c258ab92bf7b9d7af52f9a1ae6b5f2d8a43cd96c3ea62216aff978dbbbf250296a38c325309ab098da3ee0d2e6b6c290adea1223aee83cb12d8c7ad6ecbe5a39cb1ba0ef3073208a205bcbf9ea70ceca8b0c58eae2aec14488666d1a3fa3afef82fb3b1a8040ac90bc0c12a3c08622e286a02e4b44f832318defb88ecfe7beba52ecf05be4eae6d8a825821e388ef2e7af6aaa2b798e2a99ae682a9306a88eaa68a6a6957622bab88aa38e83a7a5edaa3fd23a5d7a2e2e10f8ba2b0acac647b39b9bc820aab4cee6adadad6b2e4a33e99eafe05882da8faa8a1eb61ef582eda3cbe6f8a20efa8fdeaa26a94c68ae092acb66bd2ae2913ac5ea8eef22b336ba8ccd7802e51ad38a0ea499aa9f025700f702b0146cbc7eb0ea8aba879fa0c9e10066dabb527aee6c7077b3e3b883b3a26cd4088993b9a287a929a4aa3a65ab690b3af0a08ceaa6ec34f57ecacfad242268b2a86990c78b3101a1baa891e228faabcdc95a4fe0a230b6388bc3e682bec1bbf20e0ea8c23fef4b0aef76e80ab18a6c6ba81bb644de8dac88fcae2a2b3eac9acce20bb67fe0bea8d66a0fc82f4835ea8d2a5af292faceaa6930adb31f27382ebf6b726aaba8aee06a99ee9992a04bdfa2cc9395fa5b68fb2629729cb86a6e62e42cd463ea2aafa8a7a66ab8ba2af0341f29f3ab28f21b5d7b2a09a3a22cb308752c88666efe6992444300af66c2879cca10866c822f860aa9f8a4ebc3aa2e9ac65ca8fb11cab08cae7b6e478b9ae8e9616fa3623bc8abae388d1f8ef42af3ea7aa80e2824189cbf98a2c2d42efe6ab7066c6b7ab0f80f8a5c33a2ae30d28539e0abef8ada21b28ad225dc40531c6f22c4ade8a069ebc0e601af9b2a9ea2d99fbfcc8aea26658da3babffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW23 : stamp 4 18 W23 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W24 : Chart := (401,0x2ca018f8126ae3ba4a86958efec4abf8518a787ab2bf4ee9eb8ce2cc0266d02a203b3efb88af3d8611412a24a60e881d3a13a297088bb8f36ea1e62a22c89a22badc2c39aeeaaa092bbab04f896e9a22de6c8028ead1336e4b3d63f8fbcbd6348afeb098ef11c41aafb4e82280ff060aadc1cb8a2b8a02ea890af85eaaee2cfade54eebfc8db8217aba79ba2b26ad039fec2825d6ac4e28a8cadf7e23e6ea3ac2ef2396ef8483f9a2a22c12c9be61b66abf8acc3ae1a482effb713a6e3667ba82aaa7befbeb29b9efd8e0ea8a7f4fbafdb8a72f648b5c25b22922ffe0ab40b8afee2a2baf0ba90a96fbbea9eaabecae92603f91e566d01c61e94acac96b4b3eafab88acb06a300922e6b46baea1982b422478786faf0af228ba0b6a7eb2318a2b7f6bea1d22e7a81b995470982fbf4eeeaeea6ef02a6faea7ffd40290aba98a8a4a4dd8a93aa8f5247374eb31ba6c9e8980eada4122f5a36c6bd81c3a2f6a0b1feb2e912bef6baa6cab8ac24a2a0699dba8a2a7ac9a99e6a0af2a76fa0baba5738329d00f8dbe1a282184dc6e80b9bf8b120d507faba8df4f803aa00f4947ab2af7a39b92f2d8fa80c62aed83afa0df922f607b1aa4dc000e00ee91c9f3788e99a17a6c0bf77a622d82aa050781d7254f86a8bd8036b40fbb9aeb2e5658a63a2e0af9e8aaa9ef9604be8016a45ef7291eaa09357ae6da02f0730be0976e83802b71cb2081ca03abad8ae93f8b269ebf33a38b8b37eaa94a608386be2eaedefea8dae1492eea9f8220a9dea342c8a41dacae39222039a36a8d6accd2a90c41aaa6326b683c7a27ea02bae054af9fcb9fadee97aafeec2fa31ba1008202a2db8ebac309bca8268afa8883ce88a3afd7a9f4bf895f01a90bf83384bb89a8a9d5327d0aea22caeea4a87fa6f292f175135781cc4ab1ef08aabf2fe3b8fabae06b2f92b9b8ae6aaae843eead7ce4ce1838923c38cbcee6e6c7bbae38b26867a7aeea8f9fafe5aaec8bfe8e9cf8c4a5aabbd786a71fefab4d698e36bdcb45a38ab025aa4ea9ebd9a9fb5cf9ef28af6f33a02d8d31aaa1a245a2acce8a2a90beeb2b48fee63802aa2fa6eae9ae03eb303284aa3cae34228c2ab56b96a48aafad1204377bd2afd39923ef2a59ba7868b50d9bf3ae1a2448ca381fe7d42b3aaffbe8242aeae1a4a8eea3666dcacdaa868e2899222fb8e1a1ac06a654d698401ff208022ac8aeaad94fcf40a701df72ceaa7a8ef82a5eac06392aae6baa55a532b82e8ea9a7b00a6953ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW24 : stamp 4 18 W24 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W25 : Chart := (409,0x23a6768280877b4fa6efaa0c1afdabf7a9de3a222af2be794fda6c9a7eaf4fab7b2ab079ea82628cef71bbbd2b282ae9ae80f0a8a3513eef1c8a1fee2e15ebb089aa12b08ab2bb08aa680053ba2e507aa00adc80aa9badaea2e3a8e1a914e48d102a15819e8a8ecfef7d4b97aaac9cfaa49a450b2ff7b20d833c8295961a8a18af38bbaf70bba208b2a08db163aaa44e9b08f0e6ca3ef2b2caaa29ffa48eea7899faca8bbf203123a8bc2bfd20c83988cb1af98e076e16aeff0add4be0f098ac3a6fa17aa6a81ea3624f36caa5ab2cf3cca6aabb981c61e8130e7faa98cc278a908a529382a228a32490526b21a24a8c97d22ba9ca926d00ce9aeffa9722a54bb1feeebe228a72a08031228ae1e9a88e4a14dc367063b1e13ac7bb2e41baa3a8264c153b524a8a0dcee3382eaeb275c8deacf48abbe68f8a29a30371e6cefc0bbadb889be938a2fbbb7490baaaf5cae2893bf38b6fb8aab2aa22869951cb9a8420a6bad366fe299fe0e4ba7b380c060ace2a269ee68a66e52a32ae398280aebe1be1641bd36bf82bfbfa38d8aa2ae8038ad8c16eef65431d55699a4fa93aa3ca2e01f28a3aaaeea2a38ff318b5c6c87e4eee7a40aa70ee8f5982fa3088ddbbc2bab28f7abab9bad2ba6ae3cfecaa0aaeea2b38eefaa9a3ea1c63261aacb2977c87aec42a3be9a61bd3c64eb8c78e9b2eaaae68bac52c8a69ab4ae76c7e005ed0084efa8a730201b7b9eb9e372feefaab0e6f19a8594fe938f03aa8f34a9ce8cec3bcb7bc8b42a7c0241e9adbc682de27e89ee9eba10086a2a3ae6043d9e0aacbcaef3b8f29a30e822eeeeaa88301efaff1a3a323aabe6fef0283de6980ca28b3b8b2c23aa7af7c8676aaf998b49222fc3a785bd1c8602cbf0d12acab8a95fa09bd74c992c127b6383c2e74da7874483c8aaf88e2eff917ed4cdebabba33f389a40f22f348eeb320d289208e8c82508a298b4b9385e76f537308eaea6586cd96b0e3470eefe8e22bb9b6a2ec497886b98f9be5ec0fb5e9ec72682e9283a30afab4ca96a36d72c6f1b62f4d63f4fa4cef2cc592f2aa33beaa8b6e863aca2acf6bcaa983db26876bd12a59afd623c778abafc8aacc79f6a6d62b083e25b02209e9e89469fa638536aedaaf346f1bef8f6b2a2436b4a803275530068b2c3a8adffb3ad3ab62a271bfd08ed0110fab8a06fd6233e9ed4f89266d02eebb8bb2283aaa8288452d7a72ee1b5afaa4a8887ece33ebe4de84a39acaa86eb38afa68e28b03ae9eabd98ab2292ea8a53babead03ecb718bcb0a09acdfffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW25 : stamp 4 18 W25 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W26 : Chart := (419,0x33a2355af26b7f8a303edfa32b69a9aaaaf921287a8db0ebca8dda69aaa7636ba80d2184be7a0f01fee4f58abba1e9a32e28871af3c9b2f4641ca1e96942a8b18a2f2283b6ad89aa633a19bb2b6aa83f40a17c60ae029fb82226ae7893aaa9fa73df8808eab22232788a2bda2a89eef5fb8a0ba0abb587ee7ab6ce71a2c9f27e11de6f5bbfece2a7cea6013ce280f9ca2388a0abaa0e989a8b625bbb35ca93cb8b87e03ebbd8b327a37eaea9bc9de42ebf26dee99f198228e8103e8a3aecd3e29ca42ef7da5a8aea2ee1f8284a6a3d8f92078aaa0b5b08eafaa2b2f02bf8f6dee65891ae8a26efa0f282e87a1e2f92f29a45621fc82deacccfb482c80aca2c0d6a0af6aab8a6a8a5aada2aa2f27efa22f9e9224aec09e282b88d236a44e186a7409bb3a000cfab1eaa8301f697ee946e422d08752c8b8abfc129b62bbc4e4be08ab0af5c792b8e9bc837c7972c060cae283a8fdfaaa306eaea07adf38cda3efaec06eb51b4789b5ccb8792baea764fc6abda612382a028dcf69d6a449a90e280fe7ebac7d2a6e522a7f77d4eba33b22d6a72b8bd6529aec9b83cbe8ac0bbbc8afee4f3a54a2f8a2bb989cae9822a902726be4f9e22c4af2a2c0a982ae2698a6a2e363928ab3eb4acae016c0aba3baa0ae62ac988884027010b7773bd9bbbe962becd40e43e2fb9ebcb1f69ac8c339bab89f3b71dfca4a17afe2c99fbd340cc64daf72abeeb70ea2dec02abd2de32bb12eb7bb3a6b0ea7aa3e1d099eb49e4ab8cb8e56ba9ec8e8590f4e9feabe02fee53cac1229a340b621b0b83c90e5bae8cc3daeae7b0f22c23690b0aac0eab4239ba2ca36c4fe0aeaeaac8a2e6eda4e0d67a09a108e4ea3a6e1af3bc6523e9393a8aab04b289baa1677e37491818f1e40f8a4ef4c03d2eea22ea8ec11462ba0a8dc0283198a1af2026dfc6ae26f09f98beccbf9fe997aa29aa6babe296fdf024b3a29f0b2423e863ea36f20c508ce8a2e9ee4a1ac78a1faabc3a2883213f3a88aa28dbd0ebbcb832bac6929a7fe3b0d1a8b60a42ea87e6afcb297a4ae8ca729a24ba68ea504ac8a3a286626bb7aa9ce3c0ba2b20bfbe89adbe27980eaa6b1aa1f7ad9329d3ea6e68d2b712aae8b32ae27928f44d04b9f3beb78a82eed729b89f92db26e2d838eb8830ebd7eae696ea92eee768ab3c8f62dc98d32eba6e756a988afeaa8e20cc9fe6aa03a8580a0dec438aeb66b8f88bc623aca8ae2ddb0d62890ef33b4b552388b91a9e2364828dfcf92f3b7bebac287902abdb818312ab0749ccfe2bab623d6aa2ff63880b1afab02b2e99e9fee6ba3c919a8fd46f98ac8bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW26 : stamp 4 18 W26 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W27 : Chart := (421,0x1faf3cf666e4a0d2784ab41a0a889a2aaaaf562eaf8685a5dead8feaa82e2b02240eaa9de632bb2aa80ea2b67628abd922f45bd26b72b8facd20b2589660b7bb0b7a6a4b082232a82e9eea68a882a08682cbafa3dbfa6f733a65ab38e880c9d8f6c285377918feb6ce08aaa3aa6edce8dfeef04962e213a55a3ae7be91b2b7c6eb6a28e8affe80ab939f5e8133684aabf2833edcd2ada2e6788edbb027a0ec8efdaea2cae1b0fbdedd06a46c3fc59f9ff3a3aa2c88babc4808aece65a28e449686a8aa882db6ba2a0d9feacae2ae259903edeb6c8effa95736fbe19bac3eda6b0fe2fe9aabceba701aa0570c189b3eaa2b0cbad1563ccaf322f4288989aab38a6edbb65b9eaa31aaf3828e69e8e1b632ef98d88aa9f3a92789deb87dcca2a3c0aea8a81b0a286b63088bbb9e47a83b9cbe6340458ab6138a6fe90a26e9fbe6ab526eb6219189b71c28caa200b4aa8ea1f8be78aaeba616a3b8632e90a0c1bdaf5bed929a7238196fa27e0282ba8b50ee1b8e2486d1bacfddaa8eca9b6eee2e80ae9735aa98e98baaf0bab8fb26fbdabacaa2deef1208cab2e0f035f92fc6a8fe1122c0a86c2be2d271e0afce06620ae9db90bab463f898c2aa8ea078e878d734e64041d38ee836b82c74a82a02ac2d0986e0a4d62d6a44e1e07938e0bc2960c65f824e06b80b882e4ab1e6af18061a3d901609922a1b6ec4b4eaabf626ad482b0692aa28498d2be218c6caa8b2b0e008b1a3b81ea0a0c2a5a93c222bba849fcb3fbbe29aea3a2acbc3ee22abaf22e59c6b52faee8a3f39aba2aa3e71a16a29c36f92ba3c01f0bfd8f8060ee89cb271b2ac7bb06f6a0282089f0acbabfc9cf3f87a6eaa6b8439633ed8964f0222e8dd680dfbbcea9aa2ea178a69aea8c100462e8980be32d4ab3eeb18c22ca0fe03d3aaf3e8a522239aef4e8a373cab023ba7e2628cdefa3c3f2ce2f9b1acd6d2e3af3ed9f39a66eede223d8a8727a85018927afaa8ef27ce087546e81fad83eea3cbbb1a83e0ba3d72aacfaeba10d22baa2b8a310eefd87e6a9a26faa9fc1e2ca6af60b5ea3d43487cf6aa2e520672aeef8e3e8a9c23b7a4ba40ec5e2f306c3f8f3aef6ba2e76819bc6b2ea99a6aa28ea225da0892aee4d9e683a1af4b2ea422b6afde8a9b5af52cea9ea8029bcc0e9208ebbfd23e27acbe2badba28273fa8d8b025b016338e2462acb29a892ca9d8f2aa2aaff0a5e24bc29b6fae3a98ee1874dbced3a8698928ac234e4c6db6aa4fc8b47e1b0deca2ea2899916b8ecaae88cbaaa639d06edb85bae0ab62a7d36ea4e11cfabaea962cabc2b37bd521ca4a92866d8d2af9bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW27 : stamp 4 18 W27 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W28 : Chart := (431,0xa90922939c3ea98e6292aa806520a366aa8fbe228aafa9678f06fb8cf22bbbda2e3fec39ffce56e3da39e6e23bb7a83eafecbf28c0e263b42ae78a83eab0a85e2faab0822c2819c8ef66a231b24ae9ba1cbc38efac58efa35ec2fda2a04ab200b3acae2a184c2629f6ec9eb21a3af3a99e7ae28f823ea3fbf8a0bbaff76aa909b8e09e05abb5a2ba82ee84808bbcc9fc8bf48fadd422eafbce237928e9a387b6e02eea9ad8a9e6a92a8c63117e287c42bff099af8e5e8a398aaa8aee8889c0922f487dfa9ba86e28a50ac77ba6e2f03f8a0be00a87a1f84883e680ef22fe2877f2fc64e8ffe2ba983c68a67896a4edeac986a49a40aa64202fc28425f80d42a939bbae2b53d058e7bdd30eeea02aed3c9943ab170a742bbbe3c2ac8ef5da4b842a76ff3a6ea0738c3eaade25bb6c9b1ea88ab988696cdf3cee1eb0f020aa89e8a0740e644abcbf6a80b37c2aaac0aa9d38b7a7aab2aa232a67c30ece1e23c729ac7ef1a8eebba0c84fbe00aaa3990701ca02c2e9258c73fe6936872fb249a73894bfa2c87b1e6e017f8e49ecaeaa8ab239db1aa222f57a7e22def5e6c0baf2083a7f7a8bbf4ebe1d7b8d827fe6edabb947666bf61cfc23821e38e27f84bfdaaa3c00b932fce3fec03ca3d0b06da26dac590afa29ae91afa3af9aaeb2304eaa6a1e42ae11bbc4b86813ebbadd8ee3eaea9e2fb52ffdbe1243c9a7291a228e1be00ba2da3a08ade00aa2acaa12df2d9e08332a5debcc1498b2aaaab8ae2618864bb83aabe2e8a8e8bcd60a02a6ed39ec8ba80befd88e33936e9d3bbfbd22b05aa468bcf30bd3eb98ca63d823e0cfa9f5d208bae1c694a0984238a71007bb06ffaad26b2abcab839a7e3c8b17a2d19a08d98eaadae9e9ae30a7b02bf4bab02dcaa8ab52ff00298a7d5ffa7279083d7ec39a79a4f7aa326bb32e638082e8beb29f74aebd1ea8f80fcda82a02a8774ab2ffe9a980ba80c2241faa0a7ad4b0d6bfdaa3a04378a84a3ffc0af53e065a11880aa3a8906280730a8f3bf60ec22c8e64e0a9efb3a3feba19208ec8bb9e47bc35a8c3a076e4ed3e810ef68e9ac18faf842f0f8a6a2aa65b2e5cad23712eee23bfe239e6b6868366b0eef8f5b4910eaa308cfa0e66a7ebf29b81ecb5ece3a68c9a3afe7459aa2eb237a86766e523bbfa46eba4aa8396852ab687fe126acdbd2eeaaab39ae88a2a13ceba9ee287cbb23bde29fd70989a820ab2f8c56ec52aaf289c2f132aeeeaa06a0b72b86cc7be88d23a9db073708a1aaf8242caea86f2b1a8ae9bd9b823529a7a89aeeea9bb4b88e6da2c5bca6aa3eaa0e28ac8beabf638ac0aea48b26fabaad9cfaa3d6d9f11c0f5afa668924af8da1b2b137ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW28 : stamp 4 18 W28 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W29 : Chart := (433,0x38cd20fc162883897c61ae7ca9e321b1a5efaa2dcfa89ea328af4ae901d6ba39271034a385a6b8fefabee306ce962868bec8ebe3a3b53da51a7b8fbcf7686ef897e1a5eaf7b613d231de961a47ada61fb248b37a4197c7a86aeccb9aa7aa8eebb8322a127cddff4a84aa6a41a99a5b9f9eab2a1af2d83916afde20975ba28b03a2c2cbb92ae0927236af6aeaa8ea12889a1e598eabc5acab55a2a99ca78aefcd21bab2acb8ea6ab9bb2e8c25b249fba9ade1b67e6a82a6b86bc0efeaebbaa8cc61ca172a92ef0d3ad7e0122a6eeb690fea6aa16ba0ea1cb76ee838300b58aa68643cabdd3e7b8e10f239a3eaf9ae2b932b2eeabcbabe6e08c43ea24f49e9420fdbea2ebe784a3a683007a6ad2a3aa079a37a4a9bbecee34a312a60aa8b9242a9c289b4d638ebb286623c7bd0826144ac9a28a93cbea4aaae288c2d658e62baeba188eb3c3b602ee63ca68aea99e3a5199ae2b21b7ed62cb2e813fd30ee6e87cb327bfaba0eaf28b762c2e2b9d036adb0e4052e1b2aa8acbc8d5218b3aaa90e27e0664c2ed62fb222eb92bab7a2eaebefef66fa6da947b98288f82a202d699a0b8128b2aa12b9ebd07189a00aaa3d0cba50fae92beb1c42884a16a8db47fecedbca4f6a803c2aebbf6abbce6085dc339b867c23b682bc4d120971adb9af7d7b3f3be1b2ba080ad606b2daaf9ee9a1b9ae6a8093e604c74bf159a8af48a30cf696462fb28ae9aa1babba01a292cb6b3fc0ea4bb27212d8704e0eba02eb936ecba9f6380700936e2fafac194e79382b0a0e21b9c0a32a0ba21e7e4ccbeaffbadebbbaa9bbab1fbc8caf089c870dce92bb5232cab210c3a7a3daef50a9396d408ae0ee708b0bdb3c986feabebe2c88cba4a487ab11feb78b9ef19b9d2b26ecce902fa2229b7fe99aa884be8b5f8324aaba8278b24b0aa8e2b83be1a2b3da3103f53088b4ab30d892bac8749a0b3285bb2f6a0ed86b6894a2b88e6ba98ac385a38b8abf8ba2480069b9eb9b1aa8b9c2e373e02882c340ebca83b3ee8ebaeb08ef6a8a9baee9da7a39465f8af7be4e480822ae4813baa4d27ccac2aab84a6ab9aace0decb8a80020fa31bac948ff0872eea33afbee07b9ee0eeb1fadda92b2837aaf828d4be24af6aa3bdf9ea2c86aaeaf662da28aa27ac12e16b772ba796944a26bf2eeceea98cfa9208fa4b9a0e26d1b82a8e8c219eeb635a452acffa9efa2a2e32c4ad07a46ba3bc619e21cde8bffb0baa27a2a8bbb2b0aa28465738d82eddaf2c992c0823a40a19a9e89793ae30b9f0eeae3ca8ff6b6816cb812bece7ab24cb484b2abfe8a3aae429bdc3df08d14ff8aa5032ec2bbc8a2fb63a8a7296fb982862a2883bce60e0cf30d2e41b631fffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW29 : stamp 4 18 W29 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W30 : Chart := (439,0x880daa8e94c761ae33896c7092ab8b93ea609a8c2a6aba586234c19e2ba64e37428b7d3a2b3ec3e66fd8ab9eeb6a66eada81e98205e871eaadbfab27c125088e0ebaa92bbfb0223dcf0abab96006b48ab894e0efeddfbd8bfd6eb0301693aeba0923b715a61f36890abbef0eba8b814617faa9d3a846f2aa3a938d3cacfbea48ceaac26a2a6b6d2ab3a4a829c2cbe9aa52fcd23b3ec9bb447f8bbb08d8ac5ea7af8a36daee2a96323e0ba55844babe281f3a07e445e281d39702736f6bcf02cac2cbe451fe28a9382ae2fa8bce82b3a2ab9ab893a296ca8baeaaafd86c9ba5da088492aca3090bec0b8bf60e0ac865a82abeff24aaf8d8886902cf8ae25a8a21be3aa2b894dec24a9a8aaa79e2df00dd109d2adf2388aab409e1fe8e9a8cade2a90ab8939184aa3ead96fdb3a8a8327caea78ead2eae19cb2c8e02c9eae8739df208a58a237ec8729eb6e18b2abb8d8849dcb8dad65bbed6a8ca20a30a225e3be9d23bb26e3100a7aa50a7e8fb49c9f4dfa6a36ae66eaaaa06e2752f8a9faa5089a3b93bb9a9826bcfd8af80230826dea4e21263e298eca22b62ebe9a8056621a9b2fae8a7aaeebcbfa9022ccdee4dc3a2836a91b7cef08c6010fa2cdff38c6ca7f9a9b26b83a3839bd0c18ab834fb286b0a1c46028edcaa93b0b36aeb29d2f1a0f72837a20b8f21176a8bc223a48d18aaf78c0bc9298a4a97c2da308deee1a97e23eb94a2bc305a1ad0c7b823af6a0209b0b5fb0f7f6ca6cbbce71cb26a002bd271c8b2bdbe56a8f5bd224b326ae509fe2adabfeaea2ba29a499c23a44caebb8de8e27e098b8828c18b2a099726fa5aa3a2b20d5bab339fea94726a7b980fac0edaabf9aad9edbde6962b93338ab2ae8445038cda8e08eadffb3dc8687892b238aaa1eb18262a262522bfa7023da6a8eb208ed88ef286362cd7b49ee26fe36c56238dafa9f3af62aa8f5c9b8ab235fe38aab0613aa60eab13a3a292a6b696efbc564a27abe2d902758133629a32afc82a7a32e09aa31b8eba3d86bd928a7a271a16a737cd2aeaaefd7b187a20a9c2e16b2207efb3d96020d32d2a22feae25bfbbda2b61aca22be3bdbaba5a9ae2e1ea9a3e4b53a9a2a8462a1ee3c188fca1918a130f556db85e9a02cfaaac0341392e94888efcbadda68eae3b56bc2322a7bea915bab66b58a891ba2ef6fa20f6d3e51eacb9e8f18bdb6eaabed766f3e1b61ab8bb50b8a34ae1aeea1409bab3aab83217e8288ac139b0ca9bea801a0ee90d3be5a7aa77baa67079436be940bfeaa522d69188abafbaeee436c291803ac8a6f2fe483ec912f13a23ba7a8a88fe6eeeb23a1f99dadea8a1ad91e28828768edc864b8749a9fe72a25eec8ea2b4930fb20b06ecd0748eeb2e76567ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW30 : stamp 4 18 W30 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W31 : Chart := (443,0x3aa6684f9a8829a9ca999f8d8abe021ed59aa418ce00702868222286e36ae1f24efaee5be3e2c68f8b8bc9df86ea6a0aea2ce0e87ac46bb9aa2a023203b42f999f8209afe42ca8bcc9b0dd2abdf60e2a4b3a39c83a19e2aaaeecba22aebe4089ee62e1b48c92ac044f2a41d108a4ea623056bd6aaf02eb6a210ffbdb322ab1caca53af1a8c225607cab6678312ea2e03a892ae2a9ebf0c0b70182eeeefe28e87a3aa13c99ed54671bb422a86ee90b6838fb30faebbe8faac12c069acaeda628c28bd7dee165a73892aca2abe2268d6c4a2bd82400273e2fea9ea3b4dbe94526fed677ee06fac3e859afb3defbd281bae2892eaa2b2aebae2b9e3f274a889b9a9ca9a8cdb09aa4eb79862b226a2ccc6e42eaa60aa2f226d2a64fed70cb82e09c618a2ab2b8607984fb0ad80d88338be2da888ebedfc6029e718a8e0bca3c686a882492ab7c2b8eafa397ffae8881e29ac86aa0047aa988eba23a27888e99f588dda6f238ebf8329accbfaa3bb720b6b58a82aebcb12da283eec9fa00ba2f619e29efbe132cbf9d4c7b68c04b9ca299caa3a8448a4b2ab82b020a829fa0af8263e875f2550a8c1b83228e2a2ef4831e1cc9f73e22c9a16642bfbffb9238f5a3ab6eb2e26bfba6981cca4fea4a3e1e2eefd2626cab8bc3aaaa5ea3965027ea947eaa223e3a9830f3a9a67e73a7a202e3b79bcab7b39e8f99a980ac9eae38b592dadea2e9c9f00f80dae8a0c2ac2ab0bba7bf34c89cebaa8e92baa92626978e71cefbfedb98ae88e3c2bea4cfaea808c4ca36699eac62282484a8eb99f7a42a0107a58388c8ae57be01f2e8196bfa0fe828bf05732e9a78a2102e3a8e6234348f2aefed07da68a886c03aef36ede1fe94a7aeae066e5c7caceb8c7aae8f7a6eba1e9db23679a6866372f4a99e2badabf23c144f20eb2cf6ae7350aabeabcf1fe2dee9a71c74f5aab6db3e3872c827185eeab7fb7332a8e261def61202a97c1e329fb0638a9735c7a0abb082e892cd8e42b9aaae980b80a8f63f98cdf708ed3ba2867b6e722e72e627ed8c6ea68abebd8b8fa5befee9e64f13b2afe3eac0af500bab88ee9baa0e510a837eb7a9acaaa11dca6081179e8b70afe8cbb38ada60d1d7d4e6aa4e2e7ddf7e2aaa05e2ee00aef682abbe2f987ce50bea11dafc83bbf5511b6629aa8a7a1bfaed20eb87894aa827caa3a71eca80a81aec9db04b2ad8c4892a3394fe926a5dceeeab6ec8434ab89baac11eb6d9c8638294251029adea0186364ca86263ebef80b8daeabb339bae4a93bdf24fd2c7897e1eef36932e2e2a84a1d66a336a6d5ae89c5b8a81bff38aa45686e3ee8aa8b862b1aa7e20a6b68ace2b96fd3fbef8280a9c8c9db4e4a7841c80236173bc597b23ae326a2a23ab65e642e2bbc9bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW31 : stamp 4 18 W31 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W32 : Chart := (449,0x18db1da26f8eee1b8a2f8514c4ceb0f2498de0f112f88ca16bab2c7368c24f33f9eb9a2bbbb89689e9f7e7253a8d64ba6ad3aa8a6fbac8de20a0f6508e8831a8a2980aeba9b4952ca3c184de3a23ee8b836a0c9b2a3932ba56ae4a17f5a466dd2caf9b23ea7a02ddabe1d24c30f2ce20f8aa85ac39a42fa189fb253298acb02236b96627a87f9be35a6ea7ae87a216f37e0a904a29ffdacf91a46f40e662d882ac30340c3ea2f8ee5e141199aa8ebf4aeff5e45e882056aa26a14aa8a8a62ea4cd388e344b8e8fc25eb6e2769b3bab006ff9b20c0a3c1c8ab2068a13003cbbe67a6cc4db0866a089bed39aab482889b2c39dac0062092e2a22f36a330a31dfaeaaaf3aab2fed89239a883b2b3b83a50e8d694d8bba4fdfa3b2c2b48fa9bfb777caa85ba8d3afa49c28aab8626072e80fbe252ea489b7783a6ab8b0070a62ea279aa63b6baa421eaba966aa20bca4eb468ab2f6ba109a2aa2eaa792ac208d729aacbc3b210a28baa88d853b798cabcaa81fab7ccbeca94388083ee6bb03b8ea31b8a42026b308a3faed0ea03beaadb6461ac65f13938bfcb2968a2b2aa6a31becc18b2bae9ba3a296f2e46b63d9be15ccc084c8aa8ef92b25a5fe8a2febaeaff2a971c2ce68a28a22b4ee269dbfbfe08689ae875af2e5ac6822009af436a3b7b26a9719aa6ece1ceaa6a0a887e2915632a6fe7dacaaed6e2d8fca37bea69e2a8a8ae500d25e88ac7b62aa9bb6c862a8cfe09adab84db8073f0a589a96a4d3ee76aaa82566abaa9df89a8669a20e28ef592abb9aaaafae3cc9383fa4af3fa3534200263f63e81a8d5a8eb8acebae2872da3aa37ca8c8a8ace1a23be680e4ba092891c6beb2f90aeeb06a6dbe9ad869090cc2a1ba2adba8075eb55f23aa6bede63e13e7ae2f9a326745abae342de74a9c3ea6b64deab596a8a0aadac4278b9eb8b7ecc2ad1c2e25cbeaebeef8480f9feb3eddba8c1c6caa2815ecae689abac22b9c0ee1299908aee0b60e2ffed3ae206ef53889bab7bdac63cbca17a2b33eba4e06847a4ee5f5aca9b6a2a360ff9baef8aaaafb28c24b98c88e8f4a8b108c366e469b4b0e266be82bf0eb93728248f247699e80a2afc095885b4663a528a22c8611fa8fefdc8e2be8e86a4946a7f22881730b99fbae3b2a8068ea8c20956916feaa86ead222ee400132fd7ba8bac460ab090a6608788891a866a023be2812cfa93b00bc8f0f8bacafc87c8ae3ac9ff0ae09c188a62f3880cc722f90bfba5a37eb029c6bc68e619352ba9284b68aadfbe6db25a478487c0f91aad5dfbe8a8be82222b4c88aa8269b9a13200b6aa28702eae39f321929566d693827798aafbafb2a9ef071c2881ae6da9da33ebbb7278aabf3ad838c8de26b8b02d0a8fb27d38452263e82cc7467bb4106f69a6efa699a722c7ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW32 : stamp 4 18 W32 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W33 : Chart := (457,0x39ae86636ee4bf742eb02d3489aa4a2f863ad5dbaeb9ae3e8e9aee2089f530a8d1a7512bb7ffba8bc60af3a6f6af8e6a2ad443a28aaea02b22b42cfde45ae86228ba7818f36ab52abbfcb0beeadf1a88403e6338fa7bcb4b32d31fb7ae102a6823aea406bac86af27fe2caa66b22eabc9fb3e94b9868516ba9c226ba0a190929c1ef1fafb1eca92afc28a9d82c28ee7de4aa739eb26f842deee81f7aa0281fac94f29869d26996e33aa6269da58b2249f3a8dbb2ec0141a8e240e00a0612a9b3c801a3f2bba2419307c8eb81aa1dd29ab28f88b04be2ae03be54fe68a8eacfdba684ea362a88a9892273aa674d2ae8acb0b209cb2fabbce4b2ad060127a79337ab8a953e8e5a91faaa10e51e2480e2caad3ca9ba2a48f8264888271b307b82fa2c6ab2209baebb0cabfb0e8ff0a6a58abea298db9fee28abee2da38ea6aac98a0ca2fb6b70a41b3de18980b2177ffb2a62e33e470b35e8fb388fec82c06a2ebbb9efe2feba083e6b8d3b6b91bbaaad83d4a932ccdb2f73baa4311aa69a83a49ba23b1ea8ee267bbbfa332ed1edaac3ab68471c8fa6a16b8be69a2230ab57a06eeee2198a78893696a0f8d897c3ae227ac42ebeab98332c4d6e340fba0587ae4258eb258033ca41211ea6b878b2314e7dc29abbe93f676a338aae12e9b32af6aca7bb29e9acb3c8933e86c8d7ac3bb8ce3bd80e8ba50a7eaa37eb92223465329a0c63c255918d88c9cabb0ffa9ad07f43a228aa1baf221be7f0a3330dea69aca3a32cebea8aab38cabd5b89e6ecc8aabe460a38168ae7d8b9fb10d53cb6c1d215926a9bac1ec434942e970b918da6bff300ab988fae0bae26341f86b218f338b7b98684eaaed0bd9893b8b684ae26eca00930ab9aa6af0af06ab899cbaff3e99ec3e26fdaa4ed7b9a280818cbaa228ea4ce30b43ebba3a47f25b8ce9fafac22e8baffa69b9ff34f1337ffe2e882c83ca80fd9f9faf8fc90c26243da69c3846fde88678ab2273e8f8a28b6eaeafede633e3bedeac72aa96ce83f422abfebf8c922e0eee5af8884ba09c78962463f02e8eb1a7a8a6b896537d43bff943e068bf3cf7b0588bb8ece00c1438be7bf382ceafdc332f2c70aeab98c0c99a3e331cbe243a8e6b9a2ee2b9b7ab812eec5e13edeb66c6a8f0371aa03b9a33e16582ba9828f89e6514ab392848d02957a68f45022f8a28ab2c88332822dc8ab99ac9b3124f63468f57bb6ed0ab1788e2eecbb04e6a882a9aa9e34a1e72f67aba5aa6b0aead13a8234e2469219cbafee25e50092a24f9ba2eb23e88be2e889eadb4bb90efa2ef849a09a804a2b8ec8a48a686a2b8ef899a2010a2d3d6aaaefb3ec0aa2dcae9b4288a793fa42a2d1ac1ad0bdb7bab01adfdfb4aa68adfdad3fdab3a19bebc44ab6028d183e9267f3ebccfb6eaa6a422bb19efc2cac766a85b1c84aee96acd98bb3eb3ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW33 : stamp 4 18 W33 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W34 : Chart := (461,0x2b8b3a9bc34aeed49ba95063a82aca9eb4eb9dabadca2d49e849ac2aaaeee853ba854ba5894a42a26e4966aff928fb3abac0a39ff4f9c3e7d2a3ee6e8edca2336a618aea82adcad326eb098aeaebbcbe6ab7e0f7d9b1b6ca414a408eeea2bc3d9a25245a81aff2853aaa8cb8a2942233422baca9c195c5c4a70002dca83a2dbc8aca0ae57f7b8ed2296697ceafebe9e82e8b9cadca89de22c0fe98b32ae0a77dbaf6838a86a1ae3cab8caf9ddec4f725d854aadb3c86f7ead6a81afee3aba2b9bbc4b22628cef68bf75176ecaabbd054d9ab0a755e8bcbc749ac50ae843b88e89a2e0c99aae3802bbb9c52e43ee2ec2eb8bd60ae67293a5f62fbb0ba8763019f1fbfad2b2b92aecc2a13192c35809c42fef9dd10a8987bb22a843a9498874ec69f0b88bdabb41fa0a2acff30ace886b280d2918ea2a0aedcad6aa64b8ae60c79dbcdd9aa69c8bcf1eaaaeaf10e82420bd61ba7aeea25c9e34a2cd6b3ee472aaba2ba3cff88c8a07e8421aba72b992afe94c226da37b5fa8334cdd83f0ea2872a44a29d9ada18caabaa88c48b2c35e3fe73977e8e2abf06e92dbff2ec696b9818e78a3a97eaf488ab6a21e32e4a9a6a3bccae29b36dabb64beec88e7cbd9822532082cebaad3e1ba45178787b2026acaca8a8989a22c32b1ac8327290a8ba20bea27d601ea8c57a3caeaa8a49f88d8a32ee24a2982e0484d8fb5cbaeaa4bfacf2ea5d63a31028801a648bbcfa93baa2efb8ad32a02224e8456da78be8a6368936b2aaa6ada2ba7011843ebd8ba886b46e60988ed3e6da08a23387b2f1fb3bf9c08a1b1a80031ac33aea8930e0dc0a6f23276986faa2bb9e689f22b89fcaa82a78699ae8b8ad233a4fe8a69e21679e4beadea24a6aac4fb69baa0dacaf88b487a027caae2232aa2b682ce668ac02b8e160ad193627be4a9db9098b6fa42a60aeb99f0082a80aaa33628f2afb9e91cefe8aab9e3023983f9d7edabbe093185d2806aaeaea2d6ae222b37a863f24930f2a7acab89a72e1b83f163ae020f20bc87a2ab2f9a879ab943e7a6a283a42f1a626084ae488bb731af413a3aa66345a88303924b65a904abe1e9feaafa033c31dcc686ae88bab4fc2accdba5870feb2f9ab0ed4aae74b00ae2ffdac232a23c1ae642fb423e432a0c43a2f82891263fae01bf6ec84599a3f8e62b2988e7ab4ba8faebdbbb16cfae0b64baab2976554389c237e223af9e3bca82a4b7f6badf2c9b1daacfe22cda02a632e6f23fb6a3a2a4eaaa8e5a209a4dba2bfd5aae3c3e3b33b1ac55e6468d047466e603cbbf0dcd48e04a62a70bafbb8a03a129c1805e76aa8bb433b9047d28a28b32c9b82becaaeaef726be9ab923e49a1fa033ee9da8f7388cfb68bdba0f8f382b36da6efab5b2bdefbe086489b8cb202812b97bba47fb10ffef932a0066f372ca32aaa86efe3f79ab4af415e166b92babb3a0ef2cbffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW34 : stamp 4 18 W34 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W35 : Chart := (463,0x22894b2780acd6d2a9b174aeada7cfafabdefbe72f6ef8026b488bf929fa6b7eacb4aaa39014eee4e886a28d8a6d9b7be1f10a1b62a8734a1eccf0fe625f79e68936a8d2a8c822f3ac778a30ba8a20029089cc864cc8a29ffc1d3748bba40a8e9052908e1eddbe8e2a38b9320ffebaaef041bc7a43e28bda47fba61be676bce3393c8822f226a689b0ce0aead31a387be063cab391e2a46b0aaeb3ea763248e4cda8e19ae062e8afa585ea1738708a60884868cf92e8f35a8b3836a99a4f69e92dffa2a618dc5928183a5b93dbcdbf82aaba3f048daeab6a381bd1de6ae630b086e34fa2bbb6d28997f3affd3f3035b02daf99c6fa18e0297bd6ee5e38f8fadba075e286b218d9862416aac838efb586a62cab9240a57823a26fbee481aaca9af326aa992eb080beff3edf8eb15a689436238ec2c2b7adc608cb9b62af2b24acb181088e9baeaa8aef0f64cdb6c2fe2ea0ab0aab1a8ac437b68902aeaaaa66aa9ba48eccc0f62ce680cbef8440288e22a999efa6260e12b59ea2b321aa63d08681cebac8ab461a886abfbbf31e8d9d8a3c37bea1a23e0bbbc6e00faa9a826dd23b3bca107bf640a14ce5065adeea0c1ae1b81bad963d32e3b9eace0381949812aa0ae87e6da8afeb2fb8222a1f38adfaa60ab9e7e2fd7f9a2a0a63e16ba24270e821a2dfbaab4a9cbbac3e22eecab8aab2c871efae98469bef397c6a1bb4a620bccfc40728c28daca67e49a206a50083e6b968b1f92a9f4c1b7bfae334d2ebb9a62aa2dcbbbab1e7e66faeac39a386b18890cbd5ab8789ab69b9bb4ae29be8c2a2a6ee868ea588eecfb6e3ae1b8aec2a33048a070ef3929fe69b09efe3082b15712aa7aa801c28527fc842944ee9ff6a249a7b0d46abaa0b8f83ef83cc4dabb738b7f636bac84eba8c6a632ad23fbb35b07c8e0d993b7e8b80a90888232bf88eb21b26bb141463e9f2cb6128967a3ba7bfa8caabeeda250019ac3a7a86abaac7e4feda26cac3882f3be3aae8276e78302cc6bcaada6a2860c24e8ea3f1e19d8a8f246ed07ea3a3eebde8607a21e8c8af6e3a206abeea89b8ca85a0b19009b7b960eda3abeab349950227720b8c4838aa6e9a6a2ea82c1ae1b281b4ebd7ba36290b2c848ebe5a4f8eb0b60eaa9d83eac61ee888162caa52a6fced363ba9b840faab32aab4f6a4b8371f513271ecfdb1e6a38a2fa66ccb49c82b21ef29a23e36461228d5cf0f03e93bb801daa872fb37b6d23979898bacfcf82f28e96b8e5c48a4b0aba496e93ea378209f9b08bce0a63b6c8f8c9eb892a80ab8f3e0a84e156a2ffa86aaafe5cdceca27ab3692e01b46e2a02b803cc62af02429a788277266201a42b2996cc2bb48a18e8efa221ba219e25d79a36b89aa228dc2d09eb51783aad2ce77db272921acae96a0012bee9bbb2d6ca8be0f29366a00dbadabaab9cbba7fb6baffa28d4d3a5ae63e60fc9b0db303ffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW35 : stamp 4 18 W35 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def W36 : Chart := (467,0x329e6ccbabd99beb269ac9c2c206bccca8042db2658eb2623a2dfae4f1a03ab2ce963e0fee89cb20e9bbfb6aedd883399f22abb89b8b24af1a2a1a26abc0a1b4d603a2a84ba2a22e58a79f5f8eaab9c2aefe9b6cf264be92baabaa2b056e0b687a62322ea7d37936ea91fb8ca2baa37cb30b956993b7092e12a022a6dc689b6ede1ebe069cecf6a4210ec2fe7e4abab693376e1b877deefabd8ac449a8838a72eea7ac29d86537af6e574719729edaaf09f3b5aa62b6b2ebfaee019f95aa1402fafc78b9a9f206aa8be4b1e628f08c2eae06133ccabf72898b8adae7885fa3a801bb8f23f8a4c22a99a4ff2698286ea2efeca9b41aad81a38e23d2408b286a9ab80a6a88eecbc1eba36a3a210b62a5f68e617316fa7a92a99afeaace7a35292dbb3ddaa6ab82b2a36cea9e382e068bfeaecee6acb9ef48bb69c3b23bca7ee1e83c8905ac6ee3ea4eba8c86810a9d2acc9be2408d4242be9ba08d3a62fe832b8af24d7bba2f26d5a819362a1ef9a23ba0ec93030ed23aaf9722fdafa896ea33f0b4aed3f63d48b9298e6852fba20b30bb1abb882498aa39b8fbae0ec113b7cbc5f89a3a9a6e2ac0ecee8de8f120f97ea0f59fa001e2a827baab4d78c4d8ada2de2d2a19b0a32abcac94b99300422ba14dbba229db0f3dc1ebcabde8e3c65242c1a579a3bad2daf371ecac27f2631916dcae8ac1c2a95aac2a8a9b96cbc8cf89faba9f6c176c50efba2a230afda2ef38fcc92fba8cf142da07afee23b70a7b76b2a2a5aaae07af46133be4351bac9ca6b18dd82b0b2a28ea8794e0c4b68a59aa7f52ae23de34b22d6aa9efc031148fb7183a2058fba22968b1e838a29226f20a36aaacae0885468936a8bac2087f37b38a7aa0fa17b6cfe66ce6f03c0ecbd6b027bbeede298366bae202b979c2880aae269a22e4eccf03be4eac2d1ffc8eaa349eb2aae0ba0ca09193c3b7289ae82af60d8b02f59a8da4eba2a9d24dfbc9aad231bbb6a80c5b9476736a820aa2106fe261ad2bbbb8ac12a51e626e83aea38a1a9d2f8a26e878aa6aee3fb7baa4a84fa6cfcde2e0e9bedbae8f24a0b2cf982afa3a33a8ba5ad0aaa890983ca439dbcbcc6adda7e13b62eb429aae6aa29a1e0c03a788f2068942bba6b2edafb1f4aa98e363d6748a8fa2cbf6dae01216f8feca62a6e0cb2226fa891dabaec29720689e6f97d0baa3b3dd0b3a4aaeaa90026a02aec04eaaf9a8ead3a9822dbf3aa60db1484caa9fa1809f4e36aa9ab68ca7a612e516ffb3db6fec2e449cdfbbcecac6af0bb81807a3ca85a62c3fb29ab661a648aca85ad98318a35b87b50cb399aaaaaa26aba148b48af8a1d98c8b0b90a97ecf83aaab2fa1b288cab39a1bfaebfb693a226ca39dbc02a89adea8318613d6ddeaf8bc797ac33a79ebbe32699625cdbeb32aabbcd6eee330ac2ea6f5c1bb8d2928f7ab989a827e8f698bf501ba260a0803a622a98ae323e22bbcb78bffff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eW36 : stamp 4 18 W36 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def smallBank : List Chart := [W0,W1,W2,W3,W4,W5,W6,W7,W8,W9,W10,W11,W12,W13,W14,W15,W16,W17,W18,W19,W20,W21,W22,W23,W24,W25,W26,W27,W28,W29,W30,W31,W32,W33,W34,W35,W36]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma smallGood : Good 4 18 smallBank :=
  (good_cons eW0
  (good_cons eW1
  (good_cons eW2
  (good_cons eW3
  (good_cons eW4
  (good_cons eW5
  (good_cons eW6
  (good_cons eW7
  (good_cons eW8
  (good_cons eW9
  (good_cons eW10
  (good_cons eW11
  (good_cons eW12
  (good_cons eW13
  (good_cons eW14
  (good_cons eW15
  (good_cons eW16
  (good_cons eW17
  (good_cons eW18
  (good_cons eW19
  (good_cons eW20
  (good_cons eW21
  (good_cons eW22
  (good_cons eW23
  (good_cons eW24
  (good_cons eW25
  (good_cons eW26
  (good_cons eW27
  (good_cons eW28
  (good_cons eW29
  (good_cons eW30
  (good_cons eW31
  (good_cons eW32
  (good_cons eW33
  (good_cons eW34
  (good_cons eW35
  (good_cons eW36
    (good_nil _ _))))))))))))))))))))))))))))))))))))))
end
end KaneBlockReview.Lite
end

/- Source module LiteBankThin -/
section
namespace KaneBlockReview.Lite

section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V0 : Chart := (257,0x92a3882f9ab2b6cb5be08be8bbaa0a36efb7aa6623e5ad28bfe142a6b9b7d18c829f81e73eaa8a8a1027224bdacdea3a81dfaead46eec4684a8b5fa432b90ac8f0ca375bf0bde4970daa248ebae858b2ef8ca8a1666654a9a9eaa62b08b829c80c2bdb7a244aae83ca0a3666ae2aff32f5bbaacfa90fe0fd3a6ba9a39c6e3c1f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV0 : stamp 4 4 V0 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V1 : Chart := (263,0xa88863a1eebaa29622a991aeccc6b98ace882a9eb5b66bc9aee2e567863b684e4b8f600c452ab903b2ae0d86eadde4fe29acab6a2ce1eea0b9bb9ac63ea10b8aa873caf8a40ee33ce8be8a0afe1f82e3fa8a97ef1a9dae2dc5ae3a208aa200c503b9a1a183b668260f2bfbd8a32f5eecb69db9adde28ddff1d8a27786afebe5f62899af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV1 : stamp 4 4 V1 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V2 : Chart := (269,0xd9202be867836eeabca8b2a193aae8b06abe34facae1f101e902b13b3932679af96ea0d2e342c0f51caa366b818e0deab12afaa38b2ac0aec0abc8d36e82ab9fa803acce308aacbb28e23999ae58aa48a6ec2ebea70eae84f90cf236abc01b1d606e780ba2dff92722c7a31b25ca105a5ff8aa06baa30acfaa2c5b7adb8aefe77c32cea74788f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV2 : stamp 4 4 V2 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V3 : Chart := (271,0x30ad6c3a86e80e8f8eeb60afe8cf63f8262e8630205bc2c13aafceba2cc6fcaaa6b2eaa8cb6b1a22a6c68272c802f43123e8e71c6c8fdb0b856939ba90478e498a9b9aaae8a8ecd5a93548be96860ca1e9acc7803a8b76460a648d733c283b72b5b2a88bab2b3eafdf78c6febcfae71c28b1461238f733ce72ed8afe03aaa8b8a1ca79f7d69b03f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV3 : stamp 4 4 V3 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V4 : Chart := (277,0xcac5daa34bb8bbe222accfb8ede32bb22212e8075fa0a2af3d2858ea6be56a1eaad3e19b2e96a0e3ea6db36de0bdda6ac8283ef28216f86611ee994a5833aa88e89be48c38c2890aa89ec8aa26d4b18cef44338a646c2aa6c2cce2e88f1b977f93fa7a4a68b3ac4b28bfa5b70ab6fad083c2bb3e0ea031da65236ea37a8e9ead8e326beadfa17eac49b8f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV4 : stamp 4 4 V4 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V5 : Chart := (281,0xbb9079efa39848bcbffc2e62a36a3383aea77ecf526b86a8280283c48bd4ee35945879de0aa882cc2368caba0a78802eea98bf886c92a3c9b024b2bb0b673bb6f2aea06afbb8cbabb34eeb6a6fe732b4ba3b420f8d3a3883ccee9deee608c2e1eae9d226dd3d8ea0a987814d02ee08f9586830c3de6cb220a8b66ffa2936a72a32e2cbaa8ac18c2fbb965cebf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV5 : stamp 4 4 V5 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V6 : Chart := (283,0x2a3f81a2de889a382b33f2a6a2baea3e3dc38b08a84bef8eaaf66d6f3c34ca0a01a764eeb828d2ac3658666118aa8aa4807e6ef09025f98eaadfcebfb6bbd32462ab39a022af62fa231b83ea63162cea6afae8fceeb99e02091ab6b35c5badaa95422290669a69968ffe132e04a1bd4396f6826afeecaaa1cfd1ed6dc3e6eefa2a3b7a62a2c6f8ccbd2e1de3a6f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV6 : stamp 4 4 V6 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V7 : Chart := (293,0x63c078cc61faea5db32e82a8faccea81ea82919978ef683c0d28ec61ffde71aab94fbb89aaac4982e0b178cb509a66bff30a0ab6426a2fcaee2a2e8262447e3a608e3f6be10ab34aeaeaf12ab54ab2e2bc02e2a301767ce2a2beeca6b2602fa1a12eff36ac15e8960b1a3c80ceaad8bab19abb06bdae53dfd2849683aac2cd1938be58bec8eb9b2df62a95fbea039cc24862f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV7 : stamp 4 4 V7 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V8 : Chart := (307,0xca93a264f8aada9e2260d831828340d3bee34aba608baf6502333a0bdaa34de2e80aeae4ba3e26f2b89eaf2a9cabbe87cac66ee00ef898eb24c8958e88a34d6a76ff9ae41ab0becc622d0863ae7681962399aa1aa40eb9ea26f2d42e8cb81d8853bb8cdae00ff269b87daffe8db2fbe8da7a32f2aa0abfa18b3f912aa9a0e7726412efed43fbe03aea6804292c12880232f8bcaedf163b29acf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV8 : stamp 4 4 V8 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V9 : Chart := (311,0x9cc28a4ae8ab2e6ca1aaa2bb4028edea4b5a83fc8ba49aaa4ea684ebe9aeabb88abc406baed836c28a72899d720ad9a96f822dbf2a822a996eb32e22aa5bfee0e74317e618c6e22728828da32337262a8d2cd3632a38842a71242b4bbbf4aa72a67aa2dda67db3bb826de68b89a432cc8827bc3c63c8bab201caa8debaabceef497ee1bbf81ea9ca38e5b4afcf8711bb6ebb4b83a3aacfa0bc3999f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV9 : stamp 4 4 V9 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V10 : Chart := (313,0x3eb5e9afbab5d8ec635c8b82b1880ee39e9e0b524ecb022f12abafc885806a03a38223f6c485af3cfa983ef8e2882aaaf183aaa3969388aa3b7bacf2b06ea069e602c4ca46398db76a9a68996a15f38882bce32accd671ad08246ac65aa60e6f8ea3f7ebcc68396bff2c5ebfb68c6e8eb3ccab86eb08192a73282e34b2080898aaee30b334a8f460e4f8fd2fe4890b3df8d0238a980bbeaa9a4ab31f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV10 : stamp 4 4 V10 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V11 : Chart := (317,0x294e9261e1b9eaabfcaaae09b5aeb2ede22c95bdb0259e28a20ca3be475badaebbfb6ce2e70c490fc296cb0eeb98f8d268a909cfebee445a5faa02c2016570eeae25a8ea7eb2cdbcc74eb7d2fa6ab26af7ae292af5689b8d3aa2abda02baaa0203103864aea0b141aeaea8908e822d9bc8abe4f82839f0d4c06a3e86aafbab9eb475fa2a907a92ac471b8b19826b8a7eeb0b91eeaecaafface5e1639e4c6f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV11 : stamp 4 4 V11 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V12 : Chart := (331,0x1c9b64c992bd3fce2ceecc6162a07f4ad21b8382bb3af2497aeb3aaba7eb29bf4bc20aecbba902bcac608aa608ea6fa8ccaba3462eb2362a968b99ab22e6a226b1c8ea57bd1a5a924183ea8c3208c299f27288723a982c807688ab280069f4b0ca24ea891f623f3f37ffc8ac29e2733ae2303baf8ccaf3ae846bf842cbce209febceb179b4eb82ee6feea3fea2d02bf6fa6c3ca068f0a74e635789bf96ada3ca28dc07adc0f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV12 : stamp 4 4 V12 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V13 : Chart := (337,0xce9bbab67fc256fa703aefe0cbb9b46c3c6abda8e25e2eea793afabb18aea0e7d082c88cf89e288bc8fa9b7a822322ebbaf4d6ad96ea3a2ffced292a8f456e3a9b4b6aa803228ae0feccfa1a082b3e1ea6d22babbbb27d2ea4a7a294e0aeddea1bac22249ee2e4a8b2a304f8f2c29e9ee3f7ab68cf7c0aebab23223ce2edbf89bcd3a88a89c82c086b1eae80abbae387aff6e07a9e9ef2c2c30a8fb91feea242eb2139e67abba9fcf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV13 : stamp 4 4 V13 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V14 : Chart := (347,0x20f6eb887acec42329da936efe9ebeaaf668068eebaaabea242eaa3b83b0d0362b0c335e3e8abb5b96a68688962e1aa0fbba83081c50aa698aaec29ae89bad68f408cebba4ee4abce4f230598dcbe02028fbfad0e29d66986a1ceeeac2171ff98981027e1a8ff0af0abae8954a968fe9caf978fbadd2af05809069eeea4ab5b629987c2a3de0aaa8a2f03680a226480a78a3eef702bbafabffad21c77fbebbbceef22ce882224dbdf3d8ae6f16f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV14 : stamp 4 4 V14 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V15 : Chart := (349,0x98ee1b2e83e6bca5dba5da9faf07c3e1ee0edfaaa2b887483ba500ea9f2af24a3853e9d06323e9b887e9a9c366e79dd9e8e670aa989e1bfaa8a3b41ee9b98f968ab46e80a0c228ffbb6b70a94929a276ceaa60aab923c668228abb06abe8266e96d49e52e6faaa922c1a4cf24aad68e99acbf40a2aceaeb5e98dee022bcec8983a3229ca9e2c9bcf3636188f31d2a16ae3e8bb404eb2916c9e2aaaecb5ea0e6834bfbcf80bac1adf2f28f2e4bb88f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV15 : stamp 4 4 V15 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V16 : Chart := (353,0xeef0faaaa7cbaec7f37d2adb8462e83e7abcb4c72ad9b4b969be200aacfa75a817e81a94f72a7e1e0affb270c2c9d1ba2ce2e6280ae2aa8783aa6a2a3b5aeaa9badf8a4f32a83e0eb0d088eab5692ba4e6e4bd3da30faaaccbeea13e939b1a6b4ab2871efa88080ba1e68f22a5f8acfbcbaee4e2b3a6eb6c28ba2ea0826a2bd7ba49d86c422aabb1b4a2a76a59a48a608a02ffcfa446aa83da4f89a37c1bcfb6a7cf2608fcf3d23b39faac7abbaa4aeff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV16 : stamp 4 4 V16 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V17 : Chart := (359,0xb28aaeebe868ebbea0e727842c88b5c3a80d8ad1ae63aca0620cb7a41d41caf5c3e7a6b36882322280a22812efaeebefe9a02ce3fd5eab0a83b27f378608e2a8abdacea865edbeb3caeaaaceea7b8dc3ae22623c8ec7a40de9fa8a840a38a9c26637ab6d88e6eafcbabab82baa9a43cab8fdfa8b7ed07c33a22a7ca0efe4ce2a820f9bebafafbb61c22a4873322c973b6a7b6c4bec01804e3fc0361b9b33ea1decd18b3d4f88961d332a0bbafe829bbaafb87ff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV17 : stamp 4 4 V17 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V18 : Chart := (367,0x846ce7fa6a5fbeae6e6be270d66546e8aa9108ddf69cb160aeaa0a320edeaeeae5ea9a3da86a39f60aeeeeb4586aa960bfafe4adea423962a229a8a3204f8bc1c28dc3c2d2aa99aba2a7c0f0bb9fa35bb8ab6d034a893a66f6c31c01c03c2a22f398a17087ef8eb02ea8ae0a582a2bbbccaa683c7d8d6c5da8a5437b8b826e23c324ba9e4afbef468aa3801afabab43ac2a68b97acee5babbbbce037b0fbbb121a886ed88019ae9b704768527ae2a6ebfbb0a2ab3ac749f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV18 : stamp 4 4 V18 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V19 : Chart := (373,0x6f84bee94f50b566f362e72eefab509c288af9b9bbca0edadaa9e6e9228b4e052ab6b63bed2466a8a923beb863a9a1a3a86a1da620632fe29aabc9aa57b1868ac8fce8f4a19ae0041e2dfaec9aea68109e82f9a2cfb2aa030708cfac58c48be8943064fe2aac2a8e2cec0183abad9baac7a0440aac4b4e8b8e8dec6c0e31be98bbfd2bf273166ad0f6ca6a1bda73dbff238ade22469ab23b2ba201f4a8328a6a8bfcada1e8aa9fdbadc28c15ebfeb62a366e374a51a19aae0df6f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV19 : stamp 4 4 V19 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V20 : Chart := (379,0x5a7daae59023cbc9297c66a0e269cee97ce96efad853ba76de28f703434adaa5e7bef829fa1d643e0a1a6faee11c288268f6e60eaaae1bc5d7a8dbc2ee9922e2aa2b2bd58eaef828ed2ae8a0db33e77eba95eab032cabee3fe284cb3a6b0ae1a3e2a8086bf6eaaa8371eba18aee63a23a80a8bb38bc79bfeb84da2e7af3a2398ea39a9ce7d08e5aebbf43e2b8269c7d51eabb3e1b4b356d1ae828bee3a0be8b421646f86bc32aa3488aae28ac6ceed822a5a37929689e826085aae87a4f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV20 : stamp 4 4 V20 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V21 : Chart := (383,0xe28e6388aadb8b4d66681af0e220cabe2f212fcbb9a63fe9aa84b966ae4eb22aa29eae5a2adae1ab3098cb222b398e7323ab28a8d4dca3a12ae3e73e5ad763a7ee8f52c12ae88d02afca92a3aad33db9ba819ab7aa2a02a69f93affe88cebebfeef8c9abea28ec6a61b3ae7eec18ea8e862cea6a2cbcfe249dceb75c65bcea3b6768e4f26a6be31b6bcd088ad3bb2223a883a222edcd06aa4aedb2e1aab96ee23fa0eb32cb48ff8fa62adae8a307a3aeb8133e1fb0c23381e8e9ae9d37a83bf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV21 : stamp 4 4 V21 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V22 : Chart := (389,0x55823b68690fa904fba9a2a23e6898bc6a0afe8aa5a879cc4b22e82eae87ca9ddfb7d10c43b083bebd220bd72a8b679f0b6b5ad248b26e2cd3f4a96270b2a9a08e0ca7ca68a2c9bb9a806adacfa20161a6e85ab2b92f6b2af2f85726baaf28aa0220ba82eafe2270df7fe3a6a69e6be18b2e02502eecf8e748a8aad83bc6f86a94ec0eda3a47338a5e2993b22ac128a5a3f0b937ace62cb036cebf391a25d4087fa9d8bd28bae6db67a48cc69a4ff8aaa1f28a88c3a63e2a8fbe518aa4d2d2b76940f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV22 : stamp 4 4 V22 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V23 : Chart := (397,0xed8df2aa29b81488dac9c26ec3e3ab32e7d199827aeffe29f5e8242c61a268eadaeb0baaaf0adcab87d16dcb8af46eea05a1649a7fb9b6f3a62e7efbf99a1eb9600234621bc6df9e380f72cbc2deeea2b40ba286b3eb5a863cf8868c8a68b8373ea8b26ecae6629f83a888688a9229a4eb3a793aa00a6faaa86dec32a596a9ad38a0734261169ab5ec8fbee3e26a6a6a8bb2ed030b54fea21ef9a8964839fac9e5aeaea0fabcab826a42c7028a4e97baabb368881d3a26fb2a6df23888f88901ca93aa2e89daf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV23 : stamp 4 4 V23 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V24 : Chart := (401,0x143a8189b3bb6abe34a8147e6928dea4b2a924e5f5a2164a0bbee2e8db88a8a78a22ebc8ffa4e98e4f3daafaf37e8d5c22bbbe9fa2646142beaa9aa621aca93ab4a60eea0ef0ba4a81eee34dc022b46ba89a7aaaae84d88b9c5af001aefe66a40a001d9eb98115a04e26abab405aa5dcbd8c08aabaa2a98be34a2749c43aaa49b1ee4fa5eea02a0aa28b9e023eacabaf2553122eacbbaf7380c9b26bffefc2b1fd8f5aaa9deb36a82a9a88a99f3aeab5a4343f5e5f128f3e4ba8d686f6058f02afa7ea2b995ce604f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV24 : stamp 4 4 V24 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V25 : Chart := (409,0x70bb0f782ff2aaa76bbce08417eeac220e0086eea90683de995f0f5aae08acaaf22af38bbc8fc2a81fd3aba06d53aec076729831227e90aaaceaaca64707cba014ab2c83b39dc2bfae0beeb2a11aa4efbe68925a8bb06aa2e21d1afa2caa86697ae6372abeafabbba7627ba6d37caec6efe1807e2ee64eade07dc7bbea1aa00f3aeba0feab29cc2a7d92fe100ba874707e8aeedaae0ce323069933630cea61835eea2cb5db28ac9aed3ab62aafca81aae0e5a4ddbd2d348efb6c00a1278bee30591e8be73abe2ea292a4bf07f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV25 : stamp 4 4 V25 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V26 : Chart := (419,0x3cf0aaa47ca9aad20f5eaaa6689220d91a82608a9a30bca8eebeed171bfaaf08aa8db2bfbc3a9b668aebe97a2ea60abbba69a90b14a823402a62a62bf8ca8a1db0bafbe4221848018270aefcebcb04839aff28c598eba87aba84cfaefca88aac48f02aa8ade032a2223e634ecacef74b94cbbcdadebee80daeb29abfc84883efec3c00adeb8bee136c548195361effaa1ed0a8f89ff62a27b74133cb41f08f83eeaae46be2a39eaba873b8e69aae2a8cea91bfabb4608aabeacbde52a8f8533df1c8023d863afeb1a02dfadb860afe1f92f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV26 : stamp 4 4 V26 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V27 : Chart := (421,0x390112ada1ef20e7ba28dd2acc6e7220ea0bae36e2641d8ed70baeeaeaf2908f3422b8eaeed1c732b2ea9a8a0a26ebfcebaf93011fbb3c46bb6aa096e694df22a2b29acd84f8fae6ba22afa8bb06e68e0e0e8edb6be6eaacd2e8bc9a10cbe327b88a7e418dc0a2084880c06e498814b2a98a232bb810a9ce9f28cbbb6ea6acadb0f0ec2e60fe9eee66fb6eab8b188cbc2f3f26ec092b381ba6ab3182fbe5103cefaadaab76a0a8adfb6b37795cfbaaca6352e91c2babeabae478b980132a26afe0fa1636a3d9b6c893ee3b52ab1a9a3441d6f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV27 : stamp 4 4 V27 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V28 : Chart := (431,0x9ea8a4632e8e2f3eefee8f284eeaf22266e781a02abb88eca6e032aa92a822bf47e396bba728e1fbe6820dfa8baca0a26c2c4f9a83c900c9d4a487eace0a32d1697fed1283ec0779ca7aa2aaac11c6b2ea0226fdf698b88ba818abee8dbfb9ee682722a02f34d60a1eaca9118e8ae4b07812a20b2637c2ab8eaa88aebf84deb9cf983ede6234be6f38148aeb7fb2bc8720ce79208aa7860d26b0f9bf3d4f5988018d29ace4c7c37b1acbf9abd4286abe4a837aeb687a21ee629a79ba321e2edf88fba21b0d6f26762bfab092edebafe2b2ecb7370e9ebdf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV28 : stamp 4 4 V28 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V29 : Chart := (433,0x2531781ec78bde0ebe3a6234137bea6891697583a388d2a657ab177aa2a9aaa25ac692dabab04a19aafec2acd4e46aad32a0de06fabab2ed46e161daa2ed2a27be28d8c2ba856a802fa718b8efef7efde4d01ac8a300282eeba58e068c2f82d9ea28dfbd3aa9d6ca42dd38abbb968975a8688ab6cfa9d3aecd7da69c20a84aaeb7c2042ac8f4480f9ae3aaee9ac02fa259a208ba3d8c92aa23b28a3eb8071e30ca3aebab71a90b33caa60e08cf2ceeee90f54afba9292da56bae8e2ee661fb217e688c2a2856d20992aee2651322a2eff5acb83cb1830317f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV29 : stamp 4 4 V29 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V30 : Chart := (439,0xda6cca98ca60b88ee9aa6a8aaec2e4bfa5be078b0e0d6ab3b8aa2a3e8b2b30caccbfb2a2aa3948392e7a2b5a8bccb292a1a22ce2e12fa202a6a52a77d42a9a88aeabd279d820ae02eaead7d668079e3903c739a8fe8e99d08a18cde11babf8e036f8af6e2e908c01eaba23321a23a02222efba548d0df2b7afcf664a9beaa04e8880ac58dcecbede972c2183ac6487292caaeb35ef539d8628beee9df9a65d32a21e6a257bf60b2b932f5f683a98ada1e6a2f693c493aa3f2aba88fd52f6ade6b2ea9e3aa690e4ad65ef5aae4a39ebf8a3ee9aa88b42e98dfcd3e9f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV30 : stamp 4 4 V30 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V31 : Chart := (443,0x669a8feacc8a6cafc29b0b81a03e8bc3dfecc6a2a0e691a4ecdc63bacbc8b0aea7c0e87891ba903af49b8fe92a2bb03a3f25eb5cb68aa832b2c6b86328f4f3e8a182ded3fa82ca9feea0aa722e926333acb0c6eea6e4f1c79e8abaa08980eb12e64f2668b042ef62aa5ae89c6e0dae90e2d89ee0ae37aa251f9223a16a21be09890abfbca8384b0a6bef785bca67266de633ba5ffbadac79ef38e87c0aca2b4a82338e7c2f62def93fc4ba02e6a21aa2a3daeda80ab658fe1886de493bab0b8ce9eb32cd8a1b196a0b3b39cffc28a9e61e58a1a868ff82b9cdbee8a926f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV31 : stamp 4 4 V31 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V32 : Chart := (449,0x1be8132713b1ccbe9a7ab4ab2de69a428eed9ea9f9cc7710ce56ae22398f6b2d9aa648203ee6825a59a2ae4a58bcf3ca80b9d99e42300a3cdaaf22be83aec3ff54426cf48ea0696e1aa24ca8e40ab88233aeca8b0a800eefb6feb2accabae8e3c3b72b27624ab1eba8aab5a8aa28fbd639abd2baca0abf8aea5ef12326f33b383adaeaadcb2aba6beae108a0b8b8eb2639cae50b8ec42ae0e7c21ba80a822404bf38be69fa23aab9c3b04260ec8d8b5da86ada85f0be2ac5f1293ea202812afc82f2ac9233fe30b95467d98edfb8cabc61ac2b86ba0ae7ecabc90a7133749ea1f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV32 : stamp 4 4 V32 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V33 : Chart := (457,0x8bfa3afbabe8fa7eb13a652a2b41b6aabaa03ebcaa30cc29e79160a4c71426877c4b7acad5aa828b4808b0290aaa8c2efafa329e4a07a9d49a59f4e3aaa086b8b6bf89aa9aeea22d180d28773b0aef8e6ed2cba4992a2e37caca860ee68af5ebb6c8b12c30e13fa4622cae9f32c3d2a89d21539c9f282937a8bac6624ea21f16974a993eab4afd6ab468acac66f6e6d81ae838f3a8aaf4f23393c091827ebae8eacdbe2b8e790aae3e4ac1b8498b31a0ac23aaabe7ccaee0821e8580ac38ab18fda2e186397604291b52483f869846ab8ae60fafab2e44a6b742a61fb3efcbaefba7ebbcf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV33 : stamp 4 4 V33 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V34 : Chart := (461,0x30ee6aeeab80e4564b6430f7dbe86adc0acafca9efa1a1a220c6c0c882fb63b092e3b8da8bbec94cf5aeb16bfda1adbd518898b13b8227ba07dec4c2f78e857a8afa3a2aabd9eed9baaa06e745eabf8aaaa3dd3701461a8ceceaefceeea22baf2b6b763ba6112b882222bfe5a2882643b9c9aaae988a21728c6a1fba63628cb2103ae236a7f2aea23aeee8aeab8ec8a06014229d2bfaa8aafa007e34aaaa89fb98fbf2a6afa9a24df86a3d08e831ea267cb24bdcc940cb9f1b9eb34ebb0e95c8ffadfccb2b384a23ba3cc9093c427e0a0abedacaade498e38aac3b5702b0710e0caafea7ba02f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV34 : stamp 4 4 V34 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V35 : Chart := (463,0x4066a9fb2ebfff4eea297cb11c27348e8e0282f4b202d388bccfdeba322acaafc44aec43ea58788ef269ef6116beb1e8da0bad9e3dd71a68f828858eaa0069abab0c864ecb8d2b1aab4b2abbb0aaa36ae0e6a35aa41b42fc9fe8b8a932b2e6ab1527052b6bf83eaf7a3e78fdbfe2cb8f766300c9006223bce92eebce82b6b2bae38ea2a2046705aa2f2b66de8bcebd8a64b10eb42e2a1ab23fab0baee6a0eae0b689a8a178d1ebaa8200bbbd0cc29bc6b56c86e89ae0a9de4aaa3416abc72ae8d390ae658ff559bba8b333eab8e88bd838603a4e7825b8e81736845ec692aab5baaea2fb8e6300f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV35 : stamp 4 4 V35 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V36 : Chart := (467,0x6abac1c06cabac6fcab7388c16b60a29939b692e02a8dd12ac5e2862dfca0faa61e6402eddec9b39be160f988c800ff6d23629a39bf6a8326eabea1a8caaf356da2331ebb2987a91ee6ac8daaeee4e602eb20e769c4f4a8e3682bb1ffee38c93a87dcbe8af4c232cc289ceabe93b80aa929a14acae9a41ec78ae19b28aaaed9d2dd73381aa8afdc28a2c887fefb0ea6872e8e0e48d22a47bf256a4bbbab988f6bb59a2d87afa4326a9203aaa99b1aebaa7338e2ea86ac623682aa009d8d9a021fa96acce9da2153f47eab1a8bd62d6b49a6588ce70b6c6ad28c2a16b7098933eece78aba821808afb2f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV36 : stamp 4 4 V36 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V37 : Chart := (479,0xb024a082ac68cf62c42d80ac88a00882ac2e2f7b8b2bee8f22e43708cdb3aa3a4aa0fe8ec80e36aa8a9f0f1faea3ebb8c80aa736f8dca68d86b2f71348e730ab6a8c8f4af2e2ac82698abfc2f141727b4e8cf2bc481ff2e2a868026e89719c5ec26faa838b113ba2bfacc82ae268aef7e2a3f2eadcd197732c0c88fe3f2a2a6faad33be2c99abe6ee340a82deeb328b18c528ca764d78b6b6ae0c49e3a98f0e322004b68bbecd3298b2b2bf4bc88b2ef473a81716a2a38c96a8dde766ea1d8daee6befb4e4ada8bb22a09ca9bb1ae5e6ba2bc8c1234e63fdaab7e9a3a6a79e39814fd8db19830c63bdc3db290f521ff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV37 : stamp 4 4 V37 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V38 : Chart := (487,0xa8e04fba843f5ff00d86fe3e7c29da888aa2228a5ea33b1334a298d2902ea6ef8286ce6e2ea0aee0fa8ceebf5aec0794f265eda6b26688689522ebb68425af36a4ab8d48d28aaea6ababb39d21a0a212582362ce8aa8f73392cfa2eeb0ba1aac706faeb7ab3fc40b8fa185eaf3bee4a9fadc2fe9e5f6a6ebe0894afa2b6a1ecbe388aa9a4abb2aaa4d4aa8a049e7aa2faaa307daa0ba0aba2ff829326a8ef9fd332385302a5f47c92aeaaa6bffa87d8499af4b33aa060c3ffe631cc289222a2e9b422b5c20cae0aaeaddbf1aab1ba2f7b92838bb6bb3482ccc3a1334a26ae1b8632fac99bd9682b6aa7cd14bb4e20cbfa44bcff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV38 : stamp 4 4 V38 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V39 : Chart := (491,0x5a9a828dcaceaaaea6390b9ef81610109aba66c2e2a08ea98eee4e74cdcd2effa8bfca20d9eeb736ea9eceb999f9ba4bf0b22eaf9aa2817e9b8bf846ba22a2ae58b268ecbda0ff9aaaa26f316e02adbb947e8a3f0ae32be300cce8e26aae95a36988041c0f96a8a9438bbad6abe348322622bc2b00b738ec2a38cc82e68f932a04e2cf726373906bea68babc218fcb39b080509dd22f0deaa22b8f8d412ea22fe0b7acf358ba8e21f216a26bfaa8aa0a9ece833fd0ba7f76be708be8ece20c2becaae23b0af0aedec88ee8f8ba337eeac842bceb8affa6d98c43a0effc9fe91f3b7833abe85014209af8a0872afabbb9b8d86cfdb0f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV39 : stamp 4 4 V39 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V40 : Chart := (499,0xf88560ea9e1bbaeba8b7e2ab6ecff8ea88eb48e895d470aa2ae2c90f26d9bbbfaa7ade61b28b761fea25eb3f0c5a3a392f91423aaeeceac8833b8e0e8e6a028a016ce47888babaa2aae3b2c06ddac74e52bbbecad62b4fe9a6878212c30ac44b6fa8eaae36ae67972ebc888c2983b23342aca70dbaa8b4be71b1bebaeebebe1a42aa1e8afb806a8f31332e788689988ab63c22af22eabadef3a00df578212c2c6bdaa1a229bcbbfe60b03ced924c2a6aea3ebfeaccc34e9704a861e7bdf1b8e36c88bfdabfb7340de6c3a2a494a3aa03ebe166b86f16acf6baabaa8c22b0cd2af2ba521818ca95ef8dbadbf8a7bb2a6bcaababe4a8fa060d8ef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV40 : stamp 4 4 V40 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V41 : Chart := (503,0x280a2f046c228ac7ae22b8606aa2ef98ee8f233ee9a8af8a20eceaaf8f621c826066d0bfaafab04e961ea86fee128b82ccc400b364b92bc424b9b28bb6c9bd6f4a32068a09cde89c06e692eae38aefe9b48383a9eaaf0c84a6bbb344ac9b6629eb27e4a6eedb9c380a23d1b5639afb524aa736888a29c6efa1acefb3daffe83aea8b4aaa6897add8327aa175baac764b0c62a487c8b8ae3f1f23abc723f9ca007aae2e1dd4abeb8a68280b9aafe93bee292e31dc8ad880a86467f0b38b8c2af86b9a421da2cf422b0409dc79ad65aaa78eb038b45bbebeaf0876036c9072fcafefca02fdbb8bcfe632edea99ae2ba356db36ef29a933d201b2e197f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV41 : stamp 4 4 V41 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V42 : Chart := (509,0x91e28eaacb8feefe25aaba46a542e99ca2ccfb13a4839ba02facae37b8ae8aba3cf5d22d81aec22abf9e3daead470fb8bbe3f9eb397d8b08234dbe3e3dfa8b22883ca3682e92266067287a6879182c198ca282c2a7eab130972bdd49e3872a3c2a0d3eedaee488abaee96ae188a2982f922a7e280adca9ae0126472bde65022416aca7702640ba9fdce586b2b328b3d82bcc4ba28efeaad80eaa8ab2c4b682a67c3e90dca36c034bbb2a38786a88c0c38187c2a3c322132228a3962ec28d62acbed2f3ebc57294acd296bf9f3ffa9ea5358efa82fdabe728aa4cc2390e93afedaece33fb8aa21aa87d4a20bb9d6a88ce740e35febf46ebafecb8baed2a4cf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV42 : stamp 4 4 V42 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V43 : Chart := (521,0x35007d085167a36e98b0b23eaf9c0687966ac90aeebe13af0bf2a8ef4f39a8babba2a7a8de320caaab81fe8ebef88a1a6b91ab9ad89822bc012439d662af7bcb3b4aa062ea7a6a51e648aa2baac14242bc7ac8babfea2c42c28a98ab490a370ea4fc76f277d4f2867ab8baaa0e66d8aeeef82aca8930bf3268b22fbe16b8e6b3185ef5856f6a8a61eba32ac726af12c9bdf6cfaffa8c27b4aaaa8fb76d2e48236e738b0ae426f080bad8a82821c6eaaafec8a28f31204cfaa2ba852e01b3e2eb260ab4a6bdf2fb7278d70304ce63c889f9ee19e3b0e9caaaa8ae4daabb8026a8cb7a2aeebb8f86b5ba9a3bf1aa30fbefe488b7282d7098abb22e0ec9a72a3251c1860103f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV43 : stamp 4 4 V43 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V44 : Chart := (523,0xa293c06ac26aaa960e4678d0aaf94aa2bbb9afbb86c64db1b23dcc0fefebac388ba78926b8e2a6afb03de6bbb2a68aa9c7d28927f8d2fa8e2f2224a2dc69cdbb5f801eea2a6e9e3c2afd3c8a1eaf984aa23b6eeb6aaaea0a60aab236baacfda2b46827bb3860f586aac8cbb9aec17af8b2c9b26048dad6230ab994049e6ba8c0a801c850cf19dba6e95449cae43768a890022e8c2fdab25caa9ea8ccaa795b4282be26835b7acfcaab267aba06b1bbffb7bae7b62aa589baa4f8939ae687f8b6e3bab01cf1ae8cc3883e1337e3a9ab78de26892d288fa96b3baa2ec24efa6b3b8a62c92fed838eafaae4cd836a4a80683dabaa8fea6eb49aea5c9624f03caef639f60d6d2af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV44 : stamp 4 4 V44 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V45 : Chart := (541,0xdea3bdaba9ac4ee8d86a695b0ba7bae6caf3be60c200edcbb1aae722cb92fa0e5a0aa84ac077fef7f56232ea106c3b87aaa8bb7569ea4f56b2058ee6afffa9c0e97a49b514a5d3f3389fe4e9c2b1a8aaebc838bea3bbf82b8e3fb890a0adb9acb296528ea8eacfcb2ceb3c1f4ea2c9dc2fa2ff223ab3c71c9feba96202ee3ab4aa2a2a763d4a2ea6a08276e7e6ea4ba2eb74228aaea891282ab326aa3ef288c93ae0b483aa96ecbceecaac202c2f8f8adf4e088ae7e8a2dbbf3bfac789eaee9e4e398e0ae8932f791b440bd1f6ce18ceeabb3aad007e20a4fa8617badbaa68b29300ab62670e3bba6759a48ab0e1a1ba68e9722eba4eb99a043812ae2fb86efa6aa1f082f78c8be08f8aba9e7be8f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV45 : stamp 4 4 V45 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V46 : Chart := (547,0xaaf6c3adf866e2e8cd16fc89ae9bf2adbd2cab6d258b0f6abef8a00149aba385a362a0c79a08af6ff6ceea69f5a3de030e5a8dad72b859a02228a2aebe8cbb487e6aff708adc68c2e7bbe8a3c3a23eedead93aece8b233e8a28a1ee286554eaafac2013acd01eaa1c88b2a22aa8cbf8ac2fa8bbeba9fe6b0af58a690eaaabfb5673a1a94e7e8c21faab028db3b08f4b6720baaaaab1d3ec4aa0a3eb8aafeb8ea7cbdeaccab77e7ad894bef1189a20028bafab4116c2fa5b82a8b672eda8ab3dcaa8ba76a7c6a8bbe2a2dd788bc47bae2a3c4bb88bbbe6f97335a948a268a8ca4b420ac7a4b86aaed2fb6abc5ad384a227b4d2eabc0050bdabab6b0e80683ae879bca6ef8ead8ca3088cb7f329b9a6d6baef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV46 : stamp 4 4 V46 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V47 : Chart := (557,0xafaa1e2289200a8e22a9a2bcb78836aa88aa92c37e1ba8302768c2a72ee7968feb0b23bfed7606226b3d6280d8baab92b88aafbabf18c3ab97535ae6a5fa644fa8a7fb48632fcf8f020caea8619db02c92aeaeabd978fb9dee8fa97aeb2eac804224b1242ce301beeaae8a7868eea6ea6be9cfa743f19ea6fdceaa42c6bcb9a270fa1b29a103da80c1aa6ea2ba4849e8615a92b4ae072bde9b6d65eaa88a3bac0b316abc9ee2fa6eaac2c7adaeaaea053ad2020b5624488fe6aab39bb8ab88ebc3c9ebbaee28835a9d039aebc420adf8b27694fa3bcea016ee5f7af02569bf38d4afebebb88e6cefbe894d2682b36230278fea32f1aabc6d2bb66e79822212caa0b76938af88fa269d6fda6bca32b8b4428936b5eeaef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV47 : stamp 4 4 V47 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V48 : Chart := (563,0xe8a6e3ea5e0c0ed5ecbaba9a7ad2ab03aefbe1beab3b03da26b6ef63d2e8b00a03cae488da0aaea7e04349effc8c4bf10b3e0adad02c290fe826dc9a66f3d9ba962f8c891ebbd892c4cef47cc81c2fc72aea9acafa08f9604ace6afa3442c0202a6f4a957834aed6ea8a90faa5431e2a607f4ba28921a23d36f62262a384a2b9aeab132b4e3fea28c8aae48788284bbb9c93bbb7e0b225aaebdb2e5c7e23726a36c62e03c82ba5e342f2e1304fea1cb8ef3cfa53820ca0a7a2174c6006faa2acf5138bc0bfb8adaae639a7c08c920abc196d98bee098c8f369aedc2a62bd9c32caa186821da8f0f7b44aa089cfaa85214b3eaef1bd881ba870a45b9a3d32ea2b36b970e2aeab1aeaea34ab29e6fcbeaa8a59a490b5ba6a2b9af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV48 : stamp 4 4 V48 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V49 : Chart := (569,0x5a2e7383f1d8afa4a8a28ea045369aaca8b74424fbc363a265429aa8b3ee8faf9b6c5fadbe2eea8efb7ae1f1aea2afac880c2b6862abae233beaef8eaa1ac71a98f9d2b0b6a9d490baa6cea1276024da82ac98acab82bcab2fae1e368cf204a22288abe830dccdee540a6ed76a8bab3edb9893a10c3c8a7bebbab368eb79773a00a6b87e98cbee228e6a2ada75bafb07f9e3e3a823eae888e3df6b44a72797bfd62efbaeb6fc82c00a388dadb3eef8b228b3a400ffc8dc03cfaa9d262a402ec962a1eba2bacb2dab9acc9b28ed5306265efc6aaa0909da3b0a6dcbc9a07ca4afbcbafae333faea22c2a69189caea2abf4a0be6efb8bea2ea8ff097f8febcba6ecaa825077a662cba53006a9b8ea827451ee82b8b5eefd84b3936b7a0f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV49 : stamp 4 4 V49 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V50 : Chart := (571,0x52c7ee097e9cd2e9ef3d42b62ab6f28ade61a0a9dbbc4ecbd67e22ee0cb898ff6aad1367f3d753e7c6e0a392bb83678aa4fe6138fa29f2d9b2fc28de4ceece82f59e6081ebaeae84c28b28aba38e0aa2ba7a133ef6ab20a3836a8aeb5a890c4cf62507d0bac96beca3bed2aa439eab822e40c87296fba0cd81b92637bb957a8a808b40ea83f433283e02be5268be8cbad225be60f782674e3caf54bd49a8a24cae62669b0c880abb6872d840e33dbae820af2dba7e8af2c9ea1c20432a90d49ce1bea9a7296e43bb2bb270a2fe2ee5b82bebc7a96918ebbabf0c43bc5e28b8bf90b992de2acc2e92abd242af1ea82769ee2c2a0f7d2a25282a6221cee7bbc88a80aa23e73cace0dffcca0a17a8ac3a3aa23f6097ea8b29cce290ae3924f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV50 : stamp 4 4 V50 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V51 : Chart := (577,0xc3fb1cd8b3a5fc86993ae221db29e86997e276f0ee0894aa03df8fb20be5a8f0b196182d24acd80eea8a6008588b5b84d6a3aab8c9992a2a88182266cf02f2673ea4be64a8ca94b69b2aaf95db2a83efeeb7a601af67aae82f8e83b69a58a04b82033cf2fa2bbeafc71e3fba3c04ca2aee829acea4477c47666b486e26caa20478a73eb93e2a4eadbf22baab52e998abead8cb70abbe36be8bb0a6a68bb32b92452fb822e6c4a2222492640aecec2daeb2a840c2ebf3f129bebaf3aa6a83613cf15a80b83b2cf8a6dfea22fe107a2eafee38b6e858bfa2a83f4da98f03ee0bf7636a65a836278089a6a6cd89caae2f7949a4b980c542ecaaf0888b12c2953c4f5b8f4af03ae8f865bb4985ea0a636f79d38e82f8173ba6c83d8a4a6a9d80eb2df)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV51 : stamp 4 4 V51 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V52 : Chart := (587,0xe4fee94cac47e96da8fa30a92082aae4899ea8c727fabfaaa0b0eebcf3acf388ec2e6e8182a25b2a3eea0b5a26e3ba24011ba8ffa2158b9f0068490aaaeba13a9836f7d1da659a6a43fe18f2aea13af64d36121e7aabed7aaaf07eaba2baca52aa6acaaab8aaaa4d7a622b0f8aa609822e9fac90beaf86676cfaa76ef4cb4687ccbba2aa41aa6809af6b2c88ccd21c599aaac8bae9948038cc9dd3e2aac186bf11ab6aab8c3c21f94ff27aaad22628ffeb188eece27c952fa8b0a363b794abafcafabcb6bb71b8bb2afea31abeb29aafa3e43436902aa60aef7b90ae30e3fd16a9082e268cb20aebebb480c311b8ac052aabcee10002ea3a63f5b0efb7a6b12a3918a2e79bd82eca7a8afa1a1ebbebea6269ceedc84aeb3913de42be8a93ca65cad49eae0af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV52 : stamp 4 4 V52 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V53 : Chart := (593,0x6f7cbea2f9aec4efad6a820aac0aaf3ad719393b0a3a2a8cab1a898962bbeee29cbe0ad6b9aa9e992a0bb2aa8841fee8eabe97caa65a2bfa6f0eb83e72ab3ca2fb8634cbbaac787672daeca27af49df2cc51802e1dafc0ea20cc883be26a8a088890fac633ccabe1ae8a32e32c3c9c22e99f270ed0aeba66b8f6ac9a1c2ec2ca732e9eeac82889e24ea8e377b912fbe9fbee5aeafbe4aeaadffe30ca366bcea42b899698efecb723ad78a690a9ce2a8b23eaeb18a122ecdb3688c7872a32adbe4aba986339ee0c89d0eca22aa6d88c52aa08eed0a70900892e8d5be37fcaec6323c39fbeed5229ab3f82eb72b3caa1a2eaa7b02be82cbbaadeea44d8ea6aa1f2d8edebcf3cf0abcd6befeb7388d8f0afd8e3a2a5a2d39579b2bbf48ab07cb2dfff0caeca3bee86a3f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV53 : stamp 4 4 V53 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V54 : Chart := (599,0xb6cee6416a8002b68ecaafd9202606a98ae5c642eafab854668ea0acc0f22d56c2d60d7ee34ec20906a62ea7922a9968aae7afcc81c94ebebec89097e822fc90ebee31e8877a9aebabd68bc006a74abea0c2ab08fece038133562ad392bd0fe50f32e3732ab2a6aae7380c9fce59daa58ab8848ef2e0bfbae5aa82885ce8bca88e3bc332923cae6bad03f94581a28eefaeb9bca9e3336a8a8bcaaaffe83b49408a24cee3ef86283268e7e88f9fde91d878ba1befea0a3fb81c8bf81ea990a8bd84c36aab2a3bb6336a26b04fe58f283ce231324860ecfa90eb291babb42b2058b92cfeafe9f23c8e13eaaa08da22ce39089cebaaf08d09cdfa2bae87c8e22d6ae23e309569f53fa2d02c2875c22f4c9a0ff936519efaaa75794aad8f2566029caaadf97f2008a7116fb92af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV54 : stamp 4 4 V54 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V55 : Chart := (601,0xf1b3f1befbfa8a8fbecad2e0cbdb8636b288338ab882ae37ff7884ae0ae2efa8bbc129c8a833a99a37aaa20a89a234f2a0fab0a8b6c2aeaa8887e0eb979e21c60a9f6fb746fbeb829c0a953844123d8efabe6c60eac6aae4a81b466ab6a9ba8afa2f7bef9b3e2aef1fc348ea77e86e3829fde67c8dfca4a61fd6aa880afeec88168a9ebb8ea29a88c6a631fcaa50ac83b320ebb270f33b526beb562e6dca44efda023a68c8a92ba9aeb9e964cdcaeee18caa6df57f4b8adcd66e8ad792a7ca62fbc428f4eaa2a6f8fba2b3eaa9ee8b7af334e59b0eaa2caa1282aaebed8231018259a18828aefe316af3a8a56d42bc69bf1a38ccfaaa6d6a8f0abb4f6b072ec9b42aee26ad8b268f8cc25cba8bea3ae0ae4cc7af33bb388aa932982e2369a8bd5a38adaeacb8fbabef0f7f4ff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV55 : stamp 4 4 V55 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V56 : Chart := (607,0x6aab89b842b470aca78a72c3b28bcf8322b183af7afa6f9e3c2cae3b0b8eaa3aa67f32702cb2227aa6c340a26a9a52692ecca2e9ca8a0f18ef0e5a3be0cb77a963c6ea6a9ee1fbae6e4bb9eee3ae216f93a12898820eee0420290629aea58ad95aeaea6acaa78aefea0dc3abd9f7b3c226989e6698699f96248e89769e5babf3e9bb7bc993e5f36eb82acbef0ab3c6eaa82faefa6ddd4a27a0d8c2aebaa68bbf3d7be4bea8a79ae62b4e6988a7aa8a2beea0e82698ec032da882c936ad9832796f6a88ae6d84affae82ba9a6aebfb19cac4aebd225c60711fab42dc8921f28e207ae2bafdea0a3abaa0aadb2aa38268b23a80fb6a4b4fe85b0ecb99a2e9da7d660fca27b15782bf2367bc65636a66aa3babde4a7ae9786b8f6afb2ae690a262ca9a96f3827e87b8a165a74cb98eba3f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV56 : stamp 4 4 V56 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V57 : Chart := (613,0x6c230ce8639ab0ce39edc97aaaeb933eaaaea2aaf1cfaa6ff4890ec78f8027f7f9dadc36624aba24cfae7aedbba068828168f88cf6e8302394cbbefbeb896e0a8aa16aae0b56abc29ef09a2383b32832aa6a19df88b6788baa8de07976b8791afaab3afae7fb3eee0adea31ea8d616a82f40928c86f4ae23aca590ea36fa79a2c5a9292c75e33ab230eae20838881ecc895fe8af2821f32cfaeac22e5796aadea0d898b4c9c2842afa062fe66e1287829b582e86af23aa0c4b9a26be4a69c86c41e39e20698ba02fb8e0aaa2ab2bfab6ebaea597cb27825f98eeacd26b89fcd1f2aa23872e7d72ec1bf829ba34e1fea65ef8f0a6c8aebbffad1863468f6b8d9a82087cc20aaa9fb2afa852eee166668da9cb3f661ca83cb4881ae3bbac1ebf6effaaa668babbf6cd9ad6fd0ea8279ad42792f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV57 : stamp 4 4 V57 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V58 : Chart := (617,0x85de36aefbcdcabbb2642a54e78a96abf28e9b92ae0b9681af9e8caaac8e5abffd266ee3123833eb0cbde78e7a8ae6b4cd72b8eaebaa2ea49fcb8a9eb52c00b47070616008f8a0fe93e438a0f272791faa103e91a9ba2ae070a82c49e2e272460aa2c9b95ae882220afaea82e341c9a3bbfca37e4c2a968cbbbae402b6859a08deabba246fa0df96aa597fef8a0599ab2b3aeba4f62febebe3aeff2ababea23a4aaaa2e3fbc814f8eae290fb3ced1ba356aaabbcc1a8092e210eeeab9d68a284e62a8eaf3bdc103a38eeaaa5762ccfa08bd97be560662b2a80d28a160bb7ee9b18e311aba4c7236b0b824f68fb0ace84020656030a45870eb9ada8f81be2eaaefe8b629c0e2ba8e2a92fdad5fa3797216ff6329aeff4a99eab8ca8ba4c38e0fe28bdfd6aae38ad2e50e2466feff8ccbefb72ac4cf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV58 : stamp 4 4 V58 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V59 : Chart := (619,0xfcaf8a68584ab92baf5deaae24ae692aa22aaa88bca77813bab6dc89be6b3658affbbf7cdefb51a282b1ad4c28ade5e8aaf226f7cd9c72c6e9b27daba83ce09a6ea2ab6fa9ab887aebdaec8c2feac4d1460a46400229388af49fe423e88e2a8133a2ecc63afb22ea36884db9eebb38866a42c8fa8a4b75ae92db22a8c2b388940f9e399b36e13a0230a9b188b66eaeb23a622403b8635d813aaa22aab71c84628a204723f33abef73a981e8a0734e60e23ec86acf00d8c6b689e23e928ae46e0edafdc31f738d3beaadf80cc32be23fba2789e7b360ca6ac9b360fa90eb896d2245121e030080cabb2cddbadeea7d8efcea3ae2aa3f85ad28efb832a8a696388dc6b663beacf0ecb82d49b0a283f50aaa896beaeaac572f2ab9c8d7aea74866a8f98ebf77bf297ab02bfbe84eaa38ea08082bdbbcaf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV59 : stamp 4 4 V59 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V60 : Chart := (631,0xfacb861d04af1bfd4a6be8bafc0f3ea6ea8dcd2aeca81caa00a9da3bb8237bcd290eaff8edcb900802ae804a7288a32e9a83ee34cefa513ae94a8ea6ba2ceabc2afbc8efcb2cb5ea4c9ab6907ea242a22a226ae18263889bfe0220e88b37ca16b5accc90292d98aabaebf22a77ae73e83e7faaada13632ff758ca838e608178362923ef3c0ab287c82def328ded84e2b8c0ab7a040a43bcfbd49a6458baaac442b95cea8a30e411a6ee0c8f3a18cb8927aac2883c2ff092be23c623920807f87ce9847ea66621e8babb7a69a32ea72a27aeaefbed8d28609d8db5b60b876a88f1365ebfc8c272c1fa732a32a603ff30c3abcc4ae5fc2bcae89fba2cafad3ee7aa8a18ba650eafc16aa7dedf22a8937a44dbb759109bc8acbeea5838da322cbb2a88e01be919e9bb788cdab2be2b08abedae2a1dfa0ae04946cf9eaf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV60 : stamp 4 4 V60 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V61 : Chart := (641,0x39eadd2b75d0a22ee0d2bc3aa99a7a2ef84b8dccf4a2be8a23b6b80fd62da88789ceab2bb98ecee9d7ea2acd49b7cfaca01ed69bf024acbe32aa274287efa9b85f656a6aafb6fdf9be3075cc2ed003b9f4bbc2aac14e80cbb27a329502682a87a7a2f830db6a7ed2cac88aa6ce847a02b1ea9224cff2fc83ead2003aab523c83fa7b06fe2a2aa12aea9f938637089ebe1689bb2efe3a204da0e6eeaac62b9b9899acb77daaee2b4e8417a2aaa6ea8974bba994673c28edabe24aa2a2ae65a3bb299225aaf20028ef789e6fe90228ff4a35e209a82ee88cec28a3a7ec438b2b6a28f686251c23a72be959b448fe2cae1b8f6508e2884213af8ade3aaeb2a642a19acbae283023fa23eb8b060ea939a54b8aac7ad1cdf6ae288ffcf8caf7bbfc883dde8278b59e6b33ecae3b0ac988e0dae6a6a98bf28b6d0fe72f0803b78cab82f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV61 : stamp 4 4 V61 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V62 : Chart := (643,0xe6b7ec2e3ead70ba2ab94ac8a00b8ef0d60beb02cb2d53261682c228be9fae98e49bff821deae9af18208e64a4a909a20a93acfd2abae9b22d77466784a6e7a9b6fa6b64eba2deaa8d24ee61e2a2862eaede919a04830aeea8be3aa8ce06b354da1b21e99e3aa400fafae2a208ee24786a89ea2836a21e4b8625ff187508ade98aad2e88bfa3aab47804b2fa6cd15fcbee2fb6aa289327e3aa46184b752df8cb66a88fd207e4c174ba6e236cc6be6eb2aaeca00882ff3a50861abe3aaf8ca29bec9bcbc10780ae4628f5a17a7396afdda39202bf912b6efbbe100eb3b8da43a4a8043a60b9dab6becabaf12804b858e8eaf76d2b2b43af5688ebbd3ebf06f2ab3aca2a2a19362523c26b9eaee69b8a79a07f918b4f03ed1285aaceea856caaa80a9dbeadee923d7c303260c6ed65fbe5291eb8f14a99b18ae2ab52cea3e29e6b6af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV62 : stamp 4 4 V62 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V63 : Chart := (647,0xc6460b0ac2a8eccfaa613825c06aaac84fa7ac72fa42f3b728ac2c0881eb83ea89be23326ae2ba2c52aa818cb7fe28e84a0dabc12be0caa666baecb23c8225c88e9be94feebba393c3fac82db8c12068fd0ba0aeaec321ca056b93aaa22d26c029e2ad7f4ab04ba8a492834a20eeeefb220cffca68a0bae5d14e9388a6f8ee29ace2b27fbcfb0d8ac2093f3cdccbb6922eba682ecb3bc22652eaf851eaabe9ef96fe28facbafef408eea257628a3aca2d3bab26d3afcc892b68469ad90ab8aa26a6a8f87ebcf3a886da4190eab4ad7b9ae8032ebaafe02b16d6c4adfe00bf4b3ce2a834922926bfa28e240ec1229aeff5ff08f8613198ac28dea38292aaeaab08aa8ac9d1729923a8eba262fad5bb74daa85e59b96be3a885deb7196ab2ef66622af98aa3dea09c5978a973f6a60ff329a6fe18dbeb319578252afb98fdf2cb5f52139f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV63 : stamp 4 4 V63 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V64 : Chart := (653,0x2f82fa28ef2f2fa1b2e98aa9d98afea382be9a2cd89ada22cfea8918ecf0f8afa2be26b8ac161555af68acb8aababaaa9ea3bba2adafa1553bbc8d8e0fd9bc63e67522fbd3beaa9b38a6029be84cadee93eb8a3172c5a2ae70d3a2efa66822f5ceaf5ba3a2827e5ffb2b324d47aa2206ebe846dabb6ee0ce9ce48ea04a40db20bd2e82c0f0c7ab26a4eb2ad9903eab246a2bb594ceb0e4eae5fbd33a2962facaaaa2f22a3baeecab63c2b36dbb4bbf0a0ab9490bb2e256aaa20d89b3aa0a26aa784a0d28e68a13a811a11aa84a8ce90aa6aea965caae6062ae249076b7baf5f3296a2ab0bffc0e32836bba3e2856af7a483252bcba38face90ceec312ac2fdabae29eb63023b329a89e1b88c9ee7551bea9a6aee2aa8aaeeafba8e9fd2aa1055218fca62ae2faada0b9ac089bbfc32f8e98d87eceb292ebaa9889fbc8e7e4ff6e2aad2eb69e2f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV64 : stamp 4 4 V64 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V65 : Chart := (659,0xfa78aa27fc3668a6e8e8afd238b2151da8c3aa707ba5823d2e26e77c4a42aee5209f8e89567a299c22ab0c409cb4a840eb6884b5ffcae4b4a94a90ffa6be7eeadb342d8ae79a380a2fbc803b30e66e38fabc86ec0e00ba2d6a7e02e212a01792a186e3d71ea82be24a8a39ffa2ba4e0beea328edc2b7aaa4885e6086ab3cf224e30d2bef5aacfa72a9a02f0b8b29fe9ccc6ca8b09c3ac86a2430264812a1ac2feaeaac20ae428abbbff38e0b6090270616b789b28c5e9a938c98fad6e9a5e20b8f27aadef5eea3812f436a96be6857a0dc1afb3a688a822babb4a0af7aeec6ecb13fb78bb1686a295b2d244e313a71f3f296ae54f4df399abe82a22b43b2089ab6a1d2ac6aa88743a8eaa3be2abe08f09e0e5eadbf0a4883fe409f4a885081be67d9d6e2209cadb8421fae71b1927a23f2d3681ba346ba78cad4002ad278ea8b9a3e8337ce32ae93bef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV65 : stamp 4 4 V65 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V66 : Chart := (661,0xfa605dea2faf7cbe1daa58aac5aae02ba30aa690a283fd2859af6b21baafb20a224c3a82cefbcafcaba22b63060f61aea1afb0c810adeb04aa6a38a2e59b635a6fa89ffd26f84bdaf2852e222dab2e9faa8bdf98f7a405a09b3fcaa2f42d24b232a8e9afe61a3da428c0d8af02276286d999edea4bbfb0bf968c0ded8a8a686ff2a1eb98a9c2e82bb3f2a26fb2c9a888cbab182d2bb9927aee4caeab13a04ec7f142de6aa26ea6a8240a7db40a64feae80eae6288fb2d3d4abb89c8b883ea73f2a3bb29a288a9caf1a3ea792ece8ca90d838ab1febf1fe8b9ccc39262270aa9c09c30a87f16baa9ecb662f03831e6face7b80e004f2a99a9e8faa8e7ea9737e60c3abda19e27caaddfa7b477b95f3e82e6aa04aada408d0eef5aea46a47062e63eaadfe8eaac38a78422a16aeebe02b6fe80d39f793a182fe56aa20eae19bac0eac0bb96abb6be8413bef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV66 : stamp 4 4 V66 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V67 : Chart := (673,0xaffeacf5fbc83a64ecba6fa17fd2a680d28a87af263ee8ba397a30c21efa62adf04cc12c213ac2ecada836a787eb384dfdb0bee1123e9aff98aabbe2ceeaa2510cea6828807be6aa1e39d25baaa91603876b2d5090062afb80b8cc9a5aa6e3ef74b6f2a4d8eb0b30878a7a8ab0ad5eb17ba5edaed1b3a08ea9bfae84ee22f6bb8301278b2aef2ea203e89a5a2dae8366d5e9afebbe8a382aae8a2d9efa4a6fb8a4aa4b92a8b03d0151965a8f6ca5aa0b8ea7f0aaa8c6acaab6c3ecaaabbb8f1c766cfa82b0e98b242ee6aea2a8361438eb3b27aa18aaae8fbc0a2e59ff8a1aa61ea0cf5aade2a96813b1aa9c4b2a2e43ae7e3ab0e889ca4daab7240c4187f2397430cbbee07d86b1eb6ea619c2c6aac0016aeaa87aaebf8caab9a3640efe0e8fd1d2af287a329bda8a69e212c208c00acf32eea16917a3c3bfcbe223aa28fd2c0d6a2db71be2fe8b03a39daa5e9fabebf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV67 : stamp 4 4 V67 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V68 : Chart := (677,0xe8ecf2eac7f44d63f6aeaafa39c2ae06c9d39bfe3ba46470678ad2d1bbb1a6eaba842b4b8aa28237ea8213fffc98e6b8faea172ac29da0a6c3ad0127cb446a8fabf2c93d992c388a39aa9db8ac6e8d21baaba01b888ea2aaa41aeab372cbabe9cf267adb086fd26a3bdaea4d2bd39ebaa3aed66e7ea216acbe28acdad39bebca32a6a68feb650e48c70abfea8eafd0dacceaeb62660a81be0bd19a06ba6398a562c33aaa483467213ea2132212c1fab23d764adc33ae20ac4db5ba0db06636aefe88ec4dabacaaeaf168d4a002beb83f2e22a9eeb839a88b82ea8f606fa6a72cef2abbf929f3c0bae8e3f32ca6d0f8b323bc9eaeb8362bafa04bee6efcc8f45aebfe42c8b2de8b88ba83b88696dc87d83feeb8b240a976509a382a4e8838a270fbaeca2f988bef313daa72393ae8a4b61caaeb2f0fbb4969e97212420ea6aaa8389934aa6cc6bbaafe2a23811a2cea2b8bcef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV68 : stamp 4 4 V68 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V69 : Chart := (683,0xeed26503bcee208b21da1d8118eefca99402ab514bcbbea3605a103a245a3a6fa80a9ebea78862cbbaa22a60a1a8f2ab7a37e2a22af90a132ee6af7acaabff2a99bfdbc2a4ab8300e0c6bd2ca1bad968a4d21a94aa30bef7caa781dce2eaecac28b2e2e01eb43217bb3a4e8aae7bee83a08ea6ca9a28abbe541aa8c3a8affa3a488aa22bc52161e95a23bdeb18ad4fe6948cbc8969a886e8a36b0c98e2487a3861336b1aa43fcf306e6caed2a252aca20af1b22302c6e6903ecdc0b72b8e7cdfd7c9ca98197eb08fc1be8a66a0ce03034de36afdc4b2faaa8f79cae144baae82adac7eb91f39eab2aee8f4b3ba64261ae01a2b7fd68f9aea7e8d582ead3aaa06ba19b4381a9289aa1e82da281b0178aa0a3de8ee8ce2ebaeacb7be2fb220e49fa23b7f72a2be2aca1b47b37abbb822dd7faeece09bb6a3f016e314b0063eeea8a101ee255d8a8fbe9118c1ac46ed42abca34466caaf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV69 : stamp 4 4 V69 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V70 : Chart := (691,0xde632ea8940a388b2a1bea2aa0ad2aaf94e8a622182e1ea638329e0a4e3ceeea89d5b6aab1bb218aeaeb2b3d8a7992396a35aab2a7ab9c878e9d8b9bc0f43854d6ed88cb25b80b1222afa8acea8b29b291dbaca88627aec83a7a0e2f8a3c0f46207ca2a734fa81bfb88b99ec6aae708a84b3e6aade08e56f289fc8b884faee58ef0898a8e32391ee7ecba8cd630a08d1dcbfdaa21a2ae07dfaa3fba215a8a6216aeac12ceabca6bb3eb93e06ea20b38ea6aa2ecefe8709abb6176a9a106aab6aeb960eb6f46ab9ea8c4880b137c88eada3ba1d626bcad890bec1baaf0cda9cf9c2b24bc1e9fe3b7b08bc13eab3cb99ec8aba08ef163e2f831634e5c7f8a2a1e6a288ee776d9e9bbc086a82a9afcb8bbf6370f48e06a989ce6d04925e1cb9a88dec7989aa6b6efe17e6d32892ecd3a6aaebf802ae4aae2e1cccefbb86f4f4e922967af1b685263b9f08aaa6cf4bb3afa1a6a9c2e40c8aa773a8f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV70 : stamp 4 4 V70 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V71 : Chart := (701,0xd282bdae4daae20ebf2b3aca7aeebb8c8b2b9e08c37befb0014ada9e2aaaae2d3a2a3b00aab2f616a3c98bcae3cb62b523ea37118ef280ff74feb9b34bbccbea62a3b194c9eb9b5c83aaa855e0efeab1acc9b6afd5039df5c324d88d9c16cc23a2ae3ec8e3efa768bada83bfe53b8d6fabbceef3a920838c6cac4f7e8ac0b8b6d0bed62a26c8804ade009b2ba2abeab122eaafda2f7e0ba0be81aee90dcb8bea33a6998d222892c68e0f964a88ea68c6ba88f02ca5b87c68c33288d87e77fbace8d1cbfe08ee0ea4e6e3ecafbe265afbaa6ea2f851aca00cc862e66cff083fce18ace2e58a82c828528a6abadaafb29cb21efa3cb8abc76aba3e8cf3aa6e629c608dcd9c032c1a88311cae3e999a4abbae5b409eea6991acbbdc080f7e72eea8dea13f9bbb07ab1d2aa90072ff624b37ec7efdac983a712f6bef00a2b7e282feaaa6a8a9a0441aafa63cd0e8a7b88cfabfa6b9a6a7eaa42aea80bedf396cf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV71 : stamp 4 4 V71 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V72 : Chart := (709,0xb7a7b2ebade910693e2bfba821aea6ea4faf5a4aca241ef7cea2a6e80c87da8ffae588280c0991ae713a9aa9288ae68a682a1ab761748e2c9daad8aa2ff8a96d8d92ba6baa28077ae037edab6a4aa818866feb1a2975322f2339ffb04ebebb23bb103ea266312e26aaa4667d0cb0549c0e0a1a3fe699a896e2a588601ca9b266ab8a6b99286cee23261881726cea0df02de4a383400f8faefab813f693ab8abcce946ae2a328a0f9a8e942cb2830b8c26ee62c8a0387ec608e9acf1b822a3be249ad8aecea7c7f20cfabebeca0103c2e5a825a81fad6220cd03766ea82c6ccb3a8ea372acf8403c85e3a29cb893be2b5a5a09c011b8586220afe32e642233af600ab76babfe54fef8373e23243d7f0afe23c808fb0a2aada365fb725c3aba3fe3d89929e9ee3be88eb8897a847073bb4a392e86ee8828abca203ab0dd58586884ebae9b929908e3a6aac3bb513a8a4a0eff5be2aba579aeab3b2c304cf8efa7e7b3ef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV72 : stamp 4 4 V72 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V73 : Chart := (719,0xbeaa88ea662f02ce290ba803a664a680af9e8eb04723724e6aee2bcf8baaa842e6db3dedcf6eab2fca8a889af788da1bc5eba15c0a9a2e7642996e638c882003a4a3d3ee303b6a9aa4bca8c69b7ae3b5a36cbf6aa6cba9a0ba1eaaacc24ab4880b5ea1ff2bd0a3abeaaa5b4fccbb5b278ca20dd2a9a524d3884682bde2ef2afbc2f628aa3b2ef3a7f609927688de79fb0a0a1a6acf2bad8194b3960ac3b4d0de628a20a9699ea68ba3eccd7ce3db8308820adf33eca068c07ca82a82888e7fa86abd82ca06a962b90c5a6ca5797a0858cfa3ade3f1e0e0eec2ac9c7378d46f3a2ba2e2ea963f6cfee6fb2e9b6830d978020fcb29806ad972a1ea88e1a0aefffb6e08f2aa4aa5b0881ea079dabab1aa5edbec6ab3be827e4b2aa2bc2cdadb0abde2a702ba382e0f65039d8933a2cc6027f6a9f0d51eaf49a1ec982ba8dcedaca6afa2e9cac2a82a758fbbb8ace7aea3b12632204aa8bdfa092b576f318eb5c3a921f723af9cbfbff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV73 : stamp 4 4 V73 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V74 : Chart := (727,0x8866e1f6c2ffba24c8aefa586a29a947cca3a9f1adb8774af08be628ce48ea0828aa477a8892f3b18297afaa3eb68caab22a063c00eb3684aaae40fec2c2b9e6eb52cb4a2a76fb6da2e84533b0daba448e204e5abafc0c28fa4a168b82aa234e9da6a8f52987b6a2a288815c57e3a4c0a2e80f9ebaa7344daaeb4d2daa8b8f882ad93b2ccf30c00b239a9c2dfcada99b868daa72a8aa3e3affab1ba6fbc6b2f6baa9a669fe9232afbbe99a3c2802ace334e3ff2bb862ceb2ea2e433a8a7583c7ec9aafaa6768ba826bdeea7e3a28ab2ee1eeefa2a6fa9a22aed969f98a8bce92c9e862e10857b887b6cce699b9a9aed681abeb95423aaaf8b4cb7b090b3f20844ccc2b7b6e6c874b8a3bcce027af2db825b0be92d59feab0b006ec54eef81a72048a2a93ab26b2a0f921ae6bcb683cbb10beaf5833aa048734a72bfa9d3ff6aeab68281a2e6cc8b760ead685fa95e8d33ebd4ab4778a9a4e8a2f8d708a87a3d0feeac907afba683f1a67c9f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV74 : stamp 4 4 V74 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V75 : Chart := (733,0xad0fee62cbd0f80cf76be8f0cea16caeae625b8eab0e8abb5985afe9e8e10520ecb8b86aafa8e7be8eebec8cbdd500a80fa2528e0788b282e4cf28eaff223a332aa0066888516df7b1e1bc6c8f2c29c894aa134bab9d4aea2acfebab1eea3cb78e05a77082bd12224ea7f8752a1f3a6f3c9431aa980e3f3a6ba3caaa2b90ab8a349efa2bd23b6acabf9aaea98e4c260aaf2b700ca47bb18edec772bab3eaff45aaadbae2a8ea93a986aa808aeca7ca3ab269e6c773e7beae2b227d2ec37ea3ac6edef908ea2c8e38bb9e2aea8baa44fefb3abf222cb8a80bb70b8006e6bef46680accebaa8abf9e7e27ce3abec47e9ea1ce7beac6eb2b6a7f489ab1208c3b3b2a1b3029f2af022218b7d462a11b82ad6eea0ebbab8b2baa5d8fbb134bb18cd9292ecd68a4a1a3bd6109882654ea222b723bafa86ec1a683ac924bd206fa0da005c9b998faae8ba7b9feab2ce8b8a53040e9edbfe4c84aeb8e0aebda437aeea830efd1e8be63a908f0cad36aaa59ef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV75 : stamp 4 4 V75 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V76 : Chart := (739,0xbab68ac3eefa1f6f82ea425aae2567a83fbb2e8cc26a8aaa24b339cc286ab92ea6ee62ad1419449ec47b08265934d10ba3d0e9a22eea8d613eb6bd7f28a92ee2b3abfe3eb3e5b488af83aa64c628a85a5e28a902a29f28c8098a2e908eeefeaab222ee1a5a2822a27baadaba26cb866aa8b86b2a6a212a4c1e075ca0180fb9abc20bfc8ecdb22ba22b828ccccbb492cee8aae0689b2ef8faed6e5ac3babeaa7fc330cdaa1e02fe1a21d7e2eabab4600cfb8898b23ad388fec8badc7da27ed88cebc0135ebaae6b3d42a5be70a5fe894668e3aaaeee6ca0b29eaa8aa2bc820bafdfb8295af88ddd3cb36ab32f8ce99ee069bf8be0801a9534a0c4a643a3e3b3cbdae32da967aee8bab26e67d6b0a4be276beaafbaf948b2e9918dc6bd2e74db87a0b08e973913bb39aa880f5e2aa2aafa2f6ea79b82b3ce6ae6128ceaa23bcb4d7ae10906d06690b748b910c0449a23ff3fa38ae69399836a02baa9a738d8f7bfe28a3706abf160af68f7a1eaba78ad3feaf)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV76 : stamp 4 4 V76 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V77 : Chart := (743,0xaaccebcf6eb62ba5cc8e3fea4682857e201ae823323888caa2a026a2dce7b12eeaa3b884074001d8f2ae4e0fcf30aaadc4ac269aaecd44da1f657dbaf63e8db8aeae6fff830206af66be236ecde2fa96f8a2836f9a00cce925bd9829aba9c123ab8eef0e83aa7a62f2a2a87629ad3cecf8d4283fd852916ea4e0dbc882b592a6ebeb2baecf73d88e58b2020ceeeea37426aea866286fcef86a397eb930e0c68baf9da7b4abdb4a3a7ac02e29648eaaafe3f3aa45be9a8af3ec9d8a7aa8a8ba10aa7e2aafeee806c7a308a7a6e0f9aa4b3a89aae8280e179aa692e29bbca3c6378baa73126aababc1317b80bc8c32a8eba3afeb2b3d0a2c9da90a5bb2182488a6c60d8a9ac6da8363ce3b6b22b7ae28a1abe9bb630c8bab8289ce06cb8c15b9f2696f8f68fa3e8ce663eb32bb61713daea2aaff9f88e73efa9242a5ac409daeb8229e4ddfef03b8a1e5fa3bd84044340ddb3eaba30e6ac83a231e6bf999827672cbb012b2582c34fff3a8990ea62ef2b9eb88bff)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV77 : stamp 4 4 V77 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V78 : Chart := (751,0x3aed6819642e5aeee320c6fa962a9d7b86b9a2a568eabc62fe28e8d9bb7abafda82fa6eae3eb46da82b701caaaedeeca3a03eacb048e7c331ba8fc2212aa98b220cacbf1fb7a3567ceff8afac1ebd9bd22aa908aa012e5cb1be482a54eecaae8ba8384ea867c87d26384a880d40abb9b3ea3be411ceae2e69beda86e64e1b32c8e44abada2fdfa3c9e5ff987f199ef6e047bd370ca22abaaeeda645a2a998ffa87fd2ea5bfafb28a280e5a29ab8081f1949a8b0f2ac863d2e82f81af48a68f2d36cce7b5a8ed1c0a4c08aa82e5b492ad2fbaaf0ea39b6cebe8c8a2a012b9beabfa62ad533ca240f7bacd0e288ba0e8c2ba9a6a9eee01a8826f4a46b29b9ea92a2afe8040ae3ae6b8aea019589e4d362d788378bf587daa9eae8eb41b685ab5a80e251aac18ba76ce88ee09aba8bba82307e2ba0ae8e9136f9caa30768bdab06282f855adeb25a7f8bf9fafbc506b2cf864aa2fab3ea28a9baef2bec88a96fa329bba924b6fca28f788e668ba3c132fefa0b60690869fe3f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV78 : stamp 4 4 V78 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V79 : Chart := (757,0x6b25ccaf49c7dbc699e36deeab8a3a8aaea4e0ce9aae98e289afffeeafaecd379626c0d423bae3ae8bbddad623a0a61008cfd4eba8a6583cfaa4abe71b628aaa263bcdf6ab900813bfabe2ae6a27b2eb36880a2b8f7e266979a2c78a67eb0f389e7636adca3473acfb881ea3acec6f822b2383ab21e32f888ea984fcfbbcc88428f8a0a6008f6432d9ab8ffcbaba40686face220ab56b0a69e02dcaf24d658aeaa53c394d4bf92abfe86c6cafb90608308c9abbabf6138adee8fe42af00aa70eecae8ed243fabbab9d806c120caff93c68aaeb38ab4d096831bbaa846907aa9834e86e0a20af132acfa6d644aeefdbacbac83706ec542a4ece83098ccffacb19cbbcccf23b52ab3837b628a39a9f2af589abde6613ad8e2223a8c6f4fa22f9787e868637a6adf2f48826ab6e63e2ba7aeabe35910ceb3a8df233eab826a03aba5abac3806b8aae1cacd0442b0e6238adcbf9ea6efa374c4923682388babfbaaebbd83f89aba8e85a4faab8a7a9bebac23ad839e82dc1fa9803b2f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV79 : stamp 4 4 V79 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V80 : Chart := (761,0x32dc8a8a5fb8eec6395f986ec42caf887956f1f9fea284b3a76c22826a1b220a64683ea89032390ab9ba30aaa1df72fb2efa9d64248fa62eebe930ba61a687aaa9a4f0d6b9808a23abe0bba87db8babc58aaa72ff19ae882aa7b3ffdb93cd326e6cbbaaa0c8649cbaa8ec6eca1a7cca668f8a21427af26e3c2c8c1888b94208a8ab8a1a5b4c8dc2aaa74e38aa8afa8f8ebf8a26d173207caa03c7aad160a3e1abc672ec3bef22f70feba12dc084162a9aaeeb7e23f3e02e235f13aac9af26ba9cfe60b177b21e6e73b2aabaa8a2200948861fbeb47b63aab69f627dae4a6e120caf2d70fed203261d76e8aff8bcfaedaec2a52afa7d8890e0b0adeece9024ce99c4888282a32af36502b8e822ac82a1e9a2df8aaa8947cc1abaea87a662c93ce9ff7b3af2c8eec5fb66aba818fbbca829baa1fae36bc089a7d4f0b8ebb682a02ba428efaa22eac165688bbe2ee37a91fbe06bf8ab5d33309cfe2c717a162e0e32822826b7a0d7aaf9b0b75c388ea960cf698e0d239eacaa5b9ac9823f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV80 : stamp 4 4 V80 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V81 : Chart := (769,0xd141ad3e393c9ca7fb4dfa2e9aab6abada3ababe1feb0be8f7d92a0ae9ca92babace5c2e04899fc0951042fccb3d8a3b9cbabafe08826cc8e718ca02a6a4498ab3a36e27b660290c92e1a898f3bda3eab6d688488f9fe1e208b070d86018a2b8bf4a8fa366a3380286c1e8a39828eaeb2f06532a02c086848a1a2f96fea9e36933fea2d58a46abc6bda029ad8e2b2d98a58ac61aa29fbaa0babec0a6eb7aa5e3f09a7cca3a8e00aa4b2b7ef6b62f8840a8a2beae3df398aae96f32a7bc2ef217617fa7ce3f32e39aaa882f87bbba6eca40cca27f6fa6e2f1fa00ece2a9c2a90a6e5eb2eb7a09eabe4eaea97aa429a84e88c3b6b9cad21a8e3def34fc4c2aae36d67a9aff28a3a4bc48284830e23031a7eaba86886b9e083c20823b262bb8f5aedb6b8003c8471b852e4afdb990c86d2bbb6e9e3b99ca1e688592522a23e62e3ab9841b3e75e8806bccc62d84eeebebcce6f986f8da25144818a8d800a384a9eeab2ded8af0a7c83a8bb0fab4feaba3e8aab2aeecb3eec1ba3a8883c3b78f1519f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV81 : stamp 4 4 V81 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V82 : Chart := (773,0x4be2588ae13b80f559620a0e3f28ce82cc2e12abb8e87af962626eba9b9ab8383f73138a884eae67611f1e9f6c0babadddab6e3e1cb204fca789a27ae5ab4692e9eca941abe79a386cb83ebbbae188a612a9894c2d3aeeea298b81a4aa8b3963a0a8850ee4f90beaa696cb96e1f98e5ea2299a007dfee0feba24b8e13cdba8e3ef0af6d20eeb374af80718e0adb9c8d0efa6a8292ea3aac5a26c6cc2ebe93828c3685a25f20fbdbeb8868e3eeaaab939a68f8b239e8299ba8af7b4c08764de45562410e80668085a3efdaa893ce833f8fc7ac29fbbeea3ec2c8aebcff53e42f0c76892868bae3c86c66a08be2ee2c29b6aee0c99cace5ec4219aa126baf07c2fa1aa2f9aa8d70f8a03eebf0aaa8315b8c37af1e9ca1b6db9382faaa09a5aa408cb0a3296adfa0a0cbc96feaea2c790c89a203a9c1fbfffb39a8396a92ebe04da9a8e3830aa1ef22b8c2a9e006ac1a7f2efd89ebae087a8a5a05726faa48ca82073b3d3cfb9a9ffa36266ceb2cb8aab31b28828a886e3b1a076840f09a20ab8c12aa4f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV82 : stamp 4 4 V82 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V83 : Chart := (787,0xacbeeaaa76aeb11a2bbeea9e2a81a29ebbef62f8ec2b277a365a19ae3115897a68ea5fed6ed2a6a9b89bae822e8348cb8c04ea100ca66306a6af6be2d221e9796a156a826d8a19c5c1b6ae0b0dd929acaab7e86e668ecac0c86ea1a4fcaa8fc7f9d7ae38a398a3a0bcafc81e28a97eee9edcd48a176bbacaa28a1a09dcaaea0968bacceaca368e075aaa19bccae2a0a82aa3098cd9df1fc964ae2cc6f8237832afb2e8a614930aab86390e9680fb7efab0babc732caecd5baa2ad086db02be88a8a3eae9229aaf6b8bccaa30ac685ce2aff48caac233ceba0abae2ea0879b0d36ceee038403e9f2faa66d222ce38d7fe5799a5a88c88916be39e1b3af9ca94eab174e833fcfbd9be92d5abefc994a1a86aa9bbb224ec0898b8faf3ca83b59caa8a1e7a8c3a86fa38ca28adef8b0a1ee29d18a9b836e39a7baa9f9389c0e4ee3b0c0981acd369f254e6d6ce43297aa7ab6f30272a9151ea4198fdc06da668aab88a9a6a7de68ea1ea93a3984506aa81a436e226a38f9b32bfafa83e19e3bdbaeeb6a41aaa63eaefabcef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV83 : stamp 4 4 V83 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V84 : Chart := (797,0xa3a094a6cbf309c7fda8a8eeba84862c28cf12ee3b8cbabaab8c40d2915afb323e37b3e5cb92e292a9acb221aed6a232d829d87daa22e99f202b863a0d866aaa2a1f6beb038078257b60e29bb9bbe5b9a285ad38af727848db85a5f692296b0acb1d3dace0c3a860ae8c2aec6ba8e025fbfbbee449ab83d73eaa1e4ebdaceaaf1bb8aaa3fb2ebc629e8f5af2eea4906a6e0fffd16080aa0baec78eafa90f88a6ae8637ac89202670b3c0027e6a981ad22aa6ddafd7cee0b3cf04bfeff8651e48b7c7eaa28a21340213e82aea687ed4b1078eaeaa55b83a1bac28bf983ba238a188a2e625083a5327028cde2639aa6a88a0dabbb86cbaa4ee480348aab5a2b6084eee2aa1bdfc328ae7ee3bfacaf1fbfa8e8eb5e5aba62938be801afeafff065adaa28fa688eb02ca281fca9281e9b4e292683b0f18f8d5c263ef92ca5c3eca1bbe8bb87e02a243d61960eaa6f4b2eee268c4b62df656a88e72ab869dc798272a7cae567a8b8a382a68e95a3a73a362aaf1483941c8aaaaef89f6bf21a8d6c62c0caafbceda8e39913aa87e094f6af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV84 : stamp 4 4 V84 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V85 : Chart := (809,0xf33cff6b7992e1be081bbae3ab9e36eef04fb23a702faf3e2d9e1e264e82e1a47e928ababbec92edf7e8c2f8e81f258eeff2abbc96acad8d7ceb8f0e0d8d633f3aaabb2a0ea81f2abe182d6af2a4e4d5ad3423a9abc96be6cc78f61a5e73e2f7e8729aeb58bcd828a6a78fe36c8e8c0c81420a9f61d2228ac8fa7393e8eab679b2a6a28ab4feaea08e846b8c59aec8489b2ef8686f6fa2e8ca2e6fa3ee82bb911f3c5182803a8abc24ba0ff1b27013bae8a29d83a1e8eaccb880362e00e0bebde8639eec826fa8d275b41e0338cba2689ba8229acafb0a50a663188acdaa8f4a389d3a8faa25133b0ea1fa03cea9e248284086e119bb38ee6ae6e2a88f2ef2f2d28ea3a895c8eac199a218e84aaaee0ee92a2b2ac22baacb6873bfc9a8226847a8b56449d1cde8c32ef87e2a879ccbc1aabc27cb2a3b66f1e52b839d2ae7c9ba8a7612cb194a4a6ae2c6d0abe3a49fe4e2aebfa2a236c885b0ecbed6998ade288fab7fabfc16b59bde798a2ecb388baeeba928a31a5e3ce427a4e9c3b6aef242a22ea55abb22edab7efae5d5aa0e7c87b3ae932af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV85 : stamp 4 4 V85 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V86 : Chart := (811,0xb6fbae24baf0b2abe30ae83a6aa3e027ef8e0aaafa0e6a2b223ac8aad3fcab8ae94e923ffab58aebaa0daf3dace1b8a68e38a2fa236b5c7901e92cfbe2e79c03af8eaabb641dea010a4aa7ca3d3fa28abb222faa2e2e2e66e3d26ce22c2be1a2655828b8fb6eaa3eb009e0222b792a88ec2e0a6e78e90a8c93fb322f865ec704abcaa4a78a210088ac8aa6e3b8b2ffc0b23f060ebf64929e0f4ecc8b0ea6e3e64e472b7d79cf9a98b8e833bad019a3a47566e6e21c00f87a9a78c1abab84a2964aa809d4bc5c2fbba26888927bbbe6818a4890cbb13c7a1daaeb08c7bcf6da40847e3f63434e7e8408ba328a9a98f8bc86c6a665e17a7b6ab5a889e5b5a93c56ffa025b72a18fa6a9e3a2fa99a9c1013e82f4ffcfa017ce128f763fe288cb19fc3b6e0a2cfccb7d3e2221ad14fe6aab2ffce96d4122a4ea2823b97392a63f2b3b7fbf663fea82ba7c6a82be5e051eb9142ffeae8eb24cc6a6bbf828b448380f262af3ec7ec6bdf5a8e96aac4aabae81baae66cb09badbf8a3caed9e672f6e3a1eafef0bdea220b2ba3f3cee12eae6a0aba46aebb2af)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV86 : stamp 4 4 V86 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V87 : Chart := (821,0xfa820ba8c32e82a892eb9c9bc90ad562cabbf82f2dffa86eabe0a89aaaaa6ee7b80b6a8f878e96abbea6c06af6ae73a32ea873cb3eea8a7a9d739afe9fc0a32eca4b3ba8f2faacaab8a8bfd6eea6ff29a920353257bf949223aebc0b2b0b84c283b3b3f7026b9dafaeb186ade618823bebeccbcf24f68c766bca6f0a310bfcb529b7222980cabbd92f8a8c104ae6b203eb42efea0b4a6bbeae3e885eaaa73aca392a3cc98aa80f4d2d0a8baea232cb8bfc80f9808b3e694ab38a97e2e21c9d5dfe06e6ea20a5814ebed49202a00a742c19bae0081a12ae2a60ba819d912b2f2cad6ae492b6e918cf1ddee8b8323baea8f0c280f1daec8c92e7c6f9a62baae089e6efefe3b4a0beef35be707e2fa0048da8a688fbe90cc2323a971adbe156f1a6eca672cd2a07ecac9aaaa639d02b8b2d0aeaae98a2306e6b7b78380ca4b2a48aab223819ef216743578a82be2feb6cafcf8aebdeba2fdfe6b1b9a62a48a9bfa827d8e7e8aae2a9368fa26e36bb6af7486eaafe7ce92cf8b2e49a6ff7eaaaa8cb0aaab6caba92f2dabff87609e589b989ab3cca68a26cdef53caef)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV87 : stamp 4 4 V87 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V88 : Chart := (823,0x2ac1a3d36adb325cab8e7c9b88e3af062e2644bf5badda965eac8898e8fc26adeae1b0ac2ba21ae258aa489e823b239afaebaae681648a23ba0cd062aebee9d9aa32eafa9aa6aa80e05bc78982626b631a2a1064e685ee87df0b6ea2f3febaa9d72a89ea82b6842b2efe2fc0db00c1f8ba4aae857024e14e462aeb074948303ea60969e2efa79aa99e8543aa6863edfaaa4f9edeaaff9e3afab981d1acdee3b851ece80e0e33e642220e0b9ba13f6eeb97f088b8f0a89aefb4b6332ea24e0819ffd3eea488ad3c0ca2c2bb0884234cd4ef286f8583ca8c0abf3dea80c4a43ba2376a0aeaad8a0b9a9c4b28aae6f20aaca0a167753b37e4b0cbdb118a3ea89e4808caaaf6acfaeae8a8f4ebbbda2386bb3549e9daed7aef6b87802bf346948065efa625b11b470348ebe1face5841b808b7abf2a2482f6cbbdca2398aafba7a6eb6b0ed2caf082b5315a2b122e322688868e14a49ef2fbdfeee77ea988eefba735cd0ba32a902192bfbeeaef836a668b8c0fbd02af06ee38e5f1eabcb238bda9cd89ba57ca88aa5aa4037b270bf2ac9bc82a8eb8136f8e6396a49e2f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV88 : stamp 4 4 V88 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def V89 : Chart := (827,0xce34aeaf9824e3aa64389fbe5a2616aa328c89f7648ac1beaa2cf9b36cef9e476a31da0abaaecf2cce66668f3320a2e13998e6ae8a6c8a8676a1bb0a4add4b8819d96b2b8820e2fd0e5ef2b3b8876a93ce9cc37cc8bea8884baeab9a9e73b382e42e2cb77db27a92b2f68abe2b022eea0cf8eae3820498b7faa08b62ac2d388ced28efa6f4ab4a43d22ae8b478adeb0c1837abfa8a318eea87a83cc201fccac3b0630ffaaa4229bea3d82efbcdf59fcb7eadb63ea8a2628cca78e881c622aef818e39821f73fc44900cfa2338a378836ac322aa9009509b72a42882a84caee3279088fd2b8c9362fdff33acea3b8e90a88abe69d7eeed664ebfee0670b3ca99b006c93de78efbd17a8abfe22c090fbca864edab33924e1be0f3aba83cb899296ca32a84bfa2a8810286fae8f90fbb370f2aab87a2a3cb27e826e82f70b3d6b62e8fcbeeaf589cebe98923888f829e638ca6e6af0e49b2e0288a2a68984ccb58da4b5fb4e6278add7fdbb6f9c964a2b0763e82772fc82fdefabb4b816e270e8ba833f8a86eabb4ca9032b888823ee3522b1feec8212ae6b4389baaa46f8f)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma eV89 : stamp 4 4 V89 = 1 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
def narrowBank : List Chart := [V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,V11,V12,V13,V14,V15,V16,V17,V18,V19,V20,V21,V22,V23,V24,V25,V26,V27,V28,V29,V30,V31,V32,V33,V34,V35,V36,V37,V38,V39,V40,V41,V42,V43,V44,V45,V46,V47,V48,V49,V50,V51,V52,V53,V54,V55,V56,V57,V58,V59,V60,V61,V62,V63,V64,V65,V66,V67,V68,V69,V70,V71,V72,V73,V74,V75,V76,V77,V78,V79,V80,V81,V82,V83,V84,V85,V86,V87,V88,V89]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12500 in
lemma narrowGood : Good 4 4 narrowBank :=
  (good_cons eV0
  (good_cons eV1
  (good_cons eV2
  (good_cons eV3
  (good_cons eV4
  (good_cons eV5
  (good_cons eV6
  (good_cons eV7
  (good_cons eV8
  (good_cons eV9
  (good_cons eV10
  (good_cons eV11
  (good_cons eV12
  (good_cons eV13
  (good_cons eV14
  (good_cons eV15
  (good_cons eV16
  (good_cons eV17
  (good_cons eV18
  (good_cons eV19
  (good_cons eV20
  (good_cons eV21
  (good_cons eV22
  (good_cons eV23
  (good_cons eV24
  (good_cons eV25
  (good_cons eV26
  (good_cons eV27
  (good_cons eV28
  (good_cons eV29
  (good_cons eV30
  (good_cons eV31
  (good_cons eV32
  (good_cons eV33
  (good_cons eV34
  (good_cons eV35
  (good_cons eV36
  (good_cons eV37
  (good_cons eV38
  (good_cons eV39
  (good_cons eV40
  (good_cons eV41
  (good_cons eV42
  (good_cons eV43
  (good_cons eV44
  (good_cons eV45
  (good_cons eV46
  (good_cons eV47
  (good_cons eV48
  (good_cons eV49
  (good_cons eV50
  (good_cons eV51
  (good_cons eV52
  (good_cons eV53
  (good_cons eV54
  (good_cons eV55
  (good_cons eV56
  (good_cons eV57
  (good_cons eV58
  (good_cons eV59
  (good_cons eV60
  (good_cons eV61
  (good_cons eV62
  (good_cons eV63
  (good_cons eV64
  (good_cons eV65
  (good_cons eV66
  (good_cons eV67
  (good_cons eV68
  (good_cons eV69
  (good_cons eV70
  (good_cons eV71
  (good_cons eV72
  (good_cons eV73
  (good_cons eV74
  (good_cons eV75
  (good_cons eV76
  (good_cons eV77
  (good_cons eV78
  (good_cons eV79
  (good_cons eV80
  (good_cons eV81
  (good_cons eV82
  (good_cons eV83
  (good_cons eV84
  (good_cons eV85
  (good_cons eV86
  (good_cons eV87
  (good_cons eV88
  (good_cons eV89
    (good_nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end
end KaneBlockReview.Lite
end

/- Source module LiteTiny -/
section
namespace KaneBlockReview.Lite

section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma tinyCell {H n t : Nat} {rest : List Survivor}
    (ok : confirm false smallBank H n t rest = true) :
    RangeSolved false H (H+1) := cell (sound (g:=false) smallGood ok)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet6 : confirm false smallBank 6 10 2 [(2,4,0)] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet7 : confirm false smallBank 7 17 2 [(8,4,63)] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet8 : confirm false smallBank 8 19 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet9 : confirm false smallBank 9 20 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet10 : confirm false smallBank 10 24 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet11 : confirm false smallBank 11 17 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet12 : confirm false smallBank 12 17 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet13 : confirm false smallBank 13 24 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet14 : confirm false smallBank 14 20 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet15 : confirm false smallBank 15 21 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet16 : confirm false smallBank 16 37 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet17 : confirm false smallBank 17 20 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet18 : confirm false smallBank 18 21 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet19 : confirm false smallBank 19 20 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet20 : confirm false smallBank 20 23 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet21 : confirm false smallBank 21 30 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet22 : confirm false smallBank 22 22 2 [(2,20,0)] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet23 : confirm false smallBank 23 25 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet24 : confirm false smallBank 24 26 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet25 : confirm false smallBank 25 27 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet26 : confirm false smallBank 26 21 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet27 : confirm false smallBank 27 27 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet28 : confirm false smallBank 28 23 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet29 : confirm false smallBank 29 21 2 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet30 : confirm false smallBank 30 21 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet31 : confirm false smallBank 31 24 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet32 : confirm false smallBank 32 24 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet33 : confirm false smallBank 33 21 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet34 : confirm false smallBank 34 26 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet35 : confirm false smallBank 35 27 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet36 : confirm false smallBank 36 25 3 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet37 : confirm false smallBank 37 23 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet38 : confirm false smallBank 38 30 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet39 : confirm false smallBank 39 33 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet40 : confirm false smallBank 40 28 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet41 : confirm false smallBank 41 27 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet42 : confirm false smallBank 42 27 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet43 : confirm false smallBank 43 31 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet44 : confirm false smallBank 44 25 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet45 : confirm false smallBank 45 30 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet46 : confirm false smallBank 46 35 4 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet47 : confirm false smallBank 47 31 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet48 : confirm false smallBank 48 25 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet49 : confirm false smallBank 49 26 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet50 : confirm false smallBank 50 31 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet51 : confirm false smallBank 51 29 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet52 : confirm false smallBank 52 25 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet53 : confirm false smallBank 53 30 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet54 : confirm false smallBank 54 25 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet55 : confirm false smallBank 55 30 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet56 : confirm false smallBank 56 34 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet57 : confirm false smallBank 57 34 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet58 : confirm false smallBank 58 31 5 [] = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet59 : confirm false smallBank 59 32 6 [] = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma rowsFrom6 : RangeSolved false 6 60 :=
  (combine (combine (combine (combine (combine (tinyCell sheet6)
(combine (tinyCell sheet7)
(tinyCell sheet8)))
(combine (tinyCell sheet9)
(combine (tinyCell sheet10)
(tinyCell sheet11))))
(combine (combine (tinyCell sheet12)
(combine (tinyCell sheet13)
(tinyCell sheet14)))
(combine (combine (tinyCell sheet15)
(tinyCell sheet16))
(combine (tinyCell sheet17)
(tinyCell sheet18)))))
(combine (combine (combine (tinyCell sheet19)
(combine (tinyCell sheet20)
(tinyCell sheet21)))
(combine (combine (tinyCell sheet22)
(tinyCell sheet23))
(combine (tinyCell sheet24)
(tinyCell sheet25))))
(combine (combine (tinyCell sheet26)
(combine (tinyCell sheet27)
(tinyCell sheet28)))
(combine (combine (tinyCell sheet29)
(tinyCell sheet30))
(combine (tinyCell sheet31)
(tinyCell sheet32))))))
(combine (combine (combine (combine (tinyCell sheet33)
(combine (tinyCell sheet34)
(tinyCell sheet35)))
(combine (tinyCell sheet36)
(combine (tinyCell sheet37)
(tinyCell sheet38))))
(combine (combine (tinyCell sheet39)
(combine (tinyCell sheet40)
(tinyCell sheet41)))
(combine (combine (tinyCell sheet42)
(tinyCell sheet43))
(combine (tinyCell sheet44)
(tinyCell sheet45)))))
(combine (combine (combine (tinyCell sheet46)
(combine (tinyCell sheet47)
(tinyCell sheet48)))
(combine (combine (tinyCell sheet49)
(tinyCell sheet50))
(combine (tinyCell sheet51)
(tinyCell sheet52))))
(combine (combine (tinyCell sheet53)
(combine (tinyCell sheet54)
(tinyCell sheet55)))
(combine (combine (tinyCell sheet56)
(tinyCell sheet57))
(combine (tinyCell sheet58)
(tinyCell sheet59)))))))

end
end KaneBlockReview.Lite
end

/- Source module LiteNarrow -/
section
namespace KaneBlockReview.Lite

def narrowTest (H n t : ℕ) : Bool :=
  decide (60 ≤ H ∧ cap H < 257*2^t) &&
  (screen (narrowBank.take n) 4 H 4 0 t == 0)

lemma narrowCell {H n t : ℕ} (ok : narrowTest H n t = true) :
    RangeSolved false H (H+1) := by
  apply cell
  intro z y h hz lim sep hh hp up l u eq
  rw [narrowTest,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq] at ok
  obtain ⟨⟨lo,ht⟩,empty⟩ := ok
  have b : 4 ≤ h := by simpa [beginAt] using l
  have left : h ≤ 21 := by simp [beginAt,size] at u; omega
  have right := short_four hz lim sep lo up hh left eq
  have g : Good 4 4 (narrowBank.take n) :=
    fun d hd => narrowGood d (List.mem_of_mem_take hd)
  have bit := screen_ok (m:=4) (offset:=0) (k:=h-4)
    g ht hz lim hp up hh (by decide) (by omega) (by omega) eq
  simp [empty] at bit

end KaneBlockReview.Lite
end

/- Source module LiteEarly -/
section
namespace KaneBlockReview.Lite

section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet60 : narrowTest 60 31 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet61 : narrowTest 61 34 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet62 : narrowTest 62 29 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet63 : narrowTest 63 33 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet64 : narrowTest 64 26 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet65 : narrowTest 65 28 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet66 : narrowTest 66 29 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet67 : narrowTest 67 27 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet68 : narrowTest 68 28 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet69 : narrowTest 69 30 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet70 : narrowTest 70 29 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet71 : narrowTest 71 39 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet72 : narrowTest 72 32 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet73 : narrowTest 73 33 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet74 : narrowTest 74 29 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet75 : narrowTest 75 28 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet76 : narrowTest 76 30 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet77 : narrowTest 77 31 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet78 : narrowTest 78 32 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet79 : narrowTest 79 30 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet80 : narrowTest 80 32 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet81 : narrowTest 81 38 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet82 : narrowTest 82 34 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet83 : narrowTest 83 28 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet84 : narrowTest 84 35 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet85 : narrowTest 85 37 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet86 : narrowTest 86 36 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet87 : narrowTest 87 42 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet88 : narrowTest 88 35 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet89 : narrowTest 89 37 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet90 : narrowTest 90 44 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet91 : narrowTest 91 33 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet92 : narrowTest 92 38 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet93 : narrowTest 93 33 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet94 : narrowTest 94 40 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet95 : narrowTest 95 47 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet96 : narrowTest 96 36 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet97 : narrowTest 97 38 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet98 : narrowTest 98 33 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet99 : narrowTest 99 40 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet100 : narrowTest 100 36 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet101 : narrowTest 101 41 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet102 : narrowTest 102 36 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet103 : narrowTest 103 38 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet104 : narrowTest 104 42 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet105 : narrowTest 105 39 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet106 : narrowTest 106 38 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet107 : narrowTest 107 46 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet108 : narrowTest 108 41 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet109 : narrowTest 109 38 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet110 : narrowTest 110 38 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet111 : narrowTest 111 38 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet112 : narrowTest 112 39 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet113 : narrowTest 113 37 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet114 : narrowTest 114 41 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet115 : narrowTest 115 36 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet116 : narrowTest 116 40 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet117 : narrowTest 117 50 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet118 : narrowTest 118 47 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet119 : narrowTest 119 41 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet120 : narrowTest 120 41 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet121 : narrowTest 121 43 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet122 : narrowTest 122 48 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet123 : narrowTest 123 45 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet124 : narrowTest 124 40 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet125 : narrowTest 125 41 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet126 : narrowTest 126 51 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet127 : narrowTest 127 47 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet128 : narrowTest 128 46 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet129 : narrowTest 129 49 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet130 : narrowTest 130 53 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet131 : narrowTest 131 46 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet132 : narrowTest 132 42 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet133 : narrowTest 133 42 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet134 : narrowTest 134 42 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet135 : narrowTest 135 45 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet136 : narrowTest 136 51 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet137 : narrowTest 137 44 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet138 : narrowTest 138 45 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet139 : narrowTest 139 48 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet140 : narrowTest 140 49 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet141 : narrowTest 141 51 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet142 : narrowTest 142 48 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet143 : narrowTest 143 48 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet144 : narrowTest 144 44 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet145 : narrowTest 145 59 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet146 : narrowTest 146 51 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet147 : narrowTest 147 50 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet148 : narrowTest 148 45 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet149 : narrowTest 149 58 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet150 : narrowTest 150 51 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet151 : narrowTest 151 55 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet152 : narrowTest 152 53 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet153 : narrowTest 153 50 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet154 : narrowTest 154 49 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet155 : narrowTest 155 55 10 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma rowsFrom60 : RangeSolved false 60 156 :=
  (combine (combine (combine (combine (combine (combine (narrowCell sheet60)
(combine (narrowCell sheet61)
(narrowCell sheet62)))
(combine (narrowCell sheet63)
(combine (narrowCell sheet64)
(narrowCell sheet65))))
(combine (combine (narrowCell sheet66)
(combine (narrowCell sheet67)
(narrowCell sheet68)))
(combine (narrowCell sheet69)
(combine (narrowCell sheet70)
(narrowCell sheet71)))))
(combine (combine (combine (narrowCell sheet72)
(combine (narrowCell sheet73)
(narrowCell sheet74)))
(combine (narrowCell sheet75)
(combine (narrowCell sheet76)
(narrowCell sheet77))))
(combine (combine (narrowCell sheet78)
(combine (narrowCell sheet79)
(narrowCell sheet80)))
(combine (narrowCell sheet81)
(combine (narrowCell sheet82)
(narrowCell sheet83))))))
(combine (combine (combine (combine (narrowCell sheet84)
(combine (narrowCell sheet85)
(narrowCell sheet86)))
(combine (narrowCell sheet87)
(combine (narrowCell sheet88)
(narrowCell sheet89))))
(combine (combine (narrowCell sheet90)
(combine (narrowCell sheet91)
(narrowCell sheet92)))
(combine (narrowCell sheet93)
(combine (narrowCell sheet94)
(narrowCell sheet95)))))
(combine (combine (combine (narrowCell sheet96)
(combine (narrowCell sheet97)
(narrowCell sheet98)))
(combine (narrowCell sheet99)
(combine (narrowCell sheet100)
(narrowCell sheet101))))
(combine (combine (narrowCell sheet102)
(combine (narrowCell sheet103)
(narrowCell sheet104)))
(combine (narrowCell sheet105)
(combine (narrowCell sheet106)
(narrowCell sheet107)))))))
(combine (combine (combine (combine (combine (narrowCell sheet108)
(combine (narrowCell sheet109)
(narrowCell sheet110)))
(combine (narrowCell sheet111)
(combine (narrowCell sheet112)
(narrowCell sheet113))))
(combine (combine (narrowCell sheet114)
(combine (narrowCell sheet115)
(narrowCell sheet116)))
(combine (narrowCell sheet117)
(combine (narrowCell sheet118)
(narrowCell sheet119)))))
(combine (combine (combine (narrowCell sheet120)
(combine (narrowCell sheet121)
(narrowCell sheet122)))
(combine (narrowCell sheet123)
(combine (narrowCell sheet124)
(narrowCell sheet125))))
(combine (combine (narrowCell sheet126)
(combine (narrowCell sheet127)
(narrowCell sheet128)))
(combine (narrowCell sheet129)
(combine (narrowCell sheet130)
(narrowCell sheet131))))))
(combine (combine (combine (combine (narrowCell sheet132)
(combine (narrowCell sheet133)
(narrowCell sheet134)))
(combine (narrowCell sheet135)
(combine (narrowCell sheet136)
(narrowCell sheet137))))
(combine (combine (narrowCell sheet138)
(combine (narrowCell sheet139)
(narrowCell sheet140)))
(combine (narrowCell sheet141)
(combine (narrowCell sheet142)
(narrowCell sheet143)))))
(combine (combine (combine (narrowCell sheet144)
(combine (narrowCell sheet145)
(narrowCell sheet146)))
(combine (narrowCell sheet147)
(combine (narrowCell sheet148)
(narrowCell sheet149))))
(combine (combine (narrowCell sheet150)
(combine (narrowCell sheet151)
(narrowCell sheet152)))
(combine (narrowCell sheet153)
(combine (narrowCell sheet154)
(narrowCell sheet155))))))))

end
end KaneBlockReview.Lite
end

/- Source module LiteMiddle -/
section
namespace KaneBlockReview.Lite

section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet156 : narrowTest 156 54 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet157 : narrowTest 157 49 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet158 : narrowTest 158 53 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet159 : narrowTest 159 53 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet160 : narrowTest 160 53 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet161 : narrowTest 161 51 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet162 : narrowTest 162 59 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet163 : narrowTest 163 52 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet164 : narrowTest 164 55 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet165 : narrowTest 165 58 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet166 : narrowTest 166 59 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet167 : narrowTest 167 52 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet168 : narrowTest 168 65 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet169 : narrowTest 169 57 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet170 : narrowTest 170 65 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet171 : narrowTest 171 56 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet172 : narrowTest 172 57 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet173 : narrowTest 173 53 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet174 : narrowTest 174 58 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet175 : narrowTest 175 55 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet176 : narrowTest 176 56 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet177 : narrowTest 177 62 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet178 : narrowTest 178 51 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet179 : narrowTest 179 61 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet180 : narrowTest 180 62 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet181 : narrowTest 181 58 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet182 : narrowTest 182 56 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet183 : narrowTest 183 51 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet184 : narrowTest 184 58 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet185 : narrowTest 185 71 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet186 : narrowTest 186 57 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet187 : narrowTest 187 60 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet188 : narrowTest 188 60 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet189 : narrowTest 189 63 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet190 : narrowTest 190 55 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet191 : narrowTest 191 58 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet192 : narrowTest 192 65 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet193 : narrowTest 193 60 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet194 : narrowTest 194 64 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet195 : narrowTest 195 58 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet196 : narrowTest 196 59 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet197 : narrowTest 197 62 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet198 : narrowTest 198 66 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet199 : narrowTest 199 64 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet200 : narrowTest 200 82 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet201 : narrowTest 201 63 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet202 : narrowTest 202 61 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet203 : narrowTest 203 63 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet204 : narrowTest 204 72 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet205 : narrowTest 205 80 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet206 : narrowTest 206 64 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet207 : narrowTest 207 65 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet208 : narrowTest 208 68 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet209 : narrowTest 209 70 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet210 : narrowTest 210 62 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet211 : narrowTest 211 71 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet212 : narrowTest 212 67 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet213 : narrowTest 213 68 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet214 : narrowTest 214 64 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet215 : narrowTest 215 67 11 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma rowsFrom156 : RangeSolved false 156 216 :=
  (combine (combine (combine (combine (combine (narrowCell sheet156)
(combine (narrowCell sheet157)
(narrowCell sheet158)))
(combine (combine (narrowCell sheet159)
(narrowCell sheet160))
(combine (narrowCell sheet161)
(narrowCell sheet162))))
(combine (combine (combine (narrowCell sheet163)
(narrowCell sheet164))
(combine (narrowCell sheet165)
(narrowCell sheet166)))
(combine (combine (narrowCell sheet167)
(narrowCell sheet168))
(combine (narrowCell sheet169)
(narrowCell sheet170)))))
(combine (combine (combine (narrowCell sheet171)
(combine (narrowCell sheet172)
(narrowCell sheet173)))
(combine (combine (narrowCell sheet174)
(narrowCell sheet175))
(combine (narrowCell sheet176)
(narrowCell sheet177))))
(combine (combine (combine (narrowCell sheet178)
(narrowCell sheet179))
(combine (narrowCell sheet180)
(narrowCell sheet181)))
(combine (combine (narrowCell sheet182)
(narrowCell sheet183))
(combine (narrowCell sheet184)
(narrowCell sheet185))))))
(combine (combine (combine (combine (narrowCell sheet186)
(combine (narrowCell sheet187)
(narrowCell sheet188)))
(combine (combine (narrowCell sheet189)
(narrowCell sheet190))
(combine (narrowCell sheet191)
(narrowCell sheet192))))
(combine (combine (combine (narrowCell sheet193)
(narrowCell sheet194))
(combine (narrowCell sheet195)
(narrowCell sheet196)))
(combine (combine (narrowCell sheet197)
(narrowCell sheet198))
(combine (narrowCell sheet199)
(narrowCell sheet200)))))
(combine (combine (combine (narrowCell sheet201)
(combine (narrowCell sheet202)
(narrowCell sheet203)))
(combine (combine (narrowCell sheet204)
(narrowCell sheet205))
(combine (narrowCell sheet206)
(narrowCell sheet207))))
(combine (combine (combine (narrowCell sheet208)
(narrowCell sheet209))
(combine (narrowCell sheet210)
(narrowCell sheet211)))
(combine (combine (narrowCell sheet212)
(narrowCell sheet213))
(combine (narrowCell sheet214)
(narrowCell sheet215)))))))

end
end KaneBlockReview.Lite
end

/- Source module LiteLate -/
section
namespace KaneBlockReview.Lite

section

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet216 : narrowTest 216 68 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet217 : narrowTest 217 72 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet218 : narrowTest 218 76 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet219 : narrowTest 219 66 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet220 : narrowTest 220 74 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet221 : narrowTest 221 69 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet222 : narrowTest 222 71 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet223 : narrowTest 223 70 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet224 : narrowTest 224 68 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet225 : narrowTest 225 75 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet226 : narrowTest 226 68 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet227 : narrowTest 227 74 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet228 : narrowTest 228 71 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet229 : narrowTest 229 69 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet230 : narrowTest 230 72 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet231 : narrowTest 231 69 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet232 : narrowTest 232 71 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet233 : narrowTest 233 75 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet234 : narrowTest 234 75 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet235 : narrowTest 235 72 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet236 : narrowTest 236 79 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet237 : narrowTest 237 76 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet238 : narrowTest 238 76 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet239 : narrowTest 239 70 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet240 : narrowTest 240 74 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet241 : narrowTest 241 78 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet242 : narrowTest 242 73 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet243 : narrowTest 243 75 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet244 : narrowTest 244 72 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet245 : narrowTest 245 80 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet246 : narrowTest 246 77 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet247 : narrowTest 247 80 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet248 : narrowTest 248 78 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet249 : narrowTest 249 85 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet250 : narrowTest 250 81 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet251 : narrowTest 251 90 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet252 : narrowTest 252 81 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet253 : narrowTest 253 78 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet254 : narrowTest 254 87 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma sheet255 : narrowTest 255 89 12 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
lemma rowsFrom216 : RangeSolved false 216 256 :=
  (combine (combine (combine (combine (combine (narrowCell sheet216)
(narrowCell sheet217))
(combine (narrowCell sheet218)
(combine (narrowCell sheet219)
(narrowCell sheet220))))
(combine (combine (narrowCell sheet221)
(narrowCell sheet222))
(combine (narrowCell sheet223)
(combine (narrowCell sheet224)
(narrowCell sheet225)))))
(combine (combine (combine (narrowCell sheet226)
(narrowCell sheet227))
(combine (narrowCell sheet228)
(combine (narrowCell sheet229)
(narrowCell sheet230))))
(combine (combine (narrowCell sheet231)
(narrowCell sheet232))
(combine (narrowCell sheet233)
(combine (narrowCell sheet234)
(narrowCell sheet235))))))
(combine (combine (combine (combine (narrowCell sheet236)
(narrowCell sheet237))
(combine (narrowCell sheet238)
(combine (narrowCell sheet239)
(narrowCell sheet240))))
(combine (combine (narrowCell sheet241)
(narrowCell sheet242))
(combine (narrowCell sheet243)
(combine (narrowCell sheet244)
(narrowCell sheet245)))))
(combine (combine (combine (narrowCell sheet246)
(narrowCell sheet247))
(combine (narrowCell sheet248)
(combine (narrowCell sheet249)
(narrowCell sheet250))))
(combine (combine (narrowCell sheet251)
(narrowCell sheet252))
(combine (narrowCell sheet253)
(combine (narrowCell sheet254)
(narrowCell sheet255)))))))

end
end KaneBlockReview.Lite
end

/- Source module LiteLower -/
section
namespace KaneBlockReview
open Lite

theorem lowDone : RangeSolved false 6 256 :=
  combine (combine rowsFrom6 rowsFrom60) (combine rowsFrom156 rowsFrom216)

end KaneBlockReview
end

/- Source module KaneClass -/
section
namespace KaneBlockReview

theorem classification : ∀ a c u w : ℕ, 0 < a → c-a < 256 → c ≤ u → 4 ≤ w-u →
    w-u+2 ≤ c-a → a+1 ≤ max 1024 ((c-a)^3/24) → w ≤ c^(c-a) →
    c.descFactorial (c-a) = w.descFactorial (w-u) →
    a = 7 ∧ c = 14 ∧ u = 62 ∧ w = 66 := from_grid lowDone highDone

end KaneBlockReview
end

open OMA.R_oeis_a108069_R2_H3_R3

theorem OMA.solution : OMA.R_oeis_a108069_R2_H3_R3.H1 := by
  intro a b c u v w ha ab bc cu uv vw sd se first second
  have h := (KaneBound.triple_estimates ha ab bc cu (by omega) (by omega)
    (cross ab.le (by omega) first) (cross bc.le (by omega) second)).2.2.2.2
  refine ⟨?_,h⟩
  by_contra! finite
  have outer : c.descFactorial (c-a) = w.descFactorial (w-u) := by
    rw [← telescope ab.le bc.le, ← telescope (by omega : u ≤ v) (by omega),
      first, second, mul_comm]
  have endpoint := block_last (by omega : 1 ≤ w-u) (Nat.sub_le w u)
  rw [← outer] at endpoint
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    KaneBlockReview.classification a c u w ha finite cu (by omega) (by omega)
      (start_limit h) (endpoint.trans (Nat.descFactorial_le_pow _ _)) outer
  exact handle_small ab bc uv vw sd se first
