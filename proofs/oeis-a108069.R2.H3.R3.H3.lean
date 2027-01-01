import OMAReductions.R_oeis_a108069_R2_H3_R3
import Mathlib

/-!
# A108069, packing for close lengths at large heights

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

/- Source module PackTotal -/
section
namespace KanePacking
open Real Finset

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

end PackLimit
end KanePacking
end

/- Source module TailBase -/
section
/-! Formulas (10) and (11) prior to uniform scaling. -/
noncomputable section
namespace KanePacking.Centered
open Real

def priceS (H q C E Z F r L : ℝ) :=
  q/H*(L+1+r*(2*L+4)) + 2/(1-E*q*Z)*
    (E*q*((Z-F/2)*(L+1)+Z/(2*r)*(2*L/3+4/9))+ C*q*(L+1)
     + C*H/r*(2*L+4+(L+1)/(3*r)))

def price0 (H q C E Z F L T G : ℝ) :=
  q/H*(L+1) + ((E*q*(2*Z-F)+2*C*q)*(L+1)+2*C*H*(1/2+T)*G)/(1-E*q*Z)

def Single (x y H : ℝ) : Prop :=
  ∀ {B L T G : ℝ}, 1 < B → 0 ≤ L → log H+log B ≤ L →
    0 ≤ T → 0 ≤ G → log (M x y + H) ≤ G →
    let q := Q H B (D x y H)
    let C := coef x y
    let E := noise H (M x y)
    let e := slope H (M x y) C 1
    let Z := top H (M x y) e
    log q ≤ T → e < 1 → E*q*Z < 1 →
    PackLimit x y H B (price0 H q C E Z (drop e) L T G)

def Split (x y H : ℝ) : Prop :=
  ∀ {B L r : ℝ}, 1 < B → 0 ≤ L → log H+log B ≤ L → 0 < r →
    let q := Q H B (D x y H)
    let C := coef x y
    let E := noise H (M x y)
    let e := slope H (M x y) C r
    let Z := top H (M x y) e
    e < 1 → E*q*Z < 1 →
    PackLimit x y H B (priceS H q C E Z (drop e) r L)

end KanePacking.Centered
end
end

/- Source module TailPriceS -/
section
noncomputable section
namespace KanePacking.Centered
open Real Finset MeasureTheory

def densityS (H q C E Z F r L : ℝ) :=
  quadWeight L (4*C*H^2/(r*(1-E*q*Z)))
    (4*q*H*(C+E*(Z-F/2))/(1-E*q*Z)+4*C*H^2/(3*r^2*(1-E*q*Z)))
    (2*E*Z*H*q/(r*(1-E*q*Z)))

variable {H q C E Z F r L z : ℝ}

lemma factorS (hq : 0 < q) (hr : 0 < r) (hz : 0 < z)
    (cap : E*q*Z < 1) :
    let A := H/(r*q*z)
    ((C*(A^2+A)+E*(Z-F/2)*A)*(r/z) + (C*(A^2/3)+E*Z*(A/2))) *
      (L-2*log z) * (4*z^3*q^2/(1-E*q*Z)) = densityS H q C E Z F r L z := by
  have hp := sub_pos.mpr cap
  dsimp only [densityS,quadWeight,lineWeight]
  field_simp
  ring

theorem priceS_integral (hh : 0 < H) (hr : 0 < r) (cap : E*q*Z < 1) :
    (q*(r*(2*L+4)+L+1) + (∫ z in Set.Ioc (0:ℝ) 1, densityS H q C E Z F r L z))/H =
      priceS H q C E Z F r L := by
  have hp := sub_pos.mpr cap
  unfold densityS priceS
  rw [quad_integral]
  field_simp
  ring

end KanePacking.Centered
end
end

/- Source module TailBill -/
section
noncomputable section
namespace KanePacking.Centered
open Finset

variable {U : Finset ℕ} {A R C E Z F L G H : ℝ}

def billS (C E Z F R A : ℝ) (a : ℕ) :=
  (2*(a:ℝ)*C + E*(Z-F/2))*R + (2*(a:ℝ)*C+E*Z)*ramp A a

def bill0 (C E Z F A L G : ℝ) (a : ℕ) :=
  (2*(a:ℝ)*C+E*(Z-F*(a/A)))*min G L

lemma tableS (hc : 0 ≤ C) (he : 0 ≤ E) (hf : 0 ≤ F) (hz : F ≤ Z)
    (hr : 0 ≤ R) (ha : 0 < A) (ok : ∀ a ∈ U, 0 < a ∧ (a:ℝ) ≤ A) :
    (∑ a ∈ U, billS C E Z F R A a) ≤
      (C*(A^2+A)+E*(Z-F/2)*A)*R + (C*(A^2/3)+E*Z*(A/2)) := by
  have hp := hf.trans hz
  have h1 := num_first ha.le (A:=U) (fun a h => (ok a h).2)
  have h2 := num_card ha.le ok
  obtain ⟨h3,h4⟩ := ramp_mass ha ok
  have h5 : 0 ≤ Z-F/2 := by linarith
  calc
    _ = (C*((∑ a ∈ U, (a:ℝ))*2)+E*(Z-F/2)*U.card)*R +
        (C*(∑ a ∈ U, 2*(a:ℝ)*ramp A a)+E*Z*(∑ a ∈ U, ramp A a)) := by
      unfold billS
      rw [sum_add_distrib,← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,
          sum_const,nsmul_eq_mul]
      simp_rw [add_mul (2*(_ : ℝ)*C) (E*Z),mul_right_comm (2*(_ : ℝ)) C]
      rw [sum_add_distrib,← sum_mul,← mul_sum]
      ring
    _ ≤ _ := by
      have h : (∑ a ∈ U, (a:ℝ))*2 ≤ A^2+A := by linarith only [h1]
      gcongr

lemma table0 (hc : 0 ≤ C) (he : 0 ≤ E) (hf : 0 ≤ F) (hz : F ≤ Z)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (ha : 0 < A) (hh : 0 < H)
    (ok : ∀ a ∈ U, 0 < a ∧ (a:ℝ) ≤ min H A) :
    (∑ a ∈ U, bill0 C E Z F A L G a) ≤
      C*(min H A)^2*G + (C+E*(Z-F/2))*A*L := by
  have lp := le_min hg hl
  have hp := sub_nonneg.mpr hz
  have pi := lt_min hh ha
  have u : ∀ a ∈ U, 0 < a ∧ (a:ℝ) ≤ A :=
    fun a h => ⟨(ok a h).1,(ok a h).2.trans (min_le_right _ _)⟩
  have sm := num_first pi.le (A:=U) (fun a h => (ok a h).2)
  have sc : (∑ a ∈ U, (a:ℝ))*2 ≤ (min H A)^2+A := by
    linarith only [sm,min_le_right H A]
  have l := num_card ha.le u
  have r := (ramp_mass ha u).1
  calc
    _ = (C*((∑ a ∈ U, (a:ℝ))*2)+E*((Z-F)*U.card+F*(∑ a ∈ U, ramp A a)))*min G L := by
      unfold bill0
      rw [← sum_mul]
      conv_lhs =>
        arg 1
        arg 2
        ext a
        rw [show Z-F*((a:ℝ)/A) = (Z-F)+F*ramp A a by unfold ramp; ring]
      rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,sum_add_distrib, sum_const,
        nsmul_eq_mul,← mul_sum]
      ring
    _ ≤ (C*((min H A)^2+A) + E*((Z-F)*A+F*(A/2)))*min G L := by gcongr
    _ = C*(min H A)^2*min G L + (C+E*(Z-F/2))*A*min G L := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by
          have : 0 ≤ Z-F/2 := by linarith
          positivity))

end KanePacking.Centered
end
end

/- Source module TailPointS -/
section
noncomputable section
namespace KanePacking.Centered
open Real Finset MeasureTheory

variable {T : Finset (ℕ × ℕ)} {u : ℕ → ℕ → ℝ} {C E Z F q H L r : ℝ}

theorem split_cost (w : Model C E Z F q) (b : Ledger T u C E Z F q)
    (hh : 0 < H) (hl : 0 ≤ L) (hr : 0 < r)
    (fit : ∀ a k, (a,k) ∈ T → (a:ℝ) ≤ width H q r k) :
    (∑ i ∈ T, splitWeight H q r L u i.1 i.2) ≤
      ∫ z in Set.Ioc (0:ℝ) 1, densityS H q C E Z F r L z := by
  refine transport w b (block_split w b hh hl hr fit) (quad_intble _ _ _ _) ?_
  intro z hz A t inj ok
  have zp := hz.1
  have hc := w.hc
  have he := w.he
  have hq := w.hq
  have hp := sub_pos.mpr w.cap
  have fz := w.hf.trans w.hz
  have av : 0 ≤ Z-F/2 := by linarith only [fz,w.hz]
  have lp : 0 ≤ L-2*log z := by linarith only [hl,Real.log_nonpos zp.le hz.2]
  let U := H/(r*q*z)
  have up : 0 < U := by unfold U; positivity
  have bound : ∀ i ∈ A, width H q r (t i) ≤ U :=
    fun i h => width_layer hh hr hq zp (ok i h).2
  have valid : ∀ a ∈ A.image Prod.fst, 0 < a ∧ (a:ℝ) ≤ U := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have m := (ok i hi).1
    exact ⟨b.ap _ _ m,(fit _ _ m).trans (bound _ hi)⟩
  have tab := tableS hc.le he w.hf w.hz (by positivity : 0 ≤ r/z) up valid
  rw [sum_image inj] at tab
  rw [← factorS hq hr zp w.cap]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right tab lp)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  obtain ⟨mem,lo⟩ := ok i hi
  have ip := b.kp _ _ mem
  have wp := width_pos hh hq hr ip
  have rg : 0 ≤ ramp U i.1 :=
    sub_nonneg.mpr ((div_le_one up).mpr ((fit _ _ mem).trans (bound _ hi)))
  have sb : scale q r (t i) ≤ r/z := by
    apply (le_div_iff₀ zp).mpr
    calc
      _ = r*(z*Real.sqrt (q/t i)) := by unfold scale; ring
      _ ≤ _ := mul_le_of_le_one_right hr.le (atom_sqrt hq zp lo)
  have cp : 0 ≤ 2*(i.1:ℝ)*C+E*(Z-F/2) := by positivity
  have cq : 0 ≤ 2*(i.1:ℝ)*C+E*Z := by positivity
  unfold feeS billS
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left sb cp)
      (mul_le_mul_of_nonneg_left (ramp_mono wp (bound _ hi) _) cq))
    (log_layer hq hl hz lo) (log_pos hl ip (b.kt _ _ mem)) (by positivity)

end KanePacking.Centered
end
end

/- Source module TailTheory -/
section
noncomputable section
namespace KanePacking.Centered
open Finset Real

variable {x y H B L T G q r : ℝ}

lemma model (hx : 0 < x) (hh : 0 < H) (hm : H < M x y) (hr : 0 < r)
    (hq : 0 < q) (small : slope H (M x y) (coef x y) r < 1)
    (cap : noise H (M x y)*q*top H (M x y) (slope H (M x y) (coef x y) r) < 1) :
    Model (coef x y) (noise H (M x y)) (top H (M x y) (slope H (M x y) (coef x y) r))
      (drop (slope H (M x y) (coef x y) r)) q := by
  have mp := hh.trans hm
  have md := sub_pos.mpr hm
  have xy : 0 < y-x := mp
  have hy : 0 < y := by linarith only [hx,xy]
  have hc : 0 < coef x y := by unfold coef; positivity
  have hp : 0 < slope H (M x y) (coef x y) r := by unfold slope; positivity
  refine ⟨hc,by unfold noise; positivity,sub_nonneg.mpr small.le,?_,hq,cap⟩
  exact (sub_le_self _ hp.le).trans (le_add_of_nonneg_right (by positivity))

lemma qpos (hh : 0 < H) (hm : H < M x y) (hb : 1 < B) :
    0 < Q H B (D x y H) := by
  have mp := hh.trans hm
  have bp := zero_lt_one.trans hb
  unfold Q D
  positivity

lemma logs_head {A : Finset ℕ} (hq : 0 < q) (hl : 0 ≤ L)
    (valid : ∀ j ∈ A, 0 < j ∧ (j:ℝ) ≤ q) :
    (∑ j ∈ A, logs q L j) ≤ q*(L+1) := by
  by_contra! e
  let s := ∑ j ∈ A, logs q L j
  let r := (s - q*(L+1))/(2*q*(2*L+4))
  have d : 0 < s - q*(L+1) := sub_pos.mpr e
  have p : 0 < r := by unfold r; positivity
  have le : s ≤ ∑ j ∈ A, atom q r L j := by
    apply sum_le_sum
    intro j h
    have v : 1 ≤ r*Real.sqrt (q/j)+1 := le_add_of_nonneg_left (by positivity)
    exact le_mul_of_one_le_left (log_pos hl (valid j h).1 (valid j h).2) v
  have bound := le.trans (atom_head A hq p hl valid)
  have identity := (div_mul_cancel₀ (s-q*(L+1)) (by positivity : 2*q*(2*L+4) ≠ 0))
  change r*(2*q*(2*L+4)) = _ at identity
  linarith only [d,identity,bound]

lemma single_pos {C E Z F : ℝ} (hh : 0 < H) (hl : 0 ≤ L) (ht : 0 ≤ T)
    (hg : 0 ≤ G) (w : Model C E Z F q) : 0 ≤ price0 H q C E Z F L T G := by
  have hp := sub_pos.mpr w.cap
  have hc := w.hc
  have he := w.he
  have hq := w.hq
  have zz : 0 ≤ 2*Z-F := by linarith only [w.hf,w.hz]
  unfold price0
  positivity

end KanePacking.Centered
end
end

/- Source module TailSplit -/
section
/-! Average over translated windows at the reciprocal-square-root scale. -/
noncomputable section
namespace KanePacking.Centered
open Real Finset

theorem split {x y H : ℝ} (hx : 0 < x) (hh : 0 < H) (hm : H < M x y) :
    Split x y H := by
  intro B L r hb hl lm hr
  let q := Q H B (D x y H)
  let C := coef x y
  let E := noise H (M x y)
  let e := slope H (M x y) C r
  let Z := top H (M x y) e
  let F := drop e
  change e < 1 → E*q*Z < 1 → PackLimit x y H B (priceS H q C E Z F r L)
  intro small cap S n k good uniq cut
  have hq : 0 < q := qpos hh hm hb
  have w : Model C E Z F q := model hx hh hm hr hq small cap
  have b : Frame x y H q B L S n k := ⟨good,uniq,hx,hh,hm,hb,hl,lm,rfl,cut⟩
  have short : ∀ s ∈ S, width H q r (k s)*k s*r ≤ H := by
    intro s h
    have kp : 0 < (k s:ℝ) := by exact_mod_cast good.pos _ h
    have hp := width_pos hh hq hr (good.pos _ h)
    have p := scale_pos hq hr (good.pos _ h)
    have ge : r ≤ scale q r (k s) :=
      le_mul_of_one_le_right hr.le (Real.one_le_sqrt.mpr ((one_le_div kp).mpr (b.topK s h)))
    calc
      _ ≤ width H q r (k s)*k s*scale q r (k s) := by gcongr
      _ = _ := by
        rw [mul_assoc,width,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨A,u,tags,book⟩ := label_set good uniq hx hh hm hr b.tall b.topK short
  have bill := split_cost w book hh hl hr tags.small
  have refs := atom_head _ hq hr hl b.goodK
  exact (div_le_div_of_nonneg_right ((b.sumS hq hr tags book.low).trans
      (add_le_add refs bill)) hh.le).trans_eq (priceS_integral hh hr cap)

end KanePacking.Centered
end
end

/- Source module TailCurve -/
section
noncomputable section
namespace KanePacking.Centered
open Real MeasureTheory

def curve (q z : ℝ) := q^2*z^3/(max 1 (q*z^2))^2

lemma curve_cont (q : ℝ) : Continuous (curve q) := by
  have pos : ∀ z : ℝ, 0 < max 1 (q*z^2) := fun z => lt_max_of_lt_left zero_lt_one
  unfold curve
  fun_prop (disch := intro z; exact pow_ne_zero _ (pos z).ne')

lemma curve_int (q : ℝ) : IntegrableOn (curve q) (Set.Ioc 0 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (curve_cont q).intervalIntegrable _ _

lemma curve_area {q : ℝ} (hq : 1 ≤ q) :
    (∫ z in Set.Ioc (0:ℝ) 1, curve q z) = 1/4 + Real.log q/2 := by
  have qp := zero_lt_one.trans_le hq
  let b := Real.sqrt (1/q)
  have hp : 0 < b := by unfold b; positivity
  have hs : b ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one qp).mpr hq)
  have hb : b^2 = 1/q := Real.sq_sqrt (by positivity)
  have left : (∫ z in (0:ℝ)..b, curve q z) = 1/4 := by
    calc
      _ = ∫ z in (0:ℝ)..b, q^2*z^3 := by
        apply intervalIntegral.integral_congr_Ioo_of_le hp.le
        intro z hz
        have zp := hz.1
        have up : q*z^2 ≤ 1 :=
          calc
            _ ≤ q*b^2 := by gcongr; exact hz.2.le
            _ = _ := by rw [hb]; field_simp
        simp [curve,max_eq_left up]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow]
        norm_num
        rw [show b^4 = (1/q)^2 by rw [← hb]; ring]
        field_simp
  have right : (∫ z in b..(1:ℝ), curve q z) = Real.log q/2 := by
    calc
      _ = ∫ z in b..(1:ℝ), 1/z := by
        apply intervalIntegral.integral_congr_Ioo_of_le hs
        intro z hz
        have zp := hp.trans hz.1
        have low : 1 ≤ q*z^2 :=
          calc
            _ = q*b^2 := by rw [hb]; field_simp
            _ ≤ _ := by gcongr; exact hz.1.le
        dsimp only [curve]
        rw [max_eq_right low]
        field_simp
      _ = _ := by
        rw [integral_one_div_of_pos hp zero_lt_one,one_div,log_inv]
        unfold b
        rw [log_sqrt (by positivity),one_div,log_inv]
        ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((curve_cont q).intervalIntegrable 0 b) ((curve_cont q).intervalIntegrable b 1),left,right]

lemma curve_val {H q z : ℝ} (hh : 0 < H) (hq : 0 < q) (hz : 0 < z) :
    (min H (H/(q*z^2)))^2*q^2*z^3 = H^2*curve q z := by
  have p : 0 < q*z^2 := by positivity
  unfold curve
  rcases le_total (q*z^2) 1 with h|h
  · have le : H ≤ H/(q*z^2) := (le_div_iff₀ p).mpr (mul_le_of_le_one_right hh.le h)
    rw [min_eq_left le,max_eq_left h]
    ring
  · have le : H/(q*z^2) ≤ H := (div_le_iff₀ p).mpr (le_mul_of_one_le_right hh.le h)
    rw [min_eq_right le,max_eq_right h]
    field_simp

end KanePacking.Centered
end
end

/- Source module TailPrice0 -/
section
noncomputable section
namespace KanePacking.Centered
open Real Finset MeasureTheory

def density0 (H q C E Z F L G z : ℝ) :=
  quadWeight L 0 (4*q*H*(C+E*(Z-F/2))/(1-E*q*Z)) 0 z +
   (4*C*H^2*G/(1-E*q*Z))*curve q z

variable {H q C E Z F L G z T : ℝ}

lemma factor0 (hh : 0 < H) (hq : 0 < q) (hz : 0 < z)
    (cap : E*q*Z < 1) :
    let A := H/(q*z^2)
    (C*(min H A)^2*G+(C+E*(Z-F/2))*A*(L-2*log z)) *
      (4*z^3*q^2/(1-E*q*Z)) = density0 H q C E Z F L G z := by
  have hp := sub_pos.mpr cap
  dsimp only [density0,quadWeight,lineWeight]
  rw [add_mul]
  have eq := curve_val hh hq hz
  have e : C*(min H (H/(q*z^2)))^2*G*(4*z^3*q^2/(1-E*q*Z)) =
      (4*C*H^2*G/(1-E*q*Z))*curve q z := by
    linear_combination (4*C*G/(1-E*q*Z))*eq
  rw [e,add_comm]
  congr 1
  field_simp
  <;> ring

lemma density0_int (H q C E Z F L G : ℝ) :
    IntegrableOn (density0 H q C E Z F L G) (Set.Ioc 0 1) volume :=
  (quad_intble _ _ _ _).add ((curve_int _).const_mul _)

lemma price0_int_exact (hh : 0 < H) (hq : 1 ≤ q) (cap : E*q*Z < 1) :
    (q*(L+1) + (∫ z in Set.Ioc (0:ℝ) 1, density0 H q C E Z F L G z))/H =
      price0 H q C E Z F L (Real.log q) G := by
  have hp := sub_pos.mpr cap
  unfold density0 price0
  rw [integral_add (quad_intble _ _ _ _) ((curve_int q).const_mul _),
      integral_const_mul,curve_area hq,quad_integral]
  field_simp
  ring

theorem price0_integral (hh : 0 < H) (hc : 0 < C) (hg : 0 ≤ G) (hq : 1 ≤ q)
    (ht : log q ≤ T) (cap : E*q*Z < 1) :
    (q*(L+1) + (∫ z in Set.Ioc (0:ℝ) 1, density0 H q C E Z F L G z))/H ≤
      price0 H q C E Z F L T G := by
  have hp := sub_pos.mpr cap
  rw [price0_int_exact hh hq cap]
  unfold price0
  gcongr

end KanePacking.Centered
end
end

/- Source module TailPoint0 -/
section
noncomputable section
namespace KanePacking.Centered
open Real Finset MeasureTheory

variable {T : Finset (ℕ × ℕ)} {u : ℕ → ℕ → ℝ} {C E Z F q H L G : ℝ}

theorem single_cost (w : Model C E Z F q) (b : Ledger T u C E Z F q)
    (hh : 0 < H) (hl : 0 ≤ L) (hg : 0 ≤ G)
    (fit : ∀ a k, (a,k) ∈ T → (a:ℝ)*k/H ≤ u a k) :
    (∑ i ∈ T, singleWeight q L G i.1 i.2) ≤
      ∫ z in Set.Ioc (0:ℝ) 1, density0 H q C E Z F L G z := by
  refine transport w b (block_single w b hh hl hg fit) (density0_int _ _ _ _ _ _ _ _) ?_
  intro z hz A t inj ok
  have zp := hz.1
  have hc := w.hc
  have he := w.he
  have hq := w.hq
  have hp := sub_pos.mpr w.cap
  have lp : 0 ≤ L-2*log z := by linarith only [hl,Real.log_nonpos zp.le hz.2]
  let U := H/(q*z^2)
  have up : 0 < U := by unfold U; positivity
  have short : ∀ i ∈ A, (i.1:ℝ)*t i ≤ H := by
    intro i hi
    have m := (ok _ hi).1
    exact (div_le_one hh).mp ((fit _ _ m).trans (b.high _ _ m))
  have valid : ∀ a ∈ A.image Prod.fst, 0 < a ∧ (a:ℝ) ≤ min H U := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have m := (ok i hi).1
    have top := short _ hi
    have ip : 1 ≤ (t i:ℝ) := by exact_mod_cast (show 1 ≤ t i from b.kp _ _ m)
    refine ⟨b.ap _ _ m,le_min ((le_mul_of_one_le_right (by positivity) ip).trans top) ?_⟩
    exact (le_div_iff₀ (by positivity : 0 < q*z^2)).mpr
      ((mul_le_mul_of_nonneg_left (ok _ hi).2 (by positivity)).trans top)
  have tab := table0 hc.le he w.hf w.hz lp hg up hh valid
  rw [sum_image inj] at tab
  rw [← factor0 hh hq zp w.cap]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ tab
  apply sum_le_sum
  intro i hi
  obtain ⟨mem,lo⟩ := ok i hi
  have ip := b.kp _ _ mem
  have low : (i.1:ℝ)/U ≤ i.1*t i/H := calc
    _ = (i.1:ℝ)*(q*z^2)/H := by unfold U; field_simp
    _ ≤ _ := by gcongr
  have small : F*((i.1:ℝ)/U) ≤ Z := (mul_le_of_le_one_right w.hf
    (low.trans ((div_le_one hh).mpr (short _ hi)))).trans w.hz
  have sn := sub_nonneg.mpr small
  unfold fee0 singleWeight bill0
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left low w.hf) _) he))
    (min_le_min le_rfl (log_layer hq hl hz lo))
    (le_min hg (log_pos hl ip (b.kt _ _ mem))) (by positivity)

end KanePacking.Centered
end
end

/- Source module TailSingle -/
section
/-! One reference element in every quotient class. -/
noncomputable section
namespace KanePacking.Centered
open Real Finset

theorem single {x y H : ℝ} (hx : 0 < x) (hh : 0 < H) (hm : H < M x y) :
    Single x y H := by
  intro B L T G hb hl lm ht hg gm
  let q := Q H B (D x y H)
  let C := coef x y
  let E := noise H (M x y)
  let e := slope H (M x y) C 1
  let Z := top H (M x y) e
  let F := drop e
  change log q ≤ T → e < 1 → E*q*Z < 1 → PackLimit x y H B (price0 H q C E Z F L T G)
  intro qt small cap S n k good uniq cut
  have hq : 0 < q := qpos hh hm hb
  have w : Model C E Z F q := model hx hh hm one_pos hq small cap
  have b : Frame x y H q B L S n k := ⟨good,uniq,hx,hh,hm,hb,hl,lm,rfl,cut⟩
  by_cases low : 1 ≤ q
  · have short : ∀ s ∈ S, H/(k s)*k s*1 ≤ H := by
      intro s h
      have kp : 0 < (k s:ℝ) := by exact_mod_cast good.pos _ h
      rw [mul_one,div_mul_cancel₀ _ kp.ne']
    obtain ⟨A,u,tags,book⟩ := label_set (A:=fun j : ℕ => H/j) good uniq hx hh hm
      one_pos b.tall b.topK short
    have bill := single_cost w book hh hl hg tags.frac
    have refs := logs_head hq hl b.goodK
    exact (div_le_div_of_nonneg_right ((b.sum0 tags hg gm).trans
       (add_le_add refs bill)) hh.le).trans (price0_integral hh w.hc hg low qt cap)
  · have empty : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s h
      have base : 1 ≤ (k s:ℝ) := by exact_mod_cast (show 1 ≤ k s from good.pos _ h)
      exact low (base.trans (b.topK s h))
    rw [empty,sum_empty,zero_div]
    exact single_pos hh hl ht hg w

end KanePacking.Centered
end
end

/- Source module RampCore -/
section
/-! Numerical envelope for a positive quotient separation. -/
noncomputable section
namespace KanePacking
open Real

def ramp_j (B d g H₀ W V₀ m v E : ℝ) (j J : ℕ) : ℝ :=
  (2*1.001^2*R_j B j*sqrt ((j:ℝ)/(2*d))*(1/sqrt m-1/sqrt v) +
   1.001^3/(8*d)*(1/m-1/v) +
   1.03/4*(V₀/H₀)^2*sqrt (g/(2*j))*(sqrt v-sqrt m) +
   E*(8*(1/W+1/(2*H₀))*1.001*R_j B j*sqrt ((j:ℝ)/(2*d))*(sqrt v-sqrt m) +
      (v-m)/H₀)) / J

end KanePacking
end
end

/- Source module RampZeroCore -/
section
/-! Numerical envelope for equal quotient differences. -/
noncomputable section
namespace KanePacking
open Finset

def ramp_a (d H₀ W V₀ p q : ℝ) (J a : ℕ) : ℝ :=
  let μ := 1+V₀/(2*H₀)
  let f := 1/(1-1/(d*H₀))
  let ε := 4*μ*f/(d*W)
  let R := f*(1+ε-(a:ℝ)*p)
  let X := min q (1/(a:ℝ))
  let n := 1+R/d*(X+p)
  2*(a:ℝ)*μ/(W*d)*(X^2-p^2)+n/H₀+
    ((X^2-p^2)/d+n*V₀/(2*a*H₀))*R/J

def ramp_0 (d H₀ W V₀ p q : ℝ) (J N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ramp_a d H₀ W V₀ p q J a

end KanePacking
end
end

/- Source module RampCertCore -/
section
/-! Real endpoints shared by the packing proof and the rational certificate. -/
noncomputable section
namespace KanePacking.RampCert
open Finset

def p (d H₀ L : ℝ) := (d-1/H₀)/L
def q (g H₀ B : ℝ) := (g+1/H₀)/B
def E (B u H₀ : ℝ) (j J : ℕ) :=
  (J:ℝ)-j+2*1.001/B+((j:ℝ)+2*1.001/B)^2/(4*(u*H₀))

structure Fit (d g H₀ B L : ℝ) (J N : ℕ) (m v : ℕ → ℝ) : Prop where
  base : 6 ≤ B
  top : B < L
  jd : 2 ≤ J
  dp : 0 < d
  dg : d ≤ g
  hp : 0 < H₀
  dh : 1 < d*H₀
  pp : 0 < p d H₀ L
  pq : p d H₀ L ≤ q g H₀ B
  narrow : (d+1/H₀)/(d-1/H₀)*(1+((J:ℝ)-1)/(p d H₀ L*H₀)) ≤ 1.08
  lower : (N:ℝ)*p d H₀ L ≤ 1
  upper : 1 < ((N:ℝ)+1)*p d H₀ L
  radial : ∀ j ∈ Ico 1 J, 0 < m j ∧ m j ≤ v j ∧ ∀ a : ℕ,
    1 ≤ a → A_j B j g ≤ a → (a:ℝ) ≤ Z_j L j d →
    m j+1/2 ≤ a ∧ (a:ℝ) ≤ v j-1/2

def charge (d g H₀ W V₀ B L : ℝ) (J N : ℕ) (m v : ℕ → ℝ) : ℝ :=
  (q g H₀ B-p d H₀ L)/J + 1/H₀ +
  ramp_0 d H₀ W V₀ (p d H₀ L) (q g H₀ B) J N +
  ∑ j ∈ Ico 1 J, ramp_j B d g H₀ W V₀ (m j) (v j) (E B (p d H₀ L) H₀ j J) j J

end KanePacking.RampCert
end
end

/- Source module RampCertTail -/
section
/-! Real tail prices. L bounds t + log B and T bounds log H. -/
noncomputable section
namespace KanePacking.RampCert

def ratio (d H₀ : ℝ) := min (1/1040) (1/(d*H₀))
def infl (V₀ H₀ : ℝ) := 1+V₀/(2*H₀)
def slope (P U W S : ℝ) := 4*U*(1/(1-P))/(W*S)
def loss (P B : ℝ) := (1+P)*(1/(1-P))/B
def offset (P U W S : ℝ) := 1+slope P U W S*P/2

def tail0 (P U W g B d L T G : ℝ) : ℝ :=
  let f := 1+P
  let eq := loss P B
  let cq := U*f/(B*W)
  let v := slope P U W d
  let a := offset P U W d
  f/B*g*(L+1)+(eq*(2*a-1+v)*(L+1)+2*U/(W*d)*(1/2+T)*G+2*cq*(L+1))/(1-eq*a)

def tailS (P U W g B S L : ℝ) : ℝ :=
  let f := 1+P
  let eq := loss P B
  let cq := U*f/(B*W)
  let v := slope P U W S
  let a := offset P U W S
  let avg := 1/2+v*(1+P)/2
  f/B*g*(L+1)+f/B*S*(2*L+4)+2/(1-eq*a)*
    (eq*(avg*(L+1)+a*g/(2*S)*(2*L/3+4/9))+
      cq*(L+1)+U/(W*S)*(2*L+4+g/(3*S)*(L+1)))

end KanePacking.RampCert
end
end

/- Source module RampZeroReal -/
section
namespace KanePacking.Ramp
variable {x y z n m s t H a k M p : ℝ}

private lemma one_recip (hs : 0 < s) (_hk : 0 < k) (hM : H < M) (hH : 0 < H)
    (gap : |k*s-M| ≤ H) :
    1/s ≤ k/(M-H) ∧ |1/s-k/M| ≤ H*(k/(M-H))/M := by
  have md : 0 < M-H := sub_pos.mpr hM
  have mp := hH.trans hM
  have b : 1/s ≤ k/(M-H) := by
    apply (div_le_div_iff₀ hs md).mpr
    linarith only [(abs_le.mp gap).1]
  refine ⟨b,?_⟩
  calc
    _ = |k*s-M| * (1/s)/M := by
      rw [show 1/s-k/M= -((k*s-M)*(1/s)/M) by field_simp; ring,abs_neg,abs_div,
        abs_mul,abs_of_pos (by positivity : 0 < 1/s),abs_of_pos mp]
    _ ≤ _ := by gcongr

private lemma two_recip (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hM : H < M) (hH : 0 < H) (u : |k*s-M| ≤ H) (v : |k*t-M| ≤ H) :
    |1/s*(1/t)-(k/M)^2| ≤ 2*H/M*(k/(M-H))^2 := by
  have md : 0 < M-H := sub_pos.mpr hM
  have mp := hH.trans hM
  obtain ⟨g,r⟩ := one_recip hs hk hM hH u
  have h := (one_recip ht hk hM hH v).2
  have f : k/M ≤ k/(M-H) :=
    div_le_div_of_nonneg_left hk.le md (sub_le_self M hH.le)
  calc
    _ = |1/s*(1/t-k/M)+(1/s-k/M)*(k/M)| := by congr 1; ring
    _ ≤ |1/s*(1/t-k/M)|+|(1/s-k/M)*(k/M)| := abs_add_le _ _
    _ ≤ k/(M-H)*(H*(k/(M-H))/M) + H*(k/(M-H))/M*(k/(M-H)) := by
        rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/s),
          abs_of_pos (by positivity : 0 < k/M)]
        gcongr
    _ = _ := by ring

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
    (dist : t-s=2*a) :
    |2*a*((x+y)/2)*(1/s*(1/t))-(n-m)| ≤ (H-a*k)*(k/(y-x-H)) := by
  have k0 := sub_pos.mpr hM
  have g : 2*a*k ≤ |k*s-(y-x)|+|k*t-(y-x)| := by
    linarith only [congrArg (fun z => z*k) dist,neg_le_abs (k*s-(y-x)),le_abs_self (k*t-(y-x))]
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

lemma center_estimate (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (ha : 0 < a)
    (hx : 0 < x) (hH : 0 < H) (hM : H < y-x)
    (ls : |n*s-x| ≤ H/2) (rs : |(n+k)*s-y| ≤ H/2)
    (lt : |m*t-x| ≤ H/2) (rt : |(m+k)*t-y| ≤ H/2)
    (u : |k*s-(y-x)| ≤ H) (v : |k*t-(y-x)| ≤ H)
    (dist : t-s=2*a) (short : a*k ≤ H) (low : p*H ≤ k) :
    let M := y-x
    let X := (x+y)/2
    let C := X/M^2
    |2*a*C*k^2-(n-m)| ≤
      (H/(M-H)*(1+4*C*H*M/(M-H)-a*p))*k := by
  let M := y-x
  let X := (x+y)/2
  let C := X/M^2
  have xm : 0 < M := hH.trans hM
  have xp : 0 < X := by unfold X; linarith only [hx,hH,hM]
  have cp : 0 < C := by unfold C; positivity
  have md : 0 < M-H := sub_pos.mpr hM
  let r := 2*a*X*(1/s*(1/t))
  have g : |r-(n-m)| ≤ (H-a*k)*(k/(M-H)) := center_gap hs ht hk hM ls rs lt rt dist
  have b : |2*a*C*k^2-r| ≤ (H/(M-H)*(4*C*H*M/(M-H)))*k := by
    calc
      _ = |(2*a*X)*((k/M)^2-1/s*(1/t))| := by congr 1; unfold C r; ring
      _ ≤ 2*a*X*(2*H/M*(k/(M-H))^2) := by
        rw [abs_mul,abs_of_pos (by positivity : 0 < 2*a*X),abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (two_recip hs ht hk hM hH u v) (by positivity)
      _ = a*k*(4*C*H*M/(M-H)^2*k) := by unfold C; field_simp; norm_num
      _ ≤ H*(4*C*H*M/(M-H)^2*k) :=
        mul_le_mul_of_nonneg_right short (by positivity)
      _ = _ := by field_simp
  change |2*a*C*k^2-(n-m)| ≤ (H/(M-H)*(1+4*C*H*M/(M-H)-a*p))*k
  refine (abs_sub_le _ r _).trans ((add_le_add b g).trans ?_)
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (show H-a*k ≤ H-a*(p*H) from
      sub_le_sub_left (mul_le_mul_of_nonneg_left low ha.le) H)
      (show 0 ≤ k/(M-H) by positivity))) ?_
  exact le_of_eq (by ring)

end KanePacking.Ramp
end

/- Source module RampZeroScale -/
section
namespace KanePacking.Ramp
noncomputable section
open Real Finset

def center (x y : ℝ) := ((x+y)/2)/(M x y)^2
def mu (V₀ H₀ : ℝ) := 1+V₀/(2*H₀)
def fac (d H₀ : ℝ) := 1/(1-1/(d*H₀))
def err0 (d H₀ W V₀ : ℝ) := 4*mu V₀ H₀*fac d H₀/(d*W)
def cost0 (d H₀ W V₀ p a : ℝ) := fac d H₀*(1+err0 d H₀ W V₀-a*p)

structure Scale0 (x y H d H₀ W V₀ : ℝ) : Prop where
  hx : 0 < x
  hp : 0 < H₀
  hH : H₀ ≤ H
  hd : 0 < d
  hdH : 1 < d*H₀
  dd : d ≤ D x y H
  wp : 0 < W
  wl : W ≤ Lam x y H
  vl : Lam x y H/H ≤ V₀/H₀

variable {x y H d H₀ W V₀ p a k : ℝ}

lemma Scale0.hh (s : Scale0 x y H d H₀ W V₀) : 0 < H := s.hp.trans_le s.hH
lemma Scale0.dp (s : Scale0 x y H d H₀ W V₀) : 0 < D x y H := s.hd.trans_le s.dd
lemma Scale0.lp (s : Scale0 x y H d H₀ W V₀) : 0 < Lam x y H := s.wp.trans_le s.wl

lemma Scale0.mm (s : Scale0 x y H d H₀ W V₀) : H < M x y := by
  have h := s.hh
  have e : 1 < D x y H*H :=
    s.hdH.trans_le (mul_le_mul s.dd s.hH s.hp.le s.dp.le)
  have g : D x y H*H = M x y/H := by unfold D; field_simp
  rw [g,lt_div_iff₀ h,one_mul] at e
  exact e

lemma Scale0.vp (s : Scale0 x y H d H₀ W V₀) : 0 < V₀ :=
  by simpa using (lt_div_iff₀ s.hp).mp ((div_pos s.lp s.hh).trans_le s.vl)

lemma Scale0.fac_bound (s : Scale0 x y H d H₀ W V₀) :
    M x y/(M x y-H) ≤ fac d H₀ := by
  have hh := s.hh
  have dx : 0 < d*H₀ := zero_lt_one.trans s.hdH
  have m := sub_pos.mpr s.mm
  have w : 0 < 1-1/(d*H₀) :=
    sub_pos.mpr ((div_lt_iff₀ dx).mpr (by simpa using s.hdH))
  have v : d*H₀ ≤ M x y/H := by
    rw [← show D x y H*H=M x y/H by unfold D; field_simp]
    exact mul_le_mul s.dd s.hH s.hp.le s.dp.le
  rw [le_div_iff₀ hh,mul_comm] at v
  have b := (le_div_iff₀ dx).mpr v
  unfold fac
  apply (div_le_div_iff₀ m w).mpr
  rw [mul_sub,mul_one,one_mul,← mul_div_assoc,mul_one]
  exact sub_le_sub_left b _

lemma Scale0.bounds (s : Scale0 x y H d H₀ W V₀) :
    0 < center x y ∧
    1 ≤ center x y*(D x y H*Lam x y H*H) ∧
    center x y*H ≤ mu V₀ H₀/(W*d) := by
  have hp := s.hh
  have h₀ := s.hp
  have hx := s.hx
  have hm := s.hh.trans s.mm
  have hy : 0 < y := by unfold M at hm; linarith only [hm,hx]
  have g : center x y*(D x y H*Lam x y H*H) = 1+(Lam x y H/H)/2 := by
    unfold center D Lam
    field_simp
    unfold M
    ring
  have cp : 0 < center x y := by unfold center; positivity
  have m : 0 < W*d := mul_pos s.wp s.hd
  refine ⟨cp,by rw [g]; exact le_add_of_nonneg_right (half_pos (div_pos s.lp hp)).le,?_⟩
  apply (le_div_iff₀ m).mpr
  have r := mul_le_mul_of_nonneg_left (mul_le_mul s.dd s.wl s.wp.le s.dp.le)
    (mul_pos cp hp).le
  unfold mu
  rw [show V₀/(2*H₀)=(V₀/H₀)/2 by ring]
  linarith only [g,r,s.vl]


lemma Scale0.mu_pos (s : Scale0 x y H d H₀ W V₀) : 0 < mu V₀ H₀ := by
  have := s.vp
  have := s.hp
  unfold mu
  positivity

lemma Scale0.fac_pos (s : Scale0 x y H d H₀ W V₀) : 0 < fac d H₀ :=
  (div_pos (s.hh.trans s.mm) (sub_pos.mpr s.mm)).trans_le s.fac_bound

lemma Scale0.err_pos (s : Scale0 x y H d H₀ W V₀) : 0 < err0 d H₀ W V₀ := by
  exact div_pos (mul_pos (mul_pos (by norm_num) s.mu_pos) s.fac_pos) (mul_pos s.hd s.wp)

lemma Scale0.cost_pos (s : Scale0 x y H d H₀ W V₀) (ha : a*p ≤ 1) :
    0 < cost0 d H₀ W V₀ p a :=
  mul_pos s.fac_pos (sub_pos.mpr (ha.trans_lt (lt_add_of_pos_right _ s.err_pos)))

lemma Scale0.rate (s : Scale0 x y H d H₀ W V₀) (ha : a*p ≤ 1) :
    H/(M x y-H)*(1+4*center x y*H*M x y/(M x y-H)-a*p) ≤
    cost0 d H₀ W V₀ p a/(D x y H * H) := by
  have hh := s.hh
  have mm := s.hh.trans s.mm
  have mh := sub_pos.mpr s.mm
  have ch := mul_pos s.bounds.1 hh
  have dp := s.dp
  have ep : 4*center x y*H*M x y/(M x y-H) ≤ err0 d H₀ W V₀ := by
    calc
      _ = 4*(center x y*H*(M x y/(M x y-H))) := by ring
      _ ≤ 4*(mu V₀ H₀/(W*d)*fac d H₀) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul s.bounds.2.2 s.fac_bound (div_pos mm mh).le
            (ch.le.trans s.bounds.2.2)) (by norm_num)
      _ = _ := by unfold err0; ring
  have nd : 0 ≤ 1+4*center x y*H*M x y/(M x y-H)-a*p := by
    exact sub_nonneg.mpr (ha.trans (le_add_of_nonneg_right
      (by have := s.bounds.1; positivity)))
  apply (le_div_iff₀ (mul_pos dp hh)).mpr
  rw [mul_right_comm,show H/(M x y-H)*(D x y H*H)=M x y/(M x y-H) by
    unfold D; field_simp]
  exact mul_le_mul s.fac_bound (sub_le_sub (add_le_add le_rfl ep) le_rfl)
    nd s.fac_pos.le

end
end KanePacking.Ramp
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

/- Source module FineCheby -/
section
/-!
A tighter elementary upper estimate for prime-power mass.
The sixfold contraction pays for the error in each application of psi_step.
The difference of squared terms absorbs 5 log n + 2 without any finite tables.
-/
namespace KanePacking
open Real

lemma psi_finer (n : ℕ) :
    Chebyshev.psi n ≤ 1.106*n + 1.5*(2+log n)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h]; norm_num
    have ln : 0 ≤ log n := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    by_cases small : n < 30
    · have pc : (Nat.primeCounting n:ℝ) ≤ 10 := by
        exact_mod_cast (Nat.monotone_primeCounting small.le).trans
          (show Nat.primeCounting 30 ≤ 10 by decide)
      refine (Chebyshev.psi_le_primeCounting_mul_log n).trans ?_
      linarith only [mul_le_mul_of_nonneg_right pc ln,ln,sq_nonneg (log n-2),
        Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (log n)]
    have g := psi_step (show 30 ≤ n by omega)
    have j := ih (n/6) (by omega)
    have p : 1 ≤ (↑(n/6:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n/6 by omega)
    have r : 6 * (↑(n/6:ℕ):ℝ) ≤ n := by exact_mod_cast (show 6*(n/6) ≤ n by omega)
    have m := log_le_log (by positivity) r
    rw [log_mul (by norm_num) (by positivity),show log 6 = log 2 + log 3 by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num] at m
    have s : 2+log (↑(n/6:ℕ):ℝ) ≤ log n+1/4 := by
      linarith only [m,log_two_gt_d9,log_three_gt_d9]
    have ss := pow_le_pow_left₀ (add_nonneg (by norm_num) (log_nonneg p)) s 2
    linarith only [ss,ln,j,r,g,Nat.cast_nonneg (α:=ℝ) n]

lemma psi_square {x A t : ℝ} (ha : 1 ≤ A) (hx : A ≤ x) (ht : log A ≤ t) :
    (2+log x)^2 ≤ (2+t)^2 * (x/A) := by
  have pa : 0 < A := by linarith
  have xp := pa.trans_le hx
  have b : 1 ≤ √(x/A) := by
    apply Real.one_le_sqrt.mpr
    exact (one_le_div pa).mpr hx
  have k := log_le_sub_one_of_pos (show 0 < √(x/A) by positivity)
  rw [log_sqrt (by positivity),log_div xp.ne' pa.ne'] at k
  have u : 2+log x ≤ (2+t) * √(x/A) := by
    linarith only [k,ht,le_mul_of_one_le_right ((log_nonneg ha).trans ht) b]
  have v := pow_le_pow_left₀ (add_nonneg (by norm_num) (log_nonneg (ha.trans hx))) u 2
  rwa [mul_pow, Real.sq_sqrt (by positivity)] at v

lemma psi_dyadic {n q : ℕ} {r t : ℝ} (h : 2^q ≤ n)
    (p : (q:ℝ)*0.6931471808 ≤ t)
    (cost : 1.5*(2+t)^2 ≤ (r-1.106)*2^q) : Chebyshev.psi n ≤ r*n := by
  have g : log ((2:ℝ)^q) ≤ t := by
    rw [log_pow]
    exact (mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)).trans p
  have a : (2:ℝ)^q ≤ n := by exact_mod_cast h
  have b := psi_square (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) a g
  have m := mul_le_mul_of_nonneg_right cost (show 0 ≤ (n:ℝ)/2^q by positivity)
  rw [mul_assoc (r-1.106),mul_div_cancel₀ _ (by positivity : (2:ℝ)^q ≠ 0)] at m
  linarith only [b,m,psi_finer n]

theorem psi_from_65536 {x : ℝ} (hx : 65536 ≤ x) :
    Chebyshev.psi x ≤ 1.110*x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have a : 2^16 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have u := psi_dyadic (r:=1.110) (t:=11.1) a (by norm_num) (by norm_num)
  exact u.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

theorem psi_from_262144 {x : ℝ} (hx : 262144 ≤ x) :
    Chebyshev.psi x ≤ 1.108*x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have a : 2^18 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have u := psi_dyadic (r:=1.108) (t:=12.48) a (by norm_num) (by norm_num)
  exact u.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

end KanePacking
end

/- Source module RowCharge -/
section
/-!
A discrete row estimate for repeated quotient pairs. Given reduced
directions r/v passing through an interval of width H on row y, their
reciprocal denominators can be added with one endpoint cost.
-/
namespace KanePacking.Rows
open Finset

lemma interval_charge {S : Finset ℕ} {p f : ℕ → ℝ} {L U E : ℝ}
    (exists_row : S.Nonempty)
    (bounds : ∀ i ∈ S, L ≤ p i ∧ p i ≤ U ∧ f i ≤ E)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i ≤ p j → f i ≤ p j - p i) :
    ∑ i ∈ S, f i ≤ U-L+E := by
  classical
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    obtain ⟨i,hi,bot⟩ := S.exists_min_image p exists_row
    obtain ⟨l,u,e⟩ := bounds i hi
    rw [← add_sum_erase S f hi]
    by_cases q : (S.erase i).Nonempty
    · have step : ∀ j ∈ S.erase i, p i + f i ≤ p j ∧ p j ≤ U ∧ f j ≤ E := by
        intro j h
        obtain ⟨ne,mem⟩ := mem_erase.mp h
        exact ⟨by linarith only [apart i hi j mem ne.symm (bot j mem)],(bounds j mem).2⟩
      have sub := erase_subset i S
      have r := ih _ (erase_ssubset hi) q step
        (fun j hj k hk => apart j (sub hj) k (sub hk))
      linarith only [l,r]
    rw [not_nonempty_iff_eq_empty.mp q,sum_empty]
    linarith only [l,u,e]

lemma fraction_step {a b c d : ℕ} {V : ℝ}
    (pb : 0 < b) (pd : 0 < d) (cap : (d:ℝ) ≤ V)
    (lt : (a:ℝ)/b < (c:ℝ)/d) :
    1/(b:ℝ) ≤ V*((c:ℝ)/d)-V*((a:ℝ)/b) := by
  have br : 0 < (b:ℝ) := by exact_mod_cast pb
  have dr : 0 < (d:ℝ) := by exact_mod_cast pd
  have step : a*d+1 ≤ c*b := Nat.succ_le_of_lt
    (by exact_mod_cast (div_lt_div_iff₀ br dr).mp lt)
  have u : (a:ℝ)*d+1 ≤ (c:ℝ)*b := by exact_mod_cast step
  rw [← mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr lt.le))
  field_simp
  linarith only [u]

lemma row_charge {S : Finset ℕ} {r v : ℕ → ℕ} {L U R E : ℝ}
    (pr : 0 < R) (le : L ≤ U) (ep : 0 ≤ E)
    (box : ∀ i ∈ S, 0 < v i ∧ (v i:ℝ) ≤ R ∧
      L ≤ (r i:ℝ)/v i ∧ (r i:ℝ)/v i ≤ U ∧ 1/(v i:ℝ) ≤ E)
    (diff : Set.InjOn (fun i => (r i:ℝ)/(v i:ℝ)) (S:Set ℕ)) :
    ∑ i ∈ S, 1/(2*(v i:ℝ)) ≤ (R*(U-L)+E)/2 := by
  by_cases e : S.Nonempty
  · let f : ℕ → ℝ := fun i => 1/(v i:ℝ)
    let p : ℕ → ℝ := fun i => R*((r i:ℝ)/v i)
    have z : ∑ i ∈ S, f i ≤ R*U-R*L+E := by
      refine interval_charge (p:=p) e ?_ ?_
      · intro i hi
        obtain ⟨_,_,a,b,c⟩ := box i hi
        exact ⟨mul_le_mul_of_nonneg_left a pr.le,mul_le_mul_of_nonneg_left b pr.le,c⟩
      intro i hi j hj ne ord
      have a := (le_of_mul_le_mul_left ord pr)
      have b : (r i:ℝ)/v i < (r j:ℝ)/v j :=
        lt_of_le_of_ne a (fun u => ne (diff hi hj u))
      exact fraction_step (box i hi).1 (box j hj).1 (box j hj).2.1 b
    rw [mul_sub]
    refine le_trans (b:= (∑ i ∈ S, f i)/2) ?_ (div_le_div_of_nonneg_right z (by norm_num))
    rw [sum_div]
    exact le_of_eq (sum_congr rfl (fun i _ => by unfold f; ring))
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty]
  exact div_nonneg (add_nonneg (mul_nonneg pr.le (sub_nonneg.mpr le)) ep) (by norm_num)

end KanePacking.Rows
end

/- Source module RowDirections -/
section
/-!
Discard all but the smallest odd power in each quotient pair.
For a repeat write n=tr, n+k=tv in lowest terms and g=ts. Charge
integer rows in (v(g-2),vg].  The previous power certifies the lower
end. Directions are distinguished by the parity of g.
-/
namespace KanePacking.Rows
open Finset

structure Lane (x y H : ℝ) (s r v g : ℕ) : Prop where
  proper : r < v
  reduced : Nat.Coprime r v
  large : H < s
  width : 2*v ≤ H
  even : g%2 = 0 → 4*v ≤ H
  divides : s ∣ g
  small : (g:ℝ) ≤ H*s
  foot : 2 ≤ g
  xlo : x-H/2 ≤ (r:ℝ)*((g:ℝ)-2)
  xhi : (r:ℝ)*g ≤ x+H/2
  ylo : y-H/2 ≤ (v:ℝ)*((g:ℝ)-2)
  yhi : (v:ℝ)*g ≤ y+H/2

variable {x y H : ℝ} {s r v g : ℕ}

lemma extract {a n b : ℕ} (lt : a < s) (ns : n < b)
    (ha : Odd a) (hs : Odd s) (large : H < s)
    (xlo : x-H/2 ≤ (n:ℝ)*a) (xhi : (n:ℝ)*s ≤ x+H/2)
    (ylo : y-H/2 ≤ (b:ℝ)*a) (yhi : (b:ℝ)*s ≤ y+H/2) :
    ∃ r v g, Lane x y H s r v g := by
  let t := Nat.gcd n b
  have tp : 0 < t := Nat.gcd_pos_of_pos_right n (by omega)
  let u := n/t
  let w := b/t
  have nu : n = u*t := (Nat.div_mul_cancel (Nat.gcd_dvd_left n b)).symm
  have bw : b = w*t := (Nat.div_mul_cancel (Nat.gcd_dvd_right n b)).symm
  have uw : u < w := Nat.lt_of_mul_lt_mul_right (by rwa [← nu,← bw])
  have tw : t ≤ b := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n b)
  have wb : w ≤ b := Nat.div_le_self _ _
  have step : a+2 ≤ s := by
    obtain ⟨i,e⟩ := ha
    obtain ⟨j,f⟩ := hs
    omega
  have rstep : (a:ℝ)+2 ≤ s := by exact_mod_cast step
  have width : 2*(b:ℝ) ≤ H := by
    linarith only [ylo,yhi,mul_le_mul_of_nonneg_left rstep (Nat.cast_nonneg b)]
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have foot : 2 ≤ t*s := le_trans (by omega) (Nat.le_mul_of_pos_left _ tp)
  have next : (t:ℝ)*a ≤ (↑(t*s):ℝ)-2 := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left rstep (Nat.cast_nonneg t),
      show (1:ℝ) ≤ t by exact_mod_cast tp]
  have nr : (n:ℝ) = (u:ℝ)*t := by exact_mod_cast nu
  have br : (b:ℝ) = (w:ℝ)*t := by exact_mod_cast bw
  refine ⟨u,w,t*s,uw,Nat.coprime_div_gcd_div_gcd tp,large,?_,?_,
    dvd_mul_left _ _,?_,foot,?_,?_,?_,?_⟩
  · linarith only [width, show (w:ℝ) ≤ b by exact_mod_cast wb]
  · intro e
    have t2 : 2 ≤ t := by
      by_contra! bad
      rw [show t=1 by omega,one_mul] at e
      obtain ⟨i,f⟩ := hs
      omega
    have wr : 2*w ≤ b := by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left w t2).trans_eq bw.symm
    linarith only [width, show 2*(w:ℝ) ≤ b by exact_mod_cast wr]
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [width,bp,show (t:ℝ) ≤ b by exact_mod_cast tw]) (Nat.cast_nonneg s)
  · rw [nr,mul_assoc] at xlo
    exact xlo.trans (mul_le_mul_of_nonneg_left next (Nat.cast_nonneg u))
  · rwa [Nat.cast_mul,← mul_assoc,← nr]
  · rw [br,mul_assoc] at ylo
    exact ylo.trans (mul_le_mul_of_nonneg_left next (Nat.cast_nonneg w))
  · rwa [Nat.cast_mul,← mul_assoc,← br]

lemma same_den {r' v' : ℕ} (p : 0 < v) (q : 0 < v')
    (a : Nat.Coprime r v) (b : Nat.Coprime r' v')
    (e : (r:ℝ)/v = (r':ℝ)/v') : v = v' := by
  have z : r*v' = r'*v := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp e
  apply Nat.dvd_antisymm
  · exact a.symm.dvd_of_dvd_mul_left (show v ∣ r*v' by rw [z];exact dvd_mul_left _ _)
  exact b.symm.dvd_of_dvd_mul_left (show v' ∣ r'*v by rw [← z];exact dvd_mul_left _ _)

def rows (v g : ℕ) : Finset ℕ := Ioc (v*(g-2)) (v*g)

theorem distinct {s' r' v' g' j : ℕ}
    (a : Lane x y H s r v g) (b : Lane x y H s' r' v' g')
    (mark : g % 2 = g' % 2) (la : j ∈ rows v g) (lb : j ∈ rows v' g')
    (co : Nat.Coprime s s') :
    (r:ℝ)/v ≠ (r':ℝ)/v' := by
  intro eq
  have pv : 0 < v := Nat.zero_le r |>.trans_lt a.proper
  have pw : 0 < v' := Nat.zero_le r' |>.trans_lt b.proper
  have ev := same_den pv pw a.reduced b.reduced eq
  subst v'
  obtain ⟨l,u⟩ := mem_Ioc.mp la
  obtain ⟨l',u'⟩ := mem_Ioc.mp lb
  have t := Nat.lt_of_mul_lt_mul_left (l.trans_le u')
  have t' := Nat.lt_of_mul_lt_mul_left (l'.trans_le u)
  have ge : g = g' := by omega
  subst g'
  have p : 0 < g := by have := a.foot;omega
  have d := Nat.le_of_dvd p (co.mul_dvd_of_dvd_of_dvd a.divides b.divides)
  have sp : 0 < s := Nat.pos_of_dvd_of_pos a.divides p
  have lt : (g:ℝ) < s'*s := a.small.trans_lt
    (mul_lt_mul_of_pos_right b.large (by exact_mod_cast sp))
  exact lt.not_ge (by rw [mul_comm]; exact_mod_cast d)

end KanePacking.Rows
end

/- Source module RowFiber -/
section
namespace KanePacking.Rows
open Finset
noncomputable section
variable {x y H : ℝ} {s r v g j : ℕ}

lemma row_bounds (p : Lane x y H s r v g) (hj : j ∈ rows v g) :
    y-H/2 < j ∧ (j:ℝ) ≤ y+H/2 ∧
    x-H/2 ≤ (r:ℝ)/v*j ∧ (r:ℝ)/v*j ≤ x+H/2 := by
  obtain ⟨l,u⟩ := mem_Ioc.mp hj
  have pv : 0 < v := (Nat.zero_le r).trans_lt p.proper
  have v0 : (0:ℝ) < v := by positivity
  have l' : (v:ℝ)*((g:ℝ)-2) < j := by
    have h₀ := Nat.cast_sub (R:=ℝ) p.foot
    norm_num at h₀
    rw [← h₀]
    exact_mod_cast l
  have u' : (j:ℝ) ≤ v*g := by exact_mod_cast u
  refine ⟨p.ylo.trans_lt l',u'.trans p.yhi,p.xlo.trans ?_,le_trans ?_ p.xhi⟩
  · have a := mul_le_mul_of_nonneg_left l'.le (show 0 ≤ (r:ℝ)/v by positivity)
    rwa [← mul_assoc,div_mul_cancel₀ _ v0.ne'] at a
  have a := mul_le_mul_of_nonneg_left u' (show 0 ≤ (r:ℝ)/v by positivity)
  rwa [← mul_assoc,div_mul_cancel₀ _ v0.ne'] at a

lemma endpoint (p : Lane x y H s r v g) (hx : 0 < x) (hp : 0 ≤ H)
    (hm : H ≤ M x y) (hj : j ∈ rows v g) :
    1/(v:ℝ) ≤ (M x y+H)/x := by
  obtain ⟨l,u,b,_⟩ := row_bounds p hj
  have jx : x < (j:ℝ) := by unfold M at hm; linarith only [l,hm,hp]
  have pj := hx.trans jx
  have pv : 0 < v := (Nat.zero_le r).trans_lt p.proper
  have vv : (r:ℝ)+1 ≤ v := by exact_mod_cast p.proper
  have small : (r:ℝ)/v+1/v ≤ 1 := by
    rw [← add_div,div_le_iff₀ (by positivity),one_mul]
    exact vv
  have z := mul_le_mul_of_nonneg_right small pj.le
  rw [add_mul,one_mul] at z
  rw [le_div_iff₀ hx]
  refine (mul_le_mul_of_nonneg_left jx.le (by positivity : 0 ≤ 1/(v:ℝ))).trans ?_
  unfold M
  linarith only [z,b,u]

variable {S : Finset ℕ} {a b t : ℕ → ℕ} {R : ℝ}

lemma fixed (lane : ∀ i ∈ S, Lane x y H i (a i) (b i) (t i))
    (co : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → Nat.Coprime i l)
    (hit : ∀ i ∈ S, j ∈ rows (b i) (t i))
    (tag : ∀ i ∈ S, ∀ l ∈ S, t i % 2 = t l % 2)
    (cap : ∀ i ∈ S, (b i:ℝ) ≤ R)
    (pr : 0 < R) (hx : 0 < x) (hp : 0 ≤ H)
    (hm : H ≤ M x y) (lo : x ≤ (j:ℝ)) :
    ∑ i ∈ S, 1/(2*(b i:ℝ)) ≤ (R*(H/x)+(M x y+H)/x)/2 := by
  have pj := hx.trans_le lo
  have repr : (x+H/2)/j-(x-H/2)/j ≤ H/x := by
    rw [← sub_div,show x+H/2-(x-H/2)=H by ring]
    exact div_le_div_of_nonneg_left hp hx lo
  have m0 := hp.trans hm
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left repr pr.le) _) (by norm_num))
  refine row_charge (r:=a) pr
    (div_le_div_of_nonneg_right (by linarith only [hp]) pj.le)
    (div_nonneg (add_nonneg m0 hp) hx.le) ?_ ?_
  · intro i hi
    have p := lane i hi
    obtain ⟨_,_,l,u⟩ := row_bounds p (hit i hi)
    exact ⟨(Nat.zero_le _).trans_lt p.proper,cap i hi,
      (div_le_iff₀ pj).mpr l,(le_div_iff₀ pj).mpr u,endpoint p hx hp hm (hit i hi)⟩
  intro i hi l hl eq
  by_contra different
  exact distinct (lane i hi) (lane l hl) (tag i hi l hl)
    (hit i hi) (hit l hl) (co i hi l hl different) eq

theorem one_row (lane : ∀ i ∈ S, Lane x y H i (a i) (b i) (t i))
    (co : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → Nat.Coprime i l)
    (hit : ∀ i ∈ S, j ∈ rows (b i) (t i))
    (hx : 0 < x) (hp : 0 < H)
    (hm : H ≤ M x y) (lo : x ≤ (j:ℝ)) :
    ∑ i ∈ S, 1/(2*(b i:ℝ)) ≤ 3/8 * H^2/x+(M x y+H)/x := by
  let U := S.filter fun i => t i % 2 = 0
  let W := S.filter fun i => ¬ t i % 2 = 0
  have u : U ⊆ S := filter_subset _ _
  have w : W ⊆ S := filter_subset _ _
  have left := fixed (S:=U) (R:=H/4) (fun i h => lane i (u h))
    (fun i hi l hl => co i (u hi) l (u hl)) (fun i h => hit i (u h))
    (fun _ hi _ hl => (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
    (fun i h => by linarith only [(lane i (u h)).even (mem_filter.mp h).2])
    (by positivity) hx hp.le hm lo
  have right := fixed (S:=W) (R:=H/2) (fun i h => lane i (w h))
    (fun i hi l hl => co i (w hi) l (w hl)) (fun i h => hit i (w h))
    (fun i hi l hl => by have u0 := (mem_filter.mp hi).2; have w0 := (mem_filter.mp hl).2; omega)
    (fun i h => by linarith only [(lane i (w h)).width])
    (by positivity) hx hp.le hm lo
  rw [← sum_filter_add_sum_filter_not S (fun i => t i % 2 = 0)]
  refine (add_le_add left right).trans_eq ?_
  ring

end
end KanePacking.Rows
end

/- Source module RowCount -/
section
/-!
Sum over the common integer rows, using the two parity classes separately.
Each discarded power receives total weight one. Its rows sit strictly above
the lower boundary, so exactly H possible integer rows suffice.
-/
namespace KanePacking.Rows
open Finset
variable {x y : ℝ} {H : ℕ} {S : Finset ℕ} {a b t : ℕ → ℕ}

lemma weight {r v g i : ℕ} (h : Lane x y H i r v g) :
    ∑ _j ∈ rows v g, 1/(2*(v:ℝ)) = 1 := by
  have p : 0 < v := (Nat.zero_le r).trans_lt h.proper
  have e : (rows v g).card = 2*v := by
    rw [rows,Nat.card_Ioc,← Nat.mul_sub, Nat.sub_sub_self h.foot,Nat.mul_comm]
  rw [sum_const,nsmul_eq_mul,e,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma subset {r v g i : ℕ} (h : Lane x y H i r v g) (z : 0 ≤ y-(H:ℝ)/2) :
    rows v g ⊆ Ioc ⌊y-(H:ℝ)/2⌋₊ (⌊y-(H:ℝ)/2⌋₊+H) := by
  intro j hj
  obtain ⟨lo,hi,_⟩ := row_bounds h hj
  have l : (⌊y-(H:ℝ)/2⌋₊:ℝ) < j := (Nat.floor_le z).trans_lt lo
  have u := Nat.lt_floor_add_one (y-(H:ℝ)/2)
  have b : (j:ℝ) < (⌊y-(H:ℝ)/2⌋₊:ℝ)+H+1 := by linarith only [u,hi]
  exact mem_Ioc.mpr ⟨by exact_mod_cast l,Nat.le_of_lt_succ (by exact_mod_cast b)⟩

theorem count (lane : ∀ i ∈ S, Lane x y H i (a i) (b i) (t i))
    (co : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → Nat.Coprime i l)
    (hx : 0 < x) (hp : 0 < (H:ℝ)) (hm : (H:ℝ) ≤ M x y) :
    (S.card:ℝ) ≤ (H:ℝ)*(3/8*(H:ℝ)^2/x+(M x y+H)/x) := by
  classical
  let n := ⌊y-(H:ℝ)/2⌋₊
  let J := Ioc n (n+H)
  let f : ℕ → ℝ := fun i => 1/(2*(b i:ℝ))
  let keep : ℕ → ℕ → Prop := fun i j => j ∈ rows (b i) (t i)
  have z : 0 ≤ y-(H:ℝ)/2 := by unfold M at hm; linarith only [hx,hp,hm]
  have width : J.card = H := by simp [J]
  have each : ∀ i ∈ S, ∑ j ∈ J, (if keep i j then f i else 0) = 1 := by
    intro i hi
    rw [← sum_filter]
    have e : J.filter (keep i) = rows (b i) (t i) := by
      ext j
      rw [mem_filter]
      exact and_iff_right_of_imp (fun u => subset (lane i hi) z u)
    rw [e]
    exact weight (lane i hi)
  have line : ∀ j ∈ J, ∑ i ∈ S, (if keep i j then f i else 0) ≤
      3/8*(H:ℝ)^2/x+(M x y+H)/x := by
    intro j hj
    rw [←sum_filter]
    have l : n < j := (mem_Ioc.mp hj).1
    have low : x ≤ (j:ℝ) := by
      have e : y-(H:ℝ)/2 < (j:ℝ) := (Nat.floor_lt z).mp l
      unfold M at hm
      linarith only [hm,e,hp]
    let T := S.filter fun i => keep i j
    have sub : T ⊆ S := filter_subset _ _
    exact one_row (S:=T) (fun _ u => lane _ (sub u))
      (fun _ u _ v => co _ (sub u) _ (sub v)) (fun _ h => (mem_filter.mp h).2)
      hx hp hm low
  have h := sum_le_sum line
  rw [sum_comm,sum_congr rfl each,sum_const,sum_const,width,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at h
  exact h

end KanePacking.Rows
end

/- Source module RowTrim -/
section
/-! The discarded cardinality bound for pairwise coprime common moduli. -/
namespace KanePacking.Rows
open Finset Real
variable {x y : ℝ} {H : ℕ} {S : Finset ℕ} {n k : ℕ → ℕ}

lemma keep_minimum (S : Finset ℕ) (n k : ℕ → ℕ) :
    ∃ T ⊆ S, Set.InjOn (fun s => (n s,k s)) (T : Set ℕ) ∧
      ∀ s ∈ S \ T, ∃ d ∈ S, n d = n s ∧ k d = k s ∧ d < s := by
  classical
  let f := fun s => (n s,k s)
  let T := S.filter fun s => ∀ t ∈ S, f t = f s → s ≤ t
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · intro a ha b hb e
    obtain ⟨aS,m⟩ := mem_filter.mp (show a ∈ T from ha)
    obtain ⟨bS,l⟩ := mem_filter.mp (show b ∈ T from hb)
    exact le_antisymm (m b bS e.symm) (l a aS e)
  intro s hs
  obtain ⟨u,v⟩ := mem_sdiff.mp hs
  have z : ¬ ∀ d ∈ S, f d = f s → s ≤ d := fun h => v (mem_filter.mpr ⟨u,h⟩)
  push Not at z
  obtain ⟨d,w,e,small⟩ := z
  exact ⟨d,w,congrArg Prod.fst e,congrArg Prod.snd e,small⟩

theorem trim (good : Good x y H S n k)
    (large : ∀ i ∈ S, (H:ℝ) < i)
    (co : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → Nat.Coprime i l)
    (hx : 0 < x) (hp : 1 ≤ (H:ℝ)) (hm : (H:ℝ) ≤ M x y) :
    ∃ T ⊆ S, Set.InjOn (fun s => (n s,k s)) (T : Set ℕ) ∧
      (∑ s ∈ S, log (s:ℝ)) ≤ (∑ s ∈ T, log (s:ℝ)) +
        H*(3/8*(H:ℝ)^2/x+(M x y+H)/x)*log (M x y+H) := by
  obtain ⟨T,sub,inj,smaller⟩ := keep_minimum S n k
  have exists_dir : ∀ i ∈ S \ T, ∃ r v g, Lane x y H i r v g := by
    intro i hi
    have si := (mem_sdiff.mp hi).1
    obtain ⟨d,sd,e,f,lt⟩ := smaller i hi
    have l := (abs_le.mp (good.left d sd)).1
    have u := (abs_le.mp (good.left i si)).2
    have l' := (abs_le.mp (good.right d sd)).1
    have u' := (abs_le.mp (good.right i si)).2
    rw [e] at l
    rw [e,f] at l'
    refine extract (n:=n i) (b:=n i+k i) lt (Nat.lt_add_of_pos_right (good.pos _ si))
      (good.odd d sd) (good.odd i si) (large i si) (by linarith only [l])
      (by linarith only [u]) ?_ ?_
    · rw [Nat.cast_add]
      linarith only [l']
    rw [Nat.cast_add]
    linarith only [u']
  choose! a b t h using exists_dir
  have card := count h
    (fun _ hi _ hj => co _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1)
    hx (zero_lt_one.trans_le hp) hm
  have price : ∀ s ∈ S \ T, log (s:ℝ) ≤ log (M x y+H) := by
    intro s hs
    have st := (mem_sdiff.mp hs).1
    have sp := (zero_lt_one.trans_le hp).trans (large s st)
    have h1 := (abs_le.mp (good.left s st)).1
    have h2 := (abs_le.mp (good.right s st)).2
    have hk : 1 ≤ (k s:ℝ) := by exact_mod_cast good.pos s st
    apply log_le_log sp
    unfold M
    linarith only [h1,h2,le_mul_of_one_le_left sp.le hk]
  refine ⟨T,sub,inj,?_⟩
  rw [← sum_sdiff sub,add_comm]
  refine add_le_add le_rfl ((sum_le_sum price).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right card (log_nonneg (by linarith only [hp,hm]))

end KanePacking.Rows
end

/- Source module RowMass -/
section
/-!
The log mass left after deletion of repeated quotient pairs. At the
smaller threshold one needs the sharp Chebyshev constant only at BH,
where B ≥ 4. Each retained power has one prime base.
-/
namespace KanePacking.Rows
open Finset Real

lemma powers_coprime {N : ℕ} {A : ℝ} {s t : ℕ}
    (hs : s ∈ powers N A) (ht : t ∈ powers N A) (ne : s ≠ t) :
    Nat.Coprime s t := by
  obtain ⟨_,_,p,hp,rfl⟩ := power_facts hs
  obtain ⟨_,_,q,hq,rfl⟩ := power_facts ht
  have pq : p ≠ q := fun e => ne (congrArg (valuationPower N) e)
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr pq).pow_left _).pow_right _

lemma height {a c H : ℕ} (pa : 0 < a) (span : c = a+H) (large : 2 ≤ H)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3) : c ≤ H^3 := by
  have g : 2 ≤ (a:ℝ)+1 := by exact_mod_cast (show 2 ≤ a+1 by omega)
  have l : (1:ℝ)/2 ≤ log ((a:ℝ)+1) :=
    le_trans (by linarith only [log_two_gt_d9]) (log_le_log (by norm_num) g)
  have u : 2*(a+1) ≤ H^3 := by
    have i : (2:ℝ)*((a:ℝ)+1) ≤ (H:ℝ)^3 := by
      linarith only [cube,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (a:ℝ)+1)]
    exact_mod_cast i
  have j := Nat.mul_le_mul_right H (show 2 ≤ H^2 from
    (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left large 2))
  rw [show H^2*H = H^3 by ring] at j
  omega

lemma logarithm {H : ℝ} (h : 65536 ≤ H) : 4*log H+1 ≤ 0.001*H := by
  have hh : 0 < H := by linarith
  have g := tangent (show (0:ℝ)<2^16 by norm_num) hh
  rw [log_pow] at g
  norm_num only [Nat.cast_ofNat] at g
  linarith only [g,h,log_two_lt_d9]

noncomputable def error (x y H : ℝ) :=
  (3/8*H^2/x+(M x y+H)/x)*log (M x y+H)

def Required (x y H X : ℝ) : Prop :=
  ∀ B : ℝ, 4 ≤ B →
  ∃ (T : Finset ℕ) (n k : ℕ → ℕ), Good x y H T n k ∧
    Set.InjOn (fun s => (n s,k s)) (T : Set ℕ) ∧ (∀ s ∈ T, B*H < (s:ℝ)) ∧
    X ≤ 1.108*B-1+0.001+error x y H+(∑ s ∈ T, log (s:ℝ))/H

theorem required {a c u w H : ℕ} (pa : 0 < a) (span : c=a+H) (large : 65536 ≤ H)
    (cu : c ≤ u) (uw : u < w) (size : w-u ≤ H)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3)
    (eq : c.descFactorial H = w.descFactorial (w-u))
    (hm : (H:ℝ) ≤ M (mid a c) (mid u w)) :
    Required (mid a c) (mid u w) H (log ((a:ℝ)+1)-log H) := by
  intro B pb
  have hp : 0 < H := by omega
  have pr : 0 < (H:ℝ) := by exact_mod_cast hp
  have r : (65536:ℝ) ≤ H := by exact_mod_cast large
  have pc : 0 < c := by omega
  have hc : H ≤ c := by omega
  have xp : 0 < mid a c := by unfold mid; positivity
  have he := power_assignment (a:=a) cu uw (by omega) (by rwa [show c-a = H by omega]) (B*H)
  rw [show c-a = H by omega] at he
  obtain ⟨bd,n,k,good,ok⟩ := he
  have high : (H:ℝ) ≤ B*H := le_mul_of_one_le_left pr.le (by linarith only [pb])
  obtain ⟨T,sub,unique,small⟩ := trim good (fun _ h => high.trans_lt (ok _ h).2)
    (fun _ hs _ ht => powers_coprime hs ht) xp (by linarith only [r]) hm
  refine ⟨T,n,k,⟨fun _ h => good.odd _ (sub h),fun _ h => good.pos _ (sub h),
    fun _ h => good.left _ (sub h),fun _ h => good.right _ (sub h)⟩,
    unique,fun _ h => (ok _ (sub h)).2,?_⟩
  have hu := power_sum (A:=B*H) (Nat.choose_ne_zero hc) pc bd
  have ps := psi_from_262144 (x:=B*H)
    (by linarith only [mul_le_mul_of_nonneg_right pb pr.le,r])
  have cb := cubic_log hc hp (height pa span (by omega) cube)
  have bm := binomial_mass span hp
  unfold error
  rw [← sub_le_iff_le_add',le_div_iff₀ pr]
  linarith only [hu,ps,cb,bm,logarithm r,small]

end KanePacking.Rows
end

/- Source module MidBase -/
section
/-! Midpoint bounds using the lower bound for the upper endpoint obtained
from the finite prime strips. -/
noncomputable section
namespace KanePacking.Mid
open Real

def sigma (H : ℝ) : ℝ := 1 + (log H - log 65536)/8

structure Zone (x y H X : ℝ) : Prop where
  base : 65536 ≤ H
  cap : H ≤ 262144
  logH : 11.09 ≤ log H
  logCap : log H ≤ 12.48
  high : H < x
  floorY : 35.4 < ratioY x H
  ybound : log H + log (ratioY x H) - 0.001 ≤ X
  highX : 28 ≤ log H + X
  strong : 50 < Lam x y H
  lower : 1.997 * (log H + X) ≤ Lam x y H
  linked : 3.999 * D x y H * (log H + X) ≤ Lam x y H
  identity : D x y H * H = ratioY x H * Lam x y H
  dp : 0.003 < D x y H
  du : D x y H < 7.61
  gap : 1040 * H < M x y
  width : 64 * Lam x y H < H
  sig : 1 ≤ sigma H
  sig1 : sigma H ≤ 1.18
  sig2 : sigma H ≤ (12.48/11.09)^2
  adjust : 65536 * sigma H ≤ H
  cell_lower : 39 < Lam x y H / sigma H
  cell_upper : Lam x y H / sigma H < 870
  theta_id : theta (D x y H) (Lam x y H) = x*H/(M x y)^2

structure Data (H h z c w x y : ℝ) : Prop where
  base : 65536 ≤ H
  cap : H ≤ 262144
  left : 2 ≤ z
  high : 2520994705244 ≤ w
  identity : c+1 = z+H
  sep : c+h ≤ w
  drop : h+2 ≤ H
  lag : H ≤ h+30
  cube : 4*z*log z ≤ H^3
  step : h*(w-c) ≤ (H-h)*log c*w
  far : H*log z ≤ h*log w
  mx : x = z + (H-1)/2
  my : y = w - (h-1)/2

structure Size (H h z c w x y : ℝ) : Prop where
  data : Data H h z c w x y
  big : 2440000000000 ≤ z
  lc : 28 ≤ log z
  up : log z ≤ 28.58 * sigma H
  cap : log z ≤ 32.74
  hl : H ≤ 0.000001 * z
  left : z ≤ x
  near : x ≤ 1.000001 * z
  floor : 35.4 * H^2 < x
  logc : log c ≤ log z + 0.000001
  ht : 0 < H
  short : 0 < h
  xp : 0 < x
  mp : 0 < M x y

variable {H h z c w x y : ℝ}

lemma base_log : 11.09 ≤ log 65536 ∧ log 65536 ≤ 11.091 := by
  rw [show (65536:ℝ)=2^16 by norm_num,log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

lemma log_range (base : 65536 ≤ H) (cap : H ≤ 262144) :
    11.09 ≤ log H ∧ log H ≤ 12.48 := by
  constructor
  · exact base_log.1.trans (log_le_log (by norm_num) base)
  refine (log_le_log (by linarith only [base]) cap).trans ?_
  rw [show (262144:ℝ)=2^18 by norm_num,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_lt_d9]

lemma scalar (base : 65536 ≤ H) (cap : H ≤ 262144) :
    1 ≤ sigma H ∧ sigma H ≤ 1.18 ∧ sigma H ≤ (12.48/11.09)^2 ∧
    65536 * sigma H ≤ H := by
  have b := log_le_log (by norm_num) base
  have u := (log_range base cap).2
  have t := tangent (by norm_num : (0:ℝ) < 65536) (by linarith only [base] : 0 < H)
  unfold sigma
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [b]
  · linarith only [base_log.1,u]
  · linarith only [base_log.1,u]
  · linarith only [t,base]

lemma cubic_log_bound (pos : 0 < z) (H : ℝ)
    (large : 28 ≤ log z) (cube : 4*z*log z ≤ H^3) :
    log z ≤ 3 * log H - 4.7 := by
  have lp : 0 < log z := by linarith only [large]
  have s : (2:ℝ)^2 * 5^5 ≤ (4*log z)^2 := by
    exact le_trans (by norm_num : (2:ℝ)^2 * 5^5 ≤ 112^2)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [large]) 2)
  have v := log_le_log (by norm_num) s
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow] at v
  norm_num only [Nat.cast_ofNat] at v
  have t := log_le_log (by positivity : 0 < z*(4*log z))
    (show z*(4*log z) ≤ H^3 by linarith only [cube])
  rw [log_mul pos.ne' (by positivity),log_pow] at t
  norm_num only [Nat.cast_ofNat] at t
  linarith only [t,v,log_two_gt_d9,log_five_gt_d9]

lemma top_z (b : Data H h z c w x y) : 2440000000000 ≤ z := by
  have pp : 0 < z := by linarith only [b.left]
  have hp : 0 < H := by linarith only [b.base]
  have cp : 1 ≤ c := by linarith only [b.identity,b.left,b.base]
  have wp : 0 ≤ w := by linarith only [b.high]
  have l : 0.5 ≤ log z :=
    (by linarith only [log_two_gt_d9] : (0.5:ℝ) ≤ log 2).trans (log_le_log (by norm_num) b.left)
  have hh : 2*H ≤ H^3 := by
    have y : 2 ≤ H^2 := (by norm_num : (2:ℝ) ≤ 65536^2).trans
      (pow_le_pow_left₀ (by norm_num) b.base 2)
    linarith only [mul_le_mul_of_nonneg_left y hp.le]
  have cc : c ≤ H^3 := by
    linarith only [b.cube,hh,mul_le_mul_of_nonneg_left l pp.le,b.identity]
  have top := log_le_log (by linarith only [cp]) cc
  rw [log_pow] at top
  norm_num only [Nat.cast_ofNat] at top
  have lc : log c ≤ 37.44 := by linarith only [top,(log_range b.base b.cap).2]
  have hw : 65506 ≤ h := by linarith only [b.base,b.lag]
  have g := mul_le_mul_of_nonneg_right hw (show 0 ≤ w-c by linarith only [hw,b.sep])
  have f := b.step.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (show H-h ≤ 30 by linarith only [b.lag]) lc (log_nonneg cp) (by norm_num)) wp)
  linarith only [g,f,b.high,b.identity,b.cap]

end KanePacking.Mid
end
end

/- Source module RampCertRules -/
section
namespace KanePacking.RampCert
open Real

structure Region (x y H d g h W V t T G : ℝ) : Prop where
  sc : Ramp.Scale0 x y H d h W V
  high : 65536 ≤ h
  cap : D x y H ≤ g
  gap : 1040*H ≤ M x y
  width : 64*Lam x y H ≤ H
  base : 11 ≤ t
  lower : t ≤ log H
  upper : log H ≤ T
  cost : 2*t ≤ G
  reach : 2*t+log (g+1/h) ≤ G

structure Rules (x y H : ℝ) : Prop where
  err : ∀ {d g h W V t T G Y : ℝ},
    Region x y H d g h W V t T G →
    0 < Y → Y ≤ ratioY x H →
    Rows.error x y H ≤ log H/t*((V/h+0.501/Y)*G)
  single : ∀ {d g h W V t T G B L : ℝ},
    Region x y H d g h W V t T G →
    4 ≤ B → t+log B ≤ L → g+1/h ≤ B →
    let P := ratio d h
    let U := infl V h
    0 < slope P U W d → slope P U W d < 1 → loss P B*offset P U W d < 1 →
    PackLimit x y H B (log H/t*tail0 P U W g B d L T G)
  split : ∀ {d g h W V t T G B S L : ℝ},
    Region x y H d g h W V t T G →
    4 ≤ B → t+log B ≤ L → 0 < S →
    let P := ratio d h
    let U := infl V h
    0 < slope P U W S → slope P U W S < 1 → loss P B*offset P U W S < 1 →
    PackLimit x y H B (log H/t*tailS P U W g B S L)

end KanePacking.RampCert
end

/- Source module ScaleLogs -/
section
/-! Rescale all logarithmic prices by log H / t. -/
namespace KanePacking.RampCert
open Real

variable {x y H d g h W V t T G B L Y : ℝ}

lemma Region.tp (s : Region x y H d g h W V t T G) : 0 < t :=
  by linarith only [s.base]

lemma Region.gp (s : Region x y H d g h W V t T G) : 0 < g :=
  s.sc.dp.trans_le s.cap

lemma Region.rate (s : Region x y H d g h W V t T G) : 1 ≤ log H/t :=
  (one_le_div s.tp).mpr s.lower

lemma Region.common_log (s : Region x y H d g h W V t T G) :
    log (M x y + H) ≤ log H/t*G := by
  have h₀ := s.sc.hp
  have hh := s.sc.hh
  have hm := hh.trans s.sc.mm
  have gp := s.gp
  have u : M x y ≤ g*H^2 := (div_le_iff₀ (by positivity)).mp s.cap
  have v : H ≤ 1/h*H^2 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ h₀]
    linarith only [mul_le_mul_of_nonneg_left s.sc.hH hh.le]
  have a := log_le_log (add_pos hm hh) (show M x y+H ≤ (g+1/h)*H^2 by
    rw [add_mul]
    exact add_le_add u v)
  rw [log_mul (by positivity) (by positivity),log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  have z := mul_le_mul_of_nonneg_right s.rate (sub_nonneg.mpr s.cost)
  have r : log H/t*t = log H := div_mul_cancel₀ _ s.tp.ne'
  linarith only [a,z,r,s.reach]

lemma Region.log_bound (s : Region x y H d g h W V t T G)
    (hb : 4 ≤ B) (hl : t+log B ≤ L) :
    0 ≤ L ∧ log H+log B ≤ (log H/t)*L := by
  have blog := log_nonneg (show 1 ≤ B by linarith only [hb])
  have z := mul_le_mul_of_nonneg_right s.rate (show 0 ≤ L-t by linarith only [hl,blog])
  have r : log H/t*t = log H := div_mul_cancel₀ _ s.tp.ne'
  exact ⟨by linarith only [hl,blog,s.base],by linarith only [hl,z,r]⟩

lemma Region.q_log (s : Region x y H d g h W V t T G)
    (hb : 4 ≤ B) (lb : g+1/h ≤ B) : log (Q H B (D x y H)) ≤ T := by
  have hh := s.sc.hh
  have h₀ := s.sc.hp
  have bp : 0 < B := by linarith only [hb]
  have a : 1 ≤ 1/h*H := by rw [one_div,inv_mul_eq_div,one_le_div h₀]; exact s.sc.hH
  have b : D x y H*H+1 ≤ H*B :=
    by linarith only [a,mul_le_mul_of_nonneg_right s.cap hh.le,mul_le_mul_of_nonneg_right lb hh.le]
  have dp := s.sc.dp
  exact (log_le_log (by positivity)
    ((div_le_iff₀ bp).mpr b)).trans s.upper

lemma Region.row_error (s : Region x y H d g h W V t T G)
    (yp : 0 < Y) (yt : Y ≤ ratioY x H) :
    Rows.error x y H ≤ log H/t*((V/h+0.501/Y)*G) := by
  have hh := s.sc.hh
  have hx := s.sc.hx
  have hm := hh.trans s.sc.mm
  have aa : M x y/x ≤ V/h := by
    calc
      _ = Lam x y H/H := by unfold Lam; field_simp
      _ ≤ _ := s.sc.vl
  have bb : 3/8*H^2/x + H/x ≤ 0.501/Y := by
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.501) yp yt)
    unfold ratioY
    rw [div_div_eq_mul_div]
    field_simp
    linarith only [s.high,s.sc.hH]
  have ab : 3/8*H^2/x + (M x y+H)/x ≤ V/h+0.501/Y := by
    rw [add_div (M x y)]
    linarith only [aa,bb]
  have e := mul_le_mul ab s.common_log
    (log_nonneg (by linarith only [s.high,s.sc.hH,hm]))
    (by have := s.sc.hp; have := s.sc.vp; positivity)
  exact e.trans_eq (by ring)

end KanePacking.RampCert
end

/- Source module ScaleFactors -/
section
namespace KanePacking.RampCert
open Real

/-- Data needed by both price formulas. D₀ is the actual dimensionless displacement. -/
structure Major (H q₀ C E₀ Z e D₀ P U W B S r : ℝ) : Prop where
  pp : 0 < P
  wp : 0 < W
  bp : 0 < B
  up : 0 < U
  sp : 0 < S
  rp : 0 < r
  dp : 0 < D₀
  q0 : 0 < q₀/H
  eq0 : 0 < E₀*q₀
  cq0 : 0 < C*q₀
  ch0 : 0 < C*H/r
  z0 : 1 ≤ Z
  e0 : 0 ≤ e
  qf : q₀/H ≤ (1+P)/B*D₀
  eq : E₀*q₀ ≤ loss P B
  cq : C*q₀ ≤ U*(1+P)/(B*W)
  ch : C*H/r ≤ U/(W*S)
  top : Z ≤ offset P U W S
  rate : e ≤ slope P U W S

variable {x y H d g h W V t T G B S r : ℝ}

lemma Region.ratio_ok (s : Region x y H d g h W V t T G) :
    0 < ratio d h ∧ ratio d h < 1 ∧ H/M x y ≤ ratio d h := by
  have hm := s.sc.hh.trans s.sc.mm
  have dp := s.sc.hd
  have hp := s.sc.hp
  have hh := s.sc.hh
  have v : d*h ≤ M x y/H := by
    rw [← show D x y H*H = M x y/H by unfold D; field_simp]
    exact mul_le_mul s.sc.dd s.sc.hH hp.le s.sc.dp.le
  unfold ratio
  refine ⟨lt_min (by norm_num) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  apply le_min
  · rw [div_le_div_iff₀ hm (by norm_num)]
    linarith only [s.gap]
  · rw [div_le_div_iff₀ hm (by positivity)]
    linarith only [(le_div_iff₀ hh).mp v]

lemma Region.factor (s : Region x y H d g h W V t T G) :
    M x y/(M x y-H) ≤ 1/(1-ratio d h) := by
  have hm := s.sc.hh.trans s.sc.mm
  have z := (div_le_iff₀ hm).mp s.ratio_ok.2.2
  rw [div_le_div_iff₀ (sub_pos.mpr s.sc.mm) (sub_pos.mpr s.ratio_ok.2.1)]
  linarith only [z]

lemma Region.center_displacement (s : Region x y H d g h W V t T G) :
    Centered.coef x y*H*D x y H ≤ infl V h/W := by
  have hh := s.sc.hh
  have hm := hh.trans s.sc.mm
  have hx := s.sc.hx
  have cpos : 0 < Centered.coef x y := s.sc.bounds.1
  have wp := s.sc.wp
  have val : Centered.coef x y*H*D x y H*Lam x y H = 1+(Lam x y H/H)/2 := by
    unfold Centered.coef D Lam M
    unfold M at hm
    field_simp
    ring
  rw [le_div_iff₀ wp]
  have dp := s.sc.dp
  have m := mul_le_mul_of_nonneg_left s.sc.wl
    (show 0 ≤ Centered.coef x y*H*D x y H by positivity)
  unfold infl
  rw [show V/(2*h) = (V/h)/2 by ring]
  linarith only [val,m,s.sc.vl]

lemma Region.center_cost (s : Region x y H d g h W V t T G)
    (sp : 0 < S) (rp : 0 < r) (sr : S ≤ D x y H*r) :
    Centered.coef x y*H/r ≤ infl V h/(W*S) := by
  have hh := s.sc.hh
  have cp : 0 < Centered.coef x y := s.sc.bounds.1
  have wp := s.sc.wp
  rw [div_le_div_iff₀ rp (by positivity)]
  have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ wp).mp s.center_displacement) rp.le
  linarith only [b,mul_le_mul_of_nonneg_left sr (show 0 ≤ Centered.coef x y*H*W by positivity)]

lemma Region.quotient (s : Region x y H d g h W V t T G) (bp : 0 < B) :
    Q H B (D x y H)/H ≤ (1+ratio d h)/B*D x y H := by
  have hm := s.sc.hh.trans s.sc.mm
  have hh := s.sc.hh
  have r := (div_le_iff₀ hm).mp s.ratio_ok.2.2
  unfold Q D
  field_simp
  linarith only [r]

end KanePacking.RampCert
end

/- Source module ScaleMajor -/
section
namespace KanePacking.RampCert
open Real
variable {x y H d g h W V t T G B S r : ℝ}

lemma Region.noise (s : Region x y H d g h W V t T G) (bp : 0 < B) :
    Centered.noise H (M x y)*Q H B (D x y H) ≤ loss (ratio d h) B := by
  have hh := s.sc.hh
  have hm := hh.trans s.sc.mm
  have den := sub_pos.mpr s.sc.mm
  have pp := s.ratio_ok.1
  have ep : 0 < Centered.noise H (M x y) := div_pos hh den
  calc
    _ = (Centered.noise H (M x y)*H)*(Q H B (D x y H)/H) := by field_simp
    _ ≤ (Centered.noise H (M x y)*H)*((1+ratio d h)/B*D x y H) :=
      mul_le_mul_of_nonneg_left (s.quotient bp) (by positivity)
    _ = (1+ratio d h)/B*(M x y/(M x y-H)) := by unfold Centered.noise D; field_simp
    _ ≤ (1+ratio d h)/B*(1/(1-ratio d h)) :=
      mul_le_mul_of_nonneg_left s.factor (by positivity)
    _ = _ := by unfold loss; ring

lemma Region.center_q (s : Region x y H d g h W V t T G) (bp : 0 < B) :
    Centered.coef x y*Q H B (D x y H) ≤ infl V h*(1+ratio d h)/(B*W) := by
  have hh := s.sc.hh
  have cp : 0 < Centered.coef x y := s.sc.bounds.1
  have pp := s.ratio_ok.1
  calc
    _ = (Centered.coef x y*H)*(Q H B (D x y H)/H) := by field_simp
    _ ≤ (Centered.coef x y*H)*((1+ratio d h)/B*D x y H) :=
      mul_le_mul_of_nonneg_left (s.quotient bp) (by positivity)
    _ = (1+ratio d h)/B*(Centered.coef x y*H*D x y H) := by ring
    _ ≤ (1+ratio d h)/B*(infl V h/W) :=
      mul_le_mul_of_nonneg_left s.center_displacement (by positivity)
    _ = _ := by ring

lemma Region.major (s : Region x y H d g h W V t T G)
    (bp : 0 < B) (sp : 0 < S) (rp : 0 < r) (sr : S ≤ D x y H*r) :
    let q₀ := Q H B (D x y H)
    let C := Centered.coef x y
    let E₀ := Centered.noise H (M x y)
    let e := Centered.slope H (M x y) C r
    let Z := Centered.top H (M x y) e
    Major H q₀ C E₀ Z e (D x y H) (ratio d h) (infl V h) W B S r := by
  let C := Centered.coef x y
  let e := Centered.slope H (M x y) C r
  have hh := s.sc.hh
  have hm := hh.trans s.sc.mm
  have cp : 0 < C := s.sc.bounds.1
  have wp := s.sc.wp
  have dp := s.sc.dp
  have up : 0 < infl V h := s.sc.mu_pos
  have den := sub_pos.mpr s.sc.mm
  have pp := s.ratio_ok.1
  have ep : 0 < e := by unfold e Centered.slope; positivity
  have price : e ≤ slope (ratio d h) (infl V h) W S := by
    calc
      _ = 4*(C*H/r)*(M x y/(M x y-H)) := by unfold e Centered.slope; field_simp
      _ ≤ 4*(infl V h/(W*S))*(1/(1-ratio d h)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (s.center_cost sp rp sr) (by norm_num))
          s.factor (by positivity) (by positivity)
      _ = _ := by unfold slope; ring
  have qp : 0 < Q H B (D x y H) := by unfold Q; positivity
  have np : 0 < Centered.noise H (M x y) := div_pos hh den
  refine ⟨pp,wp,bp,up,sp,rp,dp,div_pos qp hh,mul_pos np qp,mul_pos cp qp,
    div_pos (mul_pos cp hh) rp,?_,ep.le,s.quotient bp,s.noise bp,s.center_q bp,
    s.center_cost sp rp sr,?_,price⟩
  · exact le_add_of_nonneg_right (div_pos (mul_pos ep hh) (by positivity)).le
  · have z := mul_le_mul price s.ratio_ok.2.2 (div_pos hh hm).le (ep.le.trans price)
    change 1 + e*H/(2*M x y) ≤ 1+slope (ratio d h) (infl V h) W S*ratio d h/2
    rw [show e*H/(2*M x y) = e*(H/M x y)/2 by ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right z (by norm_num))

end KanePacking.RampCert
end

/- Source module ScaleSingle -/
section
namespace KanePacking.RampCert.Major
variable {H q₀ C E₀ Z e D₀ P U W B S r g L T G A : ℝ}

lemma q_cap (a : Major H q₀ C E₀ Z e D₀ P U W B S r) (cap : D₀ ≤ g) :
    q₀/H ≤ (1+P)/B*g := by
  have pp := a.pp
  have bp := a.bp
  exact a.qf.trans (mul_le_mul_of_nonneg_left cap (by positivity))

lemma combined (a : Major H q₀ C E₀ Z e D₀ P U W B S r) :
    E₀*q₀*Z ≤ loss P B*offset P U W S :=
  mul_le_mul a.eq a.top (zero_le_one.trans a.z0) (a.eq0.le.trans a.eq)

lemma nonneg (a : Major H q₀ C E₀ Z e D₀ P U W B S r) :
    0 ≤ Z-Centered.drop e/2 := by unfold Centered.drop; linarith only [a.z0,a.e0]

lemma denom {x z u v : ℝ} (h : x ≤ z) (zp : 0 ≤ z) (i : u ≤ v) (vp : v < 1) :
    x/(1-u) ≤ z/(1-v) :=
  (div_le_div_of_nonneg_right h (sub_nonneg.mpr (i.trans vp.le))).trans
    (div_le_div_of_nonneg_left zp (sub_pos.mpr vp) (sub_le_sub_left i _))

lemma single (a : Major H q₀ C E₀ Z e D₀ P U W B S 1) (cap : D₀ ≤ g)
    (one : 1 ≤ A) (lp : 0 ≤ L) (tp : 0 ≤ T) (gp : 0 ≤ G)
    (tight : loss P B*offset P U W S < 1) :
    Centered.price0 H q₀ C E₀ Z (Centered.drop e) (A*L) T (A*G) ≤
      A*tail0 P U W g B S L T G := by
  have ap := zero_lt_one.trans_le one
  have hL : A*L+1 ≤ A*(L+1) := by linarith only [one]
  have left := mul_le_mul (a.q_cap cap) hL (by positivity) (a.q0.le.trans (a.q_cap cap))
  have shape : 2*Z-Centered.drop e ≤ 2*offset P U W S-1+slope P U W S := by
    unfold Centered.drop
    linarith only [a.top,a.rate]
  have shape0 : 0 ≤ 2*Z-Centered.drop e := by linarith only [a.nonneg]
  have r := mul_le_mul a.eq shape shape0 (a.eq0.le.trans a.eq)
  have rq := add_le_add r (mul_le_mul_of_nonneg_left a.cq (by norm_num : (0:ℝ) ≤ 2))
  have rp := mul_nonneg a.eq0.le shape0
  have rp' := add_nonneg rp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) a.cq0.le)
  have first := mul_le_mul rq hL (by positivity) (rp'.trans rq)
  have cc := a.ch
  rw [div_one] at cc
  have second := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cc (by norm_num : (0:ℝ) ≤ 2))
      (show 0 ≤ 1/2+T by positivity)) (show 0 ≤ A*G by positivity)
  have sp := a.sp
  have wp := a.wp
  have up := a.up
  have num := add_le_add first second
  have rhs := add_nonneg (mul_nonneg (rp'.trans rq) (show 0 ≤ A*(L+1) by positivity))
    (show 0 ≤ 2*(U/(W*S))*(1/2+T)*(A*G) by positivity)
  have bound := add_le_add left (denom num rhs a.combined tight)
  unfold Centered.price0 tail0
  dsimp only
  rw [mul_assoc 2 C q₀,mul_assoc 2 C H]
  exact bound.trans_eq (by ring)

end KanePacking.RampCert.Major
end

/- Source module ScaleSplit -/
section
namespace KanePacking.RampCert.Major
variable {H q₀ C E₀ Z e D₀ P U W B S r g L A : ℝ}

lemma split_base (a : Major H q₀ C E₀ Z e D₀ P U W B S r)
    (cap : D₀ ≤ g) (sr : D₀*r = S) (one : 1 ≤ A) (lp : 0 ≤ L) :
    q₀/H*(A*L+1+r*(2*(A*L)+4)) ≤
      A*((1+P)/B*g*(L+1)+(1+P)/B*S*(2*L+4)) := by
  have ap := zero_lt_one.trans_le one
  have qr := mul_le_mul_of_nonneg_right a.qf a.rp.le
  rw [mul_assoc _ D₀, sr] at qr
  have first := mul_le_mul (a.q_cap cap) (show A*L+1 ≤ A*(L+1) by linarith only [one])
    (by positivity) (a.q0.le.trans (a.q_cap cap))
  have second := mul_le_mul qr (show 2*(A*L)+4 ≤ A*(2*L+4) by linarith only [one])
    (by positivity) ((mul_nonneg a.q0.le a.rp.le).trans qr)
  rw [mul_add,← mul_assoc (q₀/H) r]
  exact (add_le_add first second).trans_eq (by ring)

lemma split_shape (a : Major H q₀ C E₀ Z e D₀ P U W B S r)
    (cap : D₀ ≤ g) (sr : D₀*r = S) (one : 1 ≤ A) (lp : 0 ≤ L) :
    E₀*q₀*((Z-Centered.drop e/2)*(A*L+1)+Z/(2*r)*(2*(A*L)/3+4/9)) ≤
      A*(loss P B*((1/2+slope P U W S*(1+P)/2)*(L+1)+
        offset P U W S*g/(2*S)*(2*L/3+4/9))) := by
  have ap := zero_lt_one.trans_le one
  have rp := a.rp
  have sp := a.sp
  have zp := zero_lt_one.trans_le a.z0
  have shape : Z-Centered.drop e/2 ≤ 1/2+slope P U W S*(1+P)/2 := by
    have h := a.top
    unfold offset at h
    unfold Centered.drop
    linarith only [h,a.rate]
  have t : Z/(2*r) ≤ offset P U W S*g/(2*S) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← sr]
    have prod := mul_le_mul a.top cap a.dp.le (zp.le.trans a.top)
    rw [← sr] at prod
    linarith only [mul_le_mul_of_nonneg_right prod rp.le]
  have l := mul_le_mul shape (show A*L+1 ≤ A*(L+1) by linarith only [one])
    (by positivity) (a.nonneg.trans shape)
  have u := mul_le_mul t (show 2*(A*L)/3+4/9 ≤ A*(2*L/3+4/9) by linarith only [one])
    (by positivity) ((show 0 ≤ Z/(2*r) by positivity).trans t)
  have z := mul_le_mul a.eq (add_le_add l u)
    (add_nonneg (mul_nonneg a.nonneg (by positivity)) (by positivity)) (a.eq0.le.trans a.eq)
  exact z.trans_eq (by ring)

lemma split_center (a : Major H q₀ C E₀ Z e D₀ P U W B S r)
    (cap : D₀ ≤ g) (sr : D₀*r = S) (one : 1 ≤ A) (lp : 0 ≤ L) :
    C*H/r*(2*(A*L)+4+(A*L+1)/(3*r)) ≤
      A*(U/(W*S)*(2*L+4+g/(3*S)*(L+1))) := by
  have ap := zero_lt_one.trans_le one
  have rp := a.rp
  have sp := a.sp
  have t : 1/(3*r) ≤ g/(3*S) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← sr]
    linarith only [mul_le_mul_of_nonneg_right cap rp.le]
  have v := mul_le_mul t (show A*L+1 ≤ A*(L+1) by linarith only [one])
    (by positivity) ((show 0 ≤ 1/(3*r) by positivity).trans t)
  rw [div_mul_eq_mul_div,one_mul] at v
  have z := mul_le_mul a.ch
    (add_le_add (show 2*(A*L)+4 ≤ A*(2*L+4) by linarith only [one]) v)
    (by positivity) (a.ch0.le.trans a.ch)
  exact z.trans_eq (by ring)

lemma split (a : Major H q₀ C E₀ Z e D₀ P U W B S r)
    (cap : D₀ ≤ g) (sr : D₀*r = S) (one : 1 ≤ A) (lp : 0 ≤ L)
    (tight : loss P B*offset P U W S < 1) :
    Centered.priceS H q₀ C E₀ Z (Centered.drop e) r (A*L) ≤
      A*tailS P U W g B S L := by
  have ap := zero_lt_one.trans_le one
  have rp := a.rp
  have zp := zero_lt_one.trans_le a.z0
  have h := a.split_shape cap sr one lp
  have ql := mul_le_mul a.cq (show A*L+1 ≤ A*(L+1) by linarith only [one])
    (by positivity) (a.cq0.le.trans a.cq)
  have inside := add_le_add (add_le_add h ql) (a.split_center cap sr one lp)
  have pos : 0 ≤ E₀*q₀*((Z-Centered.drop e/2)*(A*L+1)+Z/(2*r)*(2*(A*L)/3+4/9)) +
      C*q₀*(A*L+1)+C*H/r*(2*(A*L)+4+(A*L+1)/(3*r)) := by
    exact add_nonneg (add_nonneg
      (mul_nonneg a.eq0.le (add_nonneg (mul_nonneg a.nonneg (by positivity)) (by positivity)))
      (mul_nonneg a.cq0.le (by positivity))) (mul_nonneg a.ch0.le (by positivity))
  have den := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (sub_pos.mpr tight) (sub_le_sub_left a.combined 1)
  have u := mul_le_mul den inside pos (div_nonneg (by norm_num) (sub_nonneg.mpr tight.le))
  have b := add_le_add (a.split_base cap sr one lp) u
  unfold Centered.priceS tailS
  dsimp only
  exact b.trans_eq (by ring)

end KanePacking.RampCert.Major
end

/- Source module ScaleRules -/
section
/-! Common normalized interface to the row error and the two tails. -/
namespace KanePacking.RampCert
open Real

theorem scale_rules {x y H : ℝ}
    (single : 0 < x → 0 < H → H < M x y → Centered.Single x y H)
    (split : 0 < x → 0 < H → H < M x y → Centered.Split x y H) :
    Rules x y H := by
  constructor
  · intro d g h W V t T G Y s yp yt
    exact s.row_error yp yt
  · intro d g h W V t T G B L s hb hl lb
    dsimp only
    intro _ e tight U n k good unique cut
    have bp : 1 < B := by linarith only [hb]
    have tp := (s.tp.trans_le (s.lower.trans s.upper)).le
    have gp : 0 ≤ G := by linarith only [s.cost,s.base]
    have ap := zero_le_one.trans s.rate
    obtain ⟨lp,lc⟩ := s.log_bound hb hl
    have a := s.major (zero_lt_one.trans bp) s.sc.hd zero_lt_one (by simpa using s.sc.dd)
    have raw := single s.sc.hx s.sc.hh s.sc.mm bp (mul_nonneg ap lp) lc tp
      (mul_nonneg ap gp) s.common_log (s.q_log hb lb)
      (a.rate.trans_lt e) (a.combined.trans_lt tight) good unique cut
    exact raw.trans (a.single s.cap s.rate lp tp gp tight)
  · intro d g h W V t T G B S L s hb hl sp
    dsimp only
    intro _ e tight U n k good unique cut
    have bp : 1 < B := by linarith only [hb]
    have ap := zero_le_one.trans s.rate
    have rp := div_pos sp s.sc.dp
    have sr : D x y H*(S/D x y H) = S := by have dp := s.sc.dp; field_simp
    obtain ⟨lp,lc⟩ := s.log_bound hb hl
    have a := s.major (zero_lt_one.trans bp) sp rp sr.ge
    have raw := split s.sc.hx s.sc.hh s.sc.mm bp (mul_nonneg ap lp) lc rp
      (a.rate.trans_lt e) (a.combined.trans_lt tight) good unique cut
    exact raw.trans (a.split s.cap sr s.rate lp tight)

end KanePacking.RampCert
end

/- Source module MidLow -/
section
namespace KanePacking.Mid
open Real
variable {H h z c w x y : ℝ}

theorem size (b : Data H h z c w x y) : Size H h z c w x y := by
  have big := top_z b
  have zp : 0 < z := by linarith only [big]
  have hp : 0 < H := by linarith only [b.base]
  have sh : 0 < h := by linarith only [b.lag,b.base]
  have xx : z ≤ x := by linarith only [b.mx,b.base]
  have lc : 28 ≤ log z := by
    have t := log_le_log (by norm_num : (0:ℝ)<2^41) (show 2^41 ≤ z by linarith only [big])
    rw [log_pow] at t
    norm_num only [Nat.cast_ofNat] at t
    linarith only [t,log_two_gt_d9]
  have cp : 0 < c := by linarith only [b.identity,b.base,b.left]
  have hi := cubic_log_bound zp H lc b.cube
  refine ⟨b,big,lc,?_,?_,?_,xx,?_,?_,?_,hp,sh,zp.trans_le xx,?_⟩
  · unfold sigma
    linarith only [hi,base_log.2,(log_range b.base b.cap).1]
  · linarith only [hi,(log_range b.base b.cap).2]
  · linarith only [b.cap,big]
  · linarith only [b.mx,b.cap,big]
  · have v := pow_le_pow_left₀ hp.le b.cap 2
    linarith only [big,xx,v]
  · apply le_of_mul_le_mul_left _ zp
    linarith only [tangent zp cp,b.identity,big,b.cap]
  · unfold M
    linarith only [b.mx,b.my,b.identity,b.sep,b.drop,sh]

lemma lower_lam (v : Size H h z c w x y) : 1.997 * log z ≤ Lam x y H := by
  have b := v.data
  have zp : 0 < z := by linarith only [v.big]
  have wp : 0 < w := by linarith only [b.high]
  have lz : 0 ≤ log z := by linarith only [v.lc]
  have wz : 0 ≤ w-z := by linarith only [b.identity,b.base,b.sep,v.short]
  have ht : h*(w-z) ≤ H*(w-z) := mul_le_mul_of_nonneg_right
    (by linarith only [b.drop]) wz
  have t0 : 2*log z ≤ h*(log w-log z) := by
    linarith only [b.far,mul_le_mul_of_nonneg_right b.drop lz]
  have t : 2*z*log z ≤ H*(w-z) := by
    linarith only [mul_le_mul_of_nonneg_left t0 zp.le,ht,
      mul_le_mul_of_nonneg_left (tangent zp wp) v.short.le]
  have disp : w-z ≤ M x y + H := by
    unfold M
    linarith only [b.mx,b.my,b.drop]
  unfold Lam
  rw [le_div_iff₀ v.xp]
  linarith only [t,mul_le_mul_of_nonneg_left disp v.ht.le,v.floor,v.near,
    mul_le_mul_of_nonneg_right v.near lz,mul_le_mul_of_nonneg_left v.lc zp.le,zp]

lemma linked (v : Size H h z c w x y) :
    3.999 * D x y H * log z ≤ Lam x y H := by
  have hp := v.ht
  have xp := v.xp
  have mp := v.mp
  have lz : 0 ≤ log z := by linarith only [v.lc]
  have s : 3.999*x*log z ≤ H^3 := by
    linarith only [v.data.cube, mul_le_mul_of_nonneg_right v.near lz,
      show 0 < H^3 by positivity]
  unfold D Lam
  field_simp
  linarith only [s]

lemma y_lower (v : Size H h z c w x y) :
    log H + log (ratioY x H) - 0.001 ≤ log z - log H := by
  have hp := v.ht
  have zp : 0 < z := by linarith only [v.big]
  have l : log x - log z ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [tangent zp v.xp,v.near,zp]
  unfold ratioY
  rw [log_div v.xp.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [l]

lemma d_lower (v : Size H h z c w x y) :
    1040 * H < M x y ∧ 0.003 < D x y H := by
  have low := lower_lam v
  have lm : 50 < Lam x y H := by linarith only [low,v.lc]
  have a : 35.4 < ratioY x H := (lt_div_iff₀ (pow_pos v.ht 2)).mpr v.floor
  have prod := mul_lt_mul_of_pos_left lm (show 0 < ratioY x H by linarith only [a])
  have m : 1040 < D x y H * H := by
    linarith only [prod,a,ratio_identity (y:=y) v.ht v.xp]
  have gap : 1040*H < M x y := by
    have hp := v.ht
    unfold D at m
    field_simp at m
    exact m
  refine ⟨gap,?_⟩
  apply lt_of_mul_lt_mul_right _ v.ht.le
  linarith only [m,v.data.cap]

end KanePacking.Mid
end

/- Source module MidHigh -/
section
namespace KanePacking.Mid
open Real
variable {H h z c w x y : ℝ}

lemma upper_lam (v : Size H h z c w x y) : Lam x y H ≤ 30.42 * log z := by
  have b := v.data
  have wp : 0 ≤ w := by linarith only [b.high]
  have cp : 1 ≤ c := by linarith only [b.base,b.identity,b.left]
  have lp : 0 ≤ log z + 0.000001 := by linarith only [v.lc]
  have s0 : h*(w-c) ≤ 30*(log z+0.000001)*w :=
    b.step.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [b.lag]) v.logc (log_nonneg cp) (by norm_num)) wp)
  have s1 : M x y ≤ w-c + 15 := by
    unfold M
    linarith only [b.mx,b.my,b.identity,b.lag]
  have s2 : w ≤ 1.000001*x + M x y := by
    unfold M
    linarith only [b.my,b.drop,v.hl,v.left,v.big]
  have s3 : H * M x y ≤
      30 * (log z + 0.000001) * (1.000001*x + M x y) + 15*H + 30*M x y := by
    linarith only [s0,mul_le_mul_of_nonneg_left s1 v.short.le,b.drop,
      mul_le_mul_of_nonneg_right b.lag v.mp.le,
      mul_le_mul_of_nonneg_left s2 (show 0 ≤ 30*(log z+0.000001) by positivity)]
  have sh := (scalar b.base b.cap).2.2.2
  have r : 30*(log z+0.000001)+30 ≤ 0.0136*H := by
    linarith only [sh,b.base,v.up]
  have a := mul_le_mul_of_nonneg_right r v.mp.le
  have t : 28*x ≤ log z * x := mul_le_mul_of_nonneg_right v.lc v.xp.le
  unfold Lam
  rw [div_le_iff₀ v.xp]
  linarith only [s3,a,t,v.hl,v.left,v.xp]

lemma d_upper (v : Size H h z c w x y) : D x y H < 7.61 := by
  have lp : 0 < log z := by linarith only [v.lc]
  apply lt_of_mul_lt_mul_right _ lp.le
  linarith only [upper_lam v,linked v,lp]

lemma sigma_caps (v : Size H h z c w x y) :
    39 < Lam x y H / sigma H ∧ Lam x y H / sigma H < 870 ∧ 64 * Lam x y H < H := by
  obtain ⟨a,b,_,d⟩ := scalar v.data.base v.data.cap
  have p : 0 < sigma H := by linarith only [a]
  have upper : Lam x y H < 870*sigma H := by linarith only [upper_lam v,v.up,p]
  exact ⟨(lt_div_iff₀ p).mpr (by linarith only [lower_lam v,v.lc,b]),
    (div_lt_iff₀ p).mpr upper,by linarith only [d,upper,p]⟩

theorem zone (v : Size H h z c w x y) : Zone x y H (log z - log H) := by
  have b := v.data
  obtain ⟨l,r⟩ := log_range b.base b.cap
  obtain ⟨s,s1,s2,s3⟩ := scalar b.base b.cap
  obtain ⟨p,q,g⟩ := sigma_caps v
  obtain ⟨gap,dp⟩ := d_lower v
  have hp := v.ht
  have xp := v.xp
  have mp := v.mp
  refine ⟨b.base,b.cap,l,r,?_,?_,y_lower v,?_,?_,?_,?_,ratio_identity hp xp,
    dp,d_upper v,gap,g,s,s1,s2,s3,p,q,?_⟩
  · linarith only [b.cap,v.left,v.big]
  · exact (lt_div_iff₀ (pow_pos hp 2)).mpr v.floor
  · linarith only [v.lc]
  · linarith only [lower_lam v,v.lc]
  · linarith only [lower_lam v]
  · linarith only [linked v]
  · unfold theta D Lam
    field_simp

end KanePacking.Mid
end

/- Source module RampCertExact -/
section
/-! Exact rational tests for a strip. All auxiliary root and floor estimates
are checked by products of rationals before use. -/
namespace KanePacking.RampCert
open Finset

def pQ (d h L : ℚ) := (d-1/h)/L
def qQ (g h B : ℚ) := (g+1/h)/B
def eQ (B u h : ℚ) (j J : ℕ) :=
  (J:ℚ)-j+2*1.001/B+((j:ℚ)+2*1.001/B)^2/(4*(u*h))

def xQ (B : ℚ) (j : ℕ) := 1-2*1.001/(B*j)
def yQ (L : ℚ) (j : ℕ) := 1+2*1.001/(L*j)
def aq (B g : ℚ) (j : ℕ) := B^2*j*xQ B j/(2*g)
def zq (L d : ℚ) (j : ℕ) := L^2*j*yQ L j/(2*d)
def sqR (B : ℚ) (j : ℕ) := 1+1.001^2/(B^2*(j:ℚ)^2*xQ B j)
def floorQ (r : ℚ) : ℕ := r.num.natAbs / r.den
def predQ (r : ℚ) : ℕ := (r.num.natAbs-1) / r.den
def leftI (B g : ℚ) (j : ℕ) := predQ (aq B g j)
def rightI (L d : ℚ) (j : ℕ) := floorQ (zq L d j)
def mQ (B g : ℚ) (j : ℕ) := (leftI B g j:ℚ)+1/2
def vQ (L d : ℚ) (j : ℕ) := (rightI L d j:ℚ)+1/2

def rootLo (r : ℚ) : ℚ := (Nat.sqrt (floorQ (r*10^12)):ℚ)/10^6
def rootHi (r : ℚ) : ℚ := rootLo r+1/10^6
def validU (r t : ℚ) : Prop := 0 ≤ t ∧ r ≤ t^2
instance (r t : ℚ) : Decidable (validU r t) := by unfold validU; infer_instance

def rayOK (B L d g h : ℚ) (J j : ℕ) : Bool :=
  let m := mQ B g j
  let v := vQ L d j
  decide ((leftI B g j:ℚ) < aq B g j ∧ zq L d j < (rightI L d j:ℚ)+1 ∧
    0 < m ∧ m ≤ v ∧ 0 < rootLo m ∧ rootLo m^2 ≤ m ∧ validU v (rootHi v) ∧
    validU (sqR B j) (rootHi (sqR B j)) ∧
    validU (j/(2*d)) (rootHi (j/(2*d))) ∧
    validU (g/(2*j)) (rootHi (g/(2*j))) ∧
    0 ≤ eQ B (pQ d h L) h j J)

def rayPrice (B L d g h W V : ℚ) (J j : ℕ) : ℚ :=
  let m := mQ B g j
  let v := vQ L d j
  let A := rootLo m
  let Z := rootHi v
  let R := rootHi (sqR B j)
  let u := rootHi (j/(2*d))
  let s := rootHi (g/(2*j))
  let e := eQ B (pQ d h L) h j J
  (2*1.001^2*R*u*(1/A-1/Z)+1.001^3/(8*d)*(1/m-1/v)+
   1.03/4*(V/h)^2*s*(Z-A)+e*(8*(1/W+1/(2*h))*1.001*R*u*(Z-A)+(v-m)/h))/J

def aPrice (d h W V p q : ℚ) (J a : ℕ) : ℚ :=
  let μ := 1+V/(2*h)
  let f := 1/(1-1/(d*h))
  let ε := 4*μ*f/(d*W)
  let R := f*(1+ε-(a:ℚ)*p)
  let X := min q (1/(a:ℚ))
  let n := 1+R/d*(X+p)
  2*(a:ℚ)*μ/(W*d)*(X^2-p^2)+n/h+
    ((X^2-p^2)/d+n*V/(2*a*h))*R/J

def allQ (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => test (k+1) && allQ test k

def sumQ (value : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => sumQ value k + value (k+1)

def termN (d h L : ℚ) := floorQ (1/pQ d h L)

def stripOK (d g h B L : ℚ) (J : ℕ) : Bool :=
  let u := pQ d h L
  let n := termN d h L
  decide (6 ≤ B ∧ B < L ∧ 2 ≤ J ∧ 0 < d ∧ d ≤ g ∧ 0 < h ∧ 1 < d*h ∧
    0 < u ∧ u ≤ qQ g h B ∧ (d+1/h)/(d-1/h)*(1+((J:ℚ)-1)/(u*h)) ≤ 1.08 ∧
    (n:ℚ)*u ≤ 1 ∧ 1 < ((n:ℚ)+1)*u) &&
    allQ (rayOK B L d g h J) (J-1)

def stripPrice (d g h W V B L : ℚ) (J : ℕ) : ℚ :=
  let u := pQ d h L
  let v := qQ g h B
  (v-u)/J+1/h+
    sumQ (aPrice d h W V u v J) (termN d h L)+
    sumQ (rayPrice B L d g h W V J) (J-1)

end KanePacking.RampCert
end

/- Source module RampCertLog -/
section
namespace KanePacking.RampCert
open Real Finset

def argument (i : ℕ) : ℚ := 2^(i/100)*(1.01:ℚ)^(i%100)
def lnLo (x : ℚ) (i : ℕ) : ℚ :=
  ((i/100:ℕ):ℚ)*0.693147180+((i%100:ℕ):ℚ)*0.0099503308+1-argument i/x
def lnHi (x : ℚ) (i : ℕ) : ℚ :=
  ((i/100:ℕ):ℚ)*0.693147181+((i%100:ℕ):ℚ)*0.009950331+x/argument i-1

private lemma small_log :
    0.0099503308 ≤ log 1.01 ∧ log 1.01 ≤ 0.009950331 := by
  have t := Real.abs_log_sub_add_sum_range_le (x:= -0.01) (by norm_num) 5
  rw [show (1:ℝ)-(-0.01)=1.01 by norm_num] at t
  have p := abs_le.mp t
  norm_num [Finset.sum_range_succ] at p
  constructor <;> linarith only [p.1,p.2]

lemma ln_sound {x : ℚ} (hx : 0 < (x:ℝ)) (i : ℕ) :
    (lnLo x i:ℝ) ≤ log x ∧ log x ≤ (lnHi x i:ℝ) := by
  have ap : 0 < (argument i:ℝ) := by
    unfold argument
    norm_num
  have lx : log (argument i:ℝ) =
      ((i/100:ℕ):ℝ)*log 2+((i%100:ℕ):ℝ)*log 1.01 := by
    have a : (argument i:ℝ) = 2^(i/100)*(1.01:ℝ)^(i%100) := by unfold argument; norm_num
    rw [a,log_mul (by positivity) (by positivity),log_pow,log_pow]
  have w := Real.log_le_sub_one_of_pos (div_pos hx ap)
  have v := Real.log_le_sub_one_of_pos (div_pos ap hx)
  rw [log_div hx.ne' ap.ne',lx] at w
  rw [log_div ap.ne' hx.ne',lx] at v
  have i0 : 0 ≤ ((i/100:ℕ):ℝ) := Nat.cast_nonneg _
  have j0 : 0 ≤ ((i%100:ℕ):ℝ) := Nat.cast_nonneg _

  have tl : 0.693147180 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have tu : log 2 ≤ 0.693147181 := by linarith only [Real.log_two_lt_d9]
  unfold lnLo lnHi
  norm_num
  constructor
  · linarith only [v,mul_le_mul_of_nonneg_left tl i0,mul_le_mul_of_nonneg_left small_log.1 j0]
  · linarith only [w,mul_le_mul_of_nonneg_left tu i0,mul_le_mul_of_nonneg_left small_log.2 j0]

end KanePacking.RampCert
end

/- Source module RampCertCost -/
section
/-! Rational images of the two tail prices. -/
namespace KanePacking.RampCert

def ratioQ (d H₀ : ℚ) := min (1/1040) (1/(d*H₀))
def inflQ (V₀ H₀ : ℚ) := 1+V₀/(2*H₀)
def slopeQ (P U W S : ℚ) := 4*U*(1/(1-P))/(W*S)
def lossQ (P B : ℚ) := (1+P)*(1/(1-P))/B
def offsetQ (P U W S : ℚ) := 1+slopeQ P U W S*P/2

def tail0Q (P U W g B d L T G : ℚ) : ℚ :=
  let f := 1+P
  let eq := lossQ P B
  let cq := U*f/(B*W)
  let v := slopeQ P U W d
  let a := offsetQ P U W d
  f/B*g*(L+1)+(eq*(2*a-1+v)*(L+1)+2*U/(W*d)*(1/2+T)*G+2*cq*(L+1))/(1-eq*a)

def tailSQ (P U W g B S L : ℚ) : ℚ :=
  let f := 1+P
  let eq := lossQ P B
  let cq := U*f/(B*W)
  let v := slopeQ P U W S
  let a := offsetQ P U W S
  let avg := 1/2+v*(1+P)/2
  f/B*g*(L+1)+f/B*S*(2*L+4)+2/(1-eq*a)*
    (eq*(avg*(L+1)+a*g/(2*S)*(2*L/3+4/9))+
      cq*(L+1)+U/(W*S)*(2*L+4+g/(3*S)*(L+1)))


lemma ratio_cast (d H₀ : ℚ) : (ratioQ d H₀:ℝ) = ratio d H₀ := by
  unfold ratioQ ratio
  norm_num [Rat.cast_min]

lemma infl_cast (V₀ H₀ : ℚ) : (inflQ V₀ H₀:ℝ) = infl V₀ H₀ := by
  unfold inflQ infl
  norm_num

lemma slope_cast (P U W S : ℚ) : (slopeQ P U W S:ℝ) = slope P U W S := by
  unfold slopeQ slope
  norm_num

lemma loss_cast (P B : ℚ) : (lossQ P B:ℝ) = loss P B := by
  unfold lossQ loss
  norm_num

lemma offset_cast (P U W S : ℚ) : (offsetQ P U W S:ℝ) = offset P U W S := by
  unfold offsetQ offset
  norm_num [slope_cast]

lemma tail0_cast (P U W g B d L T G : ℚ) : (tail0Q P U W g B d L T G:ℝ) = tail0 P U W g B d L T G := by
  unfold tail0Q tail0
  norm_num [loss_cast,slope_cast,offset_cast]

lemma tailS_cast (P U W g B S L : ℚ) : (tailSQ P U W g B S L:ℝ) = tailS P U W g B S L := by
  unfold tailSQ tailS
  norm_num [loss_cast,slope_cast,offset_cast]

end KanePacking.RampCert
end

/- Source module RampCertPrice -/
section
namespace KanePacking.RampCert
open Real

def bottom (x : ℚ) (i : ℕ) : ℚ := (floorQ (lnLo x i*100000):ℚ)/100000
def top (x : ℚ) (i : ℕ) : ℚ := ((floorQ (lnHi x i*100000)+1:ℕ):ℚ)/100000

structure Jump where
  quarter : ℕ
  J : ℕ
  code : ℕ

def Jump.stop (a : Jump) : ℚ := (a.quarter:ℚ)/4

def finalOK (d g h W V B S : ℚ) (code : ℕ) : Bool :=
  let P := ratioQ d h
  let U := inflQ V h
  let r := if S=0 then d else S
  decide (4 ≤ B ∧ lnHi B code ≤ top B code ∧
    (if S=0 then g+1/h ≤ B else 0 < S) ∧
    0 < slopeQ P U W r ∧ slopeQ P U W r < 1 ∧
    lossQ P B*offsetQ P U W r < 1)

def finalQ (d g h W V B S t T G : ℚ) (code : ℕ) : ℚ :=
  let P := ratioQ d h
  let U := inflQ V h
  let L := t+top B code
  if S=0 then tail0Q P U W g B d L T G else tailSQ P U W g B S L

def chainOK (d g h W V S : ℚ) (last : ℕ) (B : ℚ) : List Jump → Bool
  | [] => finalOK d g h W V B S last
  | a::rest => stripOK d g h B a.stop a.J &&
      decide (lnHi a.stop a.code ≤ top a.stop a.code) &&
      chainOK d g h W V S last a.stop rest

def chainQ (d g h W V S t T G : ℚ) (last : ℕ) (B : ℚ) : List Jump → ℚ
  | [] => finalQ d g h W V B S t T G last
  | a::rest => (t+top a.stop a.code)*stripPrice d g h W V B a.stop a.J+
      chainQ d g h W V S t T G last a.stop rest

structure Plan where
  base : ℕ
  scale : ℕ
  last : ℕ
  strips : List Jump

def Plan.B (a : Plan) : ℚ := (a.base:ℚ)/4
def Plan.S (a : Plan) : ℚ := (a.scale:ℚ)/100
def initialQ (B : ℚ) := 1.108*B-1+0.001

structure Cell where
  cap : ℕ
  code : ℕ
  act : Option Plan

structure Block where
  hi : ℕ
  code : ℕ
  cells : List Cell

def smallH : ℚ := 65536
def largeH : ℚ := 262144
def t0 : ℚ := 11.09
def t1 : ℚ := 12.48
def ordinate (d V : ℚ) := max 35.4 (d*smallH/V)
def cutX (d V : ℚ) (i : ℕ) := t0+bottom (ordinate d V) i-0.001
def speed (l d r : ℚ) :=
  let F := max (t0+r) 28
  max l (max (1.997*F) (3.999*d*F))
def xg (g : ℚ) := max 1 (g+1/smallH)
def budget (g : ℚ) (i : ℕ) := 2*t0+top (xg g) i
def loadQ (Y V G : ℚ) := (V/smallH+0.501/Y)*G

def planOK (d g Y W V G r : ℚ) (a : Plan) : Bool :=
  decide (4 ≤ a.B ∧ r-t0 ≤ initialQ a.B) &&
  chainOK d g smallH W V a.S a.last a.B a.strips &&
  decide (initialQ a.B+loadQ Y V G+
    chainQ d g smallH W V a.S t0 t1 G a.last a.B a.strips < r)

def cellOK (d g G l : ℚ) (a : Cell) : Bool :=
  let V : ℚ := a.cap
  let Y := ordinate d V
  let r := cutX d V a.code
  let W := speed l d r
  decide (0 < V ∧ 0 < W ∧ bottom Y a.code ≤ lnLo Y a.code) &&
  match a.act with
  | none => decide (1.18*V < W ∨ g*largeH < 35.4*W)
  | some s => planOK d g Y W V G r s

def cellsOK (d g G l : ℚ) : List Cell → Bool
  | [] => decide (870 ≤ l)
  | a::rest => cellOK d g G l a && cellsOK d g G a.cap rest

def blockOK (d : ℚ) (b : Block) : Bool :=
  let g := (b.hi:ℚ)/1000
  decide (0 < d ∧ d ≤ g ∧ 1 < d*smallH ∧
    lnHi (xg g) b.code ≤ top (xg g) b.code ∧ 0 ≤ top (xg g) b.code) &&
  cellsOK d g (budget g b.code) 39 b.cells

def coverOK (goal d : ℕ) : List Block → Bool
  | [] => decide (goal ≤ d)
  | b::rest => blockOK ((d:ℚ)/1000) b && coverOK goal b.hi rest

end KanePacking.RampCert
end

/- Source module RampCertRay -/
section
namespace KanePacking.RampCert
open Real Finset

lemma ray_major {d g h W V m v A Z R u s e B : ℝ} {j J : ℕ}
    (_hd : 0 < d) (hh : 0 < h) (hw : 0 < W) (he : 0 ≤ e)
    (_mp : 0 < m) (mv : m ≤ v) (pa : 0 < A)
    (rm : A ≤ sqrt m) (rv : sqrt v ≤ Z)
    (rR : R_j B j ≤ R) (ru : sqrt ((j:ℝ)/(2*d)) ≤ u) (rs : sqrt (g/(2*j)) ≤ s) :
    ramp_j B d g h W V m v e j J ≤
      (2*1.001^2*R*u*(1/A-1/Z)+1.001^3/(8*d)*(1/m-1/v)+
       1.03/4*(V/h)^2*s*(Z-A)+e*(8*(1/W+1/(2*h))*1.001*R*u*(Z-A)+(v-m)/h))/J := by
  have pp := pa.trans_le rm
  have vv := Real.sqrt_le_sqrt mv
  have vp := pp.trans_le vv
  have zp := vp.trans_le rv
  have pr : 0 ≤ R_j B j := Real.sqrt_nonneg _
  have pR := pr.trans rR
  have pu := (Real.sqrt_nonneg _).trans ru
  have ps := (Real.sqrt_nonneg _).trans rs
  have iz : 1/sqrt m-1/sqrt v ≤ 1/A-1/Z :=
    sub_le_sub (one_div_le_one_div_of_le pa rm) (one_div_le_one_div_of_le vp rv)
  have rz : sqrt v-sqrt m ≤ Z-A := sub_le_sub rv rm
  have ip := sub_nonneg.mpr (one_div_le_one_div_of_le pp vv)
  have vp' := sub_nonneg.mpr vv
  have zp' := vp'.trans rz
  have iz' := ip.trans iz
  unfold ramp_j
  gcongr

lemma p_cast (d h L : ℚ) : (pQ d h L:ℝ)=p d h L := by
  unfold pQ p
  norm_num

lemma q_cast (g h B : ℚ) : (qQ g h B:ℝ)=q g h B := by
  unfold qQ q
  norm_num

lemma e_cast (B u h : ℚ) (j J : ℕ) : (eQ B u h j J:ℝ)=E B u h j J := by
  unfold eQ E
  norm_num

lemma aq_cast (B g : ℚ) (j : ℕ) : (aq B g j:ℝ)=A_j B j g := by
  unfold aq A_j xQ x_j
  norm_num

lemma zq_cast (L d : ℚ) (j : ℕ) : (zq L d j:ℝ)=Z_j L j d := by
  unfold zq Z_j yQ y_j
  norm_num

lemma R_cast (B : ℚ) (j : ℕ) : sqrt (sqR B j:ℝ)=R_j B j := by
  unfold sqR R_j xQ x_j
  norm_num

lemma validU.bound {r t : ℚ} (ok : validU r t) : sqrt (r:ℝ) ≤ t := by
  have u : (0:ℝ) ≤ t := by exact_mod_cast ok.1
  exact (Real.sqrt_le_iff).mpr ⟨u,by exact_mod_cast ok.2⟩

variable {B L d g h W V : ℚ} {J j : ℕ}

lemma ray_sound (hd : 0 < (d:ℝ)) (hh : 0 < (h:ℝ)) (hw : 0 < (W:ℝ))
    (good : rayOK B L d g h J j = true) :
    ramp_j B d g h W V (mQ B g j) (vQ L d j) (E B (p d h L) h j J) j J ≤
      (rayPrice B L d g h W V J j : ℝ) := by
  simp only [rayOK,decide_eq_true_eq] at good
  obtain ⟨_,_,mp,mv,pa,rm,rv,rR,ru,rs,he⟩ := good
  have mp' : (0:ℝ) < mQ B g j := by exact_mod_cast mp
  have pa' : (0:ℝ) < rootLo (mQ B g j) := by exact_mod_cast pa
  have rm' : (rootLo (mQ B g j):ℝ) ≤ sqrt (mQ B g j:ℝ) :=
    (Real.le_sqrt (by exact pa'.le) mp'.le).mpr (by exact_mod_cast rm)
  have rR' := rR.bound
  have ru' := ru.bound
  have rs' := rs.bound
  rw [R_cast] at rR'
  push_cast at ru' rs'
  have he' : (0:ℝ) ≤ eQ B (pQ d h L) h j J := by exact_mod_cast he
  rw [e_cast,p_cast] at he'
  have est := ray_major (J:=J) (V:=V) hd hh hw he' mp' (by exact_mod_cast mv)
    pa' rm' rv.bound rR' ru' rs'
  exact est.trans (le_of_eq (by unfold rayPrice; norm_num [e_cast,p_cast]))

lemma ray_support (good : rayOK B L d g h J j = true) :
    0 < (mQ B g j : ℝ) ∧ (mQ B g j:ℝ) ≤ vQ L d j ∧ ∀ a : ℕ,
      1 ≤ a → A_j B j g ≤ a → (a:ℝ) ≤ Z_j L j d →
      (mQ B g j:ℝ)+1/2 ≤ a ∧ (a:ℝ) ≤ (vQ L d j:ℝ)-1/2 := by
  simp only [rayOK,decide_eq_true_eq] at good
  obtain ⟨l,r,mp,mv,_⟩ := good
  refine ⟨by exact_mod_cast mp,by exact_mod_cast mv,?_⟩
  intro a _ ha hb
  rw [← aq_cast] at ha
  rw [← zq_cast] at hb
  have il : (leftI B g j:ℝ) < (a:ℝ) := lt_of_lt_of_le (by exact_mod_cast l) ha
  have ir : (a:ℝ) < (rightI L d j:ℝ)+1 := lt_of_le_of_lt hb (by exact_mod_cast r)
  have al : leftI B g j < a := by exact_mod_cast il
  have ar : a < rightI L d j+1 := by exact_mod_cast ir
  have bl : (leftI B g j:ℝ)+1 ≤ a := by exact_mod_cast (show leftI B g j+1 ≤ a from al)
  have br : (a:ℝ) ≤ rightI L d j := by exact_mod_cast Nat.le_of_lt_succ ar
  unfold mQ vQ
  push_cast
  constructor <;> linarith only [bl,br]

end KanePacking.RampCert
end

/- Source module RampCertStrip -/
section
namespace KanePacking.RampCert
open Real Finset

lemma allQ_valid {test : ℕ → Bool} {N : ℕ} (ok : allQ test N = true) :
    ∀ j ∈ Icc 1 N, test j = true := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [allQ,Bool.and_eq_true] at ok
    intro j hj
    rcases eq_or_ne j (k+1) with e|e
    · rw [e,ok.1]
    have b := mem_Icc.mp hj
    exact ih ok.2 j (mem_Icc.mpr ⟨b.1,by omega⟩)

lemma sumQ_cast (f : ℕ → ℚ) (N : ℕ) :
    (sumQ f N:ℝ) = ∑ j ∈ Icc 1 N, (f j:ℝ) := by
  induction N with
  | zero => simp [sumQ]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),sumQ,Rat.cast_add,ih]

lemma aPrice_cast (d h W V u v : ℚ) (J a : ℕ) :
    (aPrice d h W V u v J a:ℝ) = ramp_a d h W V u v J a := by
  unfold aPrice ramp_a
  norm_num [Rat.cast_min]

variable {d g h B L W V : ℚ} {J : ℕ}

lemma strip_fit (ok : stripOK d g h B L J = true) :
    Fit d g h B L J (termN d h L) (fun j => (mQ B g j:ℝ)) (fun j => (vQ L d j:ℝ)) := by
  simp only [stripOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨base,top,jd,dp,dg,hp,dh,pp,pq,narrow,lower,upper⟩,rays⟩ := ok
  refine ⟨by exact_mod_cast base,by exact_mod_cast top,jd,by exact_mod_cast dp,
    by exact_mod_cast dg,by exact_mod_cast hp,by exact_mod_cast dh,
    by rw [← p_cast];exact_mod_cast pp,
    by rw [← p_cast,← q_cast];exact_mod_cast pq,?_,?_,?_,?_⟩
  · have h' := (Rat.cast_le (K:=ℝ)).mpr narrow
    norm_num [p_cast] at h' ⊢
    exact h'
  · rw [← p_cast]
    exact_mod_cast lower
  · rw [← p_cast]
    exact_mod_cast upper
  intro j hj
  have t := mem_Ico.mp hj
  exact ray_support (allQ_valid rays j (mem_Icc.mpr ⟨t.1,by omega⟩))

theorem strip_sound (hw : 0 < (W:ℝ)) (V : ℚ) (ok : stripOK d g h B L J = true) :
    charge d g h W V B L J (termN d h L) (fun j => (mQ B g j:ℝ)) (fun j => (vQ L d j:ℝ))
      ≤ (stripPrice d g h W V B L J : ℝ) := by
  have fit := strip_fit ok
  simp only [stripOK,Bool.and_eq_true] at ok
  have sameSet : Icc 1 (J-1) = Ico 1 J := by
    ext j
    rw [mem_Icc,mem_Ico]
    omega
  have pos : (∑ j ∈ Ico 1 J, ramp_j B d g h W V (mQ B g j) (vQ L d j)
      (E B (p d h L) h j J) j J) ≤ (sumQ (rayPrice B L d g h W V J) (J-1):ℝ) := by
    rw [sumQ_cast,sameSet]
    refine sum_le_sum ?_
    intro j hj
    rw [← sameSet] at hj
    exact ray_sound fit.dp fit.hp hw (allQ_valid ok.2 j hj)
  refine le_trans (add_le_add le_rfl pos) (le_of_eq ?_)
  simp only [stripPrice,ramp_0,Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_one,
    Rat.cast_natCast,p_cast,q_cast,sumQ_cast,aPrice_cast]

end KanePacking.RampCert
end

/- Source module RampBoard -/
section
namespace KanePacking.Ramp
open Real Finset RampCert

lemma radial_window {B L d g X α β : ℝ} {j a : ℕ}
    (hb : 6 ≤ B) (lo : B ≤ g) (hi : g ≤ L) (hd : 0 < d) (hj : 1 ≤ j)
    (low : 0 < α) (left : α ≤ d) (right : d ≤ β)
    (hz : |X-j| ≤ 2*1.001/g) (scale : X*g^2 = 2*(a:ℝ)*d) :
    A_j B j d ≤ a ∧ A_j B j β ≤ a ∧ (a:ℝ) ≤ Z_j L j α := by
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
  have hiβ := hd.trans_le right
  have lower : j*B^2-2*1.001*B ≤ (a:ℝ)*(2*d) := by
    have zj : 0 ≤ (j:ℝ)*(g+B)-2*1.001 := by
      linarith only [lo,hb,le_mul_of_one_le_left (add_nonneg gp.le bp.le) jr]
    linarith only [scale,mul_le_mul_of_nonneg_right a0 gp.le,
      mul_nonneg (sub_nonneg.mpr lo) zj]
  refine ⟨(div_le_iff₀ (by positivity)).mpr lower,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*β)).mpr
    linarith only [lower,mul_le_mul_of_nonneg_left right (Nat.cast_nonneg (α:=ℝ) a)]
  · apply (le_div_iff₀ (by positivity : 0 < 2*α)).mpr
    have zj : 0 ≤ (j:ℝ)*(L+g)+2*1.001 := by positivity
    linarith only [scale,mul_le_mul_of_nonneg_left left (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_right b0 gp.le,
      mul_nonneg (sub_nonneg.mpr hi) zj]


variable {x y H d g H₀ W V₀ B L : ℝ} {J N : ℕ} {m v : ℕ → ℝ}

lemma Scale0.ramp_mass (sc : Scale0 x y H d H₀ W V₀) : d*H₀*H ≤ M x y := by
  have h := sc.hh
  have t := mul_le_mul_of_nonneg_right (mul_le_mul sc.dd sc.hH sc.hp.le sc.dp.le) h.le
  exact t.trans_eq (by unfold D; field_simp)

lemma Scale0.slope (sc : Scale0 x y H d H₀ W V₀) :
    (H/Lam x y H+1/2)/H ≤ 1/W+1/(2*H₀) ∧ 1/(H/Lam x y H+1/2) ≤ V₀/H₀ := by
  have hh := sc.hh
  have lp := sc.lp
  constructor
  · rw [add_div,div_right_comm,div_self hh.ne',div_div]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_one sc.wp sc.wl)
      (div_le_div_of_nonneg_left zero_le_one (by have := sc.hp; positivity)
        (by linarith only [sc.hH]))
  · calc
      _ ≤ 1/(H/Lam x y H) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith)
      _ = Lam x y H/H := by field_simp
      _ ≤ _ := sc.vl

lemma Scale0.bottom (sc : Scale0 x y H d H₀ W V₀) (lp : 0 < L) :
    p d H₀ L*H ≤ P0 H (L/2) (D x y H) := by
  have h := sc.hh
  have z : 1 ≤ 1/H₀*H := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ sc.hp,one_mul]
    exact sc.hH
  unfold p P0
  rw [show 2*(L/2) = L by ring,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [z,mul_le_mul_of_nonneg_right sc.dd h.le]) lp.le

lemma Scale0.ceiling (sc : Scale0 x y H d H₀ W V₀) (bp : 0 < B)
    (cap : D x y H ≤ g) : Q H B (D x y H) ≤ q g H₀ B*H := by
  have h := sc.hh
  have z : 1 ≤ 1/H₀*H := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ sc.hp,one_mul]
    exact sc.hH
  unfold q Q
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [z,mul_le_mul_of_nonneg_right cap h.le]) bp.le

lemma Scale0.anchor (sc : Scale0 x y H d H₀ W V₀) (fit : Fit d g H₀ B L J N m v)
    {t : ℝ} (tp : 0 < t) (upper : t ≤ L*H) : p d H₀ L*H₀ ≤ M x y/t := by
  have bp : 0 < B := by linarith only [fit.base]
  have lp := bp.trans fit.top
  have hp := sc.hh
  have mp := hp.trans sc.mm
  calc
    _ ≤ p d H₀ L*H := mul_le_mul_of_nonneg_left sc.hH fit.pp.le
    _ ≤ P0 H (L/2) (D x y H) := sc.bottom lp
    _ ≤ (M x y/H)/L := by
      unfold P0 D
      rw [show 2*(L/2) = L by ring, show M x y/H^2*H = M x y/H by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) lp.le
    _ = M x y/(L*H) := by field_simp
    _ ≤ M x y/t := div_le_div_of_nonneg_left mp.le tp upper

end KanePacking.Ramp
end

/- Source module RampMean -/
section
namespace KanePacking.Ramp
open Real

lemma close_quotients {s t M H d H₀ j k J P : ℝ}
    (sp : 0 < s) (tp : 0 < t) (mp : 0 < M) (dp : 0 < d) (hp : 0 < H₀)
    (dl : 1 < d*H₀) (mass : d*H₀*H ≤ M)
    (sa : |(k+j)*s-M| ≤ H) (ta : |k*t-M| ≤ H)
    (pp : 0 < P) (pk : P ≤ k) (j0 : 0 ≤ j) (jj : j ≤ J-1)
    (near : (d+1/H₀)/(d-1/H₀)*(1+(J-1)/P) ≤ 1.08) :
    M/s ≤ 1.08*(M/t) := by
  have ap : 0 < d-1/H₀ := sub_pos.mpr ((div_lt_iff₀ hp).mpr dl)
  have shape : d*H ≤ M/H₀ := (le_div_iff₀ hp).mpr (by linarith only [mass])
  have a : (d-1/H₀)*(M/s) ≤ d*(k+j) := by
    rw [← mul_div_assoc,div_le_iff₀ sp]
    rw [sub_mul,one_div,inv_mul_eq_div]
    linarith only [shape,mul_le_mul_of_nonneg_left (abs_le.mp sa).1 dp.le]
  have b : d*k ≤ (d+1/H₀)*(M/t) := by
    rw [← mul_div_assoc,le_div_iff₀ tp]
    rw [add_mul,one_div,inv_mul_eq_div]
    linarith only [shape,mul_le_mul_of_nonneg_left (abs_le.mp ta).2 dp.le]
  have jp := j0.trans jj
  have h : k+j ≤ (1+(J-1)/P)*k := by
    rw [add_mul,one_mul,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_right jj pp.le,mul_le_mul_of_nonneg_left pk jp]
  apply le_of_mul_le_mul_left _ ap
  calc
    _ ≤ d*(k+j) := a
    _ ≤ d*((1+(J-1)/P)*k) := mul_le_mul_of_nonneg_left h dp.le
    _ = (1+(J-1)/P)*(d*k) := by ring
    _ ≤ (1+(J-1)/P)*((d+1/H₀)*(M/t)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = (d-1/H₀)*(((d+1/H₀)/(d-1/H₀)*(1+(J-1)/P))*(M/t)) := by
      have den := sub_pos.mpr dl
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right near (by positivity)) ap.le

noncomputable def slack (B j P : ℝ) : ℝ := 1.001/B+(j+2*1.001/B)^2/(8*P)

lemma mean_window {u v g k B j P : ℝ}
    (bp : 0 < B) (pp : 0 < P) (uv : v ≤ u) (pv : P ≤ v) (near : u ≤ 1.08*v)
    (g0 : 0 ≤ g) (gm : g^2=u*v) (a : |u-(k+j)| ≤ 1/B) (b : |v-k| ≤ 1/B) :
    |g-(k+j/2)| ≤ slack B j P ∧ (u+v)/2 ≤ 1.001*g := by
  have vp := pp.trans_le pv
  have dg : v ≤ g := by
    apply le_of_sq_le_sq _ g0
    rw [gm, sq]
    exact mul_le_mul_of_nonneg_right uv vp.le
  have upper : g ≤ (u+v)/2 := by nlinarith only [vp,uv,gm,g0,sq_nonneg (u-v)]
  have lo := sub_nonneg.mpr uv
  have cc : 1/B ≤ 1.001/B := div_le_div_of_nonneg_right (by norm_num) bp.le
  have c : u-v ≤ j+2*1.001/B := by
    rw [mul_div_assoc]
    linarith only [(abs_le.mp a).2,(abs_le.mp b).1,cc]
  have ab : (u+v)/2-g ≤ (j+2*1.001/B)^2/(8*P) := by
    rw [le_div_iff₀ (by positivity)]
    have prod := mul_le_mul_of_nonneg_left (show 8*P ≤ 2*(u+v)+4*g by
      linarith only [pv,dg,uv]) (sub_nonneg.mpr upper)
    linarith only [prod,gm,pow_le_pow_left₀ lo c 2]
  have av : (u+v)/2 ≤ 1.001*g := by
    have h := pow_le_pow_left₀ lo (show u-v ≤ 0.08*v by linarith only [near]) 2
    have f := mul_le_mul_of_nonneg_left (show 8*v ≤ 2*(u+v)+4*g by
      linarith only [dg,uv]) (sub_nonneg.mpr upper)
    apply le_of_mul_le_mul_right _ vp
    linarith only [f,gm,h,mul_le_mul_of_nonneg_right dg vp.le,sq_nonneg v]
  have ep : 0 ≤ (j+2*1.001/B)^2/(8*P) := by positivity
  unfold slack
  exact ⟨abs_le.mpr ⟨by linarith only [ab,(abs_le.mp a).1,(abs_le.mp b).1,cc],
    by linarith only [upper,(abs_le.mp a).2,(abs_le.mp b).2,cc,ep]⟩,av⟩

end KanePacking.Ramp
end

/- Source module RampPair -/
section
namespace KanePacking
open Real Finset Ramp RampCert

noncomputable def topStart (J j : ℕ) (B P : ℝ) : ℝ := (J:ℝ)-1-(j:ℝ)/2+slack B j P

noncomputable def lowStart (j : ℕ) (B P : ℝ) : ℝ := (j:ℝ)/2-slack B j P

lemma Good.ramp_pair {x y H d g H₀ W V₀ B L : ℝ} {J N : ℕ} {m v : ℕ → ℝ}
    {S : Finset ℕ} {n k : ℕ → ℕ} (good : Good x y H S n k)
    (sc : Scale0 x y H d H₀ W V₀) (fit : Fit d g H₀ B L J N m v) (cap : D x y H ≤ g)
    (lo : ∀ s ∈ S, B*H < s) (hi : ∀ s ∈ S, (s:ℝ) ≤ L*H)
    {j a : ℕ} (hj : 1 ≤ j) (hjJ : j < J) (ha : 0 < a)
    (i : ℤ) (hi' : i ∈ edgeWin S k J j a) :
    let D' := D x y H
    let b := H/Lam x y H+1/2
    let P := p d H₀ L * H₀
    (A_j B j D' ≤ a ∧ A_j B j g ≤ a ∧ (a:ℝ) ≤ Z_j L j d) ∧
    ∃ (m : ℤ) (r : ℝ), 0 ≤ r ∧
      |b*r^2-((m:ℝ)+(j:ℝ)/2)| ≤ w a D'*r-|r^2-(j:ℝ)|/2 ∧
      V a D' H*r-topStart J j B P ≤ (i:ℝ) ∧ (i:ℝ) ≤ V a D' H*r-lowStart j B P := by
  have hx := sc.hx
  have hh := sc.hh
  have hm := hh.trans sc.mm
  have hb := fit.base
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
  have pv := sc.anchor fit tp (hi t ht)
  have e0 : (k s:ℝ) = (k t:ℝ)+j := by exact_mod_cast e
  have ge₁ := good.gap hs
  rw [e0] at ge₁
  have ct : (t:ℝ) ≤ 2*(L/2)*H := by rw [show 2*(L/2) = L by ring]; exact hi t ht
  have lp := bp.trans fit.top
  have pk := (mul_le_mul_of_nonneg_left sc.hH fit.pp.le).trans
    ((sc.bottom lp).trans (good.floor_cut ht (by positivity) hh ct))
  have pp := mul_pos fit.pp sc.hp
  have j1 : (j:ℝ) ≤ J-1 := le_sub_iff_add_le.mpr (by exact_mod_cast (show j+1 ≤ J from hjJ))
  have near := close_quotients sp tp hm sc.hd sc.hp sc.hdH sc.ramp_mass ge₁
    (good.gap ht) pp pk (Nat.cast_nonneg j) j1 fit.narrow
  have u0 := divide_gap hh bp (lo s hs).le (good.gap hs)
  rw [e0] at u0
  obtain ⟨win,avg⟩ := mean_window bp pp uv pv near
    (by positivity) gm u0 (divide_gap hh bp (lo t ht).le (good.gap ht))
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
  refine ⟨Ramp.radial_window hb gl gh hd hj sc.hd sc.dd cap hxi rg,(n s:ℤ)-n t,r,rp,?_,?_,?_⟩
  · push_cast
    rwa [wr]
  · rw [vr]
    have le' : (k s:ℝ)-J+1 ≤ i := by exact_mod_cast le
    unfold topStart
    linarith only [le',e0,(abs_le.mp win).2]
  · rw [vr]
    have ge' : (i:ℝ) ≤ k t := by exact_mod_cast ge
    unfold lowStart
    linarith only [ge',(abs_le.mp win).1]

end KanePacking
end

/- Source module RampGeometry -/
section
namespace KanePacking.Ramp
open Real

structure Frame (j w b s : ℝ) : Prop where
  hj : 1 ≤ j
  wp : 0 < w
  wu : w ≤ 0.21
  hb : 64 ≤ b
  hs : 0 ≤ s
  sq : s^2 = j+w^2

variable {j w b s q e h t u : ℝ}

lemma Frame.start (f : Frame j w b s) : 1 ≤ s := by
  nlinarith only [f.hj,f.hs,f.sq,sq_nonneg w]

lemma Frame.bp (f : Frame j w b s) : 0 < b := by linarith only [f.hb]

lemma Frame.inside (f : Frame j w b s) (t0 : 0 ≤ t)
    (a : |b*t^2-q| ≤ w*t-|t^2-j|/2) : s-w ≤ t ∧ t ≤ s+w := by
  have p := (abs_nonneg _).trans a
  constructor
  · by_contra! l
    have g := mul_pos (show 0 < s-(t+w) by linarith only [l])
      (show 0 < s+(t+w) by linarith only [t0,f.wp,f.start])
    linarith only [g,p,f.sq,neg_le_abs (t^2-j)]
  · by_contra! l
    have g := mul_pos (show 0 < t-w-s by linarith only [l])
      (show 0 < t-w+s by linarith only [l,f.start])
    linarith only [g,p,f.sq,le_abs_self (t^2-j)]

lemma Frame.support (f : Frame j w b s) (t0 : 0 ≤ t)
    (a : |b*t^2-q| ≤ w*t-|t^2-j|/2) : b*(s-w)^2 ≤ q ∧ q ≤ b*(s+w)^2 := by
  obtain ⟨l,r⟩ := f.inside t0 a
  have z : 1 ≤ t+s-w := by linarith only [l,f.start,f.wu]
  have e : 1 ≤ t+s+w := by linarith only [f.start,f.wp,t0]
  have i := mul_nonneg (sub_nonneg.mpr l)
    (show 0 ≤ (b-1/2)*(t+s-w)-w by nlinarith only [z,f.hb,f.wu])
  have k := mul_nonneg (sub_nonneg.mpr r)
    (show 0 ≤ (b-1/2)*(t+s+w)+w by nlinarith only [e,f.hb,f.wp])
  constructor
  · linarith only [i,f.sq,(le_abs_self _).trans a,neg_le_abs (t^2-j)]
  · linarith only [k,f.sq,(neg_le_abs _).trans a,le_abs_self (t^2-j)]

lemma Frame.cap (f : Frame j w b s) (t0 : 0 ≤ t) (lt : t ≤ u)
    (a : |b*t^2-q| ≤ w*t-|t^2-j|/2)
    (d : |b*u^2-q| ≤ w*u-|u^2-j|/2) :
    u-t ≤ w/(b+1/2) := by
  have i := (f.inside t0 a).1
  have e : 0 < t+u := by linarith only [i,f.start,f.wu,lt]
  have k : 0 < b+1/2 := by linarith only [f.hb]
  apply (le_div_iff₀ k).mpr
  apply le_of_mul_le_mul_right _ e
  linarith only [(neg_le_abs _).trans a,(le_abs_self _).trans d,
    neg_le_abs (t^2-j),le_abs_self (u^2-j)]

lemma Frame.diff (f : Frame j w b s) (h0 : 0 ≤ h)
    (cap : h ≤ w/(b+1/2))
    (a : |b*(e-h/2)^2-q| ≤ w*(e-h/2)-|(e-h/2)^2-j|/2)
    (d : |b*(e+h/2)^2-q| ≤ w*(e+h/2)-|(e+h/2)^2-j|/2) :
    -(2*b*(w-b*h)+h/2)*(s-(w-b*h))-w*h/2 ≤ q-b*j ∧
    q-b*j ≤ (2*b*(w-b*h)+h/2)*(s+(w-b*h))-w*h/2 := by
  have z : 0 < b+1/2 := by linarith only [f.hb]
  have p : 0 ≤ b-1/2 := by linarith only [f.hb]
  have g : 0 ≤ w-b*h := by linarith only [(le_div_iff₀ z).mp cap,h0]
  have gg : w-b*h ≤ w := by linarith only [mul_nonneg f.bp.le h0]
  have small := (neg_le_abs _).trans a
  have large := (le_abs_self _).trans d
  have zlo : -2*e*(w-b*h) ≤ e^2+h^2/4-j := by
    linarith only [small,large,neg_le_abs ((e-h/2)^2-j),neg_le_abs ((e+h/2)^2-j)]
  have zhi : e^2+h^2/4-j ≤ 2*e*(w-b*h) := by
    linarith only [small,large,le_abs_self ((e-h/2)^2-j),le_abs_self ((e+h/2)^2-j)]
  have width : (w-b*h)^2 ≤ w^2 := pow_le_pow_left₀ g gg 2
  have ei : e ≤ s+(w-b*h) := by
    by_contra! bad
    have prod := mul_pos (show 0 < e-(w-b*h)-s by linarith only [bad])
       (show 0 < e-(w-b*h)+s by linarith only [bad,f.start])
    linarith only [prod,zhi,f.sq,sq_nonneg h,width]
  have Z : 0 ≤ 2*b*(w-b*h)+h/2 := by have := f.bp; positivity
  constructor
  · have bound : (b-1/2)*(e^2+h^2/4-j)-(w-b*h+h/2)*e-w*h/2 ≤ q-b*j := by
      linarith only [large,neg_le_abs ((e+h/2)^2-j)]
    rcases le_total e (s-(w-b*h)) with le|ge
    · linarith only [bound,mul_le_mul_of_nonneg_left zlo p,mul_le_mul_of_nonneg_left le Z]
    let x := s-(w-b*h)
    have x0 : 0.79 ≤ x := by unfold x; linarith only [f.start,f.wu,gg]
    have k : 0 ≤ (b-1/2)*(e+x)-(w-b*h+h/2) := by
      have xe : 1 ≤ e+x := by unfold x at x0 ⊢; linarith only [x0,ge]
      have hg : h/2 ≤ w-b*h := by linarith only [(le_div_iff₀ z).mp cap]
      nlinarith only [xe,f.hb,f.wu,gg,hg]
    have ax : -2*x*(w-b*h) ≤ x^2+h^2/4-j := by
      unfold x
      linarith only [f.sq,width,sq_nonneg h]
    have h1 := mul_le_mul_of_nonneg_left ax p
    have h2 := mul_nonneg (sub_nonneg.mpr (show x ≤ e from ge)) k
    unfold x at h1 h2
    linarith only [bound,h1,h2]
  · linarith only [small,le_abs_self ((e-h/2)^2-j),mul_le_mul_of_nonneg_left zhi p,
      mul_le_mul_of_nonneg_left ei Z]

end KanePacking.Ramp
end

/- Source module RampGrid -/
section
namespace KanePacking.Ramp
open Finset

noncomputable def arc (b y : ℝ) := (b-y)*(b+1-y)/2

lemma pos_sum_exact (a b : ℤ) (y : ℝ) (ha : (a:ℝ) ≤ y) (hb : y ≤ (b:ℝ)) :
    ∑ i ∈ Icc a b, max 0 ((i:ℝ)-y) =
      arc b y - arc ⌊y⌋ y := by
  have naf : a ≤ ⌊y⌋ := Int.le_floor.mpr ha
  have fb : ⌊y⌋ ≤ b := by exact_mod_cast ((Int.floor_le y).trans hb)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = ⌊y⌋ + (n:ℤ) := by
    refine ⟨(b-⌊y⌋).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr fb)]
    omega
  clear fb hb
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero,sub_self]
    apply sum_eq_zero
    intro i hi
    have e : (i:ℝ) ≤ ⌊y⌋ := by exact_mod_cast (mem_Icc.mp hi).2
    exact max_eq_left (sub_nonpos.mpr (e.trans (Int.floor_le y)))
  | succ n ih =>
    let q := ⌊y⌋ + (n:ℤ)
    rw [Nat.cast_succ,← add_assoc]
    have inter : Icc a (q+1) = insert (q+1) (Icc a q) := by
      ext z
      rw [mem_Icc,mem_insert,mem_Icc]
      unfold q
      omega
    have fresh : q+1 ∉ Icc a q := by simp
    have lt : y < (↑(q+1:ℤ):ℝ) := by
      unfold q
      push_cast
      linarith only [Int.lt_floor_add_one y, Nat.cast_nonneg (α:=ℝ) n]
    rw [inter,sum_insert fresh,max_eq_right (sub_nonneg.mpr lt.le),ih]
    unfold arc q
    push_cast
    ring

lemma pos_sum (a b : ℤ) (y : ℝ) (ha : (a:ℝ) ≤ y) (hb : y ≤ (b:ℝ)) :
    arc b y ≤ ∑ i ∈ Icc a b, max 0 ((i:ℝ)-y) ∧
    ∑ i ∈ Icc a b, max 0 ((i:ℝ)-y) ≤ arc b y + 1/8 := by
  rw [pos_sum_exact a b y ha hb]
  have e := Int.floor_le y
  have f := Int.lt_floor_add_one y
  have g : arc ⌊y⌋ y ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr f.le)) (by norm_num)
  have k : -(1/8:ℝ) ≤ arc ⌊y⌋ y := by
    unfold arc
    linarith only [sq_nonneg ((⌊y⌋:ℝ)+1/2-y)]
  constructor <;> linarith only [g,k]

noncomputable def tent (x L R A B U : ℝ) : ℝ :=
  (max 0 (x-L) - max 0 (x-(L+A*U))) / A +
  (max 0 (x-R) - max 0 (x-(R-B*U))) / B

lemma tent_value {x L R A B U h : ℝ}
    (a : 0 < A) (b : 0 < B) (z : 0 ≤ h) (c : h ≤ U)
    (l : L+A*h ≤ x) (r : x ≤ R-B*h)
    (m : L+A*U ≤ R-B*U) : h ≤ tent x L R A B U := by
  have xl : L ≤ x := by linarith only [l,mul_nonneg a.le z]
  have xr : x ≤ R := by linarith only [r,mul_nonneg b.le z]
  unfold tent
  rw [max_eq_right (sub_nonneg.mpr xl),max_eq_left (sub_nonpos.mpr xr)]
  by_cases s : x ≤ L+A*U
  · rw [max_eq_left (sub_nonpos.mpr s),max_eq_left (sub_nonpos.mpr (s.trans m))]
    simp only [sub_zero,sub_self,zero_div,add_zero]
    exact (le_div_iff₀ a).mpr (by linarith only [l])
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge s))]
  have eq : (x-L-(x-(L+A*U)))/A = U := by
    rw [div_eq_iff a.ne']; ring
  rw [eq]
  by_cases g : x ≤ R-B*U
  · rw [max_eq_left (sub_nonpos.mpr g)]
    simpa only [sub_self,zero_div,add_zero] using c
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge g)),← sub_le_iff_le_add']
  apply (le_div_iff₀ b).mpr
  linarith only [r]

lemma tent_nonneg {x L R A B U : ℝ}
    (a : 0 < A) (b : 0 < B) (u : 0 ≤ U)
    (m : L+A*U ≤ R-B*U) : 0 ≤ tent x L R A B U := by
  have o : L ≤ L+A*U := le_add_of_nonneg_right (mul_nonneg a.le u)
  have p : R-B*U ≤ R := sub_le_self _ (mul_nonneg b.le u)
  by_cases l : x < L
  · unfold tent
    rw [max_eq_left (sub_nonpos.mpr l.le),max_eq_left (sub_nonpos.mpr (l.le.trans o)),
        max_eq_left (sub_nonpos.mpr (l.le.trans (o.trans (m.trans p)))),
        max_eq_left (sub_nonpos.mpr (l.le.trans (o.trans m)))]
    simp
  by_cases r : R < x
  · have h := p.trans r.le
    have k := m.trans h
    unfold tent
    rw [max_eq_right (sub_nonneg.mpr (o.trans k)),max_eq_right (sub_nonneg.mpr k),
        max_eq_right (sub_nonneg.mpr r.le),max_eq_right (sub_nonneg.mpr h)]
    exact le_of_eq (by field_simp; ring)
  exact tent_value a b le_rfl u (by simpa using not_lt.mp l) (by simpa using not_lt.mp r) m

end KanePacking.Ramp
end

/- Source module RampProof -/
section
noncomputable section

namespace KanePacking.Ramp
open Real

def lo (j w b s : ℝ) := b*j+2*b*w^2-b*w^2/2-2*b*w*s
def hi (j w b s : ℝ) := b*j+2*b*w^2+2*b*w*s
def rise (w b s : ℝ) := 2*(b+1/2)*((b-1/2)*s-b*w)
def fall (w b s : ℝ) := 2*(b+1/2)*((b-1/2)*s+b*w)
def top (w b : ℝ) := w/(b+1/2)

variable {j w b s q e h t u : ℝ}

lemma Frame.rise_pos (f : Frame j w b s) : 0 < rise w b s := by
  have a : 0 < (b-1/2)*s-b*w :=
    by nlinarith only [f.hb, f.start, f.wu]
  have := f.bp
  unfold rise
  positivity

lemma Frame.fall_pos (f : Frame j w b s) : 0 < fall w b s := by
  have a : 0 < b-1/2 := by linarith only [f.hb]
  have := f.bp
  have := f.wp
  have ss : 0 < s := by linarith only [f.start]
  unfold fall
  positivity

lemma Frame.plateau (f : Frame j w b s) :
    lo j w b s+rise w b s*top w b ≤ hi j w b s-fall w b s*top w b := by
  have bp := f.bp
  have a : hi j w b s-fall w b s*top w b-(lo j w b s+rise w b s*top w b) =
      2*w*s+b*w^2/2 := by
    unfold hi fall top lo rise
    field_simp
    ring
  rw [← sub_nonneg,a]
  have := f.bp
  have := f.wp
  have := f.hs
  positivity

lemma Frame.area (f : Frame j w b s) :
    top w b*(hi j w b s-lo j w b s) -
      (rise w b s+fall w b s)/2*(top w b)^2 ≤ 2*w^2*s+w^3/2 := by
  have bp := f.bp
  have a : top w b*(hi j w b s-lo j w b s) -
      (rise w b s+fall w b s)/2*(top w b)^2 =
      2*w^2*s+b*w^3/(2*(b+1/2)) := by
    unfold top hi lo rise fall
    field_simp
    ring
  rw [a]
  refine add_le_add le_rfl ?_
  apply (div_le_iff₀ (by positivity : 0 < 2*(b+1/2))).mpr
  linarith only [pow_pos f.wp 3]

lemma Frame.affine (f : Frame j w b s) (h0 : 0 ≤ h)
    (cap : h ≤ top w b)
    (a : |b*(e-h/2)^2-q| ≤ w*(e-h/2)-|(e-h/2)^2-j|/2)
    (d : |b*(e+h/2)^2-q| ≤ w*(e+h/2)-|(e+h/2)^2-j|/2) :
    lo j w b s+rise w b s*h ≤ q ∧ q ≤ hi j w b s-fall w b s*h := by
  have z : 0 < b+1/2 := by linarith only [f.hb]
  have p := (le_div_iff₀ z).mp (show h ≤ w/(b+1/2) from cap)
  have h₁ : 0 ≤ w-(b+1/2)*h := by linarith only [p]
  have h₂ : w-(b+1/2)*h+h ≤ w :=
    by nlinarith only [h0,f.hb]
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₁
  have h₄ := mul_nonneg h₁ h0
  have h₅ := sq_nonneg (w-(b+1/2)*h-w/2)
  obtain ⟨s₁,s₂⟩ := f.diff h0 cap a d
  unfold lo hi rise fall
  constructor
  · linarith only [s₁,mul_nonneg f.bp.le h₄,mul_nonneg f.bp.le h₅]
  · linarith only [s₂,mul_le_mul_of_nonneg_left h₃ f.bp.le]

lemma Frame.linear (f : Frame j w b s) (t0 : 0 ≤ t) (lt : t ≤ u)
    (a : |b*t^2-q| ≤ w*t-|t^2-j|/2)
    (d : |b*u^2-q| ≤ w*u-|u^2-j|/2) :
    0 ≤ u-t ∧ u-t ≤ top w b ∧
      lo j w b s+rise w b s*(u-t) ≤ q ∧ q ≤ hi j w b s-fall w b s*(u-t) := by
  have c := f.cap t0 lt a d
  refine ⟨sub_nonneg.mpr lt,c,f.affine (e:=(u+t)/2) (sub_nonneg.mpr lt) c ?_ ?_⟩
  · rw [show (u+t)/2-(u-t)/2=t by ring]
    exact a
  · rw [show (u+t)/2+(u-t)/2=u by ring]
    exact d

end KanePacking.Ramp

namespace KanePacking.Ramp
open Real

variable {j w b s : ℝ}

lemma Frame.root_upper (f : Frame j w b s) : s*sqrt j ≤ 1.023*j := by
  have jp : 0 < j := by linarith only [f.hj]
  have w2 := pow_le_pow_left₀ f.wp.le f.wu 2
  have a : s ≤ 1.023*sqrt j := by
    by_contra! h
    have r := pow_lt_pow_left₀ h (by positivity : 0 ≤ 1.023*sqrt j) (by decide : (2:ℕ) ≠ 0)
    linarith only [w2,f.sq,sq_sqrt jp.le,f.hj,r]
  have h := mul_le_mul_of_nonneg_right a (sqrt_nonneg j)
  linarith only [h,sq_sqrt jp.le]

private lemma drift (f : Frame j w b s) :
    0.999*(b-1/2)^2*j ≤ (b-1/2)^2*j-(b-1/4)*w^2 := by
  have m : 0 ≤ b-1/4 := by linarith only [f.hb]
  have d : w^2 ≤ 0.0441*j := by
    linarith only [pow_le_pow_left₀ f.wp.le f.wu 2,f.hj]
  have e : (b-1/4)*0.0441 ≤ 0.001*(b-1/2)^2 :=
    by nlinarith only [f.hb,sq_nonneg (b-64)]
  have k := mul_le_mul_of_nonneg_right e (show 0 ≤ j by linarith only [f.hj])
  linarith only [k,mul_le_mul_of_nonneg_left d m]

private lemma slope_cross (f : Frame j w b s) :
    b^2*(b-1/2)*(s*sqrt j) ≤
      1.03*(b+1/2)*((b-1/2)^2*j-(b-1/4)*w^2) := by
  have bp : 0 < b-1/2 := by linarith only [f.hb]
  have bq : 0 < b+1/2 := by linarith only [f.hb]
  have jp : 0 < j := by linarith only [f.hj]
  have g : 1.023*b^2 ≤ 1.03*0.999*(b+1/2)*(b-1/2) :=
    by nlinarith only [f.hb,sq_nonneg (b-64)]
  calc
    _ ≤ b^2*(b-1/2)*(1.023*j) :=
      mul_le_mul_of_nonneg_left f.root_upper (by positivity)
    _ = (1.023*b^2)*((b-1/2)*j) := by ring
    _ ≤ (1.03*0.999*(b+1/2)*(b-1/2))*((b-1/2)*j) :=
      mul_le_mul_of_nonneg_right g (by positivity)
    _ = 1.03*(b+1/2)*(0.999*(b-1/2)^2*j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (drift f) (by positivity)

lemma Frame.error (f : Frame j w b s) :
    (1/rise w b s + 1/fall w b s)/8 ≤ 1.03/(8*b^2*sqrt j) := by
  have jp : 0 < j := by linarith only [f.hj]
  have bp := f.bp
  have a := f.rise_pos
  have c := f.fall_pos
  have p : 0 < b+1/2 := by linarith only [f.hb]
  have id : rise w b s * fall w b s =
      4*(b+1/2)^2*((b-1/2)^2*j-(b-1/4)*w^2) := by
    have h := congrArg (fun x : ℝ => 4*(b+1/2)^2*(b-1/2)^2*x) f.sq
    unfold rise fall
    linarith only [h]
  have su : rise w b s + fall w b s = 4*(b+1/2)*(b-1/2)*s := by
    unfold rise fall; ring
  have r := mul_le_mul_of_nonneg_left (slope_cross f) (show 0 ≤ 4*(b+1/2) by positivity)
  have goal : (rise w b s+fall w b s)*b^2*sqrt j ≤
      1.03*(rise w b s*fall w b s) := by
    rw [su,id]
    linarith only [r]
  field_simp
  linarith only [goal]

end KanePacking.Ramp

namespace KanePacking.Ramp
open Finset

lemma sum_tent {L R A B U z : ℝ} (a : 0 < A) (b : 0 < B) (u : 0 ≤ U)
    (m : L+A*U ≤ R-B*U) (I : Finset ℤ) (h : ℤ → ℝ)
    (ok : ∀ i ∈ I, 0 ≤ h i ∧ h i ≤ U ∧
        L+A*h i ≤ (i:ℝ)+z ∧ (i:ℝ)+z ≤ R-B*h i) :
    ∑ i ∈ I, h i ≤ U*(R-L)-(A+B)/2*U^2+(1/A+1/B)/8 := by
  let o := ⌊L-z⌋
  let n := ⌈R-z⌉
  have lo : (o:ℝ) ≤ L-z := Int.floor_le _
  have hi : R-z ≤ (n:ℝ) := Int.le_ceil _
  have O : L ≤ L+A*U := le_add_of_nonneg_right (mul_nonneg a.le u)
  have P : R-B*U ≤ R := sub_le_self _ (mul_nonneg b.le u)
  let S := Icc o n
  have sub : I ⊆ S := by
    intro i it
    obtain ⟨t,_,l,r⟩ := ok i it
    have le : (o:ℝ) ≤ i := by linarith only [lo,l,mul_nonneg a.le t]
    have ge : (i:ℝ) ≤ n := by linarith only [hi,r,mul_nonneg b.le t]
    exact mem_Icc.mpr ⟨by exact_mod_cast le, by exact_mod_cast ge⟩
  let F := fun y : ℝ => ∑ i ∈ S, max 0 ((i:ℝ)+z-y)
  have bounds : ∀ y, L ≤ y → y ≤ R →
      arc n (y-z) ≤ F y ∧ F y ≤ arc n (y-z)+1/8 := by
    intro y h₁ h₂
    have e : ∀ i : ℤ, (i:ℝ)+z-y=(i:ℝ)-(y-z) := by intro; ring
    unfold F S
    simp_rw [e]
    exact pos_sum o n (y-z) (by linarith only [lo,h₁]) (by linarith only [hi,h₂])
  have LR := O.trans (m.trans P)
  have f := (bounds L le_rfl LR).2
  have g := (bounds R LR le_rfl).2
  have r := (bounds (L+A*U) O (m.trans P)).1
  have s := (bounds (R-B*U) (O.trans m) P).1
  calc
    _ ≤ ∑ i ∈ I, tent ((i:ℝ)+z) L R A B U := by
        apply sum_le_sum
        intro i it
        obtain ⟨t,u,l,r⟩ := ok i it
        exact tent_value a b t u l r m
    _ ≤ ∑ i ∈ S, tent ((i:ℝ)+z) L R A B U :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => tent_nonneg a b u m)
    _ = (F L-F (L+A*U))/A + (F R-F (R-B*U))/B := by
        unfold F tent
        rw [sum_add_distrib, ← sum_div, ← sum_div, sum_sub_distrib, sum_sub_distrib]
    _ ≤ (arc n (L-z)+1/8-arc n (L+A*U-z))/A +
        (arc n (R-z)+1/8-arc n (R-B*U-z))/B :=
        add_le_add (div_le_div_of_nonneg_right (sub_le_sub f r) a.le)
          (div_le_div_of_nonneg_right (sub_le_sub g s) b.le)
    _ = _ := by unfold arc; field_simp; ring

end KanePacking.Ramp

namespace KanePacking.Ramp
open Finset Real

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

lemma positive_width (j w b : ℝ) (hj : 1 ≤ j) (hw : 0 < w) (hw' : w ≤ 0.21)
    (hb : 64 ≤ b) (I : Finset ℤ) (x y : ℤ → ℝ)
    (hbox : ∀ m ∈ I, 0 ≤ x m ∧ x m ≤ y m ∧
      |b*(x m)^2-((m:ℝ)+j/2)| ≤ w*x m-|(x m)^2-j|/2 ∧
      |b*(y m)^2-((m:ℝ)+j/2)| ≤ w*y m-|(y m)^2-j|/2) :
    (I.card:ℝ) ≤ 4*b*w*sqrt (j+w^2)+1 ∧
    ∑ m ∈ I, (y m-x m) ≤
      2*w^2*sqrt (j+w^2) + w^3/2 + 1.03/(8*b^2*sqrt j) := by
  let s := sqrt (j+w^2)
  have jp : 0 < j := by linarith only [hj]
  have f : Frame j w b s := ⟨hj,hw,hw',hb,sqrt_nonneg _,sq_sqrt (by positivity)⟩
  have h : b*(s-w)^2 ≤ b*(s+w)^2 :=
    by linarith only [mul_nonneg (mul_nonneg f.bp.le hw.le) f.hs]
  have u : 0 ≤ top w b := by unfold top; have := f.bp; positivity
  constructor
  · have v := int_count I _ _ (j/2) h (fun m hm =>
      f.support (hbox m hm).1 (hbox m hm).2.2.1)
    change (I.card:ℝ) ≤ 4*b*w*s+1
    linarith only [v]
  refine le_trans (sum_tent (z:=j/2) f.rise_pos f.fall_pos u f.plateau I
    (fun i => y i-x i) ?_) (add_le_add f.area f.error)
  intro i hi
  obtain ⟨t,l,m,n⟩ := hbox i hi
  exact f.linear t l m n

/-- For given a and j each charged integer window start determines
one ordinate m and one radius r. At fixed m the range of r costs
its width, with the endpoint allowance paid once for this m. -/
theorem positive_windows {j w b V high low E : ℝ}
    (hj : 1 ≤ j) (hw : 0 < w) (hw' : w ≤ 0.21) (hb : 64 ≤ b)
    (v0 : 0 ≤ V) (ep : 0 ≤ E) (hc : high-low+1 ≤ E)
    (A : Finset ℤ) (m : ℤ → ℤ) (r : ℤ → ℝ)
    (ok : ∀ k ∈ A, 0 ≤ r k ∧
      |b*(r k)^2-((m k:ℝ)+j/2)| ≤ w*r k-|(r k)^2-j|/2 ∧
      V*r k-high ≤ (k:ℝ) ∧ (k:ℝ) ≤ V*r k-low) :
    (A.card:ℝ) ≤ V * (2*w^2*sqrt (j+w^2) + w^3/2 + 1.03/(8*b^2*sqrt j)) +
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
  obtain ⟨count,length⟩ := positive_width j w b hj hw hw' hb I x y (fun i hi => (h i hi).1)
  have rep : A.card = ∑ i ∈ I, (S i).card :=
    card_eq_sum_card_fiberwise (f:=m) (t:=I) (fun _ ha => mem_image_of_mem m ha)
  calc
    (A.card:ℝ) = ∑ i ∈ I, ((S i).card:ℝ) := by rw [rep,Nat.cast_sum]
    _ ≤ ∑ i ∈ I, (V*(y i-x i)+E) := sum_le_sum (fun i hi => (h i hi).2)
    _ = V*(∑ i ∈ I, (y i-x i)) + E*(I.card:ℝ) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm E]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left length v0)
      (mul_le_mul_of_nonneg_left count ep)

end KanePacking.Ramp

namespace KanePacking.Ramp
open Finset Real

lemma midpoint_sum {m v : ℝ} (I : Finset ℕ)
    (hm : 0 < m) (hv : m ≤ v)
    (ha : ∀ a ∈ I, m+1/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ v-1/2)
    (f F : ℝ → ℝ) (mon : ∀ x y, 0 < x → x ≤ y → F x ≤ F y)
    (point : ∀ x, 0 < x-1/2 → f x ≤ F (x+1/2)-F (x-1/2)) :
    ∑ a ∈ I, f a ≤ F v-F m := by
  induction I using Finset.induction_on_max generalizing v with
  | empty =>
    rw [sum_empty]
    exact sub_nonneg.mpr (mon _ _ hm hv)
  | insert a I top ih =>
    have na : a ∉ I := fun h => lt_irrefl _ (top a h)
    rw [sum_insert na]
    obtain ⟨al,ar⟩ := ha a (mem_insert_self a I)
    have p : m ≤ (a:ℝ)-1/2 := by linarith only [al]
    have z : 0 < (a:ℝ)-1/2 := hm.trans_le p
    have g : ∀ x ∈ I, m+1/2 ≤ (x:ℝ) ∧ (x:ℝ) ≤ ((a:ℝ)-1/2)-1/2 := by
      intro x hx
      have s : (x:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt (top x hx)
      exact ⟨(ha x (mem_insert_of_mem hx)).1,by linarith only [s]⟩
    have k := mon ((a:ℝ)+1/2) v (by linarith only [z]) (by linarith only [ar])
    linarith only [ih p g,point _ z,k]

lemma midpoint_point {x : ℝ} (hx : 0 < x-1/2) :
    1/sqrt x ≤ 2*sqrt (x+1/2)-2*sqrt (x-1/2) ∧
    1/(x*sqrt x) ≤ -(2/sqrt (x+1/2))- -(2/sqrt (x-1/2)) ∧
    1/x^2 ≤ -(1/(x+1/2))- -(1/(x-1/2)) := by
  let p := x-1/2
  let q := x+1/2
  have px : 0 < x := by linarith only [hx]
  have pp : 0 < p := hx
  have pq : 0 < q := by unfold q; positivity
  have step : q-p=1 := by unfold p q; ring
  have sm : p+q=2*x := by unfold p q; ring
  have h := sqrt_le_sqrt (show p ≤ q by linarith only [step])
  have k : sqrt p*sqrt q ≤ x := by
    linarith only [sq_nonneg (sqrt p-sqrt q),sq_sqrt pp.le,sq_sqrt pq.le,sm]
  have v : sqrt p+sqrt q ≤ 2*sqrt x := by
    by_contra! bad
    have r := pow_lt_pow_left₀ bad (by positivity : 0 ≤ 2*sqrt x) (by decide : (2:ℕ) ≠ 0)
    linarith only [r,k,sq_sqrt pp.le,sq_sqrt pq.le,sq_sqrt px.le,sm]
  have first : 1/sqrt x ≤ 2*sqrt q-2*sqrt p := by
    apply (div_le_iff₀ (by positivity : 0 < sqrt x)).mpr
    linarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr h),step,sq_sqrt pq.le,sq_sqrt pp.le]
  refine ⟨first,?_,?_⟩
  · calc
      _ = (1/sqrt x)/x := by ring
      _ ≤ (2*sqrt q-2*sqrt p)/x := div_le_div_of_nonneg_right first px.le
      _ ≤ (2*sqrt q-2*sqrt p)/(sqrt p*sqrt q) :=
        div_le_div_of_nonneg_left (by linarith only [h]) (by positivity) k
      _ = -(2/sqrt q)- -(2/sqrt p) := by field_simp; ring
  · calc
      _ ≤ 1/(p*q) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by unfold p q; nlinarith)
      _ = -(1/q)- -(1/p) := by field_simp; linarith only [step]

lemma midpoint_costs {m v : ℝ} (I : Finset ℕ)
    (hm : 0 < m) (hv : m ≤ v)
    (ha : ∀ a ∈ I, m+1/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ v-1/2) :
    (∑ a ∈ I, 1/((a:ℝ)*sqrt a)) ≤ 2*(1/sqrt m-1/sqrt v) ∧
    (∑ a ∈ I, 1/(a:ℝ)^2) ≤ 1/m-1/v ∧
    (∑ a ∈ I, 1/sqrt (a:ℝ)) ≤ 2*(sqrt v-sqrt m) ∧
    (I.card:ℝ) ≤ v-m := by
  refine ⟨?_,?_,?_,?_⟩
  · have g := midpoint_sum I hm hv ha (fun x => 1/(x*sqrt x)) (fun x => -(2/sqrt x))
      (fun _ _ h k => neg_le_neg (div_le_div_of_nonneg_left (by norm_num)
        (sqrt_pos.mpr h) (sqrt_le_sqrt k))) (fun _ h => (midpoint_point h).2.1)
    exact g.trans (le_of_eq (by ring))
  · have g := midpoint_sum I hm hv ha (fun x => 1/x^2) (fun x => -(1/x))
      (fun _ _ h k => neg_le_neg (div_le_div_of_nonneg_left zero_le_one h k))
      (fun _ h => (midpoint_point h).2.2)
    exact g.trans (le_of_eq (by ring))
  · have g := midpoint_sum I hm hv ha (fun x => 1/sqrt x) (fun x => 2*sqrt x)
      (fun _ _ _ k => mul_le_mul_of_nonneg_left (sqrt_le_sqrt k) (by norm_num))
      (fun _ h => (midpoint_point h).1)
    exact g.trans (le_of_eq (by ring))
  · have g := midpoint_sum I hm hv ha (fun _ => 1) id (fun _ _ _ k => k)
      (fun _ _ => by dsimp; linarith)
    simpa using g

end KanePacking.Ramp

namespace KanePacking.Ramp
open Real
variable {a j : ℕ} {B D H : ℝ}

lemma x_range (hj : 1 ≤ j) (p : 6 ≤ B) : 0.66 ≤ x_j B j ∧ x_j B j ≤ 1 := by
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have bp : 0 < B := by linarith
  have bj : (6:ℝ) ≤ B*j := by
    linarith only [p,mul_le_mul_of_nonneg_left jp bp.le]
  have bj' : 0 < B*(j:ℝ) := by linarith
  unfold x_j
  constructor
  · have hh : 2*1.001/(B*(j:ℝ)) ≤ 0.34 := (div_le_iff₀ bj').mpr (by linarith only [bj])
    linarith only [hh]
  · exact sub_le_self _ (by positivity)

lemma strip_radius (hj : 1 ≤ j) (p : 6 ≤ B) (d : 0 < D) (h : A_j B j D ≤ a) :
    0 < (a:ℝ) ∧ 0 < w a D ∧ w a D ≤ 0.21 ∧
    sqrt ((j:ℝ)+(w a D)^2) ≤ R_j B j*sqrt j := by
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have bp : 0 < B := by linarith
  have jp' : 0 < (j:ℝ) := by linarith
  have xp : 0 < x_j B j := by linarith only [(x_range hj p).1]
  have bp' : 36 ≤ B^2*(j:ℝ) := by
    have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 6 by norm_num) p 2
    linarith only [q,mul_le_mul_of_nonneg_left jp (sq_nonneg B)]
  have bot : 23.76 ≤ B^2*j*x_j B j := by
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

end KanePacking.Ramp

namespace KanePacking.Ramp
open Real Finset

variable {a j : ℕ} {B D H b high low E : ℝ}

private lemma Vcube (ap : 0 < (a:ℝ)) (dp : 0 < D) (H : ℝ) :
    V a D H*((w a D)^3/2) = H*1.001^3/(8*D) * (1/(a:ℝ)^2) := by
  have sw : (w a D)^2 = 1.001^2/(2*(a:ℝ)*D) := by
    unfold w
    rw [div_pow,sq_sqrt (by positivity)]
  calc
    _ = V a D H*w a D*(w a D)^2/2 := by ring
    _ = _ := by rw [Vw ap dp,sw]; ring

private lemma Verror (_ap : 0 < (a:ℝ)) (dp : 0 < D) (H b : ℝ) (j : ℕ) :
    V a D H*(1.03/(8*b^2*sqrt j)) =
      H*1.03/(8*b^2)*sqrt (D/(2*j))*(1/sqrt a) := by
  unfold V
  rw [sqrt_div dp.le,sqrt_div dp.le,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma point_bound
    (hj : 1 ≤ j) (bp : 6 ≤ B) (dp : 0 < D) (hp : 0 < H)
    (hb : 64 ≤ b) (ep : 0 ≤ E) (hc : high-low+1 ≤ E)
    (ha : A_j B j D ≤ (a:ℝ))
    (T : Finset ℤ) (m : ℤ → ℤ) (r : ℤ → ℝ)
    (ok : ∀ k ∈ T, 0 ≤ r k ∧
      |b*(r k)^2-((m k:ℝ)+(j:ℝ)/2)| ≤ w a D*r k-|(r k)^2-(j:ℝ)|/2 ∧
      V a D H*r k-high ≤ (k:ℝ) ∧ (k:ℝ) ≤ V a D H*r k-low) :
    (T.card:ℝ) ≤
      H*1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D)) * (1/((a:ℝ)*sqrt a)) +
      H*1.001^3/(8*D) * (1/(a:ℝ)^2) +
      H*1.03/(8*b^2)*sqrt (D/(2*j))*(1/sqrt a) +
      E*(4*b*1.001*R_j B j*sqrt ((j:ℝ)/(2*D)) * (1/sqrt a) + 1) := by
  obtain ⟨ap,wp,ws,rs⟩ := strip_radius hj bp dp ha
  have vp : 0 ≤ V a D H := by unfold V; positivity
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have pb : 0 < b := by linarith only [hb]
  have wc := positive_windows jp wp ws hb vp ep hc T m r ok
  have ur := mul_le_mul_of_nonneg_left rs wp.le
  rw [← mul_assoc, mul_right_comm (w a D) (R_j B j),w_root ap dp] at ur
  refine wc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ep))
  · rw [mul_add,mul_add,Vcube ap dp,Verror ap dp]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    calc
      _ = 2*(V a D H*w a D)*(w a D*sqrt ((j:ℝ)+(w a D)^2)) := by ring
      _ ≤ 2*(V a D H*w a D)*(1.001*sqrt ((j:ℝ)/(2*D))/sqrt a * R_j B j) :=
        mul_le_mul_of_nonneg_left ur (by positivity)
      _ = _ := by rw [Vw ap dp]; ring
  · calc
      _ = 4*b*(w a D*sqrt ((j:ℝ)+(w a D)^2))+1 := by ring
      _ ≤ 4*b*(1.001*sqrt ((j:ℝ)/(2*D))/sqrt a * R_j B j)+1 :=
        add_le_add (mul_le_mul_of_nonneg_left ur (by positivity)) le_rfl
      _ = _ := by ring

end KanePacking.Ramp

namespace KanePacking.Ramp
open Finset Real

lemma combine {m v : ℝ} (I : Finset ℕ)
    (hm : 0 < m) (hv : m ≤ v)
    (ha : ∀ a ∈ I, m+1/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ v-1/2)
    {P Q R S X E : ℝ} (pc : 0 ≤ P) (qc : 0 ≤ Q) (rc : 0 ≤ R)
    (sc : 0 ≤ S) (xc : 0 ≤ X) (ec : 0 ≤ E)
    (f : ℕ → ℝ) (cost : ∀ a ∈ I, f a ≤ P*(1/((a:ℝ)*sqrt a))+
      Q*(1/(a:ℝ)^2)+R*(1/sqrt a)+E*(S*(1/sqrt a)+X)) :
    ∑ a ∈ I, f a ≤ P*(2*(1/sqrt m-1/sqrt v))+Q*(1/m-1/v)+
      R*(2*(sqrt v-sqrt m))+E*(S*(2*(sqrt v-sqrt m))+(v-m)*X) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := midpoint_costs I hm hv ha
  have t := sum_le_sum cost
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at t
  exact t.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ pc) (mul_le_mul_of_nonneg_left h₂ qc))
    (mul_le_mul_of_nonneg_left h₃ rc)) (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h₃ sc) (mul_le_mul_of_nonneg_right h₄ xc)) ec))

lemma scaled {H C P Q R S X E : ℝ} (hp : 0 < H)
    (h : C ≤ H*P+H*Q+H*R+E*(S+X)) :
    C/H ≤ P+Q+R+E*(S/H+X/H) := by
  rw [div_le_iff₀ hp]
  refine h.trans (le_of_eq ?_)
  field_simp

end KanePacking.Ramp

end
end

/- Source module RampStrip -/
section
namespace KanePacking.Ramp
open Real Finset

lemma major {B D H b d g H₀ W V₀ m v E : ℝ} {j J : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hDg : D ≤ g)
    (hp : 0 < H₀) (hH : H₀ ≤ H) (hb : 0 < b)
    (bl : b/H ≤ 1/W+1/(2*H₀)) (br : 1/b ≤ V₀/H₀)
    (hm : 0 < m) (hv : m ≤ v) (ep : 0 ≤ E) :
    (2*1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D))*(1/sqrt m-1/sqrt v) +
     1.001^3/(8*D)*(1/m-1/v) +
     1.03/4*(1/b)^2*sqrt (D/(2*j))*(sqrt v-sqrt m) +
     E*(8*(b/H)*1.001*R_j B j*sqrt ((j:ℝ)/(2*D))*(sqrt v-sqrt m) +
        (v-m)/H)) / J ≤ ramp_j B d g H₀ W V₀ m v E j J := by
  have dp := hd.trans_le hdD
  have hp' := hp.trans_le hH
  have rp : 0 ≤ R_j B j := sqrt_nonneg _
  have sr : sqrt m ≤ sqrt v := sqrt_le_sqrt hv
  have x : 0 ≤ 1/sqrt m-1/sqrt v :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hm) sr)
  have y : 0 ≤ 1/m-1/v := sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hm hv)
  have z : 0 ≤ sqrt v-sqrt m := sub_nonneg.mpr sr
  have p : 0 ≤ 1/W+1/(2*H₀) := (show 0 ≤ b/H by positivity).trans bl
  have t : 0 ≤ V₀/H₀ := (show 0 ≤ 1/b by positivity).trans br
  have k : 0 ≤ v-m := sub_nonneg.mpr hv
  have rt := sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg j)
    (by positivity : 0 < 2*d) (mul_le_mul_of_nonneg_left hdD (by norm_num)))
  have dt := sqrt_le_sqrt (div_le_div_of_nonneg_right hDg
    (by positivity : (0:ℝ) ≤ 2*(j:ℝ)))
  unfold ramp_j
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (mul_le_mul_of_nonneg_left
    (add_le_add ?_ (div_le_div_of_nonneg_left k hp hH)) ep)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rt (by positivity)) x
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (mul_le_mul_of_nonneg_left hdD (by norm_num))) y
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) br 2)
        (by norm_num)) dt (sqrt_nonneg _) (by positivity)) z
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left bl (by norm_num)) (by norm_num)) rp)
        rt (sqrt_nonneg _) (by positivity)) z

end KanePacking.Ramp

namespace KanePacking
open Real Finset

/-- Finite positive-separation estimate with the endpoints and scale bounds already substituted. -/
theorem ramp_strip {aI : Finset ℕ} {A : ℕ → Finset ℤ} {j J : ℕ}
    {B d g H₀ W V₀ m v E D H b high low : ℝ}
    (hj : 1 ≤ j) (hjJ : j < J) (hB : 6 ≤ B)
    (hd : 0 < d) (hdD : d ≤ D) (hDg : D ≤ g)
    (hp : 0 < H₀) (hH : H₀ ≤ H) (hb : 64 ≤ b)
    (bl : b/H ≤ 1/W+1/(2*H₀)) (br : 1/b ≤ V₀/H₀)
    (hm : 0 < m) (hv : m ≤ v) (ep : 0 ≤ E) (hc : high-low+1 ≤ E)
    (ha : ∀ a ∈ aI, A_j B j D ≤ (a:ℝ) ∧ m+1/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ v-1/2)
    (hw : ∀ a ∈ aI, ∃ (n : ℤ → ℤ) (r : ℤ → ℝ), ∀ k ∈ A a,
      0 ≤ r k ∧ |b*(r k)^2-((n k:ℝ)+(j:ℝ)/2)| ≤ w a D*r k-|(r k)^2-(j:ℝ)|/2 ∧
      V a D H*r k-high ≤ (k:ℝ) ∧ (k:ℝ) ≤ V a D H*r k-low) :
    (∑ a ∈ aI, ((A a).card:ℝ))/((J:ℝ)*H) ≤ ramp_j B d g H₀ W V₀ m v E j J := by
  have Jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have pb : 0 < b := by linarith only [hb]
  have dp := hd.trans_le hdD
  have ph := hp.trans_le hH
  have rp : 0 ≤ R_j B j := sqrt_nonneg _
  have rx : 0 ≤ sqrt ((j:ℝ)/(2*D)) := sqrt_nonneg _
  have ry : 0 ≤ sqrt (D/(2*j)) := sqrt_nonneg _
  let t := 1.001^2*R_j B j*sqrt ((j:ℝ)/(2*D))
  let q := 1.001^3/(8*D)
  let r := 1.03/8*(1/b)^2*sqrt (D/(2*j))
  let k := 4*(b/H)*1.001*R_j B j*sqrt ((j:ℝ)/(2*D))
  have tp : 0 ≤ t := by unfold t; positivity
  have qp : 0 ≤ q := by unfold q; positivity
  have r0 : 0 ≤ r := by unfold r; positivity
  have kp : 0 ≤ k := by unfold k; positivity
  have charge : ∀ a ∈ aI, ((A a).card:ℝ)/H ≤
        t*(1/((a:ℝ)*sqrt a))+q*(1/(a:ℝ)^2)+r*(1/sqrt a)+E*(k*(1/sqrt a)+1/H) := by
    intro a ai
    obtain ⟨n,u,cond⟩ := hw a ai
    have cost := Ramp.point_bound hj hB dp ph hb ep hc (ha a ai).1 (A a) n u cond
    have h : ((A a).card:ℝ) ≤
        H*(t*(1/((a:ℝ)*sqrt a)))+H*(q*(1/(a:ℝ)^2))+H*(r*(1/sqrt a))+
        E*(4*b*1.001*R_j B j*sqrt ((j:ℝ)/(2*D))*(1/sqrt a)+1) := by
      exact cost.trans (le_of_eq (by unfold t q r; ring))
    exact (Ramp.scaled ph h).trans (le_of_eq (by unfold k; ring))
  have sum := Ramp.combine aI hm hv (fun i hi => (ha i hi).2)
    tp qp r0 kp (by positivity : 0 ≤ 1/H) ep (fun i => ((A i).card:ℝ)/H) charge
  refine le_trans ?_ (Ramp.major hd hdD hDg hp hH pb bl br hm hv ep)
  rw [div_mul_eq_div_div_swap,sum_div]
  refine div_le_div_of_nonneg_right (sum.trans ?_) Jp.le
  exact le_of_eq (by unfold t q r k; ring)

end KanePacking
end

/- Source module RampZeroCount -/
section
namespace KanePacking
open Finset Real Ramp

variable {x y H d H₀ W V₀ p q : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}

lemma Good.ramp_witness
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (sc : Scale0 x y H d H₀ W V₀)
    (big : ∀ s ∈ S, H < s)
    (low : ∀ s ∈ S, p*H ≤ k s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q*H)
    {J a : ℕ} (ha : 0 < a) (i : ℤ) (hi : i ∈ edgeWin S k J 0 a) :
    ∃ t : ℝ, ∃ m : ℕ, 0 < m ∧ p*H ≤ t ∧ t ≤ min (q*H) (H/a) ∧ t-J+1 ≤ i ∧
      (i:ℝ) ≤ t ∧ |2*(a:ℝ)*center x y*t^2-m| ≤ cost0 d H₀ W V₀ p a/(D x y H*H)*t := by
  obtain ⟨s,hs,t,ht,st,ae,e,le,ge⟩ := mem_edge hi
  rw [Nat.add_zero] at e
  have kr : (0:ℝ) < k s := by exact_mod_cast good.pos s hs
  have ar : (0:ℝ) < a := by exact_mod_cast ha
  have gap : (t:ℝ)-s = 2*a := by
    rw [(odd_diff (good.odd s hs) (good.odd t ht) st).2,ae]
  have v := good.gap ht
  have rt := good.right t ht
  rw [← e] at v ge rt
  have small : (a:ℝ) * k s ≤ H := by
    linarith only [congrArg (fun z : ℝ => z*(k s:ℝ)) gap,
      (abs_le.mp v).2,(abs_le.mp (good.gap hs)).1]
  have lt := good.nstrict unique hs ht st (big t ht) e
  refine ⟨k s,n s-n t,Nat.sub_pos_of_lt lt,low s hs,le_min (cut s hs) ?_,
    by exact_mod_cast le,by exact_mod_cast ge,?_⟩
  · exact (le_div_iff₀ ar).mpr (by rwa [mul_comm])
  rw [Nat.cast_sub lt.le]
  have am : (a:ℝ)*p ≤ 1 := by
    apply le_of_mul_le_mul_right _ sc.hh
    linarith only [small,mul_le_mul_of_nonneg_left (low s hs) ar.le]
  have c := center_estimate (sc.hh.trans (big s hs)) (sc.hh.trans (big t ht))
    kr ar sc.hx sc.hh sc.mm (good.left s hs) (good.right s hs) (good.left t ht) rt
    (good.gap hs) v gap small (low s hs)
  exact le_trans c (mul_le_mul_of_nonneg_right (sc.rate am) kr.le)

lemma Good.ramp_count
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (sc : Scale0 x y H d H₀ W V₀)
    (big : ∀ s ∈ S, H < s) (hp : 0 < p)
    (low : ∀ s ∈ S, p*H ≤ k s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q*H)
    {J : ℕ} (hj : 1 ≤ J) (a : ℕ) (ha : a ∈ indices S k J 0) :
    let X := min q (1/(a:ℝ))
    let E := cost0 d H₀ W V₀ p a/(D x y H*H)
    let c := 2*(a:ℝ)*center x y
    (0 < a ∧ (a:ℝ)*p ≤ 1) ∧
    ((edgeWin S k J 0 a).card:ℝ) ≤
      (c*((X*H)^2-(p*H)^2)+E*(X*H+p*H)+1)*(E/c+J) := by
  obtain ⟨a0,i,hi⟩ := mem_filter.mp ha
  have ap : 0 < a := (mem_Icc.mp a0).1
  have ar : (0:ℝ) < a := by exact_mod_cast ap
  have witness := good.ramp_witness (J:=J) unique sc big low cut ap
  obtain ⟨t,_,_,lo,hi',_⟩ := witness i hi
  have bound := lo.trans hi'
  have am : (a:ℝ)*p ≤ 1 := by
    apply le_of_mul_le_mul_right _ sc.hh
    linarith only [(le_div_iff₀ ar).mp (bound.trans (min_le_right _ _))]
  have ep : 0 ≤ cost0 d H₀ W V₀ p a/(D x y H*H) :=
    (div_pos (sc.cost_pos am) (mul_pos sc.dp sc.hh)).le
  refine ⟨⟨ap,am⟩,?_⟩
  have cp := sc.bounds.1
  rw [min_mul_of_nonneg _ _ sc.hh.le,one_div,inv_mul_eq_div]
  exact slot_count hj (mul_pos hp sc.hh) bound le_rfl (by positivity) ep witness

end KanePacking
end

/- Source module RampZeroTerm -/
section
namespace KanePacking.Ramp
open Real Finset

set_option maxHeartbeats 500000 in
private lemma split_count {C a d H J : ℝ}
    (cp : 0 < C) (ap : 0 < a) (dp : 0 < d) (hp : 0 < H) (jp : 0 < J)
    (X p R : ℝ) :
    let E := R/(d*H)
    let n := 1+R/d*(X+p)
    let c := 2*a*C
    (c*((X*H)^2-(p*H)^2)+E*(X*H+p*H)+1)*(E/c+J)/(J*H)=
      2*a*(C*H)*(X^2-p^2)+n/H+
      ((X^2-p^2)/d+n/(2*a)*(1/(C*d*H^2)))*R/J := by
  dsimp
  field_simp
  ring

variable {x y H d H₀ W V₀ p q : ℝ} {a J : ℕ}

lemma Scale0.lower (sc : Scale0 x y H d H₀ W V₀) :
    1/(center x y*D x y H*H^2) ≤ V₀/H₀ := by
  have hh := sc.hh
  have cp := sc.bounds.1
  have dp := sc.dp
  apply le_trans _ sc.vl
  apply (div_le_div_iff₀ (by positivity) hh).mpr
  linarith only [mul_le_mul_of_nonneg_right sc.bounds.2.1 hh.le]

lemma Scale0.term_nonneg (sc : Scale0 x y H d H₀ W V₀) (hp : 0 < p) (pq : p ≤ q)
    (ha : 0 < a) (am : (a:ℝ)*p ≤ 1) :
    0 ≤ ramp_a d H₀ W V₀ p q J a := by
  have ar : (0:ℝ) < a := by exact_mod_cast ha
  let X := min q (1/(a:ℝ))
  let R := cost0 d H₀ W V₀ p a
  let n := 1+R/d*(X+p)
  have xp : p ≤ X := le_min pq ((le_div_iff₀ ar).mpr (by rwa [mul_comm]))
  have xp' := hp.trans_le xp
  have dif : 0 ≤ X^2-p^2 := sub_nonneg.mpr (by gcongr)
  have rp : 0 < R := sc.cost_pos am
  have dp := sc.hd
  have vp := sc.vp
  have wp := sc.wp
  have hp' := sc.hp
  have mp := sc.mu_pos
  have np : 0 < n := by unfold n; positivity
  change 0 ≤ 2*(a:ℝ)*mu V₀ H₀/(W*d)*(X^2-p^2)+n/H₀+
    ((X^2-p^2)/d+n*V₀/(2*a*H₀))*R/J
  positivity

lemma Scale0.term_upper (sc : Scale0 x y H d H₀ W V₀) (hp : 0 < p) (pq : p ≤ q)
    (hj : 1 ≤ J) (ha : 0 < a) (am : (a:ℝ)*p ≤ 1) :
    let X := min q (1/(a:ℝ))
    let E := cost0 d H₀ W V₀ p a/(D x y H*H)
    let c := 2*(a:ℝ)*center x y
    (c*((X*H)^2-(p*H)^2)+E*(X*H+p*H)+1)*(E/c+J)/((J:ℝ)*H) ≤
    ramp_a d H₀ W V₀ p q J a := by
  have jp : (0:ℝ) < J := by exact_mod_cast (show 0 < J from hj)
  have ar : (0:ℝ) < a := by exact_mod_cast ha
  let X := min q (1/(a:ℝ))
  let R := cost0 d H₀ W V₀ p a
  let n := 1+R/d*(X+p)
  let r := 1+R/(D x y H)*(X+p)
  have xp : p ≤ X := le_min pq ((le_div_iff₀ ar).mpr (by rwa [mul_comm]))
  have xp' := hp.trans_le xp
  have dif : 0 ≤ X^2-p^2 := sub_nonneg.mpr (by gcongr)
  have rp : 0 < R := sc.cost_pos am
  have dp := sc.hd
  have dp' := sc.dp
  have vp := sc.vp
  have wp := sc.wp
  have hp' := sc.hp
  have hh := sc.hh
  have cp := sc.bounds.1
  have mp := sc.mu_pos
  have np : 0 < n := by unfold n; positivity
  have rn : r ≤ n := add_le_add le_rfl <| mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left rp.le dp sc.dd) (add_pos xp' hp).le
  refine le_trans (split_count cp ar dp' hh jp X p R).le ?_

  change 2*(a:ℝ)*(center x y*H)*(X^2-p^2)+r/H+
      ((X^2-p^2)/D x y H+r/(2*a)*(1/(center x y*D x y H*H^2)))*R/J ≤
    2*(a:ℝ)*mu V₀ H₀/(W*d)*(X^2-p^2)+n/H₀+
      ((X^2-p^2)/d+n*V₀/(2*a*H₀))*R/J
  have fst : 2*(a:ℝ)*(center x y*H) ≤ 2*(a:ℝ)*mu V₀ H₀/(W*d) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left sc.bounds.2.2 (by positivity)
  have nd : r/H ≤ n/H₀ :=
    (div_le_div_of_nonneg_right rn hh.le).trans
      (div_le_div_of_nonneg_left np.le hp' sc.hH)
  have rd : r/(2*a)*(1/(center x y*D x y H*H^2)) ≤ n*V₀/(2*a*H₀) := by
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right rn
      (show 0 ≤ 2*(a:ℝ) by positivity)) sc.lower (by positivity) (by positivity)) ?_
    exact le_of_eq (by ring)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right fst dif) nd)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_left dif dp sc.dd) rd) rp.le) jp.le)

end KanePacking.Ramp
end

/- Source module RampZero -/
section
namespace KanePacking
open Real Finset Ramp

/-- Equal quotient differences, with the same fixed lower cutoff for support,
    both endpoints of the quadratic comparison, and the tolerance. -/
theorem Good.ramp_zero {x y H d H₀ W V₀ p q : ℝ} {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (sc : Scale0 x y H d H₀ W V₀)
    (big : ∀ s ∈ S, H < s) (hp : 0 < p) (pq : p ≤ q)
    (low : ∀ s ∈ S, p*H ≤ k s) (cut : ∀ s ∈ S, (k s:ℝ) ≤ q*H)
    {J N : ℕ} (hj : 1 ≤ J) (hn : (N:ℝ)*p ≤ 1) (hne : 1 < ((N:ℝ)+1)*p) :
    (∑ a ∈ indices S k J 0, ((edgeWin S k J 0 a).card:ℝ))/((J:ℝ)*H) ≤
    ramp_0 d H₀ W V₀ p q J N := by
  have h := good.ramp_count unique sc big hp low cut hj
  have support : indices S k J 0 ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨ap,am⟩ := (h a ha).1
    refine mem_Icc.mpr ⟨ap,?_⟩
    by_contra! bad
    have v : (N:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (show N+1 ≤ a from bad)
    exact hne.not_ge ((mul_le_mul_of_nonneg_right v hp.le).trans am)
  have jp : (0:ℝ) < J := by exact_mod_cast (show 0 < J from hj)
  rw [sum_div]
  refine le_trans (b:=∑ a ∈ indices S k J 0, ramp_a d H₀ W V₀ p q J a) ?_ ?_
  · apply sum_le_sum
    intro a ha
    obtain ⟨⟨ap,am⟩,raw⟩ := h a ha
    exact (div_le_div_of_nonneg_right raw (mul_pos jp sc.hh).le).trans
      (sc.term_upper hp pq hj ap am)
  · apply sum_le_sum_of_subset_of_nonneg support
    intro a ha _
    obtain ⟨ap,an⟩ := mem_Icc.mp ha
    have ar : (a:ℝ) ≤ N := by exact_mod_cast an
    exact sc.term_nonneg hp pq ap ((mul_le_mul_of_nonneg_right ar hp.le).trans hn)

end KanePacking
end

/- Source module RampJoin -/
section
namespace KanePacking
open Real Finset Ramp RampCert
variable {x y H d g H₀ W V₀ B L : ℝ} {J N : ℕ} {m v : ℕ → ℝ}
  {S : Finset ℕ} {n k : ℕ → ℕ}

lemma Good.ramp_jump (good : Good x y H S n k)
    (sc : Scale0 x y H d H₀ W V₀) (fit : Fit d g H₀ B L J N m v)
    (cap : D x y H ≤ g) (big : 64 ≤ H/Lam x y H+1/2)
    (lo : ∀ s ∈ S, B*H < s) (hi : ∀ s ∈ S, (s:ℝ) ≤ L*H)
    (j : ℕ) (hj : j ∈ Ico 1 J) :
    (∑ a ∈ indices S k J j, ((edgeWin S k J j a).card:ℝ))/((J:ℝ)*H) ≤
      ramp_j B d g H₀ W V₀ (m j) (v j) (E B (p d H₀ L) H₀ j J) j J := by
  obtain ⟨mp,mv,radial⟩ := fit.radial j hj
  obtain ⟨hj,hjJ⟩ := mem_Ico.mp hj
  have bp : 0 < B := by linarith only [fit.base]
  have pp := mul_pos fit.pp fit.hp
  have ep : 0 ≤ E B (p d H₀ L) H₀ j J := by
    have u : 0 ≤ (J:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hjJ.le)
    unfold E
    positivity
  have hc : topStart J j B (p d H₀ L * H₀) - lowStart j B (p d H₀ L * H₀)+1 ≤
      E B (p d H₀ L) H₀ j J := by
    unfold topStart lowStart slack E
    exact le_of_eq (by ring)
  apply ramp_strip (A:=edgeWin S k J j) hj hjJ fit.base sc.hd sc.dd cap sc.hp sc.hH
    big sc.slope.1 sc.slope.2 mp mv ep hc
  · intro a ha
    obtain ⟨ai,i,u⟩ := mem_filter.mp ha
    have ap : 0 < a := (mem_Icc.mp ai).1
    obtain ⟨e,t,r⟩ := (good.ramp_pair sc fit cap lo hi hj hjJ ap i u).1
    exact ⟨e,radial a ap t r⟩
  · intro a ha
    have ap : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have h := good.ramp_pair sc fit cap lo hi hj hjJ ap
    choose! z r a0 a1 a2 a3 using (fun i u => (h i u).2)
    exact ⟨z,r,fun i u => ⟨a0 i u,a1 i u,a2 i u,a3 i u⟩⟩

end KanePacking
end

/- Source module RampTotal -/
section
namespace KanePacking
open Real Finset Ramp RampCert
variable {x y H d g H₀ W V₀ B L : ℝ} {J N : ℕ} {m v : ℕ → ℝ}
  {S : Finset ℕ} {n k : ℕ → ℕ}

lemma Good.ramp_total (good : Good x y H S n k)
    (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (sc : Scale0 x y H d H₀ W V₀) (fit : Fit d g H₀ B L J N m v)
    (cap : D x y H ≤ g) (big : 64 ≤ H/Lam x y H+1/2)
    (lo : ∀ s ∈ S, B*H < s) (hi : ∀ s ∈ S, (s:ℝ) ≤ L*H) :
    (S.card:ℝ)/H ≤ RampCert.charge d g H₀ W V₀ B L J N m v := by
  have h := sc.hh
  have bp : 0 < B := by linarith only [fit.base]
  have lp := bp.trans fit.top
  have jd : 1 ≤ J := le_trans (by decide) fit.jd
  have jp : (0:ℝ) < J := by exact_mod_cast (show 0 < J from jd)
  have large : ∀ s ∈ S, 2*H < s := fun s hs =>
    lt_trans (mul_lt_mul_of_pos_right (by linarith only [fit.base]) h) (lo s hs)
  have lower : ∀ s ∈ S, p d H₀ L*H ≤ k s := by
    intro s hs
    have ct : (s:ℝ) ≤ 2*(L/2)*H := by rw [show 2*(L/2) = L by ring]; exact hi s hs
    exact (sc.bottom lp).trans (good.floor_cut hs (by positivity) h ct)
  have upper : ∀ s ∈ S, (k s:ℝ) ≤ q g H₀ B*H := fun s hs =>
    (good.cut hs bp h (lo s hs).le).trans (sc.ceiling bp cap)
  have zero := good.ramp_zero unique sc
    (fun s hs => by linarith only [large s hs,h]) fit.pp fit.pq lower upper jd fit.lower fit.upper
  have jump := good.ramp_jump sc fit cap big lo hi
  have total := good.total_windows large h jd
    (mul_le_mul_of_nonneg_right fit.pq h.le) lower upper zero jump
  have first : (q g H₀ B*H-p d H₀ L*H+J)/(J*H) ≤
      (q g H₀ B-p d H₀ L)/J + 1/H₀ := by
    calc
      _ = (q g H₀ B-p d H₀ L)/J + 1/H := by field_simp
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one sc.hp sc.hH)
  exact total.trans (add_le_add (add_le_add first le_rfl) le_rfl)

end KanePacking
end

/- Source module RampSplit -/
section
namespace KanePacking
open Real Finset Ramp RampCert
variable {x y H d g H₀ W V₀ B L : ℝ} {J N : ℕ} {m v : ℕ → ℝ}

lemma Good.ramp_log {S : Finset ℕ} {n k : ℕ → ℕ}
    (good : Good x y H S n k) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ))
    (sc : Scale0 x y H d H₀ W V₀) (fit : Fit d g H₀ B L J N m v)
    (cap : D x y H ≤ g) (big : 64 ≤ H/Lam x y H+1/2) (one : 1 ≤ H)
    (lo : ∀ s ∈ S, B*H < s) (hi : ∀ s ∈ S, (s:ℝ) ≤ L*H) :
    (∑ s ∈ S, log (s:ℝ))/H ≤ (log H+log L)*RampCert.charge d g H₀ W V₀ B L J N m v := by
  have bp : 0 < B := by linarith only [fit.base]
  have lp := bp.trans fit.top
  have h := sc.hh
  have ln : 0 ≤ log (L*H) := log_nonneg
    (le_trans one (le_mul_of_one_le_left h.le (by linarith only [fit.base,fit.top])))
  rw [add_comm (log H) (log L),← log_mul lp.ne' h.ne']
  calc
    _ ≤ (∑ _s ∈ S, log (L*H))/H := by
      apply div_le_div_of_nonneg_right _ h.le
      exact sum_le_sum (fun s hs => log_le_log ((mul_pos bp h).trans (lo s hs)) (hi s hs))
    _ = log (L*H)*((S.card:ℝ)/H) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (good.ramp_total unique sc fit cap big lo hi) ln

theorem PackLimit.ramp {u : ℝ}
    (sc : Scale0 x y H d H₀ W V₀) (fit : Fit d g H₀ B L J N m v)
    (cap : D x y H ≤ g) (big : 64 ≤ H/Lam x y H+1/2) (one : 1 ≤ H)
    (rest : PackLimit x y H L u) :
    PackLimit x y H B ((log H+log L)*RampCert.charge d g H₀ W V₀ B L J N m v + u) := by
  classical
  intro S n k good unique cut
  let p : ℕ → Prop := fun s => (s:ℝ) ≤ L*H
  let T := S.filter p
  let U := S.filter (fun s => ¬ p s)
  have sub : ∀ A ⊆ S, Good x y H A n k := fun _ h =>
    ⟨fun s hs => good.odd s (h hs),fun s hs => good.pos s (h hs),
      fun s hs => good.left s (h hs),fun s hs => good.right s (h hs)⟩
  have ti : T ⊆ S := filter_subset _ _
  have ui : U ⊆ S := filter_subset _ _
  have a := (sub T ti).ramp_log (unique.mono (fun _ hi => ti hi))
    sc fit cap big one (fun s hs => cut s (ti hs)) (fun _ hs => (mem_filter.mp hs).2)
  have b := rest (sub U ui) (unique.mono (fun _ hi => ui hi))
    (fun _ hs => lt_of_not_ge (mem_filter.mp hs).2)
  rw [← sum_filter_add_sum_filter_not S p,add_div]
  exact add_le_add a b


end KanePacking
end

/- Source module RampPrice -/
section
namespace KanePacking
open Real Finset

variable {x y H d g H₀ W V₀ B L : ℝ} {J N : ℕ} {m v : ℕ → ℝ}

lemma RampCert.charge_nonneg
    (sc : Ramp.Scale0 x y H d H₀ W V₀) (fit : RampCert.Fit d g H₀ B L J N m v)
    (cap : D x y H ≤ g) (big : 64 ≤ H/Lam x y H+1/2) :
    0 ≤ RampCert.charge d g H₀ W V₀ B L J N m v := by
  have empty : Good x y H ∅ (fun _ => 0) (fun _ => 0) := ⟨by simp,by simp,by simp,by simp⟩
  simpa only [card_empty,Nat.cast_zero,zero_div] using
    empty.ramp_total (by simp) sc fit cap big (by simp) (by simp)

theorem PackLimit.ramp_price {t X Z u : ℝ}
    (sc : Ramp.Scale0 x y H d H₀ W V₀) (fit : RampCert.Fit d g H₀ B L J N m v)
    (cap : D x y H ≤ g) (big : 64 ≤ H/Lam x y H+1/2) (one : 1 ≤ H)
    (ht0 : 0 < t) (ht : t ≤ log H) (hl : log L ≤ X)
    (cost : RampCert.charge d g H₀ W V₀ B L J N m v ≤ Z)
    (rest : PackLimit x y H L (log H/t*u)) :
    PackLimit x y H B (log H/t*((t+X)*Z+u)) := by
  have pc := RampCert.charge_nonneg sc fit cap big
  have xp : 0 ≤ X := (log_nonneg (by linarith only [fit.base,fit.top])).trans hl
  have qt : 1 ≤ log H/t := (one_le_div ht0).mpr ht
  have lc : 0 ≤ log H/t*(t+X) := mul_nonneg (zero_le_one.trans qt) (by positivity)
  have cap' : log H + log L ≤ log H/t*(t+X) := by
    rw [mul_add,div_mul_cancel₀ _ ht0.ne']
    exact add_le_add le_rfl (hl.trans (le_mul_of_one_le_left xp qt))
  intro S n k good unique cut
  refine (PackLimit.ramp sc fit cap big one rest good unique cut).trans ?_
  rw [mul_add (log H/t),← mul_assoc]
  exact add_le_add (mul_le_mul cap' cost pc lc) le_rfl

end KanePacking
end

/- Source module RampCertChain -/
section
namespace KanePacking.RampCert
open Real

variable {x y H : ℝ} {d g h W V B S t T G : ℚ}

lemma log_top {x : ℚ} {code : ℕ} (xp : 0 < (x:ℝ))
    (ck : lnHi x code ≤ top x code) : log x ≤ (top x code:ℝ) :=
  (ln_sound xp code).2.trans (by exact_mod_cast ck)

lemma final_sound (law : Rules x y H) (z : Region x y H d g h W V t T G)
    {code : ℕ} (ok : finalOK d g h W V B S code = true) :
    PackLimit x y H B (log H/(t:ℝ)*(finalQ d g h W V B S t T G code:ℝ)) := by
  simp only [finalOK,decide_eq_true_eq] at ok
  obtain ⟨b,logb,split,sp,sl,off⟩ := ok
  have bp : 4 ≤ (B:ℝ) := by exact_mod_cast b
  have hi := log_top (by linarith only [bp] : 0 < (B:ℝ)) logb
  let r := if S=0 then d else S
  have sp' : 0 < slope (ratio d h) (infl V h) W (r:ℝ) := by
    rw [← ratio_cast,← infl_cast,← slope_cast]
    exact_mod_cast sp
  have sl' : slope (ratio d h) (infl V h) W (r:ℝ) < 1 := by
    rw [← ratio_cast,← infl_cast,← slope_cast]
    exact_mod_cast sl
  have of' : loss (ratio d h) B*offset (ratio d h) (infl V h) W (r:ℝ) < 1 := by
    rw [← ratio_cast,← infl_cast,← loss_cast,← offset_cast]
    exact_mod_cast off
  have hL : (t:ℝ)+log B ≤ (↑(t+top B code):ℝ) := by
    rw [Rat.cast_add];exact add_le_add le_rfl hi
  intro A n k good uniq base
  by_cases hs : S=0
  · simp only [r,if_pos hs] at sp' sl' of'
    rw [if_pos hs] at split
    simp only [finalQ,if_pos hs,tail0_cast,ratio_cast,infl_cast]
    exact law.single z bp hL (by exact_mod_cast split) sp' sl' of' good uniq base
  · simp only [r,if_neg hs] at sp' sl' of'
    rw [if_neg hs] at split
    simp only [finalQ,if_neg hs,tailS_cast,ratio_cast,infl_cast]
    exact law.split (S:=S) z bp hL (by exact_mod_cast split) sp' sl' of' good uniq base

theorem chain_sound (law : Rules x y H) (z : Region x y H d g h W V t T G)
    {code : ℕ} {xs : List Jump} (ok : chainOK d g h W V S code B xs = true) :
    PackLimit x y H B (log H/(t:ℝ)*(chainQ d g h W V S t T G code B xs:ℝ)) := by
  induction xs generalizing B with
  | nil =>
    rw [chainOK] at ok
    rw [chainQ]
    intro A n k good uniq cut
    exact final_sound (S:=S) law z ok good uniq cut
  | cons a rest ih =>
    rw [chainOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨fit,hi⟩,more⟩ := ok
    have r := strip_fit fit
    have s := strip_sound z.sc.wp V fit
    have hl := log_top (by linarith only [r.base,r.top] : 0 < (a.stop:ℝ)) hi
    have hb : 64 ≤ H/Lam x y H+1/2 :=
      ((le_div_iff₀ z.sc.lp).mpr z.width).trans (le_add_of_nonneg_right (by norm_num))
    have one : 1 ≤ H := by linarith only [z.high,z.sc.hH]
    have pt : 0 < (t:ℝ) := by linarith only [z.base]
    rw [chainQ,Rat.cast_add,Rat.cast_mul,Rat.cast_add]
    intro A n k good uniq cut
    exact PackLimit.ramp_price z.sc r z.cap hb one pt z.lower hl s (ih more) good uniq cut

end KanePacking.RampCert
end

/- Source module RampCertCoord -/
section
namespace KanePacking.RampCert
open Real

variable {x y H X : ℝ} {d g V l G : ℚ}

lemma distance (z : Mid.Zone x y H X) (vl : Lam x y H/Mid.sigma H ≤ V)
    (dl : (d:ℝ) ≤ D x y H) (vp : 0 < (V:ℝ)) :
    Lam x y H/H ≤ (V:ℝ)/smallH ∧
    0 < (ordinate d V:ℝ) ∧ (ordinate d V:ℝ) ≤ ratioY x H := by
  have hp : 0 < H := by linarith only [z.base]
  have yp : 0 < ratioY x H := by linarith only [z.floorY]
  have hs := zero_lt_one.trans_le z.sig
  have a := (div_le_iff₀ hs).mp vl
  have vl' : Lam x y H/H ≤ (V:ℝ)/smallH := by
    norm_num [smallH]
    apply (div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 65536)).mpr
    linarith only [a,mul_le_mul_of_nonneg_left z.adjust vp.le]
  have px : 0 < (smallH:ℝ) := by norm_num [smallH]
  have yy : (d:ℝ)*smallH ≤ ratioY x H*V := by
    have b := (div_le_div_iff₀ hp px).mp vl'
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_left b yp.le,congrArg (fun a => a*(smallH:ℝ)) z.identity,
      mul_le_mul_of_nonneg_right dl (mul_pos hp px).le]
  refine ⟨vl',?_⟩
  unfold ordinate
  rw [Rat.cast_max,Rat.cast_div,Rat.cast_mul]
  refine ⟨lt_of_lt_of_le ?_ (le_max_left _ _),max_le ?_ ((div_le_iff₀ vp).mpr yy)⟩
  · norm_num
  · norm_num
    linarith only [z.floorY]

lemma coordinate (z : Mid.Zone x y H X) (ll : (l:ℝ) ≤ Lam x y H/Mid.sigma H)
    (dp : 0 < (d:ℝ)) (dl : (d:ℝ) ≤ D x y H)
    {r : ℚ} (r0 : (r:ℝ)-t0 ≤ X-log H) :
    (speed l d r:ℝ) ≤ Lam x y H := by
  have lp : 0 < Lam x y H := by linarith only [z.strong]
  have th : (t0:ℝ) ≤ log H := by norm_num [t0]; linarith only [z.logH]
  have reach : max ((t0:ℝ)+r) 28 ≤ log H+X :=
    max_le (by linarith only [r0,th]) z.highX
  have av : 0 ≤ log H+X := by linarith only [z.highX]
  have m := mul_le_mul_of_nonneg_left reach dp.le
  have k := mul_le_mul_of_nonneg_right dl av
  unfold speed
  rw [Rat.cast_max,Rat.cast_max,Rat.cast_mul,Rat.cast_max,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  refine max_le (ll.trans (div_le_self lp.le z.sig)) (max_le ?_ ?_)
  · norm_num
    linarith only [reach,z.lower]
  · norm_num
    linarith only [m,k,z.linked]

lemma lower_X (z : Mid.Zone x y H X) (yp : 0 < (ordinate d V:ℝ))
    (yy : (ordinate d V:ℝ) ≤ ratioY x H)
    {i : ℕ} (ok : bottom (ordinate d V) i ≤ lnLo (ordinate d V) i) :
    (cutX d V i:ℝ)-t0 ≤ X-log H := by
  have l : (bottom (ordinate d V) i:ℝ) ≤ log (ratioY x H) :=
    (le_trans (by exact_mod_cast ok) (ln_sound yp i).1).trans (Real.log_le_log yp yy)
  unfold cutX
  norm_num
  linarith only [l,z.ybound]

lemma impossible (z : Mid.Zone x y H X) {W : ℚ}
    (vh : Lam x y H/Mid.sigma H ≤ V) (dg : D x y H ≤ (g:ℝ))
    (vp : 0 < (V:ℝ)) (wl : (W:ℝ) ≤ Lam x y H)
    (bad : 1.18*V < W ∨ g*largeH < 35.4*W) : False := by
  have a := (div_le_iff₀ (zero_lt_one.trans_le z.sig)).mp vh
  rcases bad with b|b
  · have t := (Rat.cast_lt (K:=ℝ)).mpr b
    norm_num at t
    linarith only [t,a,wl,mul_le_mul_of_nonneg_left z.sig1 vp.le]
  · have t := (Rat.cast_lt (K:=ℝ)).mpr b
    norm_num [largeH] at t
    have hp : 0 < H := by linarith only [z.base]
    have gp : 0 < (g:ℝ) := (lt_trans (by norm_num) z.dp).trans_le dg
    have lp : 0 < Lam x y H := by linarith only [z.strong]
    linarith only [t,mul_le_mul dg z.cap hp.le gp.le,z.identity,wl,
      mul_le_mul_of_nonneg_right z.floorY.le lp.le]

lemma cost_log {i : ℕ} (good : lnHi (xg g) i ≤ top (xg g) i)
    (pos : 0 ≤ top (xg g) i) (gp : 0 < (g:ℝ)) :
    2*(t0:ℝ) ≤ (budget g i:ℝ) ∧
    2*(t0:ℝ)+log ((g:ℝ)+1/smallH) ≤ (budget g i:ℝ) := by
  have hp : 0 < (smallH:ℝ) := by norm_num [smallH]
  have hp' : 0 < (g:ℝ)+1/smallH := by positivity
  have bd : (g:ℝ)+1/smallH ≤ (xg g:ℝ) := by
    unfold xg
    push_cast
    exact le_max_right _ _
  have y := Real.log_le_log hp' bd
  have l := (ln_sound (hp'.trans_le bd) i).2
  have pc : (0:ℝ) ≤ top (xg g) i := by exact_mod_cast pos
  have b := (Rat.cast_le (K:=ℝ)).mpr good
  unfold budget
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  exact ⟨le_add_of_nonneg_right pc,add_le_add le_rfl (y.trans (l.trans b))⟩

end KanePacking.RampCert
end

/- Source module RampCertCell -/
section
namespace KanePacking.RampCert
open Real Finset

variable {x y H X : ℝ} {d g l G W V r Y : ℚ}

private lemma scale_budget {t A b z X L : ℝ}
    (tp : 0 < t) (tl : t ≤ L) (cheap : A+z < b)
    (cap : b-t ≤ A) (lb : b-t ≤ X-L) :
    A+L/t*z < X := by
  have p := tp.trans_le tl
  have e : 1 ≤ L/t := (one_le_div tp).mpr tl
  have f := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ A-(b-t) by linarith only [cap])
  linarith only [f,lb,div_mul_cancel₀ L tp.ne',mul_lt_mul_of_pos_left cheap (div_pos p tp)]

lemma plan_sound (law : Rules x y H) (req : Rows.Required x y H X)
    (z : Region x y H d g smallH W V t0 t1 G) (yp : 0 < (Y:ℝ))
    (yy : (Y:ℝ) ≤ ratioY x H) (rl : (r:ℝ)-t0 ≤ X-log H)
    {a : Plan} (ok : planOK d g Y W V G r a = true) : False := by
  simp only [planOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨base,cap⟩,valid⟩,cheap⟩ := ok
  have bp : 4 ≤ (a.B:ℝ) := by exact_mod_cast base
  obtain ⟨S,n,k,good,inj,hs,cost⟩ := req a.B bp
  have upper := chain_sound law z valid good inj hs
  have err := law.err z yp yy
  have load_cast : (loadQ Y V G:ℝ) = ((V:ℝ)/smallH+0.501/Y)*G := by
    unfold loadQ
    norm_num
  let total := loadQ Y V G+chainQ d g smallH W V a.S t0 t1 G a.last a.B a.strips
  have price : (initialQ a.B:ℝ)+(total:ℝ) < (r:ℝ) := by
    have u : initialQ a.B+total < r := by unfold total; rwa [← add_assoc]
    exact_mod_cast u
  have c : (r:ℝ)-t0 ≤ (initialQ a.B:ℝ) := by exact_mod_cast cap
  have pos : 0 < (t0:ℝ) := by norm_num [t0]
  have limit := scale_budget pos z.lower price c rl
  unfold total at limit
  rw [Rat.cast_add,load_cast,mul_add] at limit
  have fi : (initialQ a.B:ℝ) = 1.108*(a.B:ℝ)-1+0.001 := by unfold initialQ; norm_num
  rw [fi] at limit
  linarith only [limit,cost,err,upper]

structure Slice (x y H d g G : ℝ) : Prop where
  dp : 0 < d
  dl : d ≤ D x y H
  dg : D x y H ≤ g
  far : 1 < d*smallH
  head : 2*(t0:ℝ) ≤ G
  grow : 2*(t0:ℝ)+log (g+1/smallH) ≤ G

lemma cell_sound (z : Mid.Zone x y H X) (law : Rules x y H) (req : Rows.Required x y H X)
    (s : Slice x y H d g G) (lo : (l:ℝ) ≤ Lam x y H/Mid.sigma H)
    {a : Cell} (hi : Lam x y H/Mid.sigma H ≤ (a.cap:ℝ))
    (ok : cellOK d g G l a = true) : False := by
  simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ve,we,ck⟩,check⟩ := ok
  let V : ℚ := a.cap
  let Y := ordinate d V
  let r := cutX d V a.code
  let W := speed l d r
  have hi' : Lam x y H/Mid.sigma H ≤ (V:ℝ) := by unfold V;exact_mod_cast hi
  have vp : 0 < (V:ℝ) := by unfold V;exact_mod_cast ve
  have wp : 0 < (W:ℝ) := by exact_mod_cast we
  obtain ⟨vl,yp,yy⟩ := distance z hi' s.dl vp
  have rl := lower_X z yp yy ck
  have wl := coordinate z lo s.dp s.dl rl
  have hp : 0 < (smallH:ℝ) := by norm_num [smallH]
  have le : (smallH:ℝ) ≤ H := by norm_num [smallH]; exact z.base
  have sx : Ramp.Scale0 x y H d smallH W V :=
    ⟨by linarith only [z.base,z.high],hp,le,s.dp,s.far,s.dl,wp,wl,vl⟩
  have region : Region x y H d g smallH W V t0 t1 G :=
    ⟨sx,by norm_num [smallH],s.dg,z.gap.le,z.width.le,by norm_num [t0],
     by norm_num [t0]; linarith only [z.logH],
     by norm_num [t1]; linarith only [z.logCap],s.head,s.grow⟩
  cases eq : a.act with
  | none =>
    simp only [eq,decide_eq_true_eq] at check
    exact impossible z hi' s.dg vp wl check
  | some b =>
    simp only [eq] at check
    exact plan_sound law req region yp yy rl check

end KanePacking.RampCert
end

/- Source module RampCertData -/
section
namespace KanePacking.RampCert

def list00 : List Block := [
  ⟨35,0,[⟨65,510,some ⟨24,55,241,[]⟩⟩,⟨120,510,some ⟨24,50,241,[]⟩⟩,⟨870,510,some ⟨24,40,241,[]⟩⟩]⟩,
  ⟨55,0,[⟨65,510,some ⟨24,55,241,[]⟩⟩,⟨120,510,some ⟨24,55,241,[]⟩⟩,⟨870,510,some ⟨24,40,241,[]⟩⟩]⟩,
  ⟨85,0,[⟨65,555,some ⟨24,60,241,[]⟩⟩,⟨120,510,some ⟨24,55,241,[]⟩⟩,⟨870,510,some ⟨24,40,241,[]⟩⟩]⟩,
  ⟨175,0,[⟨58,641,some ⟨24,65,241,[]⟩⟩,⟨85,602,some ⟨24,60,241,[]⟩⟩,⟨184,510,some ⟨24,55,241,[]⟩⟩,⟨870,510,some ⟨24,40,241,[]⟩⟩]⟩,
  ⟨300,0,[⟨85,705,some ⟨28,70,256,[]⟩⟩,⟨184,567,some ⟨28,60,256,[]⟩⟩,⟨400,510,some ⟨24,45,241,[]⟩⟩,⟨870,510,some ⟨24,40,241,[]⟩⟩]⟩,
  ⟨450,0,[⟨85,759,some ⟨28,75,256,[]⟩⟩,⟨184,652,some ⟨28,65,256,[]⟩⟩,⟨400,543,some ⟨28,55,256,[]⟩⟩,⟨590,510,some ⟨28,45,256,[]⟩⟩,⟨870,510,some ⟨20,0,222,[]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert00 : coverOK 450 3 list00 = true := by
  decide +kernel

def list01 : List Block := [
  ⟨550,0,[⟨85,831,some ⟨28,75,256,[]⟩⟩,⟨184,723,some ⟨28,70,256,[]⟩⟩,⟨400,614,some ⟨28,55,256,[]⟩⟩,⟨870,510,some ⟨20,0,222,[]⟩⟩]⟩,
  ⟨650,0,[⟨85,851,some ⟨28,75,256,[]⟩⟩,⟨125,812,some ⟨28,70,256,[]⟩⟩,⟨184,743,some ⟨28,65,256,[]⟩⟩,⟨271,704,some ⟨28,60,256,[]⟩⟩,⟨400,634,some ⟨24,0,241,[]⟩⟩,⟨870,526,some ⟨20,0,222,[]⟩⟩]⟩,
  ⟨750,0,[⟨85,868,some ⟨32,80,300,[]⟩⟩,⟨125,829,some ⟨32,75,300,[]⟩⟩,⟨184,760,some ⟨28,70,256,[]⟩⟩,⟨271,721,some ⟨28,65,256,[]⟩⟩,⟨400,651,some ⟨24,0,241,[]⟩⟩,⟨870,543,some ⟨20,0,222,[]⟩⟩]⟩,
  ⟨850,0,[⟨85,912,some ⟨32,80,300,[]⟩⟩,⟨103,863,some ⟨32,80,300,[]⟩⟩,⟨125,843,some ⟨32,75,300,[]⟩⟩,⟨152,823,some ⟨32,70,300,[]⟩⟩,⟨184,804,some ⟨32,70,300,[]⟩⟩,⟨400,666,some ⟨24,0,241,[]⟩⟩,⟨870,557,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨925,0,[⟨85,925,some ⟨32,80,300,[]⟩⟩,⟨103,906,some ⟨32,80,300,[]⟩⟩,⟨113,866,some ⟨32,75,300,[]⟩⟩,⟨125,856,some ⟨32,75,300,[]⟩⟩,⟨138,846,some ⟨32,75,300,[]⟩⟩,⟨152,836,some ⟨28,0,256,[]⟩⟩,⟨184,817,some ⟨28,0,256,[]⟩⟩,⟨400,708,some ⟨24,0,241,[]⟩⟩,⟨870,600,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨975,0,[⟨85,933,some ⟨32,75,300,[]⟩⟩,⟨103,914,some ⟨32,80,300,[]⟩⟩,⟨105,912,some ⟨32,80,300,[]⟩⟩,⟨106,911,some ⟨32,80,300,[]⟩⟩,⟨107,910,some ⟨32,75,300,[]⟩⟩,⟨108,909,some ⟨32,75,300,[]⟩⟩,⟨109,908,some ⟨32,75,300,[]⟩⟩,⟨110,907,some ⟨32,75,300,[]⟩⟩,⟨111,906,some ⟨32,75,300,[]⟩⟩,⟨113,905,some ⟨32,75,300,[]⟩⟩,⟨114,904,some ⟨32,75,300,[]⟩⟩,⟨116,902,some ⟨32,75,300,[]⟩⟩,⟨117,901,some ⟨32,75,300,[]⟩⟩,⟨119,869,some ⟨32,75,300,[]⟩⟩,⟨125,864,some ⟨26,0,249,[]⟩⟩,⟨152,845,some ⟨26,0,249,[]⟩⟩,⟨184,825,some ⟨28,0,256,[]⟩⟩,⟨870,609,some ⟨24,0,241,[]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert01 : coverOK 975 450 list01 = true := by
  decide +kernel

def list02 : List Block := [
  ⟨1000,0,[⟨85,939,none⟩,⟨103,919,some ⟨32,75,300,[]⟩⟩,⟨113,910,some ⟨27,0,253,[]⟩⟩,⟨119,905,some ⟨27,0,253,[]⟩⟩,⟨125,869,some ⟨28,0,256,[]⟩⟩,⟨184,831,some ⟨28,0,256,[]⟩⟩,⟨870,614,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨1025,2,[⟨85,941,none⟩,⟨125,902,some ⟨28,0,256,[]⟩⟩,⟨184,833,some ⟨28,0,256,[]⟩⟩,⟨870,616,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨1150,14,[⟨85,944,none⟩,⟨125,905,some ⟨28,0,256,[]⟩⟩,⟨184,836,some ⟨28,0,256,[]⟩⟩,⟨870,619,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨1300,26,[⟨184,847,some ⟨28,0,256,[]⟩⟩,⟨870,630,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨1500,41,[⟨184,860,some ⟨28,0,256,[]⟩⟩,⟨870,643,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨1750,56,[⟨184,904,some ⟨28,0,256,[]⟩⟩,⟨870,657,some ⟨24,0,241,[]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert02 : coverOK 1750 975 list02 = true := by
  decide +kernel

def list03 : List Block := [
  ⟨2000,100,[⟨870,703,some ⟨28,0,256,[]⟩⟩]⟩,
  ⟨2300,114,[⟨870,716,some ⟨28,0,256,[]⟩⟩]⟩,
  ⟨2600,126,[⟨870,730,some ⟨28,0,256,[]⟩⟩]⟩,
  ⟨2850,136,[⟨870,743,some ⟨28,0,256,[]⟩⟩]⟩,
  ⟨3050,142,[⟨870,752,some ⟨28,0,256,[]⟩⟩]⟩,
  ⟨3250,149,[⟨870,759,some ⟨25,0,356,[⟨56,3,356⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert03 : coverOK 3250 1750 list03 = true := by
  decide +kernel

def list04 : List Block := [
  ⟨3450,155,[⟨870,765,some ⟨28,0,363,[⟨60,3,363⟩]⟩⟩]⟩,
  ⟨3650,160,[⟨870,802,some ⟨26,0,400,[⟨64,3,400⟩]⟩⟩]⟩,
  ⟨3850,166,[⟨870,807,some ⟨27,0,412,[⟨72,3,412⟩]⟩⟩]⟩,
  ⟨4000,200,[⟨870,813,some ⟨27,0,412,[⟨72,3,412⟩]⟩⟩]⟩,
  ⟨4200,205,[⟨184,1033,none⟩,⟨400,925,some ⟨28,0,466,[⟨60,3,363⟩,⟨124,2,466⟩]⟩⟩,⟨590,855,some ⟨28,0,466,[⟨60,3,363⟩,⟨124,2,466⟩]⟩⟩,⟨870,816,some ⟨25,0,466,[⟨60,4,363⟩,⟨124,2,466⟩]⟩⟩]⟩,
  ⟨4400,210,[⟨184,1038,none⟩,⟨400,930,some ⟨29,0,466,[⟨60,4,363⟩,⟨124,2,466⟩]⟩⟩,⟨590,860,some ⟨26,0,466,[⟨60,4,363⟩,⟨124,2,466⟩]⟩⟩,⟨870,821,some ⟨25,0,466,[⟨60,4,363⟩,⟨124,2,466⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert04 : coverOK 4400 3250 list04 = true := by
  decide +kernel

def list05 : List Block := [
  ⟨4600,214,[⟨184,1043,none⟩,⟨400,934,some ⟨29,0,509,[⟨64,4,400⟩,⟨140,2,509⟩]⟩⟩,⟨590,865,some ⟨26,0,509,[⟨64,4,400⟩,⟨140,2,509⟩]⟩⟩,⟨870,826,some ⟨26,0,509,[⟨64,4,400⟩,⟨140,2,509⟩]⟩⟩]⟩,
  ⟨4700,216,[⟨870,830,some ⟨26,0,509,[⟨68,4,406⟩,⟨140,2,509⟩]⟩⟩]⟩,
  ⟨4800,218,[⟨870,833,some ⟨26,0,509,[⟨64,4,400⟩,⟨140,2,509⟩]⟩⟩]⟩,
  ⟨4900,220,[⟨870,835,some ⟨27,0,509,[⟨68,4,406⟩,⟨140,2,509⟩]⟩⟩]⟩,
  ⟨5000,222,[⟨870,837,some ⟨27,0,517,[⟨68,4,406⟩,⟨152,2,517⟩]⟩⟩]⟩,
  ⟨5100,224,[⟨870,839,some ⟨27,0,520,[⟨72,4,412⟩,⟨156,2,520⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert05 : coverOK 5100 4400 list05 = true := by
  decide +kernel

def list06 : List Block := [
  ⟨5200,226,[⟨870,841,some ⟨27,0,525,[⟨47,5,339⟩,⟨98,3,443⟩,⟨164,2,525⟩]⟩⟩]⟩,
  ⟨5300,228,[⟨870,843,some ⟨27,0,525,[⟨72,4,412⟩,⟨164,2,525⟩]⟩⟩]⟩,
  ⟨5350,229,[⟨870,845,some ⟨28,0,539,[⟨54,5,353⟩,⟨108,3,453⟩,⟨188,2,539⟩]⟩⟩]⟩,
  ⟨5400,230,[⟨870,846,some ⟨28,0,539,[⟨54,5,353⟩,⟨98,3,443⟩,⟨188,2,539⟩]⟩⟩]⟩,
  ⟨5500,232,[⟨870,847,some ⟨28,0,539,[⟨56,5,356⟩,⟨100,3,445⟩,⟨188,2,539⟩]⟩⟩]⟩,
  ⟨5600,234,[⟨870,848,some ⟨28,0,539,[⟨58,5,360⟩,⟨102,3,447⟩,⟨188,2,539⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert06 : coverOK 5600 5100 list06 = true := by
  decide +kernel

def list07 : List Block := [
  ⟨5700,236,[⟨870,850,some ⟨28,0,539,[⟨60,5,363⟩,⟨108,3,453⟩,⟨188,2,539⟩]⟩⟩]⟩,
  ⟨5800,237,[⟨870,852,some ⟨28,0,553,[⟨56,5,356⟩,⟨108,3,453⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨5850,238,[⟨870,854,some ⟨26,0,553,[⟨64,5,400⟩,⟨112,3,456⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨5900,239,[⟨870,855,some ⟨26,0,553,[⟨54,5,353⟩,⟨108,3,453⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨5950,240,[⟨870,855,some ⟨26,0,553,[⟨56,5,356⟩,⟨112,3,456⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨6000,241,[⟨870,856,some ⟨29,0,553,[⟨60,5,363⟩,⟨112,3,456⟩,⟨216,2,553⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert07 : coverOK 6000 5600 list07 = true := by
  decide +kernel

def list08 : List Block := [
  ⟨6050,242,[⟨870,857,some ⟨29,0,553,[⟨60,5,363⟩,⟨112,3,456⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨6100,242,[⟨870,858,some ⟨29,0,553,[⟨64,5,400⟩,⟨124,3,466⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨6150,243,[⟨870,859,some ⟨29,0,553,[⟨64,5,400⟩,⟨124,3,466⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨6200,244,[⟨870,860,some ⟨29,0,553,[⟨64,5,400⟩,⟨124,3,466⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨6250,245,[⟨870,860,some ⟨29,0,553,[⟨68,5,406⟩,⟨120,3,463⟩,⟨216,2,553⟩]⟩⟩]⟩,
  ⟨6300,246,[⟨870,861,some ⟨29,0,563,[⟨68,5,406⟩,⟨124,3,466⟩,⟨240,2,563⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert08 : coverOK 6300 6000 list08 = true := by
  decide +kernel

def list09 : List Block := [
  ⟨6325,246,[⟨870,862,some ⟨29,0,563,[⟨68,5,406⟩,⟨124,3,466⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6350,246,[⟨870,862,some ⟨27,0,563,[⟨60,6,363⟩,⟨120,3,463⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6400,247,[⟨870,863,some ⟨27,0,563,[⟨58,6,360⟩,⟨124,3,466⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6450,248,[⟨870,864,some ⟨27,0,563,[⟨56,6,356⟩,⟨112,4,456⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6475,248,[⟨870,864,some ⟨26,0,563,[⟨52,6,349⟩,⟨92,4,436⟩,⟨140,3,509⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6500,249,[⟨870,865,some ⟨26,0,563,[⟨50,6,345⟩,⟨80,4,422⟩,⟨140,3,509⟩,⟨240,2,563⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert09 : coverOK 6500 6300 list09 = true := by
  decide +kernel

def list10 : List Block := [
  ⟨6550,250,[⟨870,865,some ⟨26,0,563,[⟨50,6,345⟩,⟨80,4,422⟩,⟨140,3,509⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6600,250,[⟨870,866,some ⟨26,0,563,[⟨48,6,341⟩,⟨84,4,427⟩,⟨140,3,509⟩,⟨240,2,563⟩]⟩⟩]⟩,
  ⟨6625,251,[⟨870,867,some ⟨27,0,566,[⟨46,7,336⟩,⟨84,4,427⟩,⟨144,3,512⟩,⟨248,2,566⟩]⟩⟩]⟩,
  ⟨6650,251,[⟨870,867,some ⟨27,0,600,[⟨46,7,336⟩,⟨88,4,432⟩,⟨148,3,515⟩,⟨256,2,600⟩]⟩⟩]⟩,
  ⟨6675,251,[⟨870,867,some ⟨27,0,600,[⟨55,6,354⟩,⟨86,4,430⟩,⟨144,3,512⟩,⟨256,2,600⟩]⟩⟩]⟩,
  ⟨6687,252,[⟨870,868,some ⟨27,0,603,[⟨56,6,356⟩,⟨98,4,443⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert10 : coverOK 6687 6500 list10 = true := by
  decide +kernel

def list11 : List Block := [
  ⟨6700,252,[⟨870,868,some ⟨27,0,603,[⟨54,6,353⟩,⟨92,4,436⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6725,252,[⟨870,868,some ⟨27,0,603,[⟨55,6,354⟩,⟨96,4,441⟩,⟨148,3,515⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6750,253,[⟨870,869,some ⟨27,0,603,[⟨51,6,347⟩,⟨86,4,430⟩,⟨144,3,512⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6775,253,[⟨870,869,some ⟨27,0,603,[⟨52,6,349⟩,⟨92,4,436⟩,⟨140,3,509⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6800,253,[⟨870,869,some ⟨27,0,603,[⟨56,6,356⟩,⟨100,4,445⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6825,254,[⟨870,900,some ⟨27,0,603,[⟨56,6,356⟩,⟨98,4,443⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert11 : coverOK 6825 6687 list11 = true := by
  decide +kernel

def list12 : List Block := [
  ⟨6850,254,[⟨870,900,some ⟨27,0,603,[⟨49,6,343⟩,⟨88,4,432⟩,⟨148,3,515⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6875,254,[⟨870,901,some ⟨27,0,603,[⟨49,6,343⟩,⟨92,4,436⟩,⟨144,3,512⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6900,255,[⟨870,901,some ⟨27,0,603,[⟨47,7,339⟩,⟨92,4,436⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6925,255,[⟨870,902,some ⟨27,0,603,[⟨47,7,339⟩,⟨92,4,436⟩,⟨156,3,520⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6950,256,[⟨870,902,some ⟨27,0,603,[⟨56,6,356⟩,⟨100,4,445⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨6975,256,[⟨870,902,some ⟨27,0,603,[⟨56,6,356⟩,⟨100,4,445⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert12 : coverOK 6975 6825 list12 = true := by
  decide +kernel

def list13 : List Block := [
  ⟨7000,256,[⟨870,903,some ⟨27,0,603,[⟨52,6,349⟩,⟨98,4,443⟩,⟨156,3,520⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨7025,257,[⟨870,903,some ⟨27,0,603,[⟨54,6,353⟩,⟨92,4,436⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨7050,257,[⟨870,903,some ⟨27,0,603,[⟨52,7,349⟩,⟨92,4,436⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨7075,257,[⟨870,904,some ⟨27,0,603,[⟨52,7,349⟩,⟨92,4,436⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨7100,258,[⟨870,904,some ⟨27,0,603,[⟨50,7,345⟩,⟨92,4,436⟩,⟨152,3,517⟩,⟨264,2,603⟩]⟩⟩]⟩,
  ⟨7125,258,[⟨870,904,some ⟨27,0,616,[⟨50,7,345⟩,⟨100,4,445⟩,⟨156,3,520⟩,⟨300,2,616⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert13 : coverOK 7125 6975 list13 = true := by
  decide +kernel

def list14 : List Block := [
  ⟨7150,258,[⟨870,905,some ⟨27,0,616,[⟨50,7,345⟩,⟨98,4,443⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7175,259,[⟨870,905,some ⟨27,0,616,[⟨50,7,345⟩,⟨100,4,445⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7200,259,[⟨870,905,some ⟨27,0,616,[⟨48,7,341⟩,⟨84,5,427⟩,⟨156,3,520⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7225,259,[⟨870,906,some ⟨27,0,616,[⟨48,7,341⟩,⟨84,5,427⟩,⟨152,3,517⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7250,260,[⟨870,906,some ⟨27,0,616,[⟨48,7,341⟩,⟨84,5,427⟩,⟨156,3,520⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7300,260,[⟨870,906,some ⟨27,0,612,[⟨55,6,354⟩,⟨100,4,445⟩,⟨160,3,522⟩,⟨288,2,612⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert14 : coverOK 7300 7125 list14 = true := by
  decide +kernel

def list15 : List Block := [
  ⟨7350,261,[⟨870,907,some ⟨27,0,612,[⟨53,7,351⟩,⟨98,4,443⟩,⟨164,3,525⟩,⟨288,2,612⟩]⟩⟩]⟩,
  ⟨7400,262,[⟨870,908,some ⟨27,0,616,[⟨60,6,363⟩,⟨100,4,445⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7450,263,[⟨870,909,some ⟨27,0,616,[⟨60,6,363⟩,⟨108,4,453⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7500,263,[⟨870,909,some ⟨27,0,616,[⟨56,7,356⟩,⟨98,4,443⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7550,264,[⟨870,910,some ⟨27,0,616,[⟨56,7,356⟩,⟨100,4,445⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩,
  ⟨7600,265,[⟨870,911,some ⟨27,0,616,[⟨54,7,353⟩,⟨98,4,443⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert15 : coverOK 7600 7300 list15 = true := by
  decide +kernel

def list16 : List Block := [
  ⟨7610,265,[⟨870,911,some ⟨27,0,616,[⟨54,7,353⟩,⟨98,4,443⟩,⟨164,3,525⟩,⟨300,2,616⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert16 : coverOK 7610 7600 list16 = true := by
  decide +kernel

end KanePacking.RampCert
end

/- Source module RampCertCover -/
section
namespace KanePacking.RampCert

variable {x y H X : ℝ} {d g G l : ℚ}

lemma cells_sound (z : Mid.Zone x y H X) (law : Rules x y H) (req : Rows.Required x y H X)
    (s : Slice x y H d g G) (lo : (l:ℝ) < Lam x y H/Mid.sigma H)
    {xs : List Cell} (ok : cellsOK d g G l xs = true) : False := by
  induction xs generalizing l with
  | nil =>
    rw [cellsOK,decide_eq_true_eq] at ok
    have bad : 870 ≤ (l:ℝ) := by exact_mod_cast ok
    exact (lo.trans z.cell_upper).not_ge bad
  | cons a rest ih =>
    rw [cellsOK,Bool.and_eq_true] at ok
    by_cases cap : Lam x y H/Mid.sigma H ≤ (a.cap:ℝ)
    · exact cell_sound z law req s lo.le cap ok.1
    have u : ((a.cap:ℚ):ℝ) < Lam x y H/Mid.sigma H := by
      push_cast
      exact lt_of_not_ge cap
    exact ih u ok.2

lemma block_sound (z : Mid.Zone x y H X) (law : Rules x y H) (req : Rows.Required x y H X)
    (lo : (d:ℝ) ≤ D x y H)
    {b : Block} (hi : D x y H ≤ ((b.hi:ℚ)/1000:ℚ))
    (ok : blockOK d b = true) : False := by
  simp only [blockOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dp,dg,far,check,pos⟩,more⟩ := ok
  let g : ℚ := (b.hi:ℚ)/1000
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  have h : 1 < (d:ℝ)*smallH := by exact_mod_cast far
  have gp : 0 < (g:ℝ) := p.trans_le (lo.trans hi)
  obtain ⟨head,reach⟩ := cost_log check pos gp
  have s : Slice x y H d g (budget g b.code) := ⟨p,lo,hi,h,head,reach⟩
  exact cells_sound z law req s (l:=(39:ℚ)) (by norm_num; exact z.cell_lower) more

lemma covered (z : Mid.Zone x y H X) (law : Rules x y H) (req : Rows.Required x y H X)
    {a b : ℕ} {xs : List Block} (ok : coverOK b a xs = true)
    (lo : (((a:ℚ)/1000:ℚ):ℝ) < D x y H) : (((b:ℚ)/1000:ℚ):ℝ) < D x y H := by
  induction xs generalizing a with
  | nil =>
    rw [coverOK,decide_eq_true_eq] at ok
    apply lt_of_le_of_lt _ lo
    push_cast
    gcongr
  | cons f rest ih =>
    rw [coverOK,Bool.and_eq_true] at ok
    apply ih ok.2
    exact lt_of_not_ge (fun h => block_sound z law req lo.le h ok.1)

theorem exclude (z : Mid.Zone x y H X) (req : Rows.Required x y H X)
    (law : Rules x y H) : False := by
  have h : (((3:ℚ)/1000:ℚ):ℝ) < D x y H := by norm_num;linarith only [z.dp]
  have h0 := covered z law req cert00 h
  have h1 := covered z law req cert01 h0
  have h2 := covered z law req cert02 h1
  have h3 := covered z law req cert03 h2
  have h4 := covered z law req cert04 h3
  have h5 := covered z law req cert05 h4
  have h6 := covered z law req cert06 h5
  have h7 := covered z law req cert07 h6
  have h8 := covered z law req cert08 h7
  have h9 := covered z law req cert09 h8
  have h10 := covered z law req cert10 h9
  have h11 := covered z law req cert11 h10
  have h12 := covered z law req cert12 h11
  have h13 := covered z law req cert13 h12
  have h14 := covered z law req cert14 h13
  have h15 := covered z law req cert15 h14
  have h16 := covered z law req cert16 h15
  norm_num at h16
  linarith only [h16,z.du]

end KanePacking.RampCert
end

/- Source module MidJoin -/
section
namespace KanePacking.Mid
open Real

theorem midpoint {a c u w : ℕ} (pa : 0 < a) (low : 65536 < c-a)
    (cap : c-a ≤ 262144) (sep : c ≤ u) (drop : w-u+2 ≤ c-a)
    (lag : c-a ≤ w-u+30) (wh : 2520994705244 ≤ w)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3)
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u)) :
    Zone (mid a c) (mid u w) (c-a:ℕ) (log ((a:ℝ)+1)-log (c-a:ℕ)) := by
  have span : c = a+(c-a) := by omega
  have hs : w-u ≤ c-a := by omega
  have step := (KaneProjection.spacing_logs (Nat.sub_le c a) (by omega)
    (by omega : c ≤ w) hs eq).2
  have inputs : Data (c-a:ℕ) (w-u:ℕ) ((a:ℝ)+1) c w (mid a c) (mid u w) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,cube,step,lower_power span eq,?_,?_⟩
    · exact_mod_cast low.le
    · exact_mod_cast cap
    · exact_mod_cast (show 2 ≤ a+1 by omega)
    · exact_mod_cast wh
    · exact_mod_cast (show c+1 = a+1+(c-a) by omega)
    · exact_mod_cast (show c+(w-u) ≤ w by omega)
    · exact_mod_cast drop
    · exact_mod_cast lag
    · unfold mid
      rw [Nat.cast_sub (show a ≤ c by omega)]
      ring
    · unfold mid
      rw [Nat.cast_sub (show u ≤ w by omega)]
      ring
  exact zone (size inputs)

/-- Close the whole middle range using the current row certificate. -/
theorem joined {a c u w : ℕ} (pa : 0 < a) (low : 65536 < c-a)
    (cap : c-a ≤ 262144) (sep : c ≤ u) (ph : 4 ≤ w-u) (drop : w-u+2 ≤ c-a)
    (lag : c-a ≤ w-u+30) (wh : 2520994705244 ≤ w)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3)
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u))
    (law : RampCert.Rules (mid a c) (mid u w) (c-a:ℕ)) : False := by
  have z := midpoint pa low cap sep drop lag wh cube eq
  have hm : ((c-a:ℕ):ℝ) ≤ M (mid a c) (mid u w) := by linarith only [z.base,z.gap]
  have req := Rows.required pa (show c = a+(c-a) by omega) low.le sep
    (by omega : u < w) (by omega) cube eq hm
  exact RampCert.exclude z req law

end KanePacking.Mid
end

/- Source module OuterPreview -/
section
-- OuterBase

/-! Uniform midpoint estimates above a lower bound linear in the span. -/
namespace KanePacking.Mid
open Real

structure Outer (x y H X K : ℝ) : Prop where
  base : 262144 ≤ H
  cap : H ≤ 8500000
  lag : K ≤ 63
  drop : 2 ≤ K
  logH : 12.47 ≤ log H
  logCap : log H ≤ 15.96
  high : H < x
  floorY : 4.6 < ratioY x H
  ordinate : 39500000 ≤ ratioY x H * H
  ybound : log H + log (ratioY x H) - 0.001 ≤ X
  highX : 29 ≤ log H + X
  ceiling : log H + X ≤ 3*log H - 4.7
  strong : 57 < Lam x y H
  lower : 0.999999 * K * (log H + X) ≤ Lam x y H
  upper : Lam x y H ≤ 1.009 * K * (log H + X)
  linked : 3.999 * D x y H * (log H + X) ≤ Lam x y H
  identity : D x y H * H = ratioY x H * Lam x y H
  dp : 0 < D x y H
  du : D x y H ≤ 0.253 * K
  gap : 265 * H < M x y
  width : 64 * Lam x y H < H
  theta_id : theta (D x y H) (Lam x y H) = x*H/(M x y)^2

structure Exterior (H h z c w x y K : ℝ) : Prop where
  base : 262144 ≤ H
  cap : H ≤ 8500000
  left : 2 ≤ z
  high : 40000000 * H ≤ w
  identity : c+1 = z+H
  sep : c+h ≤ w
  drop : 2 ≤ K
  lag : K ≤ 63
  defK : K = H-h
  cube : 4*z*log z ≤ H^3
  step : h*(w-c) ≤ K*log c*w
  reach : K*z*log z ≤ h*(w-c)
  mx : x = z + (H-1)/2
  my : y = w - (h-1)/2

structure OutSize (H h z c w x y K : ℝ) : Prop where
  data : Exterior H h z c w x y K
  big : 39500000 * H ≤ z
  lc : 29 ≤ log z
  up : log z ≤ 3*log H - 4.7
  frac : 262144 * log z ≤ 32.74 * H
  hl : H ≤ 0.000001 * z
  left : z ≤ x
  near : x ≤ 1.000001 * z
  floor : 4.6 * H^2 < x
  logc : log c ≤ log z + 0.000001
  ht : 0 < H
  short : 0 < h
  xp : 0 < x
  mp : 0 < M x y
  kp : 0 < K

variable {H h z c w x y K : ℝ}

lemma outer_log (lo : 262144 ≤ H) (hi : H ≤ 8500000) :
    12.47 ≤ log H ∧ log H ≤ 15.96 := by
  have a := log_le_log (by norm_num) lo
  have b := tangent (by norm_num : (0:ℝ)<8388608) (by linarith only [lo] : 0 < H)
  rw [show (262144:ℝ)=2^18 by norm_num,log_pow] at a
  rw [show (8388608:ℝ)=2^23 by norm_num,log_pow] at b
  norm_num only [Nat.cast_ofNat] at a b
  constructor
  · linarith only [a,log_two_gt_d9]
  · linarith only [b,hi,log_two_lt_d9]

lemma outer_top (b : Exterior H h z c w x y K) : 39500000 * H ≤ z := by
  have pp : 0 < z := by linarith only [b.left]
  have hp : 0 < H := by linarith only [b.base]
  have cp : 1 ≤ c := by linarith only [b.identity,b.left,b.base]
  have wp : 0 ≤ w := by linarith only [b.high,b.base]
  have l : 0.5 ≤ log z :=
    (by linarith only [log_two_gt_d9] : (0.5:ℝ) ≤ log 2).trans (log_le_log (by norm_num) b.left)
  have hh : 2*H ≤ H^3 := by
    have y : 2 ≤ H^2 := (by norm_num : (2:ℝ) ≤ 262144^2).trans
      (pow_le_pow_left₀ (by norm_num) b.base 2)
    linarith only [mul_le_mul_of_nonneg_left y hp.le]
  have cc : c ≤ H^3 := by
    linarith only [b.cube,hh,mul_le_mul_of_nonneg_left l pp.le,b.identity]
  have top := log_le_log (by linarith only [cp]) cc
  rw [log_pow] at top
  norm_num only [Nat.cast_ofNat] at top
  have lc : log c ≤ 47.88 := by linarith only [top,(outer_log b.base b.cap).2]
  have hw : 262081 ≤ h := by linarith only [b.base,b.lag,b.defK]
  have g := mul_le_mul_of_nonneg_right hw (show 0 ≤ w-c by linarith only [hw,b.sep])
  have f := b.step.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul b.lag lc (log_nonneg cp) (by norm_num)) wp)
  linarith only [g,f,b.high,b.identity,b.base]


lemma outer_size (b : Exterior H h z c w x y K) : OutSize H h z c w x y K := by
  have big := outer_top b
  have zp : 0 < z := by linarith only [b.left]
  have hp : 0 < H := by linarith only [b.base]
  have sh : 0 < h := by linarith only [b.base,b.lag,b.defK]
  have xx : z ≤ x := by linarith only [b.mx,b.base]
  have lc : 29 ≤ log z := by
    have t := log_le_log (by norm_num : (0:ℝ)<2^42)
      (show 2^42 ≤ z by linarith only [big,b.base])
    rw [log_pow] at t
    norm_num only [Nat.cast_ofNat] at t
    linarith only [t,log_two_gt_d9]
  have cp : 0 < c := by linarith only [b.identity,b.base,b.left]
  have hi := cubic_log_bound zp H (by linarith only [lc]) b.cube
  refine ⟨b,big,lc,hi,?_,?_,xx,?_,?_,?_,hp,sh,zp.trans_le xx,?_,?_⟩
  · have r := tangent (by norm_num : (0:ℝ)<262144) hp
    have l : log 262144 ≤ 12.48 := (log_range (by norm_num) le_rfl).2
    linarith only [r,l,hi,b.base]
  · linarith only [big,hp]
  · linarith only [b.mx,big,hp]
  · linarith only [big,xx,mul_le_mul_of_nonneg_left b.cap hp.le,hp]
  · apply le_of_mul_le_mul_left _ zp
    linarith only [tangent zp cp,b.identity,big,hp]
  · unfold M
    linarith only [b.mx,b.my,b.identity,b.sep,b.drop,b.defK,sh]
  · linarith only [b.drop]

end KanePacking.Mid

-- OuterReach

/-! Compare the two upper edges from the least possible lower endpoint.
This avoids any additive error in the lower bound for the midpoint gap. -/
namespace KanePacking.Mid
open Real

lemma rise_ratio {z c w n : ℕ} (cw : c ≤ w) (ok : z+n ≤ c+1) :
    z^n * w.descFactorial n ≤ (z+(w-c))^n * c.descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z * (w-n) ≤ (z+(w-c)) * (c-n) := by
      rw [show w-n = (c-n)+(w-c) by omega, Nat.mul_add,Nat.add_mul]
      have a := Nat.mul_le_mul_right (w-c) (show z ≤ c-n by omega)
      rw [Nat.mul_comm (c-n)] at a
      omega
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
    refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul (ih (by omega)) h).trans (le_of_eq ?_))
    · ring
    · ring

lemma lower_reach {a c H h w : ℕ} (span : c = a+H) (cw : c ≤ w) (hs : h ≤ H)
    (eq : c.descFactorial H = w.descFactorial h) :
    ((H:ℝ)-h)*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (h:ℝ)*((w:ℝ)-c) := by
  have rise := rise_ratio (z:=a+1) (n:=h) cw (by omega)
  have cut := Nat.descFactorial_mul_descFactorial (n:=c) hs
  rw [← eq,← cut] at rise
  have left := Nat.pow_sub_le_descFactorial (c-h) (H-h)
  rw [show c-h+1-(H-h) = a+1 by omega] at left
  have p : (a+1)^H ≤ (a+1+(w-c))^h := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.descFactorial_pos.mpr (show h ≤ c by omega))
    have f : (a+1)^H = (a+1)^h*(a+1)^(H-h) := by rw [← pow_add,Nat.add_sub_of_le hs]
    rw [f]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ left)) ?_
    exact le_trans (le_of_eq (by ring)) rise
  have r : ((a:ℝ)+1)^H ≤ ((a:ℝ)+1+((w:ℝ)-c))^h := by
    rw [← Nat.cast_sub cw]
    exact_mod_cast p
  have g := log_le_log (by positivity) r
  rw [log_pow,log_pow] at g
  have nz : 0 ≤ (w:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast cw)
  have q := tangent (by positivity : (0:ℝ)<a+1)
    (by positivity : (0:ℝ)<(a:ℝ)+1+((w:ℝ)-c))
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (a:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) h)]

end KanePacking.Mid

-- OuterBounds

namespace KanePacking.Mid
open Real
variable {H h z c w x y K : ℝ}

lemma outer_lower (v : OutSize H h z c w x y K) :
    0.999999 * K * log z ≤ Lam x y H := by
  have b := v.data
  have lz : 0 ≤ log z := by linarith only [v.lc]
  have wc : w-c ≤ M x y := by
    unfold M
    linarith only [b.mx,b.my,b.identity,b.drop,b.defK]
  have m := b.reach.trans (mul_le_mul (show h ≤ H by linarith only [b.drop,b.defK])
    wc (by linarith only [b.sep,v.short]) v.ht.le)
  have xz := mul_le_mul_of_nonneg_right v.near (mul_nonneg v.kp.le lz)
  have x0 := mul_nonneg v.xp.le (mul_nonneg v.kp.le lz)
  unfold Lam
  rw [le_div_iff₀ v.xp]
  linarith only [m,xz,x0]

lemma outer_upper (v : OutSize H h z c w x y K) : Lam x y H ≤ 1.009 * K * log z := by
  have b := v.data
  have wp : 0 ≤ w := by linarith only [b.high,b.base]
  have lp : 0 ≤ log z + 0.000001 := by linarith only [v.lc]
  have s0 : h*(w-c) ≤ K*(log z+0.000001)*w :=
    b.step.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left v.logc v.kp.le) wp)
  have s1 : M x y = w-c + K/2 := by
    unfold M
    linarith only [b.mx,b.my,b.identity,b.defK]
  have s2 : w ≤ 1.000001*x + M x y := by
    unfold M
    linarith only [b.my,b.drop,b.defK,v.hl,v.left,b.left]
  have s3 : H * M x y ≤
      K * (log z + 0.000001) * (1.000001*x + M x y) + K*H/2 + K*M x y := by
    have a := mul_le_mul_of_nonneg_left s2 (mul_nonneg v.kp.le lp)
    have q : h ≤ H := by linarith only [b.drop,b.defK]
    linarith only [s0,congrArg (fun r => h*r) s1, mul_le_mul_of_nonneg_left q v.kp.le,
      congrArg (fun r => r * M x y) b.defK,a]
  have r : K*(log z+0.000001)+K ≤ 0.0082*H := by
    linarith only [b.lag,mul_le_mul_of_nonneg_right b.lag lp,b.base,v.frac]
  have a := mul_le_mul_of_nonneg_right r v.mp.le
  have t := mul_le_mul_of_nonneg_right v.lc (mul_nonneg v.kp.le v.xp.le)
  have q : H ≤ 0.000001*x := by linarith only [v.hl,v.left]
  unfold Lam
  rw [div_le_iff₀ v.xp]
  linarith only [s3,a,t,mul_le_mul_of_nonneg_left q v.kp.le,mul_pos v.kp v.xp]

lemma outer_linked (v : OutSize H h z c w x y K) :
    3.999 * D x y H * log z ≤ Lam x y H := by
  have hp := v.ht
  have xp := v.xp
  have mp := v.mp
  have lz : 0 ≤ log z := by linarith only [v.lc]
  have s : 3.999*x*log z ≤ H^3 := by
    linarith only [v.data.cube, mul_le_mul_of_nonneg_right v.near lz,
      show 0 < H^3 by positivity]
  unfold D Lam
  field_simp
  linarith only [s]

lemma outer_y_lower (v : OutSize H h z c w x y K) :
    log H + log (ratioY x H) - 0.001 ≤ log z - log H := by
  have hp := v.ht
  have zp : 0 < z := by linarith only [v.data.left]
  have l : log x - log z ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [tangent zp v.xp,v.near,zp]
  unfold ratioY
  rw [log_div v.xp.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [l]

end KanePacking.Mid

-- OuterRamp

namespace KanePacking.Mid
open Real
variable {H h z c w x y K : ℝ}

theorem outer_zone (v : OutSize H h z c w x y K) :
    Outer x y H (log z - log H) K := by
  have b := v.data
  obtain ⟨l,r⟩ := outer_log b.base b.cap
  have hp := v.ht
  have xp := v.xp
  have mp := v.mp
  have lz : 0 < log z := by linarith only [v.lc]
  have low := outer_lower v
  have hi := outer_upper v
  have floorY : 4.6 < ratioY x H := (lt_div_iff₀ (pow_pos hp 2)).mpr v.floor
  have st : 57.7 < Lam x y H := by
    have t := mul_le_mul b.drop v.lc (by norm_num) v.kp.le
    linarith only [low,t]
  have id := ratio_identity (y:=y) hp xp
  have gap : 265 < D x y H * H := by
    have prod := mul_lt_mul_of_pos_left st (show 0 < ratioY x H by linarith only [floorY])
    linarith only [prod,floorY,id]
  have rise : 39500000 ≤ ratioY x H * H := by
    unfold ratioY
    field_simp
    linarith only [v.big,v.left]
  refine ⟨b.base,b.cap,b.lag,b.drop,l,r,?_,floorY,rise,outer_y_lower v,
    ?_,?_,?_,?_,?_,?_,id,?_,?_,?_,?_,?_⟩
  · linarith only [v.big,v.left,hp]
  · linarith only [v.lc]
  · linarith only [v.up]
  · linarith only [st]
  · linarith only [low]
  · linarith only [hi]
  · linarith only [outer_linked v]
  · unfold D
    positivity
  · apply le_of_mul_le_mul_right _ lz
    linarith only [outer_linked v,hi,mul_pos v.kp lz]
  · unfold D at gap
    field_simp at gap
    exact gap
  · have h0 : log z ≤ 43.18 := by linarith only [r,v.up]
    have t := mul_le_mul b.lag h0 lz.le (by norm_num)
    linarith only [hi,t,b.base]
  · unfold theta D Lam
    field_simp

theorem outer_midpoint {a c u w : ℕ} (pa : 0 < a) (low : 262144 ≤ c-a)
    (cap : c-a ≤ 8500000) (sep : c ≤ u) (drop : w-u+2 ≤ c-a)
    (lag : c-a ≤ w-u+63) (wh : 40000000*(c-a) ≤ w)
    (cube : 4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3)
    (eq : c.descFactorial (c-a) = w.descFactorial (w-u)) :
    Outer (mid a c) (mid u w) (c-a:ℕ) (log ((a:ℝ)+1)-log (c-a:ℕ))
      (((c-a:ℕ):ℝ)-((w-u:ℕ):ℝ)) := by
  have span : c = a+(c-a) := by omega
  have hs : w-u ≤ c-a := by omega
  have step := (KaneProjection.spacing_logs (Nat.sub_le c a) (by omega)
    (by omega : c ≤ w) hs eq).2
  have inputs : Exterior (c-a:ℕ) (w-u:ℕ) ((a:ℝ)+1) c w (mid a c) (mid u w)
      (((c-a:ℕ):ℝ)-((w-u:ℕ):ℝ)) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl,cube,step,lower_reach span (by omega) hs eq,?_,?_⟩
    · exact_mod_cast low
    · exact_mod_cast cap
    · exact_mod_cast (show 2 ≤ a+1 by omega)
    · exact_mod_cast wh
    · exact_mod_cast (show c+1 = a+1+(c-a) by omega)
    · exact_mod_cast (show c+(w-u) ≤ w by omega)
    · rw [le_sub_iff_add_le]
      exact_mod_cast (show 2+(w-u) ≤ c-a by omega)
    · rw [sub_le_iff_le_add]
      exact_mod_cast (show c-a ≤ 63+(w-u) by omega)
    · unfold mid
      rw [Nat.cast_sub (show a ≤ c by omega)]
      ring
    · unfold mid
      rw [Nat.cast_sub (show u ≤ w by omega)]
      ring
  exact outer_zone (outer_size inputs)

end KanePacking.Mid

-- OuterCenter

namespace KanePacking.Mid
open Real

variable {x y H X K : ℝ}

lemma log_cut_lower (hp : 0 < H) (small : H ≤ 442413) : log H ≤ 13 := by
  have p := tangent (by norm_num : (0:ℝ)<442368) hp
  rw [show (442368:ℝ) = 2^14*3^3 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow] at p
  norm_num only [Nat.cast_ofNat] at p
  linarith only [p,small,log_two_lt_d9,log_three_lt_d9]

lemma log_cut_upper (big : 442414 ≤ H) : 13 < log H := by
  have p := tangent (by norm_num : (0:ℝ)<442414) (by norm_num : (0:ℝ)<442368)
  rw [show (442368:ℝ) = 2^14*3^3 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow] at p
  norm_num only [Nat.cast_ofNat] at p
  linarith only [p,log_le_log (by norm_num) big,log_two_gt_d9,log_three_gt_d9]

lemma Outer.center (b : Outer x y H X K) (cap : H ≤ 445000) (lag : K ≤ 53) :
    88 < ratioY x H ∧ 5000 * H < M x y ∧ 0.003 < D x y H ∧
    D x y H < 13.805 ∧ 54 < Lam x y H ∧ Lam x y H < 1860 ∧
    1.995 * (log H + X) ≤ Lam x y H ∧
    3.99 * D x y H * (log H + X) ≤ Lam x y H := by
  have hp : 0 < H := by linarith only [b.base]
  have pp : 0 < log H + X := by linarith only [b.highX]
  have lo : 88 < ratioY x H := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [b.ordinate,cap]
  have g : 5000 < D x y H * H := by
    have f := mul_lt_mul_of_pos_left b.strong
      (show 0 < ratioY x H by linarith only [lo])
    linarith only [f,b.identity,lo]
  have t := tangent (by norm_num : (0:ℝ)<524288) hp
  rw [show (524288:ℝ) = 2^19 by norm_num,log_pow] at t
  norm_num only [Nat.cast_ofNat] at t
  have high : log H + X ≤ 34.36 := by
    linarith only [t,cap,log_two_lt_d9,b.ceiling]
  refine ⟨lo,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold D at g
    field_simp at g
    exact g
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [g,cap]
  · linarith only [b.du,lag]
  · linarith only [b.strong]
  · linarith only [b.upper,mul_le_mul lag high pp.le (by norm_num)]
  · linarith only [b.lower,mul_le_mul_of_nonneg_right b.drop pp.le,pp]
  · linarith only [b.linked,mul_pos b.dp pp]

end KanePacking.Mid

-- OuterPairs

/-! Retained quotient pairs. This adapts the earlier QuotCore, QuotFiber and
QuotFinal count to the injective family, eliminating the repetition term. -/
namespace KanePacking.Mid
open Finset Real QuotBounds

structure Retained (x y H B : ℝ) (S : Finset ℕ) (n k : ℕ → ℕ) : Prop where
  good : Good x y H S n k
  cond : ∀ s ∈ S, B*H < (s:ℝ)
  hB : 1 ≤ B
  hH : 1 ≤ H
  hM : 200*H < M x y
  hx : H < x
  unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ)

variable {x y H B : ℝ} {S U : Finset ℕ} {n k : ℕ → ℕ}
         {s t i j : ℕ}

lemma Retained.bh (d : Retained x y H B S n k) : 1 ≤ B*H := by
  linarith only [d.hH,mul_le_mul_of_nonneg_right d.hB (show 0 ≤ H by linarith only [d.hH])]

lemma Retained.total (d : Retained x y H B S n k) : 1 ≤ M x y+H := by
  linarith only [d.hM,d.hH]

lemma Retained.P (d : Retained x y H B S n k) : 0 < quotP x y H := by
  have p : 0 < H := by linarith only [d.hH]
  have m : 0 < M x y := by linarith only [d.hM,p]
  have u := p.trans d.hx
  have v : 0 < M x y - H := by linarith only [d.hM,p]
  unfold quotP
  rw [sq_sub_sq]
  positivity

lemma Retained.Q (d : Retained x y H B S n k) : 0 < quotQ x y H B :=
  div_pos (zero_lt_one.trans_le d.total) (zero_lt_one.trans_le d.bh)

lemma Retained.point (d : Retained x y H B S n k) (sS : s ∈ S) :
    0 < (s:ℝ) ∧ 1 ≤ (k s:ℝ) ∧ (k s:ℝ)*s ≤ M x y+H ∧
    (k s:ℝ) ≤ quotQ x y H B ∧ log (s:ℝ) ≤ log (M x y+H)-log (k s) := by
  have p : 0 < (s:ℝ) := by linarith only [(d.cond s sS),d.bh]
  have kp : (1:ℝ) ≤ k s := by exact_mod_cast (show 1 ≤ k s from d.good.pos s sS)
  have q : 0 < (k s:ℝ) := by linarith only [kp]
  have gap : (k s:ℝ)*s ≤ M x y + H := by linarith only [(abs_le.mp (d.good.gap sS)).2]
  refine ⟨p,kp,gap,?_,?_⟩
  · exact (le_div_iff₀ (zero_lt_one.trans_le d.bh)).mpr
      ((mul_le_mul_of_nonneg_left (d.cond s sS).le q.le).trans gap)
  have e := log_le_log (mul_pos q p) gap
  rw [log_mul q.ne' p.ne'] at e
  linarith only [e]

lemma Retained.bounds (d : Retained x y H B S n k) (sS : s ∈ S) (e : k s = j) :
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

lemma Retained.diam (d : Retained x y H B S n k) (sS : s ∈ S) (tS : t ∈ S)
    (a : k s = j) (b : k t = j) : (n s:ℝ)-n t ≤ quotP x y H*j := by
  refine (sub_le_sub (d.bounds sS a).2 (d.bounds tS b).1).trans (le_of_eq ?_)
  have l := zero_lt_one.trans_le d.total
  have r : 0 < M x y-H := by linarith only [d.hH,d.hM]
  unfold quotP
  rw [sq_sub_sq]
  field_simp
  ring

lemma Retained.nCount (d : Retained x y H B S n k) (sub : U ⊆ S) (h : ∀ s ∈ U, k s = j) :
    ((U.image n).card:ℝ) ≤ 1+quotP x y H*j := by
  rw [add_comm]
  apply num_diam (mul_nonneg d.P.le (Nat.cast_nonneg j))
  intro l hl r hr
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hl
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  exact d.diam (sub hs) (sub ht) (h s hs) (h t ht)

lemma Retained.group (d : Retained x y H B S n k) (h : j ∈ S.image k) :
    (∑ s ∈ S with k s = j, log (s:ℝ)) ≤
      QuotBounds.charge (quotP x y H) 0 (log (M x y+H)) (j:ℝ) := by
  let A := S.filter fun s => k s = j
  obtain ⟨i,hi,ji⟩ := mem_image.mp h
  have kpos : 1 ≤ (j:ℝ) := by rw [← ji]; exact (d.point hi).2.1
  have upper : ((A.image n).card:ℝ) ≤ 1+quotP x y H*j :=
    d.nCount (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  have inj : Set.InjOn n (A : Set ℕ) := by
    intro r hr s hs e
    obtain ⟨sr,kr⟩ := mem_filter.mp hr
    obtain ⟨ss,ks⟩ := mem_filter.mp hs
    exact d.unique sr ss (Prod.ext e (kr.trans ks.symm))
  rw [card_image_of_injOn inj] at upper
  have price : ∀ s ∈ A, log (s:ℝ) ≤ log (M x y+H)-log (j:ℝ) := by
    intro s hs
    obtain ⟨ss,sk⟩ := mem_filter.mp hs
    rw [←sk]
    exact (d.point ss).2.2.2.2
  have nonneg : 0 ≤ log (M x y+H)-log (j:ℝ) := by
    have ih : i ∈ A := mem_filter.mpr ⟨hi,ji⟩
    exact (log_nonneg (d.bh.trans (d.cond i hi).le)).trans (price i ih)
  refine (sum_le_sum price).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right upper nonneg).trans
  simpa only [zero_div,add_zero,mul_one] using
    (charge_bound (P:=quotP x y H) (L:=log (M x y+H)) kpos (le_refl (0:ℝ)))

theorem retained_direct (good : Good x y H S n k)
    (cond : ∀ s ∈ S, B*H < (s:ℝ)) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hM : 200*H < M x y)
    (hx : H < x) (unique : Set.InjOn (fun s => (n s,k s)) (S : Set ℕ)) :
    (∑ s ∈ S, log (s:ℝ)) ≤
      quotQ x y H B*(1+quotP x y H/2)*(log (B*H)+1) +
      quotP x y H*(quotQ x y H B)^2/2*(log (B*H)+1/2) := by
  have d : Retained x y H B S n k := ⟨good,cond,hB,hH,hM,hx,unique⟩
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
  have e := charges (S.image k) d.Q.le (log_nonneg d.total) d.P.le (le_refl (0:ℝ)) cut box
  rw [l] at e
  simp only [mul_zero,zero_mul,add_zero] at e
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=S.image k) (g:=k) (fun _ h =>
    mem_image_of_mem k h) (fun s => log (s:ℝ))]
  exact (sum_le_sum (fun _ hi => d.group hi)).trans e

end KanePacking.Mid

-- OuterScalar

/-! The single retained row at B=10.5 excludes the full low-Y interval.
The comparison is affine in T. For larger Y a tangent at 40 bounds Y log Y. -/
namespace KanePacking.Mid
open Real

lemma row_scalar {Y T X : ℝ} (lo : 4.6 < Y) (hi : Y ≤ 40) (ht : 13.8 ≤ T)
    (low : T + log Y - 0.001 ≤ X)
    (up : X ≤ 10.635 + (0.0028+0.376/Y)*(T+12) +
      0.0124*(T+3.36) + (0.00917*Y)*(T+2.86)) : False := by
  have yp : 0 < Y := by linarith only [lo]
  have r : 0.376/Y ≤ 0.082 := (div_le_iff₀ yp).mpr (by linarith only [lo])
  have gap := sub_nonneg.mpr ht
  have core : 13.8+log Y-0.001 ≤ 10.635 + (0.0028+0.376/Y)*25.8 +
      0.0124*17.16 + (0.00917*Y)*16.66 := by
    linarith only [up,low,mul_le_mul_of_nonneg_right r gap,
      mul_le_mul_of_nonneg_right hi gap,gap]
  by_cases small : Y ≤ 10
  · have a := log_le_log (by norm_num : (0:ℝ)<2^2)
      (show 2^2 ≤ Y by linarith only [lo])
    rw [log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [core,a,log_two_gt_d9,r,small]
  have l : 3.68 ≤ log 40 := by
    rw [show (40:ℝ)=2^3*5 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have a := tangent yp (by norm_num : (0:ℝ)<40)
  have b := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) (sub_nonneg.mpr hi)
  have r' : (0.376/Y)*Y = 0.376 := div_mul_cancel₀ _ yp.ne'
  linarith only [mul_le_mul_of_nonneg_right core yp.le,a,b,r',hi,
    mul_le_mul_of_nonneg_left l yp.le,small]

end KanePacking.Mid

-- OuterCost

namespace KanePacking.Mid
open Real
variable {x y H X K B : ℝ}

structure LowRow (x y H X K : ℝ) : Prop where
  data : Outer x y H X K
  large : 987500 ≤ H
  time : 13.8 ≤ log H
  small : M x y + H ≤ 109801*H
  little : M x y ≤ 0.0028*x
  pos : 0 < pRatio x y H
  coeff : pRatio x y H * Lam x y H ≤ 1.0053

lemma Outer.row (v : Outer x y H X K) (s : ratioY x H ≤ 40) : LowRow x y H X K := by
  have hp : 0 < H := by linarith only [v.base]
  have xp := hp.trans v.high
  have hm : H < M x y := by linarith only [v.gap,hp]
  have mp := hp.trans hm
  have d := sub_pos.mpr hm
  have large : 987500 ≤ H := by
    linarith only [v.ordinate,mul_le_mul_of_nonneg_right s hp.le]
  have top : log H + X ≤ 43.18 := by linarith only [v.ceiling,v.logCap]
  have high : Lam x y H ≤ 2745 := by
    linarith only [v.upper,mul_le_mul v.lag top (by linarith only [v.highX]) (by norm_num)]
  have lp : 0 < Lam x y H := by linarith only [v.strong]
  have little : M x y ≤ 0.0028*x := by
    have g : Lam x y H ≤ 0.0028*H := by linarith only [high,large]
    unfold Lam at g
    rw [div_le_iff₀ xp] at g
    apply le_of_mul_le_mul_right _ hp
    linarith only [g]
  refine ⟨v,large,?_,?_,little,?_,?_⟩
  · have a := tangent (by norm_num : (0:ℝ)<987500) (by norm_num : (0:ℝ)<1000000)
    rw [show (1000000:ℝ)=(2*5)^6 by norm_num,log_pow,log_mul (by norm_num) (by norm_num)] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [log_le_log (by norm_num) large,a,log_two_gt_d9,log_five_gt_d9]
  · have t := mul_le_mul s high lp.le (by norm_num)
    rw [rel_y xp hp,div_le_iff₀ hp] at t
    linarith only [t]
  · unfold pRatio quotP
    rw [sq_sub_sq]
    positivity
  · rw [ratio_lam xp hp hm]
    have a : (M x y+2*x)/(2*x) ≤ 1.0014 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [little]
    have b : M x y/(M x y-H) ≤ 265/264 := by
      rw [div_le_iff₀ d]
      linarith only [v.gap]
    exact (mul_le_mul a b (by positivity) (by norm_num)).trans (by norm_num)

lemma LowRow.linear (v : LowRow x y H X K) (bp : 0 < B) :
    quotQ x y H B*(1+quotP x y H/2)/H ≤ 0.13/B := by
  have hp : 0 < H := by linarith only [v.large]
  calc
    _ = ((M x y+H)/H^2+pRatio x y H)/B := by
      unfold quotQ pRatio
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ bp.le
      have a : (M x y+H)/H^2 ≤ 0.1121 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [v.small,mul_le_mul_of_nonneg_right v.large hp.le,hp]
      linarith only [a,mul_le_mul_of_nonneg_left v.data.strong.le v.pos.le,v.coeff]

lemma LowRow.quadratic (v : LowRow x y H X K) (bp : 0 < B) :
    quotP x y H*(quotQ x y H B)^2/2/H ≤ 1.01*ratioY x H/B^2 := by
  have hp : 0 < H := by linarith only [v.large]
  have xp := hp.trans v.data.high
  have yp : 0 < ratioY x H := by unfold ratioY; positivity
  have a : 265 ≤ M x y/H := (le_div_iff₀ hp).mpr v.data.gap.le
  calc
    _ = pRatio x y H * (M x y/H + 1) / B^2 := by
      unfold quotQ pRatio
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← rel_y xp hp] at a ⊢
      linarith only [mul_le_mul_of_nonneg_left a v.pos.le,
        mul_le_mul_of_nonneg_right v.coeff yp.le,yp]

end KanePacking.Mid

-- OuterDirect

/-! A single effective row excludes low Y in the full outer span. -/
namespace KanePacking.Mid
open Real
variable {x y H X K : ℝ}

lemma LowRow.error (v : LowRow x y H X K) :
    Rows.error x y H ≤ (0.0028+0.376/ratioY x H)*(log H+12) := by
  have hp : 0 < H := by linarith only [v.large]
  have xp := hp.trans v.data.high
  have mp : 0 < M x y := by linarith only [v.data.gap,hp]
  have a : 3/8*H^2/x+(M x y+H)/x ≤ 0.0028+0.376/ratioY x H := by
    unfold ratioY
    rw [div_div_eq_mul_div]
    field_simp
    linarith only [v.little,mul_le_mul_of_nonneg_right v.large hp.le,hp]
  have b : log (M x y+H) ≤ log H+12 := by
    have u := log_le_log (add_pos mp hp)
      (show M x y+H ≤ 2^17*H by linarith only [v.small,hp])
    rw [log_mul (by norm_num) hp.ne',log_pow] at u
    norm_num only [Nat.cast_ofNat] at u
    linarith only [u,log_two_lt_d9]
  have yp : 0 < ratioY x H := by linarith only [v.data.floorY]
  exact mul_le_mul a b (log_nonneg (by linarith only [mp,v.large])) (by positivity)

lemma LowRow.logBH (v : LowRow x y H X K) : log (10.5*H) ≤ log H + 2.36 := by
  have hp : 0 < H := by linarith only [v.large]
  rw [log_mul (by norm_num) hp.ne']
  have a := tangent (by norm_num : (0:ℝ)<10) (by norm_num : (0:ℝ)<10.5)
  rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)] at a
  linarith only [a,log_two_lt_d9,log_five_lt_d9]

theorem Outer.forty (v : Outer x y H X K) (mass : Rows.Required x y H X) :
    40 < ratioY x H := by
  by_contra! s
  have r := v.row s
  have hp : 0 < H := by linarith only [v.base]
  have yp : 0 < ratioY x H := by linarith only [v.floorY]
  obtain ⟨S,n,k,good,unique,cond,needed⟩ := mass 10.5 (by norm_num)
  have e := retained_direct good cond (by norm_num) (by linarith only [v.base])
    (by linarith only [v.gap,hp]) v.high unique
  have e' := div_le_div_of_nonneg_right e hp.le
  rw [add_div] at e'
  have z : 0 ≤ log (10.5*H) := log_nonneg (by linarith only [v.base])
  have bp : (0:ℝ)<10.5 := by norm_num
  have first := (r.linear bp).trans (show 0.13/10.5 ≤ (0.0124:ℝ) by norm_num)
  have second := (r.quadratic bp).trans
    (show 1.01*ratioY x H/10.5^2 ≤ 0.00917 * ratioY x H by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [yp])
  have a := mul_le_mul first
    (show log (10.5*H)+1 ≤ log H + 3.36 by linarith only [r.logBH])
    (by linarith only [z]) (by norm_num)
  have b := mul_le_mul second
    (show log (10.5*H)+1/2 ≤ log H + 2.86 by linarith only [r.logBH])
    (by linarith only [z]) (by positivity)
  rw [div_mul_eq_mul_div] at a b
  apply row_scalar v.floorY s r.time v.ybound
  linarith only [needed,e',a,b,r.error]

end KanePacking.Mid
end

/- Source module CombineLocal -/
section
namespace KanePacking
open Real

/-- Conclusions of the finite narrow prime strips and the dyadic argument. -/
def PrimeEntries : Prop :=
  ∀ a c w H h : ℕ, 0 < a → H = c-a → 256 ≤ H → H ≤ 8500000 →
    0 < h → h ≤ H → c ≤ w-h → w < 2*c^(Nat.log 2 H+1) →
    4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3 →
    c.descFactorial H = w.descFactorial h →
    65536 < H ∧ 2520994705244 ≤ w ∧ (H ≤ 262144 → H ≤ h+30)

/-- The second application of the last narrow strip. -/
def LargeEntries : Prop :=
  ∀ a c w H h : ℕ, 0 < a → H = c-a → 262144 < H → H ≤ 8500000 →
    0 < h → h ≤ H → c ≤ w-h → w < 2*c^(Nat.log 2 H+1) →
    4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ (H:ℝ)^3 →
    c.descFactorial H = w.descFactorial h →
    2520994705244 ≤ w → H ≤ h+63 ∧ 40000000*H ≤ w

theorem combine_local
    (wide : ∀ {x y H X K : ℝ}, Mid.Outer x y H X K → Rows.Required x y H X →
      RampCert.Rules x y H → False)
    (early : PrimeEntries) (late : LargeEntries) (law : ∀ x y H : ℝ, RampCert.Rules x y H) :
    ∀ a c u w : ℕ, 0 < a → 256 ≤ c-a → c-a ≤ 8500000 →
      c ≤ u → 4 ≤ w-u → w-u+2 ≤ c-a →
      w < 2*u → w < 2*c^(Nat.log 2 (c-a)+1) →
      4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
      c.descFactorial (c-a) ≠ w.descFactorial (w-u) := by
  intro a c u w pa low cap cu sh gap _upper bound cube eq
  have ph : 0 < w-u := by omega
  have hs : w-u ≤ c-a := by omega
  have sep : c ≤ w-(w-u) := by omega
  obtain ⟨entry,wh,lag⟩ := early a c w (c-a) (w-u) pa rfl low cap ph hs sep bound cube eq
  by_cases midrange : c-a ≤ 262144
  · exact Mid.joined pa entry midrange cu sh gap (lag midrange) wh cube eq (law _ _ _)
  have large := lt_of_not_ge midrange
  obtain ⟨steps,height⟩ := late a c w (c-a) (w-u) pa rfl large cap ph hs sep bound cube eq wh
  have z := Mid.outer_midpoint pa large.le cap cu gap steps height cube eq
  have hm : ((c-a:ℕ):ℝ) ≤ M (mid a c) (mid u w) := by linarith only [z.base,z.gap]
  have req := Rows.required pa (show c = a+(c-a) by omega) entry.le cu
    (by omega : u < w) hs cube eq hm
  exact wide z req (law _ _ _)

end KanePacking
end

/- Source module RampWidePrice -/
section
namespace KanePacking.RampCert.Wide

def h0 : ℚ := 262144
def t : ℚ := 12.47
def T : ℚ := 15.96
def Y (d V : ℚ) := max 40 (d*h0/V)
def low (d V : ℚ) (i : ℕ) := t+bottom (Y d V) i-0.001
def rate (l d r : ℚ) :=
  let F := max (t+r) 29
  max l (max (1.997*F) (3.999*d*F))
def arg (g : ℚ) := max 1 (g+1/h0)
def bound (g : ℚ) (i : ℕ) := 2*t+top (arg g) i
def trim (o V G : ℚ) := (V/h0+0.501/o)*G

def planOK (d g o W V G r : ℚ) (a : Plan) : Bool :=
  let z := trim o V G+chainQ d g h0 W V a.S t T G a.last a.B a.strips
  decide (4 ≤ a.B) &&
  chainOK d g h0 W V a.S a.last a.B a.strips &&
  decide (initialQ a.B+z < r ∧ initialQ a.B+T/t*z < T+r-t)

def cellOK (d g G l : ℚ) (a : Cell) : Bool :=
  let V : ℚ := a.cap
  let o := Y d V
  let r := low d V a.code
  let W := rate l d r
  decide (0 < V ∧ 0 < W ∧ bottom o a.code ≤ lnLo o a.code) &&
  match a.act with
  | none => false
  | some s => planOK d g o W V G r s

def cellsOK (d g G l : ℚ) : List Cell → Bool
  | [] => decide (2750 ≤ l)
  | a::rest => cellOK d g G l a && cellsOK d g G a.cap rest

def blockOK (d : ℚ) (b : Block) : Bool :=
  let g := (b.hi:ℚ)/10000
  decide (0 < d ∧ d ≤ g ∧ 1 < d*h0 ∧
    lnHi (arg g) b.code ≤ top (arg g) b.code ∧ 0 ≤ top (arg g) b.code) &&
  cellsOK d g (bound g b.code) 57 b.cells

def coverOK (goal d : ℕ) : List Block → Bool
  | [] => decide (goal ≤ d)
  | b::rest => blockOK ((d:ℚ)/10000) b && coverOK goal b.hi rest

end KanePacking.RampCert.Wide
end

/- Source module RampWideCoord -/
section
namespace KanePacking.RampCert.Wide
open Real

variable {x y H X K : ℝ} {d g V l G : ℚ}

lemma range_outer (z : Mid.Outer x y H X K) (req : Rows.Required x y H X) :
    0.0002 < D x y H ∧ D x y H ≤ 16 ∧ Lam x y H ≤ 2750 ∧ 1040*H ≤ M x y := by
  have hp : 0 < H := by linarith only [z.base]
  have xp : 0 < log H+X := by linarith only [z.highX]
  have lp : 0 < Lam x y H := by linarith only [z.strong]
  have dm : 2280 < D x y H*H := by
    rw [z.identity]
    linarith only [mul_lt_mul_of_pos_right (z.forty req) lp,z.strong]
  refine ⟨?_,by linarith only [z.du,z.lag],?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [dm,z.cap]
  · have b : log H+X ≤ 43.18 := by linarith only [z.logCap,z.ceiling]
    linarith only [z.upper,mul_le_mul z.lag b xp.le (by norm_num)]
  · unfold D at dm
    field_simp at dm
    linarith only [dm,hp]

lemma distance (z : Mid.Outer x y H X K) (req : Rows.Required x y H X)
    (vl : Lam x y H ≤ V) (dl : (d:ℝ) ≤ D x y H) (vp : 0 < (V:ℝ)) :
    Lam x y H/H ≤ (V:ℝ)/h0 ∧
    0 < (Y d V:ℝ) ∧ (Y d V:ℝ) ≤ ratioY x H := by
  have yp : 0 < ratioY x H := by linarith only [z.floorY]
  have hn : 0 < (h0:ℝ) := by norm_num [h0]
  have hb : (h0:ℝ) ≤ H := by norm_num [h0];exact z.base
  have yy : (d:ℝ)*h0 ≤ ratioY x H*V := by
    exact (mul_le_mul dl hb hn.le z.dp.le).trans
      (z.identity.le.trans (mul_le_mul_of_nonneg_left vl yp.le))
  refine ⟨(div_le_div_of_nonneg_right vl (hn.le.trans hb)).trans
    (div_le_div_of_nonneg_left vp.le hn hb),?_⟩
  unfold Y
  rw [Rat.cast_max,Rat.cast_div,Rat.cast_mul]
  refine ⟨lt_of_lt_of_le ?_ (le_max_left _ _),max_le ?_ ((div_le_iff₀ vp).mpr yy)⟩
  · norm_num
  · norm_num
    exact (z.forty req).le

lemma coordinate (z : Mid.Outer x y H X K) (ll : (l:ℝ) ≤ Lam x y H)
    (dp : 0 < (d:ℝ)) (dl : (d:ℝ) ≤ D x y H)
    {r : ℚ} (r0 : (r:ℝ)-t ≤ X-log H) :
    (rate l d r:ℝ) ≤ Lam x y H := by
  have hlow : 1.997*(log H+X) ≤ Lam x y H := by
    have xp : 0 < log H+X := by linarith only [z.highX]
    linarith only [z.lower,mul_le_mul_of_nonneg_right z.drop xp.le,xp]
  have th : (t:ℝ) ≤ log H := by norm_num [t]; linarith only [z.logH]
  have reach : max ((t:ℝ)+r) 29 ≤ log H+X :=
    max_le (by linarith only [r0,th]) z.highX
  have av : 0 ≤ log H+X := by linarith only [z.highX]
  have m := mul_le_mul_of_nonneg_left reach dp.le
  have k := mul_le_mul_of_nonneg_right dl av
  unfold rate
  rw [Rat.cast_max,Rat.cast_max,Rat.cast_mul,Rat.cast_max,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  refine max_le ll (max_le ?_ ?_)
  · norm_num
    linarith only [reach,hlow]
  · norm_num
    linarith only [m,k,z.linked]

lemma lower_X (z : Mid.Outer x y H X K) (yp : 0 < (Y d V:ℝ))
    (yy : (Y d V:ℝ) ≤ ratioY x H)
    {i : ℕ} (ok : bottom (Y d V) i ≤ lnLo (Y d V) i) :
    (low d V i:ℝ)-t ≤ X-log H := by
  have l : (bottom (Y d V) i:ℝ) ≤ log (ratioY x H) :=
    (le_trans (by exact_mod_cast ok) (ln_sound yp i).1).trans (Real.log_le_log yp yy)
  unfold low
  norm_num
  linarith only [l,z.ybound]

lemma cost_log {i : ℕ} (good : lnHi (arg g) i ≤ top (arg g) i)
    (pos : 0 ≤ top (arg g) i) (gp : 0 < (g:ℝ)) :
    2*(t:ℝ) ≤ (bound g i:ℝ) ∧
    2*(t:ℝ)+log ((g:ℝ)+1/h0) ≤ (bound g i:ℝ) := by
  have hp : 0 < (h0:ℝ) := by norm_num [h0]
  have hp' : 0 < (g:ℝ)+1/h0 := by positivity
  have bd : (g:ℝ)+1/h0 ≤ (arg g:ℝ) := by
    unfold arg
    push_cast
    exact le_max_right _ _
  have y := Real.log_le_log hp' bd
  have l := (ln_sound (hp'.trans_le bd) i).2
  have pc : (0:ℝ) ≤ top (arg g) i := by exact_mod_cast pos
  have b := (Rat.cast_le (K:=ℝ)).mpr good
  unfold bound
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  exact ⟨le_add_of_nonneg_right pc,add_le_add le_rfl (y.trans (l.trans b))⟩

end KanePacking.RampCert.Wide
end

/- Source module RampWideCell -/
section
namespace KanePacking.RampCert.Wide
open Real Finset

variable {x y H X K : ℝ} {d g l G W V r o : ℚ}

private lemma endpoints {t T A b z X L : ℝ}
    (tp : 0 < t) (tl : t ≤ L) (lh : L ≤ T)
    (left : A+z < b) (right : A+T/t*z < T+b-t)
    (lb : b-t ≤ X-L) :
    A+L/t*z < X := by
  rw [div_mul_eq_mul_div,mul_div_assoc] at right ⊢
  have eq : t*(z/t) = z := by field_simp
  rcases le_total (z/t) 1 with u|u
  · linarith only [left,lb,eq,mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr u)]
  · linarith only [right,lb,mul_nonneg (sub_nonneg.mpr lh) (sub_nonneg.mpr u)]

lemma plan_sound (law : Rules x y H) (req : Rows.Required x y H X)
    (z : Region x y H d g h0 W V t T G) (yp : 0 < (o:ℝ))
    (yy : (o:ℝ) ≤ ratioY x H) (rl : (r:ℝ)-t ≤ X-log H)
    {a : Plan} (ok : planOK d g o W V G r a = true) : False := by
  simp only [planOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨base,valid⟩,left,right⟩ := ok
  have bp : 4 ≤ (a.B:ℝ) := by exact_mod_cast base
  obtain ⟨S,n,k,good,inj,hs,cost⟩ := req a.B bp
  have upper := chain_sound law z valid good inj hs
  have err := law.err z yp yy
  have load_cast : (trim o V G:ℝ) = ((V:ℝ)/h0+0.501/o)*G := by
    unfold trim
    norm_num
  let total := trim o V G+chainQ d g h0 W V a.S t T G a.last a.B a.strips
  have p1 : (initialQ a.B:ℝ)+(total:ℝ) < (r:ℝ) := by exact_mod_cast left
  have p2 : (initialQ a.B:ℝ)+(T:ℝ)/t*(total:ℝ) < (T:ℝ)+r-t := by exact_mod_cast right
  have pos : 0 < (t:ℝ) := by norm_num [t]
  have limit := endpoints pos z.lower z.upper p1 p2 rl
  unfold total at limit
  rw [Rat.cast_add,load_cast,mul_add] at limit
  have fi : (initialQ a.B:ℝ) = 1.108*(a.B:ℝ)-1+0.001 := by unfold initialQ; norm_num
  rw [fi] at limit
  linarith only [limit,cost,err,upper]

structure Slice (x y H d g G : ℝ) : Prop where
  dp : 0 < d
  dl : d ≤ D x y H
  dg : D x y H ≤ g
  far : 1 < d*h0
  head : 2*(t:ℝ) ≤ G
  grow : 2*(t:ℝ)+log (g+1/h0) ≤ G

lemma cell_sound (z : Mid.Outer x y H X K) (law : Rules x y H) (req : Rows.Required x y H X)
    (s : Slice x y H d g G) (lo : (l:ℝ) ≤ Lam x y H)
    {a : Cell} (hi : Lam x y H ≤ (a.cap:ℝ))
    (ok : cellOK d g G l a = true) : False := by
  simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ve,we,ck⟩,check⟩ := ok
  let V : ℚ := a.cap
  let o := Y d V
  let r := low d V a.code
  let W := rate l d r
  have hi' : Lam x y H ≤ (V:ℝ) := by unfold V;exact_mod_cast hi
  have vp : 0 < (V:ℝ) := by unfold V;exact_mod_cast ve
  have wp : 0 < (W:ℝ) := by exact_mod_cast we
  obtain ⟨vl,yp,yy⟩ := distance z req hi' s.dl vp
  have rl := lower_X z yp yy ck
  have wl := coordinate z lo s.dp s.dl rl
  have hp : 0 < (h0:ℝ) := by norm_num [h0]
  have le : (h0:ℝ) ≤ H := by norm_num [h0]; exact z.base
  have sx : Ramp.Scale0 x y H d h0 W V :=
    ⟨by linarith only [z.base,z.high],hp,le,s.dp,s.far,s.dl,wp,wl,vl⟩
  have region : Region x y H d g h0 W V t T G :=
    ⟨sx,by norm_num [h0],s.dg,(range_outer z req).2.2.2,z.width.le,by norm_num [t],
     by norm_num [t]; linarith only [z.logH],
     by norm_num [T]; linarith only [z.logCap],s.head,s.grow⟩
  cases eq : a.act with
  | none =>
    simp only [eq,Bool.false_eq_true] at check
  | some b =>
    simp only [eq] at check
    exact plan_sound law req region yp yy rl check

end KanePacking.RampCert.Wide
end

/- Source module RampWideData -/
section
namespace KanePacking.RampCert.Wide

def list00 : List Block := [
  ⟨400,0,[⟨2750,522,some ⟨25,55,245,[]⟩⟩]⟩,
  ⟨1000,0,[⟨2750,522,some ⟨26,60,249,[]⟩⟩]⟩,
  ⟨2000,0,[⟨396,603,some ⟨27,65,253,[]⟩⟩,⟨2750,522,some ⟨25,35,245,[]⟩⟩]⟩,
  ⟨3200,0,[⟨396,703,some ⟨28,70,256,[]⟩⟩,⟨2750,522,some ⟨26,40,249,[]⟩⟩]⟩,
  ⟨4800,0,[⟨396,751,some ⟨30,75,263,[]⟩⟩,⟨2750,522,some ⟨28,50,256,[]⟩⟩]⟩,
  ⟨6500,0,[⟨396,822,some ⟨31,80,266,[]⟩⟩,⟨2750,536,some ⟨23,0,236,[]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert00 : coverOK 6500 2 list00 = true := by
  decide +kernel

def list01 : List Block := [
  ⟨8000,0,[⟨396,852,some ⟨32,80,300,[]⟩⟩,⟨2750,566,some ⟨23,0,236,[]⟩⟩]⟩,
  ⟨10000,0,[⟨396,903,some ⟨33,80,303,[]⟩⟩,⟨2750,618,some ⟨24,0,241,[]⟩⟩]⟩,
  ⟨12500,22,[⟨150,1054,some ⟨35,80,309,[]⟩⟩,⟨396,926,some ⟨26,0,249,[]⟩⟩,⟨2750,640,some ⟨25,0,245,[]⟩⟩]⟩,
  ⟨16000,47,[⟨396,948,some ⟨27,0,253,[]⟩⟩,⟨2750,662,some ⟨26,0,249,[]⟩⟩]⟩,
  ⟨20000,100,[⟨2750,718,some ⟨28,0,256,[]⟩⟩]⟩,
  ⟨26000,126,[⟨2750,740,some ⟨29,0,260,[]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert01 : coverOK 26000 6500 list01 = true := by
  decide +kernel

def list02 : List Block := [
  ⟨31000,144,[⟨2750,766,some ⟨31,0,266,[]⟩⟩]⟩,
  ⟨35000,156,[⟨2750,814,some ⟨26,0,400,[⟨64,3,400⟩]⟩⟩]⟩,
  ⟨38000,165,[⟨2750,827,some ⟨29,0,412,[⟨72,3,412⟩]⟩⟩]⟩,
  ⟨40000,200,[⟨2750,835,some ⟨30,0,422,[⟨80,3,422⟩]⟩⟩]⟩,
  ⟨45000,212,[⟨2750,840,some ⟨29,0,432,[⟨88,3,432⟩]⟩⟩]⟩,
  ⟨47250,217,[⟨2750,852,some ⟨32,0,427,[⟨84,4,427⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert02 : coverOK 47250 26000 list02 = true := by
  decide +kernel

def list03 : List Block := [
  ⟨49610,222,[⟨2750,857,some ⟨28,0,463,[⟨64,4,400⟩,⟨120,3,463⟩]⟩⟩]⟩,
  ⟨52090,227,[⟨2750,862,some ⟨28,0,503,[⟨60,5,363⟩,⟨132,3,503⟩]⟩⟩]⟩,
  ⟨54690,231,[⟨2750,867,some ⟨28,0,512,[⟨64,5,400⟩,⟨144,3,512⟩]⟩⟩]⟩,
  ⟨57420,236,[⟨2750,902,some ⟨28,0,527,[⟨72,5,412⟩,⟨168,3,527⟩]⟩⟩]⟩,
  ⟨60290,241,[⟨2750,907,some ⟨28,0,527,[⟨60,6,363⟩,⟨168,3,527⟩]⟩⟩]⟩,
  ⟨63300,246,[⟨2750,912,some ⟨28,0,541,[⟨72,6,412⟩,⟨192,3,541⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert03 : coverOK 63300 47250 list03 = true := by
  decide +kernel

def list04 : List Block := [
  ⟨66460,251,[⟨2750,917,some ⟨28,0,541,[⟨72,6,412⟩,⟨192,3,541⟩]⟩⟩]⟩,
  ⟨69780,256,[⟨2750,921,some ⟨28,0,553,[⟨72,6,412⟩,⟨216,3,553⟩]⟩⟩]⟩,
  ⟨73260,261,[⟨2750,926,some ⟨28,0,553,[⟨84,6,427⟩,⟨216,3,553⟩]⟩⟩]⟩,
  ⟨76920,266,[⟨2750,931,some ⟨28,0,563,[⟨84,6,427⟩,⟨240,3,563⟩]⟩⟩]⟩,
  ⟨80760,301,[⟨2750,936,some ⟨28,0,600,[⟨60,7,363⟩,⟨120,5,463⟩,⟨256,3,600⟩]⟩⟩]⟩,
  ⟨84790,306,[⟨2750,941,some ⟨28,0,612,[⟨64,7,400⟩,⟨120,5,463⟩,⟨288,3,612⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert04 : coverOK 84790 63300 list04 = true := by
  decide +kernel

def list05 : List Block := [
  ⟨89020,311,[⟨2750,946,some ⟨28,0,627,[⟨64,8,400⟩,⟨132,5,503⟩,⟨336,3,627⟩]⟩⟩]⟩,
  ⟨93470,316,[⟨2750,951,some ⟨28,0,627,[⟨60,8,363⟩,⟨132,5,503⟩,⟨336,3,627⟩]⟩⟩]⟩,
  ⟨98140,321,[⟨2750,956,some ⟨28,0,641,[⟨72,8,412⟩,⟨144,5,512⟩,⟨384,3,641⟩]⟩⟩]⟩,
  ⟨103040,325,[⟨2750,961,some ⟨28,0,641,[⟨60,10,363⟩,⟨144,5,512⟩,⟨384,3,641⟩]⟩⟩]⟩,
  ⟨108190,330,[⟨2750,965,some ⟨28,0,653,[⟨72,9,412⟩,⟨168,5,527⟩,⟨432,3,653⟩]⟩⟩]⟩,
  ⟨113590,335,[⟨2750,1001,some ⟨28,0,653,[⟨72,10,412⟩,⟨168,5,527⟩,⟨432,3,653⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert05 : coverOK 113590 84790 list05 = true := by
  decide +kernel

def list06 : List Block := [
  ⟨119260,340,[⟨2750,1006,some ⟨28,0,663,[⟨72,10,412⟩,⟨168,6,527⟩,⟨480,3,663⟩]⟩⟩]⟩,
  ⟨125220,345,[⟨2750,1011,some ⟨28,0,700,[⟨72,10,412⟩,⟨168,6,527⟩,⟨512,3,700⟩]⟩⟩]⟩,
  ⟨131480,350,[⟨2750,1015,some ⟨28,0,708,[⟨72,11,412⟩,⟨192,6,541⟩,⟨552,3,708⟩]⟩⟩]⟩,
  ⟨138050,355,[⟨2750,1020,some ⟨28,0,716,[⟨64,12,400⟩,⟨120,8,463⟩,⟨240,5,563⟩,⟨600,3,716⟩]⟩⟩]⟩,
  ⟨142500,358,[⟨2750,1025,some ⟨28,0,716,[⟨64,12,400⟩,⟨120,8,463⟩,⟨240,5,563⟩,⟨600,3,716⟩]⟩⟩]⟩,
  ⟨147500,361,[⟨2750,1028,some ⟨28,0,716,[⟨64,12,400⟩,⟨120,8,463⟩,⟨240,5,563⟩,⟨600,3,716⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert06 : coverOK 147500 113590 list06 = true := by
  decide +kernel

def list07 : List Block := [
  ⟨152500,365,[⟨2750,1032,some ⟨28,0,716,[⟨64,12,400⟩,⟨120,8,463⟩,⟨240,5,563⟩,⟨600,3,716⟩]⟩⟩]⟩,
  ⟨156000,367,[⟨2750,1035,some ⟨28,0,716,[⟨64,12,400⟩,⟨120,8,463⟩,⟨240,5,563⟩,⟨600,3,716⟩]⟩⟩]⟩,
  ⟨160000,400,[⟨2750,1037,some ⟨28,0,716,[⟨64,12,400⟩,⟨120,8,463⟩,⟨240,5,563⟩,⟨600,3,716⟩]⟩⟩]⟩]
set_option maxHeartbeats 16000000 in
theorem cert07 : coverOK 160000 147500 list07 = true := by
  decide +kernel

end KanePacking.RampCert.Wide
end

/- Source module RampWideCover -/
section
namespace KanePacking.RampCert.Wide

variable {x y H X K : ℝ} {d g G l : ℚ}

lemma cells_sound (z : Mid.Outer x y H X K) (law : Rules x y H) (req : Rows.Required x y H X)
    (s : Slice x y H d g G) (lo : (l:ℝ) < Lam x y H)
    {xs : List Cell} (ok : cellsOK d g G l xs = true) : False := by
  induction xs generalizing l with
  | nil =>
    rw [cellsOK,decide_eq_true_eq] at ok
    have bad : 2750 ≤ (l:ℝ) := by exact_mod_cast ok
    exact lo.not_ge ((range_outer z req).2.2.1.trans bad)
  | cons a rest ih =>
    rw [cellsOK,Bool.and_eq_true] at ok
    by_cases cap : Lam x y H ≤ (a.cap:ℝ)
    · exact cell_sound z law req s lo.le cap ok.1
    have u : ((a.cap:ℚ):ℝ) < Lam x y H := by
      push_cast
      exact lt_of_not_ge cap
    exact ih u ok.2

lemma block_sound (z : Mid.Outer x y H X K) (law : Rules x y H) (req : Rows.Required x y H X)
    (lo : (d:ℝ) ≤ D x y H)
    {b : Block} (hi : D x y H ≤ ((b.hi:ℚ)/10000:ℚ))
    (ok : blockOK d b = true) : False := by
  simp only [blockOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dp,dg,far,check,pos⟩,more⟩ := ok
  let g : ℚ := (b.hi:ℚ)/10000
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  have h : 1 < (d:ℝ)*h0 := by exact_mod_cast far
  have gp : 0 < (g:ℝ) := p.trans_le (lo.trans hi)
  obtain ⟨head,reach⟩ := cost_log check pos gp
  have s : Slice x y H d g (bound g b.code) := ⟨p,lo,hi,h,head,reach⟩
  exact cells_sound z law req s (l:=(57:ℚ)) (by norm_num; exact z.strong) more

lemma covered (z : Mid.Outer x y H X K) (law : Rules x y H) (req : Rows.Required x y H X)
    {a b : ℕ} {xs : List Block} (ok : coverOK b a xs = true)
    (lo : (((a:ℚ)/10000:ℚ):ℝ) < D x y H) : (((b:ℚ)/10000:ℚ):ℝ) < D x y H := by
  induction xs generalizing a with
  | nil =>
    rw [coverOK,decide_eq_true_eq] at ok
    apply lt_of_le_of_lt _ lo
    push_cast
    gcongr
  | cons f rest ih =>
    rw [coverOK,Bool.and_eq_true] at ok
    apply ih ok.2
    exact lt_of_not_ge (fun h => block_sound z law req lo.le h ok.1)

theorem exclude (z : Mid.Outer x y H X K) (req : Rows.Required x y H X)
    (law : Rules x y H) : False := by
  have h : (((2:ℚ)/10000:ℚ):ℝ) < D x y H := by norm_num;linarith only [(range_outer z req).1]
  have h0 := covered z law req cert00 h
  have h1 := covered z law req cert01 h0
  have h2 := covered z law req cert02 h1
  have h3 := covered z law req cert03 h2
  have h4 := covered z law req cert04 h3
  have h5 := covered z law req cert05 h4
  have h6 := covered z law req cert06 h5
  have h7 := covered z law req cert07 h6
  norm_num at h7
  exact h7.not_ge (range_outer z req).2.1

end KanePacking.RampCert.Wide
end

/- Source module CombineFinite -/
section
namespace KanePacking
open Real

/-- Finite part of the unsplit-product exclusion. -/
theorem combine_finite
    (early : PrimeEntries) (late : LargeEntries) (law : ∀ x y H : ℝ, RampCert.Rules x y H) :
    ∀ a c u w : ℕ, 0 < a → 256 ≤ c-a → c-a ≤ 8500000 →
      c ≤ u → 4 ≤ w-u → w-u+2 ≤ c-a →
      w < 2*u → w < 2*c^(Nat.log 2 (c-a)+1) →
      4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
      c.descFactorial (c-a) ≠ w.descFactorial (w-u) :=
  combine_local (fun z req rules => RampCert.Wide.exclude z req rules) early late law

end KanePacking
end

/- Source module TailClosed -/
section
namespace KanePacking
open Real

theorem all_rules (x y H : ℝ) : RampCert.Rules x y H :=
  RampCert.scale_rules Centered.single Centered.split

theorem below_cap (early : PrimeEntries) (late : LargeEntries) :
    ∀ a c u w : ℕ, 0 < a → 256 ≤ c-a → c-a ≤ 8500000 →
      c ≤ u → 4 ≤ w-u → w-u+2 ≤ c-a →
      w < 2*u → w < 2*c^(Nat.log 2 (c-a)+1) →
      4*((a:ℝ)+1)*log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
      c.descFactorial (c-a) ≠ w.descFactorial (w-u) :=
  combine_finite early late all_rules

end KanePacking
end

open KanePacking Real

theorem OMA.solution : OMA.R_oeis_a108069_R2_H3_R3.H3 := by
  intro a c u w pa entry cap cu sh gap cube wh lag tail eq
  have hs : w-u ≤ c-a := by omega
  by_cases midrange : c-a ≤ 262144
  · exact Mid.joined pa entry midrange cu sh gap (lag midrange) wh cube eq (all_rules _ _ _)
  have large := lt_of_not_ge midrange
  obtain ⟨steps,height⟩ := tail large
  have z := Mid.outer_midpoint pa large.le cap cu gap steps height cube eq
  have hm : ((c-a:ℕ):ℝ) ≤ M (mid a c) (mid u w) := by linarith only [z.base,z.gap]
  have req := Rows.required pa (show c = a+(c-a) by omega) entry.le cu
    (by omega : u < w) hs cube eq hm
  exact RampCert.Wide.exclude z req (all_rules _ _ _)
