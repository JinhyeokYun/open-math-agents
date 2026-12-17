import OMAReductions.R_Erdos727_erdos_727_R3

-- Step Erdos727.erdos_727.R3.H2
-- Credit: @JinhyeokYun
-- Source: Elias, https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5
/-!
Finite arithmetic transfer motivated by the endpoint in the proof of Erdős 396.
For small primes, reflect the even-length product modulo a high prime power
dividing t + 1. A larger prime dividing a factor of (t)_k cannot divide any of
the intervening odd factors. For every other prime a binomial identity suffices.
-/

namespace Transfer727
open Nat Finset

private lemma nonzero {r x : ℕ} (h : r ≤ x) : x.descFactorial r ≠ 0 :=
  fun e => (Nat.not_lt_of_ge h) (Nat.descFactorial_eq_zero_iff_lt.mp e)

private lemma binom_id (t : ℕ) : t.centralBinom * t.factorial ^ 2 = (2 * t).factorial := by
  rw [pow_two, ← mul_assoc, centralBinom_eq_two_mul_choose]
  simpa only [show 2 * t - t = t by omega] using
    Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)

private lemma ratio {t k : ℕ} (h : k ≤ t) :
    (2 * t).descFactorial (2 * k) * (t - k).centralBinom =
      t.centralBinom * t.descFactorial k ^ 2 := by
  have a := Nat.factorial_mul_descFactorial (show 2 * k ≤ 2 * t by omega)
  rw [show 2 * t - 2 * k = 2 * (t - k) by omega] at a
  apply Nat.mul_right_cancel (pow_pos (Nat.factorial_pos (t - k)) 2)
  calc
    _ = ((t - k).centralBinom * (t - k).factorial ^ 2) *
        (2 * t).descFactorial (2 * k) := by ring
    _ = t.centralBinom * ((t - k).factorial * t.descFactorial k) ^ 2 := by
      rw [binom_id, a, Nat.factorial_mul_descFactorial h, binom_id]
    _ = _ := by ring

/-- When d divides t + 1, the product of the last 2k factors ending at
2t is congruent to (2k+1)! modulo d. Multiplying in pairs removes the sign. -/
private lemma reflect {t k d : ℕ} (h : k ≤ t) (hd : d ∣ t + 1) :
    (((2 * t).descFactorial (2 * k) : ℕ) : ZMod d) = ((2 * k + 1).factorial : ZMod d) := by
  have ht : (t : ZMod d) = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_one] at hh
    exact eq_neg_of_add_eq_zero_left hh
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      descFactorial_succ, descFactorial_succ, factorial_succ, factorial_succ,
      Nat.cast_mul, Nat.cast_mul, ih (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    rw [ht]
    ring

/-- The prime factors of the falling factorial at t cannot also occur
at any of the odd positions in the doubled interval when p > 2k. -/
private lemma large {t k p : ℕ} (h : k ≤ t) (hp : p.Prime)
    (hp' : 2 * k < p) (hdiv : p ∣ t.descFactorial k) :
    ((2 * t).descFactorial (2 * k)).factorization p = (t.descFactorial k).factorization p := by
  have hit (r : ℕ) (hr : p ∣ t.descFactorial r) : ∃ i < r, p ∣ t - i := by
    induction r with
    | zero => exact (hp.not_dvd_one (by simpa using hr)).elim
    | succ r ih =>
      rw [descFactorial_succ] at hr
      rcases hp.dvd_mul.mp hr with hnew | hold
      · exact ⟨r, by omega, hnew⟩
      obtain ⟨i, hi, hd⟩ := ih hold
      exact ⟨i, by omega, hd⟩
  obtain ⟨i, hi', hd⟩ := hit k hdiv
  have heven : p ∣ 2 * (t - i) := dvd_mul_of_dvd_right hd _
  have htwo : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have odd (j : ℕ) (hj : j < k) : ¬ p ∣ 2 * t - (2 * j + 1) := by
    intro hodd
    by_cases hij : i ≤ j
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub heven hodd)
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub hodd heven)
  suffices u : ∀ r ≤ k, ((2 * t).descFactorial (2 * r)).factorization p =
      (t.descFactorial r).factorization p from u k le_rfl
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    have ho := odd r (by omega)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, descFactorial_succ, descFactorial_succ,
      descFactorial_succ, show 2 * t - 2 * r = 2 * (t - r) by omega,
      Nat.factorization_mul (by omega) (mul_ne_zero (by omega) (nonzero (by omega))),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ho,
      Nat.factorization_mul (by omega) (nonzero (by omega)), Finsupp.add_apply,
      Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd htwo, ih (by omega),
      Nat.factorization_mul (by omega) (nonzero (by omega)), Finsupp.add_apply,
      zero_add, zero_add]

/-- A local, finite transfer. No estimates for the size or the count of
the good endpoints are necessary. -/
theorem doubled {k t : ℕ} (h : k ≤ t) (hback : t.descFactorial k ∣ t.centralBinom)
    (hlow : ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      p ^ ((2 * k + 1).factorial.factorization p + 1) ∣ t + 1) :
    (2 * t).descFactorial (2 * k) ∣ t.centralBinom := by
  have hd := nonzero (show 2 * k ≤ 2 * t by omega)
  have hb := centralBinom_ne_zero t
  apply (Nat.factorization_prime_le_iff_dvd hd hb).mp
  intro p hp
  by_cases hsmall : p ≤ 2 * k
  · let v := (2 * k + 1).factorial.factorization p
    have hx : p ^ (v + 1) ∣ t + 1 := hlow p hp hsmall
    have hmax : v + 1 ≤ t.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization hb).mp (hx.trans (Nat.succ_dvd_centralBinom _))
    by_contra! hbad
    have hy : p ^ (v + 1) ∣ (2 * t).descFactorial (2 * k) :=
      (hp.pow_dvd_iff_le_factorization hd).mpr (by omega)
    have hz : p ^ (v + 1) ∣ (2 * k + 1).factorial := by
      rw [← ZMod.natCast_eq_zero_iff, ← reflect h hx, ZMod.natCast_eq_zero_iff]
      exact hy
    exact Nat.not_succ_le_self v ((hp.pow_dvd_iff_le_factorization (factorial_ne_zero _)).mp hz)
  by_cases hdiv : p ∣ t.descFactorial k
  · rw [large h hp (by omega) hdiv]
    exact (Nat.factorization_le_iff_dvd (nonzero h) hb).mpr hback p
  · have hsq : ¬ p ∣ t.descFactorial k ^ 2 := fun hsq => hdiv (hp.dvd_of_dvd_pow hsq)
    have hmul : (2 * t).descFactorial (2 * k) ∣ t.centralBinom * t.descFactorial k ^ 2 :=
      ⟨(t - k).centralBinom, (ratio h).symm⟩
    have hn := pow_ne_zero 2 (nonzero h)
    have u := (Nat.factorization_le_iff_dvd hd (mul_ne_zero hb hn)).mpr hmul p
    rwa [Nat.factorization_mul hb hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hsq,
      add_zero] at u

end Transfer727

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R3.H2 :=
  fun _ _ => Transfer727.doubled
