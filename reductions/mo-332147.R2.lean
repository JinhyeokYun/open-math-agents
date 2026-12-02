import OMAStatements.S_mo_332147

/-!
A common prime for both prescribed signs is a single Frobenius class in a
quadratic or biquadratic field. The second hypothesis is the dyadic
specialization of Grenié and Molteni, Corollary 1.2, with the degree at most
four and the discriminant at most 256 n². The finite first hypothesis excludes
the four failures of the stronger common-prime assertion.
-/

namespace OMA.R_mo_332147_R2
open Real MeasureTheory

def H1 : Prop :=
  let joint (n p : ℕ) : Prop :=
    p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (-(n:ℤ)) p = -1 ∧ jacobiSym (2*(n:ℤ)) p = 1
  ∀ n : ℕ, 6 < n → n < 2^20 → n ≠ 9 → n ≠ 10 → n ≠ 14 → n ≠ 47 →
  ∃ p, joint n p

def H2 : Prop :=
  let jointCount (n : ℕ) : ℕ :=
    ((Finset.Ioo n (2*n)).filter (fun p => p.Prime ∧
      jacobiSym (-(n:ℤ)) p = -1 ∧ jacobiSym (2*(n:ℤ)) p = 1)).card
  let degree (n : ℕ) : ℝ := if (2*n).sqrt ^ 2 = 2*n then 2 else 4
  let error (x D degree : ℝ) : ℝ :=
    √x * ((1/(2*π) + 3/log x) * log D + (log x/(8*π) + 1/(4*π) + 6/log x) * degree)
  ∀ n : ℕ, 2^20 ≤ n →
  |degree n * (jointCount n:ℝ) - ∫ t in (n:ℝ)..2*n, (Real.log t)⁻¹| ≤
    error n (256*(n:ℝ)^2) 4 + error (2*n) (256*(n:ℝ)^2) 4

theorem main : H1 → H2 → type_of% @OMA.S_mo_332147.main := by
  intro finite_part prime_count
  let joint (n p : ℕ) : Prop :=
    p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (-(n:ℤ)) p = -1 ∧ jacobiSym (2*(n:ℤ)) p = 1
  let jointCount (n : ℕ) : ℕ :=
    ((Finset.Ioo n (2*n)).filter (fun p => p.Prime ∧
      jacobiSym (-(n:ℤ)) p = -1 ∧ jacobiSym (2*(n:ℤ)) p = 1)).card
  let degree (n : ℕ) : ℝ := if (2*n).sqrt ^ 2 = 2*n then 2 else 4
  let error (x D degree : ℝ) : ℝ :=
    √x * ((1/(2*π) + 3/log x) * log D + (log x/(8*π) + 1/(4*π) + 6/log x) * degree)
  have log_bounds {n : ℝ} (hn : 2^20 ≤ n) :
      40/3 ≤ log n ∧ log 2 ≤ log n/20 ∧ 4*(log n)^2 < √n := by
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2^20) hn
    rw [Real.log_pow] at hlog
    have hmin := Real.log_two_gt_d9
    refine ⟨by norm_num at hlog ⊢; linarith, by norm_num at hlog ⊢; linarith, ?_⟩
    let t : ℝ := √(√(n/2^20))
    have ht : 1 ≤ t := by
      dsimp [t]
      apply Real.one_le_sqrt.mpr
      apply Real.one_le_sqrt.mpr
      rw [le_div_iff₀ (by norm_num : 0 < (2:ℝ)^20)]
      linarith
    have ht0 : 0 < t := by linarith
    have ht2 : t^2 = √(n/2^20) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have ht4 : (t^2)^2 = n/2^20 := by rw [ht2, Real.sq_sqrt (by positivity)]
    have hn' : n = 2^20 * t^4 := by
      calc n = 2^20 * (t^2)^2 := by linarith [ht4]
           _ = _ := by ring
    have hl : log n ≤ 14*t := by
      rw [hn', Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos ht0]
    have he : √n = 1024*t^2 := by
      apply (Real.sqrt_eq_iff_eq_sq hn0.le (by positivity)).mpr
      rw [hn']
      ring
    rw [he]
    have hs := sq_le_sq' (by linarith [Real.log_nonneg (by linarith : 1 ≤ n)] : -(14*t) ≤ log n) hl
    nlinarith [sq_pos_of_pos ht0]

  have error_le {n x D degree : ℝ} (hn : 2^20 ≤ n) (hlo : n ≤ x) (hhi : x ≤ 2*n)
      (hD : 1 ≤ D) (hdisc : D ≤ 256*n^2) (_hdeg : 0 ≤ degree) (hdeg' : degree ≤ 4) :
      error x D degree ≤ √x * (3/2 * log n) := by
    obtain ⟨hL,h2,_⟩ := log_bounds hn
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have hx0 : 0 < x := hn0.trans_le hlo
    have hlo' := Real.log_le_log hn0 hlo
    have hhi' := Real.log_le_log hx0 hhi
    rw [Real.log_mul (by norm_num) hn0.ne'] at hhi'
    have hd := Real.log_le_log (by linarith : 0 < D) hdisc
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at hd
    norm_num at hd
    have hd' : log D ≤ 12/5 * log n := by linarith
    have hD0 := Real.log_nonneg hD
    have hxlog : 0 < log x := by linarith
    have pi3 := Real.pi_gt_three
    have h1 : (1:ℝ)/(2*π) ≤ 1/6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2' : (1:ℝ)/(4*π) ≤ 1/12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : log x / (8*π) ≤ 21/480 * log n := by
      calc
        _ ≤ log x / 24 := by
          apply div_le_div_of_nonneg_left hxlog.le (by norm_num)
          linarith
        _ ≤ _ := by linarith
    have h4 : 3/log x * log D ≤ 36/5 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hxlog]
      linarith
    have h5 : 6/log x ≤ 9/20 := by
      rw [div_le_iff₀ hxlog]
      linarith
    have h6 : (1/(2*π)) * log D ≤ 2/5 * log n :=
      (mul_le_mul_of_nonneg_right h1 hD0).trans (by linarith)
    have hxterm : 0 ≤ log x/(8*π) + 1/(4*π) + 6/log x := by positivity
    unfold error
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [add_mul]
    have h7 := mul_le_mul_of_nonneg_left hdeg' hxterm
    linarith


  have dyadic_gap {n D degree : ℝ} (hn : 2^20 ≤ n)
      (hD : 1 ≤ D) (hdisc : D ≤ 256*n^2) (hdeg : 0 ≤ degree) (hdeg' : degree ≤ 4) :
      error n D degree + error (2*n) D degree < n / log (2*n) := by
    have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    obtain ⟨hL,h2,h4⟩ := log_bounds hn
    have e1 := error_le hn (le_refl _) (by linarith : n ≤ 2*n) hD hdisc hdeg hdeg'
    have e2 := error_le hn (by linarith : n ≤ 2*n) (le_refl _) hD hdisc hdeg hdeg'
    have hs : √(2*n) ≤ (3/2)*√n := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hb := mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 3/2*log n)
    have e : error n D degree + error (2*n) D degree ≤ 15/4*√n*log n := by
      linarith
    have hnlog : 0 < log (2*n) := by rw [Real.log_mul (by norm_num) hn0.ne']; linarith [Real.log_two_gt_d9]
    rw [lt_div_iff₀ hnlog]
    have hl : log (2*n) ≤ 21/20*log n := by rw [Real.log_mul (by norm_num) hn0.ne']; linarith
    have bound := mul_le_mul e hl hnlog.le
        (by have := Real.sqrt_nonneg n; positivity : 0 ≤ 15/4*√n*log n)
    have hh := mul_lt_mul_of_pos_left h4 (Real.sqrt_pos.mpr hn0)
    have hsq := Real.sq_sqrt hn0.le
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sq_nonneg (log n))]
  have integral_lower {x : ℝ} (hx : 1 < x) :
      x/log (2*x) ≤ ∫ t in x..2*x, (Real.log t)⁻¹ := by
    have hx0 : 0 < x := by linarith
    have hle : x ≤ 2*x := by linarith
    have hc : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.uIcc x (2*x)) := by
      rw [Set.uIcc_of_le hle]
      apply ContinuousOn.inv₀
      · exact Real.continuousOn_log.mono (fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact (hx0.trans_le ht.1).ne')
      · intro t ht
        exact (Real.log_pos (hx.trans_le ht.1)).ne'
    calc
      x/log (2*x) = ∫ _ in x..2*x, (Real.log (2*x))⁻¹ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
        congr 1
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hle intervalIntegrable_const hc.intervalIntegrable
        (fun t ht => inv_anti₀ (Real.log_pos (hx.trans_le ht.1)) (Real.log_le_log (hx0.trans_le ht.1) ht.2))

  have large_joint (prime_count : H2) {n : ℕ} (hn : 2^20 ≤ n) : ∃ p, joint n p := by
    have hnr : (2:ℝ)^20 ≤ (n:ℝ) := by exact_mod_cast hn
    have hx : 1 < (n:ℝ) := lt_of_lt_of_le (by norm_num) hnr
    have hD : 1 ≤ 256*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    have gap := dyadic_gap hnr hD (le_refl _) (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) ≤ 4)
    have h : -(error n (256*(n:ℝ)^2) 4 + error (2*n) (256*(n:ℝ)^2) 4) ≤
        degree n * (jointCount n:ℝ) - ∫ t in (n:ℝ)..2*n, (Real.log t)⁻¹ :=
      (abs_le.mp (prime_count n hn)).1
    have low := integral_lower hx
    have hnz : jointCount n ≠ 0 := by
      intro zero
      rw [zero] at h
      push_cast at h
      linarith
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
    obtain ⟨hr, hprime, hneg, hpos⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn,hnp⟩ := Finset.mem_Ioo.mp hr
    exact ⟨p,hprime,hpn,hnp,hneg,hpos⟩
  have all_joint (n : ℕ) (h : 6 < n) (h9 : n ≠ 9) (h10 : n ≠ 10) (h14 : n ≠ 14)
      (h47 : n ≠ 47) : ∃ p, joint n p := by
    by_cases hn : n < 2^20
    · exact finite_part n h hn h9 h10 h14 h47
    · exact large_joint prime_count (Nat.le_of_not_gt hn)
  constructor
  · intro n hn
    by_cases h9 : n = 9
    · subst n; exact ⟨11, by norm_num⟩
    by_cases h10 : n = 10
    · subst n; exact ⟨17, by norm_num⟩
    by_cases h14 : n = 14
    · subst n; exact ⟨17, by norm_num⟩
    by_cases h47 : n = 47
    · subst n; exact ⟨67, by norm_num⟩
    obtain ⟨p,hp,lo,hi,neg,_⟩ := all_joint n hn h9 h10 h14 h47
    exact ⟨p,hp,lo,hi,neg⟩
  · intro n hn
    by_cases h6 : n = 6
    · subst n; exact ⟨11, by norm_num⟩
    by_cases h9 : n = 9
    · subst n; exact ⟨17, by norm_num⟩
    by_cases h10 : n = 10
    · subst n; exact ⟨11, by norm_num⟩
    by_cases h14 : n = 14
    · subst n; exact ⟨19, by norm_num⟩
    by_cases h47 : n = 47
    · subst n; exact ⟨59, by norm_num⟩
    obtain ⟨p,hp,lo,hi,_,pos⟩ := all_joint n (by omega) h9 h10 h14 h47
    exact ⟨p,hp,lo,hi,pos⟩

end OMA.R_mo_332147_R2
