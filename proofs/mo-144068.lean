import OMAStatements.S_mo_144068

-- Problem: Maximum of a sequence of n positive random variables where variance is an increasing function of n
-- Upstream: formal-conjectures statements/mo-144068.lean:0 (declaration OMA.S_mo_144068.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: mu = 1, T = 1, nu_n = (1 - p_n) dirac(1/2) + p_n dirac(n + 3/2) with p_n = 1/(2n+2).
-- Mean 1, variance >= n/4 -> infinity, T = o(variance), but nu_n(Iic 1) = 1 - p_n and
-- (1 - p_n)^n >= 1 - n p_n >= 1/2 (Bernoulli), so 1 - nu_n(Iic 1)^n <= 1/2 never tends to 1.

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144068.main) := by
  intro h
  -- weights, measures and variances of the counterexample
  set p : ℕ → ℝ := fun n => 1 / (2 * (n : ℝ) + 2) with hp
  set ν : ℕ → Measure ℝ := fun n =>
    ENNReal.ofReal (1 - p n) • Measure.dirac (1 / 2 : ℝ) +
      ENNReal.ofReal (p n) • Measure.dirac ((n : ℝ) + 3 / 2) with hν
  set σ : ℕ → ℝ := fun n => (1 - p n) * (1 / 4) + p n * ((n : ℝ) + 1 / 2) ^ 2 with hσ
  have hp0 : ∀ n, 0 < p n := by
    intro n
    simp only [hp]
    positivity
  have hp1 : ∀ n, p n ≤ 1 / 2 := by
    intro n
    simp only [hp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpn : ∀ n : ℕ, (n : ℝ) * p n ≤ 1 / 2 := by
    intro n
    simp only [hp]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpn1 : ∀ n : ℕ, ((n : ℝ) + 1) * p n = 1 / 2 := by
    intro n
    simp only [hp]
    have : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  -- integrals against ν n
  have hI : ∀ (n : ℕ) (f : ℝ → ℝ), Integrable f (ν n) ∧
      ∫ x, f x ∂(ν n) = (1 - p n) * f (1 / 2) + p n * f ((n : ℝ) + 3 / 2) := by
    intro n f
    have i1 : Integrable f (ENNReal.ofReal (1 - p n) • Measure.dirac (1 / 2 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have i2 : Integrable f (ENNReal.ofReal (p n) • Measure.dirac ((n : ℝ) + 3 / 2)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨i1.add_measure i2, ?_⟩
    simp only [hν]
    rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith [hp1 n]), ENNReal.toReal_ofReal (hp0 n).le]
    simp [smul_eq_mul]
  have hσtop : Tendsto σ atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => (n : ℝ) / 4) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono (fun n => ?_) hlin
    simp only [hσ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := hpn1 n
    have h2 := hp0 n
    have h3 := hp1 n
    have e : p n * ((n : ℝ) + 1 / 2) ^ 2 = ((n : ℝ) + 1) * p n * ((n : ℝ) + 1) - ((n : ℝ) + 1) * p n
        + p n / 4 := by ring
    rw [e, h1]
    nlinarith
  have hT : (fun _ : ℕ => (1 : ℝ)) =o[atTop] σ := by
    rw [Asymptotics.isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp hσtop
  have key := h 1 one_pos σ (fun _ => 1) hσtop hT ν
    (by
      intro n
      refine ⟨?_⟩
      simp only [hν]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← ENNReal.ofReal_add (by linarith [hp1 n]) (hp0 n).le]
      simp)
    (by
      intro n
      simp only [hν]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
      have a1 : (1 / 2 : ℝ) ∉ Set.Iic (0 : ℝ) := by
        simp
      have a2 : ((n : ℝ) + 3 / 2) ∉ Set.Iic (0 : ℝ) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simp only [Set.mem_Iic, not_le]
        linarith
      simp [a1, a2])
    (by
      intro n
      obtain ⟨i, e⟩ := hI n (fun x => x)
      refine ⟨i, ?_⟩
      rw [e]
      have h1 := hpn1 n
      linear_combination h1)
    (by
      intro n
      obtain ⟨i, _⟩ := hI n (fun x => x ^ 2)
      obtain ⟨_, e⟩ := hI n (fun x => (x - 1) ^ 2)
      refine ⟨i, ?_⟩
      rw [e]
      simp only [hσ]
      ring)
  -- the probability of not exceeding the threshold is 1 - p n
  have hval : ∀ n, (ν n (Set.Iic ((fun _ : ℕ => (1 : ℝ)) n))).toReal = 1 - p n := by
    intro n
    simp only [hν]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    have a1 : (1 / 2 : ℝ) ∈ Set.Iic (1 : ℝ) := by
      simp only [Set.mem_Iic]
      norm_num
    have a2 : ((n : ℝ) + 3 / 2) ∉ Set.Iic (1 : ℝ) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [Set.mem_Iic, not_le]
      linarith
    simp only [Set.indicator_of_mem a1, Set.indicator_of_notMem a2, Pi.one_apply, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_ofReal (by linarith [hp1 n])
  have hev : ∀ᶠ n in atTop, (1 / 2 : ℝ) < 1 - (ν n (Set.Iic ((fun _ : ℕ => (1 : ℝ)) n))).toReal ^ n :=
    (tendsto_order.1 key).1 (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := hev.exists
  rw [hval n] at hn
  have hb : 1 + (n : ℝ) * (-(p n)) ≤ (1 + -(p n)) ^ n :=
    one_add_mul_le_pow (by linarith [hp1 n]) n
  have h2 := hpn n
  have e : (1 - p n) ^ n = (1 + -(p n)) ^ n := by ring_nf
  rw [e] at hn
  nlinarith
