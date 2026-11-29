import OMAStatements.S_mo_273729

-- Problem: A question on probability measure on the unit ball of Banach spaces
-- Upstream: formal-conjectures statements/mo-273729.lean:0 (declaration OMA.S_mo_273729.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: X = R x R with the sup norm, functionals (x1 + x2)/2 and (x1 - x2)/2 (all others 0).
-- Then sum |xs n x| = max(|x1|, |x2|) = ||x||, but any functional phi of norm <= 1 has
-- |phi(1,0)| + |phi(0,1)| <= 1, so the two integrals for x = (1,0) and x = (0,1) cannot both be >= 1.

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273729.main) := by
  intro h
  letI : MeasurableSpace ((ℝ × ℝ) →L[ℝ] ℝ) := borel _
  haveI : BorelSpace ((ℝ × ℝ) →L[ℝ] ℝ) := ⟨rfl⟩
  set A : (ℝ × ℝ) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) with hA
  set B : (ℝ × ℝ) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) with hB
  set xs : ℕ → (ℝ × ℝ) →L[ℝ] ℝ := fun n => if n = 0 then A else if n = 1 then B else 0 with hxs
  have hzero : ∀ x : ℝ × ℝ, ∀ n ∉ ({0, 1} : Finset ℕ), |xs n x| = 0 := by
    intro x n hn
    have h0 : n ≠ 0 := by
      intro h0; apply hn; simp [h0]
    have h1 : n ≠ 1 := by
      intro h1; apply hn; simp [h1]
    simp [hxs, h0, h1]
  have hsum : ∀ x : ℝ × ℝ, ∑' n, |xs n x| = |x.1 + x.2| / 2 + |x.1 - x.2| / 2 := by
    intro x
    rw [tsum_eq_sum (hzero x), Finset.sum_pair (by norm_num)]
    have e0 : xs 0 x = (x.1 + x.2) / 2 := by
      simp [hxs, hA]
      ring
    have e1 : xs 1 x = (x.1 - x.2) / 2 := by
      simp [hxs, hB]
      ring
    rw [e0, e1, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have key := h (ℝ × ℝ) xs (by
    intro x
    refine ⟨summable_of_ne_finset_zero (hzero x), ?_⟩
    rw [hsum x, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := le_max_left |x.1| |x.2|
    have h2 := le_max_right |x.1| |x.2|
    have h3 := le_abs_self x.1
    have h4 := neg_abs_le x.1
    have h5 := le_abs_self x.2
    have h6 := neg_abs_le x.2
    rcases abs_cases (x.1 + x.2) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (x.1 - x.2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1, e2] <;> linarith)
  obtain ⟨μ, hμ, hball, hint⟩ := key
  have hae : ∀ᵐ φ ∂μ, φ ∈ Metric.closedBall (0 : (ℝ × ℝ) →L[ℝ] ℝ) 1 := mem_ae_iff.mpr hball
  -- the two test vectors
  have i1 := hint (1, 0)
  have i2 := hint (0, 1)
  rw [hsum] at i1 i2
  norm_num at i1 i2
  -- pointwise bound on the unit ball
  have hpt : ∀ φ : (ℝ × ℝ) →L[ℝ] ℝ, ‖φ‖ ≤ 1 → |φ (1, 0)| + |φ (0, 1)| ≤ 1 := by
    intro φ hφ
    have b : ∀ x : ℝ × ℝ, ‖x‖ ≤ 1 → φ x ≤ 1 := by
      intro x hx
      calc φ x ≤ ‖φ x‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hφ hx (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have n1 : ‖((1 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have n2 : ‖((1 : ℝ), (-1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have n3 : ‖((-1 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have n4 : ‖((-1 : ℝ), (-1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have e1 : φ (1, 1) = φ (1, 0) + φ (0, 1) := by
      rw [← map_add]; simp
    have e2 : φ (1, -1) = φ (1, 0) - φ (0, 1) := by
      rw [← map_sub]; simp
    have e3 : φ (-1, 1) = -φ (1, 0) + φ (0, 1) := by
      rw [← map_neg, ← map_add]; simp
    have e4 : φ (-1, -1) = -φ (1, 0) - φ (0, 1) := by
      rw [← map_neg, ← map_sub]; simp
    have b1 := b _ n1
    have b2 := b _ n2
    have b3 := b _ n3
    have b4 := b _ n4
    rw [e1] at b1
    rw [e2] at b2
    rw [e3] at b3
    rw [e4] at b4
    rcases abs_cases (φ (1, 0)) with ⟨q1, _⟩ | ⟨q1, _⟩ <;>
      rcases abs_cases (φ (0, 1)) with ⟨q2, _⟩ | ⟨q2, _⟩ <;>
      rw [q1, q2] <;> linarith
  have hcont : ∀ x : ℝ × ℝ, Continuous (fun φ : (ℝ × ℝ) →L[ℝ] ℝ => |φ x|) := by
    intro x
    exact (ContinuousLinearMap.apply ℝ ℝ x).continuous.abs
  have hbd : ∀ᵐ φ ∂μ, |φ (1, 0)| + |φ (0, 1)| ≤ 1 := by
    filter_upwards [hae] with φ hφ
    exact hpt φ (by simpa using hφ)
  have hint1 : Integrable (fun φ : (ℝ × ℝ) →L[ℝ] ℝ => |φ (1, 0)|) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hcont _).aestronglyMeasurable ?_
    filter_upwards [hbd] with φ hφ
    rw [Real.norm_eq_abs, abs_abs]
    linarith [abs_nonneg (φ (0, 1))]
  have hint2 : Integrable (fun φ : (ℝ × ℝ) →L[ℝ] ℝ => |φ (0, 1)|) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hcont _).aestronglyMeasurable ?_
    filter_upwards [hbd] with φ hφ
    rw [Real.norm_eq_abs, abs_abs]
    linarith [abs_nonneg (φ (1, 0))]
  have hle : ∫ φ, (|φ (1, 0)| + |φ (0, 1)|) ∂μ ≤ ∫ _φ, (1 : ℝ) ∂μ :=
    integral_mono_ae (hint1.add hint2) (integrable_const _) hbd
  rw [integral_add hint1 hint2] at hle
  simp at hle
  linarith
