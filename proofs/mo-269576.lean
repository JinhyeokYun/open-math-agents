import OMAStatements.S_mo_269576

-- Problem: Characterization of nets with no convergent subnets in Banach spaces
-- Upstream: formal-conjectures statements/mo-269576.lean:0 (declaration OMA.S_mo_269576.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: by the Riesz lemma every infinite-dimensional normed space has a sequence of norm
-- at most R with pairwise distances at least 1; it has no cluster point, yet the liminf of its
-- norms is at most R, so the proposed characterization fails in every such space.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269576.main) := by
  rintro ⟨X, i1, i2, i3, hinf, h⟩
  obtain ⟨R, f, hR, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hinf
  have key := (h ℕ f).mp ?_
  · have hle : Filter.liminf (fun i => (‖f i‖₊ : ENNReal)) Filter.atTop ≤ (R.toNNReal : ENNReal) := by
      apply Filter.liminf_le_of_frequently_le'
      apply Filter.Frequently.of_forall
      intro n
      apply ENNReal.coe_le_coe.mpr
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal R (by linarith), coe_nnnorm]
      exact hfR n
    rw [key] at hle
    exact ENNReal.coe_ne_top (top_le_iff.mp hle)
  · rintro ⟨y, hy⟩
    have hfreq := hy.frequently (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨m, hm⟩ := hfreq.exists
    obtain ⟨n, hn, hmn⟩ := (Filter.frequently_atTop.mp hfreq) (m + 1)
    have hne : m ≠ n := by omega
    have h1 := hsep hne
    have h2 : ‖f m - f n‖ < 1 := by
      have e1 := Metric.mem_ball.mp hm
      have e2 := Metric.mem_ball'.mp hmn
      calc ‖f m - f n‖ = dist (f m) (f n) := (dist_eq_norm _ _).symm
        _ ≤ dist (f m) y + dist y (f n) := dist_triangle _ _ _
        _ < 1 := by linarith
    linarith
