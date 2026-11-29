import OMAStatements.S_mo_212975

-- Problem: Rank-nullity theorem for finite von Neumann algebras
-- Upstream: formal-conjectures statements/mo-212975.lean:0 (declaration OMA.S_mo_212975.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof (T is an arbitrary linear map in the formal statement). H = C^2 with orthonormal basis
-- b0, b1; M = commutant of the projection onto b0 (the diagonal operators); the trace is
-- tr x = 9/25 <b0, x b0> + 16/25 <b1, x b1>, a faithful normal tracial state on M.
-- Take p = 1 and T v = <b0, v> b1: its image and its kernel are both the line of b1 = range of
-- q = projection onto b1, and tr 1 = 1 while tr q + tr q = 32/25.

open scoped InnerProductSpace


namespace OMA.S_mo_212975.Cx

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The rank one projection onto the line of a vector `u`. -/
noncomputable def proj (u : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight u

lemma proj_apply (u v : H) : proj u v = ⟪u, v⟫_ℂ • u := by
  simp [proj]

lemma star_proj (u : H) : star (proj u) = proj u := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [proj_apply, proj_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- The weighted trace. -/
noncomputable def tr (b : OrthonormalBasis (Fin 2) ℂ H) (x : H →L[ℂ] H) : ℂ :=
  (9 / 25 : ℂ) * ⟪b 0, x (b 0)⟫_ℂ + (16 / 25 : ℂ) * ⟪b 1, x (b 1)⟫_ℂ

/-- The commutant of the first coordinate projection. -/
noncomputable def M (b : OrthonormalBasis (Fin 2) ℂ H) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ ({proj (b 0)} : Set (H →L[ℂ] H))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

lemma mem_M (b : OrthonormalBasis (Fin 2) ℂ H) (x : H →L[ℂ] H) :
    x ∈ M b ↔ proj (b 0) * x = x * proj (b 0) := by
  have h : x ∈ M b ↔ x ∈ StarSubalgebra.centralizer ℂ ({proj (b 0)} : Set (H →L[ℂ] H)) := Iff.rfl
  rw [h, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro hx
    exact (hx _ rfl).1
  · intro hx g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [star_proj]
    exact ⟨hx, hx⟩

variable (b : OrthonormalBasis (Fin 2) ℂ H)

lemma h00 : ⟪b 0, b 0⟫_ℂ = 1 := by simp [b.inner_eq_ite]
lemma h11 : ⟪b 1, b 1⟫_ℂ = 1 := by simp [b.inner_eq_ite]
lemma h01 : ⟪b 0, b 1⟫_ℂ = 0 := by simp [b.inner_eq_ite]
lemma h10 : ⟪b 1, b 0⟫_ℂ = 0 := by simp [b.inner_eq_ite]

lemma hdec (v : H) : v = ⟪b 0, v⟫_ℂ • b 0 + ⟪b 1, v⟫_ℂ • b 1 := by
  have h := b.sum_repr' v
  rw [Fin.sum_univ_two] at h
  exact h.symm

lemma diag0 (x : H →L[ℂ] H) (hx : x ∈ M b) : x (b 0) = ⟪b 0, x (b 0)⟫_ℂ • b 0 := by
  have hc := (mem_M b x).1 hx
  have h1 : (proj (b 0) * x) (b 0) = (x * proj (b 0)) (b 0) := by rw [hc]
  simp only [ContinuousLinearMap.mul_apply, proj_apply, h00, one_smul] at h1
  exact h1.symm

lemma diag1 (x : H →L[ℂ] H) (hx : x ∈ M b) : x (b 1) = ⟪b 1, x (b 1)⟫_ℂ • b 1 := by
  have hc := (mem_M b x).1 hx
  have h1 : (proj (b 0) * x) (b 1) = (x * proj (b 0)) (b 1) := by rw [hc]
  simp only [ContinuousLinearMap.mul_apply, proj_apply, h01, zero_smul, map_zero] at h1
  have h2 : ⟪b 0, x (b 1)⟫_ℂ = 0 := by
    rcases smul_eq_zero.1 h1 with h | h
    · exact h
    · exfalso
      have := h00 b
      rw [h, inner_zero_left] at this
      exact zero_ne_one this
  have h3 := hdec b (x (b 1))
  rw [h2, zero_smul, zero_add] at h3
  exact h3

lemma tr_starmul (x : H →L[ℂ] H) :
    tr b (star x * x) = (((9 / 25 : ℝ) * ‖x (b 0)‖ ^ 2 + (16 / 25 : ℝ) * ‖x (b 1)‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : ∀ v : H, ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) v
    · rw [Complex.ofReal_im]
      exact inner_self_im (𝕜 := ℂ) v
  unfold tr
  rw [ContinuousLinearMap.star_eq_adjoint]
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right, h0]
  push_cast
  ring

lemma isTrace : IsFaithfulNormalTrace (M b) (tr b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    simp only [tr, ContinuousLinearMap.add_apply, inner_add_right]
    ring
  · intro c x _
    simp only [tr, ContinuousLinearMap.smul_apply, inner_smul_right]
    ring
  · intro x hx y hy
    simp only [tr, ContinuousLinearMap.mul_apply]
    rw [diag0 b y hy, diag1 b y hy, diag0 b x hx, diag1 b x hx]
    simp only [map_smul, inner_smul_right, h00, h11, smul_eq_mul]
    rw [diag0 b y hy, diag1 b y hy, diag0 b x hx, diag1 b x hx]
    simp only [inner_smul_right, h00, h11]
    ring
  · intro x _
    rw [tr_starmul]
    refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re]
    positivity
  · intro x _ hx0
    rw [tr_starmul] at hx0
    have hre : (9 / 25 : ℝ) * ‖x (b 0)‖ ^ 2 + (16 / 25 : ℝ) * ‖x (b 1)‖ ^ 2 = 0 := by
      exact_mod_cast hx0
    have ha : ‖x (b 0)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x (b 0)‖, sq_nonneg ‖x (b 1)‖]
    have hb : ‖x (b 1)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x (b 0)‖, sq_nonneg ‖x (b 1)‖]
    have ha' : x (b 0) = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ha)
    have hb' : x (b 1) = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hb)
    ext v
    rw [hdec b v]
    simp [ha', hb']
  · simp only [tr, ContinuousLinearMap.one_apply, h00, h11]
    norm_num
  · refine ⟨fun k => if k = 0 then (3 / 5 : ℂ) • b 0 else if k = 1 then (4 / 5 : ℂ) • b 1 else 0,
      ?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := {0, 1})
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    · intro x _
      rw [tsum_eq_sum (s := {0, 1})]
      · rw [Finset.sum_pair (by norm_num)]
        simp only [tr, if_true, one_ne_zero, if_false, map_smul, inner_smul_left,
          inner_smul_right]
        simp only [map_div₀, map_ofNat]
        ring
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]

end OMA.S_mo_212975.Cx

open OMA.S_mo_212975 OMA.S_mo_212975.Cx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212975.main) := by
  intro h
  let b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := EuclideanSpace.basisFun (Fin 2) ℂ
  have hP2mem : proj (b 1) ∈ M b := by
    rw [mem_M]
    ext v
    simp only [ContinuousLinearMap.mul_apply, proj_apply, inner_smul_right, h01, h10, mul_zero,
      zero_smul]
  have hP2idem : proj (b 1) * proj (b 1) = proj (b 1) := by
    ext v
    simp only [ContinuousLinearMap.mul_apply, proj_apply, inner_smul_right, h11, mul_one]
  -- the linear map v ↦ ⟪b 0, v⟫ • b 1
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((innerSL ℂ (b 0)).smulRight (b 1) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  have hL : ∀ v, L v = ⟪b 0, v⟫_ℂ • b 1 := by
    intro v
    simp [L]
  have key := h (EuclideanSpace ℂ (Fin 2)) (M b) (tr b) (isTrace b) 1 (one_mem _)
    (proj (b 1)) hP2mem (proj (b 1)) hP2mem (one_mul 1) (star_one _) hP2idem (star_proj _)
    hP2idem (star_proj _) (L.domRestrict _) ?_ ?_
  · -- tr 1 = tr P2 + tr P2 is false
    simp only [tr, ContinuousLinearMap.one_apply, proj_apply, h00, h11, h01, h10, zero_smul,
      one_smul, inner_zero_right, mul_zero, mul_one, zero_add] at key
    norm_num at key
  · -- range
    ext w
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟪b 0, (v : EuclideanSpace ℂ (Fin 2))⟫_ℂ • b 1, ?_⟩
      show proj (b 1) (⟪b 0, (v : EuclideanSpace ℂ (Fin 2))⟫_ℂ • b 1) = L v
      rw [proj_apply, inner_smul_right, h11, mul_one, hL]
    · rintro ⟨u, rfl⟩
      refine ⟨⟨⟪b 1, u⟫_ℂ • b 0, ⟨⟪b 1, u⟫_ℂ • b 0, rfl⟩⟩, ?_⟩
      show L (⟪b 1, u⟫_ℂ • b 0) = proj (b 1) u
      rw [hL, inner_smul_right, h00, mul_one, proj_apply]
  · -- kernel
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : L (v : EuclideanSpace ℂ (Fin 2)) = 0 := hv
      rw [hL] at hv'
      have h0 : ⟪b 0, (v : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 0 := by
        rcases smul_eq_zero.1 hv' with h | h
        · exact h
        · exfalso
          have := h11 b
          rw [h, inner_zero_left] at this
          exact zero_ne_one this
      refine ⟨(v : EuclideanSpace ℂ (Fin 2)), ?_⟩
      show proj (b 1) (v : EuclideanSpace ℂ (Fin 2)) = (v : EuclideanSpace ℂ (Fin 2))
      rw [proj_apply]
      have hd := hdec b (v : EuclideanSpace ℂ (Fin 2))
      rw [h0, zero_smul, zero_add] at hd
      exact hd.symm
    · rintro ⟨u, rfl⟩
      refine ⟨⟨proj (b 1) u, ⟨proj (b 1) u, rfl⟩⟩, ?_, rfl⟩
      show L (proj (b 1) u) = 0
      rw [hL, proj_apply, inner_smul_right, h01, mul_zero, zero_smul]
