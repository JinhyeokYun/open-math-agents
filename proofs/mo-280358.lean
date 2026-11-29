import OMAStatements.S_mo_280358

-- Problem: Can a spectral projection fail to preserve a closed invariant subspace of its parent operator?
-- Upstream: formal-conjectures statements/mo-280358.lean:0 (declaration OMA.S_mo_280358.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: X = E x C with E the bounded functions on the integers, T (g, c) = (shift g, 0),
-- P (g, c) = (g, 0), sigma2 = {0}, sigma1 = spectrum T without 0 (0 is isolated because the
-- resolvent set of the invertible shift is open). The closed subspace
-- M = {(g, c) : g(n) = 0 for n < 0, g(0) = c} is T-invariant, contains (indicator of 0, 1),
-- but P of that vector is not in M.

namespace W280358

open BoundedContinuousFunction

/-- bounded functions on the integers -/
abbrev E := ℤ →ᵇ ℂ

/-- shift by `k`: `(sh k f) n = f (n + k)` -/
noncomputable def sh (k : ℤ) : E →L[ℂ] E :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ
    (⟨fun n : ℤ => n + k, continuous_of_discreteTopology⟩ : C(ℤ, ℤ))

lemma sh_apply (k : ℤ) (f : E) (n : ℤ) : sh k f n = f (n + k) := rfl

lemma sh_left (f : E) : sh 1 (sh (-1) f) = f := by
  ext n
  simp [sh_apply]

lemma sh_right (f : E) : sh (-1) (sh 1 f) = f := by
  ext n
  simp [sh_apply]

/-- the operator `T (g, c) = (shift g, 0)` -/
noncomputable def T : (E × ℂ) →L[ℂ] (E × ℂ) :=
  (ContinuousLinearMap.inl ℂ E ℂ).comp ((sh (-1)).comp (ContinuousLinearMap.fst ℂ E ℂ))

/-- the projection `P (g, c) = (g, 0)` -/
noncomputable def P : (E × ℂ) →L[ℂ] (E × ℂ) :=
  (ContinuousLinearMap.inl ℂ E ℂ).comp (ContinuousLinearMap.fst ℂ E ℂ)

lemma T_apply (x : E × ℂ) : T x = (sh (-1) x.1, 0) := rfl

lemma P_apply (x : E × ℂ) : P x = (x.1, 0) := rfl

lemma res_apply (z : ℂ) (x : E × ℂ) :
    (algebraMap ℂ ((E × ℂ) →L[ℂ] (E × ℂ)) z - T) x = (z • x.1 - sh (-1) x.1, z • x.2) := by
  rw [_root_.sub_apply, ContinuousLinearMap.algebraMap_apply, T_apply]
  ext <;> simp

lemma resU_apply (z : ℂ) (g : E) :
    (algebraMap ℂ (E →L[ℂ] E) z - sh (-1)) g = z • g - sh (-1) g := by
  rw [_root_.sub_apply, ContinuousLinearMap.algebraMap_apply]

lemma sh_bij : Function.Bijective (sh (-1)) :=
  ⟨fun g g' h => by rw [← sh_left g, ← sh_left g', h], fun g => ⟨sh 1 g, sh_right g⟩⟩

lemma zero_mem : (0 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, map_zero, zero_sub]
  intro hu0
  have hu : IsUnit T := by simpa using hu0.neg
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  have h1 : T ((0 : E), (1 : ℂ)) = T 0 := by
    rw [T_apply, T_apply]
    simp
  have h2 := hbij.1 h1
  have h3 := congrArg Prod.snd h2
  simp at h3

/-- for `z` outside the spectrum of `T`, or `z = 0`, the map `shift - z` is bijective on `E` -/
lemma bijU (z : ℂ) (hz : z ∉ spectrum ℂ T ∨ z = 0) :
    Function.Bijective (fun g : E => sh (-1) g - z • g) := by
  rcases hz with hz | rfl
  · have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.notMem_iff.mp hz)
    constructor
    · intro g g' h
      have h' : sh (-1) g - z • g = sh (-1) g' - z • g' := h
      have e : (algebraMap ℂ ((E × ℂ) →L[ℂ] (E × ℂ)) z - T) (g, 0) =
          (algebraMap ℂ ((E × ℂ) →L[ℂ] (E × ℂ)) z - T) (g', 0) := by
        rw [res_apply, res_apply]
        ext1
        · show z • g - sh (-1) g = z • g' - sh (-1) g'
          rw [← neg_sub, h', neg_sub]
        · rfl
      exact congrArg Prod.fst (hbij.1 e)
    · intro g₀
      obtain ⟨x, hx⟩ := hbij.2 (-g₀, 0)
      rw [res_apply] at hx
      refine ⟨x.1, ?_⟩
      have h1 : z • x.1 - sh (-1) x.1 = -g₀ := congrArg Prod.fst hx
      show sh (-1) x.1 - z • x.1 = g₀
      rw [← neg_sub, h1, neg_neg]
  · simpa using sh_bij

/-- small nonzero `z` are not in the spectrum of `T` -/
lemma isolated : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 → z ∉ spectrum ℂ T := by
  have hU : IsUnit (sh (-1)) := ContinuousLinearMap.isUnit_iff_bijective.mpr sh_bij
  have h0U : (0 : ℂ) ∈ resolventSet ℂ (sh (-1)) := by
    rw [spectrum.mem_resolventSet_iff, map_zero, zero_sub]
    exact hU.neg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (spectrum.isOpen_resolventSet (sh (-1))) 0 h0U
  refine ⟨ε, hε, fun z hz hz0 => ?_⟩
  have hzU : z ∈ resolventSet ℂ (sh (-1)) := hball (by simpa using hz)
  have hbU := ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.mem_resolventSet_iff.mp hzU)
  rw [spectrum.notMem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro x x' h
    rw [res_apply, res_apply] at h
    have h1 : z • x.1 - sh (-1) x.1 = z • x'.1 - sh (-1) x'.1 := congrArg Prod.fst h
    have h2 : z • x.2 = z • x'.2 := congrArg Prod.snd h
    have e1 : x.1 = x'.1 := hbU.1 (by rw [resU_apply, resU_apply]; exact h1)
    have e2 : x.2 = x'.2 := by
      have : z * x.2 = z * x'.2 := h2
      exact mul_left_cancel₀ hz0 this
    exact Prod.ext e1 e2
  · intro y
    obtain ⟨g, hg⟩ := hbU.2 y.1
    rw [resU_apply] at hg
    refine ⟨(g, y.2 / z), ?_⟩
    rw [res_apply]
    ext1
    · exact hg
    · show z • (y.2 / z) = y.2
      rw [smul_eq_mul, mul_div_cancel₀ _ hz0]

/-- the closed `T`-invariant subspace that is not `P`-invariant -/
def M : Submodule ℂ (E × ℂ) where
  carrier := {x | (∀ n : ℤ, n < 0 → x.1 n = 0) ∧ x.1 0 = x.2}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun n hn => ?_, ?_⟩
    · simp [hx.1 n hn, hy.1 n hn]
    · simp [hx.2, hy.2]
  zero_mem' := by
    refine ⟨fun n hn => ?_, ?_⟩ <;> simp
  smul_mem' := by
    intro c x hx
    refine ⟨fun n hn => ?_, ?_⟩
    · simp [hx.1 n hn]
    · simp [hx.2]

lemma mem_M (x : E × ℂ) : x ∈ M ↔ (∀ n : ℤ, n < 0 → x.1 n = 0) ∧ x.1 0 = x.2 := Iff.rfl

lemma M_closed : IsClosed (M : Set (E × ℂ)) := by
  have hev : ∀ n : ℤ, Continuous (fun x : E × ℂ => x.1 n) := fun n =>
    (BoundedContinuousFunction.evalCLM ℂ n).continuous.comp continuous_fst
  have h1 : IsClosed {x : E × ℂ | ∀ n : ℤ, n < 0 → x.1 n = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq (hev n) continuous_const
  have h2 : IsClosed {x : E × ℂ | x.1 0 = x.2} := isClosed_eq (hev 0) continuous_snd
  exact h1.inter h2

end W280358

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280358.main) := by
  intro h
  obtain ⟨ε, hε, hiso⟩ := W280358.isolated
  -- compactness of the spectrum without 0
  have hc1 : IsCompact (spectrum ℂ W280358.T \ {0}) := by
    have e : spectrum ℂ W280358.T \ {0} = spectrum ℂ W280358.T ∩ (Metric.ball (0 : ℂ) ε)ᶜ := by
      ext z
      constructor
      · rintro ⟨hz, hz0⟩
        refine ⟨hz, fun hzb => ?_⟩
        exact hiso z (by simpa using hzb) (by simpa using hz0) hz
      · rintro ⟨hz, hzb⟩
        refine ⟨hz, ?_⟩
        rintro rfl
        exact hzb (Metric.mem_ball_self hε)
    rw [e]
    exact (spectrum.isCompact W280358.T).inter_right Metric.isOpen_ball.isClosed_compl
  have hunion : spectrum ℂ W280358.T \ {0} ∪ {0} = spectrum ℂ W280358.T := by
    rw [Set.sdiff_union_self, Set.union_singleton, Set.insert_eq_of_mem W280358.zero_mem]
  have hrange : ∀ y : W280358.E × ℂ, y ∈ Set.range W280358.P ↔ y.2 = 0 := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hy
      refine ⟨y, ?_⟩
      rw [W280358.P_apply]
      exact Prod.ext rfl hy.symm
  have key := h (W280358.E × ℂ) W280358.T (spectrum ℂ W280358.T \ {0}) {0} hc1 isCompact_singleton
    Set.disjoint_sdiff_left hunion W280358.P
    (by
      ext x <;> rfl)
    (by
      ext x <;> rfl)
    (by
      intro z hz y hy
      have hz' : z ∉ spectrum ℂ W280358.T ∨ z = 0 := by
        by_cases hz0 : z = 0
        · exact Or.inr hz0
        · left
          intro hzs
          exact hz ⟨hzs, by simpa using hz0⟩
      have hb := W280358.bijU z hz'
      have hy2 : y.2 = 0 := (hrange y).mp hy
      obtain ⟨g, hg⟩ := hb.2 y.1
      have hg' : W280358.sh (-1) g - z • g = y.1 := hg
      refine ⟨(g, 0), ⟨(hrange _).mpr rfl, ?_⟩, ?_⟩
      · rw [W280358.T_apply]
        ext1
        · exact hg'
        · show (0 : ℂ) - z • (0 : ℂ) = y.2
          rw [hy2]
          simp
      · rintro x' ⟨hx'r, hx'⟩
        have hx2 : x'.2 = 0 := (hrange x').mp hx'r
        rw [W280358.T_apply] at hx'
        have h1 : W280358.sh (-1) x'.1 - z • x'.1 = y.1 := congrArg Prod.fst hx'
        have e1 : x'.1 = g := hb.1 (h1.trans hg'.symm)
        exact Prod.ext e1 hx2)
    (by
      intro z hz y hy
      have hz0 : z ≠ 0 := by simpa using hz
      have hy1 : y.1 = 0 := by
        have := congrArg Prod.fst hy
        simpa [W280358.P_apply] using this
      refine ⟨(0, -y.2 / z), ⟨?_, ?_⟩, ?_⟩
      · rw [W280358.P_apply]
        rfl
      · rw [W280358.T_apply]
        ext1
        · show W280358.sh (-1) (0 : W280358.E) - z • (0 : W280358.E) = y.1
          rw [hy1]
          simp
        · show (0 : ℂ) - z • (-y.2 / z) = y.2
          rw [smul_eq_mul, mul_div_cancel₀ _ hz0]
          ring
      · rintro x' ⟨hx'P, hx'⟩
        have hx1 : x'.1 = 0 := by
          have := congrArg Prod.fst hx'P
          simpa [W280358.P_apply] using this
        rw [W280358.T_apply] at hx'
        have h2 : (0 : ℂ) - z • x'.2 = y.2 := congrArg Prod.snd hx'
        have e2 : x'.2 = -y.2 / z := by
          rw [smul_eq_mul] at h2
          field_simp
          linear_combination -h2
        exact Prod.ext hx1 e2)
    W280358.M W280358.M_closed
    (by
      intro x hx
      rw [W280358.mem_M] at hx ⊢
      rw [W280358.T_apply]
      refine ⟨fun n hn => ?_, ?_⟩
      · show W280358.sh (-1) x.1 n = 0
        rw [W280358.sh_apply]
        exact hx.1 _ (by omega)
      · show W280358.sh (-1) x.1 0 = 0
        rw [W280358.sh_apply]
        exact hx.1 _ (by omega))
  -- the witness: (indicator of 0, 1)
  set δ : W280358.E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (Pi.single (0 : ℤ) (1 : ℂ)) 1 (by
        intro x
        by_cases hx : x = 0
        · subst hx; simp
        · simp [hx]) with hδ
  have hδa : ∀ m : ℤ, δ m = if m = 0 then 1 else 0 := by
    intro m
    simp [hδ, Pi.single_apply]
  have hx₀ : ((δ, 1) : W280358.E × ℂ) ∈ W280358.M := by
    rw [W280358.mem_M]
    refine ⟨fun n hn => ?_, ?_⟩
    · show δ n = 0
      rw [hδa, if_neg (by omega)]
    · show δ 0 = 1
      rw [hδa, if_pos rfl]
  have hfinal := key (δ, 1) hx₀
  rw [W280358.P_apply, W280358.mem_M] at hfinal
  have h10 : δ 0 = 0 := hfinal.2
  rw [hδa, if_pos rfl] at h10
  exact one_ne_zero h10
