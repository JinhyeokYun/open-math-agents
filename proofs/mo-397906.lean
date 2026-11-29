import OMAStatements.S_mo_397906

-- Problem: Are stable images closed?
-- Upstream: formal-conjectures statements/mo-397906.lean:0 (declaration OMA.S_mo_397906.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof, already for n = 1. On the space of bounded real sequences let
--   (T x) k = w k * x (2 * k + 1),   w k = 1 / (k + 1) for even k,   w k = 1 for odd k.
-- Then (T (T x)) k = w k * x (4 * k + 3) because w (2 * k + 1) = 1, so range T = range (T * T).
-- The range of T is not closed: otherwise the open mapping theorem gives a constant C such that
-- every y in the range has a preimage of norm at most C * ‖y‖, but T maps the unit vector at
-- 2 * (2 * m) + 1 to a vector of norm 1 / (2 * m + 1), all of whose preimages have norm at least 1.

open scoped ENNReal

namespace OMA.P397906

/-- The weights: `1 / (k + 1)` on even indices, `1` on odd indices. -/
noncomputable def w (k : ℕ) : ℝ := if k % 2 = 0 then 1 / ((k : ℝ) + 1) else 1

lemma w_pos (k : ℕ) : 0 < w k := by
  unfold w
  split_ifs
  · positivity
  · exact one_pos

lemma w_le_one (k : ℕ) : w k ≤ 1 := by
  unfold w
  split_ifs
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · exact le_rfl

lemma w_odd (k : ℕ) : w (2 * k + 1) = 1 := by
  unfold w
  rw [if_neg (by omega)]

lemma w_even (m : ℕ) : w (2 * m) = 1 / (((2 * m : ℕ) : ℝ) + 1) := by
  unfold w
  rw [if_pos (by omega)]

/-- The Banach space of bounded real sequences. -/
abbrev E : Type := lp (fun _ : ℕ => ℝ) ∞

lemma mem_T (x : E) : Memℓp (fun k : ℕ => w k * x (2 * k + 1)) ∞ := by
  refine memℓp_infty ⟨‖x‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [norm_mul, Real.norm_of_nonneg (w_pos k).le]
  calc w k * ‖x (2 * k + 1)‖ ≤ 1 * ‖x‖ :=
        mul_le_mul (w_le_one k) (lp.norm_apply_le_norm ENNReal.top_ne_zero x _)
          (norm_nonneg _) zero_le_one
    _ = ‖x‖ := one_mul _

/-- The weighted shift `(T x) k = w k * x (2 * k + 1)` as a linear map. -/
noncomputable def Tlin : E →ₗ[ℝ] E where
  toFun x := ⟨fun k => w k * x (2 * k + 1), mem_T x⟩
  map_add' x y := by
    apply lp.ext
    funext k
    show w k * (x + y) (2 * k + 1) = w k * x (2 * k + 1) + w k * y (2 * k + 1)
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    apply lp.ext
    funext k
    show w k * (c • x) (2 * k + 1) = c * (w k * x (2 * k + 1))
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

lemma Tlin_apply (x : E) (k : ℕ) : Tlin x k = w k * x (2 * k + 1) := rfl

/-- The weighted shift as a continuous linear map of norm at most `1`. -/
noncomputable def T : E →L[ℝ] E := Tlin.mkContinuous 1 (by
  intro x
  rw [one_mul]
  refine lp.norm_le_of_forall_le (norm_nonneg x) (fun k => ?_)
  rw [Tlin_apply, norm_mul, Real.norm_of_nonneg (w_pos k).le]
  calc w k * ‖x (2 * k + 1)‖ ≤ 1 * ‖x‖ :=
        mul_le_mul (w_le_one k) (lp.norm_apply_le_norm ENNReal.top_ne_zero x _)
          (norm_nonneg _) zero_le_one
    _ = ‖x‖ := one_mul _)

lemma T_apply (x : E) (k : ℕ) : T x k = w k * x (2 * k + 1) := rfl

/-- Every element of the range of `T` is in the range of `T * T`. -/
lemma range_sub (x : E) : ∃ x' : E, T (T x') = T x := by
  refine ⟨⟨fun m => x ((m - 1) / 2), ?_⟩, ?_⟩
  · refine memℓp_infty ⟨‖x‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x _
  · apply lp.ext
    funext k
    rw [T_apply, T_apply, T_apply, w_odd, one_mul]
    show w k * x ((2 * (2 * k + 1) + 1 - 1) / 2) = w k * x (2 * k + 1)
    have : (2 * (2 * k + 1) + 1 - 1) / 2 = 2 * k + 1 := by omega
    rw [this]

lemma range_eq : Set.range ⇑T = Set.range ⇑(T * T) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := range_sub x
    exact ⟨x', hx'⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩

/-- The range of `T` is not closed. -/
lemma not_isClosed_range : ¬ IsClosed (Set.range ⇑T) := by
  intro hcl
  have : CompleteSpace (LinearMap.range (T : E →ₗ[ℝ] E)) := hcl.completeSpace_coe
  obtain ⟨C, hC, hpre⟩ := T.rangeRestrict.exists_preimage_norm_le (by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let e : E := lp.single ∞ (2 * (2 * m) + 1) (1 : ℝ)
  obtain ⟨x, hx, hxn⟩ := hpre (T.rangeRestrict e)
  have hx' : T x = T e := congrArg Subtype.val hx
  have hxk : x (2 * (2 * m) + 1) = 1 := by
    have h2 : T x (2 * m) = T e (2 * m) := by rw [hx']
    rw [T_apply, T_apply] at h2
    have h3 : e (2 * (2 * m) + 1) = 1 := lp.single_apply_self _ _ _
    rw [h3] at h2
    exact mul_left_cancel₀ (w_pos (2 * m)).ne' h2
  have hx1 : 1 ≤ ‖x‖ := by
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero x (2 * (2 * m) + 1)
    rw [hxk, norm_one] at this
    exact this
  have hy : ‖T.rangeRestrict e‖ ≤ 1 / (((2 * m : ℕ) : ℝ) + 1) := by
    show ‖T e‖ ≤ _
    refine lp.norm_le_of_forall_le (by positivity) (fun j => ?_)
    rw [T_apply]
    by_cases hj : j = 2 * m
    · subst hj
      have h3 : e (2 * (2 * m) + 1) = 1 := lp.single_apply_self _ _ _
      rw [h3, mul_one, w_even, Real.norm_of_nonneg (by positivity)]
    · have h3 : e (2 * j + 1) = 0 := lp.single_apply_ne _ _ _ (by omega)
      rw [h3, mul_zero, norm_zero]
      positivity
  have h3 : C * (1 / (((2 * m : ℕ) : ℝ) + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h4 : (1 : ℝ) < 1 :=
    calc (1 : ℝ) ≤ ‖x‖ := hx1
      _ ≤ C * ‖T.rangeRestrict e‖ := hxn
      _ ≤ C * (1 / (((2 * m : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left hy hC.le
      _ < 1 := h3
  exact lt_irrefl _ h4

end OMA.P397906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397906.main) := by
  intro h
  have h1 := h OMA.P397906.E OMA.P397906.T 1 le_rfl
  have e2 : OMA.P397906.T ^ (1 + 1) = OMA.P397906.T * OMA.P397906.T := sq OMA.P397906.T
  rw [e2, pow_one] at h1
  exact OMA.P397906.not_isClosed_range (h1 OMA.P397906.range_eq)
