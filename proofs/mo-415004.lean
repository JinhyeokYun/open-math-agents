import OMAStatements.S_mo_415004

-- Problem: Cyclic vector of sequence of operators
-- Upstream: formal-conjectures statements/mo-415004.lean:0 (declaration OMA.S_mo_415004.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: on E = bounded functions N -> C let T_n f = f + f(n) * 1 (1 = constant function).
-- Each T_n is injective and T_n x lies in span{x, 1}, but the T_n (n >= 1) are linearly
-- independent (apply them to indicator functions and evaluate at 0), so they do not fit in a
-- finite-dimensional subspace of operators.

open BoundedContinuousFunction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415004.main) := by
  intro h
  -- the constant function 1 and the operators T n f = f + f n • 1 on bounded functions ℕ → ℂ
  set e : ℕ →ᵇ ℂ := BoundedContinuousFunction.const ℕ (1 : ℂ) with he
  set T : ℕ → ((ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ)) := fun n =>
    ContinuousLinearMap.id ℂ (ℕ →ᵇ ℂ) + (BoundedContinuousFunction.evalCLM ℂ n).smulRight e with hTdef
  have hTx : ∀ n (f : ℕ →ᵇ ℂ), T n f = f + f n • e := by
    intro n f
    simp [hTdef]
  have hT : ∀ n (f : ℕ →ᵇ ℂ) (m : ℕ), T n f m = f m + f n := by
    intro n f m
    rw [hTx]
    simp [he]
  have hinj : ∀ A ∈ Set.range T, Function.Injective A := by
    rintro _ ⟨n, rfl⟩
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : ∀ m, f m + f n = 0 := by
      intro m
      rw [← hT n f m, hf]
      rfl
    have hn : f n = 0 := by
      have := h1 n
      have h2 : (2 : ℂ) * f n = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    ext m
    have := h1 m
    rw [hn, add_zero] at this
    simpa using this
  have hfin : ∀ x : ℕ →ᵇ ℂ, ∃ V : Submodule ℂ (ℕ →ᵇ ℂ), FiniteDimensional ℂ V ∧
      ∀ A ∈ Set.range T, A x ∈ V := by
    intro x
    refine ⟨Submodule.span ℂ {x, e}, FiniteDimensional.span_of_finite ℂ (Set.toFinite _), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [hTx]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  obtain ⟨W, hW, hSW⟩ := h (ℕ →ᵇ ℂ) (Set.range T) hinj hfin
  -- test vectors: indicator functions
  set δ : ℕ → (ℕ →ᵇ ℂ) := fun j => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (Pi.single j (1 : ℂ)) 1 (by
        intro x
        by_cases hx : x = j
        · subst hx; simp
        · simp [Pi.single_apply, hx]) with hδ
  have hδa : ∀ j m, δ j m = if m = j then 1 else 0 := by
    intro j m
    simp [hδ, Pi.single_apply]
  set Φ : ((ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ)) →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun A k => A (δ (k + 1)) 0
      map_add' := by intro A B; ext k; simp
      map_smul' := by intro c A; ext k; simp } with hΦ
  have hΦT : ∀ k, Φ (T (k + 1)) = Pi.single k (1 : ℂ) := by
    intro k
    ext k'
    show T (k + 1) (δ (k' + 1)) 0 = _
    rw [hT, hδa, hδa, Pi.single_apply]
    by_cases hk : k' = k
    · subst hk
      simp
    · have hk2 : ¬ k = k' := fun hh => hk hh.symm
      simp [hk, hk2]
  have hli : LinearIndependent ℂ (fun k : ℕ => T (k + 1)) := by
    apply LinearIndependent.of_comp Φ
    have : (Φ ∘ fun k : ℕ => T (k + 1)) = fun k : ℕ => Pi.single k (1 : ℂ) := by
      funext k
      exact hΦT k
    rw [this]
    exact Pi.linearIndependent_single_one ℕ ℂ
  have hli2 : LinearIndependent ℂ (fun k : ℕ => (⟨T (k + 1), hSW ⟨k + 1, rfl⟩⟩ : W)) := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  haveI := hli2.finite_of_isNoetherian
  exact not_finite ℕ
