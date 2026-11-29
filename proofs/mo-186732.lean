import OMAStatements.S_mo_186732

-- Problem: Counterexample for closed graph theorem in unmetrizable case
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
--
-- Counterexample. X is the real Hilbert space of square summable real sequences. Its unit vectors
-- e_n are orthonormal, hence linearly independent, so there is a linear functional phi on X with
-- phi (e_n) = n for all n; phi is unbounded on the unit sphere, hence not continuous.
-- Y is the graph of phi, a (non-complete) normed subspace of X x R, and A x = (x, phi x).
-- The graph of A is the set of all (x, y) in X x Y with y.1 = x (every y in Y has y.2 = phi y.1),
-- which is closed; A is not continuous, because its second component is phi.

namespace MO186732

/-- The real Hilbert space of square summable real sequences. -/
abbrev X : Type := lp (fun _ : ℕ => ℝ) 2

/-- The unit vectors of `X` form an orthonormal family. -/
lemma single_orthonormal : Orthonormal ℝ (fun n : ℕ => (lp.single 2 n (1 : ℝ) : X)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

/-- A linear functional on `X` taking the value `n` at the `n`-th unit vector: the unit vectors are
linearly independent, so the linear map `(ℕ →₀ ℝ) → X` they induce has a linear left inverse `g`,
and the functional is `l ↦ ∑ n, l n * n` composed with `g`. -/
lemma exists_functional : ∃ φ : X →ₗ[ℝ] ℝ, ∀ n : ℕ, φ (lp.single 2 n (1 : ℝ)) = n := by
  have hli : LinearIndependent ℝ (fun n : ℕ => (lp.single 2 n (1 : ℝ) : X)) :=
    single_orthonormal.linearIndependent
  obtain ⟨g, hg⟩ :=
    (Finsupp.linearCombination ℝ (fun n : ℕ => (lp.single 2 n (1 : ℝ) : X))).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hli)
  refine ⟨(Finsupp.linearCombination ℝ (fun n : ℕ => (n : ℝ))).comp g, fun n => ?_⟩
  have h1 : g (lp.single 2 n (1 : ℝ)) = Finsupp.single n 1 := by
    have h0 := LinearMap.congr_fun hg (Finsupp.single n (1 : ℝ))
    simpa using h0
  simp [h1]

/-- Such a functional is not continuous: it is unbounded on the unit sphere. -/
lemma not_continuous_of_unbounded (φ : X →ₗ[ℝ] ℝ)
    (hφ : ∀ n : ℕ, φ (lp.single 2 n (1 : ℝ)) = n) : ¬ Continuous φ := by
  intro hc
  obtain ⟨n, hn⟩ := exists_nat_gt ‖(⟨φ, hc⟩ : X →L[ℝ] ℝ)‖
  have h1 : ‖(⟨φ, hc⟩ : X →L[ℝ] ℝ) (lp.single 2 n (1 : ℝ))‖
      ≤ ‖(⟨φ, hc⟩ : X →L[ℝ] ℝ)‖ * ‖(lp.single 2 n (1 : ℝ) : X)‖ :=
    (⟨φ, hc⟩ : X →L[ℝ] ℝ).le_opNorm _
  have h2 : ‖(lp.single 2 n (1 : ℝ) : X)‖ = 1 := single_orthonormal.norm_eq_one n
  have h3 : (⟨φ, hc⟩ : X →L[ℝ] ℝ) (lp.single 2 n (1 : ℝ)) = n := hφ n
  rw [h2, h3, mul_one, Real.norm_natCast] at h1
  linarith

/-- The map `x ↦ (x, φ x)` from `X` onto the graph of `φ`. -/
lemma exists_graph_map (φ : X →ₗ[ℝ] ℝ) :
    ∃ A : X →ₗ[ℝ] LinearMap.graph φ,
      ∀ x : X, ((A x : LinearMap.graph φ) : X × ℝ) = (x, φ x) :=
  ⟨(LinearMap.id.prod φ).codRestrict (LinearMap.graph φ)
      (fun _ => (LinearMap.mem_graph_iff φ _).mpr rfl), fun _ => rfl⟩

/-- The graph of `x ↦ (x, φ x)` is closed in `X × graph φ`: it is the set of all `(x, y)` with
`y.1 = x`, since every `y` in the graph of `φ` satisfies `y.2 = φ y.1`. -/
lemma isClosed_graph (φ : X →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] LinearMap.graph φ)
    (hA : ∀ x : X, ((A x : LinearMap.graph φ) : X × ℝ) = (x, φ x)) :
    IsClosed {p : X × LinearMap.graph φ | p.2 = A p.1} := by
  have hset : {p : X × LinearMap.graph φ | p.2 = A p.1}
      = {p : X × LinearMap.graph φ | ((p.2 : LinearMap.graph φ) : X × ℝ).1 = p.1} := by
    ext p
    constructor
    · intro hp
      have hp' : p.2 = A p.1 := hp
      have h1 : ((p.2 : LinearMap.graph φ) : X × ℝ) = (p.1, φ p.1) := by rw [hp', hA]
      show ((p.2 : LinearMap.graph φ) : X × ℝ).1 = p.1
      rw [h1]
    · intro hp
      have hp' : ((p.2 : LinearMap.graph φ) : X × ℝ).1 = p.1 := hp
      have h2 : ((p.2 : LinearMap.graph φ) : X × ℝ).2 = φ ((p.2 : LinearMap.graph φ) : X × ℝ).1 :=
        (LinearMap.mem_graph_iff φ _).mp p.2.2
      show p.2 = A p.1
      apply Subtype.ext
      rw [hA]
      exact Prod.ext hp' (h2.trans (by rw [hp']))
  rw [hset]
  exact isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    continuous_fst

end MO186732

theorem OMA.solution : type_of% @OMA.S_mo_186732.main := by
  intro h
  obtain ⟨φ, hφ⟩ := MO186732.exists_functional
  obtain ⟨A, hA⟩ := MO186732.exists_graph_map φ
  have hcont : Continuous A :=
    h MO186732.X (LinearMap.graph φ) A (MO186732.isClosed_graph φ A hA)
  apply MO186732.not_continuous_of_unbounded φ hφ
  have hfun : (φ : MO186732.X → ℝ)
      = fun x => ((A x : LinearMap.graph φ) : MO186732.X × ℝ).2 := by
    funext x
    rw [hA]
  rw [hfun]
  exact continuous_snd.comp (continuous_subtype_val.comp hcont)
