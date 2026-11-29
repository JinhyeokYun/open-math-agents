import OMAStatements.S_mo_299311

-- Problem: Reflexive Operator Algebra
-- Upstream: formal-conjectures statements/mo-299311.lean:0 (declaration OMA.S_mo_299311.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: in l2(N) fix a unit vector e. The rank one operators v -> <e, v> x (x in H) form a
-- norm closed subspace A, closed under products ((x e*)(y e*) = <e, y> x e*), and x -> x e* is a
-- topological isomorphism of H onto A. So A is reflexive (Hilbert spaces are reflexive by the
-- Riesz representation theorem) but not finite dimensional.

open scoped InnerProductSpace

/-- A Hilbert space is reflexive: every element of the bidual is an evaluation. -/
lemma OMA.S_mo_299311.hilbert_reflexive (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : StrongDual ℂ (StrongDual ℂ H)) : ∃ z : H, ∀ f : StrongDual ℂ H, φ f = f z := by
  let ψl : H →ₗ[ℂ] ℂ :=
    { toFun := fun x => (starRingEnd ℂ) (φ (InnerProductSpace.toDual ℂ H x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro c x
        simp only [map_smulₛₗ, smul_eq_mul, map_mul, RingHom.id_apply,
          RingHomCompTriple.comp_apply] }
  have hbound : ∀ x, ‖ψl x‖ ≤ ‖φ‖ * ‖x‖ := by
    intro x
    show ‖(starRingEnd ℂ) (φ (InnerProductSpace.toDual ℂ H x))‖ ≤ ‖φ‖ * ‖x‖
    rw [RCLike.norm_conj]
    calc ‖φ (InnerProductSpace.toDual ℂ H x)‖ ≤ ‖φ‖ * ‖InnerProductSpace.toDual ℂ H x‖ :=
          φ.le_opNorm _
      _ = ‖φ‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (ψl.mkContinuous ‖φ‖ hbound), ?_⟩
  intro f
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f
  rw [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  show φ (InnerProductSpace.toDual ℂ H x)
    = (starRingEnd ℂ) ((starRingEnd ℂ) (φ (InnerProductSpace.toDual ℂ H x)))
  rw [Complex.conj_conj]

/-- The general construction: rank one operators `v ↦ ⟪e, v⟫ • x` form a closed subalgebra
isomorphic to `H`. -/
lemma OMA.S_mo_299311.construction (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : H) (he : ‖e‖ = 1)
    (hyp : ∀ (A : Submodule ℂ (H →L[ℂ] H)),
      (∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) → IsClosed (A : Set (H →L[ℂ] H)) →
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) →
      FiniteDimensional ℂ A) : FiniteDimensional ℂ H := by
  let Ψ : H →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ e)
  let Φ : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H e
  have hΨ : ∀ x v, Ψ x v = ⟪e, v⟫_ℂ • x := by
    intro x v
    simp [Ψ]
  have hΦ : ∀ T : H →L[ℂ] H, Φ T = T e := by
    intro T
    simp [Φ]
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    simp
  have hΦΨ : ∀ x, Φ (Ψ x) = x := by
    intro x
    rw [hΦ, hΨ, hee, one_smul]
  let A : Submodule ℂ (H →L[ℂ] H) := LinearMap.range (Ψ : H →ₗ[ℂ] (H →L[ℂ] H))
  have hmemA : ∀ x, Ψ x ∈ A := fun x => ⟨x, rfl⟩
  have hmem : ∀ T : H →L[ℂ] H, T ∈ A ↔ Ψ (Φ T) = T := by
    intro T
    constructor
    · rintro ⟨x, rfl⟩
      show Ψ (Φ (Ψ x)) = Ψ x
      rw [hΦΨ]
    · intro hT
      rw [← hT]
      exact hmemA _
  have hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine ⟨⟪e, y⟫_ℂ • x, ?_⟩
    ext v
    show Ψ (⟪e, y⟫_ℂ • x) v = Ψ x (Ψ y v)
    rw [hΨ, hΨ, hΨ, inner_smul_right, smul_smul]
  have hclosed : IsClosed (A : Set (H →L[ℂ] H)) := by
    have hset : (A : Set (H →L[ℂ] H)) = {T | Ψ (Φ T) = T} := by
      ext T
      exact hmem T
    rw [hset]
    exact isClosed_eq (Ψ.continuous.comp Φ.continuous) continuous_id
  let ΦA : A →L[ℂ] H := Φ.comp A.subtypeL
  let ΨA : H →L[ℂ] A := Ψ.codRestrict A hmemA
  have hΨΦ : ∀ a : A, ΨA (ΦA a) = a := by
    intro a
    apply Subtype.ext
    exact (hmem a.1).1 a.2
  have hΦΨA : ∀ x, ΦA (ΨA x) = x := by
    intro x
    exact hΦΨ x
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) := by
    intro φ
    let φH : StrongDual ℂ (StrongDual ℂ H) :=
      φ.comp ((ContinuousLinearMap.compL ℂ A H ℂ).flip ΦA)
    obtain ⟨z, hz⟩ := OMA.S_mo_299311.hilbert_reflexive H φH
    refine ⟨ΨA z, ?_⟩
    ext f
    rw [NormedSpace.dual_def]
    have h1 : (f.comp ΨA).comp ΦA = f := by
      ext a
      simp only [ContinuousLinearMap.comp_apply]
      rw [hΨΦ]
    have h2 : φH (f.comp ΨA) = (f.comp ΨA) z := hz (f.comp ΨA)
    have h3 : φH (f.comp ΨA) = φ ((f.comp ΨA).comp ΦA) := rfl
    rw [h3, h1] at h2
    rw [h2]
    rfl
  have : FiniteDimensional ℂ A := hyp A hmul hclosed hrefl
  refine FiniteDimensional.of_injective (ΨA : H →ₗ[ℂ] A) ?_
  intro x y hxy
  have := congrArg ΦA hxy
  simpa [hΦΨA] using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299311.main) := by
  intro h
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) := default
  have hfin : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    OMA.S_mo_299311.construction (lp (fun _ : ℕ => ℂ) 2) (b 0) (b.orthonormal.1 0)
      (fun A => h (lp (fun _ : ℕ => ℂ) 2) A)
  have hli : LinearIndependent ℂ (b : ℕ → lp (fun _ : ℕ => ℂ) 2) := b.orthonormal.linearIndependent
  have hf : Finite ℕ := hli.finite
  exact not_finite ℕ
