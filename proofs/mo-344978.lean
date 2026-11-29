import OMAStatements.S_mo_344978

-- Problem: Can a compact object be a nontrivial self-retract?
-- Upstream: formal-conjectures statements/mo-344978.lean:0 (declaration OMA.S_mo_344978.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Proof: R = End_Z (N -> Z), M = R as a left module. With the left shift shL and the right
-- shift shR we have shL * shR = 1 and shR * shL != 1; e = right multiplication by shR * shL is
-- idempotent, not the identity, and its range R * shL is isomorphic to R via r |-> r * shL.


def OMA.shL : Module.End ℤ (ℕ → ℤ) where
  toFun f := fun n => f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def OMA.shR : Module.End ℤ (ℕ → ℤ) where
  toFun f := fun n => if n = 0 then 0 else f (n - 1)
  map_add' f g := by
    funext n
    by_cases h : n = 0 <;> simp [h]
  map_smul' c f := by
    funext n
    by_cases h : n = 0 <;> simp [h]

theorem OMA.shL_mul_shR : OMA.shL * OMA.shR = 1 := by
  apply LinearMap.ext
  intro f
  funext n
  simp [OMA.shL, OMA.shR]

theorem OMA.shR_mul_shL_ne : OMA.shR * OMA.shL ≠ 1 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h (fun _ => 1)) 0
  simp [OMA.shL, OMA.shR] at h1

theorem OMA.solution : type_of% @OMA.S_mo_344978.main := by
  refine ⟨Module.End ℤ (ℕ → ℤ), inferInstance, Module.End ℤ (ℕ → ℤ), inferInstance, inferInstance,
    inferInstance, LinearMap.toSpanSingleton _ _ (OMA.shR * OMA.shL), ?_, ?_, ?_⟩
  · apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    rw [mul_assoc, ← mul_assoc OMA.shL, OMA.shL_mul_shR, one_mul]
  · intro h
    have h1 := LinearMap.congr_fun h 1
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, LinearMap.id_apply] at h1
    exact OMA.shR_mul_shL_ne h1
  · have hg : Function.Injective
        (LinearMap.toSpanSingleton (Module.End ℤ (ℕ → ℤ)) (Module.End ℤ (ℕ → ℤ)) OMA.shL) := by
      intro r s hrs
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hrs
      have h2 := congrArg (fun t => t * OMA.shR) hrs
      simpa [mul_assoc, OMA.shL_mul_shR] using h2
    have hrange : LinearMap.range
        (LinearMap.toSpanSingleton (Module.End ℤ (ℕ → ℤ)) (Module.End ℤ (ℕ → ℤ)) (OMA.shR * OMA.shL)) =
        LinearMap.range
        (LinearMap.toSpanSingleton (Module.End ℤ (ℕ → ℤ)) (Module.End ℤ (ℕ → ℤ)) OMA.shL) := by
      ext x
      constructor
      · rintro ⟨r, rfl⟩
        refine ⟨r * OMA.shR, ?_⟩
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc]
      · rintro ⟨r, rfl⟩
        refine ⟨r * OMA.shL, ?_⟩
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_assoc, ← mul_assoc OMA.shL, OMA.shL_mul_shR, one_mul]
    exact ⟨(LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofInjective _ hg).symm⟩

