import OMAStatements.S_mo_335409

-- Problem: Self-dual differential on $4$-manifold with boundary
-- Upstream: formal-conjectures statements/mo-335409.lean:0 (declaration OMA.S_mo_335409.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: the linear 1-form a(x)(v) = x0 v1 - x1 v0 - x2 v3 + x3 v2 satisfies a(x)(x) = 0
-- everywhere and its exterior derivative 2 (dx0 dx1 - dx2 dx3) is anti-self-dual but not zero.

noncomputable def OMA.A4 :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.proj (1 : Fin 4))
  - (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.proj (0 : Fin 4))
  - (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.proj (3 : Fin 4))
  + (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.proj (2 : Fin 4))

theorem OMA.A4_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    OMA.A4 x v = x 0 * v 1 - x 1 * v 0 - x 2 * v 3 + x 3 * v 2 := by
  simp [OMA.A4]

theorem OMA.A4_fderiv (x : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y => OMA.A4 y) x = OMA.A4 :=
  OMA.A4.fderiv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335409.main) := by
  intro h
  have h1 := h (fun x => OMA.A4 x) OMA.A4.contDiff
    (fun x _ => by rw [OMA.A4_apply]; ring) ?_ 0 (by simp)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  · rw [OMA.A4_fderiv] at h1
    simp [OMA.A4_apply] at h1
  · intro x _
    simp only [OMA.A4_fderiv, OMA.A4_apply]
    simp
