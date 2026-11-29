import OMAStatements.S_oeis_a269746

-- Problem: A269746: optimal solutions of the triangle problem versus the square Toeplitz problem
-- Upstream: formal-conjectures statements/oeis-a269746.lean:0 (declaration OMA.S_oeis_a269746.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof at n = 2: S = {1, 3} is optimal for the triangle (2 ones, the maximum, since only
-- {1, 2, 3} is excluded) but not for the square, where {1, 2} gives 3 ones and {1, 3} only 2.

open OMA.S_oeis_a269746

lemma OMA.S_oeis_a269746.optTri : IsOptTri 2 {1, 3} := by
  refine ⟨by decide, ?_, ?_⟩
  · intro r c d hd h
    have hr : r = 0 := by omega
    have hc : c = 0 := by omega
    have hd1 : d = 1 := by omega
    subst hr hc hd1
    decide
  · intro T hT hno
    have h1 := hno 0 0 1 (by norm_num) (by norm_num)
    have hmem : T ∈ (Finset.Icc 1 (2 * 2 - 1)).powerset := Finset.mem_powerset.2 hT
    have key : ∀ T ∈ (Finset.Icc 1 (2 * 2 - 1)).powerset,
        ¬(diagIdx 2 0 0 ∈ T ∧ diagIdx 2 (0 + 1) 0 ∈ T ∧ diagIdx 2 0 (0 + 1) ∈ T) →
        triOnes 2 T ≤ triOnes 2 {1, 3} := by
      decide
    exact key T hmem h1

lemma OMA.S_oeis_a269746.notOptSq : ¬ IsOptSq 2 {1, 3} := by
  rintro ⟨-, -, hmax⟩
  have hno : HasNoSubsquare 2 {1, 2} := by
    intro r c d hd h1 h2
    have hr : r = 0 := by omega
    have hc : c = 0 := by omega
    have hd1 : d = 1 := by omega
    subst hr hc hd1
    decide
  have h := hmax {1, 2} (by decide) hno
  revert h
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746.main) := by
  intro h
  exact OMA.S_oeis_a269746.notOptSq ((h 2 (by norm_num) {1, 3}).1 OMA.S_oeis_a269746.optTri)
