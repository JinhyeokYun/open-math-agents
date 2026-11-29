import OMAStatements.S_mo_44524

-- Problem: Minimum tiling of a rectangle by squares
-- Upstream: formal-conjectures statements/mo-44524.lean:0 (declaration OMA.S_mo_44524.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: the 5 x 6 rectangle is tiled by five squares (two of side 3, three of side 2),
-- while the Euclidean (greedy) count for 5 x 6 is 1 + 5 = 6.

theorem OMA.tiling56 :
    OMA.S_mo_44524.IsTiling 5 6 [(0, 0, 3), (0, 3, 3), (3, 0, 2), (3, 2, 2), (3, 4, 2)] := by
  unfold OMA.S_mo_44524.IsTiling
  decide

theorem OMA.euclid56 : OMA.S_mo_44524.euclidCount 5 6 = 6 := by
  simp [OMA.S_mo_44524.euclidCount]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44524.main) := by
  intro h
  have h1 := h 5 6 (by norm_num) (by norm_num)
  have h2 : OMA.S_mo_44524.minSquares 5 6 ≤ 5 :=
    Nat.sInf_le ⟨[(0, 0, 3), (0, 3, 3), (3, 0, 2), (3, 2, 2), (3, 4, 2)], OMA.tiling56, rfl⟩
  rw [h1, OMA.euclid56] at h2
  omega
