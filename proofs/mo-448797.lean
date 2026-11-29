import OMAStatements.S_mo_448797

-- Problem: Root space inner products and the partial order on roots
-- Upstream: formal-conjectures statements/mo-448797.lean:0 (declaration OMA.S_mo_448797.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: in D4 take alpha = e2 - e3 (a simple root) and beta = e1 + e3 = a1 + a2 + a3 + a4.
-- Their pairing is -1 < 0, but beta - alpha = a1 + a3 + a4, so alpha <= beta in the root poset.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448797.main) := by
  intro h
  have hα : (![0, 1, -1, 0] : Fin 4 → ℤ) ∈ OMA.S_mo_448797.positiveRoots := by
    refine ⟨⟨1, 2, by decide, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩, ⟨![0, 1, 0, 0], ?_⟩⟩
    · funext i
      fin_cases i <;> simp [Pi.single_apply]
    · funext i
      fin_cases i <;> simp [OMA.S_mo_448797.simpleRoot, Fin.sum_univ_four]
  have hβ : (![1, 0, 1, 0] : Fin 4 → ℤ) ∈ OMA.S_mo_448797.positiveRoots := by
    refine ⟨⟨0, 2, by decide, 1, 1, Or.inl rfl, Or.inl rfl, ?_⟩, ⟨![1, 1, 1, 1], ?_⟩⟩
    · funext i
      fin_cases i <;> simp [Pi.single_apply]
    · funext i
      fin_cases i <;> simp [OMA.S_mo_448797.simpleRoot, Fin.sum_univ_four]
  have hneg : OMA.S_mo_448797.pairing ![0, 1, -1, 0] ![1, 0, 1, 0] < 0 := by
    simp [OMA.S_mo_448797.pairing, Fin.sum_univ_four]
  have hle : OMA.S_mo_448797.RootLE ![0, 1, -1, 0] ![1, 0, 1, 0] := by
    refine ⟨![1, 0, 1, 1], ?_⟩
    funext i
    fin_cases i <;> simp [OMA.S_mo_448797.simpleRoot, Fin.sum_univ_four]
  exact (h _ hα _ hβ hneg).1 hle
