import OMAStatements.S_mo_294475

-- Problem mo-294475: the bound |supp a| + |supp b| >= m + 2 for zero divisors of C[Z/m], stated for every m >= 2.
-- Upstream: statements/mo-294475.lean (declaration OMA.S_mo_294475.main)
-- Credit: @JinhyeokYun
--
-- The bound holds for prime m but fails for composite m. Counterexample for m = 4: with g the group element 2,
-- a = 1 + g and b = 1 - g satisfy a * b = 1 - g * g = 0 because 2 + 2 = 0 in Z/4, and both supports have at most
-- two elements, so the sum is at most 4 < 4 + 2.

namespace OMA.Disproof_mo_294475

/-- The group element `2` of `ZMod 4`, as an element of the group algebra. -/
noncomputable def g : AddMonoidAlgebra ℂ (ZMod 4) := AddMonoidAlgebra.single 2 1

lemma g_mul_g : g * g = 1 := by
  have e22 : (2 : ZMod 4) + 2 = 0 := by decide
  rw [g, AddMonoidAlgebra.single_mul_single, e22, mul_one, AddMonoidAlgebra.one_def]

lemma two_ne_zero' : (2 : ZMod 4) ≠ 0 := by decide

lemma coeff_g_zero : g.coeff 0 = 0 := by
  rw [g, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg two_ne_zero']

lemma coeff_one_zero' : (1 : AddMonoidAlgebra ℂ (ZMod 4)).coeff 0 = 1 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]

lemma add_ne_zero : (1 + g : AddMonoidAlgebra ℂ (ZMod 4)) ≠ 0 := by
  intro h
  have h0 : (1 + g : AddMonoidAlgebra ℂ (ZMod 4)).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_zero', coeff_g_zero, add_zero]
  rw [h] at h0
  simp at h0

lemma sub_ne_zero' : (1 - g : AddMonoidAlgebra ℂ (ZMod 4)) ≠ 0 := by
  intro h
  have h0 : (1 - g : AddMonoidAlgebra ℂ (ZMod 4)).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_one_zero', coeff_g_zero, sub_zero]
  rw [h] at h0
  simp at h0

lemma support_one : (1 : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support ⊆ {0} := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.support_single_subset

lemma support_g : g.coeff.support ⊆ {2} := by
  rw [g, AddMonoidAlgebra.coeff_single]
  exact Finsupp.support_single_subset

lemma card_add : (1 + g : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support.card ≤ 2 := by
  have h : (1 + g : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support ⊆ ({0} ∪ {2} : Finset (ZMod 4)) := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.support_add.trans (Finset.union_subset_union support_one support_g)
  calc (1 + g : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support.card
      ≤ ({0} ∪ {2} : Finset (ZMod 4)).card := Finset.card_le_card h
    _ ≤ 2 := by decide

lemma card_sub : (1 - g : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support.card ≤ 2 := by
  have h : (1 - g : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support ⊆ ({0} ∪ {2} : Finset (ZMod 4)) := by
    rw [AddMonoidAlgebra.coeff_sub]
    exact Finsupp.support_sub.trans (Finset.union_subset_union support_one support_g)
  calc (1 - g : AddMonoidAlgebra ℂ (ZMod 4)).coeff.support.card
      ≤ ({0} ∪ {2} : Finset (ZMod 4)).card := Finset.card_le_card h
    _ ≤ 2 := by decide

lemma mul_eq_zero' : (1 + g) * (1 - g) = (0 : AddMonoidAlgebra ℂ (ZMod 4)) := by
  have e : (1 + g) * (1 - g) = 1 - g * g := by ring
  rw [e, g_mul_g, sub_self]

end OMA.Disproof_mo_294475

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294475.main) := by
  intro h
  have h4 := h 4 (by norm_num) (1 + OMA.Disproof_mo_294475.g) (1 - OMA.Disproof_mo_294475.g)
    OMA.Disproof_mo_294475.add_ne_zero OMA.Disproof_mo_294475.sub_ne_zero'
    OMA.Disproof_mo_294475.mul_eq_zero'
  have h1 := OMA.Disproof_mo_294475.card_add
  have h2 := OMA.Disproof_mo_294475.card_sub
  omega
