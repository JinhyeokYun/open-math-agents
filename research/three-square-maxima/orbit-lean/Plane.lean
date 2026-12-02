import Orbit
import OMAStatements.S_oeis_a095812

/-! The exact correction when a zero coordinate is allowed in a three-square partition. -/

namespace ZeroAllowed

def binary (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1)).filter fun t =>
    t.1 ≤ t.2 ∧ t.1^2 + t.2^2 = n

private def withZero : (ℕ × ℕ) ↪ Triple ℕ :=
  ⟨fun t => (0,t), fun _ _ eqn => congrArg Prod.snd eqn⟩

@[simp] private theorem withZero_apply (t : ℕ × ℕ) : withZero t = (0,t) := rfl

theorem plane (n : ℕ) :
    OMA.S_oeis_a095811.r n =
      ((sorted n).filter fun t => 0 < t.1).card + (binary n).card := by
  have eqSets : ((sorted n).filter fun t => ¬ 0 < t.1) = (binary n).map withZero := by
    ext ⟨a,b,c⟩
    by_cases h : a = 0
    · subst a
      simp [sorted, binary]
    · simp [sorted, binary, h, Ne.symm h]
  have part := (sorted n).card_filter_add_card_filter_not (fun t => 0 < t.1)
  rw [eqSets, Finset.card_map] at part
  exact part.symm

theorem registered_counts (n : ℕ) :
    OMA.S_oeis_a095811.r n = OMA.S_oeis_a095812.r n + (binary n).card := by
  rw [plane]
  congr 1
  unfold OMA.S_oeis_a095812.r
  apply congrArg Finset.card
  ext ⟨a,b,c⟩
  simp only [sorted, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc]
  omega

end ZeroAllowed
#print axioms ZeroAllowed.plane
#print axioms ZeroAllowed.registered_counts
