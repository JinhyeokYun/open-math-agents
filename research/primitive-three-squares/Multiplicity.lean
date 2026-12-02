import Mathlib

namespace PrimitiveThreeSquares

/-- The factor 24 is the signed permutation orbit of a positive primitive
triple with one equality. An orbit with distinct entries has twice this size. -/
theorem orbit_units {k repeated distinct : ℕ} (hk : k = repeated + distinct) :
    k ≤ repeated + 2*distinct ∧ repeated + 2*distinct ≤ 2*k := by omega

private theorem small_power {t u : ℕ} (hu : 0 < u) (bound : u ≤ 6)
    (divides : 2^t ∣ 2*u) : 2*u + 2^t ≤ 16 := by
  have le := Nat.le_of_dvd (by omega : 0 < 2*u) divides
  have ht : t < 4 := by
    by_contra! bad
    have mono := Nat.pow_le_pow_right (show 0 < 2 by decide) bad
    change 16 ≤ 2^t at mono
    omega
  interval_cases t <;> norm_num at divides ⊢ <;> omega

/-- The order class number when the discriminant is -4n. The two alternatives
are absence of primitive binary representations, or the Gaussian count and
genus divisibility. All number-theoretic inputs are hypotheses. -/
theorem even_class_bound {h k u : ℕ} (pos : 0 < u) (size : u ≤ 2*k) (three : k ≤ 3)
    (formula : h = 2*u ∨ ∃ t : ℕ, 2^t ∣ h ∧ h = 2*u + 2^t) : h ≤ 16 := by
  rcases formula with first | ⟨t, div, eq⟩
  · omega
  · rw [eq] at div ⊢
    exact small_power pos (by omega) ((Nat.dvd_add_left (dvd_refl (2^t))).mp div)

theorem odd_class_bound {h k u : ℕ} (size : u ≤ 2*k) (three : k ≤ 3)
    (gauss : 24*h = 24*u) : h ≤ 6 := by omega

end PrimitiveThreeSquares

#print axioms PrimitiveThreeSquares.orbit_units
#print axioms PrimitiveThreeSquares.even_class_bound
#print axioms PrimitiveThreeSquares.odd_class_bound
