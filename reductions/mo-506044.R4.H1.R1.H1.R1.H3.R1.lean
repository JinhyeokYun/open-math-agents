import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1
import Mathlib

/-!
# From the linear cutoff 1024(k−2)+2 down to 9k−13

Brendan McKay, https://mathoverflow.net/questions/506044.
The statement was formalized by @SantaDemolisher. We use @samuelmichelich's
R4, @a458312's R4.H1.R1 (#344183) and the preceding odd and triple bounds.
See also @xor2k and @Jianxiang21 in R2 and @Falcury in R3.H1.R2 (#300916).

H1 makes a single pair optimal for every k ≥ 4 once v ≥ 9k−13.
H2 is the five remaining cases for triples, and H3 the intervening range
for larger subsets. Even though the reduction only needs H1 up to the
previous cutoff, H1 has no upper bound on the number of vertices.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1
open Finset OMA.S_mo_506044

def H1 : Prop := ∀ n k : ℕ, 4 ≤ k → 9*k ≤ n+13 →
    ∀ w : Finset (Fin n) → ℝ, ((n-2).choose (k-2) : ℝ) * moment k 4 w ≤ (moment k 2 w)^2

def H2 : Prop := ∀ v : ℕ, 8 ≤ v → v ≤ 12 →
    ∃ (A : Finset (Fin v)) (u t z : ℝ),
      let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment 3 2 w ∧ IsLeast (admissible v 3) (moment 3 4 w / moment 3 2 w ^ 2)

def H3 : Prop := ∀ v k : ℕ, 4 ≤ k → 2*k+2 ≤ v → v+13 < 9*k →
    ∃ (A : Finset (Fin v)) (u t z : ℝ),
      let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R4_H1_R1_H1_R1.H3 := by
  intro large three other v k hk hv _hprev htriple
  by_cases h : k = 3
  · subst k
    exact three v (by omega) (htriple rfl)
  have hk4 : 4 ≤ k := by omega
  by_cases hsmall : v+13 < 9*k
  · exact other v k hk4 hv hsmall
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := 2)
    (by simpa using (show 2 ≤ v by omega))
  let N := ((v-2).choose (k-2) : ℝ)
  have hp : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  have hN (p : ℕ) (h : p ≠ 0) : moment k p (twoClass A 0 0) = N :=
    McKayPrior.single_moment A ha (by omega) p h
  have h2 : 0 < moment k 2 (twoClass A 0 0) := by rw [hN 2 (by decide)]; exact hp
  refine ⟨A,1,0,0,h2,SliceSharp.least (twoClass A 0 0) h2 ?_⟩
  intro a
  rw [hN 4 (by decide),hN 2 (by decide)]
  have hh : N / N^2 = N⁻¹ := by field_simp
  rw [hh,← div_eq_inv_mul]
  exact (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact large v k hk4 (by omega) a)

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1
