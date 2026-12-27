import OMAReductions.R_mo_506044_R3_H1_R2
import Mathlib

/-!
# Pair or triangle on sparse slices, and two interior comparisons

Source: https://mathoverflow.net/questions/506044 (Brendan McKay).
Credit: @SantaDemolisher for the statement, @Falcury for R3.H1.R2 and
the single-edge count, and the R3 authors for the complementary slice.

Put D = n-2 and K = k-2. In the range D ≥ 6K it suffices to test a single
edge and a triangle with two free weights. The two certificate domains
meet at K/D + 1/(4D) = 63/500. This is a boundary of two estimates,
not a claim about the location of a tie. In the lower domain the edge
wins or there is a strict triangle improvement. In the higher domain
a triangle attains the sharp constant. The theorem edge_test below
then recognizes the exact single-edge regime using triangles alone.

The two interior results treat both orientations and give the least
admissible constant. The very small orders are included explicitly in
the hypotheses. Neither of the incidence cutoffs of the parent is needed.
-/

namespace OMA.R_mo_506044_R3_H1_R2_H2_R1
open OMA.S_mo_506044

def H1 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → 500*(k-2)+125 ≤ 63*(n-2) →
    ∃ (A : Finset (Fin n)) (a b : ℝ),
      (A.card = 2 ∧ a = 0 ∧ b = 0 ∨
       A.card = 3 ∧ n+13 < 9*k ∧
        moment k 2 (twoClass A a b)^2 <
        ((n-2).choose (k-2) : ℝ) * moment k 4 (twoClass A a b)) ∧
      0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible n k)
        (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2)

def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → 6*k ≤ n+10 → 63*(n-2) ≤ 500*(k-2)+125 →
    ∃ (A : Finset (Fin n)) (a b : ℝ), A.card = 3 ∧
      0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible n k)
        (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2)

def H3 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → 2*k ≤ n →
    (n ≤ 2*k+1 ∨ (22 ≤ n ∧ 277*n+2200 ≤ 1000*k)) →
    ∀ j : ℕ, j = k ∨ j = n-k →
      ∃ (A : Finset (Fin n)) (a b : ℝ), 0 < moment j 2 (twoClass A a b) ∧
        IsLeast (admissible n j)
          (moment j 4 (twoClass A a b) / moment j 2 (twoClass A a b)^2)

def H4 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → 2*k+2 ≤ n → n+10 < 6*k →
    (n < 22 ∨ 1000*k ≤ 277*n+2200) →
    ∀ j : ℕ, j = k ∨ j = n-k →
      ∃ (A : Finset (Fin n)) (a b : ℝ), 0 < moment j 2 (twoClass A a b) ∧
        IsLeast (admissible n j)
          (moment j 4 (twoClass A a b) / moment j 2 (twoClass A a b)^2)

lemma sparse (low : H1) (high : H2) {n k : ℕ} (hk : 4 ≤ k) (hn : 6*k ≤ n+10) :
    ∃ (A : Finset (Fin n)) (a b : ℝ),
      (A.card = 2 ∧ a = 0 ∧ b = 0 ∨ A.card = 3) ∧
      0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible n k)
        (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  rcases le_total (500*(k-2)+125) (63*(n-2)) with lo|hi
  · obtain ⟨A,a,b,hc,hp,h⟩ := low n k hk lo
    exact ⟨A,a,b,hc.imp_right And.left,hp,h⟩
  · obtain ⟨A,a,b,hc,hp,h⟩ := high n k hk hn hi
    exact ⟨A,a,b,Or.inr hc,hp,h⟩

theorem edge_test (low : H1) (high : H2) {n k : ℕ} (hk : 4 ≤ k) (hn : 6*k ≤ n+10) :
    (∀ w : Finset (Fin n) → ℝ,
      ((n-2).choose (k-2) : ℝ) * moment k 4 w ≤ moment k 2 w ^ 2) ↔
    (∀ (A : Finset (Fin n)) (a b : ℝ), A.card = 3 →
      ((n-2).choose (k-2) : ℝ) * moment k 4 (twoClass A a b) ≤
        moment k 2 (twoClass A a b) ^ 2) := by
  refine ⟨fun h A a b _ => h _,fun test w => ?_⟩
  obtain ⟨A,a,b,shape,hp,best⟩ := sparse low high hk hn
  let N : ℝ := (n-2).choose (k-2)
  have hit : N * moment k 4 (twoClass A a b) ≤ moment k 2 (twoClass A a b)^2 := by
    rcases shape with ⟨h,rfl,rfl⟩ | h
    · have z := OMA.R_mo_506044_R3_H1_R2.single_moment A h (show 2 ≤ k by omega)
      rw [z 4 (by decide),z 2 (by decide),sq]
    · exact test A a b h
  have hN : 0 ≤ N := by unfold N; positivity
  have hq : N * (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hp),one_mul]
    exact hit
  exact (mul_le_mul_of_nonneg_left (best.1 w) hN).trans (by
    rw [← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hq (sq_nonneg (moment k 2 w)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_506044_R3_H1_R2.H2 := by
  intro low high central interior n k hk hn _ _ _ _ _
  have opt : ∃ (A : Finset (Fin n)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible n k)
        (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
    by_cases hs : 6*k ≤ n+10
    · obtain ⟨A,a,b,_,hp,best⟩ := sparse low high hk hs
      exact ⟨A,a,b,hp,best⟩
    by_cases hc : n ≤ 2*k+1 ∨ (22 ≤ n ∧ 277*n+2200 ≤ 1000*k)
    · exact central n k hk hn hc k (.inl rfl)
    exact interior n k hk (by omega) (by omega) (by omega) k (.inl rfl)
  obtain ⟨A,a,b,hp,best⟩ := opt
  refine ⟨A,a,b,hp,?_⟩
  intro w
  have h := best.1 w
  rw [div_mul_eq_mul_div] at h
  exact (le_div_iff₀ (sq_pos_of_pos hp)).mp h

end OMA.R_mo_506044_R3_H1_R2_H2_R1
