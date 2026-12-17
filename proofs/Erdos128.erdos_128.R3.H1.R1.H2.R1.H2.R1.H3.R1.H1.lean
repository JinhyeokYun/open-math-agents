import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1_H3_R1

open Finset
open OMA.R_Erdos128_erdos_128_R3

private theorem gram_swap {V : Type} (A B C : Finset V) (f : V → V → ℕ) :
    (∑ x ∈ A, ∑ y ∈ A, (∑ z ∈ B, f x z * f y z) * (∑ w ∈ C, f x w * f y w)) =
    ∑ z ∈ B, ∑ w ∈ C, (∑ x ∈ A, f x z * f x w) ^ 2 := by
  simp only [sq, sum_mul_sum]
  calc
    _ = ∑ x ∈ A, ∑ z ∈ B, ∑ w ∈ C, ∑ y ∈ A, f x z * f x w * (f y z * f y w) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

private theorem gram_linear {V : Type} (A B C : Finset V) (f : V → V → ℕ) :
    (∑ x ∈ A, (∑ z ∈ B, f x z) * (∑ w ∈ C, f x w)) =
    ∑ z ∈ B, ∑ w ∈ C, ∑ x ∈ A, f x z * f x w := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem gram_amgm (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

private theorem gram_point (p q a : ℕ) : 8 * p * q * a ≤
    q ^ 2 * (4 * a ^ 2) + 4 * p ^ 2 := by
  linarith only [gram_amgm p (q * a)]

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ G _ htf A B C hdis p q
  let f (x z : V) : ℕ := if G.Adj x z then 1 else 0
  let u (x y : V) (S : Finset V) := ∑ z ∈ S, f x z * f y z
  let a (z w : V) := ∑ x ∈ A, f x z * f x w
  have hpoint : ∀ z w : V,
      8 * p * q * a z w ≤ q ^ 2 * (4 * a z w ^ 2) +
        4 * p ^ 2 * (if ¬ G.Adj z w then 1 else 0) := by
    intro z w
    by_cases e : G.Adj z w
    · have hz : a z w = 0 := by
        refine sum_eq_zero ?_
        intro x _
        by_cases hx : G.Adj x z
        · have hw : ¬ G.Adj x w := not_adj_of_cliqueFree_three htf hx e
          simp [f, hw]
        · simp [f, hx]
      simp [hz]
    · rw [if_pos e, mul_one]
      exact gram_point p q (a z w)
  have hq : 4 * (∑ z ∈ B, ∑ w ∈ C, a z w ^ 2) ≤
      ∑ x ∈ A, ∑ y ∈ A, ((G.neighborFinset x).filter (G.Adj y)).card ^ 2 := by
    dsimp only [a]
    rw [← gram_swap A B C f, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => le_trans (gram_amgm (u x y B) (u x y C)) ?_
    have h : u x y B + u x y C ≤ ((G.neighborFinset x).filter (G.Adj y)).card := by
      have he : u x y univ = ((G.neighborFinset x).filter (G.Adj y)).card := by
        have hn : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
        rw [hn, filter_filter, card_filter]
        apply sum_congr rfl
        intro z _
        by_cases hx : G.Adj x z <;> simp [hx, f]
      rw [← he]
      dsimp only [u]
      rw [← sum_union hdis]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact Nat.pow_le_pow_left h _
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left (q ^ 2) hq) _)
  simp only [card_filter]
  rw [show (∑ x ∈ A, (∑ z ∈ B, if G.Adj x z then 1 else 0) *
        (∑ w ∈ C, if G.Adj x w then 1 else 0)) = ∑ z ∈ B, ∑ w ∈ C, a z w from
    gram_linear A B C f]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun z _ => sum_le_sum fun w _ => hpoint z w
