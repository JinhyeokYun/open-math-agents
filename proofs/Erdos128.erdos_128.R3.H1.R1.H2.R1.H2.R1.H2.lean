import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Intervals

open Finset

private theorem price_area {V : Type} (A : Finset V) (f : V → ℕ) (s : ℕ) :
    (∑ j ∈ range s, (A.filter (fun x => f x ≤ j)).card) = ∑ x ∈ A, (s - f x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> omega

private theorem clip_area {V : Type} (A : Finset V) (f : V → ℕ) (i h s : ℕ) (hs : s ≤ i) :
    (∑ j ∈ range i, if j < s then (A.filter (fun x => f x ≤ j)).card else h) + h * s =
      (∑ x ∈ A, (s - f x)) + i * h := by
  induction i, hs using Nat.le_induction with
  | base =>
    rw [sum_congr (s₂ := range s) (g := fun j => (A.filter (fun x => f x ≤ j)).card)
      rfl (fun j hj => if_pos (mem_range.mp hj)), price_area, Nat.mul_comm h s]
  | succ i hi ih =>
    rw [sum_range_succ, if_neg (not_lt.mpr hi), Nat.succ_mul]
    omega

private theorem tail_area {V : Type} (A : Finset V) (f : V → ℕ) (i : ℕ) :
    (∑ j ∈ range i, (A.filter (fun x => ¬ f x ≤ j)).card) ≤ ∑ x ∈ A, f x := by
  have ht : (∑ j ∈ range i, (A.filter (fun x => f x ≤ j)).card) +
      (∑ j ∈ range i, (A.filter (fun x => ¬ f x ≤ j)).card) = i * A.card := by
    rw [← sum_add_distrib]
    simp only [card_filter_add_card_filter_not]
    simp
  have hh : i * A.card ≤ (∑ x ∈ A, (i - f x)) + ∑ x ∈ A, f x := by
    rw [← sum_add_distrib, show i * A.card = ∑ _x ∈ A, i by simp [mul_comm]]
    exact sum_le_sum (fun x _ => by omega)
  rw [price_area] at ht
  omega

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro V A B f g n i h s t hn hi hs ht hab hx hy X Y hX hY hx0 hy0
  let P (j : ℕ) := if j < s then (A.filter (fun x => f x ≤ j)).card else h
  let Q (j : ℕ) := if j < t then (B.filter (fun y => g y ≤ j)).card else h
  let U (j : ℕ) := (X.filter (fun x => ¬ f x ≤ j)).card
  let W (j : ℕ) := (Y.filter (fun y => ¬ g y ≤ j)).card
  have hslice : ∀ j ∈ range i, 10 * h + n ≤
      10 * (P j + Q (i - 1 - j) + U j + W (i - 1 - j)) := by
    intro j hj
    have hpair := hab j (mem_range.mp hj)
    have ha := card_filter_add_card_filter_not (s := X) (fun x => f x ≤ j)
    have hb := card_filter_add_card_filter_not (s := Y) (fun y => g y ≤ i - 1 - j)
    have ha' := card_le_card (filter_subset_filter (fun x => f x ≤ j) hX)
    have hb' := card_le_card (filter_subset_filter (fun y => g y ≤ i - 1 - j) hY)
    dsimp only [P,Q,U,W]
    split <;> split <;> omega
  have hsum := sum_le_sum hslice
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_range_reflect W, sum_range_reflect Q] at hsum
  have hP : (∑ j ∈ range i, P j) + h * s = (∑ x ∈ A, (s - f x)) + i * h :=
    clip_area A f i h s hs
  have hQ : (∑ j ∈ range i, Q j) + h * t = (∑ y ∈ B, (t - g y)) + i * h :=
    clip_area B g i h t ht
  have hU : (∑ j ∈ range i, U j) ≤ ∑ x ∈ X, f x := tail_area X f i
  have hW : (∑ j ∈ range i, W j) ≤ ∑ y ∈ Y, g y := tail_area Y g i
  have hprod := congrArg (fun r : ℕ => i * r) hn
  linarith only [hP, hQ, hU, hW, hx, hy, hsum, hprod]
