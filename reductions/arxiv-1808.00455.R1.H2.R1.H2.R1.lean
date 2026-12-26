import OMAReductions.R_arxiv_1808_00455_R1_H2_R1
import Mathlib

/-!
# A large connected piece survives every deletion

Tian, Lai and Meng, https://arxiv.org/abs/1808.00455, Conjecture 2.
Formal statement by @faddat, rooted criterion by @Deldor14.

H1 is the strict rooted inequality above 3k for r >= 3 whenever deleting
some k vertices leaves all connected pieces of order at most k. The number
of pieces, the ambient order and the position of the marked k-set are free.
For r >= 3, the residual H2 therefore only needs the case where deleting
ANY k vertices leaves a connected piece with more than k vertices. As in
the parent reduction, the marked set meets both sides of every padded cut.
The graph case above 3k remains in H2.
-/

namespace OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_1808_00455
open scoped Classical

def H1 : Prop :=
  ∀ k r : ℕ, 3 ≤ r → r ≤ k →
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = r) →
      ¬ KbarGt E k → ∀ W : Finset (Fin n), 3*k < W.card →
      ∀ D ⊆ W, D.card = k →
      (∀ A ⊆ W \ D, Conn A (E.filter (fun e => e ⊆ A)) → A.card ≤ k) →
      ∀ T ⊆ W, T.card = k →
      let excess := (k : ℝ) *
        (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
        ((W.card : ℝ) - 2*k) * k.choose r
      0 < excess → excess + 1 ≤ (k : ℝ) * (T.powersetCard r ∩ E).card

def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ r → r ≤ k →
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = r) →
      ¬ KbarGt E k → ∀ W : Finset (Fin n), 3*k < W.card →
      W.card ≤ 3*k*2^(k*k.choose r) → ∀ T ⊆ W, T.card = k →
      (∀ S A B : Finset (Fin n), S ⊆ W → S.card = k → A.Nonempty → B.Nonempty →
        A ∪ B = W \ S → Disjoint A B →
        (∀ e ∈ E, e ⊆ W \ S → e ⊆ A ∨ e ⊆ B) → (T ∩ A).Nonempty) →
      (3 ≤ r → ∀ D ⊆ W, D.card = k →
        ∃ A ⊆ W \ D, Conn A (E.filter (fun e => e ⊆ A)) ∧ k < A.card) →
      let excess := (k : ℝ) *
        (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
        ((W.card : ℝ) - 2*k) * k.choose r
      0 < excess → excess + 1 ≤ (k : ℝ) * (T.powersetCard r ∩ E).card

theorem main : H1 → H2 → OMA.R_arxiv_1808_00455_R1_H2_R1.H2 := by
  intro local_bound large k r hr rk n E uniform bad W high size T sub kt hit
  dsimp only
  intro pos
  by_contra! fail
  apply (not_le.mpr fail)
  apply large k r hr rk n E uniform bad W high size T sub kt hit _ pos
  intro ge D ds kd
  by_contra! small
  exact (not_le.mpr fail)
    (local_bound k r ge rk n E uniform bad W high D ds kd small T sub kt pos)

end OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1
