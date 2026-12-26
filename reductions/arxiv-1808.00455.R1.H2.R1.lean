import OMAReductions.R_arxiv_1808_00455_R1
import Mathlib

/-!
# A rooted window and a crossing condition

Tian, Lai and Meng, https://arxiv.org/abs/1808.00455, Conjecture 2.
Formal statement by @faddat. We use @Deldor14's R1, including
missed_cross and the score inequality from its finite_window argument.
Compare @Cameron-Lyons's R3 and @brennanmceachran's graph notes.

H1 is a local inequality through order 3k, including its sharp right
endpoint, for every uniformity. In the larger window H2 is needed only
for roots that meet both sides of every padded separator. Indeed a
failure with a root contained on one side descends to a smaller failure
with the same root. We use ordered sides, so the one condition in H2
applies to each of them.
-/

namespace OMA.R_arxiv_1808_00455_R1_H2_R1

open Finset OMA.S_arxiv_1808_00455
open scoped Classical

def H1 : Prop :=
  ∀ k r : ℕ, 2 ≤ r → r ≤ k →
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = r) →
      ¬ KbarGt E k → ∀ W : Finset (Fin n), k < W.card → W.card ≤ 3*k →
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
      let excess := (k : ℝ) *
        (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
        ((W.card : ℝ) - 2*k) * k.choose r
      0 < excess → excess + 1 ≤ (k : ℝ) * (T.powersetCard r ∩ E).card

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → OMA.R_arxiv_1808_00455_R1.H2 := by
  intro short large k r hr rk n E uniform bad
  let D (W : Finset (Fin n)) := (k : ℝ) *
    (((W.card - k).choose r : ℝ) - ((W.powersetCard r \ E).card : ℝ)) -
    ((W.card : ℝ) - 2*k) * k.choose r
  have K : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  suffices full : ∀ W : Finset (Fin n), k < W.card → W.card ≤ 3*k*2^(k*k.choose r) →
      ∀ T ⊆ W, T.card = k → 0 < D W → D W + 1 ≤ (k:ℝ)*(T.powersetCard r ∩ E).card by
    intro W lo hi
    exact full W (by omega) hi
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro lo hi T sub kt pos
    by_cases sm : W.card ≤ 3*k
    · exact short k r hr rk n E uniform bad W lo sm T sub kt pos
    by_contra! violation
    apply (not_le.mpr violation)
    apply large k r hr rk n E uniform bad W (by omega) hi T sub kt _ pos
    intro S A B hs sk a b hu hd cut
    by_contra empty
    have root : T ⊆ S ∪ B := by
      intro i it
      by_cases ins : i ∈ S
      · exact mem_union_left _ ins
      have iu : i ∈ A ∪ B := hu.symm ▸ (mem_sdiff.mpr ⟨sub it,ins⟩ : i ∈ W \ S)
      exact mem_union_right _ ((mem_union.mp iu).resolve_left
        (fun ia => empty ⟨i,mem_inter.mpr ⟨it,ia⟩⟩))
    have sizes := card_sdiff_add_card_eq_card hs
    rw [← hu,card_union_of_disjoint hd,sk] at sizes
    have ha := card_pos.mpr a
    have hb := card_pos.mpr b
    have arm (X : Finset (Fin n)) (hx : X ⊆ A ∪ B) (lt : k + X.card < W.card) :
        (S ∪ X).card = k+X.card ∧ S ∪ X ⊂ W := by
      rw [hu] at hx
      have dj : Disjoint S X := disjoint_sdiff.mono_right hx
      have sz : (S ∪ X).card = k+X.card := by rw [card_union_of_disjoint dj,sk]
      refine ⟨sz,union_subset hs (hx.trans sdiff_subset),?_⟩
      intro g
      have := card_le_card g
      omega
    obtain ⟨la,ca⟩ := arm A subset_union_left (by omega)
    obtain ⟨lb,cb⟩ := arm B subset_union_right (by omega)
    let s := (k:ℝ)*(S.powersetCard r ∩ E).card
    have cap : D (S ∪ A) ≤ s := by
      by_cases hp : 0 < D (S ∪ A)
      · have q : D (S ∪ A)+1 ≤ s :=
          ih (S ∪ A) ca (by omega) (by omega) S subset_union_left sk hp
        linarith only [q]
      exact (le_of_not_gt hp).trans (mul_nonneg K (Nat.cast_nonneg _))
    have join : D W ≤ D (S ∪ A) + D (S ∪ B) - s := by
      have cnt := OMA.R_arxiv_1808_00455_R1.missed_cross hs hu hd cut (r:=r)
      rw [card_sdiff_of_subset hs,sk] at cnt
      have c := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr cnt) K
      push_cast at c
      have bal := card_sdiff_add_card_inter (S.powersetCard r) E
      rw [card_powersetCard,sk] at bal
      have score : (k:ℝ) * ((S.powersetCard r \ E).card : ℝ) + s = (k:ℝ) * k.choose r := by
        unfold s
        rw [← mul_add,← Nat.cast_add,bal]
      have mass : (W.card : ℝ) * k.choose r =
          ((k:ℝ)+A.card+B.card) * k.choose r := by
        rw [show W.card = k+A.card+B.card by omega,Nat.cast_add,Nat.cast_add]
      unfold D
      rw [la,lb,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_add]
      linarith only [c,mass,score]
    have down : D W ≤ D (S ∪ B) := by linarith only [cap,join]
    have child := ih (S ∪ B) cb (by omega) (by omega) T root kt (pos.trans_le down)
    linarith only [child,violation,down]

end OMA.R_arxiv_1808_00455_R1_H2_R1
