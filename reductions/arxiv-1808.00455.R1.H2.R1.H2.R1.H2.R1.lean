import OMAReductions.R_arxiv_1808_00455_R1_H2_R1_H2_R1
import Mathlib

/-!
# A strict two-root constraint on both sides of every separation

Tian, Lai and Meng, https://arxiv.org/abs/1808.00455, Conjecture 2.
Formal statement by @faddat, rooted criterion by @Deldor14.

For a piece Y of order k+a, let C(Y) be choose(a,r) minus the number of
missing edges. H1 bounds this quantity simultaneously for every mark U
and every a-set P. The private part of any V contained in P and containing
P ∩ U must pay its actual induced edge density. P, U and the separator
are allowed to overlap. No restriction on a, on U or on the number and
orders of the components is imposed. The first bound uses the potential
from the proof of R1.H2.R1.H1. The second is a separate two-root estimate.

In H2 a violation requires k*C(S ∪ A) to be at least L for every ordered
cut. The two estimates are imposed at this necessary lower bound, including
the strict case. For example, when |A|=k take P=S, U=T ∩ (S ∪ A).
If e(U)>0 then each V requires C(S ∪ B) to exceed the linear term plus
e(T ∩ (S ∪ B)) plus |T ∩ A| times the private density of V.
Thus even one sufficiently dense subregion rules the cut out. The graph
case is unchanged.
-/

namespace OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_1808_00455
open scoped Classical

def H1 : Prop :=
  ∀ k r : ℕ, 3 ≤ r → r ≤ k →
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = r) →
      ¬ KbarGt E k → ∀ Y : Finset (Fin n), k < Y.card →
      let h := fun t : ℕ => (t.choose r : ℝ)
      let e := fun X : Finset (Fin n) => ((X.powersetCard r ∩ E).card : ℝ)
      let C := h (Y.card-k) - (Y.powersetCard r \ E).card
      ∀ U ⊆ Y, C ≤ e U + max 0 (h (Y.card-k) - h U.card) / ((2:ℝ)^r-1) ∧
        ∀ P ⊆ Y, P.card = Y.card-k → ∀ V ⊆ P, P ∩ U ⊂ V →
          let Z := P ∩ U
          let x := ((U \ P).card:ℝ)
          let y := ((V \ U).card:ℝ)
          let lhs := y * (C - e P + e Z - e U) + x * (e V - e Z)
          lhs ≤ 0 ∧
            (0 < x → 0 < e U ∨ (0 < Z.card ∧ r ≤ U.card ∧ U.card < V.card) → lhs < 0)

def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ r → r ≤ k →
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = r) →
      ¬ KbarGt E k → ∀ W : Finset (Fin n), 3*k < W.card →
      W.card ≤ 3*k*2^(k*k.choose r) → ∀ T ⊆ W, T.card = k →
      let h := fun t : ℕ => (t.choose r : ℝ)
      let e := fun X : Finset (Fin n) => ((X.powersetCard r ∩ E).card : ℝ)
      let C := fun X : Finset (Fin n) => h (X.card-k) - (X.powersetCard r \ E).card
      let q := ((W.card:ℝ)-2*k) * h k
      (∀ S A B : Finset (Fin n), S ⊆ W → S.card = k → A.Nonempty → B.Nonempty →
        A ∪ B = W \ S → Disjoint A B →
        (∀ e ∈ E, e ⊆ W \ S → e ⊆ A ∨ e ⊆ B) →
        (T ∩ A).Nonempty ∧ (3 ≤ r →
          let L := max 1 ((k:ℝ)*e T) + q + k * (e S - h k - C (S ∪ B))
          ∀ U ⊆ S ∪ A, L ≤ k * (e U + max 0 (h A.card - h U.card) / ((2:ℝ)^r-1)) ∧
            ∀ P ⊆ S ∪ A, P.card = A.card → ∀ V ⊆ P, P ∩ U ⊂ V →
              let Z := P ∩ U
              let x := ((U \ P).card:ℝ)
              let y := ((V \ U).card:ℝ)
              let lhs := y * (L - k * (e P - e Z + e U)) + k * x * (e V - e Z)
              lhs ≤ 0 ∧
                (0 < x → 0 < e U ∨ (0 < Z.card ∧ r ≤ U.card ∧ U.card < V.card) → lhs < 0))) →
      (3 ≤ r → ∀ D ⊆ W, D.card = k →
        ∃ A ⊆ W \ D, Conn A (E.filter (fun e => e ⊆ A)) ∧ k < A.card) →
      let excess := k * C W - q
      0 < excess → excess + 1 ≤ k * e T

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1.H2 := by
  intro local_bound large k r hr rk n E un bad W high size T sub kt hit many
  let h := fun t : ℕ => (t.choose r : ℝ)
  let e := fun X : Finset (Fin n) => ((X.powersetCard r ∩ E).card : ℝ)
  let C := fun X : Finset (Fin n) => h (X.card-k) - (X.powersetCard r \ E).card
  let q := ((W.card:ℝ)-2*k) * h k
  change 0 < k * C W - q → k * C W - q + 1 ≤ k * e T
  intro pos
  by_contra! fail
  apply (not_le.mpr fail)
  apply large k r hr rk n E un bad W high size T sub kt _ many pos
  intro S A B hs sk a b hu hd cut
  refine ⟨hit S A B hs sk a b hu hd cut,?_⟩
  intro ge
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have arm (X : Finset (Fin n)) (hx : X ⊆ A ∪ B) : (S ∪ X).card = k+X.card := by
    rw [hu] at hx
    have dj : Disjoint S X := disjoint_sdiff.mono_right hx
    rw [card_union_of_disjoint dj,sk]
  have la := arm A subset_union_left
  have lb := arm B subset_union_right
  have pa := card_pos.mpr a
  have join : C W + e S - h k ≤ C (S ∪ A) + C (S ∪ B) := by
    have cnt := OMA.R_arxiv_1808_00455_R1.missed_cross hs hu hd cut (r:=r)
    rw [card_sdiff_of_subset hs,sk] at cnt
    have c := Nat.cast_le (α:=ℝ) |>.mpr cnt
    push_cast at c
    have bal := card_sdiff_add_card_inter (S.powersetCard r) E
    rw [card_powersetCard,sk] at bal
    have score : ((S.powersetCard r \ E).card : ℝ) + e S = h k := by
      unfold e h
      rw [← Nat.cast_add,bal]
    unfold C h
    unfold h at score
    rw [la,lb,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    linarith only [c,score]
  have rounded : max 1 ((k:ℝ)*e T) ≤ k * C W - q := by
    let d : ℤ := (k:ℤ) * (((W.card-k).choose r:ℤ) - (W.powersetCard r \ E).card) -
      ((W.card:ℤ)-2*k) * k.choose r
    let m : ℤ := (k:ℤ) * (T.powersetCard r ∩ E).card
    have xd : (d:ℝ) = k * C W - q := by unfold d C q h; push_cast; rfl
    have xm : (m:ℝ) = k * e T := by unfold m e; push_cast; rfl
    rw [← xd,← xm]
    rw [← xd] at pos fail
    rw [← xm] at fail
    have xp : 0 < d := by exact_mod_cast pos
    have xf : m < d + 1 := by exact_mod_cast fail
    exact max_le (by exact_mod_cast (show 1 ≤ d by omega))
      (by exact_mod_cast (show m ≤ d by omega))
  let L := max 1 ((k:ℝ)*e T) + q + k * (e S - h k - C (S ∪ B))
  have cost : L ≤ k * C (S ∪ A) := by
    unfold L
    linarith only [rounded,mul_le_mul_of_nonneg_left join K.le]
  dsimp only
  intro U us
  have p := local_bound k r ge rk n E un bad (S ∪ A) (by omega) U us
  change C (S ∪ A) ≤ e U + max 0 (h ((S ∪ A).card-k) - h U.card) / ((2:ℝ)^r-1) ∧ _ at p
  refine ⟨?_,?_⟩
  · have q₁ := p.1
    rw [la,Nat.add_sub_cancel_left] at q₁
    exact cost.trans (mul_le_mul_of_nonneg_left q₁ K.le)
  intro P ps cp V vp zv
  have hp := p.2 P ps (by omega) V vp zv
  let x := ((U \ P).card:ℝ)
  let y := ((V \ U).card:ℝ)
  let Z := P ∩ U
  have y0 : 0 ≤ y := Nat.cast_nonneg _
  have trans : y * (L - k * (e P - e Z + e U)) + k * x * (e V - e Z) ≤
      k * (y * (C (S ∪ A) - e P + e Z - e U) + x * (e V - e Z)) := by
    linarith only [mul_le_mul_of_nonneg_left cost y0]
  refine ⟨trans.trans (mul_nonpos_of_nonneg_of_nonpos K.le hp.1),?_⟩
  intro hx strict
  exact trans.trans_lt (mul_neg_of_pos_of_neg K (hp.2 hx strict))

end OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1_H2_R1
