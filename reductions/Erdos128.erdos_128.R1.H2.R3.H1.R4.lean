import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

/-!
# Three pair matchings and the sparse-half problem

Choose three disjoint sets A, B, C. Use a matching across each pair.
The two matchings touching one set may share vertices. H1 bounds the
induced cost on their union using the three matching sizes, the costs
within the sets, and the costs within the six unmatched parts.
The latter terms vanish for independent sets.

H2 is the remaining problem under strict tests for all such triples
and arbitrary background vertices. The proof of H1 counts the two
cyclic orientations separately and applies Mantel to their remainders.
The parent filter formulation is due to @PetrouilFan.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R4

open Finset
open Classical

private theorem split_cost {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X D : Finset V) (hd : Disjoint X D) :
    (∑ v ∈ X ∪ D, ((X ∪ D).filter (G.Adj v)).card) =
    (∑ v ∈ X, (X.filter (G.Adj v)).card) +
    (∑ v ∈ D, (D.filter (G.Adj v)).card) +
    2 * ∑ v ∈ X, (D.filter (G.Adj v)).card := by
  have hf (v : V) : ((X ∪ D).filter (G.Adj v)).card =
      (X.filter (G.Adj v)).card + (D.filter (G.Adj v)).card := by
    rw [filter_union, card_union_of_disjoint
      (hd.mono (filter_subset _ _) (filter_subset _ _))]
  have hs : (∑ v ∈ D, (X.filter (G.Adj v)).card) =
      ∑ v ∈ X, (D.filter (G.Adj v)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  simp only [hf, sum_union hd, sum_add_distrib, hs]
  omega

/-- Edge incidences in a union controlled by the three matching sizes. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
  ∀ (A B C AB BA BC CB CA AC : Finset V)
    (f : ↥AB ≃ ↥BA) (g : ↥BC ≃ ↥CB) (h : ↥CA ≃ ↥AC),
    Disjoint A B → Disjoint A C → Disjoint B C →
    AB ⊆ A → BA ⊆ B → BC ⊆ B → CB ⊆ C → CA ⊆ C → AC ⊆ A →
    (∀ x : ↥AB, G.Adj x.val (f x).val) →
    (∀ x : ↥BC, G.Adj x.val (g x).val) →
    (∀ x : ↥CA, G.Adj x.val (h x).val) →
    let e := fun S T : Finset V => ∑ v ∈ S, (T.filter (G.Adj v)).card
    let D := A ∪ B ∪ C
    let t := AB.card + BC.card + CA.card
    let credit := e (A \ AB) (A \ AB) + e (B \ BC) (B \ BC) + e (C \ CA) (C \ CA) +
      e (A \ AC) (A \ AC) + e (B \ BA) (B \ BA) + e (C \ CB) (C \ CB)
    let budget := D.card ^ 2 + 2 * (AB.card ^ 2 + BC.card ^ 2 + CA.card ^ 2 +
      e A A + e B B + e C C)
    2 * e D D + t ^ 2 + credit ≤ budget

/-- Every candidate half must exceed the budget even after taking account
of three simultaneous pair matchings in any chosen part of it. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ (A B C AB BA BC CB CA AC : Finset V)
       (f : ↥AB ≃ ↥BA) (g : ↥BC ≃ ↥CB) (h : ↥CA ≃ ↥AC),
       Disjoint A B → Disjoint A C → Disjoint B C →
       AB ⊆ A → BA ⊆ B → BC ⊆ B → CB ⊆ C → CA ⊆ C → AC ⊆ A →
       (∀ x : ↥AB, G.Adj x.val (f x).val) →
       (∀ x : ↥BC, G.Adj x.val (g x).val) →
       (∀ x : ↥CA, G.Adj x.val (h x).val) →
       let e := fun S T : Finset V => ∑ v ∈ S, (T.filter (G.Adj v)).card
       let D := A ∪ B ∪ C
       let t := AB.card + BC.card + CA.card
       let credit := e (A \ AB) (A \ AB) + e (B \ BC) (B \ BC) + e (C \ CA) (C \ CA) +
         e (A \ AC) (A \ AC) + e (B \ BA) (B \ BA) + e (C \ CB) (C \ CB)
       let budget := D.card ^ 2 + 2 * (AB.card ^ 2 + BC.card ^ 2 + CA.card ^ 2 +
         e A A + e B B + e C C)
       ∀ X : Finset V, Disjoint X D → 2 * (X.card + D.card) + 1 ≥ Fintype.card V →
         2 * Fintype.card V ^ 2 + 25 * (t ^ 2 + credit) <
           25 * (budget + 2 * e X X + 4 * e X D)) →
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3.H1 := by
  classical
  intro hb hrs V inst G htri hlo hhi
  by_contra hno
  apply hno
  apply hrs V G htri hlo hhi
  intro A B C AB BA BC CB CA AC f g h dab dac dbc ab ba bc cb ca ac hf hg hh
    e D t credit budget X hd hsize
  have hc : 2 * e D D + t ^ 2 + credit ≤ budget :=
    hb V G htri A B C AB BA BC CB CA AC f g h dab dac dbc ab ba bc cb ca ac hf hg hh
  by_contra! hbad
  apply hno
  refine ⟨X ∪ D, ?_, ?_⟩
  · rwa [card_union_of_disjoint hd]
  · rw [split_cost G X D hd]
    change 25 * (e X X + e D D + 2 * e X D) ≤ _
    omega

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R4
