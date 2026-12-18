import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1

/-
# A shared missing-edge account for pentagonal stability

H1 gives a sparse half if an induced pentagon preimage contains at
least 49n/50 vertices, or if 5000 e(G) ≥ 991 n². The parent thresholds
are 63n/64 vertices and 40960 e(G) ≥ 8133 n², respectively.

In a putative counterexample, two adjacent exceptional vertices have
disjoint ordinary neighbourhoods. Thus their two sets of missing
rectangles are disjoint, even though missing rectangles from unrelated
vertices may overlap. The proof uses this to fund every exceptional
edge from its endpoint accounts. A maximum-degree vertex supplies
a high five-cycle at the smaller density threshold.

H2 retains the open cases, including the stricter ceiling for the
degree sum along every five-cycle. The reduction uses the existing
two-contact lemma, with its full assignment of vertices.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (991 * Fintype.card V ^ 2 ≤ 5000 * G.edgeSet.ncard ∨
      ∃ (T : Finset V) (φ : V → Fin 5), 49 * Fintype.card V ≤ 50 * T.card ∧
        ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5000 * G.edgeSet.ncard < 991 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (∀ (T : Finset V) (φ : V → Fin 5),
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
      50 * T.card < 49 * Fintype.card V) →
    (∀ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) →
      50 * (∑ i, (G.neighborSet (a i)).ncard) < 99 * Fintype.card V) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
      Fintype.card V ^ 2 <
        50 * (G.neighborSet u \ G.neighborSet w).ncard *
          (Fintype.card V / 2 - (G.neighborSet u).ncard) ∧
      Fintype.card V ^ 2 <
        50 * (G.neighborSet w \ G.neighborSet u).ncard *
          (Fintype.card V / 2 - (G.neighborSet w).ncard) ∧
      50 * (G.neighborSet u ∩ G.neighborSet w).ncard < 11 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2 V _ G hf hn hl _ hm ha h3 h4 _ _ hv hw
  by_cases he : 991 * Fintype.card V ^ 2 ≤ 5000 * G.edgeSet.ncard
  · exact h1 V G hf (.inl he)
  by_cases hc : ∃ (T : Finset V) (φ : V → Fin 5), 49 * Fintype.card V ≤ 50 * T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u
  · exact h1 V G hf (.inr hc)
  have hfar (T : Finset V) (φ : V → Fin 5)
      (h : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) :
      50 * T.card < 49 * Fintype.card V :=
    lt_of_not_ge (fun hT ↦ hc ⟨T,φ,hT,h⟩)
  refine h2 V G hf hn hl (lt_of_not_ge he) hm ha h3 h4 hfar ?_ hv hw
  intro a hadj
  obtain ⟨T,φ,hφ,hs⟩ := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2.two_contacts G hf a hadj
  have h := hfar T φ hφ
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1
