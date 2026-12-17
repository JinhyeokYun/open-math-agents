import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2

/-
# High edge density forces a large pentagonal core

For any triangle-free graph with independence number below 2n/5, write m
for the number of edges and p for the greatest degree sum on a five-cycle.
H1 gives, under 640m ≥ 127n², a five-cycle attaining this maximum and

  8p ≥ 15n,     (2n-p)(5p-9n) + 10m ≤ 2n².

The second inequality follows by charging the deficit of each cycle
vertex to every point able to replace it. The proof gives the inequality
without the edge threshold whenever a maximum five-walk is available.

In the remaining branch of the parent every such p satisfies 64p < 127n.
Thus the degree-sum inequality implies 40960m < 8133n². The reduction
uses the exact factorization at this endpoint. H2 retains this stronger
ceiling. It remains open.

The five-cycle stability approach is inspired by Norin and Yepremyan,
arXiv 1311.5818, and the earlier R2 argument in this project. The proof
uses the ancestor degree, triangle and edge-count lemmas.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*Fintype.card V) →
    127 * (Fintype.card V)^2 ≤ 640 * G.edgeSet.ncard →
    ∃ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) ∧
      let p := ∑ i, (G.neighborSet (a i)).ncard
      15*Fintype.card V ≤ 8*p ∧
        (2*Fintype.card V-p)*(5*p-9*Fintype.card V) + 10*G.edgeSet.ncard ≤
          2*(Fintype.card V)^2 ∧
        ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
          (∑ i, (G.neighborSet (b i)).ncard) ≤ p

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    40960 * G.edgeSet.ncard < 8133 * Fintype.card V ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * Fintype.card V ^ 3 <
      14163 * Fintype.card V * G.edgeSet.ncard →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (G.Colorable 3 → 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (G.Colorable 4 → Fintype.card V ^ 2 < 9 * G.edgeSet.ncard) →
    (∀ (T : Finset V) (φ : V → Fin 5),
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
      64 * T.card < 63 * Fintype.card V) →
    (∀ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) →
      64 * (∑ i, (G.neighborSet (a i)).ncard) < 127 * Fintype.card V) →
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

section QuadraticBound

lemma anchor_scalar {n p e : ℕ} (hn : 0 < n) (hp : 15*n ≤ 8*p) (ht : 64*p < 127*n)
    (h : (2*n-p)*(5*p-9*n)+10*e ≤ 2*n^2) : 40960*e < 8133*n^2 := by
  have hp' : p ≤ 2*n := by omega
  have hp'' : 9*n ≤ 5*p := by omega
  have hu : 0 < 320*p - 581*n := by omega
  have hv : 0 < 127*n - 64*p := by omega
  have hpos := Nat.mul_pos hu hv
  zify [hp',hp'',show 581*n ≤ 320*p by omega,ht.le] at hpos h ⊢
  linarith only [hpos,h]

end QuadraticBound

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2.H2 := by
  intro h1 h2 V _ G hf hn hl _ hm ha h3 h4 hfar h5 hv hw
  refine h2 V G hf hn hl ?_ hm ha h3 h4 hfar h5 hv hw
  by_cases h : 127 * (Fintype.card V)^2 ≤ 640 * G.edgeSet.ncard
  · obtain ⟨a,hadj,hp,hb,_⟩ := h1 V G hf ha h
    exact anchor_scalar (by omega) hp (h5 a hadj) hb
  · omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1
