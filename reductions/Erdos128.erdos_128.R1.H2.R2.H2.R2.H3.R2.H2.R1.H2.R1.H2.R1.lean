import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1

/-
# Independent deletions and the degree variance of large weighted subgraphs

Consider any fractional subgraph of mass c > n/2, with internal edge
mass m and internal degree d. Write s = c - n/2. The open case in H2
must satisfy two strict inequalities for every such subgraph.

To remove s units, first look at the neighbours of a single vertex.
They are independent. If they supply enough mass, remove a proportion
of them. Otherwise remove them all and scale what remains. This charges
the shortfall z = (s-d)₊ exactly to second order. H1 averages the resulting
bounds over the original subgraph. It also retains the extra variance
forced by the mean absolute deviation, yielding a test using just c, m
and the total shortfall Z.

At c = 3n/5, for example, the first uniform scaling test would only
require m > 0.0288 n². The two new inequalities rule out m ≤ 0.029 n²
at that mass, independently of all edges off the subgraph.
The ancestor's rounding theorem handles arbitrary orders, including odd n.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce W).edgeSet.ncard) →
    ∀ w : V → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      let n := (Fintype.card V : ℚ)
      let c := ∑ i, w i
      let s := c - n / 2
      let d := fun i => ∑ j, if G.Adj i j then w j else 0
      let m := (∑ i, w i * d i) / 2
      let z := fun i => max 0 (s - d i)
      let Z := ∑ i, w i * z i
      0 < s →
      s * (50 * (∑ i, w i * d i ^ 2) + 4 * n * Z + 4 * (∑ i, w i * z i ^ 2)) <
          (50 * m - n ^ 2) * (2 * m + Z) ∧
      s * (200 * m ^ 2 + 200 * (2 * m - c * s) * Z + 204 * Z ^ 2 + 4 * n * c * Z) <
          c * (50 * m - n ^ 2) * (2 * m + Z)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := Fintype.card V
    let e := G.edgeSet.ncard
    let B := G.neighborSet
    G.CliqueFree 3 →
    12 ≤ N →
    934 * N ^ 2 < 10000 * e →
    5000 * e < 991 * N ^ 2 →
    11240 * (∑ v, (B v).ncard ^ 2) + 931 * N ^ 3 <
      14163 * N * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * N) →
    (G.Colorable 3 → 3 * N ^ 2 < 25 * e) →
    (G.Colorable 4 → N ^ 2 < 9 * e) →
    (∀ (T : Finset V) (φ : V → Fin 5),
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
      50 * T.card < 49 * N) →
    (∀ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) →
      50 * (∑ i, (B (a i)).ncard) < 99 * N) →
    (∃ v : V, 3 * (B v).ncard ≤ N) →
    (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
      N ≤ 2 * (B u ∪ B w).ncard ∧
      N ^ 2 <
        50 * (B u \ B w).ncard *
          (N / 2 - (B u).ncard) ∧
      N ^ 2 <
        50 * (B w \ B u).ncard *
          (N / 2 - (B w).ncard) ∧
      50 * (B u ∩ B w).ncard < 11 * N) →
    (∀ w : V → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
        let n := (N : ℚ)
        let c := ∑ i, w i
        let s := c - n / 2
        let d := fun i => ∑ j, if G.Adj i j then w j else 0
        let m := (∑ i, w i * d i) / 2
        let z := fun i => max 0 (s - d i)
        let Z := ∑ i, w i * z i
        0 < s →
        s * (50 * (∑ i, w i * d i ^ 2) + 4 * n * Z + 4 * (∑ i, w i * z i ^ 2)) <
            (50 * m - n ^ 2) * (2 * m + Z) ∧
        s * (200 * m ^ 2 + 200 * (2 * m - c * s) * Z + 204 * Z ^ 2 + 4 * n * c * Z) <
            c * (50 * m - n ^ 2) * (2 * m + Z)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ N ∧
        50 * (G.induce V').edgeSet.ncard ≤ N ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hf hn hl hu hm ha h3 h4 hfar hcyc hv hw
  classical
  by_contra hno
  have hfail (W : Set V) (hW : 2 * W.ncard + 1 ≥ Fintype.card V) :
      Fintype.card V ^ 2 < 50 * (G.induce W).edgeSet.ncard :=
    lt_of_not_ge (fun he => hno ⟨W, hW, he⟩)
  exact hno (h2 V G hf hn hl hu hm ha h3 h4 hfar hcyc hv hw (h1 V G hf hfail))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1
