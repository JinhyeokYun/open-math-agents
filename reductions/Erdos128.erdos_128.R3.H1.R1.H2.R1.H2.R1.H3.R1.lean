import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1

/-!
# A degree test from four-cycles and neighbourhood prices

Fix **any** independent set A and **any** disjoint B,C. For x in A,
write d(x) for its degree and m(x) for the sum, over the neighbours of x,
of their degrees into A. Let F count B-A-C paths and Z count missing
B-C pairs. Let Q be the sum of squares of codegrees of ordered pairs
in A, diagonal included.

H1 yields 4 F^2 <= Z Q. It uses the standard rectangular Gram identity
by switching four sums. H2 bounds a row of Q using the price in the
parent. Its scale r is arbitrary, and its majorant D may be chosen
row by row. H3 checks a single colouring, with prices only for six
ordered class pairs and one neighbourhood per vertex. The final cut
inequality in H3 eliminates both the prices and Q and uses the strict
integer budget n^2 + 1.

For example, for three equal classes, all directional degrees n/8,
take A,B,C to be the classes, r=8 and D=3n. Then F=n^3/192,
Z=5n^2/72, m=n^2/32, and the truncated term vanishes. The lower
bound on Q is n^4/640, while the row bounds give Q < 9n^4/6400.
The same test applies without equality of the class sizes or degrees.

Credit: the three-colour quantile approach of J. Nunez Gallego-Albertos,
Sparse halves in three-colourable triangle-free graphs, Section 3,
and the triangle lemma from the R3 reduction.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1_H3_R1

open Finset
open OMA.R_Erdos128_erdos_128_R3

/-- A four-cycle bound with an arbitrary rational test price p/q.
The two outer sets only have to be disjoint. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → ∀ A B C : Finset V, Disjoint B C → ∀ p q : ℕ,
    8 * p * q * (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ≤
      q ^ 2 * (∑ x ∈ A, ∑ y ∈ A, ((G.neighborFinset x).filter (G.Adj y)).card ^ 2) +
      4 * p ^ 2 * (∑ z ∈ B, (C.filter (fun w => ¬ G.Adj z w)).card)

/-- Eliminate the last price t from a row bound. D/r may be chosen
separately for each row, above the largest entry. -/
def H2 : Prop :=
  ∀ (V : Type) (A : Finset V) (u : V → ℕ) (L k t M r D : ℕ),
    t ≤ M → (∀ y ∈ A, r * u y ≤ D) →
    L + 50 * (∑ y ∈ A, (t - u y)) ≤ 50 * (k * t) →
    let m := ∑ y ∈ A, u y
    50 * r * (∑ y ∈ A, u y ^ 2) + D * L ≤
      50 * (D * m + (r * m + D * k - D * A.card) * M)

/-- The remaining obstruction. It only asks for prices at the colour
classes and their centres. The last condition involves ordinary degrees
into sets, with no prices or common-neighbour counts. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : G.Coloring (Fin 3)),
    let n := Fintype.card V
    let S := fun i => univ.filter (fun x => χ x = i)
    let d := fun x => (G.neighborFinset x).card
    G.CliqueFree 3 → 4 ∣ n → 0 < n → 8 * G.edgeSet.ncard < n ^ 2 →
    (∀ i, 5 * (S i).card ≤ 2 * n) → (∀ x, 5 * d x ≤ 2 * n) →
    (∀ i (X : Finset V), ((∃ j, i ≠ j ∧ X = S j) ∨
      (∃ x ∈ S i, X = G.neighborFinset x)) →
      ∃ t : ℕ, t ≤ 2 * n / 5 ∧ (n / 2 ≤ X.card + (S i).card → t ≤ X.card) ∧
        (X.card + (S i).card < n / 2 → t = 2 * n / 5) ∧
        n ^ 2 + 50 * (∑ y ∈ S i, (t - (X.filter (G.Adj y)).card)) <
          50 * ((n / 2 - X.card) * t)) →
    (∀ A B C : Finset V, G.IsIndepSet (A : Set V) → Disjoint B C →
      let F := ∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card
      let Z := ∑ z ∈ B, (C.filter (fun w => ¬ G.Adj z w)).card
      let m := fun x => ∑ z ∈ G.neighborFinset x, (A.filter (G.Adj z)).card
      let M := fun x => if n / 2 ≤ d x + A.card then d x else 2 * n / 5
      ∀ (r : ℕ) (D : V → ℕ), (∀ x ∈ A, r * d x ≤ D x) →
        200 * r * F ^ 2 + Z * ((∑ x ∈ A, D x) * (n ^ 2 + 1)) ≤
          50 * Z * ∑ x ∈ A, (D x * m x +
            (r * m x + D x * (n / 2 - d x) - D x * A.card) * M x)) →
    False

section DegreeBounds

private theorem gram_neigh {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (x : V) :
    G.IsIndepSet (G.neighborFinset x : Set V) := by
  apply G.isIndepSet_iff.mpr
  intro u hu v hv _ huv
  exact not_adj_of_cliqueFree_three htf (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hu)
    huv (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv)

private theorem gram_disjoint {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (ha : G.IsIndepSet (A : Set V))
    {x : V} (hx : x ∈ A) : Disjoint (G.neighborFinset x) A := by
  apply disjoint_left.mpr
  intro y hy hya
  have e := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
  exact (G.isIndepSet_iff.mp ha) hx hya e.ne e

private theorem gram_degree_swap {V : Type} (G : SimpleGraph V)
    [DecidableRel G.Adj] (A X : Finset V) :
    (∑ y ∈ A, (X.filter (G.Adj y)).card) = ∑ z ∈ X, (A.filter (G.Adj z)).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  by_cases e : G.Adj y z
  · simp [e, e.symm]
  · have e' : ¬ G.Adj z y := fun h => e h.symm
    simp [e, e']

private theorem gram_optimize (F Z Q : ℕ)
    (h : ∀ p q : ℕ, 8 * p * q * F ≤ q ^ 2 * Q + 4 * p ^ 2 * Z) :
    4 * F ^ 2 ≤ Z * Q := by
  by_cases hZ : Z = 0
  · subst Z
    have h0 := h (Q + 1) 1
    by_cases hF : F = 0
    · simp [hF]
    · have : 1 ≤ F := by omega
      linarith only [h0, Nat.mul_le_mul_left (Q + 1) this, Nat.zero_le Q]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hZ)
    linarith only [h F Z]

private theorem gram_combine {V : Type} (A : Finset V) (Q D R : V → ℕ)
    (L F Z r : ℕ) (h : 4 * F ^ 2 ≤ Z * ∑ x ∈ A, Q x)
    (b : ∀ x ∈ A, 50 * r * Q x + D x * L ≤ 50 * R x) :
    200 * r * F ^ 2 + Z * ((∑ x ∈ A, D x) * L) ≤ 50 * Z * ∑ x ∈ A, R x := by
  have hb := sum_le_sum b
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum] at hb
  linarith only [Nat.mul_le_mul_left Z hb, Nat.mul_le_mul_left (50 * r) h]

end DegreeBounds

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 V _ _ G _ n htf hcol hdiv hp he cap price _
  obtain ⟨χ⟩ := hcol
  let S (i : Fin 3) := univ.filter (fun x => χ x = i)
  have hi : ∀ i, G.IsIndepSet (S i : Set V) := by
    intro i
    apply G.isIndepSet_iff.mpr
    intro x hx y hy _ hxy
    exact χ.valid hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hn := gram_neigh G htf
  refine h3 V G χ htf hdiv hp he (fun i => cap _ (hi i)) (fun x => cap _ (hn x)) ?_ ?_
  · intro i X hX
    rcases hX with ⟨j, h, rfl⟩ | ⟨x, hx, rfl⟩
    · apply price (S j) (S i) _ (hi j) (hi i)
      apply disjoint_left.mpr
      intro x hx hy
      exact h ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    · exact price _ _ (gram_disjoint G _ (hi i) hx) (hn x) (hi i)
  · intro A B C ha hd F Z m mx r D hD
    let d (x : V) := (G.neighborFinset x).card
    let M (x : V) := if n / 2 ≤ d x + A.card then d x else 2 * n / 5
    let u (x y : V) := ((G.neighborFinset x).filter (G.Adj y)).card
    let Q (x : V) := ∑ y ∈ A, u x y ^ 2
    refine gram_combine A Q D _ (n ^ 2 + 1) _ _ r
      (gram_optimize _ _ _ (h1 V G htf A B C hd)) ?_
    intro x hx
    obtain ⟨t,ht,ht',_,hc⟩ := price _ _ (gram_disjoint G A ha hx) (hn x) ha
    have htM : t ≤ M x := by
      dsimp only [M]
      split
      · exact ht' (by assumption)
      · exact ht
    have hu : ∀ y ∈ A, r * u x y ≤ D x := fun y _ =>
      le_trans (Nat.mul_le_mul_left _ (card_filter_le _ _)) (hD x hx)
    have hh := h2 V A (u x) (n ^ 2 + 1) (n / 2 - d x) t (M x) r (D x) htM hu
      (by dsimp only [d, u]; omega)
    dsimp only [u] at hh
    rw [gram_degree_swap] at hh
    exact hh

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1_H3_R1
