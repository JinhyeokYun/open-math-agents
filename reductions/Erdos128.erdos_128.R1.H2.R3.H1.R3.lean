import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

/-!
# Sparse halves from the second moment across independent sets

Keep the vertices of X and use vertices of a disjoint independent set Y
with weights decreasing in the number c of neighbours in X. With denominator
H and numerators u - z c, the edge budget involves both the first and the
second moments of c. H1 is a rounding lemma for an arbitrary finite cost
vector. H2 is the open graph problem after imposing strict moment inequalities
simultaneously on every ordered independent pair, for every admissible slope.

In particular, for a proper coloring, X can be a vertex neighbourhood and Y
the colour class of its centre. The costs are then common-neighbour counts.
The parent filter formulation is due to @PetrouilFan. This application of
affine selection to both moments is derived here.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R3
open Finset
open Classical

/-- Choose k distinct objects within any feasible fractional cost budget. -/
def H1 : Prop :=
  ∀ (V : Type) (s : Finset V) (k H : ℕ) (c w : V → ℕ),
    0 < H → (∀ x ∈ s, w x ≤ H) → k * H ≤ ∑ x ∈ s, w x →
    ∃ t ⊆ s, t.card = k ∧ H * (∑ x ∈ t, c x) ≤ ∑ x ∈ s, w x * c x

/-- The unresolved graphs must pass a family of quadratic tests. In each
test M is the cross edge count and Q is the sum of squared cross degrees.
Positive z rewards a nonuniform degree distribution on the second side. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∀ X Y : Finset V, Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) →
      let c := fun v => (X.filter (G.Adj v)).card
      let M := ∑ v ∈ Y, c v
      let Q := ∑ v ∈ Y, c v ^ 2
      ∀ H u z : ℕ, 0 < H →
        (∀ v ∈ Y, z * c v ≤ u ∧ u ≤ H + z * c v) →
        Fintype.card V / 2 * H + z * M ≤ X.card * H + Y.card * u →
        Fintype.card V ^ 2 * H + 50 * z * Q < 50 * u * M) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- Counting all internal incidences on two independent sets counts each
cross edge once in each direction. -/
private theorem pair_sum {V : Type} (G : SimpleGraph V) (X Y : Finset V)
    (hd : Disjoint X Y)
    (hx : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hy : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) :
    (∑ u ∈ X ∪ Y, ((X ∪ Y).filter (G.Adj u)).card) =
      2 * ∑ v ∈ Y, (X.filter (G.Adj v)).card := by
  classical
  have cross : ∀ (A B : Finset V),
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
      (∑ u ∈ A, ((A ∪ B).filter (G.Adj u)).card) =
        ∑ u ∈ A, (B.filter (G.Adj u)).card := by
    intro A B hA
    refine sum_congr rfl fun u hu => congrArg Finset.card ?_
    ext v
    simp only [mem_filter, mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun hv => hA u hu v hv h.2), h.2⟩,
      fun h => ⟨Or.inr h.1, h.2⟩⟩
  have eq : (∑ u ∈ X, (Y.filter (G.Adj u)).card) =
      ∑ v ∈ Y, (X.filter (G.Adj v)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  rw [sum_union hd, cross X Y hx, eq, union_comm X Y, cross Y X hy, two_mul]

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3.H1 := by
  classical
  intro hround hrest V _ G hfree hlo hhi
  by_contra hno
  apply hno
  apply hrest V G hfree hlo hhi
  intro X Y hxy hx hy c M Q H u z hH hw hmass
  by_contra! fail
  let w (v : V) := u - z * c v
  have wh (v : V) (hv : v ∈ Y) : w v ≤ H := by
    have h := (hw v hv).2
    dsimp [w]
    omega
  have wsum (v : V) (hv : v ∈ Y) : w v + z * c v = u :=
    Nat.sub_add_cancel (hw v hv).1
  have eqm : (∑ v ∈ Y, w v) + z * M = Y.card * u := by
    dsimp only [M]
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _v ∈ Y, u := sum_congr rfl wsum
      _ = _ := by simp
  have eqc : (∑ v ∈ Y, w v * c v) + z * Q = u * M := by
    dsimp only [Q, M]
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [← wsum v hv, add_mul, pow_two, mul_assoc z]
  have hh : (Fintype.card V / 2 - X.card) * H ≤ ∑ v ∈ Y, w v := by
    rw [Nat.sub_mul]
    omega
  obtain ⟨T, ht, hct, hprice⟩ := hround V Y _ H c w hH wh hh
  have hd : Disjoint X T := hxy.mono_right ht
  have hy' : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y :=
    fun x hhx y hhy => hy x (ht hhx) y (ht hhy)
  apply hno
  refine ⟨X ∪ T, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hct]
    omega
  · rw [pair_sum G X T hd hx hy']
    apply Nat.le_of_mul_le_mul_right _ hH
    change 25 * (2 * ∑ v ∈ T, c v) * H ≤ _
    calc
      _ = 50 * (H * ∑ v ∈ T, c v) := by ring
      _ ≤ 50 * (∑ v ∈ Y, w v * c v) := Nat.mul_le_mul_left _ hprice
      _ ≤ Fintype.card V ^ 2 * H := by
        rw [mul_assoc 50, mul_assoc 50] at fail
        omega

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R3
