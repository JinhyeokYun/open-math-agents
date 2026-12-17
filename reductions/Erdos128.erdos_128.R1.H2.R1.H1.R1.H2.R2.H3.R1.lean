import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2

/-!
# A finite partition into complementary pairs for the sparse halves problem

The input on the independent set A is the clean branch of the weighted
reserve reduction. On the exterior, a vertex of unusually high degree
into A cannot have a neighbour of ordinary or high degree. Among ordinary
vertices the two neighbourhoods along each edge disagree almost everywhere
in A, by triangle freeness. H1 partitions those binary profiles and controls
the forward degree pointwise. This reduces the remaining stability step to
a model with freely missing edges, nearly balanced complementary attachments
and a small explicit allowance for extra edges.

See Razborov, arXiv:2104.09406, Sections 4.5 and 5, and the qualitative
boundary theorem in Javier Núñez Gallego-Albertos, Extremal Rigidity and
Stability for Sparse Halves in Triangle-Free Graphons, companion 02 in
Jotanune/erdos-128-formalization. No compactness or graphon results are used.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H3_R1
open Finset OMA.R_Erdos128_erdos_128_R1 OMA.R_Erdos128_erdos_128_R1_H2_R1
open scoped Classical

private theorem scales (n a : ℕ)
    (h : 5*a < 2*n) (hs : 10^240 * (2*n - 5*a) ≤ n) :
    let t := n / 10^30
    let d := n / 10^14
    t ≤ d ∧ 10^15*t ≤ d ∧ 2*n ≤ 5*a + d ∧ n ≤ 10^15*d ∧
      (10^15+10^15+1)*t < a := by
  dsimp only
  norm_num at hs ⊢
  omega

private theorem outside_good (n a j : ℕ)
    (h : ¬ (n : ℝ) ≤ 10^30 * ((a : ℝ) - 2 * (j : ℝ))) :
    a ≤ 2*j + n / 10^30 := by
  have h' : 10^30 * a ≤ n + 10^30 * (2*j) := by
    have ht : (10:ℝ)^30 * a ≤ n + (10:ℝ)^30 * (2*j) := by linarith
    exact_mod_cast ht
  norm_num at h' ⊢
  omega

private theorem edge_identity {V : Type} (G : SimpleGraph V) [Fintype V]
    (hf : G.CliqueFree 3) (A : Finset V) (u v : V) (huv : G.Adj u v) :
    (A.filter (G.Adj u)).card + (A.filter (G.Adj v)).card +
      (A.filter fun x => G.Adj u x ↔ G.Adj v x).card = A.card := by
  classical
  have hno : ∀ x : V, G.Adj u x → ¬ G.Adj v x := by
    intro x h1 h2
    exact nbhd_indep G hf x u (mem_filter.mpr ⟨mem_univ _,h1.symm⟩)
      v (mem_filter.mpr ⟨mem_univ _,h2.symm⟩) huv
  have hd : Disjoint (A.filter (G.Adj u)) (A.filter (G.Adj v)) :=
    disjoint_left.mpr fun x hx hy =>
      hno x (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have h0 : A.filter (fun x => G.Adj u x ↔ G.Adj v x) =
      A \ (A.filter (G.Adj u) ∪ A.filter (G.Adj v)) := by
    ext x
    simp only [mem_filter, mem_union, mem_sdiff]
    have := hno x
    tauto
  rw [h0, ← card_union_of_disjoint hd, Nat.add_comm]
  exact card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- A family of binary profiles with few agreeing coordinates on every
edge can be divided into bipartite classes. Each vertex has at most m
neighbours in later classes, and its profile is close to a representative
of its class or to the complementary profile. -/
def H1 : Prop :=
  ∀ (V W : Type) (G : SimpleGraph V) (S : Finset V) (A : Finset W)
    (P : V → W → Prop) (L m t : ℕ),
    S.card ≤ L*m → (L+L+1)*t < A.card →
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      (A.filter fun x => P u x ↔ P v x).card ≤ t) →
    ∃ (r : V → ℕ) (c : V → V) (b : V → Bool),
      (∀ u ∈ S, c u ∈ S ∧
        (A.filter fun x => ¬ (P u x ↔ (b u = true ↔ P (c u) x))).card ≤ L*t) ∧
      (∀ u ∈ S, ∀ v ∈ S, r u = r v → c u = c v ∧ (G.Adj u v → b u ≠ b v)) ∧
      (∀ u ∈ S, (S.filter fun v => G.Adj u v ∧ r u < r v).card ≤ m)

/-- Stability for a one-sided approximation by complementary pairs.
C may be joined to all of A. In S, the index r specifies the pair and
the sign b specifies the side. At most d vertices outside A are unassigned.
A vertex of S has at most d extra edges to A and at most d neighbours in
later pairs. Edges offered by the model may be missing without restriction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    let n := Fintype.card V
    let d := n / 10^14
    5 * A.card ≤ 2 * n → 2 * n ≤ 5 * A.card + d →
    ∀ (S C : Finset V), S ∪ C ⊆ univ \ A → Disjoint S C →
    ((univ \ A) \ (S ∪ C)).card ≤ d →
    (∀ u ∈ C, ∀ v ∈ S ∪ C, ¬ G.Adj u v) →
    ∀ (r : V → ℕ) (P : V → Finset V) (b : V → Bool),
    (∀ u ∈ S, P u ⊆ A ∧
      2 * (P u).card ≤ A.card + d ∧ A.card ≤ 2 * (P u).card + d ∧
      (A.filter fun x => G.Adj u x ∧ ¬ (b u = true ↔ x ∈ P u)).card ≤ d) →
    (∀ u ∈ S, ∀ v ∈ S, r u = r v → P u = P v ∧ (G.Adj u v → b u ≠ b v)) →
    (∀ u ∈ S, (S.filter fun v => G.Adj u v ∧ r u < r v).card ≤ d) →
    ∃ T : Set V, 2 * T.ncard + 1 ≥ n ∧
      50 * (G.induce T).edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2.H3 := by
  classical
  intro split close V _ G hf A hi n w ha hn hb
  let t := n / 10^30
  let d := n / 10^14
  obtain ⟨ht, hL, hnear, hsize, hgap⟩ := scales n A.card ha hn
  let B := (univ \ A).filter fun v => (n : ℝ) ≤ 10^30 * w v
  let U := (univ \ A) \ B
  let j := fun v => (A.filter (G.Adj v)).card
  let S := U.filter fun u => 2 * j u ≤ A.card + t
  let C := U.filter fun u => ¬ 2 * j u ≤ A.card + t
  have hsu : S ⊆ U := filter_subset _ _
  have huc : S ∪ C = U := by
    ext x
    simp only [S, C, mem_union, mem_filter]
    tauto
  have hd : Disjoint S C := by
    exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have small : ((univ \ A) \ (S ∪ C)).card ≤ d := by
    rw [huc]
    have sub : (univ \ A) \ U ⊆ B := by
      intro x hx
      obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h => hnot (mem_sdiff.mpr ⟨hx,h⟩)
    refine (card_le_card sub).trans (le_trans ?_ ht)
    refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 10^30)).mpr ?_
    rw [Nat.mul_comm]
    exact hb.le
  have low : ∀ v ∈ U, A.card ≤ 2 * j v + t := by
    intro v hv
    obtain ⟨hv, hnB⟩ := mem_sdiff.mp hv
    apply outside_good
    exact fun h => hnB (mem_filter.mpr ⟨hv,h⟩)
  have budget : ∀ u v, G.Adj u v → j u + j v +
      (A.filter fun x => G.Adj u x ↔ G.Adj v x).card = A.card :=
    edge_identity G hf A
  have isolated : ∀ u ∈ C, ∀ v ∈ S ∪ C, ¬ G.Adj u v := by
    rw [huc]
    intro u hu v hv h
    have h1 : ¬ 2 * j u ≤ A.card + t := (mem_filter.mp hu).2
    have h2 := low v hv
    have h3 := budget u v h
    omega
  have mass : S.card ≤ 10^15*d :=
    (card_le_univ S).trans hsize
  have edge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      (A.filter fun x => G.Adj u x ↔ G.Adj v x).card ≤ t := by
    intro u hu v hv huv
    have h1 := low u (hsu hu)
    have h2 := low v (hsu hv)
    have h3 := budget u v huv
    omega
  obtain ⟨r,c,b,hc,heq,hout⟩ := split V V G S A G.Adj (10^15) d t mass hgap edge
  let P := fun u => A.filter (G.Adj (c u))
  refine close V G hf A hi ha.le hnear S C (by rw [huc]; exact sdiff_subset)
    hd small isolated r P b ?_ ?_ hout
  · intro u hu
    obtain ⟨hs,hm⟩ := hc u hu
    have upper : 2 * j (c u) ≤ A.card + t := (mem_filter.mp hs).2
    refine ⟨filter_subset _ _, upper.trans (Nat.add_le_add_left ht _),
      (low _ (hsu hs)).trans (Nat.add_le_add_left ht _), ?_⟩
    refine (card_le_card ?_).trans (hm.trans hL)
    intro x hx
    simp only [P, mem_filter] at hx ⊢
    tauto
  · intro u hu v hv h
    obtain ⟨hz,hh⟩ := heq u hu v hv h
    exact ⟨by simp only [P, hz], hh⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H3_R1
