import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

/-
# Quantitative vertex-deletion stability for sparse halves

H1 allows arbitrary edges at the deleted vertices, subject only to triangle-freeness.
It suffices that at least 63/64 of the vertices induce a graph admitting a
homomorphism to the pentagon. Neither three-colourability nor a lower bound
on edge density is assumed. The proof file gives the quantitative argument.

H2 keeps the unresolved middle case. Every pentagon mapping must now miss
more than n/64 vertices. In particular every five-cycle has degree sum
strictly below 127n/64. We prove this implication here by classifying
two-contact vertices, including all contacts outside the cycle.

The approach builds on the sparse-half stability ideas of Norin and Yepremyan
(arXiv 1311.5818) and the finite C5 and independent-set arguments already
developed for Erdős 128 in this project.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2

open Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ (T : Finset V) (φ : V → Fin 5),
      63 * Fintype.card V ≤ 64 * T.card →
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
      ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    934 * Fintype.card V ^ 2 < 10000 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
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

section ContactBound

/- The five-cycle may be presented as a closed walk. Classification
only uses the absence of consecutive contacts. -/
lemma five_contacts (b : Fin 5 → Bool)
    (hb : ∀ i : Fin 5, b i = true → b (i+1) ≠ true) :
    (∑ i, (b i).toNat) ≤ 2 ∧
      (2 ≤ (∑ i, (b i).toNat) → ∃ j, b (j+1) = true ∧ b (j+4) = true) := by
  have tab : ∀ a₀ a₁ a₂ a₃ a₄ : Bool,
      let f : Fin 5 → Bool := ![a₀,a₁,a₂,a₃,a₄]
      let n := a₀.toNat + a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat
      (∀ i, f i = true → f (i+1) ≠ true) →
      n ≤ 2 ∧ (2 ≤ n → ∃ j, f (j+1) = true ∧ f (j+4) = true) := by decide
  have bf : ![b 0,b 1,b 2,b 3,b 4] = b := by
    funext i
    fin_cases i <;> rfl
  have ht := tab (b 0) (b 1) (b 2) (b 3) (b 4)
  dsimp only at ht
  rw [bf] at ht
  have eq : (∑ i, (b i).toNat) =
      (b 0).toNat + (b 1).toNat + (b 2).toNat + (b 3).toNat + (b 4).toNat := by
    simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
    change (b 0).toNat + ((b 1).toNat + ((b 2).toNat +
      ((b 3).toNat + (b 4).toNat))) = _
    omega
  rw [eq]
  exact ht hb

lemma two_contacts {V : Type} [Fintype V] (G : SimpleGraph V) (htri : G.CliqueFree 3)
    (a : Fin 5 → V) (ha : ∀ i, G.Adj (a i) (a (i+1))) :
    ∃ (T : Finset V) (φ : V → Fin 5),
      (∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) ∧
      (∑ i, (G.neighborSet (a i)).ncard) ≤ Fintype.card V + T.card := by
  classical
  let b (v : V) (i : Fin 5) := decide (G.Adj (a i) v)
  let w (v : V) := ∑ i, (b v i).toNat
  have hcontact (v : V) : w v ≤ 2 ∧
      (2 ≤ w v → ∃ j, b v (j+1) = true ∧ b v (j+4) = true) := by
    apply five_contacts (b v)
    intro i h1 h2
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
      htri (ha i) (of_decide_eq_true h2) (of_decide_eq_true h1)
  let T := univ.filter (fun v ↦ 2 ≤ w v)
  have hc (v : V) : ∃ j : Fin 5, v ∉ T ∨
      ∀ i, i = j+1 ∨ i = j+4 → G.Adj (a i) v := by
    by_cases hv : v ∈ T
    · obtain ⟨j,h1,h2⟩ := (hcontact v).2 (mem_filter.mp hv).2
      refine ⟨j,Or.inr (fun i hi ↦ ?_)⟩
      rcases hi with rfl|rfl
      · exact of_decide_eq_true h1
      · exact of_decide_eq_true h2
    · exact ⟨0,Or.inl hv⟩
  choose φ hφ₀ using hc
  have hφ (v : V) (hv : v ∈ T) := (hφ₀ v).resolve_left (fun h ↦ h hv)
  refine ⟨T,φ,?_,?_⟩
  · intro u hu v hv hadj
    by_contra h
    have common : ∀ i j : Fin 5, ¬(i+1=j ∨ j+1=i) →
        ∃ k, (k=i+1 ∨ k=i+4) ∧ (k=j+1 ∨ k=j+4) := by decide
    obtain ⟨k,hi,hj⟩ := common _ _ h
    exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
      htri (hφ u hu k hi) hadj (hφ v hv k hj)
  · have hd (i : Fin 5) : (G.neighborSet (a i)).ncard = ∑ v, (b v i).toNat := by
      rw [OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
      have eq (v : V) : (b v i).toNat = if G.Adj (a i) v then 1 else 0 := by
        by_cases h : G.Adj (a i) v <;> simp [b,h]
      simp [eq]
    have hsum : (∑ i, (G.neighborSet (a i)).ncard) = ∑ v, w v := by
      simp only [hd,w]
      rw [sum_comm]
    have hpt (v : V) : w v ≤ 1 + (if 2 ≤ w v then 1 else 0) := by
      have hm := (hcontact v).1
      split <;> omega
    rw [hsum]
    simpa [sum_add_distrib,T] using (sum_le_sum (s:=univ) fun v _ ↦ hpt v)

end ContactBound

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.H3 := by
  intro h1 h2 V _ G hf hn hl hu hm ha h3 h4 _ hv hw
  classical
  by_cases h : ∃ (T : Finset V) (φ : V → Fin 5), 63*Fintype.card V ≤ 64*T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u
  · obtain ⟨T,φ,ht,hφ⟩ := h
    exact h1 V G hf T φ ht hφ
  have far (T : Finset V) (φ : V → Fin 5)
      (hφ : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → φ u+1=φ v ∨ φ v+1=φ u) :
      64*T.card < 63*Fintype.card V :=
    lt_of_not_ge (fun ht ↦ h ⟨T,φ,ht,hφ⟩)
  refine h2 V G hf hn hl hu hm ha h3 h4 far ?_ hv hw
  intro a hadj
  obtain ⟨T,φ,hφ,hsum⟩ := two_contacts G hf a hadj
  have ht := far T φ hφ
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2
