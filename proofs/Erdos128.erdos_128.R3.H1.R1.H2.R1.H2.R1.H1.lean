import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1

open Finset
open OMA.R_Erdos128_erdos_128_R3

private theorem cheapest_cut {V : Type} [DecidableEq V] (Y : Finset V)
    (c : V → ℕ) (D a : ℕ) (hu : ∀ y ∈ Y, c y ≤ D ∧ c y ≤ a)
    (k : ℕ) (hk : k ≤ Y.card) :
    ∃ (t : ℕ) (S : Finset V), S ⊆ Y ∧ S.card = k ∧ t ≤ D ∧ t ≤ a ∧
      (∀ y ∈ S, c y ≤ t) ∧ ∀ y ∈ Y, y ∉ S → t ≤ c y := by
  induction k generalizing Y with
  | zero => exact ⟨0, ∅, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx, hx0⟩ := Y.exists_min_image c (card_pos.mp (by omega))
    have her := card_erase_of_mem hx
    obtain ⟨t, S, hs, hcard, htD, hta, huS, hlS⟩ :=
      ih (Y.erase x) (fun y hy => hu y (mem_of_mem_erase hy)) (by omega)
    have hxs : x ∉ S := fun hxS => (mem_erase.mp (hs hxS)).1 rfl
    refine ⟨max t (c x), insert x S, insert_subset hx (hs.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hxs, hcard],
      max_le htD (hu x hx).1, max_le hta (hu x hx).2, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact le_max_right _ _
      · exact (huS y hy).trans (le_max_left _ _)
    · intro y hy hys
      have hyx : y ≠ x := fun h => hys (mem_insert.mpr (.inl h))
      exact max_le (hlS y (mem_erase.mpr ⟨hyx,hy⟩)
        (fun hyS => hys (mem_insert_of_mem hyS))) (hx0 y hy)

private theorem exact_price {V : Type} [DecidableEq V] (Y S : Finset V)
    (c : V → ℕ) (t : ℕ) (hs : S ⊆ Y)
    (hl : ∀ y ∈ S, c y ≤ t) (hr : ∀ y ∈ Y, y ∉ S → t ≤ c y) :
    (∑ y ∈ S, c y) + (∑ y ∈ Y, (t - c y)) = S.card * t := by
  have he : ∑ y ∈ S, (t - c y) = ∑ y ∈ Y, (t - c y) := by
    apply sum_subset hs
    intro y hy hys
    exact Nat.sub_eq_zero_of_le (hr y hy hys)
  rw [← he, ← sum_add_distrib]
  calc
    _ = ∑ _y ∈ S, t := sum_congr rfl fun y hy => Nat.add_sub_of_le (hl y hy)
    _ = _ := by simp

private theorem fill_cap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (hd : ∀ v, (G.neighborFinset v).card ≤ D)
    (S : Finset V) (k : ℕ) (hk : S.card + k ≤ Fintype.card V) :
    ∃ R : Finset V, S ⊆ R ∧ R.card = S.card + k ∧
      (G.induce (R : Set V)).edgeSet.ncard ≤
      (G.induce (S : Set V)).edgeSet.ncard + k * D := by
  induction k with
  | zero => exact ⟨S, by simp⟩
  | succ k ih =>
    obtain ⟨R, hR, he, hcost⟩ := ih (by omega)
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
      (show R.card < (univ : Finset V).card by rw [card_univ]; omega)
    have hs : Disjoint ({v} : Finset V) R := by simpa using hv
    have hu : ∀ x ∈ ({v} : Finset V), ∀ y ∈ ({v} : Finset V), ¬ G.Adj x y := by simp
    have hvb : (∑ w ∈ R, #(({v} : Finset V).filter (G.Adj w))) ≤ D := by
      calc
        _ = (R.filter (G.Adj v)).card := by
          simp_rw [card_filter]
          apply sum_congr rfl
          intro w _
          by_cases hew : G.Adj w v <;> simp [filter_singleton, hew, G.adj_comm v w]
        _ ≤ (G.neighborFinset v).card := card_le_card
          fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2
        _ ≤ D := hd v
    refine ⟨{v} ∪ R, hR.trans subset_union_right, ?_, ?_⟩
    · rw [card_union_of_disjoint hs, card_singleton, he]
      omega
    · have hcnt := two_mul_induce_edgeSet_ncard G ({v} ∪ R)
      rw [sum_adj_union_indep G hs hu, ← two_mul_induce_edgeSet_ncard] at hcnt
      rw [Nat.succ_mul]
      omega

private theorem cost_bipart {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (hd : Disjoint X Y)
    (hx : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) (hy : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) :
    (G.induce (↑(X ∪ Y) : Set V)).edgeSet.ncard =
      ∑ y ∈ Y, (X.filter (G.Adj y)).card := by
  have h := two_mul_induce_edgeSet_ncard G (X ∪ Y)
  rw [sum_adj_union_indep G hd hx, sum_eq_zero (s := Y)
    (f := fun u => (Y.filter (G.Adj u)).card) (fun u hu =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun w hw => hy u hu w hw)))] at h
  omega

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro V instV eqV G relG q D hq hd X Y hx dis ix iy
  let c (y : V) := (X.filter (G.Adj y)).card
  have hcap : ∀ y ∈ Y, c y ≤ D ∧ c y ≤ X.card := by
    intro y _
    refine ⟨le_trans (card_le_card ?_) (hd y), card_le_card (filter_subset _ _)⟩
    intro w hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2
  by_cases h : q ≤ X.card + Y.card
  · obtain ⟨t, B, hb, he, hD, ht, hl, hr⟩ :=
      cheapest_cut Y c D X.card hcap (q - X.card) (by omega)
    have hdis := dis.mono_right hb
    refine ⟨t, X ∪ B, subset_union_left, ?_, hD, fun _ => ht, by omega, ?_⟩
    · rw [card_union_of_disjoint hdis, he]
      omega
    · have hprice := exact_price Y B c t hb hl hr
      rw [he] at hprice
      rw [cost_bipart G X B hdis ix (fun x h1 y h2 => iy x (hb h1) y (hb h2))]
      exact hprice.le
  · let k := q - (X.card + Y.card)
    have hat : (X ∪ Y).card + k = q := by
      rw [card_union_of_disjoint dis]
      dsimp [k]
      omega
    obtain ⟨R, hR, he, hcost⟩ := fill_cap G D hd (X ∪ Y) k (hat.le.trans hq)
    refine ⟨D, R, subset_union_left.trans hR, he.trans hat, le_rfl, fun h' => (h h').elim,
      fun _ => rfl, ?_⟩
    have hprice := exact_price Y Y c D (Subset.rfl) (fun y hy => (hcap y hy).1)
      (fun _ hy hy' => (hy' hy).elim)
    rw [cost_bipart G X Y dis ix iy] at hcost
    have hcount : q - X.card = Y.card + k := by dsimp [k]; omega
    rw [hcount, Nat.add_mul]
    change _ + (∑ y ∈ Y, (D - c y)) ≤ _
    change _ ≤ (∑ y ∈ Y, c y) + _ at hcost
    omega
