import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2

/-!
# Weighted reserves from a cubic level-set maximum

Choose t at which t times the cube of the number of weights at least t
is largest below the cutoff. A sharp upper bound for the positive weights
below t leaves a saving at the far endpoint of the telescoping sum. To
control the negative weights, extend the level set with a packing of edges.
Every independent set uses at most one end of each packed edge. Negative
weights on a packed edge are paid for by its positive weights.
-/

open Finset
open scoped Classical

private theorem cube_step {C x z : ℝ} (hC : 0 ≤ C) (hx : 0 < x)
    (hz : z * (x + 1) ^ 3 ≤ C) :
    2 * z ≤ C / x ^ 2 - C / (x + 1) ^ 2 := by
  have hx1 : 0 < x + 1 := by linarith
  have hz' : z ≤ C / (x + 1) ^ 3 :=
    (le_div_iff₀ (pow_pos hx1 3)).mpr hz
  calc
    _ ≤ 2 * (C / (x + 1) ^ 3) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg hC hx.le]

/-- A decreasing rearrangement estimate without sorting. Remove a minimum
and telescope the inverse squares. The final negative term is essential. -/
private theorem tail_budget {V : Type} (U L : Finset V) (w : V → ℝ)
    (t C : ℝ) (hC : 0 ≤ C) (hL : L.Nonempty) (hLU : L ⊆ U)
    (ht : ∀ v ∈ L, t ≤ w v)
    (hw : ∀ v ∈ U, 0 < w v → w v < t →
      w v * ((U.filter fun u => w v ≤ w u).card : ℝ) ^ 3 ≤ C)
    (R : Finset V) (hR : R ⊆ U) (hr : ∀ i ∈ R, 0 < w i ∧ w i < t) :
    2 * (∑ i ∈ R, w i) ≤
      C / (L.card : ℝ) ^ 2 - C / ((L.card : ℝ) + R.card) ^ 2 := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | he
    · simp
    obtain ⟨v, hv, hvmin⟩ := exists_min_image R w he
    have dl : Disjoint L R := disjoint_left.mpr fun _ hl h =>
      not_lt_of_ge (ht _ hl) (hr _ h).2
    have sub : L ∪ R ⊆ U.filter (fun u => w v ≤ w u) := by
      intro u hu
      rcases mem_union.mp hu with hl | h
      · exact mem_filter.mpr ⟨hLU hl, (hr v hv).2.le.trans (ht u hl)⟩
      · exact mem_filter.mpr ⟨hR h, hvmin u h⟩
    have card := card_le_card sub
    rw [card_union_of_disjoint dl] at card
    have eq : (R.card : ℝ) = (R.erase v).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one hv).symm
    have bound : w v * ((L.card : ℝ) + (R.erase v).card + 1) ^ 3 ≤ C := by
      rw [add_assoc, ← eq]
      refine le_trans ?_ (hw v (hR hv) (hr v hv).1 (hr v hv).2)
      have hpos := (hr v hv).1
      gcongr
      exact_mod_cast card
    have hl : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr hL
    have step := cube_step hC (by positivity : 0 < (L.card : ℝ) + (R.erase v).card) bound
    have ind := ih (R.erase v) (erase_ssubset hv) ((erase_subset _ _).trans hR)
      (fun u h => hr u (mem_of_mem_erase h))
    rw [← add_sum_erase R w hv, eq, ← add_assoc]
    linarith only [ind, step]

/-- Choose a threshold with a cubic tail saving at every graph size. -/
private theorem threshold {V : Type} [Fintype V]
    (U : Finset V) (w : V → ℝ) (r : ℝ) (hr : 0 < r)
    (E : Finset V) (hEU : E ⊆ U) (hE : E.Nonempty) (he : ∀ v ∈ E, r ≤ w v) :
    ∃ (t : ℝ) (L : Finset V),
      0 < t ∧ t ≤ r ∧ E ⊆ L ∧ L ⊆ U ∧
      (∀ v ∈ L, t ≤ w v) ∧ (∀ v ∈ U \ L, w v < t) ∧
      r * (E.card : ℝ) ^ 3 ≤ t * (L.card : ℝ) ^ 3 ∧
      2 * (∑ v ∈ U \ L, max (w v) 0) ≤
        t * L.card - t * (L.card : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 := by
  classical
  let B (u : ℝ) := U.filter (fun v => u ≤ w v)
  let score (u : ℝ) := u * ((B u).card : ℝ) ^ 3
  obtain ⟨x, hx, hbest⟩ := exists_max_image U (fun v => score (min r (w v)))
    (hE.mono hEU)
  let t := min r (w x)
  let L := B t
  have ht : t ≤ r := min_le_left _ _
  have eL : E ⊆ B r := fun i hi => mem_filter.mpr ⟨hEU hi, he i hi⟩
  have bound : r * (E.card : ℝ) ^ 3 ≤ t * (L.card : ℝ) ^ 3 := by
    obtain ⟨v,hv⟩ := hE
    have h := hbest v (hEU hv)
    rw [min_eq_left (he v hv)] at h
    refine le_trans ?_ h
    unfold score
    gcongr
  have posE : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr hE
  have pos : 0 < t := pos_of_mul_pos_left
    ((show 0 < r * (E.card : ℝ) ^ 3 by positivity).trans_le bound) (by positivity)
  have els : E ⊆ L := fun i hi => mem_filter.mpr ⟨hEU hi, ht.trans (he i hi)⟩
  have lt : ∀ v ∈ U \ L, w v < t := by
    intro v hv
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hu, h⟩)
  have sub : L ⊆ U := filter_subset _ _
  have high : ∀ v ∈ L, t ≤ w v := fun v hv => (mem_filter.mp hv).2
  refine ⟨t,L,pos,ht,els,sub,high,lt,bound,?_⟩
  let R := (U \ L).filter fun v => 0 < w v
  have ne := hE.mono els
  let C := t * (L.card : ℝ) ^ 3
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hw : ∀ v ∈ U, 0 < w v → w v < t →
      w v * ((U.filter fun u => w v ≤ w u).card : ℝ) ^ 3 ≤ C := by
    intro v hv _ hv'
    have h := hbest v hv
    rw [min_eq_right (hv'.le.trans ht)] at h
    exact h
  have sum := tail_budget U L w t C hc ne sub high hw R
    ((filter_subset _ _).trans sdiff_subset)
    (fun v hv => ⟨(mem_filter.mp hv).2,lt v (mem_filter.mp hv).1⟩)
  have eq : ∑ v ∈ U \ L, max (w v) 0 = ∑ v ∈ R, w v := by
    dsimp [R]
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · apply max_eq_left; exact le_of_lt (by assumption)
    · apply max_eq_right; exact le_of_not_gt (by assumption)
  have hLen : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have top : C / (L.card : ℝ)^2 = t * L.card := by
    dsimp [C]
    field_simp
  have size : L.card + R.card ≤ Fintype.card V := by
    have h := card_le_card (show R ⊆ U \ L from filter_subset _ _)
    rw [card_sdiff_of_subset sub] at h
    have := card_le_card sub
    have := card_le_univ U
    omega
  rw [eq, ← top]
  refine sum.trans (sub_le_sub_left ?_ _)
  change C / (Fintype.card V : ℝ) ^ 2 ≤ _
  gcongr
  exact_mod_cast size

private theorem one_pair {V : Type} (G : SimpleGraph V) (w : V → ℝ)
    (x y : V) (hxy : G.Adj x y) (hs : 0 ≤ w x + w y)
    (I : Finset V) (hI : I ⊆ {x,y})
    (hi : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) :
    I.card ≤ 1 ∧ 0 ≤ (∑ u ∈ I, w u) + max (w x) 0 + max (w y) 0 := by
  classical
  have a := le_max_left (w x) 0
  have b := le_max_right (w x) 0
  have c := le_max_left (w y) 0
  have d := le_max_right (w y) 0
  by_cases e : x ∈ I
  · have f := fun h => hi x e y h hxy
    have eq : I = {x} := by
      ext v
      simp only [mem_singleton]
      exact ⟨fun h => (mem_insert.mp (hI h)).resolve_right
        (fun h' => f (mem_singleton.mp h' ▸ h)),fun h => h.symm ▸ e⟩
    rw [eq]
    simp only [card_singleton, sum_singleton]
    exact ⟨le_rfl, by linarith only [d,b,c,hs]⟩
  by_cases f : y ∈ I
  · have eq : I = {y} := by
      ext v
      simp only [mem_singleton]
      exact ⟨fun h => mem_singleton.mp ((mem_insert.mp (hI h)).resolve_left
        (fun h' => e (h' ▸ h))),fun h => h.symm ▸ f⟩
    rw [eq]
    simp only [card_singleton,sum_singleton]
    exact ⟨le_rfl, by linarith only [d,b,a,hs]⟩
  have eq : I = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    rcases mem_insert.mp (hI hv) with h | h
    · exact e (h ▸ hv)
    · exact f ((mem_singleton.mp h) ▸ hv)
  rw [eq]
  simp only [card_empty, sum_empty]
  exact ⟨by decide, by linarith only [b,d]⟩

/-- Pack disjoint edges. Every independent selection uses at most one
endpoint per edge. Its negative weights can be charged to positive
weights in the pack when the sum on each edge is nonnegative. -/
private theorem pack_edges {V : Type} (G : SimpleGraph V) (w : V → ℝ)
    (t : ℝ) (a k : ℕ) (S : Finset V)
    (hc : a + 2 * k ≤ S.card + 1)
    (ha : ∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ a)
    (hu : ∀ x ∈ S, w x < t)
    (he : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → 0 ≤ w x + w y) :
    ∃ M ⊆ S, M.card = 2 * k ∧ (∀ x ∈ M, -t ≤ w x) ∧
       ∀ I ⊆ M, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
       I.card ≤ k ∧ 0 ≤ (∑ x ∈ I, w x) + ∑ x ∈ M, max (w x) 0 := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, by simp, ?_⟩
    intro I hi _
    have h : I = ∅ := subset_empty.mp hi
    simp [h]
  | succ k ih =>
    have no : ¬∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v := by
      intro hn
      have := ha S (Subset.rfl) hn
      omega
    push Not at no
    obtain ⟨x, hx, y, hy, adj⟩ := no
    have hxy := adj.ne
    have sub : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    let Z := S \ {x,y}
    have hz : Z ⊆ S := sdiff_subset
    have cc : Z.card = S.card - 2 := by
      rw [show Z = S \ {x,y} from rfl,card_sdiff_of_subset sub]
      simp [hxy]
    obtain ⟨M, hM, cm, lo, charge⟩ := ih Z (by omega)
      (fun I hI => ha I (hI.trans hz))
      (fun u h => hu u (hz h))
      (fun u h v h' => he u (hz h) v (hz h'))
    have disj : Disjoint ({x,y} : Finset V) M :=
      disjoint_left.mpr fun _ hp hm => (mem_sdiff.mp (hM hm)).2 hp
    have pos := he x hx y hy adj
    refine ⟨{x,y} ∪ M, union_subset sub (hM.trans hz), ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint disj, cm]
      have h2 : ({x,y} : Finset V).card = 2 := by simp [hxy]
      omega
    · intro v h
      rcases mem_union.mp h with hp | hm
      · simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl
        · linarith only [hu y hy, pos]
        · linarith only [hu x hx, pos]
      · exact lo v hm
    intro I hi hind
    have inside : I \ M ⊆ ({x,y} : Finset V) := by
      intro v hv
      obtain ⟨h,n⟩ := mem_sdiff.mp hv
      exact (mem_union.mp (hi h)).resolve_right n
    have mono : ∀ J ⊆ I, ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v :=
      fun _ hj u h v h' => hind u (hj h) v (hj h')
    obtain ⟨ce, be⟩ := one_pair G w x y adj pos (I \ M) inside (mono _ sdiff_subset)
    obtain ⟨ci, bi⟩ := charge (I ∩ M) inter_subset_right (mono _ inter_subset_left)
    refine ⟨by have := card_inter_add_card_sdiff I M; omega, ?_⟩
    rw [sum_union disj, ← sum_inter_add_sum_sdiff I M w]
    rw [sum_insert (by simp [hxy] : x ∉ ({y} : Finset V)),sum_singleton]
    linarith only [be,bi]

private theorem at_least {V : Type} (I : Finset V) (w : V → ℝ) (t : ℝ)
    (h : ∀ v ∈ I, t ≤ w v) : t * I.card ≤ ∑ v ∈ I, w v := by
  calc
    _ = ∑ _v ∈ I, t := by simp [mul_comm]
    _ ≤ _ := sum_le_sum h

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro V _ G S a d hs h5 ha w hsum r hr E he epos elen het
  obtain ⟨t,L,ht,tr,el,ls,lt,sm,q,tail⟩ := threshold S w r hr E he epos het
  have lc := card_le_univ L
  have npos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast (card_pos.mpr epos).trans_le (card_le_univ E)
  have q' := div_le_div_of_nonneg_right q (sq_nonneg (Fintype.card V : ℝ))
  rcases le_total d L.card with hlarge | hsmall
  · obtain ⟨D, ed, dl, cd⟩ := exists_subsuperset_card_eq el elen hlarge
    refine ⟨D,dl.trans ls,cd,ed,fun v hv => ?_,?_⟩
    · exact (neg_nonpos.mpr hr.le).trans (ht.le.trans (lt v (dl hv)))
    intro I hi _ hcard
    have ci : (Fintype.card V : ℝ) ≤ 5 * (2 * (I.card : ℝ) + 1) := by
      exact_mod_cast (show Fintype.card V ≤ 5 * (2 * I.card + 1) by omega)
    have aa := at_least I w t (fun v hv => lt v (dl (hi hv)))
    have cd' : (L.card : ℝ) ≤ Fintype.card V := by exact_mod_cast lc
    refine q'.trans ?_
    calc
      _ ≤ t * (Fintype.card V : ℝ)^3 / (Fintype.card V : ℝ)^2 := by gcongr
      _ = t * (Fintype.card V : ℝ) := by field_simp
      _ ≤ t * (5 * (2 * (I.card : ℝ) + 1)) := by gcongr
      _ ≤ _ := by linarith only [aa,hr,tr]
  · let k := (d - L.card + 1) / 2
    have sk : a + 2 * k ≤ (S \ L).card + 1 := by
      rw [card_sdiff_of_subset ls]
      dsimp only [k]
      omega
    obtain ⟨M,ms,cm,lo,charge⟩ := pack_edges G w t a k (S \ L) sk
      (fun I hi => ha I (hi.trans sdiff_subset)) sm
      (fun x hx y hy => hsum x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    have enough : d - L.card ≤ M.card := by dsimp only [k] at cm; omega
    obtain ⟨P,pm,cp⟩ := exists_subset_card_eq enough
    have dp : Disjoint L P :=
      disjoint_left.mpr fun _ hl hp => (mem_sdiff.mp (ms (pm hp))).2 hl
    refine ⟨L ∪ P, union_subset ls ((pm.trans ms).trans sdiff_subset), ?_,
            el.trans subset_union_left, ?_, ?_⟩
    · rw [card_union_of_disjoint dp, cp]
      omega
    · intro v hv
      rcases mem_union.mp hv with h | h
      · exact (neg_nonpos.mpr hr.le).trans (ht.le.trans (lt v h))
      · exact (neg_le_neg tr).trans (lo v (pm h))
    intro I hi hind hcard
    have im : I \ L ⊆ M := by
      intro x hx
      obtain ⟨h,n⟩ := mem_sdiff.mp hx
      exact pm ((mem_union.mp (hi h)).resolve_left n)
    obtain ⟨c,b⟩ := charge (I \ L) im
      (fun u hu v hv => hind u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1)
    have ci : (L.card : ℝ) ≤ 2 * ((I ∩ L).card : ℝ) + 2 := by
      have := card_inter_add_card_sdiff I L
      dsimp only [k] at c
      exact_mod_cast (show L.card ≤ 2 * (I ∩ L).card + 2 by omega)
    have ca := mul_le_mul_of_nonneg_left ci ht.le
    have low := at_least (I ∩ L) w t (fun v hv => lt v (mem_inter.mp hv).2)
    have high : (∑ v ∈ M, max (w v) 0) ≤ ∑ v ∈ S \ L, max (w v) 0 :=
      sum_le_sum_of_subset_of_nonneg ms (fun i _ _ => le_max_right _ _)
    have id := sum_inter_add_sum_sdiff I L w
    have bound : t * (L.card : ℝ)^3 / (Fintype.card V : ℝ)^2 ≤
        2 * (∑ v ∈ I, w v) + 2 * r := by
      linarith only [ca,low,high,b,id,tail,tr]
    have gain := q'.trans bound
    linarith only [gain, show 0 ≤ r * (E.card : ℝ)^3 / (Fintype.card V : ℝ)^2 by positivity]
