import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1

/-
# A maximum-degree-sum pentagon and a quadratic deficit bound

Find the walk in the subgraph of vertices of degree at least 3n/8.
In the absence of such a walk, for every high vertex the endpoints of
length-two walks from it among high vertices form an independent set.
Apply this to the ends of a high edge and count the neighbours of a
high point outside both independent sets.

Next maximize the degree sum p, now allowing all vertices. Each
position has at least p-9n/5 possible replacements. The replacement
sets are disjoint and the deficit 2n-5d of each replacement is at least
that of the vertex it can replace. Summing gives the claimed inequality.

The proof uses the triangle, neighbourhood-cardinality and degree lemmas
from R1.H2.R2.H2.R2. For the role played by five-cycles in sparse-half
stability see Norin and Yepremyan, arXiv 1311.5818, and R2.
-/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three deg_lt_two_fifths_of_alpha ncard_neighborSet_eq_card_filter two_mul_edgeSet_ncard)

namespace HighCycle

variable {V : Type}

/-- In the absence of a high pentagon, the points two steps from each
fixed point in H form an independent set. Two such sets suffice. -/
lemma high_walk [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (H : Finset V) (hh : 7*Fintype.card V < 8*H.card)
    (hd : ∀ x ∈ H, 3*Fintype.card V ≤ 8*(G.neighborSet x).ncard) :
    ∃ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) ∧ ∀ i, a i ∈ H := by
  classical
  by_contra! hno
  let S (x : V) := H.filter (fun z ↦ ∃ w ∈ H, G.Adj x w ∧ G.Adj w z)
  have indep (x : V) (hx : x ∈ H) : G.IsIndepSet (S x : Set V) := by
    intro u hu v hv _ huv
    obtain ⟨hu',y,hy,hxy,hyu⟩ := mem_filter.mp (show u ∈ S x from hu)
    obtain ⟨hv',z,hz,hxz,hzv⟩ := mem_filter.mp (show v ∈ S x from hv)
    let a : Fin 5 → V := ![x,y,u,v,z]
    have h1 : ∀ i, G.Adj (a i) (a (i+1)) := by
      intro i
      fin_cases i
      · exact hxy
      · exact hyu
      · exact huv
      · exact hzv.symm
      · exact hxz.symm
    obtain ⟨i,hi⟩ := hno a h1
    apply hi
    fin_cases i
    · exact hx
    · exact hy
    · exact hu'
    · exact hv'
    · exact hz
  have edge : ∃ x ∈ H, ∃ y ∈ H, G.Adj x y := by
    by_contra! h
    have hI : G.IsIndepSet (H : Set V) := fun x hx y hy _ ↦ h x hx y hy
    have hc := ha H hI
    rw [Set.ncard_coe_finset] at hc
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := edge
  have h1 := ha (S x) (indep x hx)
  have h2 := ha (S y) (indep y hy)
  rw [Set.ncard_coe_finset] at h1 h2
  have escape : ∃ z ∈ H, z ∉ S x ∧ z ∉ S y := by
    by_contra! h
    have sub : H ⊆ S x ∪ S y := by
      intro z hz
      exact mem_union.mpr (or_iff_not_imp_left.mpr (h z hz))
    have hb := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨z,hz,hzx,hzy⟩ := escape
  let N (u : V) := univ.filter (G.Adj u)
  have hN (u : V) : (N u).card = (G.neighborSet u).ncard :=
    (ncard_neighborSet_eq_card_filter G u).symm
  have dis : Disjoint (N x) (N y) := by
    refine disjoint_left.mpr fun w hw hw' ↦ ?_
    exact not_adj_of_cliqueFree_three hf hxy (mem_filter.mp hw').2 (mem_filter.mp hw).2
  have sub : (N x ∪ N y) ∩ N z ⊆ univ \ H := by
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
    have hwz := (mem_filter.mp hw₂).2.symm
    refine mem_sdiff.mpr ⟨mem_univ _,fun h ↦ ?_⟩
    rcases mem_union.mp hw₁ with h'|h'
    · exact hzx (mem_filter.mpr ⟨hz,w,h,(mem_filter.mp h').2,hwz⟩)
    · exact hzy (mem_filter.mpr ⟨hz,w,h,(mem_filter.mp h').2,hwz⟩)
  have h3 := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ H),card_univ] at h3
  have h4 := card_union_add_card_inter (N x ∪ N y) (N z)
  rw [card_union_of_disjoint dis,hN,hN,hN] at h4
  have h5 := card_le_univ ((N x ∪ N y) ∪ N z)
  have h6 := card_le_univ H
  have h7 := hd x hx
  have h8 := hd y hy
  have h9 := hd z hz
  omega

lemma top_walk [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (he : 127*(Fintype.card V)^2 ≤ 640*G.edgeSet.ncard) :
    ∃ a : Fin 5 → V, (∀ i, G.Adj (a i) (a (i+1))) ∧
      15*Fintype.card V ≤ 8*(∑ i, (G.neighborSet (a i)).ncard) ∧
      ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
        (∑ i, (G.neighborSet (b i)).ncard) ≤ ∑ i, (G.neighborSet (a i)).ncard := by
  classical
  let n := Fintype.card V
  let d (v : V) := (G.neighborSet v).ncard
  have hn : 0 < n := by
    have h := ha ∅ (by simp [SimpleGraph.IsIndepSet])
    unfold n
    omega
  let H := univ.filter (fun v ↦ 3*n ≤ 8*d v)
  have hstep (v : V) : 40*d v < 15*n + (if v ∈ H then n else 0) := by
    by_cases h : v ∈ H
    · rw [if_pos h]
      have hc : 5*d v < 2*n := deg_lt_two_fifths_of_alpha G hf ha v
      omega
    · rw [if_neg h]
      have hx : ¬3*n ≤ 8*d v := fun x ↦ h (mem_filter.mpr ⟨mem_univ _,x⟩)
      omega
  have ne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; exact hn)
  have hs := sum_lt_sum_of_nonempty ne (fun v _ ↦ hstep v)
  have hd : 2*G.edgeSet.ncard = ∑ v, d v := two_mul_edgeSet_ncard G
  have hH : (∑ v, if v ∈ H then n else 0) = H.card*n := by
    rw [← sum_filter]
    simp
  rw [← mul_sum,← hd,sum_add_distrib,hH,sum_const,card_univ,smul_eq_mul] at hs
  have hh : 7*n < 8*H.card := by
    by_contra! h
    have h' := Nat.mul_le_mul_right n h
    change 40*(2*G.edgeSet.ncard) < n*(15*n) + H.card*n at hs
    change 127*n^2 ≤ 640*G.edgeSet.ncard at he
    linarith only [h',hs,he]
  obtain ⟨a,hadj,hhigh⟩ := high_walk G hf ha H hh (fun x hx ↦ (mem_filter.mp hx).2)
  let W := (univ : Finset (Fin 5 → V)).filter (fun a ↦ ∀ i, G.Adj (a i) (a (i+1)))
  have hw : a ∈ W := mem_filter.mpr ⟨mem_univ _,hadj⟩
  obtain ⟨b,hb,hbest⟩ := exists_max_image W (fun a ↦ ∑ i, d (a i)) ⟨a,hw⟩
  refine ⟨b,(mem_filter.mp hb).2,?_,fun c hc ↦ hbest c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩
  have hs' := sum_le_sum (s:=univ) (fun i _ ↦ (mem_filter.mp (hhigh i)).2)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at hs'
  change 15*n ≤ 8*(∑ i, d (b i))
  linarith only [hs', hbest a hw]

lemma unfold_five (f : Fin 5 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  omega

/-- For each i, losing the contact at both i+2 and i+3 leaves
at most one contact, unless this point can replace i. -/
lemma contact_rows (b : Fin 5 → Bool)
    (hb : ∀ i : Fin 5, b i = true → b (i+1) ≠ true) :
    (∀ i : Fin 5, (∑ j, (b j).toNat) ≤
      1 + (b (i+2)).toNat + (b (i+3)).toNat + (b (i+1) && b (i+4)).toNat) ∧
      (∑ i : Fin 5, (b (i+1) && b (i+4)).toNat) ≤ 1 := by
  have tab : ∀ a₀ a₁ a₂ a₃ a₄ : Bool,
      let f : Fin 5 → Bool := ![a₀,a₁,a₂,a₃,a₄]
      let s (i : Fin 5) := (f (i+1) && f (i+4)).toNat
      (∀ i, f i = true → f (i+1) ≠ true) →
      (∀ i, a₀.toNat+a₁.toNat+a₂.toNat+a₃.toNat+a₄.toNat ≤
        1+(f (i+2)).toNat+(f (i+3)).toNat+s i) ∧
      s 0+s 1+s 2+s 3+s 4 ≤ 1 := by decide +kernel
  have bf : ![b 0,b 1,b 2,b 3,b 4] = b := by
    funext i
    fin_cases i <;> rfl
  have ht := tab (b 0) (b 1) (b 2) (b 3) (b 4)
  dsimp only at ht
  rw [bf] at ht
  simp only [unfold_five]
  exact ht hb

lemma exchange [Fintype V] (G : SimpleGraph V) (a : Fin 5 → V)
    (h : ∀ i, G.Adj (a i) (a (i+1)))
    (hmax : ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
        (∑ i, (G.neighborSet (b i)).ncard) ≤ ∑ i, (G.neighborSet (a i)).ncard)
    (i : Fin 5) (v : V) (h1 : G.Adj (a (i+1)) v) (h4 : G.Adj (a (i+4)) v) :
    (G.neighborSet v).ncard ≤ (G.neighborSet (a i)).ncard := by
  classical
  let d (x : V) := (G.neighborSet x).ncard
  let b (j : Fin 5) := if j = i then v else a j
  have hb : ∀ j, G.Adj (b j) (b (j+1)) := by
    intro j
    unfold b
    by_cases hj : j = i
    · subst j
      have hne : ∀ k : Fin 5, k+1 ≠ k := by decide
      rw [if_pos rfl,if_neg (hne i)]
      exact h1.symm
    rw [if_neg hj]
    by_cases he : j+1 = i
    · rw [if_pos he]
      have hx : j = i+4 := (by decide : ∀ k l : Fin 5, k+1=l → k=l+4) j i he
      rw [hx]
      exact h4
    · rw [if_neg he]
      exact h j
  have eq (j : Fin 5) : d (b j) + (if j=i then d (a i) else 0) =
      d (a j) + (if j=i then d v else 0) := by
    by_cases he : j=i <;> simp [b, he, add_comm]
  have hh := sum_congr (show (univ : Finset (Fin 5)) = univ from rfl) (fun j _ ↦ eq j)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hh
  have hm : (∑ j, d (b j)) ≤ ∑ j, d (a j) := hmax b hb
  change d v ≤ d (a i)
  omega

lemma sum_defect [Fintype V] (G : SimpleGraph V)
    (hd : ∀ v, 5*(G.neighborSet v).ncard < 2*Fintype.card V) :
    (∑ v, (2*Fintype.card V-5*(G.neighborSet v).ncard)) +
        10*G.edgeSet.ncard = 2*(Fintype.card V)^2 := by
  classical
  have h : (∑ v, ((2*Fintype.card V - 5*(G.neighborSet v).ncard) +
      5*(G.neighborSet v).ncard)) = ∑ _ : V, 2*Fintype.card V :=
    sum_congr rfl (fun v _ ↦ Nat.sub_add_cancel (hd v).le)
  rw [sum_add_distrib,← mul_sum,← two_mul_edgeSet_ncard G,sum_const,card_univ,smul_eq_mul] at h
  linarith only [h]

lemma cycle_defect [Fintype V] (G : SimpleGraph V) (a : Fin 5 → V)
    (hd : ∀ v, 5*(G.neighborSet v).ncard < 2*Fintype.card V) :
    (∑ i, (2*Fintype.card V - 5*(G.neighborSet (a i)).ncard)) =
       5*(2*Fintype.card V - ∑ i, (G.neighborSet (a i)).ncard) := by
  have h : (∑ i, ((2*Fintype.card V-5*(G.neighborSet (a i)).ncard) +
      5*(G.neighborSet (a i)).ncard)) = ∑ _ : Fin 5, 2*Fintype.card V :=
    sum_congr rfl (fun i _ ↦ Nat.sub_add_cancel (hd (a i)).le)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

lemma defect_transfer (n p D : ℕ) [Fintype V] (r : V → ℕ) (g : Fin 5 → ℕ)
    (m : V → Fin 5 → ℕ) (h1 : (∑ v, r v) = D)
    (h2 : (∑ i, g i) = 5*(2*n-p)) (h3 : ∀ i, 5*p ≤ 9*n + 5*(∑ v, m v i))
    (h4 : ∀ v, (∑ i, m v i) ≤ 1) (h5 : ∀ v i, m v i ≠ 0 → g i ≤ r v) :
    (2*n-p)*(5*p-9*n) ≤ D := by
  have row (v : V) : (∑ i, g i*m v i) ≤ r v := by
    calc
      _ ≤ ∑ i, r v * m v i := by
        refine sum_le_sum fun i _ ↦ ?_
        by_cases h : m v i = 0
        · rw [h]
          simp
        exact Nat.mul_le_mul_right _ (h5 v i h)
      _ = r v * ∑ i, m v i := (mul_sum _ _ _).symm
      _ ≤ r v := by simpa using Nat.mul_le_mul_left (r v) (h4 v)
  have hh := sum_le_sum (s:=univ) (fun v _ ↦ row v)
  rw [sum_comm,h1] at hh
  have col (i : Fin 5) : g i*(5*p-9*n) ≤ 5*(∑ v, g i*m v i) := by
    have h : 5*p - 9*n ≤ 5*(∑ v, m v i) := by have := h3 i; omega
    rw [← mul_sum]
    calc
      _ ≤ g i*(5*(∑ v, m v i)) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have h := sum_le_sum (s:=univ) fun i _ ↦ col i
  rw [← sum_mul,h2, ← mul_sum,mul_assoc] at h
  omega

/-- A quantitative inequality for a pentagon of maximum degree sum p.
The inequality also applies to low densities, where it may be vacuous. -/
lemma anchor_bound [Fintype V] (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (ha : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (a : Fin 5 → V) (h : ∀ i, G.Adj (a i) (a (i+1)))
    (hmax : ∀ b : Fin 5 → V, (∀ i, G.Adj (b i) (b (i+1))) →
        (∑ i, (G.neighborSet (b i)).ncard) ≤ ∑ i, (G.neighborSet (a i)).ncard) :
    let p := ∑ i, (G.neighborSet (a i)).ncard
    (2*Fintype.card V-p)*(5*p-9*Fintype.card V) +
      10*G.edgeSet.ncard ≤ 2*(Fintype.card V)^2 := by
  classical
  let n := Fintype.card V
  let d (v : V) := (G.neighborSet v).ncard
  let p := ∑ i, d (a i)
  let r (v : V) := 2*n-5*d v
  let b (v : V) (i : Fin 5) := decide (G.Adj (a i) v)
  let m (v : V) (i : Fin 5) := (b v (i+1) && b v (i+4)).toNat
  have hd (v : V) : 5*d v < 2*n := deg_lt_two_fifths_of_alpha G hf ha v
  have hb (v : V) : ∀ i, b v i = true → b v (i+1) ≠ true := by
    intro i h1 h2
    exact not_adj_of_cliqueFree_three hf (h i) (of_decide_eq_true h2) (of_decide_eq_true h1)
  have hv (i : Fin 5) : (∑ v, (b v i).toNat) = d (a i) := by
    unfold d
    rw [ncard_neighborSet_eq_card_filter]
    have eq (v : V) : (b v i).toNat = if G.Adj (a i) v then 1 else 0 := by
      by_cases h' : G.Adj (a i) v <;> simp [b,h']
    simp [eq]
  have H3 (i : Fin 5) : 5*p ≤ 9*n + 5*(∑ v, m v i) := by
    have hc := sum_le_sum (s:=univ) fun v _ ↦ (contact_rows _ (hb v)).1 i
    rw [sum_comm] at hc
    simp only [sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hc
    change p ≤ n + d (a (i+2)) + d (a (i+3)) + ∑ v, m v i at hc
    have h1 := hd (a (i+2))
    have h2 := hd (a (i+3))
    omega
  have H4 (v : V) : (∑ i, m v i) ≤ 1 := (contact_rows _ (hb v)).2
  have H5 (v : V) (i : Fin 5) (hi : m v i ≠ 0) : r (a i) ≤ r v := by
    have adj₁ : G.Adj (a (i+1)) v := by
      by_contra h'
      simp [m,b,h'] at hi
    have adj₄ : G.Adj (a (i+4)) v := by
      by_contra h'
      simp [m,b,h'] at hi
    have he : d v ≤ d (a i) := exchange G a h hmax i v adj₁ adj₄
    unfold r
    omega
  have hx := defect_transfer n p (∑ v, r v) r (fun i ↦ r (a i)) m rfl
    (cycle_defect G a hd) H3 H4 H5
  have hy : (∑ v, r v) + 10 * G.edgeSet.ncard = 2*n^2 := sum_defect G hd
  exact (Nat.add_le_add_right hx _).trans hy.le

end HighCycle

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1.H1 := by
  intro V _ G hf ha he
  obtain ⟨a,h,hp,hmax⟩ := HighCycle.top_walk G hf ha he
  exact ⟨a,h,hp,HighCycle.anchor_bound G hf ha a h hmax,hmax⟩
