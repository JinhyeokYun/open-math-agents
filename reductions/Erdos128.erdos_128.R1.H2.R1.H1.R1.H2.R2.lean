import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1

/-!
# A cubic reserve for the independence boundary in Erdős 128

The parent lower-middle split is due to @rickmanelius. Razborov's Theorem 3.6
and the independence question in Section 5 of arXiv:2104.09406 motivate
studying the range just below 2/5.

Take a maximum independent set A. The deficit of v outside A is |A| minus
twice its degree into A. Deficits have nonnegative sum on each exterior edge.
H1 is a weighted reserve theorem for arbitrary such weights, with no density
assumptions. It finds d vertices including a specified high-deficit set.
All have controlled negative deficit, and every independent selection
occupying at least floor(d/2) of them has a quantitative saving. Its proof
maximizes a threshold times the cube of a level-set size and packs edges.

With d = n - 2|A|, a single large row of the reserve now gives the desired
half. H2 concerns only short rows. H3 deals with near-complementary
attachments on the outside. H4 leaves the original density window away from
the independence boundary. The small numerical scales leave room for losses
in the moment and stability arguments.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2
open Finset OMA.R_Erdos128_erdos_128_R1 OMA.R_Erdos128_erdos_128_R1_H2_R1
open scoped Classical

private theorem big_gain (n e : ℕ) (hn : 0 < n) (he : n ≤ 10 ^ 30 * e) :
    (n : ℝ)^2 / 10 ^ 220 ≤ (n / 10 ^ 130 : ℝ) * (e : ℝ)^3 / (n : ℝ)^2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) / 10 ^ 30 ≤ e := by
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact_mod_cast he
  calc
    _ = (n / 10 ^ 130 : ℝ) * ((n : ℝ) / 10 ^ 30)^3 / (n : ℝ)^2 := by
      field_simp
    _ ≤ _ := by gcongr

private theorem enough_discount (n a k p : ℕ) (ha : 5 * a < 2 * n)
    (hg : 10 ^ 240 * (2 * n - 5 * a) ≤ n) (hk : 2 * k + 2 * a ≤ n)
    (h : (n : ℝ)^2 / 10 ^ 220 ≤
      5 * (2 * ((k : ℝ) * a - 2 * p) + 2 * (n / 10 ^ 130 : ℝ))) :
    50 * p ≤ n ^ 2 := by
  have hl : 10 ^ 240 ≤ n := by
    have h1 : 1 ≤ 2 * n - 5 * a := by omega
    simpa using (Nat.mul_le_mul_left (10 ^ 240) h1).trans hg
  have h1 : (10 : ℝ)^240 ≤ n := by exact_mod_cast hl
  have h2 : (10 : ℝ)^240 * (2 * n - 5 * (a : ℝ)) ≤ n := by
    have h' : (10 : ℝ)^240 * ((2 * n - 5 * a : ℕ) : ℝ) ≤ n := by exact_mod_cast hg
    rw [Nat.cast_sub ha.le] at h'
    push_cast at h'
    exact h'
  have h3 : 2 * (k : ℝ) + 2 * a ≤ n := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ n := by positivity
  have hm : (0 : ℝ) ≤ a := by positivity
  suffices 50 * (p : ℝ) ≤ (n : ℝ)^2 by exact_mod_cast this
  linarith only [h, sq_nonneg (2 * (n : ℝ) - 5 * (a : ℝ)),
    mul_le_mul_of_nonneg_right h3 hm, mul_le_mul_of_nonneg_right h2 hn,
    mul_le_mul_of_nonneg_right h1 hn, hn]

private theorem sum_on_edge {V : Type} [Fintype V] (G : SimpleGraph V)
    (hf : G.CliqueFree 3) (A : Finset V) (x y : V) (h : G.Adj x y) :
    0 ≤ ((A.card : ℝ) - 2 * (A.filter (G.Adj x)).card) +
        ((A.card : ℝ) - 2 * (A.filter (G.Adj y)).card) := by
  have disj : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj y)) := by
    refine disjoint_left.mpr fun v hx hy => ?_
    exact nbhd_indep G hf v x
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.symm⟩)
      y (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.symm⟩) h
  have hc := card_le_card (union_subset
    (filter_subset (G.Adj x) A) (filter_subset (G.Adj y) A))
  rw [card_union_of_disjoint disj] at hc
  have hc' : ((A.filter (G.Adj x)).card : ℝ) + (A.filter (G.Adj y)).card ≤
      A.card := by exact_mod_cast hc
  linarith

/-- Quantitative selection with a prescribed core and nonnegative edge sums. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V) (a d : ℕ),
    a + d ≤ S.card → Fintype.card V ≤ 5 * d →
    (∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ a) →
    ∀ (w : V → ℝ), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → 0 ≤ w x + w y) →
    ∀ (r : ℝ), 0 < r → ∀ E ⊆ S, E.Nonempty → E.card ≤ d →
    (∀ v ∈ E, r ≤ w v) →
    ∃ D ⊆ S, D.card = d ∧ E ⊆ D ∧ (∀ v ∈ D, -r ≤ w v) ∧
      ∀ I ⊆ D, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → d ≤ 2 * I.card + 1 →
      r * (E.card : ℝ)^3 / (Fintype.card V : ℝ)^2 ≤
        5 * (2 * (∑ v ∈ I, w v) + 2 * r)

/-- In a graph at the independence boundary, a low-degree reserve whose
rows all fall short of completing the half. Intended for a strict second
moment estimate by averaging completions over the vertices of A. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    (∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ A.card) →
    let n := Fintype.card V
    let w := fun v => (A.card : ℝ) - 2 * (A.filter (G.Adj v)).card
    5 * A.card < 2 * n → 10 ^ 240 * (2 * n - 5 * A.card) ≤ n →
    ∀ D ⊆ (univ \ A), D.card = n - 2 * A.card →
    (∀ v ∈ D, -(n : ℝ) / 10 ^ 130 ≤ w v) →
    n ≤ 10 ^ 30 * (D.filter fun v => (n : ℝ) ≤ 10 ^ 30 * w v).card →
    (∀ x ∈ A, 2 * (D.filter (G.Adj x)).card + 1 < D.card) →
    ∃ T : Set V, 2 * T.ncard + 1 ≥ n ∧ 50 * (G.induce T).edgeSet.ncard ≤ n ^ 2

/-- Almost every outside vertex already sees at least about half of A.
Study complementary neighbourhoods along the edges outside A. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    let n := Fintype.card V
    let w := fun v => (A.card : ℝ) - 2 * (A.filter (G.Adj v)).card
    5 * A.card < 2 * n → 10 ^ 240 * (2 * n - 5 * A.card) ≤ n →
    10 ^ 30 * ((univ \ A).filter fun v => (n : ℝ) ≤ 10 ^ 30 * w v).card < n →
    ∃ T : Set V, 2 * T.ncard + 1 ≥ n ∧ 50 * (G.induce T).edgeSet.ncard ≤ n ^ 2

/-- The remaining density range with a fixed positive gap from 2/5. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      Fintype.card V < 10 ^ 240 * (2 * Fintype.card V - 5 * I.card)) →
    ∃ T : Set V, 2 * T.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce T).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1.H2 := by
  classical
  intro reserve smallRows clean far V _ G hf hlo hhi hAlpha
  let n := Fintype.card V
  let pool := (univ : Finset (Finset V)).filter fun I =>
    ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v
  have ne : pool.Nonempty := ⟨∅, by simp [pool]⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image pool Finset.card ne
  have ind : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v := (mem_filter.mp hA).2
  have maxA : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) → I.card ≤ A.card :=
    fun I hi => hm I (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have ha : 5 * A.card < 2 * n := by
    have ha' : G.IsIndepSet (A : Set V) :=
      (G.isIndepSet_iff).mpr fun u hu v hv _ => ind u hu v hv
    simpa only [Set.ncard_coe_finset] using hAlpha A ha'
  by_cases gap : 10 ^ 240 * (2 * n - 5 * A.card) ≤ n
  case neg =>
    apply far V G hf hlo hhi
    intro I hi
    exact lt_of_lt_of_le (lt_of_not_ge gap)
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (maxA I hi)) _))
  let w := fun v => (A.card : ℝ) - 2 * (A.filter (G.Adj v)).card
  let S := (univ : Finset V) \ A
  let d := n - 2 * A.card
  let L := S.filter fun v => (n : ℝ) ≤ 10 ^ 30 * w v
  by_cases few : 10 ^ 30 * L.card < n
  · exact clean V G hf A ind ha gap few
  have hn : 0 < n := by omega
  have ce : n ≤ 10 ^ 30 * min L.card d := by
    dsimp only [d]
    omega
  obtain ⟨E, el, ee⟩ := exists_subset_card_eq (min_le_left L.card d)
  rw [← ee] at ce
  have en : E.Nonempty := card_pos.mp (by omega)
  have ed := ee.le.trans (min_le_right _ _)
  have rpos : 0 < (n / 10 ^ 130 : ℝ) := by positivity
  have ev : ∀ v ∈ E, (n / 10 ^ 130 : ℝ) ≤ w v := by
    intro v hv
    have h : (n : ℝ) ≤ 10 ^ 30 * w v := (mem_filter.mp (el hv)).2
    have nn : (0:ℝ) ≤ n := by positivity
    linarith only [h,nn]
  have cs : S.card = n - A.card := by
    rw [show S = univ \ A from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
  have d1 : A.card + d ≤ S.card := by dsimp only [d]; omega
  have d2 : n ≤ 5 * d := by dsimp only [d]; omega
  obtain ⟨D,ds,dc,ed',floorD,benefit⟩ := reserve V G S A.card d d1 d2
    (fun I _ hi => maxA I hi) w (fun x _ y _ => sum_on_edge G hf A x y)
    _ rpos E (el.trans (filter_subset _ _)) en ed ev
  by_cases short : ∀ x ∈ A, 2 * (D.filter (G.Adj x)).card + 1 < D.card
  · refine smallRows V G hf A ind maxA ha gap D ds dc ?_ ?_ short
    · intro v hv
      rw [neg_div]
      exact floorD v hv
    · have sub : E ⊆ D.filter (fun v => (n : ℝ) ≤ 10 ^ 30 * w v) :=
        fun v hv => mem_filter.mpr ⟨ed' hv, (mem_filter.mp (el hv)).2⟩
      exact ce.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  push Not at short
  obtain ⟨x,_,cx⟩ := short
  let k := n / 2 - A.card
  have ck : k ≤ (D.filter (G.Adj x)).card := by
    dsimp only [d] at dc
    dsimp only [k]
    omega
  obtain ⟨J,hj,cj⟩ := exists_subset_card_eq ck
  have jd : J ⊆ D := hj.trans (filter_subset _ _)
  have jn : J ⊆ (univ : Finset V).filter (G.Adj x) :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hj hv)).2⟩
  have ji : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v :=
    fun u hu v hv => nbhd_indep G hf x u (jn hu) v (jn hv)
  have jd' : d ≤ 2 * J.card + 1 := by
    rw [cj]
    dsimp only [d,k]
    omega
  have disc := (big_gain n E.card hn ce).trans (benefit J jd ji jd')
  have eq : (∑ v ∈ J, w v) = (J.card : ℝ) * A.card -
      2 * ((∑ v ∈ J, (A.filter (G.Adj v)).card : ℕ) : ℝ) := by
    dsimp only [w]
    rw [sum_sub_distrib, ← mul_sum]
    simp
  rw [eq] at disc
  have bound := enough_discount n A.card J.card (∑ v ∈ J, (A.filter (G.Adj v)).card)
    ha gap (by rw [cj]; dsimp only [k]; omega) disc
  have dis : Disjoint A J :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (ds (jd hv))).2 hu
  refine ⟨(↑(A ∪ J) : Set V),?_,?_⟩
  · rw [Set.ncard_coe_finset,card_union_of_disjoint dis,cj]
    change 2 * (A.card + k) + 1 ≥ n
    dsimp only [k]
    omega
  have price := two_mul_induce G (A ∪ J)
  rw [D_union G A J dis ind, D_indep G J ji, zero_add] at price
  change 50 * (G.induce (↑(A ∪ J) : Set V)).edgeSet.ncard ≤ n ^ 2
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2
