import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1

/-!
# Integer prices and simultaneous lower tails for the sparse half problem

Use only the three-colouring, the order, triangle-freeness, and the upper
edge bound in the parent step. H1 permits a deficient pool, with exact
price accounting even at ties. If the seed is a neighbourhood, the cost
in the centre's colour class is codegree. H2 compares two lists of degrees
into a third colour at opposite thresholds. In H3 every chosen tenth of
each of two classes must pay, together, more than (|I| - n/5)^2 into I.
In particular two tenths of zero degrees are impossible, one on each side.

H3 is the remaining finite density obstruction. There is no assumption
in it that every half has too many edges.

Credit: silvermpx for the parent, the authors of the R3 reduction for
the edge identities, and J. Nunez Gallego-Albertos, Sparse halves in
three-colourable triangle-free graphs, Section 3, for the quantile method.
The bound for independent sets is a special case of Razborov, Theorem 3.6.
We derive it here for the sparse regime by weighted vertex deletion.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1
open Finset
open OMA.R_Erdos128_erdos_128_R3

/-- Complete a seed X of size at most q from a disjoint independent pool Y.
The last price is bounded by the size of X when the pool is sufficient.
Otherwise charge the degree bound D for every remaining slot. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q D : ℕ), q ≤ Fintype.card V →
    (∀ v, (G.neighborFinset v).card ≤ D) →
    ∀ X Y : Finset V, X.card ≤ q → Disjoint X Y →
    (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) →
    (∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) →
    ∃ (t : ℕ) (S : Finset V), X ⊆ S ∧ S.card = q ∧ t ≤ D ∧
      (q ≤ X.card + Y.card → t ≤ X.card) ∧
      (X.card + Y.card < q → t = D) ∧
      (G.induce (S : Set V)).edgeSet.ncard +
        (∑ y ∈ Y, (t - (X.filter (G.Adj y)).card)) ≤ (q - X.card) * t

/-- Two integer lists of costs into the same independent class of size i.
At opposite thresholds the two high sets have independent union.
Clipping the two low tails preserves a definite contribution from any
chosen tenth on each side. -/
def H2 : Prop :=
  ∀ (V : Type) (A B : Finset V) (f g : V → ℕ) (n i h s t : ℕ),
    n = 2 * (i + h) → 5 * i ≤ 2 * n → s ≤ i → t ≤ i →
    (∀ j < i, 10 * h + n ≤ 10 * ((A.filter (fun x => f x ≤ j)).card +
      (B.filter (fun y => g y ≤ i - 1 - j)).card)) →
    n ^ 2 + 50 * (∑ x ∈ A, (s - f x)) < 50 * (h * s) →
    n ^ 2 + 50 * (∑ y ∈ B, (t - g y)) < 50 * (h * t) →
    ∀ A' B' : Finset V, A' ⊆ A → B' ⊆ B → n ≤ 10 * A'.card → n ≤ 10 * B'.card →
      25 * i ^ 2 + n ^ 2 < 10 * n * i + 25 * ((∑ x ∈ A', f x) + ∑ y ∈ B', g y)

/-- An obstruction formulated entirely in terms of degrees, price tests and
three independent classes. The price test also covers a neighbourhood and
the class of its centre when their combined size is below one half. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    G.CliqueFree 3 → G.Colorable 3 → 4 ∣ n → 0 < n → 8 * G.edgeSet.ncard < n ^ 2 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → 5 * I.card ≤ 2 * n) →
    (∀ X Y : Finset V, Disjoint X Y → G.IsIndepSet (X : Set V) →
      G.IsIndepSet (Y : Set V) →
      ∃ t : ℕ, t ≤ 2 * n / 5 ∧ (n / 2 ≤ X.card + Y.card → t ≤ X.card) ∧
        (X.card + Y.card < n / 2 → t = 2 * n / 5) ∧
        n ^ 2 + 50 * (∑ y ∈ Y, (t - (X.filter (G.Adj y)).card)) <
          50 * ((n / 2 - X.card) * t)) →
    (∀ A B I : Finset V, Disjoint A B → Disjoint A I → Disjoint B I →
      G.IsIndepSet (A : Set V) → G.IsIndepSet (B : Set V) → G.IsIndepSet (I : Set V) →
      A.card + B.card + I.card = n →
      ∀ X Y : Finset V, X ⊆ A → Y ⊆ B → n ≤ 10 * X.card → n ≤ 10 * Y.card →
      25 * I.card ^ 2 + n ^ 2 < 10 * n * I.card +
        25 * ((∑ x ∈ X, (I.filter (G.Adj x)).card) + ∑ y ∈ Y, (I.filter (G.Adj y)).card)) →
    False

section PriceBounds

private theorem split_cost {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (hdis : Disjoint X Y)
    (hx : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (G.induce (↑(X ∪ Y) : Set V)).edgeSet.ncard =
      (∑ y ∈ Y, (X.filter (G.Adj y)).card) + (G.induce (Y : Set V)).edgeSet.ncard := by
  have h := two_mul_induce_edgeSet_ncard G (X ∪ Y)
  rw [sum_adj_union_indep G hdis hx, ← two_mul_induce_edgeSet_ncard] at h
  omega

private theorem peel_cost {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) (x : V) (hx : x ∈ Y) :
    (G.induce (↑(Y.erase x) : Set V)).edgeSet.ncard + (Y.filter (G.Adj x)).card =
      (G.induce (Y : Set V)).edgeSet.ncard := by
  have h := split_cost G {x} (Y.erase x) (by simp) (by simp)
  have he : (∑ y ∈ Y.erase x, #(({x} : Finset V).filter (G.Adj y))) =
      (Y.filter (G.Adj x)).card := by
    have ht : Y.filter (G.Adj x) = (Y.erase x).filter (G.Adj x) := by
      ext z
      simp only [mem_filter, mem_erase]
      exact ⟨fun hz => ⟨⟨hz.2.ne.symm, hz.1⟩,hz.2⟩,fun hz => ⟨hz.1.2,hz.2⟩⟩
    rw [ht, card_filter (G.Adj x)]
    apply sum_congr rfl
    intro w _
    by_cases hw : G.Adj w x <;> simp [filter_singleton, hw, G.adj_comm x w]
  rw [he, singleton_union, insert_erase hx] at h
  omega

private theorem rescale_price (r k C E F U c e n : ℕ)
    (hc : F + c = C) (he : U + e = E)
    (hd : r * C + 2 * k * E ≤ (r + 1) * (r * c + k * e))
    (ih : r ^ 2 * n ^ 2 < 50 * k * (r * F + k * U)) :
    (r + 1) ^ 2 * n ^ 2 < 50 * k * ((r + 1) * C + k * E) := by
  have hle : (r + 1) ^ 2 * (r * F + k * U) ≤ r ^ 2 * ((r + 1) * C + k * E) := by
    subst C E
    have hu : 0 ≤ k * (U + e) := Nat.zero_le _
    linarith only [hu, Nat.mul_le_mul_left (r + 1) hd]
  by_contra! hh
  linarith only [Nat.mul_le_mul_left (r^2) hh, Nat.mul_lt_mul_of_pos_left ih (show 0 < (r + 1)^2 by positivity),
    Nat.mul_le_mul_left (50 * k) hle]

/-- Use the quadratic potential for a random completion. Related averaging
arguments appear in the official R2 reduction and R1.H2.R1. Here the
factor for internal edges is k²/m², allowing a single weighted deletion. -/
private theorem thin_price {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (ix : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (k n : ℕ) (hk : 0 < k)
    (hbad : ∀ S : Finset V, X.card + k = S.card →
      n ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard) :
    ∀ m : ℕ, ∀ Y : Finset V, Y.card = m → k ≤ m → Disjoint X Y →
      m ^ 2 * n ^ 2 < 50 * k * (m * (∑ y ∈ Y, (X.filter (G.Adj y)).card) +
        k * (G.induce (Y : Set V)).edgeSet.ncard) := by
  intro m
  induction m with
  | zero => intro Y he hm; omega
  | succ r ih =>
    intro Y hY hm hdis
    by_cases htop : k = r + 1
    · subst k
      have h := hbad (X ∪ Y) (by rw [card_union_of_disjoint hdis,hY])
      rw [split_cost G X Y hdis ix] at h
      linarith only [Nat.mul_lt_mul_of_pos_left h (show 0 < (r + 1)^2 by positivity)]
    let dx (x : V) := (X.filter (G.Adj x)).card
    let dy (x : V) := (Y.filter (G.Adj x)).card
    let score (x : V) := r * dx x + k * dy x
    obtain ⟨v, hv, hMax⟩ := Y.exists_max_image score (card_pos.mp (by omega))
    have h := sum_le_card_nsmul Y score (score v) hMax
    dsimp only [score, dx, dy] at h
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← two_mul_induce_edgeSet_ncard,
      smul_eq_mul,hY] at h
    have hd : r * (∑ y ∈ Y, dx y) + 2 * k * (G.induce (Y : Set V)).edgeSet.ncard ≤
        (r + 1) * (r * dx v + k * dy v) := by
      dsimp only [dx, dy]
      linarith only [h]
    have he : (Y.erase v).card = r := by rw [card_erase_of_mem hv,hY]; omega
    have hh := ih (Y.erase v) he (by omega) (hdis.mono_right (erase_subset _ _))
    exact rescale_price r k _ _ _ _ _ _ n (sum_erase_add _ dx hv) (peel_cost G Y v hv) hd hh

private theorem small_conflict (n m k C E T : ℕ)
    (hpos : 0 < m) (hk : 6 * k ≤ m) (ht : T = C + E)
    (he : n ^ 2 < 50 * E) (hu : 8 * T < n ^ 2)
    (hl : m ^ 2 * n ^ 2 < 50 * k * (m * C + k * E)) : False := by
  have h0 : 50 * (2 * C + E) < 12 * n ^ 2 := by linarith
  have h1 : 2 * (m * C + k * E) ≤ m * (2 * C + E) := by
    linarith only [Nat.mul_le_mul_right E (show 2*k ≤ m by omega)]
  linarith only [hl, Nat.mul_le_mul_left (6*k) h1,
    Nat.mul_le_mul_right (m * (2 * C + E)) hk,
    Nat.mul_lt_mul_of_pos_left h0 (show 0 < m^2 by positivity)]

private theorem indep_plain {V : Type} {G : SimpleGraph V} {A : Finset V}
    (ha : G.IsIndepSet (A : Set V)) : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
  intro x hx y hy hyx
  exact (G.isIndepSet_iff.mp ha) hx hy hyx.ne hyx

private theorem class_cap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ∣ Fintype.card V) (hu : 8 * G.edgeSet.ncard < Fintype.card V ^ 2)
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : 5 * I.card ≤ 2 * Fintype.card V := by
  by_contra! hh
  have no : 2 * I.card < Fintype.card V := by
    by_contra! hm
    have hh' := hbad (I : Set V) (by rw [Set.ncard_coe_finset]; omega)
    have hcost := two_mul_induce_edgeSet_ncard G I
    have hz : ∑ x ∈ I, (I.filter (G.Adj x)).card = 0 :=
      sum_eq_zero (fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr
        (fun y hy => indep_plain hi x hx y hy)))
    omega
  let Y := Iᶜ
  let k := Fintype.card V / 2 - I.card
  have hc : Y.card = Fintype.card V - I.card := card_compl I
  have hd : Disjoint I Y := disjoint_compl_right
  have he : I.card + k = Fintype.card V / 2 := by dsimp [k]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have hK : 6 * k ≤ Y.card := by omega
  have hb : ∀ S : Finset V, I.card + k = S.card →
      Fintype.card V ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hs
    exact hbad S (by rw [Set.ncard_coe_finset]; omega)
  have hl := thin_price G I (indep_plain hi) k _ hk hb Y.card Y rfl (by omega) hd
  have ht := split_cost G I Y hd (indep_plain hi)
  have ht' : (G.induce (↑(I ∪ Y) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    rw [show I ∪ Y = univ by simp [Y], coe_univ]
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using
      G.induceUnivIso.card_edgeFinset_eq
  rw [ht'] at ht
  have hy := hbad (Y : Set V) (by rw [Set.ncard_coe_finset]; omega)
  exact small_conflict _ _ _ _ _ _ (by omega) hK ht hy hu hl

private theorem opposite_slices {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (A B I : Finset V) (n h : ℕ)
    (hab : Disjoint A B) (ha : G.IsIndepSet (A : Set V)) (hb : G.IsIndepSet (B : Set V))
    (hn : A.card + B.card + I.card = n)
    (hh : n = 2 * (I.card + h))
    (cap : ∀ D : Finset V, G.IsIndepSet (D : Set V) → 5 * D.card ≤ 2 * n)
    (j : ℕ) (hj : j < I.card) :
    10 * h + n ≤ 10 * ((A.filter (fun x => (I.filter (G.Adj x)).card ≤ j)).card +
      (B.filter (fun y => (I.filter (G.Adj y)).card ≤ I.card - 1 - j)).card) := by
  let f (x : V) := (I.filter (G.Adj x)).card
  let U := A.filter (fun x => ¬ f x ≤ j)
  let W := B.filter (fun y => ¬ f y ≤ I.card - 1 - j)
  have cross : ∀ x ∈ U, ∀ y ∈ W, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hd : Disjoint (I.filter (G.Adj x)) (I.filter (G.Adj y)) := by
      apply disjoint_left.mpr
      intro z hzx hzy
      exact not_adj_of_cliqueFree_three htf hxy (mem_filter.mp hzy).2 (mem_filter.mp hzx).2
    have hl : f x + f y ≤ I.card := by
      dsimp only [f]
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hx' : ¬ f x ≤ j := (mem_filter.mp hx).2
    have hy' : ¬ f y ≤ I.card - 1 - j := (mem_filter.mp hy).2
    omega
  have hU : U ⊆ A := filter_subset _ _
  have hW : W ⊆ B := filter_subset _ _
  have hind : G.IsIndepSet (↑(U ∪ W) : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy _ hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact indep_plain ha x (hU hx) y (hU hy) hxy
    · exact cross x hx y hy hxy
    · exact cross y hy x hx hxy.symm
    · exact indep_plain hb x (hW hx) y (hW hy) hxy
  have hc := cap (U ∪ W) hind
  rw [card_union_of_disjoint (hab.mono hU hW)] at hc
  have hu := card_filter_add_card_filter_not (s := A) (fun x => f x ≤ j)
  have hw := card_filter_add_card_filter_not (s := B) (fun x => f x ≤ I.card - 1 - j)
  dsimp only [U,W,f] at hc hu hw
  omega

end PriceBounds

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 V fin G htf hdiv hcol _ _ _ _ _ _ _ _ _ hden
  classical
  by_contra hno
  let n := Fintype.card V
  have hp : 0 < n := by
    by_contra! hz
    have hh : Fintype.card V = 0 := by omega
    rw [hh] at hden
    simp at hden
  have bad : ∀ S : Set V, 2 * S.ncard + 1 ≥ n → n ^ 2 < 50 * (G.induce S).edgeSet.ncard :=
    fun S hS => lt_of_not_ge (fun he => hno ⟨S,hS,he⟩)
  have cap := class_cap G hdiv hden bad
  have hd : ∀ v, (G.neighborFinset v).card ≤ 2 * n / 5 := by
    intro v
    have hi : G.IsIndepSet (G.neighborFinset v : Set V) := by
      apply G.isIndepSet_iff.mpr
      intro x hx y hy _ hxy
      exact not_adj_of_cliqueFree_three htf (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hx)
        hxy (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hy)
    have := cap _ hi
    omega
  have prices : ∀ X Y : Finset V, Disjoint X Y → G.IsIndepSet (X : Set V) →
      G.IsIndepSet (Y : Set V) →
      ∃ t : ℕ, t ≤ 2 * n / 5 ∧ (n / 2 ≤ X.card + Y.card → t ≤ X.card) ∧
        (X.card + Y.card < n / 2 → t = 2 * n / 5) ∧
        n ^ 2 + 50 * (∑ y ∈ Y, (t - (X.filter (G.Adj y)).card)) <
          50 * ((n / 2 - X.card) * t) := by
    intro X Y hdXY ix iy
    have hx := cap X ix
    obtain ⟨t,S,_,he,ht,htx,hto,hcost⟩ :=
      h1 V G (n / 2) _ (by omega) hd X Y (by omega) hdXY (indep_plain ix) (indep_plain iy)
    have h := bad (S : Set V) (by rw [Set.ncard_coe_finset]; omega)
    exact ⟨t, ht, htx, hto, by omega⟩
  refine h3 V G htf hcol hdiv hp hden cap prices ?_
  intro A B I hab hai hbi ia ib ii he
  have ha := cap A ia
  have hb := cap B ib
  have hi := cap I ii
  have hq : n = 2 * (I.card + (n / 2 - I.card)) := by omega
  obtain ⟨s,_,hs,_,hs'⟩ := prices I A hai.symm ii ia
  obtain ⟨t,_,ht,_,ht'⟩ := prices I B hbi.symm ii ib
  exact h2 V A B (fun x => (I.filter (G.Adj x)).card)
    (fun y => (I.filter (G.Adj y)).card) n I.card (n / 2 - I.card) s t hq hi
    (hs (by omega)) (ht (by omega)) (opposite_slices G htf A B I n _ hab ia ib he hq cap)
    hs' ht'

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H2_R1
