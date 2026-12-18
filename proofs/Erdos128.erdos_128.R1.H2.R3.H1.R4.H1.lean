import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R4

/-!
# Two residual graphs for three matchings

For each matching, no vertex of the third set can meet both ends
of a matched edge. Count its other neighbours in two cyclic orders.
The six residual terms form two triangles of sets. Each is bounded
with the internal incidences retained, by Mantel's inequality.
-/

open Finset

namespace OMA.ThreePairBound

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def cost (A B : Finset V) : ℕ := ∑ v ∈ A, (B.filter (G.Adj v)).card

omit [DecidableEq V] in
private theorem flip (A B : Finset V) : cost G A B = cost G B A := by
  simp only [cost, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by simp [G.adj_comm]

private theorem splitLeft {A B : Finset V} (h : Disjoint A B) (S : Finset V) :
    cost G (A ∪ B) S = cost G A S + cost G B S := by
  exact sum_union h

private theorem splitRight (S : Finset V) {A B : Finset V} (h : Disjoint A B) :
    cost G S (A ∪ B) = cost G S A + cost G S B := by
  rw [flip G S, splitLeft G h, flip G A, flip G B]

private theorem sumPair {A B : Finset V} (h : Disjoint A B) :
    cost G (A ∪ B) (A ∪ B) = cost G A A + cost G B B + 2 * cost G A B := by
  rw [splitLeft G h, splitRight G A h, splitRight G B h, flip G B A]
  omega

private theorem sumTriple {A B C : Finset V}
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    cost G (A ∪ B ∪ C) (A ∪ B ∪ C) =
      cost G A A + cost G B B + cost G C C +
      2 * (cost G A B + cost G B C + cost G C A) := by
  rw [sumPair G (disjoint_union_left.mpr ⟨hac, hbc⟩), sumPair G hab,
    splitLeft G hab, flip G A C]
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem noTriangle (ht : G.CliqueFree 3) {a b v : V}
    (e : G.Adj a b) (va : G.Adj v a) (vb : G.Adj v b) : False := by
  have ind := G.isIndepSet_neighborSet_of_triangleFree ht v
  exact ind va vb (G.ne_of_adj e) e

/-- Mantel on an arbitrary set, using a maximum-degree vertex. -/
private theorem mantel (ht : G.CliqueFree 3) (S : Finset V) :
    2 * cost G S S ≤ S.card ^ 2 := by
  by_cases hs : S.Nonempty
  · obtain ⟨v, _, hmax⟩ := S.exists_max_image (fun u => (S.filter (G.Adj u)).card) hs
    let A := S.filter (G.Adj v)
    let B := S \ A
    have hass : A ⊆ S := filter_subset _ _
    have hd : Disjoint A B := disjoint_sdiff
    have hu : A ∪ B = S := union_sdiff_of_subset hass
    have hzero : cost G A A = 0 := by
      refine sum_eq_zero ?_
      intro a ha
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hb', he⟩ := mem_filter.mp hb
      exact noTriangle G ht he (mem_filter.mp ha).2 (mem_filter.mp hb').2
    have hbound : cost G B S ≤ B.card * A.card := by
      calc
        _ ≤ ∑ _b ∈ B, A.card := by
          exact sum_le_sum fun b hb => hmax b (mem_sdiff.mp hb).1
        _ = _ := by simp
    have hcost : cost G S S ≤ 2 * cost G B S := by
      conv_lhs => rw [← hu, sumPair G hd, hzero, flip G A B]
      conv_rhs => rw [← hu, splitRight G B hd]
      omega
    have hn : S.card = A.card + B.card := by rw [← hu, card_union_of_disjoint hd]
    calc
      _ ≤ 2 * (2 * (B.card * A.card)) := by omega
      _ ≤ S.card ^ 2 := by
        rw [hn]
        have hi : 4 * ((B.card : ℤ) * A.card) ≤ (A.card + (B.card : ℤ)) ^ 2 := by
          nlinarith [sq_nonneg ((B.card : ℤ) - A.card)]
        rw [← mul_assoc, show 2 * 2 = (4 : ℕ) by decide]
        exact_mod_cast hi
  · simp [not_nonempty_iff_eq_empty.mp hs, cost]

omit [DecidableEq V] in
private theorem matchCard {A B : Finset V} (f : ↥A ≃ ↥B) :
    A.card = B.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr f

private theorem matchBound (ht : G.CliqueFree 3) (C : Finset V)
    {A B : Finset V} (f : ↥A ≃ ↥B) (hf : ∀ a : ↥A, G.Adj a.val (f a).val) :
    cost G A C + cost G B C ≤ A.card * C.card := by
  let d (x : V) := (C.filter (G.Adj x)).card
  have hs : (∑ a ∈ A.attach, d (f a).val) = ∑ b ∈ B.attach, d b.val :=
    sum_equiv f (fun _ => by simp) (fun _ _ => rfl)
  change (∑ a ∈ A, d a) + (∑ b ∈ B, d b) ≤ _
  rw [← A.sum_attach d, ← B.sum_attach d, ← hs, ← sum_add_distrib]
  calc
    _ ≤ ∑ _a ∈ A.attach, C.card := by
      refine sum_le_sum fun a _ => ?_
      have dis : Disjoint (C.filter (G.Adj a.val)) (C.filter (G.Adj (f a).val)) := by
        refine disjoint_left.mpr fun v hv hw => ?_
        exact noTriangle G ht (hf a) (mem_filter.mp hv).2.symm (mem_filter.mp hw).2.symm
      unfold d
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    _ = _ := by simp

private theorem cutCost {S T : Finset V} (h : T ⊆ S) (A : Finset V) :
    cost G (S \ T) A + cost G T A = cost G S A := by
  exact sum_sdiff h

private theorem unmatched {S T A U : Finset V} (h : T ⊆ S) (u : U ⊆ A) :
    cost G S (A \ U) + T.card * U.card ≤
    cost G (S \ T) (A \ U) + T.card * A.card := by
  have htop : cost G T (A \ U) ≤ T.card * (A \ U).card := by
    calc
      _ ≤ ∑ _v ∈ T, (A \ U).card :=
        sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
      _ = _ := by simp
  have hmul := congrArg (fun k => T.card * k) (card_sdiff_add_card_eq_card u)
  simp only [mul_add] at hmul
  rw [← cutCost G h]
  omega

/-- Use the matching between A and B. The matching towards A leaves
C \ CA in the forward residual set, and similarly for the other direction. -/
private theorem row (ht : G.CliqueFree 3) {A B C AB BA CA CB : Finset V}
    (ab : AB ⊆ A) (ba : BA ⊆ B) (ca : CA ⊆ C) (cb : CB ⊆ C)
    (f : ↥AB ≃ ↥BA) (hf : ∀ a : ↥AB, G.Adj a.val (f a).val) :
    cost G C A + cost G B C + CA.card * AB.card + CB.card * AB.card ≤
      AB.card * C.card + CA.card * A.card + CB.card * B.card +
      cost G (C \ CA) (A \ AB) + cost G (C \ CB) (B \ BA) := by
  have hm := matchBound G ht C f hf
  have ha := unmatched G ca ab
  have hb := unmatched G cb ba
  rw [← matchCard f] at hb
  rw [flip G C (A \ AB)] at ha
  rw [flip G C (B \ BA)] at hb
  rw [flip G C A, ← cutCost G ab C, ← cutCost G ba C]
  omega

/-- Mantel applied to the three sets left by one orientation. -/
private theorem leftover (ht : G.CliqueFree 3) {A B C : Finset V}
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (AB BC CA : Finset V) :
    let X := A \ AB
    let Y := B \ BC
    let Z := C \ CA
    2 * (cost G X X + cost G Y Y + cost G Z Z +
      2 * (cost G X Y + cost G Y Z + cost G Z X)) ≤
      (X.card + Y.card + Z.card) ^ 2 := by
  intro X Y Z
  have hxy : Disjoint X Y := hab.mono sdiff_subset sdiff_subset
  have hxz : Disjoint X Z := hac.mono sdiff_subset sdiff_subset
  have hyz : Disjoint Y Z := hbc.mono sdiff_subset sdiff_subset
  have hm := mantel G ht (X ∪ Y ∪ Z)
  rw [sumTriple G hxy hxz hyz, card_union_of_disjoint (disjoint_union_left.mpr ⟨hxz, hyz⟩),
      card_union_of_disjoint hxy] at hm
  exact hm

/-- The arithmetic after summing the three rows. Both residual unions have
size l, even when the forward and backward matching ends overlap. -/
private theorem combine (a b c x y z e d r k l : ℕ)
    (hs : l + (x + y + z) = a + b + c)
    (hr : 2 * r + k ≤ l ^ 2)
    (h : 2 * e + 2 * (x * y + y * z + z * x) ≤
          (a + b + c) * (x + y + z) + r) :
    2 * (d + 2 * e) + (x + y + z) ^ 2 + k ≤
      (a + b + c) ^ 2 + 2 * (x ^ 2 + y ^ 2 + z ^ 2 + d) := by
  have hi : l ^ 2 + 2 * (a + b + c) * (x + y + z) =
      (a + b + c) ^ 2 + (x + y + z) ^ 2 := by
    rw [← hs]
    ring
  linarith only [hi, hr, h]

end OMA.ThreePairBound

open OMA.ThreePairBound in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R4.H1 := by
  intro V _ G _ ht A B C AB BA BC CB CA AC f g h dab dac dbc
    ab ba bc cb ca ac hf hg hh
  let X := A \ AB
  let Y := B \ BC
  let Z := C \ CA
  let X' := A \ AC
  let Y' := B \ BA
  let Z' := C \ CB
  let r₁ := cost G X Y + cost G Y Z + cost G Z X
  let r₂ := cost G X' Y' + cost G Y' Z' + cost G Z' X'
  let k := cost G X X + cost G Y Y + cost G Z Z +
    cost G X' X' + cost G Y' Y' + cost G Z' Z'
  let l := X.card + Y.card + Z.card
  have h₁ := matchCard f
  have h₂ := matchCard g
  have h₃ := matchCard h
  have hs : l + (AB.card + BC.card + CA.card) = A.card + B.card + C.card := by
    dsimp only [l, X, Y, Z]
    have := card_sdiff_add_card_eq_card ab
    have := card_sdiff_add_card_eq_card bc
    have := card_sdiff_add_card_eq_card ca
    omega
  have hl : X'.card + Y'.card + Z'.card = l := by
    dsimp only [X', Y', Z']
    have := card_sdiff_add_card_eq_card ac
    have := card_sdiff_add_card_eq_card ba
    have := card_sdiff_add_card_eq_card cb
    omega
  have hr : 2 * (r₁ + r₂) + k ≤ l ^ 2 := by
    have hu := leftover G ht dab dac dbc AB BC CA
    have hv := leftover G ht dab dac dbc AC BA CB
    change 2 * (cost G X X + cost G Y Y + cost G Z Z + 2 * r₁) ≤ l ^ 2 at hu
    change 2 * (cost G X' X' + cost G Y' Y' + cost G Z' Z' + 2 * r₂) ≤
      (X'.card + Y'.card + Z'.card) ^ 2 at hv
    rw [hl] at hv
    dsimp only [k]
    omega
  have hc : 2 * (cost G A B + cost G B C + cost G C A) +
         2 * (AB.card * BC.card + BC.card * CA.card + CA.card * AB.card) ≤
         (A.card + B.card + C.card) * (AB.card + BC.card + CA.card) + (r₁ + r₂) := by
    have rowC := row G ht ab ba ca cb f hf
    have rowA := row G ht bc cb ab ac g hg
    have rowB := row G ht ca ac bc ba h hh
    rw [← h₂, flip G (C \ CB) (B \ BA)] at rowC
    rw [← h₃, flip G (A \ AC) (C \ CB)] at rowA
    rw [← h₁, flip G (B \ BA) (A \ AC)] at rowB
    dsimp only [r₁, r₂, X, Y, Z, X', Y', Z']
    linarith only [rowA, rowB, rowC]
  change 2 * cost G (A ∪ B ∪ C) (A ∪ B ∪ C) + (AB.card + BC.card + CA.card) ^ 2 + k ≤
    (A ∪ B ∪ C).card ^ 2 + 2 * (AB.card ^ 2 + BC.card ^ 2 + CA.card ^ 2 +
      cost G A A + cost G B B + cost G C C)
  rw [sumTriple G dab dac dbc,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨dac, dbc⟩), card_union_of_disjoint dab]
  have ans := combine _ _ _ _ _ _ _ (cost G A A + cost G B B + cost G C C) _ _ _ hs hr hc
  simpa only [add_assoc] using ans
