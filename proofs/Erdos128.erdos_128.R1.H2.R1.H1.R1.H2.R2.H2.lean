import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2

/-!
# Short rows in the weighted reserve

This proves H2 of the independence-boundary reduction. The starting point
is Razborov's extension method (arXiv:2104.09406, Section 4.5). We first
enlarge the maximum independent set A at low cost to show that the sum
of the attachment shortfalls on the original reserve is negligible.

Keep a row of the reserve and complete it with arbitrary other points.
Even charging every pair in the added set gives a strict quadratic
saving. Linearize that saving around a prescribed small positive c,
then sum over the rows of A. The resulting second moment is controlled
by a chord with a shortfall correction. The heavy core forces a saving
that exceeds the correction. All counts are unscaled, and the proof
works at odd orders without passing to a blow-up or a fractional half.
-/

open Finset OMA.R_Erdos128_erdos_128_R1 OMA.R_Erdos128_erdos_128_R1_H2_R1
open scoped Classical
variable {V : Type} (G : SimpleGraph V)

private noncomputable def att (X : Finset V) (v : V) : ℝ :=
  (X.filter (G.Adj v)).card

private noncomputable def twice (X : Finset V) : ℝ :=
  ∑ v ∈ X, att G X v

private theorem att_union (X Y : Finset V) (h : Disjoint X Y) (v : V) :
    att G (X ∪ Y) v = att G X v + att G Y v := by
  unfold att
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h), Nat.cast_add]

private theorem att_le (X : Finset V) (v : V) : att G X v ≤ X.card := by
  unfold att
  exact_mod_cast card_filter_le _ _

private theorem rows (B D : Finset V) (f : V → ℝ) :
    (∑ v ∈ B, ∑ u ∈ D.filter (G.Adj v), f u) =
      ∑ u ∈ D, att G B u * f u := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  calc
    _ = ∑ v ∈ B, if G.Adj u v then f u else 0 := by
      exact sum_congr rfl fun v _ => by rw [G.adj_comm]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

private theorem swap_att (B D : Finset V) :
    (∑ v ∈ B, att G D v) = ∑ u ∈ D, att G B u := by
  simpa [att, nsmul_eq_mul] using rows G B D (fun _ => 1)

private theorem twice_add (X Y : Finset V) (hd : Disjoint X Y) :
    twice G (X ∪ Y) = twice G X + twice G Y + 2 * (∑ v ∈ Y, att G X v) := by
  unfold twice
  rw [sum_union hd]
  simp_rw [att_union G X Y hd, sum_add_distrib]
  rw [swap_att G X Y]
  ring

private theorem twice_zero (X : Finset V)
    (hi : ∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) : twice G X = 0 := by
  refine sum_eq_zero fun v hv => ?_
  have e : X.filter (G.Adj v) = ∅ := by
    exact filter_eq_empty_iff.mpr (hi v hv)
  simp [att, e]

private theorem twice_bound (X : Finset V) : twice G X ≤ (X.card : ℝ) ^ 2 := by
  simpa [twice, nsmul_eq_mul, sq] using
    sum_le_card_nsmul X (att G X) (X.card : ℝ) (fun v _ => att_le G X v)

private def costly (n : ℕ) : Prop :=
  ∀ T : Finset V, T.card = n / 2 → (n : ℝ)^2 / 25 < twice G T

private theorem complete_row (n : ℕ) (bad : costly G n) (B D J : Finset V)
    (dis : Disjoint B D) (sizeD : n / 2 ≤ B.card + D.card)
    (sub : J ⊆ D) (ind : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v)
    (small : B.card + J.card ≤ n / 2)
    (k t : ℝ) (eqk : k = (n : ℝ) / 2 - B.card)
    (ht : 0 ≤ t) (cap : ∀ v ∈ D, 2 * att G B v ≤ B.card + t) :
    (n : ℝ)^2 / 25 < twice G B + 2 * (∑ v ∈ J, att G B v) +
      (k - J.card) * (B.card + t + k + J.card) := by
  have h : n / 2 - (B.card + J.card) ≤ (D \ J).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨F,subF,fc⟩ := exists_subset_card_eq h
  have dBJ : Disjoint B J := dis.mono_right sub
  have dBF : Disjoint (B ∪ J) F := by
    refine disjoint_left.mpr fun v hv hf => ?_
    obtain ⟨hd,hj⟩ := mem_sdiff.mp (subF hf)
    exact (mem_union.mp hv).elim (fun hb => disjoint_left.mp dis hb hd) hj
  have sizeF : (B ∪ J ∪ F).card = n / 2 := by
    rw [card_union_of_disjoint dBF, card_union_of_disjoint dBJ, fc]
    omega
  have Fbound : (F.card : ℝ) ≤ k - J.card := by
    have hi : 2 * (F.card + B.card + J.card) ≤ n := by omega
    have hr : (2 : ℝ) * (F.card + (B.card : ℝ) + J.card) ≤ n := by exact_mod_cast hi
    linarith only [eqk,hr]
  have bound : 2 * (∑ v ∈ F, att G (B ∪ J) v) ≤
      (F.card : ℝ) * ((B.card : ℝ) + t + 2 * J.card) := by
    rw [mul_sum]
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul F _ _ (fun v hv => ?_)
    rw [att_union G B J dBJ]
    linarith only [att_le G J v, cap v (mem_sdiff.mp (subF hv)).1]
  have H := bad _ sizeF
  rw [twice_add G _ _ dBF, twice_add G _ _ dBJ, twice_zero G J ind] at H
  have step : (F.card : ℝ)^2 + (F.card : ℝ) * ((B.card : ℝ) + t + 2 * J.card) ≤
      (k - J.card) * (B.card + t + k + J.card) := by
    have h0 : 0 ≤ k - J.card := (Nat.cast_nonneg _).trans Fbound
    calc
      _ ≤ (k - J.card)^2 + (k - J.card) * ((B.card : ℝ) + t + 2 * J.card) := by gcongr
      _ = _ := by ring
  linarith only [H,step,bound,twice_bound G F]

private theorem large_row (n : ℕ) (bad : costly G n) (B J : Finset V)
    (dis : Disjoint B J) (sizeB : B.card ≤ n / 2) (sizeJ : n / 2 ≤ B.card + J.card)
    (ind : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v)
    (cap : ∀ v ∈ J, 2 * att G B v ≤ B.card) :
    (n : ℝ)^2 / 25 < twice G B + ((n : ℝ) / 2 - B.card) * B.card := by
  obtain ⟨F,sF,cF⟩ := exists_subset_card_eq
    (show n / 2 - B.card ≤ J.card by omega)
  have d : Disjoint B F := dis.mono_right sF
  have low := bad (B ∪ F) (by rw [card_union_of_disjoint d, cF]; omega)
  have indF : ∀ u ∈ F, ∀ v ∈ F, ¬G.Adj u v :=
    fun u hu v hv => ind u (sF hu) v (sF hv)
  rw [twice_add G B F d, twice_zero G F indF, add_zero, mul_sum] at low
  have bound := sum_le_card_nsmul F (fun v => 2 * att G B v) (B.card : ℝ)
    (fun v hv => cap v (sF hv))
  rw [nsmul_eq_mul] at bound
  have hc : (F.card : ℝ) ≤ (n : ℝ)/2 - B.card := by
    have h : (2 : ℝ) * ((F.card : ℝ) + B.card) ≤ n := by
      exact_mod_cast (show 2 * (F.card + B.card) ≤ n by omega)
    linarith
  exact low.trans_le (add_le_add_right
    (bound.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))) _)

private theorem linear_row (n : ℕ) (bad : costly G n) (B D J : Finset V)
    (dis : Disjoint B D) (sizeD : n / 2 ≤ B.card + D.card)
    (sub : J ⊆ D) (ind : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v)
    (small : B.card + J.card ≤ n / 2)
    (k l t c : ℝ) (eqk : k = (n : ℝ) / 2 - B.card) (hkl : k ≤ l)
    (ht : 0 ≤ t) (cap : ∀ v ∈ D, 2 * att G B v ≤ B.card + t) :
    (n : ℝ)^2 / 25 - twice G B - k * (B.card + t + 2*l - 2*c) - c^2 <
      ∑ v ∈ J, (2 * att G B v - (B.card + t + 2*l - 2*c)) := by
  have h := complete_row G n bad B D J dis sizeD sub ind small k t eqk ht cap
  have hk : 0 ≤ k - J.card := by
    have hu : (2 : ℝ) * ((B.card : ℝ) + J.card) ≤ n := by
      exact_mod_cast (show 2 * (B.card + J.card) ≤ n by omega)
    linarith only [hu,eqk]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [h, sq_nonneg (k - J.card - c), mul_nonneg (sub_nonneg.mpr hkl) hk]

private theorem chord (b p l t c : ℝ) (hl : 0 ≤ l)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (cap : 2 * p ≤ b + t) :
    p * (2*p - (b+t+2*l-2*c)) ≤ b * max (l-p) 0 + 2*c*p - b*l := by
  rcases le_total p l with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg hp (sub_nonneg.mpr h), mul_nonneg hp ht]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr cap),mul_nonneg hl ht]

private theorem short_rows (n : ℕ) (bad : costly G n) (B D : Finset V)
    (bn : B.Nonempty) (dis : Disjoint B D) (sizeD : n / 2 ≤ B.card + D.card)
    (ind : ∀ x ∈ B, ∀ u ∈ D.filter (G.Adj x), ∀ v ∈ D.filter (G.Adj x), ¬G.Adj u v)
    (small : ∀ x ∈ B, B.card + (D.filter (G.Adj x)).card ≤ n / 2)
    (k l t c : ℝ) (eqk : k = (n : ℝ) / 2 - B.card) (hkl : k ≤ l)
    (hkd : 2*k ≤ D.card) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (cap : ∀ v ∈ D, 2 * att G B v ≤ B.card + t) :
    (B.card : ℝ) * ((n : ℝ)^2 / 25 - twice G B - k * (B.card + t) - c^2) +
        2*c*((B.card : ℝ)*k - ∑ v ∈ D, att G B v) <
      (B.card : ℝ) * ∑ v ∈ D, max (l - att G B v) 0 := by
  let f := fun v => 2 * att G B v - (B.card + t + 2*l - 2*c)
  have h := sum_lt_sum_of_nonempty bn (fun x hx =>
    linear_row G n bad B D (D.filter (G.Adj x)) dis sizeD (filter_subset _ _)
      (ind x hx) (small x hx) k l t c eqk hkl ht cap)
  rw [sum_const,nsmul_eq_mul,rows G B D f] at h
  have H := sum_le_sum (s := D) (fun v hv => chord B.card (att G B v) l t c
    hl (by unfold att; positivity) ht (cap v hv))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at H
  have H' := h.trans_le H
  have extra := mul_nonneg (mul_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card) hl)
    (sub_nonneg.mpr hkd)
  linarith only [H',extra]

private theorem grow [Fintype V] (n : ℕ) (bad : costly G n) (A : Finset V)
    (an : A.card ≤ n / 2) (hi : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
    (l : ℝ) (el : l = (n : ℝ)/2 - A.card) (hl : 0 ≤ l) (small : 8*l ≤ n) :
    ∃ B : Finset V, A ⊆ B ∧ B.card < n / 2 ∧
      twice G B ≤ 2 * l * ((B.card : ℝ) - A.card) ∧
      ∀ v ∉ B, l ≤ att G B v := by
  let ok := fun B : Finset V => A ⊆ B ∧ B.card ≤ n / 2 ∧
    twice G B ≤ 2*l*((B.card : ℝ) - A.card)
  let all := univ.powerset.filter ok
  have mem (X : Finset V) : X ∈ all ↔ ok X := by
    simp [all]
  have ha : A ∈ all := (mem A).mpr ⟨Subset.rfl, an, by simp [twice_zero G A hi]⟩
  obtain ⟨B,hB,largest⟩ := exists_max_image all Finset.card ⟨A,ha⟩
  obtain ⟨ab,bn,bp⟩ := (mem B).mp hB
  have b : B.card < n / 2 := by
    refine lt_of_le_of_ne bn fun eq => ?_
    have hc : 2 * (B.card : ℝ) ≤ n := by
      exact_mod_cast (show 2 * B.card ≤ n by omega)
    have sq : (8*l)^2 ≤ (n : ℝ)^2 := by gcongr
    linarith only [bad B eq,bp,sq,sq_nonneg l,
      mul_le_mul_of_nonneg_left hc hl,congrArg (fun z : ℝ => l*z) el]
  refine ⟨B,ab,b,bp,fun v hv => ?_⟩
  by_contra! h
  have d : Disjoint B {v} := disjoint_singleton_right.mpr hv
  have hc : (B ∪ {v}).card = B.card + 1 := by rw [card_union_of_disjoint d, card_singleton]
  have inc : B ∪ {v} ∈ all := by
    refine (mem _).mpr ⟨ab.trans subset_union_left, by omega, ?_⟩
    have z : twice G {v} = 0 :=
      twice_zero G {v} (by simp)
    rw [twice_add G _ _ d, z, sum_singleton, hc, Nat.cast_add, Nat.cast_one]
    linarith only [bp,h]
  have := largest _ inc
  omega

private theorem cheap_outside [Fintype V] (A B : Finset V)
    (maxA : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) → I.card ≤ A.card)
    (edge : ∀ u v, G.Adj u v → att G B u + att G B v ≤ B.card) :
    ∃ D : Finset V, Disjoint B D ∧ Fintype.card V ≤ A.card + B.card + D.card ∧
      ∀ v ∈ D, 2 * att G B v ≤ B.card := by
  let outside := (univ : Finset V) \ B
  let high := fun v => (B.card : ℝ) < 2 * att G B v
  let H := outside.filter high
  have hi : ∀ u ∈ H, ∀ v ∈ H, ¬G.Adj u v := by
    intro u hu v hv hadj
    have x := (mem_filter.mp hu).2
    have y := (mem_filter.mp hv).2
    unfold high at x y
    linarith only [x,y,edge u v hadj]
  refine ⟨outside.filter (fun v => ¬high v), ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun v hv h => (mem_sdiff.mp (mem_filter.mp h).1).2 hv
  · have hc := card_filter_add_card_filter_not (s := outside) high
    have h : outside.card = Fintype.card V - B.card := by
      rw [show outside = univ \ B from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    have ch := maxA H hi
    unfold H at ch
    omega
  · exact fun v hv => le_of_not_gt (mem_filter.mp hv).2

private theorem grow_bound [Fintype V] (n : ℕ) (hn : n = Fintype.card V)
    (bad : costly G n) (A B : Finset V) (ab : A ⊆ B) (bn : B.card < n / 2)
    (an : A.Nonempty)
    (maxA : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) → I.card ≤ A.card)
    (edge : ∀ u v, G.Adj u v → att G B u + att G B v ≤ B.card)
    (ind : ∀ x u, G.Adj x u → ∀ v, G.Adj x v → ¬G.Adj u v)
    (l : ℝ) (el : l = (n : ℝ)/2 - A.card) (low : ∀ v ∉ B, l ≤ att G B v) :
    (n : ℝ)^2 / 25 < twice G B + ((n : ℝ)/2 - B.card)*B.card := by
  obtain ⟨D,dis,sizeD,cap⟩ := cheap_outside G A B maxA edge
  rw [← hn] at sizeD
  have row : ∀ x ∈ B, ∀ u ∈ D.filter (G.Adj x), ∀ v ∈ D.filter (G.Adj x), ¬G.Adj u v :=
    fun x _ u hu v hv => ind x u (mem_filter.mp hu).2 v (mem_filter.mp hv).2
  by_cases short : ∀ x ∈ B, B.card + (D.filter (G.Adj x)).card ≤ n / 2
  · let k := (n : ℝ)/2 - B.card
    have a := card_le_card ab
    have al : (A.card : ℝ) ≤ B.card := by exact_mod_cast a
    have bb : (2 : ℝ)*B.card ≤ n := by exact_mod_cast (show 2*B.card ≤ n by omega)
    have dd : (n : ℝ) ≤ (A.card : ℝ) + B.card + D.card := by exact_mod_cast sizeD
    have ne := an.mono ab
    have h := short_rows G n bad B D ne dis (by omega) row short k l 0 0 rfl
      (by unfold k; linarith only [el,al]) (by unfold k; linarith only [al,dd])
      (by linarith only [el,al,bb]) le_rfl (by simpa using cap)
    have z : ∑ v ∈ D, max (l - att G B v) 0 = 0 := by
      refine sum_eq_zero fun v hv => max_eq_right (sub_nonpos.mpr (low v ?_))
      exact fun h => disjoint_left.mp dis h hv
    rw [z] at h
    have pos : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr ne
    by_contra! he
    have : 0 ≤ (B.card : ℝ) * ((n : ℝ)^2 / 25 - twice G B - k*B.card) :=
      mul_nonneg pos.le (by unfold k; linarith only [he])
    linarith only [h,this]
  push Not at short
  obtain ⟨x,hx,h⟩ := short
  exact large_row G n bad B _ (dis.mono_right (filter_subset (G.Adj x) D)) bn.le h.le
    (row x hx) (fun v hv => cap v (mem_filter.mp hv).1)

private theorem increase_limit (n a b l g x : ℝ)
    (hn : 0 < n) (hab : a ≤ b) (hl : l = n/2 - a)
    (hg : g = 2*n - 5*a) (small : 20*g ≤ n)
    (h : n^2 / 25 < x + (n/2 - b)*b) (bound : x ≤ 2*l*(b-a)) :
    b - a ≤ 2*g := by
  have id : 2*l*(b-a) + (n/2-b)*b = n^2/25 + 3*n*g/50 - g^2/25 +
      (-n/10 + 4*g/5)*(b-a) - (b-a)^2 := by
    rw [hl,hg]
    ring
  have m := mul_nonneg (by linarith only [small] : 0 ≤ n/10 - 4*g/5 - 3*n/50)
    (sub_nonneg.mpr hab)
  have g0 : 0 ≤ g := by
    have pos : 0 ≤ n * (b-a) := mul_nonneg hn.le (sub_nonneg.mpr hab)
    by_contra! neg
    linarith only [id,h,bound,m,pos,mul_neg_of_pos_of_neg hn neg,sq_nonneg g,sq_nonneg (b-a)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [id,h,bound,m,mul_nonneg hn.le g0,sq_nonneg g,sq_nonneg (b-a)]

private theorem shortfall (A B D : Finset V) (ab : A ⊆ B)
    (ad : Disjoint A D) (l : ℝ) (hl : 0 ≤ l) (low : ∀ v ∉ B, l ≤ att G B v) :
    (∑ v ∈ D, max (l - att G A v) 0) ≤
      ((D.card : ℝ) + l) * ((B.card : ℝ) - A.card) := by
  let X := B \ A
  have xc : (X.card : ℝ) = (B.card : ℝ) - A.card := by
    unfold X
    rw [card_sdiff_of_subset ab,Nat.cast_sub (card_le_card ab)]
  have es : ∀ v ∈ D, max (l - att G A v) 0 ≤
      (X.card : ℝ) + (if v ∈ X then l else 0) := by
    intro v hv
    by_cases h : v ∈ B
    · have hx : v ∈ X := mem_sdiff.mpr ⟨h,fun ha => disjoint_left.mp ad ha hv⟩
      rw [if_pos hx]
      have hp : 0 ≤ att G A v := by unfold att; positivity
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) X.card]) (by positivity)
    · have hx : v ∉ X := fun he => h (mem_sdiff.mp he).1
      rw [if_neg hx, add_zero]
      have e : att G B v = att G X v + att G A v := by
        rw [← att_union G X A sdiff_disjoint, sdiff_union_of_subset ab]
      exact max_le (by linarith only [low v h,e,att_le G X v]) (Nat.cast_nonneg _)
  have h := sum_le_sum es
  rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  have sub : (D.filter (fun v => v ∈ X)) ⊆ X := fun v hv => (mem_filter.mp hv).2
  have hc : ((D.filter (fun v => v ∈ X)).card : ℝ) ≤ X.card := by
    exact_mod_cast card_le_card sub
  rw [← xc]
  linarith only [h,mul_le_mul_of_nonneg_right hc hl]

private theorem reserve_saving (A D : Finset V)
    (n l : ℝ) (hn : 0 ≤ n) (dl : (D.card : ℝ) = 2*l) (dn : (D.card : ℝ) ≤ n)
    (w : V → ℝ) (hw : ∀ v, w v = A.card - 2 * att G A v)
    (low : ∀ v ∈ D, -n / 10^130 ≤ w v)
    (core : n ≤ 10^30 * ((D.filter (fun v => n ≤ 10^30 * w v)).card : ℝ)) :
    2*n*(n/10^65) ≤ (A.card : ℝ)*l - ∑ v ∈ D, att G A v := by
  let E := D.filter (fun v => n ≤ 10^30 * w v)
  have h : (E.card : ℝ) * (n / 10^30) ≤ ∑ v ∈ D, (w v + n/10^130) := by
    calc
      _ = ∑ _ ∈ E, (n / 10^30) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ E, (w v + n/10^130) := by
        refine sum_le_sum fun v hv => ?_
        linarith only [hn, (mem_filter.mp hv).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun v hv _ => by linarith only [low v hv])
  rw [sum_add_distrib, sum_const,nsmul_eq_mul] at h
  simp_rw [hw] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  change n ≤ 10^30 * (E.card : ℝ) at core
  linarith only [h, mul_le_mul_of_nonneg_right core hn, mul_le_mul_of_nonneg_right dn hn,
    congrArg (fun z : ℝ => z * A.card) dl,sq_nonneg n]

private theorem close_short (n a b d l g S U : ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (han : a ≤ n) (hd : d ≤ n)
    (el : l = n/2 - a) (hl : 0 ≤ l) (eg : g = 2*n - 5*a)
    (hg : 0 ≤ g) (gap : 10^240 * g ≤ n)
    (hba : b - a ≤ 2*g)
    (hs : S ≤ (d + l)*(b - a)) (hd0 : 0 ≤ d)
    (gain : 2*n*(n/10^65) ≤ U)
    (strict : a * (n^2/25 - l*(a + n/10^130) - (n/10^65)^2) + 2*(n/10^65)*U < a*S) :
    False := by
  have sla : a*l - n^2/25 ≤ n*g := by
    have id : a*l - n^2/25 = 3*n*g/50 - g^2/25 := by
      rw [eg,el]
      ring
    linarith only [id,mul_nonneg hn.le hg,sq_nonneg g]
  have sl : l ≤ n := by linarith only [el,ha,hn]
  have sb : S ≤ 4*n*g := by
    linarith only [hs,mul_le_mul_of_nonneg_left hba (add_nonneg hd0 hl),
      mul_le_mul_of_nonneg_right hd hg, mul_le_mul_of_nonneg_right sl hg]
  have h2 : S + l*(a+n/10^130) + (n/10^65)^2 - n^2/25 ≤ 3*(n/10^65)^2 := by
    have q : 5*g ≤ n/10^130 := by linarith only [gap,hn]
    linarith only [sla,sb,mul_le_mul_of_nonneg_left q hn.le,
      mul_le_mul_of_nonneg_right sl hn.le]
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  have h4 := mul_le_mul_of_nonneg_right han (sq_nonneg (n/10^65))
  have h5 := mul_le_mul_of_nonneg_left gain hn.le
  linarith only [strict,h3,h4,h5,show 0 ≤ n^3 by positivity]

private theorem no_half [Fintype V]
    (h : ¬ ∃ T : Set V, 2 * T.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce T).edgeSet.ncard ≤ Fintype.card V ^ 2) :
    costly G (Fintype.card V) := by
  intro T hc
  have big : 2 * (T : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset]; omega
  have lo : Fintype.card V ^ 2 < 50 * (G.induce (↑T : Set V)).edgeSet.ncard :=
    lt_of_not_ge (fun e => h ⟨T,big,e⟩)
  have pr := two_mul_induce G T
  have v : Fintype.card V ^ 2 < 25 * (∑ v ∈ T, (T.filter (G.Adj v)).card) := by omega
  rw [div_lt_iff₀ (by norm_num),mul_comm]
  unfold twice att
  exact_mod_cast v

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro V _ G hf A hi maxA n w ha hg D hs hc low core short
  by_contra h
  have bad : costly G n := no_half G h
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let g := 2*(n : ℝ) - 5*A.card
  let l := (n : ℝ)/2 - A.card
  have g0 : 0 < g := by
    unfold g
    exact sub_pos.mpr (by exact_mod_cast ha)
  have gg : (10 : ℝ)^240*g ≤ n := by
    have ge : ((2*n - 5*A.card : ℕ) : ℝ) = g := by
      rw [Nat.cast_sub ha.le]
      unfold g
      push_cast
      rfl
    rw [← ge]
    exact_mod_cast hg
  have g20 : 20*g ≤ n := by linarith only [gg,hn]
  have an : A.Nonempty := by
    have ap : (0 : ℝ) < A.card := by unfold g at g20; linarith only [g20,hn]
    exact card_pos.mp (by exact_mod_cast ap)
  have l0 : 0 ≤ l := by unfold g at g0; unfold l; linarith only [hn,g0]
  have l8 : 8*l ≤ n := by unfold g at g20; unfold l; linarith only [hn,g20]
  have near : ∀ x u, G.Adj x u → ∀ v, G.Adj x v → ¬G.Adj u v :=
    fun x u hu v hv => nbhd_indep G hf x u (mem_filter.mpr ⟨mem_univ _,hu⟩)
      v (mem_filter.mpr ⟨mem_univ _,hv⟩)
  obtain ⟨B,ab,bn,bp,blo⟩ := grow G n bad A (by omega) hi l rfl l0 l8
  have edge : ∀ u v, G.Adj u v → att G B u + att G B v ≤ B.card := by
    intro u v hu
    have dis : Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact near x u (mem_filter.mp hx).2.symm v (mem_filter.mp hy).2.symm hu
    have e := card_le_card (union_subset
      (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
    rw [card_union_of_disjoint dis] at e
    unfold att
    exact_mod_cast e
  have gb := grow_bound G n rfl bad A B ab bn an maxA edge near l rfl blo
  have ba := increase_limit n A.card B.card l g (twice G B) hn
    (by exact_mod_cast card_le_card ab) rfl rfl g20 gb bp
  have ad : Disjoint A D :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (hs hv)).2 hu
  have sf := shortfall G A B D ab ad l l0 blo
  have dl : (D.card : ℝ) = 2*l := by
    have d : (D.card : ℝ) + 2*A.card = n := by
      exact_mod_cast (show D.card + 2*A.card = n by omega)
    unfold l
    linarith only [d]
  have dn : (D.card : ℝ) ≤ n := by exact_mod_cast (show D.card ≤ n by omega)
  have save := reserve_saving G A D n l hn.le dl dn w (fun _ => rfl) low
    (by exact_mod_cast core)
  have cap : ∀ v ∈ D, 2 * att G A v ≤ (A.card : ℝ) + n/10^130 := by
    intro v hv
    have hv' := low v hv
    change -(n : ℝ) / 10^130 ≤ (A.card : ℝ) - 2*att G A v at hv'
    linarith only [hv']
  have strict := short_rows G n bad A D an ad (by omega)
    (fun x _ u hu v hv => near x u (mem_filter.mp hu).2 v (mem_filter.mp hv).2)
    (fun x hx => by have := short x hx; omega)
    l l ((n : ℝ)/10^130) ((n : ℝ)/10^65) rfl le_rfl dl.ge l0 (by positivity) cap
  rw [twice_zero G A hi,sub_zero] at strict
  exact close_short n A.card B.card D.card l g _ _ hn (Nat.cast_nonneg _)
    (by exact_mod_cast (show A.card ≤ n by omega)) dn rfl l0 rfl g0.le gg ba
    sf (Nat.cast_nonneg _) save strict
