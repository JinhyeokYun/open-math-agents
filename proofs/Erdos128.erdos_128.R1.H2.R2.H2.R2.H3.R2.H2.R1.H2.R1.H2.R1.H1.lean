import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1

/-
# Costs of removing an independent neighbourhood

For every fractional selection of mass above n/2 we can first delete
a portion of a neighbourhood, or delete all of it and then rescale.
Average both alternatives using the same vertex weights. Two applications
of the weighted square inequality give the compressed second test.

The final rounding uses the ancestor fractional_sparse_half_half.
-/

open Finset
namespace HalfVariance

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def row (w : V → ℚ) (i : V) : ℚ := ∑ j, if G.Adj i j then w j else 0
def pin (w : V → ℚ) (i j : V) : ℚ := if G.Adj i j then w j else 0
def vol (w : V → ℚ) : ℚ := ∑ i, w i * row G w i
def loadAt (w : V → ℚ) (x : V) : ℚ := ∑ i, pin G w x i * row G w i

lemma row_pair (f g : V → ℚ) :
    ∑ i, f i * row G g i = ∑ i, g i * row G f i := by
  simp only [row, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · simp [e, e.symm, mul_comm]
  · have q : ¬ G.Adj j i := fun r => e r.symm
    simp [e,q]

lemma row_combo (w u : V → ℚ) (t k : ℚ) (i : V) :
    row G (fun j => t * (w j - k * u j)) i =
      t * (row G w i - k * row G u i) := by
  unfold row
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j <;> simp [e]

lemma pins_free (h : G.CliqueFree 3) (w : V → ℚ) (x : V) :
    vol G (pin G w x) = 0 := by
  unfold vol
  apply sum_eq_zero
  intro i _
  unfold row
  rw [Finset.mul_sum]
  apply sum_eq_zero
  intro j _
  by_cases a : G.Adj x i
  · by_cases b : G.Adj x j
    · have no : ¬ G.Adj i j := fun e =>
        OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three h a e b
      simp [no]
    · simp [pin,b]
  · simp [pin,a]

lemma vol_remove (h : G.CliqueFree 3) (w : V → ℚ) (x : V) (t k : ℚ) :
    vol G (fun j => t * (w j - k * pin G w x j)) =
      t^2 * (vol G w - 2*k*loadAt G w x) := by
  let u := pin G w x
  calc
    _ = t^2 * (vol G w - k * (∑ i, w i * row G u i)
                - k * (∑ i, u i * row G w i) + k^2 * vol G u) := by
      unfold vol
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [row_combo]
      dsimp [u]
      ring
    _ = _ := by
      rw [row_pair G w u]
      have hz : vol G u = 0 := pins_free G h w x
      rw [hz]
      change t^2 * (vol G w - k * loadAt G w x - k * loadAt G w x + k^2 * 0) = _
      ring

lemma sum_load (w : V → ℚ) :
    ∑ i, w i * loadAt G w i = ∑ i, w i * (row G w i)^2 := by
  unfold loadAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sq, ← mul_assoc, row, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · simp only [pin, e,e.symm, if_true]; ring
  · have q : ¬ G.Adj j i := fun r => e r.symm
    simp [pin, e,q]

lemma strict_vol (hno : ∀ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce W).edgeSet.ncard)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hs : (Fintype.card V : ℚ)/2 ≤ ∑ i, w i) :
    (Fintype.card V : ℚ)^2 < 25 * vol G w := by
  classical
  by_contra! bad
  have hc : 25 * (∑ u, ∑ v, if G.Adj u v then w u * w v else 0) ≤
      (Fintype.card V : ℚ)^2 := by
    simpa only [vol, row, Finset.mul_sum, mul_ite, mul_zero] using bad
  obtain ⟨W, hw', he⟩ :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half_half G w hw hs hc
  exact (not_lt_of_ge he) (hno W hw')

end HalfVariance


open Finset
namespace HalfVariance
variable {V : Type} [Fintype V]

lemma weighted_sq (w x : V → ℚ) (hw : ∀ i, 0 ≤ w i)
    (c z : ℚ) (hc : c = ∑ i, w i) (hz : z = ∑ i, w i * x i)
    (hp : 0 < c) : z^2 ≤ c * ∑ i, w i * (x i)^2 := by
  have hn : 0 ≤ c^2 * (∑ i, w i * x i ^ 2) - 2*c*z * (∑ i, w i * x i) +
      z^2 * (∑ i, w i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg ?_
    intro i _
    convert mul_nonneg (hw i) (sq_nonneg (c*x i - z)) using 1
    ring
  rw [← hz, ← hc] at hn
  apply le_of_mul_le_mul_left _ hp
  linarith only [hn]

lemma spread (w d : V → ℚ) (hw : ∀ i, 0 ≤ w i)
    (c s m : ℚ) (hc : c = ∑ i, w i) (hm : 2 * m = ∑ i, w i * d i)
    (hp : 0 < c) :
    let Z := ∑ i, w i * max 0 (s - d i)
    4 * m^2 + 4 * (2*m - c*s)*Z + 4*Z^2 ≤ c * ∑ i, w i * d i ^ 2 := by
  dsimp only
  let Z := ∑ i, w i * max 0 (s - d i)
  have hsum : 2*m - c*s + 2*Z = ∑ i, w i * |d i - s| := by
    unfold Z
    rw [hm,hc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total s (d i) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hsq : (∑ i, w i * |d i - s|^2) =
      (∑ i, w i * d i ^ 2) - 2*s*(2*m) + s^2*c := by
    rw [hm,hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sq_abs]; ring
  have key := weighted_sq w (fun i => |d i - s|) hw c (2*m - c*s + 2*Z) hc hsum hp
  rw [hsq] at key
  change 4 * m^2 + 4 * (2*m - c*s)*Z + 4*Z^2 ≤ _
  linarith only [key]

lemma combine_bounds (c n s m Z F T : ℚ) (hc : 0 < c) (hs : 0 < s)
    (hm : s * (50*F + 4*n*Z + 4*T) < (50*m-n^2)*(2*m+Z))
    (hd : 4*m^2 + 4*(2*m-c*s)*Z+4*Z^2 ≤ c*F) (ht : Z^2 ≤ c*T) :
    s*(200*m^2+200*(2*m-c*s)*Z+204*Z^2+4*n*c*Z) <
      c*(50*m-n^2)*(2*m+Z) := by
  linarith only [mul_lt_mul_of_pos_left hm hc,
    mul_le_mul_of_nonneg_left hd hs.le, mul_le_mul_of_nonneg_left ht hs.le]

lemma price_high (n s d m H : ℚ) (hd : 0 < d) (hsd : s ≤ d)
    (hq : n^2 < 25 * (1^2 * (2*m - 2*(s/d)*H))) :
    let z := max 0 (s-d)
    s*(50*H+4*n*z+4*z^2)<(50*m-n^2)*(d+z) := by
  dsimp only
  rw [max_eq_left (sub_nonpos.mpr hsd)]
  field_simp at hq
  linarith only [hq]

lemma price_low (n s c d m H : ℚ) (h : s = c-n/2)
    (hn : 0 < n) (hs : 0 < s) (hd : d < s)
    (hq : n^2 < 25 * ((n/2/(c-d))^2 * (2*m - 2*1*H))) :
    let z := max 0 (s-d)
    s*(50*H+4*n*z+4*z^2)<(50*m-n^2)*(d+z) := by
  dsimp only
  rw [max_eq_right (sub_nonneg.mpr hd.le)]
  have hp : 0 < c-d := by linarith
  field_simp at hq
  have key : 50*H+4*n*(s-d)+4*(s-d)^2 < 50*m-n^2 := by
    rw [h]
    linarith only [hq]
  rw [show d+(s-d)=s by ring, mul_comm (50*m-n^2)]
  exact mul_lt_mul_of_pos_left key hs

end HalfVariance


open Finset
namespace HalfVariance
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma trial (hf : G.CliqueFree 3)
    (hno : ∀ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce W).edgeSet.ncard)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (x : V) (t k : ℚ)
    (ht : 0 ≤ t ∧ t ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1)
    (hc : (Fintype.card V : ℚ)/2 ≤ t * ((∑ i, w i) - k * row G w x)) :
    (Fintype.card V : ℚ)^2 < 25 * (t^2 * (vol G w - 2*k*loadAt G w x)) := by
  rw [← vol_remove G hf]
  apply strict_vol G hno
  · intro i
    have h' : 0 ≤ pin G w x i ∧ pin G w x i ≤ w i := by
      unfold pin
      split <;> simp [(hw i).1]
    have h1 : 0 ≤ k * pin G w x i := mul_nonneg hk.1 h'.1
    have h2 : k * pin G w x i ≤ w i :=
      (mul_le_of_le_one_left h'.1 hk.2).trans h'.2
    have h3 := sub_nonneg.mpr h2
    exact ⟨mul_nonneg ht.1 h3,
      (mul_le_of_le_one_left h3 ht.2).trans ((sub_le_self _ h1).trans (hw i).2)⟩
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact hc

lemma delete_price (hf : G.CliqueFree 3)
    (hno : ∀ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce W).edgeSet.ncard)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (n s m : ℚ) (hn : n = Fintype.card V)
    (he : s = (∑ i, w i) - n/2) (hm : 2*m = vol G w) (hs : 0 < s)
    (x : V) :
    let z := max 0 (s - row G w x)
    s*(50*loadAt G w x+4*n*z+4*z^2)<(50*m-n^2)*(row G w x+z) := by
  have : Nonempty V := ⟨x⟩
  subst n
  have hp : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  rcases le_or_gt s (row G w x) with hl|hl
  · have hd := hs.trans_le hl
    apply price_high _ _ _ m _ hd hl
    rw [hm]
    apply trial G hf hno w hw x _ _ (by norm_num)
    · exact ⟨div_nonneg hs.le hd.le,(div_le_one hd).mpr hl⟩
    · rw [div_mul_cancel₀ _ hd.ne']
      linarith
  · apply price_low _ _ _ _ _ _ he hp hs hl
    rw [hm]
    refine trial G hf hno w hw x _ _ ?_ (by norm_num) ?_
    · have hd : (Fintype.card V : ℚ)/2 < (∑ i, w i) - row G w x := by linarith
      have hp' := half_pos hp
      exact ⟨div_nonneg hp'.le (hp'.trans hd).le, (div_le_one (hp'.trans hd)).mpr hd.le⟩
    · rw [one_mul, div_mul_cancel₀ _ (by linarith : (∑ i, w i) - row G w x ≠ 0)]

lemma total_price (w d H z : V → ℚ) (n s m : ℚ) (hw : ∀ i, 0 ≤ w i)
    (hp : 0 < ∑ i, w i)
    (hm : 2*m = ∑ i, w i * d i)
    (hh : (∑ i, w i * H i) = ∑ i, w i * d i ^ 2)
    (hx : ∀ i, s*(50*H i+4*n*z i+4*z i^2)<(50*m-n^2)*(d i+z i)) :
    s*(50*(∑ i, w i * d i^2)+4*n*(∑ i, w i*z i)+4*(∑ i, w i*z i^2)) <
      (50*m-n^2)*(2*m+∑ i, w i*z i) := by
  obtain ⟨x, _, hxw⟩ : ∃ i ∈ (Finset.univ : Finset V), 0 < w i := by
    by_contra! h
    exact hp.not_ge (sum_nonpos h)
  have ht : ∑ i, w i * (s*(50*H i+4*n*z i+4*z i^2)) <
      ∑ i, w i * ((50*m-n^2)*(d i+z i)) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).le (hw i))
      ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hx x) hxw⟩
  rw [← hh,hm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_lhs =>
    arg 2
    ext i
    rw [show s * (50*(w i * H i) + 4*n*(w i*z i) + 4*(w i*z i^2)) =
      w i * (s*(50*H i+4*n*z i+4*z i^2)) by ring]
  conv_rhs =>
    arg 2
    ext i
    rw [show (50*m-n^2)*(w i*d i+w i*z i) = w i*((50*m-n^2)*(d i+z i)) by ring]
  exact ht

end HalfVariance


open Finset HalfVariance

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hf hno w hw
  let n := (Fintype.card V : ℚ)
  let c := ∑ i, w i
  let s := c - n / 2
  let d := row G w
  let m := vol G w / 2
  let z := fun i => max 0 (s - d i)
  let Z := ∑ i, w i * z i
  change 0 < s →
    s * (50 * (∑ i, w i * d i ^ 2) + 4 * n * Z + 4 * (∑ i, w i * z i ^ 2)) <
        (50 * m - n ^ 2) * (2 * m + Z) ∧
    s * (200 * m ^ 2 + 200 * (2 * m - c * s) * Z + 204 * Z ^ 2 + 4 * n * c * Z) <
        c * (50 * m - n ^ 2) * (2 * m + Z)
  intro hs
  have hm : 2*m = vol G w := by unfold m; ring
  have hn : 0 ≤ n := by unfold n; positivity
  have hc : 0 < c := by unfold s at hs; linarith only [hn, hs]
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).1
  have hm1 := total_price w d (loadAt G w) z n s m hw0 hc hm
    (sum_load G w) (delete_price G hf hno w hw n s m rfl rfl hm hs)
  exact ⟨hm1, combine_bounds c n s m Z _ _ hc hs hm1
    (spread w d hw0 c s m rfl hm hc) (weighted_sq w z hw0 c Z rfl rfl hc)⟩
