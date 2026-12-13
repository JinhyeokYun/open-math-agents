import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Retain only subsets which are unions of repeated copies of a fixed shape. The injection and the elementary log estimate adapt our earlier fixed-order energy and capped-word certificates. -/
namespace Noise396
open Finset
open scoped Classical

set_option maxHeartbeats 900000 in
theorem expansion (A I : Finset ℕ) (f : ℕ → ℕ → ℝ) (t : ℝ) :
    (∑ n ∈ A, ∑ m ∈ A, ∏ i ∈ I, (1+t*f n i*f m i)) =
    ∑ S ∈ I.powerset, t^S.card * (∑ n ∈ A, ∏ i ∈ S, f n i)^2 := by
  have each (n m : ℕ) : (∏ i ∈ I, (1+t*f n i*f m i)) =
      ∑ S ∈ I.powerset, t^S.card * (∏ i ∈ S, f n i) * (∏ i ∈ S, f m i) := by
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add]
    simp [prod_mul_distrib]
  simp_rw [each]
  conv_lhs =>
    arg 2
    ext m
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [← mul_sum, ← sum_mul]
  ring

end Noise396

namespace Noise396
/- The injection follows our earlier fixed-order estimate in rough-energy.
   Here every order is allowed, with a free decreasing factor t per block. -/
open Finset
open scoped Classical

theorem embed (X B L H : ℕ) (S : Finset ℕ) (hs : S ⊆ range B)
    (hne : S.Nonempty) (hh : B*L ≤ H) (f : ℕ → ℕ → ℝ) (t : ℝ) (tp : 0 ≤ t) (tu : t ≤ 1) :
    (∑ U ∈ (range L).powerset, t^U.card * (∑ n ∈ range X, ∏ i ∈ U, ∏ a ∈ S, f n (B*i+a))^2) ≤
    ∑ V ∈ (range H).powerset, (∑ n ∈ range X, ∏ b ∈ V, f n b)^2 := by
  let enc := fun p : ℕ × ℕ => B*p.1+p.2
  let blocks := fun U : Finset ℕ => (U ×ˢ S).image enc
  have sep (i j a b : ℕ) (h : i < j) (ha : a ∈ S) : B*i+a < B*j+b := by
    have aux := Nat.mul_le_mul_left B (show i+1 ≤ j from h)
    rw [Nat.mul_succ] at aux
    have := mem_range.mp (hs ha)
    omega
  have one (i j a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
      (e : B*i+a=B*j+b) : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (ne_of_lt (sep i j a b lt ha) e).elim
    · exact eq
    · exact (ne_of_lt (sep j i b a gt hb) e.symm).elim
  have inj (U : Finset ℕ) : Set.InjOn enc ↑(U ×ˢ S) := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
    change B*i+a=B*j+b at eq
    have := one i j a b (mem_product.mp hi).2 (mem_product.mp hj).2 eq
    subst j
    exact Prod.ext rfl (Nat.add_left_cancel eq)
  have recov (U : Finset ℕ) (i : ℕ) (a : ℕ) (ha : a ∈ S) :
      B*i+a ∈ blocks U ↔ i ∈ U := by
    constructor
    · intro h
      obtain ⟨⟨j,b⟩,hjb,eq⟩ := mem_image.mp h
      obtain ⟨hj,hb⟩ := mem_product.mp hjb
      exact (one j i b a hb ha eq) ▸ (show j ∈ U from hj)
    · intro h
      exact mem_image.mpr ⟨(i,a),mem_product.mpr ⟨h,ha⟩,rfl⟩
  let A := (range L).powerset
  have back : Set.InjOn blocks ↑A := by
    intro U _ V _ h
    obtain ⟨a,ha⟩ := hne
    ext i
    rw [← recov U i a ha, ← recov V i a ha, h]
  have incl : A.image blocks ⊆ (range H).powerset := by
    intro V hV
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hV
    have hu := mem_powerset.mp hU
    apply mem_powerset.mpr
    · intro y hy
      obtain ⟨⟨i,a⟩,hia,rfl⟩ := mem_image.mp hy
      obtain ⟨hi,ha⟩ := mem_product.mp hia
      apply mem_range.mpr
      change B*i+a < H
      exact lt_of_lt_of_le (by simpa using sep i L a 0 (mem_range.mp (hu hi)) ha) hh
  let g := fun V : Finset ℕ => (∑ n ∈ range X, ∏ b ∈ V, f n b)^2
  refine le_trans (b := ∑ V ∈ A.image blocks, g V) ?_ ?_
  · rw [sum_image back]
    refine sum_le_sum fun U _ => ?_
    apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ tp tu))
    apply le_of_eq
    dsimp [g,blocks]
    congr 1
    refine sum_congr rfl (fun n _ => ?_)
    rw [prod_image (inj U),prod_product]
  · exact sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)

end Noise396

namespace Noise396
open Finset
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem log_lower {t y : ℝ} (ht : t ≤ 1/2) (hy : |y| ≤ t) :
    y - 2*t^2 ≤ Real.log (1+y) := by
  have large : 1/2 ≤ 1+y := by linarith [(abs_le.mp hy).1]
  have pp : 0 < 1+y := by linarith
  have le : y^2 ≤ t^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos pp)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ pp]
  nlinarith only [le,mul_le_mul_of_nonneg_right large (sq_nonneg t)]

theorem slide_left (g : ℕ → ℝ) (bound : ∀ n, |g n| ≤ 1) (X h : ℕ) :
    (∑ n ∈ range X, g n) ≤ (∑ n ∈ range X, g (n+h)) + 2*h := by
  have start : ∑ n ∈ range h, g n ≤ (h:ℝ) := by
    simpa using sum_le_sum (s := range h) (fun n _ => (abs_le.mp (bound n)).2)
  have last : -(h:ℝ) ≤ ∑ n ∈ range h, g (X+n) := by
    simpa using sum_le_sum (s := range h) (fun n _ => (abs_le.mp (bound (X+n))).1)
  have eq := sum_range_add g X h
  rw [Nat.add_comm X, sum_range_add] at eq
  simp_rw [Nat.add_comm h] at eq
  linarith

set_option maxHeartbeats 1300000 in
theorem single (L H : ℕ) (g : ℕ → ℝ) (s t : ℝ)
    (sp : 0 < s) (tp : 0 < t) (half : t ≤ 1/2)
    (gb : ∀ i, |g i| ≤ 1) :
    ∑ i ∈ range L, t*g i ≤ 2*(L:ℝ)*t^2 + H*s +
       (∏ i ∈ range L, (1+t*g i))/(1+s)^H - 1 := by
  have bd (i : ℕ) : |t*g i| ≤ t := by
    rw [abs_mul,abs_of_pos tp]
    exact mul_le_of_le_one_right tp.le (gb i)
  have hp (i : ℕ) : 0 < 1+t*g i := by linarith [(abs_le.mp (bd i)).1]
  have pp : 0 < ∏ i ∈ range L, (1+t*g i) := prod_pos fun i _ => hp i
  have lo := sum_le_sum (s := range L) fun i _ => log_lower half (bd i)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      ← Real.log_prod (fun i _ => (hp i).ne')] at lo
  have hv := Real.log_le_sub_one_of_pos
    (show 0 < (∏ i ∈ range L, (1+t*g i))/(1+s)^H by positivity)
  rw [Real.log_div pp.ne' (by positivity), Real.log_pow] at hv
  have hs := Real.log_le_sub_one_of_pos (show 0 < 1+s by positivity)
  linarith only [lo,hv,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg H : (0:ℝ) ≤ H)]

set_option maxHeartbeats 1500000 in
theorem double (L H X : ℕ) (g : ℕ → ℕ → ℝ) (s t : ℝ)
    (sp : 0 < s) (tp : 0 < t) (half : t ≤ 1/2)
    (gb : ∀ n i, |g n i| ≤ 1)
    (hyp : (∑ n ∈ range X, ∑ m ∈ range X, ∏ i ∈ range L,
       (1+t*g n i*g m i)) ≤ (X:ℝ)^2*(1+s)^H) :
    t*(∑ i ∈ range L, (∑ n ∈ range X, g n i)^2) ≤
      (X:ℝ)^2*(2*(L:ℝ)*t^2 + H*s) := by
  have aux (n m : ℕ) :
      (∑ i ∈ range L, t*g n i*g m i) ≤ 2*(L:ℝ)*t^2 + H*s +
       (∏ i ∈ range L, (1+t*g n i*g m i))/(1+s)^H - 1 := by
    simp_rw [mul_assoc t]
    apply single L H (fun i => g n i*g m i) s t sp tp half
    intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gb m i)).trans (gb n i)
  have low := sum_le_sum (s := range X) fun n _ =>
    sum_le_sum (s := range X) fun m _ => aux n m
  have collect : (∑ n ∈ range X, ∑ m ∈ range X, ∑ i ∈ range L, t*g n i*g m i) =
      t*(∑ i ∈ range L, (∑ n ∈ range X, g n i)^2) := by
    conv_lhs =>
      arg 2
      ext n
      rw [sum_comm]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
    ring
  rw [collect] at low
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_div] at low
  have upper := (div_le_iff₀ (show 0 < (1+s)^H by positivity)).mpr hyp
  linarith only [low, upper]

end Noise396

namespace Noise396
open Finset
open scoped Classical

set_option maxHeartbeats 2600000 in
theorem concentrate : ∀ W : ℕ, 0 < W → ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧
    ∀ X H : ℕ, 0 < X → W ≤ H → 4*(H:ℝ) ≤ ε*X →
    ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
      (∑ n ∈ range X, ∑ m ∈ range X, ∏ i ∈ range H, (1+f (n+i)*f (m+i))) ≤
        (X:ℝ)^2*(1+s)^H →
    ∀ S ⊆ range W, S.Nonempty →
      |∑ n ∈ range X, ∏ i ∈ S, f (n+i)| ≤ ε*X := by
  intro W wp ε ep
  let t := min (1/2:ℝ) (ε^2/16)
  have tp : 0 < t := by unfold t; positivity
  have th : t ≤ 1/2 := min_le_left _ _
  have te : 16*t ≤ ε^2 := by linarith only [show t ≤ ε^2/16 from min_le_right _ _]
  let s := t^2/(W:ℝ)
  have sp : 0 < s := by unfold s; positivity
  refine ⟨s,sp,?_⟩
  intro X H xp wh size f fb hyp S hs ne
  let L := H/W
  have lp : 0 < L := Nat.div_pos wh wp
  have fit : W*L ≤ H := Nat.mul_div_le H W
  have big : H ≤ W*(2*L) := by
    have step := Nat.div_add_mod H W
    have rem := Nat.mod_lt H wp
    change H ≤ W*(2*(H/W))
    have extra := Nat.mul_le_mul_left W (show 1 ≤ H/W from lp)
    rw [Nat.mul_one] at extra
    rw [two_mul, Nat.mul_add]
    omega
  have sh : (H:ℝ)*s ≤ 2*(L:ℝ)*t^2 := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have whl : (H:ℝ) ≤ W*(2*(L:ℝ)) := by exact_mod_cast big
    linarith only [mul_le_mul_of_nonneg_right whl (sq_nonneg t)]
  let F (n a : ℕ) := f (n+a)
  let g (n : ℕ) := ∏ a ∈ S, f (n+a)
  let b (n i : ℕ) := g (n+W*i)
  have gb (n : ℕ) : |g n| ≤ 1 := by
    unfold g
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => fb _)
  have bd : (∑ n ∈ range X, ∑ m ∈ range X, ∏ i ∈ range L, (1+t*b n i*b m i)) ≤
      (X:ℝ)^2*(1+s)^H := by
    rw [expansion]
    have h0 := expansion (range X) (range H) F 1
    simp only [one_mul,one_pow] at h0
    change (∑ n ∈ range X, ∑ m ∈ range X, ∏ i ∈ range H, (1+F n i*F m i)) ≤ _ at hyp
    rw [h0] at hyp
    have pick := embed X W L H S hs ne fit F t tp.le (by linarith)
    simpa only [b,g,F,Nat.add_assoc] using pick.trans hyp
  have bnd := double L H X b s t sp tp th (fun n i => gb _) bd
  by_contra! fail
  have fl : ε*X < |∑ n ∈ range X, g n| := fail
  have pos : (0:ℝ) < X := by exact_mod_cast xp
  have little (i : ℕ) (hi : i ∈ range L) :
      (ε*X/2)^2 < (∑ n ∈ range X, b n i)^2 := by
    have sub : ((W*i:ℕ):ℝ) ≤ H :=
      by exact_mod_cast (Nat.mul_le_mul_left W (mem_range.mp hi).le).trans fit
    have a := slide_left g gb X (W*i)
    have c := slide_left (fun n => -g n) (by simpa using gb) X (W*i)
    simp only [sum_neg_distrib] at c
    have m : ε*X/2 < |∑ n ∈ range X, g (n+W*i)| := by
      rw [lt_abs] at fl ⊢
      rcases fl with h|h
      · left; linarith only [h,a,size,sub]
      · right; linarith only [h,c,size,sub]
    change _ < (∑ n ∈ range X, g (n+W*i))^2
    rw [← sq_abs (∑ n ∈ range X, g (n+W*i))]
    exact pow_lt_pow_left₀ m (by positivity) (by decide)
  have total := sum_lt_sum_of_nonempty (show (range L).Nonempty from ⟨0,mem_range.mpr lp⟩) little
  rw [sum_const,card_range,nsmul_eq_mul] at total
  have exactup : (X:ℝ)^2*(2*(L:ℝ)*t^2 + H*s) ≤ t*((L:ℝ)*(ε*X/2)^2) := by
    have lo := mul_le_mul_of_nonneg_left te (show (0:ℝ) ≤ t*L*X^2 by positivity)
    linarith only [lo, mul_le_mul_of_nonneg_left sh (sq_nonneg (X:ℝ))]
  exact (not_lt_of_ge (bnd.trans exactup)) (mul_lt_mul_of_pos_left total tp)

end Noise396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := Noise396.concentrate
