import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- A Bernoulli product test has mean one. Charge the scalar word-count excess separately at its linear cost, and slide each of the disjoint blocks back to the original interval. -/
namespace Word396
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

set_option maxHeartbeats 1200000 in
theorem product_bound {r : ℕ} (y : Fin r → ℝ) (t : ℝ)
    (half : t ≤ 1/2) (hy : ∀ i, |y i| ≤ t) :
    (∑ i, y i) ≤ 3*(r:ℝ)*t^2 + (∏ i, (1+y i))/(1+t^2)^r := by
  have hp (i : Fin r) : 0 < 1+y i := by linarith [(abs_le.mp (hy i)).1]
  have pp : 0 < ∏ i, (1+y i) := prod_pos fun i _ => hp i
  have lo := sum_le_sum (s := univ) fun i _ => log_lower half (hy i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Real.log_prod (fun i _ => (hp i).ne')] at lo
  have hv := Real.log_le_sub_one_of_pos
    (show 0 < (∏ i, (1+y i))/(1+t^2)^r by positivity)
  rw [Real.log_div pp.ne' (by positivity), Real.log_pow] at hv
  have hs := Real.log_le_sub_one_of_pos (show 0 < 1+t^2 by positivity)
  linarith only [lo,hv,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

/- The exponential reference factor is paid only on the capped part
of an empirical cell. The rest is charged at the trivial linear bound. -/
set_option maxHeartbeats 1200000 in
theorem cell {r : ℕ} (y : Fin r → ℝ) (t N W : ℝ)
    (tp : 0 < t) (half : t ≤ 1/2) (hy : ∀ i, |y i| ≤ t)
    (np : 0 ≤ N) (wp : 0 ≤ W) :
    N * (∑ i, y i) ≤
      3*(r:ℝ)*t^2*N + W*(∏ i, (1+y i)) +
      t*r*max (N - (1+t^2)^r*W) 0 := by
  let A := (1+t^2)^r*W
  let M := min N A
  have mp : 0 ≤ M := by unfold M A; positivity
  have mn : M ≤ N := min_le_left _ _
  have ma : M ≤ A := min_le_right _ _
  have hm : M + max (N-A) 0 = N := by unfold M; grind
  have pp : 0 ≤ ∏ i, (1+y i) := by
    refine prod_nonneg fun i _ => ?_
    linarith [(abs_le.mp (hy i)).1]
  have trivial : ∑ i, y i ≤ t*r := by
    have h := sum_le_sum (s := univ) fun i _ => (abs_le.mp (hy i)).2
    simpa [mul_comm] using h
  have part := mul_le_mul_of_nonneg_left (product_bound y t half hy) mp
  have comp : M*((∏ i, (1+y i))/(1+t^2)^r) ≤ W * ∏ i, (1+y i) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right ma pp).trans
    unfold A
    exact le_of_eq (by ring)
  change _ ≤ _ + t*r*max (N-A) 0
  have c := mul_le_mul_of_nonneg_right trivial (show 0 ≤ max (N-A) 0 by simp)
  have b := mul_le_mul_of_nonneg_left mn (show 0 ≤ 3*(r:ℝ)*t^2 by positivity)
  linarith only [part,comp,c,b,congrArg (fun u => u*(∑ i, y i)) hm]

end Word396

namespace Word396
open Finset
open scoped Classical

theorem bernoulli (B r : ℕ) (d a : ℝ) (S : Finset ℕ) (sub : S ⊆ range B) (ne : S.Nonempty) :
    (∑ w : Fin r → Fin B → Bool,
      (∏ i, ∏ j, if w i j then d else 1-d) *
      ∏ i, (1 + a * ∏ j : Fin B, if j.val ∈ S then ((if w i j then (1:ℝ) else 0)-d) else 1)) = 1 := by
  let P (b : Bool) := if b then d else 1-d
  let L (j : Fin B) (b : Bool) := if j.val ∈ S then ((if b then (1:ℝ) else 0)-d) else 1
  have unit : (∑ v : Fin B → Bool, ∏ j, P (v j)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin B => Bool) (fun _ b => P b)]
    apply prod_eq_one
    intro j _
    simp [P]
  have centered :
      (∑ v : Fin B → Bool, (∏ j, P (v j)) * ∏ j, L j (v j)) = 0 := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin B => Bool) (fun j b => P b * L j b)]
    obtain ⟨s,hs⟩ := ne
    apply prod_eq_zero (mem_univ (⟨s, mem_range.mp (sub hs)⟩ : Fin B))
    simp [P, L, hs]
    ring
  let W (v : Fin B → Bool) := (∏ j, P (v j)) * (1 + a * ∏ j, L j (v j))
  have single : (∑ v : Fin B → Bool, W v) = 1 := by
    calc
      _ = (∑ v : Fin B → Bool, ∏ j, P (v j)) +
          a * ∑ v : Fin B → Bool, (∏ j, P (v j)) * ∏ j, L j (v j) := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        dsimp only [W]
        ring
      _ = 1 := by rw [unit, centered, mul_zero, add_zero]
  calc
    _ = ∑ w : Fin r → Fin B → Bool, ∏ i, W (w i) := by
      apply sum_congr rfl
      intro w _
      dsimp only [W]
      rw [prod_mul_distrib]
    _ = 1 := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin r => Fin B → Bool) (fun _ v => W v)]
      exact prod_eq_one (fun _ _ => single)

end Word396

namespace Word396
open Finset
open scoped Classical

/-- Group by the full word, with no independence assumption on Y. -/
theorem group_words (X B r : ℕ) (Y : ℕ → Bool) (f : (Fin r → Fin B → Bool) → ℝ) :
    (∑ w : Fin r → Fin B → Bool,
      (((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
        w i j = Y (n+B*i.val+j.val)).card:ℝ) * f w) =
    ∑ n ∈ range X, f (fun i j => Y (n+B*i.val+j.val)) := by
  let W (n : ℕ) (i : Fin r) (j : Fin B) := Y (n+B*i.val+j.val)
  have eq (w : Fin r → Fin B → Bool) :
      ((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
        w i j = Y (n+B*i.val+j.val)) =
        (range X).filter fun n => w = W n := by
    ext n
    simp only [mem_filter, W, funext_iff]
  simp_rw [eq, ← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]
  simp [W]

theorem restrict (B : ℕ) (S : Finset ℕ) (sub : S ⊆ range B) (f : ℕ → ℝ) :
    (∏ j : Fin B, if j.val ∈ S then f j.val else 1) =
    ∏ a ∈ S, f a := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j ∈ S then f j else 1),
    ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]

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

set_option maxHeartbeats 1000000 in
theorem slide_bound (X B r : ℕ) (g : ℕ → ℝ) (bound : ∀ n, |g n| ≤ 1)
    (t : ℝ) (tp : 0 < t) (rp : 1 ≤ (r:ℝ)*t^2)
    (size : 2*((B*r:ℕ):ℝ) ≤ t*X)
    (lim : (∑ n ∈ range X, ∑ i : Fin r, t*g (n+B*i.val)) ≤ 5*r*t^2*X) :
    (∑ n ∈ range X, g n) ≤ 6*t*X := by
  have each (i : Fin r) :
      t*((∑ n ∈ range X, g n)-t*X) ≤ ∑ n ∈ range X, t*g (n+B*i.val) := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ tp.le
    have hi : ((B*i.val:ℕ):ℝ) ≤ ((B*r:ℕ):ℝ) :=
      by exact_mod_cast Nat.mul_le_mul_left B i.isLt.le
    linarith only [slide_left g bound X (B*i.val), size, hi]
  have up := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_comm] at lim
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at up
  have pos : 0 < (r:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]
  apply le_of_mul_le_mul_left _ (mul_pos pos tp)
  linarith only [up.trans lim]

end Word396

namespace Word396
open Finset
open scoped Classical

set_option maxHeartbeats 1250000 in
theorem average {Ω : Type*} [Fintype Ω] (X r : ℕ) (t : ℝ)
    (N p : Ω → ℝ) (y : Ω → Fin r → ℝ)
    (tp : 0 < t) (half : t ≤ 1/2) (rp : 1 ≤ (r:ℝ)*t^2)
    (np : ∀ w, 0 ≤ N w) (pp : ∀ w, 0 ≤ p w)
    (hy : ∀ w i, |y w i| ≤ t)
    (nt : ∑ w, N w = X)
    (cal : (∑ w, p w * ∏ i, (1+y w i)) = 1)
    (loss : (∑ w, max (N w - (1+t^2)^r*(X*p w)) 0) ≤ t*X) :
    (∑ w, N w * ∑ i, y w i) ≤ 5*r*t^2*X := by
  have h := sum_le_sum (s := univ) fun w _ =>
    cell (y w) t (N w) (X*p w) tp half (hy w) (np w)
      (mul_nonneg (Nat.cast_nonneg _) (pp w))
  apply h.trans
  simp only [sum_add_distrib, ← mul_sum, nt]
  have main : (∑ w, (X:ℝ)*p w * ∏ i, (1+y w i)) = X := by
    simp_rw [mul_assoc]
    rw [← mul_sum,cal,mul_one]
  rw [main]
  linarith only [mul_le_mul_of_nonneg_left loss (show 0 ≤ t*r by positivity),
    mul_le_mul_of_nonneg_right rp (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

end Word396

namespace Word396
open Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem cap : ∀ (X B r : ℕ) (Y : ℕ → Bool) (d t : ℝ),
  0 ≤ d → d ≤ 1 → 0 < t → t ≤ 1/2 → 1 ≤ (r:ℝ)*t^2 →
  2*((B*r:ℕ):ℝ) ≤ t*X →
  (∑ w : Fin r → Fin B → Bool, max
    ((((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
        w i j = Y (n+B*i.val+j.val)).card:ℝ) -
      (1+t^2)^r * ((X:ℝ) * ∏ i, ∏ j, if w i j then d else 1-d)) 0) ≤ t*X →
  ∀ S ⊆ range B, S.Nonempty →
    |∑ n ∈ range X, ∏ a ∈ S, ((if Y (n+a) then (1:ℝ) else 0)-d)| ≤ 6*t*X := by
  intro X B r Y d t dp du tp half rp size loss S sub ne
  let u (b : Bool) := (if b then (1:ℝ) else 0)-d
  have ub (b : Bool) : |u b| ≤ 1 := by
    unfold u
    split <;> rw [abs_le] <;> constructor <;> linarith
  let g (n : ℕ) := ∏ a ∈ S, u (Y (n+a))
  have gb (n : ℕ) : |g n| ≤ 1 := by
    unfold g
    rw [Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => ub _)
  let N (w : Fin r → Fin B → Bool) : ℝ :=
    ((range X).filter fun n => ∀ i : Fin r, ∀ j : Fin B,
        w i j = Y (n+B*i.val+j.val)).card
  let p (w : Fin r → Fin B → Bool) : ℝ := ∏ i, ∏ j, if w i j then d else 1-d
  have pp (w) : 0 ≤ p w := by
    apply prod_nonneg
    intro i _
    apply prod_nonneg
    intro j _
    split
    · exact dp
    exact sub_nonneg.mpr du
  have nt : ∑ w, N w = X := by
    simpa [N] using group_words X B r Y (fun _ => 1)
  have sign (a : ℝ) (ha : |a| = 1) :
      (∑ n ∈ range X, a * g n) ≤ 6*t*X := by
    have ga (n : ℕ) : |a * g n| ≤ 1 := by rw [abs_mul,ha,one_mul]; exact gb n
    apply slide_bound X B r (fun n => a*g n) ga t tp rp size
    let y (w : Fin r → Fin B → Bool) (i : Fin r) :=
      t*a*∏ j : Fin B, if j.val ∈ S then u (w i j) else 1
    have hy (w i) : |y w i| ≤ t := by
      unfold y
      rw [abs_mul, abs_mul, ha, abs_of_pos tp, mul_one, Finset.abs_prod]
      apply mul_le_of_le_one_right tp.le
      apply prod_le_one (fun _ _ => abs_nonneg _)
      intro j _
      split
      · exact ub _
      norm_num
    have h := average X r t N p y tp half rp (fun _ => Nat.cast_nonneg _)
      pp hy nt (bernoulli B r d (t*a) S sub ne) loss
    unfold N at h
    rw [group_words] at h
    apply le_trans _ h
    apply le_of_eq
    refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => ?_
    dsimp only [y,g]
    rw [restrict B S sub (fun j => u (Y (n+B*i.val+j))), mul_assoc]
  change |∑ n ∈ range X, g n| ≤ _
  apply abs_le.mpr
  constructor
  · have h := sign (-1) (by norm_num)
    simp only [neg_one_mul,sum_neg_distrib] at h
    linarith
  · simpa only [one_mul] using sign 1 (by norm_num)

end Word396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1_H2_R1.H1 := Word396.cap
