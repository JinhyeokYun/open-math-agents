import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1
import Mathlib

/-!
# One candidate per row, with an unbounded ternary obstruction

This proof concerns the odd-power case of the unit-weight boundary in
Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).

The exterior estimates were inspired by josephabickel, PR #332275,
head 94a2f7b012fbbca14f140aff1688f93570939d94. In particular that work uses
a split of each powered Pascal entry between its neighbors and a quadratic
inverse-power comparison. The present proof uses the variance bound
(k+1-l)/l, a recurrence for paired powers, the weighted finite-prefix
estimate of our odd-index branch in PR #363007, and a fourth-power estimate
for the opposite end. The resulting necessary region k+1 < 2l² and
3l < 5(k+1) is smaller than the earlier intermediate region.

The new arithmetic argument works within this region. For the prefix
sum P_j in row 3k+1 up to k, equality at l forces 3^l to divide P_l.
On the specified ternary intervals, the difference P_3-P_7 is nonzero
modulo nine, as shown by an exact signed computation. For odd i≤j this
forces 3^e to divide j-i whenever 3^(e+1) divides both sums and e+1≤i.
Taking e=i-1 leaves at most one candidate. A second lifting argument
uses the order of four modulo powers of three to exclude whole families
of exponents divisible by three. The preceding reduction's proof is
not imported.
-/

open Finset

namespace GPOuter
noncomputable section
def C (n k : ℕ) : ℝ := n.choose k

lemma Cpos {n k : ℕ} (hk : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos hk

lemma Cnonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

lemma Crec {n k : ℕ} (hk : k ≤ n) :
    ((k:ℝ) + 1) * C n (k+1) = ((n:ℝ) - k) * C n k := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  unfold C
  rw [mul_comm, h, mul_comm]

lemma pair_power {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hv : 0 ≤ v)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a * (x^l - y^l) ≤ (l:ℝ)*v*(x^l + y^l) := by
  have hxy : y ≤ x := sub_nonneg.mp (by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_zero, h]
    positivity)
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (x+y)*(x^l+y^l) ≤ 2*(x^(l+1)+y^(l+1)) := by
      have h' := mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy l))
      rw [pow_succ, pow_succ]
      linarith only [h']
    have hi := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have he := congrArg (fun t : ℝ => t*(x^l+y^l)) h
    have hj := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    push_cast
    rw [pow_succ, pow_succ] at hj ⊢
    linarith only [hi,he,hj]

lemma both {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a*v*(x^l - y^l) ≤ (l:ℝ)*v^2*(x^l + y^l) := by
  rcases le_total 0 v with hp|hp
  · linarith only [mul_le_mul_of_nonneg_left (pair_power hx hy ha hp h l) hp]
  · have hn := neg_nonneg.mpr hp
    have he : a*(y-x) = -v*(y+x) := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left (pair_power hy hx ha hn he l) hn]

def D (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), C k i ^ l
def V (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), (2*(i:ℝ)-k)^2 * C k i ^ l

lemma Dpos (k l : ℕ) : 0 < D k l :=
  Finset.sum_pos' (fun i _ => pow_nonneg (Cnonneg k i) l)
    ⟨0,by simp,by simp [C]⟩

lemma variance (k l : ℕ) (hl : 0 < l) :
    ((k:ℝ)+1-l)*D k l ≤ (l:ℝ)*V k l := by
  let g (i : ℕ) := (((k:ℝ)+1)*(2*(i:ℝ)-k-1) +
    (l:ℝ)*(2*(i:ℝ)-k-1)^2) * C k i ^ l
  have e (i : ℕ) (hi : i ∈ range (k+1)) :
      2*((k:ℝ)+1-l)*C k i^l - 2*(l:ℝ)*((2*(i:ℝ)-k)^2*C k i^l) ≤ g (i+1)-g i := by
    have eh := Crec (n:=k) (k:=i) (by simpa using hi)
    have hb : ((k:ℝ)+1)*(C k i-C k (i+1)) = (2*(i:ℝ)-k+1)*(C k i+C k (i+1)) := by
      linarith only [eh]
    have hz := both (Cnonneg _ _) (Cnonneg _ _) (by positivity) hb l
    unfold g
    push_cast
    linarith only [hz]
  have hs := Finset.sum_le_sum e
  rw [sum_range_sub, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have h0 : 0 ≤ g 0 := by
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    simp only [g, C, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Nat.cast_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg ((k:ℝ)+1))]
  have he : g (k+1) = 0 := by simp [g, C, zero_pow hl.ne']
  rw [he] at hs
  unfold D V
  linarith only [hs,h0]

lemma reciprocal {z : ℝ} (hz : z^2 < 1) (p : ℕ) :
    2 + (p:ℝ)*(p+1)*z^2 ≤ (1/(1-z))^p + (1/(1+z))^p ∧
    2*(p:ℝ)*z^2 ≤ z*((1/(1-z))^p - (1/(1+z))^p) := by
  have h₁ : 0 < 1-z := by nlinarith
  have h₂ : 0 < 1+z := by nlinarith
  have hd : 0 < 1-z^2 := by linarith
  induction p with
  | zero => norm_num
  | succ p ih =>
    let a := (1/(1-z))^p
    let b := (1/(1+z))^p
    have hs : (1-z^2) * (a*(1/(1-z)) + b*(1/(1+z))) =
        (a+b)+z*(a-b) := by field_simp; ring
    have ht : (1-z^2) * (z*(a*(1/(1-z)) - b*(1/(1+z)))) =
        z*(a-b)+z^2*(a+b) := by field_simp; ring
    have hA : 2+(p:ℝ)*(p+1)*z^2 ≤ a+b := ih.1
    have hB : 2*(p:ℝ)*z^2 ≤ z*(a-b) := ih.2
    have hA' : 2 ≤ a+b := by linarith only [hA,show 0 ≤ (p:ℝ)*(p+1)*z^2 by positivity]
    simp only [pow_succ _ p, Nat.cast_add, Nat.cast_one]
    constructor
    · apply le_of_mul_le_mul_left _ hd
      rw [hs]
      linarith only [hA,hB, show 0 ≤ ((p:ℝ)+1)*(p+1+1)*z^4 by positivity]
    · apply le_of_mul_le_mul_left _ hd
      rw [ht]
      linarith only [hB,mul_le_mul_of_nonneg_left hA' (sq_nonneg z),
        show 0 ≤ 2*((p:ℝ)+1)*z^4 by positivity]
def ratio (r : ℕ) : ℝ := (2*(r:ℝ)+1)/((r:ℝ)+1)

lemma ratio_ge (r : ℕ) : 1 ≤ ratio r := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α:=ℝ) r)]

lemma ratio_pos (r : ℕ) : 0 < ratio r := lt_of_lt_of_le zero_lt_one (ratio_ge _)

def back (r i : ℕ) : ℝ := (i:ℝ)/(3*(r:ℝ)+2-i)
def weight (r l i : ℕ) : ℝ := C (3*r+1) i ^ l
def prev (r l i : ℕ) : ℝ := back r i ^ l * weight r l i
def gap (r i : ℕ) : ℝ := (r:ℝ)+1-i

lemma weight_nonneg (r l i : ℕ) : 0 ≤ weight r l i := pow_nonneg (Cnonneg _ _) _

lemma gap_nonneg {r i : ℕ} (hi : i ≤ r) : 0 ≤ gap r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold gap
  linarith

lemma back_bounds {r i : ℕ} (hi : i ≤ r) : 0 ≤ back r i ∧ back r i ≤ 1/2 := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  unfold back
  exact ⟨by positivity, (div_le_iff₀ hd).2 (by linarith)⟩

lemma prev_succ {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    prev r l (i+1) = weight r l i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-(i+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hc := Crec (n:=3*r+1) (k:=i) (by omega)
  push_cast at hc
  unfold prev weight back
  rw [← mul_pow]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  linarith only [hc]

lemma next_weight (r l : ℕ) : weight r l (r+1) = ratio r ^ l * weight r l r := by
  have hc := Crec (n:=3*r+1) (k:=r) (by omega)
  push_cast at hc
  unfold weight ratio
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [hc]

lemma loss {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    2*((r:ℝ)+1)*(1 - (ratio r * back r i)^l) ≤ 3*(l:ℝ)*gap r i := by
  have hx : 0 ≤ ratio r * back r i := mul_nonneg (ratio_pos _).le (back_bounds hi).1
  have hp := one_add_mul_le_pow (show -2 ≤ ratio r * back r i - 1 by linarith) l
  rw [show 1 + (ratio r * back r i - 1) = ratio r * back r i by ring] at hp
  have hy : 2*((r:ℝ)+1)*(1-ratio r * back r i) ≤ 3*gap r i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hd' : 0 < (r:ℝ)*3+2-i := by linarith
    unfold ratio back gap
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1-i by linarith)
      (show 0 ≤ 3*((r:ℝ)-i)+2 by linarith)]
  have hi₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  have hi₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [hi₁,hi₂]

def total (r l : ℕ) := ∑ i ∈ range (r+1), weight r l i
def spread (r l : ℕ) := ∑ i ∈ range (r+1), gap r i * weight r l i

lemma total_pos (r l : ℕ) : 0 < total r l := by
  refine Finset.sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨0, mem_range.mpr (by omega), ?_⟩
  simp [weight, C]

lemma shift_prev (r l : ℕ) (hl : 0 < l) (f : ℕ → ℝ) :
    (∑ i ∈ range (r+1), f i * prev r l i) =
    ∑ i ∈ range r, f (i+1) * weight r l i := by
  rw [sum_range_succ']
  have hz : prev r l 0 = 0 := by simp [prev, back, zero_pow hl.ne']
  rw [hz, mul_zero, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [prev_succ (Finset.mem_range.mp hi).le]

lemma total_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), prev r l i) = total r l - weight r l r := by
  have ha := shift_prev r l hl (fun _ => 1)
  simp only [one_mul] at ha
  unfold total
  rw [ha, sum_range_succ, add_sub_cancel_right]

lemma spread_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), gap r i * prev r l i) = spread r l - total r l := by
  unfold total spread
  rw [shift_prev r l hl, ← sum_sub_distrib, sum_range_succ]
  have hz : gap r r = 1 := by unfold gap; ring
  rw [hz, one_mul, sub_self, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  unfold gap
  push_cast
  ring

lemma spread_le (r l : ℕ) (hl : 0 < l) :
    (1-(1/2:ℝ)^l) * spread r l ≤ total r l := by
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      gap r i * prev r l i ≤ (1/2:ℝ)^l * (gap r i * weight r l i) := by
    have hi' : i ≤ r := by simpa using hi
    have hp := pow_le_pow_left₀ (back_bounds hi').1 (back_bounds hi').2 l
    unfold prev
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (gap_nonneg hi') (weight_nonneg _ _ _))
  have hs := Finset.sum_le_sum he
  rw [spread_prev r l hl, ← Finset.mul_sum] at hs
  change spread r l - total r l ≤ (1/2:ℝ)^l * spread r l at hs
  linarith

lemma loss_sum (r l : ℕ) (hl : 0 < l) :
    2*((r:ℝ)+1)*(total r l + weight r l (r+1) - ratio r ^ l * total r l) ≤
      3*(l:ℝ)*spread r l := by
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) :
      2*((r:ℝ)+1)*(weight r l i - ratio r ^ l * prev r l i) ≤
        3*(l:ℝ)*(gap r i * weight r l i) := by
    have hx := mul_le_mul_of_nonneg_right (loss (show i ≤ r by simpa using hi) l)
      (weight_nonneg r l i)
    rw [mul_pow] at hx
    unfold prev
    linarith only [hx]
  have hs := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, total_prev r l hl,
    ← Finset.mul_sum] at hs
  rw [next_weight]
  change 2*((r:ℝ)+1)*(total r l - ratio r ^ l * (total r l - weight r l r)) ≤
    3*(l:ℝ)*spread r l at hs
  linarith only [hs]

lemma split_power (k p : ℕ) :
    D (k+1) (p+1) = ∑ i ∈ range (k+1),
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let g (i : ℕ) := C k i * C (k+1) i ^ p
  let h (i : ℕ) := C k i * C (k+1) (i+1) ^ p
  have hf (i : ℕ) : C (k+1) (i+1) ^ (p+1) = g (i+1)+h i := by
    have hp : C (k+1) (i+1) = C k i + C k (i+1) := by
      simp [C, Nat.choose_succ_succ']
    unfold g h
    rw [pow_succ, ← add_mul, add_comm (C k (i+1)), ← hp, mul_comm]
  have hg : (∑ i ∈ range (k+1), g (i+1)) + 1 = ∑ i ∈ range (k+1), g i := by
    have he := sum_range_succ' g (k+1)
    rw [sum_range_succ g (k+1)] at he
    rw [show g 0 = 1 by simp [g,C], show g (k+1)=0 by simp [g,C], add_zero] at he
    exact he.symm
  unfold D
  rw [sum_range_succ']
  simp only [hf, sum_add_distrib, show C (k+1) 0 = 1 by simp [C], one_pow, mul_add]
  change _ = (∑ i ∈ range (k+1), g i) + ∑ i ∈ range (k+1), h i
  linarith only [hg]

def base (n : ℝ) := 2*n/(n+1)

lemma scaled {k i : ℕ} (hi : i ≤ k) (p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2*C k i^(p+1) + (p:ℝ)*(p+1)/(n+1)^2 *
      ((2*(i:ℝ)-k)^2*C k i^(p+1))) ≤
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let n := (k:ℝ)+1
  let z := (2*(i:ℝ)-k)/(n+1)
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < n-i := by unfold n; linarith
  have h₁ : 0 < 1-z := by
    unfold z
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    unfold n
    linarith
  have h₂ : 0 < 1+z := by
    have hh : -1 < z := by
      unfold z
      rw [lt_div_iff₀ (by positivity)]
      unfold n
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith
  have hz : z^2 < 1 := by nlinarith [mul_pos h₁ h₂]
  have he : C (k+1) i = C k i * (base n * (1/(1-z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq k i)
    simp only [Nat.cast_mul,Nat.cast_sub (show i≤k+1 by omega),Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1-z)) = n/(n-i) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc,eq_div_iff ha.ne']
    exact h.symm
  have hf : C (k+1) (i+1) = C k i * (base n * (1/(1+z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq k i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1+z)) = n/((i:ℝ)+1) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc, eq_div_iff (by positivity),mul_comm (C k i)]
    exact h.symm
  have hb : 0 ≤ base n := by unfold base; positivity
  have hm := mul_le_mul_of_nonneg_left (reciprocal hz p).1
    (mul_nonneg (pow_nonneg hb p) (pow_nonneg (Cnonneg k i) (p+1)))
  rw [he,hf]
  simp only [mul_pow,pow_succ _ p] at hm ⊢
  rw [show z^2=(2*(i:ℝ)-k)^2/(n+1)^2 by unfold z; rw [div_pow]] at hm
  unfold n at hm ⊢
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

lemma Dlower (k p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2 + (p:ℝ)*(n-(p+1))/(n+1)^2) * D k (p+1) ≤ D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hw : 0 ≤ base n ^ p := pow_nonneg (by unfold base; positivity) _
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    scaled (k:=k) (i:=i) (by simpa using hi) p)
  dsimp only at hs ⊢
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [split_power]
  refine le_trans ?_ hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have hv := variance k (p+1) (by omega)
  push_cast at hv
  have hu := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (p:ℝ)/(n+1)^2 by positivity)
  unfold n D V at hu
  unfold D
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

def errTerm (n l : ℝ) := 1-3*(l^2-1)/(2*n)

lemma alg (n p : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    (2*n-1)/n + errTerm n (p+1)/n ≤
      (1-p/(2*n))*(2+p*(n-(p+1))/(n+1)^2) := by
  unfold errTerm
  field_simp
  linarith only [show 0 ≤ p*((p^2+7*p+10)*n+3*p+6) by positivity]

lemma base_lower (n : ℝ) (hn : 1 ≤ n) (p : ℕ) :
    ((2*n-1)/n) ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
  have hp : 0 < n := by linarith
  have ht : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hp.le
  have h₀ : -1 ≤ -(1/(2*n)) := by field_simp; linarith
  have ha : ((2*n-1)/n)*(1+ -(1/(2*n))) ≤ base n := by
    unfold base
    field_simp
    linarith
  have hh := one_add_mul_le_pow (show -2 ≤ -(1/(2*n)) by linarith) p
  have hm := pow_le_pow_left₀ (mul_nonneg ht (show 0 ≤ 1+ -(1/(2*n)) by linarith)) ha p
  rw [mul_pow] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  exact le_trans (le_of_eq (by ring)) hh

lemma Dfac (k p : ℕ) (hk : p ≤ k) :
    let n := (k:ℝ)+1
    (ratio k ^ (p+1) + ratio k ^ p * errTerm n (p+1)/n) * D k (p+1) ≤
      D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 1 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hp : 0 < n := by linarith
  have hr : ratio k = (2*n-1)/n := by unfold ratio n; ring
  have he : (p:ℝ)+1 ≤ n := by
    unfold n
    exact add_le_add_left (by exact_mod_cast hk) _
  have hc : 0 ≤ 2+(p:ℝ)*(n-(p+1))/(n+1)^2 :=
    add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr he)) (sq_nonneg _))
  refine le_trans ?_ (Dlower k p)
  apply mul_le_mul_of_nonneg_right _ (Dpos _ _).le
  rw [pow_succ, show ratio k ^ p * errTerm n (p+1)/n =
    ratio k ^ p * (errTerm n (p+1)/n) by ring, ← mul_add]
  have hbase : ratio k ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
    rw [hr]; exact base_lower n hn p
  have hm := mul_le_mul_of_nonneg_right hbase hc
  rw [mul_assoc] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ratio_pos _).le _)
  rw [hr]
  exact alg n p hp (by positivity)

lemma Nfac (k l : ℕ) (hl : 4 ≤ l) :
    total k l + weight k l (k+1) ≤
      (ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l := by
  have hp : (1/2:ℝ)^l ≤ 1/16 := by
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl).trans
      (by norm_num)
  have hw : 0 ≤ spread k l := by
    exact sum_nonneg (fun i hi =>
      mul_nonneg (gap_nonneg (show i ≤ k by simpa using hi)) (weight_nonneg _ _ _))
  have hb : (15/16:ℝ)*spread k l ≤ total k l := le_trans
    (mul_le_mul_of_nonneg_right (by linarith : (15/16:ℝ) ≤ 1-(1/2:ℝ)^l) hw)
    (spread_le k l (by omega))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 5*((k:ℝ)+1))
  rw [show 5*((k:ℝ)+1)*((ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l) =
      5*((k:ℝ)+1)*ratio k ^ l*total k l + 8*l*total k l by field_simp]
  linarith only [loss_sum k l (by omega),mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg (α:=ℝ) l)]

lemma power_bound {t : ℝ} (ht : 31/16 ≤ t) {p : ℕ} (hp : 6 ≤ p) :
    7*((p:ℝ)+1) ≤ t^p := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hb := pow_le_pow_left₀ (by norm_num) ht 6
    norm_num at hb ⊢
    exact le_trans (by norm_num) hb
  | succ p hp ih =>
    have hp' : (6:ℝ) ≤ p := by exact_mod_cast hp
    rw [pow_succ, Nat.cast_succ]
    have ht' : 0 ≤ t := by linarith
    exact le_trans (by linarith)
      (mul_le_mul ih ht (by norm_num : (0:ℝ) ≤ 31/16) (pow_nonneg ht' _))

def Outer (k l : ℕ) : Prop := 7 ≤ l ∧ 2*l^2 ≤ k+1

lemma outer_coeff {k p : ℕ} (h : Outer k (p+1)) :
    8*((p:ℝ)+1)/5 < ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) := by
  have hr := ratio_pos k
  obtain ⟨hp,h⟩ := h
  have hp' : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hh : (2:ℝ)*((p:ℝ)+1)^2 ≤ (k:ℝ)+1 := by exact_mod_cast h
  have ha : (31:ℝ)/16 ≤ ratio k := by
    unfold ratio
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hb : (1:ℝ)/4 ≤ errTerm ((k:ℝ)+1) ((p:ℝ)+1) := by
    unfold errTerm
    field_simp
    linarith
  have h₁ := power_bound ha (show 6≤p by omega)
  exact lt_of_lt_of_le (by linarith) (mul_le_mul h₁ hb (by norm_num) (by positivity))

def Descent (k l : ℕ) : Prop :=
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l)

lemma outer_descent {k l : ℕ} (h : Outer k l) : Descent k l := by
  have hl : 4 ≤ l := le_trans (by decide) h.1
  have hkl : l ≤ k+1 := by nlinarith [h.2]
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, l=p+1 := ⟨l-1,by omega⟩
  have hu := Nfac k (p+1) hl
  have hv := Dfac k p (by omega)
  have hx : 8*(↑(p+1):ℝ)/(5*((k:ℝ)+1)) <
      ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) / ((k:ℝ)+1) := by
    rw [div_mul_eq_div_div, Nat.cast_succ]
    exact div_lt_div_of_pos_right (outer_coeff h) (by positivity)
  have hn := mul_lt_mul_of_pos_right
    (show ratio k ^ (p+1)+_ < ratio k ^ (p+1)+_ from add_lt_add_right hx _)
    (total_pos k (p+1))
  have he := mul_lt_mul_of_pos_right (lt_of_le_of_lt hu hn) (Dpos k (p+1))
  have ht : (total k (p+1) + weight k (p+1) (k+1))*D k (p+1) <
      total k (p+1)*D (k+1) (p+1) := by
    linarith only [he, mul_le_mul_of_nonneg_left hv (total_pos k (p+1)).le]
  unfold total weight D C at ht
  unfold Descent
  rw [sum_range_succ (fun i => (3*k+1).choose i ^ (p+1)) (k+1)]
  exact_mod_cast ht

lemma upper_cell (n x y t : ℝ) (hn : 0 < n) (hx : 0 ≤ x)
    (ht : n+1 ≤ 2*t) (h : n*y=x*t) : x ≤ base n*y := by
  unfold base
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left ht hx]

lemma upper_point {k i : ℕ} (he : Even k) (hi : i ≤ k) (l : ℕ) :
    C (k+1) (i+1)^l ≤ base ((k:ℝ)+1)^l*(C k i^l+C k (i+1)^l) := by
  have hp : 0 < base ((k:ℝ)+1) := by unfold base; positivity
  have hc := Cnonneg (k+1) (i+1)
  obtain ⟨b,hb⟩ := he
  by_cases h : k+2 ≤ 2*(i+1)
  · have h' : (k:ℝ)+1+1 ≤ 2*((i:ℝ)+1) := by exact_mod_cast h
    have hw := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq k i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hw
    have hc' := upper_cell _ _ (C k i) _ (by positivity) hc h' hw
    have h₁ := pow_le_pow_left₀ hc hc' l
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg (Cnonneg _ _) _)) (pow_nonneg hp.le _))
  · have h' : (k:ℝ)+1+1 ≤ 2*((k:ℝ)+1-((i:ℝ)+1)) := by
      have ht : 2*((i:ℝ)+1) ≤ k := by exact_mod_cast (show 2*(i+1)≤k by omega)
      linarith
    have hw := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq k (i+1))
    simp only [Nat.cast_mul,Nat.cast_sub (show i+1 ≤ k+1 by omega),Nat.cast_add,
      Nat.cast_one] at hw
    rw [mul_comm] at hw
    have hc' := upper_cell _ _ (C k (i+1)) _ (by positivity) hc h' hw
    have h₁ := pow_le_pow_left₀ hc hc' l
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (pow_nonneg (Cnonneg _ _) _)) (pow_nonneg hp.le _))

lemma Dupper {k l : ℕ} (he : Even k) (hl : 0 < l) :
    D (k+1) l ≤ 2*base ((k:ℝ)+1)^l * D k l := by
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    upper_point he (i:=i) (by simpa using hi) l)
  rw [← Finset.mul_sum,sum_add_distrib] at hs
  have hu := sum_range_succ' (fun i => C k i^l) (k+1)
  rw [sum_range_succ] at hu
  rw [show C k 0=1 by simp [C],show C k (k+1)=0 by simp [C],one_pow,
    zero_pow hl.ne',add_zero] at hu
  have hb : 1 ≤ base ((k:ℝ)+1) := by
    unfold base
    rw [le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold D
  rw [sum_range_succ', show C (k+1) 0=1 by simp [C],one_pow]
  linarith only [hs,one_le_pow₀ hb (n:=l),congrArg (fun x : ℝ => base ((k:ℝ)+1)^l*x) hu]

lemma Nlower (k l : ℕ) (hl : 0 < l) :
    ratio k^l * total k l ≤ total k l + weight k l (k+1) := by
  have hr : ratio k ≤ 2 := by
    unfold ratio
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h (i : ℕ) (hi : i ∈ range (k+1)) :
      ratio k^l * prev k l i ≤ weight k l i := by
    obtain ⟨h₀,h₁⟩ := back_bounds (r:=k) (i:=i) (by simpa using hi)
    have ht := mul_le_mul hr h₁ h₀ (by norm_num)
    have hp := pow_le_one₀ (mul_nonneg (ratio_pos _).le h₀) (show ratio k*back k i ≤ 1 by linarith) (n:=l)
    unfold prev
    rw [← mul_assoc,← mul_pow]
    exact mul_le_of_le_one_left (weight_nonneg _ _ _) hp
  have hs := sum_le_sum h
  rw [← Finset.mul_sum,total_prev k l hl,mul_sub,← next_weight] at hs
  change _ ≤ total k l at hs
  linarith only [hs]

lemma high_power {k l : ℕ} (hk : 41 ≤ k) (hl : 5*(k+1) ≤ 3*l) :
    2*base ((k:ℝ)+1)^l < ratio k^l := by
  let n := (k:ℝ)+1
  let x := (n-1)/(2*n^2)
  have hn : 42 ≤ n := by
    unfold n
    linarith [show (41:ℝ) ≤ k by exact_mod_cast hk]
  have hn' : 0 < n := by linarith
  have hx : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have ht : ratio k = (1+x)*base n := by
    have h : ratio k=(2*n-1)/n := by unfold n ratio; ring
    rw [h]
    unfold x base
    field_simp
    ring
  let j := l/4
  have hj : 4*j ≤ l := by unfold j; omega
  have hj' : 5*n ≤ 12*(j:ℝ)+9 := by
    unfold n
    exact_mod_cast (show 5*(k+1) ≤ 12*j+9 by unfold j; omega)
  have h₁ : (119:ℝ)/100 ≤ (1+x)^j := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ x) j)
    unfold x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hj' (show 0 ≤ n-1 by linarith)]
  have h₂ : (2:ℝ) < (1+x)^l := by
    have hh := pow_le_pow_left₀ (by norm_num) h₁ 4
    rw [← pow_mul] at hh
    exact lt_of_lt_of_le (by norm_num) (hh.trans
      (pow_le_pow_right₀ (by linarith) (show j*4 ≤ l by omega)))
  rw [ht,mul_pow]
  exact mul_lt_mul_of_pos_right h₂ (by unfold base; positivity)

lemma high_ascent {k l : ℕ} (hk : 41 ≤ k) (he : Even k) (hl : 5*(k+1) ≤ 3*l) :
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l) <
      (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) := by
  have h := lt_of_le_of_lt (Dupper he (l:=l) (by omega))
    (mul_lt_mul_of_pos_right (high_power hk hl) (Dpos _ _))
  have ht : total k l * D (k+1) l < (total k l + weight k l (k+1))*D k l := by
    linarith only [mul_lt_mul_of_pos_left h (total_pos k l),
      mul_le_mul_of_nonneg_right (Nlower k l (by omega)) (Dpos k l).le]
  unfold total weight D C at ht
  rw [sum_range_succ (fun i => (3*k+1).choose i ^ l) (k+1)]
  exact_mod_cast ht

end
end GPOuter

/-!
The 3-adic argument uses only the ternary prefix guaranteed by the parent.
The Pascal blocks and signed Lucas weights below adapt our earlier H1 in
that reduction. A prefix sum and its two boundary values suffice here.
-/

namespace OddTernary

abbrev R := ZMod 9

def C (n i : ℕ) : R := n.choose i
lemma pas (n i : ℕ) : C (n+1) (i+1) = C n i + C n (i+1) := by
  simp only [C,Nat.choose_succ_succ',Nat.cast_add]
lemma cz (n : ℕ) : C n 0 = 1 := by simp [C]
lemma cedge (n i : ℕ) : C n i * ((n:R)-i) = C n (i+1) * (i+1:R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.add_one_mul_choose_eq n i)
  simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  unfold C
  linear_combination h
lemma triple (n i : ℕ) :
    C (n+3) (i+3) = C n i + 3*C n (i+1) + 3*C n (i+2) + C n (i+3) := by
  change C (n+1+1+1) (i+1+1+1) = _
  simp only [pas]
  ring
lemma nine : (9:R) = 0 := by decide
lemma block0 (n i : ℕ) :
    C (3*n) (3*i) = C n i ∧
    C (3*n) (3*i+1) = 3*((n:R)-i)*C n i ∧
    C (3*n) (3*i+2) = 3*((n:R)-i)*C n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [C]
    | succ i =>
      have h : ∀ j : ℕ, 0 < j → C 0 j = 0 := fun j hj => by
        simp [C,Nat.choose_eq_zero_of_lt hj]
      rw [mul_zero,h _ (by omega),h (i+1) (by omega),h _ (by omega),h _ (by omega)]
      simp
  | succ n ih =>
    rw [Nat.mul_succ]
    cases i with
    | zero =>
      obtain ⟨_,h1,h2⟩ := ih 0
      rw [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_succ, cz, cz]
      simp only [mul_zero,Nat.cast_zero,sub_zero,cz] at h1 h2
      have hl (m : ℕ) : C (m+3) 1 = 3 + C m 1 := by
        change C (m+1+1+1) (0+1) = _
        simp only [pas,cz]
        ring
      have hr (m : ℕ) : C (m+3) 2 = 3 + 3 * C m 1 + C m 2 := by
        change C (m+1+1+1) (0+1+1) = _
        simp only [pas,cz]
        ring
      rw [hl,hr,h1,h2]
      exact ⟨rfl, by ring, by linear_combination (n:R)*nine⟩
    | succ i =>
      obtain ⟨ha,hb,hc⟩ := ih i
      obtain ⟨hd,he,hf⟩ := ih (i+1)
      rw [Nat.mul_succ] at hd he hf ⊢
      have tt (j : ℕ) : C (3*n+3) (3*i+3+j) =
          C (3*n) (3*i+j) + 3*C (3*n) (3*i+j+1) +
          3*C (3*n) (3*i+j+2) + C (3*n) (3*i+3+j) := by
        rw [show 3*i+3+j = 3*i+j+3 from by omega, triple]
      rw [tt 0,tt 1,tt 2]
      simp only [Nat.add_zero, show 3*i+1+1 = 3*i+2 by omega,
        show 3*i+2+1 = 3*i+3 by omega,
        show 3*i+2+2 = 3*i+3+1 by omega]
      rw [ha,hb,hc,hd,he,hf,pas,Nat.cast_succ,Nat.cast_succ]
      refine ⟨?_,?_,?_⟩
      · linear_combination (2*((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-(i+1))*C n (i+1))*nine

lemma block1 (n i : ℕ) :
    C (3*n+1) (3*i) = (1+3*(i:R))*C n i ∧
    C (3*n+1) (3*i+1) = (1+3*((n:R)-i))*C n i ∧
    C (3*n+1) (3*i+2) = 6*((n:R)-i)*C n i := by
  obtain ⟨a,b,c⟩ := block0 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1) (3*j+2+1) = _
      rw [pas, (block0 n j).2.2, a, Nat.cast_succ]
      linear_combination 3 * cedge n j
  · rw [pas,a,b]; ring
  · change C (3*n+1) (3*i+1+1) = _
    rw [pas,b,c]; ring
lemma block2 (n i : ℕ) :
    C (3*n+2) (3*i) = C n i ∧
    C (3*n+2) (3*i+1) = (2+3*(n:R))*C n i ∧
    C (3*n+2) (3*i+2) = C n i := by
  obtain ⟨a,b,c⟩ := block1 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1+1) (3*j+2+1) = _
      rw [pas, (block1 n j).2.2, a, Nat.cast_succ]
      linear_combination 6 * cedge n j + ((j+1:R)*C n (j+1))*nine
  · change C (3*n+1+1) (3*i+1) = _
    rw [pas,a,b]; ring
  · change C (3*n+1+1) (3*i+1+1) = _
    rw [pas,b,c]
    linear_combination (((n:R)-i)*C n i)*nine

def expn (q : Bool) : ℕ := if q then 7 else 3
def alpha (q : Bool) : R := if q then 3 else 0
def beta (q : Bool) : R := if q then 2 else 8

variable (q : Bool)

def W (n i : ℕ) := C n i ^ expn q
def P (n i : ℕ) := ∑ j ∈ range i, W q n j
def a (m i t s : ℕ) : R :=
  if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 0 then 1+alpha q*(i:R) else if s = 1 then 1+alpha q*((m:R)-i) else 0)
  else if s = 1 then beta q+alpha q*(m:R) else 1
def H (m t : ℕ) : R := if t = 0 then 1 else if t = 1 then 2+alpha q*(m:R) else 2+beta q+alpha q*(m:R)
def L (m i t r : ℕ) : R :=
  if r = 0 then 0 else if r = 1 then a q m i t 0 else a q m i t 0 + a q m i t 1

lemma six_mod (n : ℕ) : alpha q*(n:R) = alpha q*((n%3:ℕ):R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  cases q
  · simp [alpha]
  · change 3*(n:R) = 3*((n%3:ℕ):R)
    linear_combination (-3)*h + ((n/3:ℕ):R)*nine

lemma a_mod (m i t s : ℕ) : a q m i t s = a q (m%3) (i%3) t s := by
  simp only [a,mul_sub,six_mod q m,six_mod q i]

lemma H_mod (m t : ℕ) : H q m t = H q (m%3) t := by
  simp only [H,six_mod q m]

lemma L_mod (m i t s : ℕ) : L q m i t s = L q (m%3) (i%3) t s := by
  simp only [L, a_mod q m i]

lemma weights (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    W q (3*n+t) (3*i+s) = a q n i t s * W q n i := by
  have aux : ∀ x : R, (3*x)^(expn q) = 0 ∧ (6*x)^(expn q) = 0 ∧
      (1+3*x)^(expn q) = 1+alpha q*x ∧ (2+3*x)^(expn q) = beta q+alpha q*x := by cases q <;> decide
  obtain ⟨ha,hb,hc⟩ := block0 n i
  obtain ⟨hd,he,hf⟩ := block1 n i
  obtain ⟨hg,hh,hi⟩ := block2 n i
  interval_cases t <;> interval_cases s <;>
    simp only [W, Nat.add_zero, ha, hb, hc, hd, he, hf, hg, hh, hi, mul_pow, a,
      (aux ((n:R)-i)).1,(aux ((n:R)-i)).2.1,(aux (i:R)).2.2.1,
      (aux ((n:R)-i)).2.2.1,(aux (n:R)).2.2.2] <;> simp

lemma rowsum (n m t : ℕ) (ht : t < 3) :
    P q (3*n+t) (3*m) = H q n t * P q n m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3 = 3*m+1+1+1 from rfl]
    have h : a q n m t 0 + a q n m t 1 + a q n m t 2 = H q n t := by
      interval_cases t <;> simp [a,H] <;> ring
    unfold P at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show W q (3*n+t) (3*m) = _ from weights q n m t 0 ht (by decide),
        weights q n m t 1 ht (by decide),show W q (3*n+t) (3*m+1+1) = _ from
          weights q n m t 2 ht (by decide)]
    linear_combination W q n m * h

lemma partialSum (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    P q (3*n+t) (3*i+r) = H q n t * P q n i + L q n i t r * W q n i := by
  have e (m j : ℕ) : P q m (j+1) = P q m j + W q m j := sum_range_succ _ _
  have w : W q (3*n+t) (3*i) = a q n i t 0 * W q n i := weights q n i t 0 ht (by decide)
  interval_cases r
  · simp [rowsum q n i t ht,L]
  · rw [e,rowsum q n i t ht,w]; simp [L]
  · change P q _ (3*i+1+1) = _
    rw [e,e,rowsum q n i t ht,w,weights q n i t 1 ht (by decide)]
    simp [L]; ring

structure St where
  i : ℕ
  r : ℕ
  p : R
  b : R
  z : R
  deriving DecidableEq

def st (k : ℕ) : St :=
  ⟨k/3%3,k%3,P q k (k/3),W q k (k/3),W q k (k/3+1)⟩

def go (s : St) (t : ℕ) : St :=
  ⟨s.r,t,H q s.r t*s.p + L q s.r s.i t s.r*s.b,
   a q s.r s.i t s.r*s.b,
   if s.r = 2 then a q s.r ((s.i+1)%3) t 0*s.z else a q s.r s.i t (s.r+1)*s.b⟩

lemma st_go (k t : ℕ) (ht : t < 3) : st q (3*k+t) = go q (st q k) t := by
  let i := k/3
  let r := k%3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hk : 3*i+r = k := by unfold i r; omega
  have h1 : P q (3*k+t) k = H q r t * P q k i + L q r (i%3) t r * W q k i := by
    have h := partialSum q k i t r ht hr
    rw [hk, H_mod, L_mod] at h
    exact h
  have h2 : W q (3*k+t) k = a q r (i%3) t r * W q k i := by
    have h := weights q k i t r ht hr
    rw [hk,a_mod] at h
    exact h
  have h3 : W q (3*k+t) (k+1) =
      if r = 2 then a q r ((i%3+1)%3) t 0*W q k (i+1) else a q r (i%3) t (r+1)*W q k i := by
    split
    · have h := weights q k (i+1) t 0 ht (by decide)
      rw [show 3*(i+1)+0=k+1 by omega,a_mod,show (i+1)%3=(i%3+1)%3 by omega] at h
      exact h
    · have h := weights q k i t (r+1) ht (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,a_mod] at h
      exact h
  unfold st go
  simp only [show (3*k+t)/3=k by omega,show (3*k+t)%3=t by omega]
  rw [h1,h2,h3]

lemma times_nonzero (x y : R) (hx : x^6 = 1) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hy
  calc y = 1*y := (one_mul y).symm
       _ = x^5*(x*y) := by rw [←hx,pow_succ,mul_assoc]
       _ = 0 := by rw [h,mul_zero]

end OddTernary

namespace OddTernary

def heads : List (ℕ × St) :=
  [⟨1,⟨0,1,0,1,1⟩⟩,⟨2,⟨1,1,1,4,0⟩⟩,⟨3,⟨1,1,3,4,0⟩⟩,
   ⟨4,⟨1,1,4,4,0⟩⟩,⟨5,⟨1,1,0,4,0⟩⟩,⟨0,⟨1,1,7,4,0⟩⟩,⟨1,⟨1,1,6,4,0⟩⟩]

lemma head_go (x : ℕ × St) (hx : x ∈ heads) :
    ((x.1+1)%6,go true x.2 1) ∈ heads := by
  revert x
  decide +kernel

def front (s k : ℕ) : Prop :=
  ∃ u d : ℕ, 2*u+1=3^s ∧ (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

def chi (x : R) : ℤ := if x^3 = 1 then 1 else if x^3 = -1 then -1 else 0
lemma chi_mul (x y : R) : chi (x*y) = chi x * chi y := by
  revert x y
  decide
lemma chi_pow (x : R) : chi (x^7) = chi x := by revert x; decide

def V (n i : ℕ) : ℤ := chi (C n i)
def T (n i : ℕ) : ℤ := ∑ j ∈ range i, V n j
def digit (t s : ℕ) : ℤ := if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 2 then 0 else 1)
  else if s = 1 then -1 else 1
def fullDigit (t : ℕ) : ℤ := if t = 1 then 2 else 1
def before (t r : ℕ) : ℤ :=
  if r = 0 then 0 else if r = 1 then digit t 0 else digit t 0 + digit t 1
lemma weight_sign (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    V (3*n+t) (3*i+s) = digit t s * V n i := by
  have hw := weights true n i t s ht hs
  have hh := congrArg chi hw
  rw [chi_mul] at hh
  simp only [W, expn, if_true, chi_pow] at hh
  have ha : chi (a true n i t s) = digit t s := by
    rw [a_mod]
    generalize hn : n%3 = u
    generalize hi : i%3 = v
    have hu : u < 3 := by omega
    have hv : v < 3 := by omega
    interval_cases u <;> interval_cases v <;> interval_cases t <;> interval_cases s <;> decide
  rw [ha] at hh
  exact hh

lemma sign_group (n m t : ℕ) (ht : t < 3) :
    T (3*n+t) (3*m) = fullDigit t * T n m := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [Nat.mul_succ, show 3*m+3 = 3*m+1+1+1 by omega]
    have h : digit t 0 + digit t 1 + digit t 2 = fullDigit t := by
      interval_cases t <;> decide
    unfold T at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show V (3*n+t) (3*m) = _ from weight_sign n m t 0 ht (by decide),
        weight_sign n m t 1 ht (by decide),show V (3*n+t) (3*m+1+1) = _ from
          weight_sign n m t 2 ht (by decide)]
    linear_combination V n m * h

lemma sign_partial (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    T (3*n+t) (3*i+r) = fullDigit t * T n i + before t r * V n i := by
  have e (m j : ℕ) : T m (j+1) = T m j + V m j := sum_range_succ _ _
  have w : V (3*n+t) (3*i) = digit t 0 * V n i := weight_sign n i t 0 ht (by decide)
  interval_cases r
  · simp [sign_group n i t ht,before]
  · rw [e,sign_group n i t ht,w]; simp [before]
  · change T _ (3*i+1+1) = _
    rw [e,e,sign_group n i t ht,w,weight_sign n i t 1 ht (by decide)]
    simp [before]; ring

lemma sign_go (k t : ℕ) (ht : t < 3) :
    T (3*k+t) ((3*k+t)/3) = fullDigit t * T k (k/3) + before t (k%3) * V k (k/3) ∧
    V (3*k+t) ((3*k+t)/3) = digit t (k%3) * V k (k/3) := by
  rw [show (3*k+t)/3=k by omega]
  have h := sign_partial k (k/3) t (k%3) ht (by omega)
  have h' := weight_sign k (k/3) t (k%3) ht (by omega)
  rw [show 3*(k/3)+k%3=k by omega] at h h'
  exact ⟨h,h'⟩

lemma chi_fact (x : R) :
    (chi x = 0 ∧ 3*x = 0) ∨
    ((chi x)^2 = 1 ∧ x^7 = x ∧ 3*(x^7-(chi x:R)) = 0 ∧
       (x^7-(chi x:R))*(x^2-1) = 0 ∧
       (chi x:R)*(x^2-1) = 2*(x^7-(chi x:R))) := by
  revert x
  decide

lemma unit_base {x : R} (hs : (chi x)^2=1) {u : ℕ} (hu : Odd u) :
    x^u = (chi x:R) + u*(x^7-(chi x:R)) := by
  obtain ⟨j,rfl⟩ := hu
  rcases chi_fact x with hz|⟨_,hx,_,hm,ha⟩
  · simp [hz.1] at hs
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, ih, Nat.cast_add (2*j+1) 2, Nat.cast_ofNat]
    linear_combination ha + (↑(2*j+1):R)*hm

lemma unit_lift (x : ℤ) {u : ℕ} (hu : Odd u) (v : ℕ) (hs : (chi (x:R))^2 = 1) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  have hd : (3:ℤ) ∣ x^7-chi (x:R) := by
    have hz : (9:ℤ) ∣ 3*(x^7-chi (x:R)) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rcases chi_fact (x:R) with ht|ht
      · simp [ht.1] at hs
      exact ht.2.2.1
    omega
  induction v with
  | zero =>
    have hz : (9:ℤ) ∣ x^u - (chi (x:R) + (u:ℤ)*(x^7-chi (x:R))) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (unit_base hs hu)
    obtain ⟨b,hb⟩ := hz
    refine ⟨b,?_⟩
    simp only [pow_zero, one_mul]
    linarith only [hb]
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := hd
    let w := (u:ℤ)*d+3*b
    refine ⟨b + chi (x:R)*(3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, hd, pow_succ (3:ℤ)]
    unfold w
    linear_combination (chi (x:R)+9*(3:ℤ)^v*((u:ℤ)*d+3*b))*hs

lemma lift_size {l : ℕ} (hl : 4 ≤ l) (v : ℕ) (hv : 3^v ∣ l) :
    v+2 ≤ l := by
  by_cases hz : v = 0
  · omega
  have hv' : 1 ≤ v := by omega
  have hp : ∀ n : ℕ, 1 ≤ n → n+2 ≤ 3^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  exact le_trans (hp v hv') (Nat.le_of_dvd (by omega) hv)

lemma full_lift (x : ℤ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  rcases chi_fact (x:R) with ⟨hz,hx⟩|hs
  · have hd : (3:ℤ) ∣ x := by
      have h9 : (9:ℤ) ∣ 3*x := by
        rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hx
      omega
    have hv := lift_size hl v (dvd_mul_right _ _)
    obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^(3^v*u) :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^7 :=
      (pow_dvd_pow _ (by decide : 2 ≤ (7:ℕ))).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a-(u:ℤ)*b,?_⟩
    rw [hz,ha,hb,pow_add]
    ring
  · exact unit_lift x hu v hs.1

def J (n j l : ℕ) : ℤ := ∑ i ∈ range j, (n.choose i : ℤ)^l
def Tie (l k : ℕ) : Prop :=
  J (3*k+1) (k+1) l * J (k+1) (k+2) l = J (3*k+1) (k+2) l * J k (k+1) l

lemma liftJ (n j : ℕ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, J n j (3^v*u) = T n j + (3:ℤ)^v *
      ((u:ℤ)*(J n j 7 - T n j)+9*b) := by
  induction j with
  | zero => exact ⟨0,by simp [J,T]⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := full_lift (n.choose j : ℤ) hu hl
    unfold J T at hb ⊢
    simp only [V,C,Int.cast_natCast] at hb hd ⊢
    refine ⟨b+d,?_⟩
    simp only [sum_range_succ,hb,hd]
    ring

lemma unit_mod {u : ℕ} (hu : ¬3 ∣ u) : (u:R)^6 = 1 := by
  have ht : (3:R)*(u:R) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3) (R:=R), ← Nat.cast_mul,
      Ne, ZMod.natCast_eq_zero_iff]
    change ¬ (9:ℕ) ∣ 3*u
    rintro ⟨j,hj⟩
    exact hu ⟨j,by omega⟩
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ ht

lemma front_length {s k : ℕ} (h : front s k) :
    ∃ d : ℕ, 3^(s+1+d) ≤ 2*k ∧ 2*k < 3^(s+1+d+1) ∧
      3^d ≤ 2*k-3^(s+1+d) ∧ 2*k-3^(s+1+d) < 3^(d+1) := by
  obtain ⟨u,d,hu,h₁,h₂⟩ := h
  refine ⟨d,?_⟩
  rw [pow_succ 3 (s+1+d), pow_add, pow_succ 3 s, ← hu, pow_succ 3 d]
  have hp : 0 < 3^d := by positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  have h₀ : (2*u+1)*3*3^d ≤ 2*k := by nlinarith
  have h₃ : (2*u+1)*3*3^d+3^d ≤ 2*k := by nlinarith
  have h₄ : 2*k < (2*u+1)*3*3^d+3^d*3 := by nlinarith
  constructor <;> omega

def Gone (k : ℕ) : Prop := (st true k).b=0 ∧ ((st true k).r=2 → (st true k).z=0)

lemma gone_go {k : ℕ} (h : Gone k) (t : ℕ) (ht : t < 3) :
    Gone (3*k+t) ∧ (st true (3*k+t)).z=0 := by
  unfold Gone
  rw [st_go _ _ _ ht]
  obtain ⟨hb,hz⟩ := h
  by_cases hr : (st true k).r=2
  · simp [go,hr,hb,hz hr]
  · simp [go,hr,hb]

lemma gone_start {k : ℕ} (h : Odd k ∧ k%3=2 ∨ Gone k) (t : ℕ) (ht : t < 3) :
    Odd (3*k+t) ∧ (3*k+t)%3=2 ∨ Gone (3*k+t) := by
  rcases h with ⟨⟨j,hj⟩,hr⟩|hg
  · have hs : (st true k).r=2 := hr
    interval_cases t
    · right
      unfold Gone
      rw [st_go _ _ _ (by decide)]
      simp [go,hs,a]
    · right
      unfold Gone
      rw [st_go _ _ _ (by decide)]
      simp [go,hs,a]
    · exact Or.inl ⟨⟨3*j+2,by omega⟩,by omega⟩
  · exact Or.inr (gone_go hg t ht).1

lemma gone_run (u d k : ℕ) (hu : Odd u)
    (h₁ : (3*u+2)*3^d ≤ k) (h₂ : k < (3*u+3)*3^d) :
    Odd k ∧ k%3=2 ∨ Gone k := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero,mul_one] at h₁ h₂
    obtain ⟨j,hj⟩ := hu
    exact Or.inl ⟨⟨3*j+2,by omega⟩,by omega⟩
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at h₁ h₂
    have hs := gone_start (ih (k/3) (by omega) (by omega)) (k%3) (by omega)
    rwa [show 3*(k/3)+k%3=k by omega] at hs

lemma gone_front {k s : ℕ} (he : Even k) (hs : Odd s) (hf : front s k) : Gone k := by
  obtain ⟨u,d,hu,h₁,h₂⟩ := hf
  obtain ⟨j,hj⟩ := hs
  have hpow : ∀ b : ℕ, ∃ i : ℕ, 3^(2*b+1) = 4*i+3 := by
    intro b
    induction b with
    | zero => exact ⟨0,by decide⟩
    | succ b ih =>
      obtain ⟨i,hi⟩ := ih
      refine ⟨9*i+6,?_⟩
      rw [show 2*(b+1)+1=2*b+1+2 by omega,pow_add,hi]
      ring
  obtain ⟨i,hi⟩ := hpow j
  rw [hj,hi] at hu
  exact (gone_run u d k ⟨i,by omega⟩ h₁ h₂).resolve_left
    (fun h => (Nat.not_even_iff_odd.mpr h.1) he)

lemma boundary_three {k : ℕ} (h : Gone k) : (3:ℤ) ∣ ((3*k+1).choose (k+1):ℤ) := by
  have hz := (gone_go h 1 (by decide)).2
  simp only [st,W,expn,if_true,show (3*k+1)/3=k by omega, C] at hz
  have hd : (9:ℤ) ∣ ((3*k+1).choose (k+1):ℤ)^7 := by
    rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hz
  exact Int.prime_three.dvd_of_dvd_pow ((show (3:ℤ) ∣ 9 by decide).trans hd)
lemma odd_weight_mod {l : ℕ} (ho : Odd l) (x : R) : 3*x^l=3*x := by
  obtain ⟨j,rfl⟩ := ho
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,←mul_assoc,ih]
    exact (show ∀ x : R, 3*x*x^2=3*x by decide) x

lemma odd_sum_mod {l : ℕ} (ho : Odd l) (n : ℕ) :
    (3:R)*(J n (n+1) l:R)=3*2^n := by
  simp only [J,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
  rw [mul_sum]
  simp only [odd_weight_mod ho,←mul_sum,←Nat.cast_sum,Nat.sum_range_choose,
    Nat.cast_pow,Nat.cast_ofNat]

lemma odd_diff_unit {l : ℕ} (ho : Odd l) (k : ℕ) :
    ¬ (3:ℤ) ∣ J (k+1) (k+2) l - J k (k+1) l := by
  rintro ⟨x,hx⟩
  have hz := congrArg (fun y : ℤ => (3:R)*(y:R)) hx
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,mul_sub,odd_sum_mod ho] at hz
  rw [pow_succ,←mul_assoc (3:R) 3,show (3:R)*3=0 by decide,zero_mul] at hz
  have h : (3:R)*2^k ≠ 0 := by
    clear hx hz
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,←mul_assoc,mul_comm]
      exact times_nonzero _ _ (by decide) ih
  apply h
  linear_combination hz

lemma tie_dvd {l k : ℕ} (ho : Odd l) (hb : (3:ℤ) ∣ ((3*k+1).choose (k+1):ℤ))
    (h : Tie l k) : (3:ℤ)^l ∣ J (3*k+1) (k+1) l := by
  apply Int.prime_three.pow_dvd_of_dvd_mul_right l (odd_diff_unit ho k)
  have hh : J (3*k+1) (k+2) l = J (3*k+1) (k+1) l +
      ((3*k+1).choose (k+1):ℤ)^l := sum_range_succ _ _
  rw [mul_sub,h,hh,add_mul,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb l) _

lemma one_lift (y : ℤ) (hy : (3:ℤ) ∣ y-1) (u v : ℕ) :
    ∃ b : ℤ, y^(3^v*u) = 1 + (3:ℤ)^v * ((u:ℤ)*(y-1)+9*b) := by
  obtain ⟨t,ht⟩ := hy
  have he : y = 1+3*t := by omega
  induction v with
  | zero =>
    simp only [pow_zero,one_mul]
    induction u with
    | zero => exact ⟨0,by simp⟩
    | succ u ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨b + (u:ℤ)*t^2 + 3*t*b,?_⟩
      rw [pow_succ,hb,Nat.cast_succ,he]
      ring
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    let w := (u:ℤ)*t+3*b
    refine ⟨b + (3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, ht, pow_succ (3:ℤ)]
    unfold w
    ring

lemma square_unit (x : ℤ) (hx : ¬ (3:ℤ) ∣ x) : (3:ℤ) ∣ x^2 - 1 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
  · refine ⟨(x/3)*(x+1),?_⟩
    have h1 : x-1=3*(x/3) := by omega
    linear_combination (x+1)*h1
  · refine ⟨(x/3+1)*(x-1),?_⟩
    have h1 : x+1=3*(x/3+1) := by omega
    linear_combination (x-1)*h1

lemma derivative_mod {j : ℕ} (hj : 3 ≤ j) (ho : Odd j) (x : R) :
    x^j*(x^2-1)=x^3-x^7 := by
  obtain ⟨i,hi⟩ := ho
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j=3+2*k := ⟨i-1,by omega⟩
  rw [hk]
  clear hj hi hk
  induction k with
  | zero => exact (show ∀ x : R, x^(3+2*0)*(x^2-1)=x^3-x^7 by decide) x
  | succ k ih =>
    rw [show 3+2*(k+1)=3+2*k+2 by omega,pow_add,mul_right_comm,ih]
    exact (show ∀ x : R, (x^3-x^7)*x^2=x^3-x^7 by decide) x

lemma power_lift (x : ℤ) (u v j : ℕ) (hj : 3 ≤ j) (ho : Odd j) (hv : v+2 ≤ j) :
    ∃ b : ℤ, x^(j+2*(3^v*u)) - x^j = (3:ℤ)^v * ((u:ℤ)*(x^3-x^7)+9*b) := by
  by_cases hd : (3:ℤ) ∣ x
  · obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^j :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^3 - x^7 := by
      apply dvd_sub <;>
        exact (pow_dvd_pow _ (by decide)).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a*(x^(2*(3^v*u))-1)-(u:ℤ)*b,?_⟩
    rw [pow_add x,ha,hb,pow_add (3:ℤ)]
    ring
  · obtain ⟨a,ha⟩ := one_lift (x^2) (square_unit x hd) u v
    have hz : (9:ℤ) ∣ x^j*(x^2-1) - (x^3-x^7) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (derivative_mod hj ho _)
    obtain ⟨b,hb⟩ := hz
    refine ⟨x^j*a+(u:ℤ)*b,?_⟩
    rw [pow_add,pow_mul,ha]
    linear_combination ((3:ℤ)^v*(u:ℤ))*hb

lemma sum_lift (n m u v j : ℕ) (hj : 3 ≤ j) (ho : Odd j) (hv : v+2 ≤ j) :
    ∃ b : ℤ, J n m (j+2*(3^v*u)) - J n m j =
      (3:ℤ)^v * ((u:ℤ)*(J n m 3 - J n m 7)+9*b) := by
  induction m with
  | zero => exact ⟨0,by simp [J]⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := power_lift (n.choose m:ℤ) u v j hj ho hv
    refine ⟨a+b,?_⟩
    unfold J at ha ⊢
    simp only [sum_range_succ]
    linear_combination ha + hb
lemma root_congr {n m i j e : ℕ} (hi : 3 ≤ i) (ho : Odd i) (hj : Odd j)
    (hij : i ≤ j) (he : e+1 ≤ i) (hd : (J n m 3:R)-(J n m 7:R) ≠ 0)
    (hp : (3:ℤ)^(e+1) ∣ J n m i) (hq : (3:ℤ)^(e+1) ∣ J n m j) :
    3^e ∣ j-i := by
  by_cases heq : i = j
  · rw [heq,Nat.sub_self]
    exact dvd_zero _
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hj
  obtain ⟨v,u,hu,hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=b-a) (by omega) 3 (by decide)
  have hj' : j=i+2*(3^v*u) := by omega
  by_cases hv : e ≤ v
  · rw [hj',Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hv).trans (dvd_mul_right _ _)) _
  obtain ⟨c,hc⟩ := sum_lift n m u v i hi ⟨a,ha⟩ (by omega)
  have hz : (3:ℤ)^(v+2) ∣ J n m j-J n m i :=
    (pow_dvd_pow _ (show v+2 ≤ e+1 by omega)).trans (dvd_sub hq hp)
  obtain ⟨d,hd'⟩ := hz
  rw [hj',hc,pow_add (3:ℤ),mul_assoc] at hd'
  have ht := mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) hd'
  have hh := congrArg (fun x : ℤ => (x:R)) ht
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,show (3:R)^2=0 by decide,nine,zero_mul,add_zero] at hh
  exact False.elim (times_nonzero _ _ (unit_mod hu) hd hh)

def Ones (s u : ℕ) : Prop :=
  (s%6,st true u) ∈ heads ∧ u%3=1 ∧
  (1<s → (st true u).i=1) ∧ T u (u/3)+1=(2:ℤ)^(s-1) ∧ V u (u/3)=1

lemma ones (s u : ℕ) (hs : 1 ≤ s) (hu : 2*u+1=3^s) : Ones s u := by
  induction s, hs using Nat.le_induction generalizing u with
  | base =>
    obtain rfl : u=1 := by norm_num at hu; omega
    exact ⟨by decide,by decide,by omega,by decide,by decide⟩
  | succ s hs ih =>
    rw [pow_succ] at hu
    let v := u/3
    have hu' : 2*v+1=3^s := by unfold v; omega
    have hv : u=3*v+1 := by unfold v; omega
    obtain ⟨hh,hr,_,hT,hV⟩ := ih v hu'
    have hg := head_go _ hh
    change ((s%6+1)%6,go true (st true v) 1) ∈ heads at hg
    have hj := sign_go v 1 (by decide)
    rw [hr,hV] at hj
    rw [hv]
    unfold Ones
    rw [st_go _ _ _ (by decide)]
    refine ⟨?_,by omega,fun _ => hr,?_,?_⟩
    · rwa [show (s+1)%6=(s%6+1)%6 by omega]
    · rw [hj.1,show s+1-1=s-1+1 by omega,pow_succ,← hT]
      norm_num [fullDigit,before,digit]
      ring
    · exact hj.2.trans (by decide)

def seed (s : ℕ) : R := if s%6=1 then 1 else 7
def LongTwo (k s : ℕ) : Prop := k%3=2 ∧ (st true k).p=seed s ∧
  (st true k).b=2 ∧ T k (k/3)=(2:ℤ)^(s-1) ∧ V k (k/3) = -1

lemma long_start {s u : ℕ} (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) (hu : 2*u+1=3^s) :
    LongTwo (3*u+2) s := by
  obtain ⟨hh,hr,hi,hT,hV⟩ := ones s u (by omega) hu
  have hh' : (go true (st true u) 2).p=seed s ∧ (go true (st true u) 2).b=2 := by
    have hc : ∀ x ∈ heads, (x.1=1 ∨ x.1=3) → x.2.i=1 →
        (go true x.2 2).p=(if x.1=1 then 1 else 7) ∧ (go true x.2 2).b=2 := by decide +kernel
    exact hc (s%6,st true u) hh hs' (hi (by omega))
  have hj := sign_go u 2 (by decide)
  rw [hr,hV] at hj
  unfold LongTwo
  rw [st_go _ _ _ (by decide)]
  refine ⟨by omega,hh'.1,hh'.2,?_,hj.2.trans (by decide)⟩
  rw [hj.1,← hT]
  simp [fullDigit,before,digit]

def LongDead (k s : ℕ) : Prop :=
  ∃ w : ℤ, (w:R)^6=1 ∧ (st true k).p=(seed s+2)*(w:R) ∧ (st true k).b=0 ∧
    T k (k/3)=w*((2:ℤ)^(s-1)-1) ∧ V k (k/3)=0

lemma long_mod (s : ℕ) (u : St) (hr : u.r=2) (hi : u.i<3) (hp : u.p=seed s) (hb : u.b=2) :
    (go true u 2).p=seed s ∧ (go true u 2).b=2 ∧
    (go true u 0).p=seed s+2 ∧ (go true u 0).b=0 ∧
    (go true u 1).p=(seed s+2)*2 ∧ (go true u 1).b=0 := by
  simp only [go,hr,hp,hb]
  generalize u.i=i at hi ⊢
  unfold seed
  split <;> interval_cases i <;> decide

lemma long_step {k s t : ℕ} (h : LongTwo k s) (ht : t<3) :
    LongTwo (3*k+t) s ∨ LongDead (3*k+t) s := by
  obtain ⟨hr,hp,hb,hT,hV⟩ := h
  obtain ⟨h₂,h₂',h₀,h₀',h₁,h₁'⟩ :=
    long_mod s (st true k) hr (Nat.mod_lt _ (by decide)) hp hb
  have hj := sign_go k t ht
  rw [hr,hT,hV] at hj
  interval_cases t
  · right
    refine ⟨1,by decide,?_,?_,?_,hj.2.trans (by decide)⟩
    · rw [st_go _ _ _ (by decide),h₀]; simp
    · rw [st_go _ _ _ (by decide),h₀']
    · rw [hj.1]; norm_num [fullDigit,before,digit]; ring
  · right
    refine ⟨2,by decide,?_,?_,?_,hj.2.trans (by decide)⟩
    · rw [st_go _ _ _ (by decide),h₁]; simp
    · rw [st_go _ _ _ (by decide),h₁']
    · rw [hj.1]; norm_num [fullDigit,before,digit]; ring
  · left
    unfold LongTwo
    rw [st_go _ _ _ (by decide)]
    refine ⟨by omega,h₂,h₂',?_,hj.2.trans (by decide)⟩
    rw [hj.1]
    simp [fullDigit,before,digit]

lemma H_factor (s k t : ℕ) (ht : t<3) :
    H true (k%3) t * (seed s+2) = (seed s+2)*(fullDigit t : R) ∧ (fullDigit t : R)^6=1 := by
  generalize h : k%3=i
  have hi : i<3 := by omega
  unfold seed
  split <;> interval_cases i <;> interval_cases t <;> decide

lemma dead_step {k s t : ℕ} (h : LongDead k s) (ht : t<3) : LongDead (3*k+t) s := by
  obtain ⟨w,hw,hp,hb,hT,hV⟩ := h
  have hj := sign_go k t ht
  rw [hT,hV] at hj
  obtain ⟨hf,hf'⟩ := H_factor s k t ht
  refine ⟨fullDigit t*w,?_,?_,?_,?_,?_⟩
  · rw [Int.cast_mul,mul_pow,hf',hw,one_mul]
  · rw [st_go _ _ _ ht]
    simp only [go,hp,hb,mul_zero,add_zero,Int.cast_mul,← mul_assoc]
    exact congrArg (· * (w:R)) hf
  · rw [st_go _ _ _ ht]; simp [go,hb]
  · rw [hj.1,mul_zero,add_zero,mul_assoc]
  · rw [hj.2,mul_zero]

lemma long_run {k s : ℕ} (hf : front s k) (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) :
    LongTwo k s ∨ LongDead k s := by
  obtain ⟨u,d,hu,h₁,h₂⟩ := hf
  induction d generalizing k with
  | zero =>
    rw [pow_zero,mul_one] at h₁ h₂
    rw [show k=3*u+2 by omega]
    exact Or.inl (long_start hs hs' hu)
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at h₁ h₂
    have hz := ih (k:=k/3) (by omega) (by omega)
    rw [show k = 3*(k/3)+k%3 by omega]
    rcases hz with h|h
    · exact long_step h (by omega)
    · exact Or.inr (dead_step h (by omega))

lemma J7_mod (n j : ℕ) : (J n j 7 : R) = P true n j := by
  simp only [J,P,W,C,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
  rfl

lemma long_data {k s : ℕ} (hf : front s k) (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) :
    ∃ w : ℤ, (w:R)^6=1 ∧
      (J (3*k+1) (k+1) 7:R)=(seed s+2)*(w:R) ∧ T (3*k+1) (k+1)=w*((2:ℤ)^(s-1)-1) := by
  have h : LongDead (3*k+1) s := by
    rcases long_run hf hs hs' with h|h
    · exact (long_step (t:=1) h (by decide)).resolve_left (fun hw => by have := hw.1; omega)
    · exact dead_step h (by decide)
  obtain ⟨w,hw,hp,hb,hT,hV⟩ := h
  simp only [st,show (3*k+1)/3=k by omega] at hp hb hT hV
  refine ⟨w,hw,?_,?_⟩
  · rw [J7_mod,show P true (3*k+1) (k+1)=P true (3*k+1) k + W true (3*k+1) k
      from sum_range_succ _ _,hp,hb,add_zero]
  · rw [show T (3*k+1) (k+1)=T (3*k+1) k + V (3*k+1) k
      from sum_range_succ _ _,hT,hV,add_zero]

lemma cast_sign (n m : ℕ) : (J n m 3:R) = (T n m:R) := by
  have h : ∀ x : R, x^3=(chi x:R) := by decide
  simp only [J,T,V,C,Int.cast_sum,Int.cast_pow,Int.cast_natCast,h]

lemma deriv {k s : ℕ} (hf : front s k) (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) :
    (J (3*k+1) (k+1) 3:R) - (J (3*k+1) (k+1) 7:R) ≠ 0 := by
  obtain ⟨w,hw,h7,hT⟩ := long_data hf hs hs'
  rw [cast_sign,hT,Int.cast_mul,Int.cast_sub,Int.cast_one,
    Int.cast_pow,Int.cast_ofNat,h7,mul_comm (seed s+2),← mul_sub]
  apply times_nonzero _ _ hw
  rcases hs' with h|h
  · rw [show s-1=6*(s/6) by omega,pow_mul,show (2:R)^6=1 by decide,one_pow]
    simp only [seed,h,if_true]
    decide
  · rw [show s-1=6*(s/6)+2 by omega,pow_add,pow_mul,show (2:R)^6=1 by decide,one_pow]
    simp only [seed,h]
    decide

lemma four_order (v a : ℕ) (h : (3:ℤ)^(v+2) ∣ (4:ℤ)^a-1) : 3^(v+1) ∣ a := by
  by_cases hz : a=0
  · rw [hz]; exact dvd_zero _
  obtain ⟨e,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz 3 (by decide)
  by_cases he : v+1 ≤ e
  · exact (pow_dvd_pow _ he).trans (dvd_mul_right _ _)
  obtain ⟨c,hc⟩ := one_lift 4 (by decide) b e
  obtain ⟨d,hd⟩ := (pow_dvd_pow _ (show e+2 ≤ v+2 by omega)).trans h
  rw [hc,add_sub_cancel_left,pow_add (3:ℤ),mul_assoc] at hd
  have ht := mul_left_cancel₀ (by positivity : (3:ℤ)^e ≠ 0) hd
  have hh := congrArg (fun x : ℤ => (x:R)) ht
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,show (3:R)^2=0 by decide,nine,zero_mul,add_zero] at hh
  exact False.elim (times_nonzero _ _ (unit_mod hb) (by decide : (4:R)-1 ≠ 0) hh)

lemma signed_congruence {n m v u a : ℕ} {w : ℤ} (hu : Odd u) (ha : 3 ∣ a)
    (hw : (w:R)^6=1) (hT : T n m=w*((4:ℤ)^a-1))
    (h7 : (J n m 7:R)=3*(w:R)) (hl : 4 ≤ 3^v*u)
    (hp : (3:ℤ)^(3^v*u) ∣ J n m (3^v*u)) : 3^(v+1) ∣ a+3^v*u := by
  obtain ⟨b,hb⟩ : (9:ℤ) ∣ J n m 7-3*w := by
    rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h7
  obtain ⟨f,hf⟩ : (9:ℤ) ∣ (4:ℤ)^a-1 := by
    rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    obtain ⟨j,rfl⟩ := ha
    rw [pow_mul,show (4:R)^3=1 by decide,one_pow,sub_self]
  obtain ⟨c,hc⟩ := liftJ n m hu hl
  obtain ⟨d,hd⟩ := one_lift 4 (by decide) u v
  have hw' : ¬ (3:ℤ) ∣ w := by
    rintro ⟨x,hx⟩
    rw [hx,Int.cast_mul,Int.cast_ofNat] at hw
    exact (show ∀ x : R, (3*x)^6 ≠ 1 by decide) _ hw
  apply four_order
  apply Int.prime_three.pow_dvd_of_dvd_mul_left _ hw'
  have he : J n m (3^v*u) = w*((4:ℤ)^(a+3^v*u)-1) +
      (3:ℤ)^(v+2) * (b*(u:ℤ)+c-4*w*u*f-d*w*4^a) := by
    rw [hc,hT,pow_add (4:ℤ),hd,pow_add (3:ℤ)]
    linear_combination ((3:ℤ)^v*(u:ℤ))*hb - ((3:ℤ)^v*4*w*(u:ℤ))*hf
  have hh := (pow_dvd_pow _ (lift_size hl v (dvd_mul_right _ _))).trans hp
  rw [he] at hh
  exact (dvd_add_left (dvd_mul_right _ _)).mp hh

lemma fast_gap (l : ℕ) (hl : 7 ≤ l) : 6*l^2+4 < 3^(l-1) := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [show l+1-1=l-1+1 by omega,pow_succ 3 (l-1)]
    nlinarith

lemma unique {n m k i j : ℕ} (hi : 7 ≤ i) (hj : 7 ≤ j)
    (hoi : Odd i) (hoj : Odd j)
    (hki : k+1 < 2*i^2) (hkj : k+1 < 2*j^2)
    (hik : 3*i < 5*(k+1)) (hjk : 3*j < 5*(k+1))
    (hdi : (3:ℤ)^i ∣ J n m i) (hdj : (3:ℤ)^j ∣ J n m j)
    (hd : (J n m 3:R)-(J n m 7:R) ≠ 0) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have h1 := Nat.le_of_dvd (show 0 < j - i by omega)
      (root_congr (e:=i-1) (by omega) hoi hoj h.le (by omega) hd
        ((pow_dvd_pow _ (by omega)).trans hdi) ((pow_dvd_pow _ (by omega)).trans hdj))
    have h2 := fast_gap i hi
    omega
  · exact h
  · have h1 := Nat.le_of_dvd (show 0 < i - j by omega)
      (root_congr (e:=j-1) (by omega) hoj hoi h.le (by omega) hd
        ((pow_dvd_pow _ (by omega)).trans hdj) ((pow_dvd_pow _ (by omega)).trans hdi))
    have h2 := fast_gap j hj
    omega

lemma triple_condition {k l s : ℕ} (hl : 7 ≤ l) (ho : Odd l)
    (hs : 3 ≤ s) (hr : s%6 + l%6 = 4) (hf : front s k)
    (hk : k+1 < 2*l^2) (hp : (3:ℤ)^l ∣ J (3*k+1) (k+1) l)
    (v : ℕ) (hv : 1 ≤ v) (hvl : 3^v ∣ l) :
    3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l := by
  have h3 : 3 ∣ l := by simpa only [pow_one] using (pow_dvd_pow 3 hv).trans hvl
  have hs' : s%6=1 := by obtain ⟨j,hj⟩ := ho; omega
  obtain ⟨w,hw,h7,hT⟩ := long_data hf hs (Or.inl hs')
  rw [show seed s+2=3 by unfold seed; rw [hs']; decide] at h7
  let a := (s-1)/2
  have ha : 2*a+1=s := by unfold a; omega
  have hh : (2:ℤ)^(s-1)=4^a := by
    rw [show (4:ℤ)=2^2 by norm_num,←pow_mul,show 2*a=s-1 by omega]
  rw [hh] at hT
  have h : 3^(v+1) ∣ a+l := by
    obtain ⟨u,rfl⟩ := hvl
    have hu : Odd u := by
      by_contra h'
      exact (Nat.not_even_iff_odd.mpr ho) ((Nat.not_odd_iff_even.mp h').mul_left (3^v))
    exact signed_congruence hu (by omega) hw hT h7 (by omega) hp
  have h1 : 3^v ≤ a := by
    have hd : 3^v ∣ a+l := (pow_dvd_pow _ (Nat.le_succ v)).trans h
    apply Nat.le_of_dvd (by omega)
    exact (Nat.dvd_add_left hvl).mp hd
  refine ⟨h,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) h1) ?_⟩
  obtain ⟨d,hd,_⟩ := front_length hf
  have h2 := (Nat.pow_le_pow_right (show 0<3 by decide) (show 2*a+2 ≤ s+1+d by omega)).trans hd
  rw [pow_add, Nat.mul_comm 2 a, pow_mul (3:ℕ) a 2,show (3:ℕ)^2=9 by decide] at h2
  by_contra hn
  have h3' := Nat.pow_le_pow_left (le_of_not_gt hn) 2
  omega

end OddTernary

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro l k s u d hl _hk he ho hs hr hu ha hb ht
  have hf : OddTernary.front s k := ⟨u,d,hu,ha,hb⟩
  have h41 : 41 ≤ k := by
    obtain ⟨b,h,_⟩ := OddTernary.front_length hf
    have hh : 81 ≤ 2*k := (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 4 ≤ s+1+b by omega)).trans h
    omega
  have hm : s%6=1 ∨ s%6=3 := by obtain ⟨j,hj⟩ := ho; omega
  have h7 : 7 ≤ l := by obtain ⟨j,hj⟩ := ho; omega
  have hlo : k+1 < 2*l^2 := by
    by_contra hn
    exact (ne_of_gt (GPOuter.outer_descent (k:=k) (l:=l) ⟨h7,le_of_not_gt hn⟩)) ht
  have hhi : 3*l < 5*(k+1) := by
    by_contra hn
    exact (ne_of_lt (GPOuter.high_ascent h41 he (le_of_not_gt hn))) ht
  have hv : OddTernary.Tie l k := by
    unfold OddTernary.Tie OddTernary.J
    exact_mod_cast ht
  have hd := OddTernary.boundary_three
    (OddTernary.gone_front he ⟨s/2,by omega⟩ hf)
  have hp := OddTernary.tie_dvd ho hd hv
  refine ⟨h7,hlo,hhi,?_,?_,OddTernary.triple_condition h7 ho hs hr hf hlo hp⟩
  · unfold OddTernary.J at hp
    exact_mod_cast hp
  · intro j hj hoj hkj hjk hq
    apply OddTernary.unique hj h7 hoj ho hkj hlo hjk hhi _ hp
      (OddTernary.deriv hf hs hm)
    unfold OddTernary.J
    exact_mod_cast hq

