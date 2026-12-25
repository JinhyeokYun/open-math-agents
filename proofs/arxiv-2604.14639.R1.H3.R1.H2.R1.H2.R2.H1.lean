import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2
import Mathlib

/-!
# The decreasing part of the right boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Write u=am−(2a+1)r. For every integer weight a≥5 we obtain strict
decrease when l≥2 and l*u≤a. We also exclude all ties at l=2 in
the right boundary, with no restriction on u beyond the first digit
and the official location hypothesis.

Scott Schubr, *Location and uniqueness of the maximum in generalized
Glasby–Paseman sequences*, edition 7, Lemma 2.2 gives the denominator
comparison also derived here by summing tangents. The square case was
proved in Theorem 6.1 of that source and formalized by DoyeonKim3604
in the sibling reduction R1, PR #263547. The discrete square identity and
first-moment comparison here yield a finite proof at the relevant row.
-/

namespace RightWindow

noncomputable def row (a : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * a^i

noncomputable def prev (a : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => row a r i

private lemma pascal (a : ℝ) (r i : ℕ) :
    row a (r+1) i = row a r i + a*prev a r i := by
  cases i with
  | zero => simp [row, prev]
  | succ i =>
    simp only [row, prev, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

noncomputable def pref (a : ℝ) (m l r : ℕ) :=
  ∑ i ∈ Finset.range (r+1), (row a m i)^l

lemma pref_pos (a : ℝ) (m l r : ℕ) (ha : 0 < a) : 0 < pref a m l r := by
  apply Finset.sum_pos'
  · intro i _
    unfold row
    positivity
  exact ⟨0,Finset.mem_range.mpr (by omega),by simp [row]⟩

private lemma row_link (a : ℝ) (m i : ℕ) (hi : i ≤ m+1) :
    a*((m:ℝ)+1-i)*prev a m i = (i:ℝ)*row a m i := by
  cases i with
  | zero => simp [prev]
  | succ n =>
    have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq m n)
    simp only [Nat.cast_mul,Nat.cast_sub (show n ≤ m by omega),Nat.cast_add,Nat.cast_one] at h
    simp only [prev,row,Nat.cast_succ,pow_succ]
    linear_combination -(a*a^n)*h

private lemma row_step (a R : ℝ) (m r i l : ℕ) (hr : r < m) (hi : i ≤ r)
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r) (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) :
    R ^ l * (prev a m i)^l ≤ (row a m i)^l ∧
    (1-(2*l/((r:ℝ)+1))*((r:ℝ)+1-i))*(row a m i)^l ≤ R ^ l*(prev a m i)^l := by
  let s := (r:ℝ)+1
  let y := (m:ℝ)-r
  let j := s-i
  have hs : 0 < s := by unfold s; positivity
  have hj : 0 ≤ j := by unfold j s; linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]
  have hy : s ≤ y := hm
  have hh : R*s=a*y := he
  have hl : a*(y+j)*prev a m i = i*row a m i := by
    rw [show y+j=(m:ℝ)+1-i by unfold y j s; ring]
    exact row_link a m i (by omega)
  have yp : 0 < y := by linarith
  have den : 0 < s*(y+j) := by positivity
  let u := (i:ℝ)*y/(s*(y+j))
  have ei : s = (i:ℝ)+j := by unfold j; ring
  have u0 : 0 ≤ u := by unfold u; positivity
  have u1 : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ den]
    nlinarith
  have u2 : 1-2*j/s ≤ u := by
    unfold u
    rw [le_div_iff₀ den]
    have E : (1-2*j/s)*(s*(y+j)) = (s-2*j)*(y+j) := by field_simp
    rw [E]
    nlinarith [mul_le_mul_of_nonneg_right hy hj]
  have eq : R * prev a m i = u * row a m i := by
    unfold u
    rw [div_mul_eq_mul_div,eq_div_iff den.ne']
    linear_combination ((y+j)*prev a m i)*hh + y*hl
  rw [← mul_pow,eq,mul_pow]
  have pos : 0 ≤ (row a m i)^l := by unfold row; positivity
  refine ⟨mul_le_of_le_one_left pos (pow_le_one₀ u0 u1), ?_⟩
  apply mul_le_mul_of_nonneg_right _ pos
  have hb := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) l
  rw [show 1+(u-1)=u by ring] at hb
  apply le_trans _ hb
  change 1 - 2*l/s*j ≤ 1+(l:ℝ)*(u-1)
  have em : 2*(l:ℝ)/s*j=l*(2*j/s) := by ring
  rw [em]
  linarith [mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α:=ℝ) l)]

private lemma edge (a R : ℝ) (m r : ℕ) (hr : r ≤ m) (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) :
    row a m (r+1) = R*row a m r := by
  have h := row_link a m (r+1) (by omega)
  simp only [prev,Nat.cast_succ,add_sub_add_right_eq_sub] at h
  apply mul_left_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
  linear_combination -h - (row a m r)*he

private lemma combine (B X M Y c : ℝ) (hc : 0 ≤ c) (hB : 5 ≤ B)
    (hM : B*(M-X) ≤ M) (hT : X-c*M ≤ B*(X-Y)) (hX : 0 ≤ X) :
    X+B*Y ≤ (B+5/4*c)*X := by
  have hmx : M ≤ 5/4*X := by
    rcases le_total M X with h|h
    · linarith
    · linarith [mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr h)]
  linarith [mul_le_mul_of_nonneg_left hmx hc]

private lemma prev_sum (a : ℝ) (m r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ Finset.range (r+1), (prev a m i)^l) = pref a m l r - (row a m r)^l := by
  unfold pref
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => (row a m i)^l) r]
  simp [prev, zero_pow hl.ne']

noncomputable def moment (a : ℝ) (m l r : ℕ) :=
  ∑ i ∈ Finset.range (r+1), ((r:ℝ)+1-i)*(row a m i)^l

private lemma prev_moment (a : ℝ) (m r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ Finset.range (r+1), ((r:ℝ)+1-i)*(prev a m i)^l) =
      moment a m l r - pref a m l r := by
  unfold moment pref
  rw [Finset.sum_range_succ',← Finset.sum_sub_distrib,Finset.sum_range_succ _ r]
  simp only [prev,Nat.cast_succ,zero_pow hl.ne',mul_zero,add_zero]
  rw [show ((r:ℝ)+1-r)*(row a m r)^l - (row a m r)^l=0 by ring,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem numerator_growth (a R : ℝ) (m r l : ℕ) (hl : 2 ≤ l) (hr : r < m)
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r)
    (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) (hg : 3 ≤ R) :
    pref a m l (r+1) ≤ (R^l + 5*l/(2*((r:ℝ)+1))) * pref a m l r := by
  let B := R ^ l
  let c := 2*(l:ℝ)/((r:ℝ)+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hB : 5 ≤ B := by
    calc (5:ℝ) ≤ 3^2 := by norm_num
      _ ≤ 3^l := pow_le_pow_right₀ (by norm_num) hl
      _ ≤ B := pow_le_pow_left₀ (by norm_num) hg l
  have hx : 0 < pref a m l r := by
    unfold pref
    apply Finset.sum_pos
    · intro i hi
      have h := Nat.choose_pos ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hr.le)
      unfold row
      positivity
    · exact Finset.nonempty_range_add_one
  have hu : B*(moment a m l r - pref a m l r) ≤ moment a m l r := by
    rw [← prev_moment a m r l (by omega),Finset.mul_sum]
    unfold moment
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h : (i:ℝ) ≤ r := by exact_mod_cast hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (row_step a R m r i l hr hj ha hm he).1 (by linarith)
  have hw : pref a m l r - c*moment a m l r ≤ B*(pref a m l r - (row a m r)^l) := by
    rw [← prev_sum a m r l (by omega)]
    unfold pref moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [←mul_assoc, ← one_sub_mul]
    exact (row_step a R m r i l hr hj ha hm he).2
  have hh := combine B (pref a m l r) (moment a m l r) ((row a m r)^l) c hc hB hu hw hx.le
  have hsum : pref a m l (r+1) = pref a m l r + B*(row a m r)^l := by
    unfold pref B
    rw [Finset.sum_range_succ,edge a R m r hr.le he,mul_pow]
  rw [hsum]
  rw [show 5/4*c=5*(l:ℝ)/(2*((r:ℝ)+1)) by unfold c; field_simp; ring] at hh
  exact hh

/-- A power tangent at a prescribed lower mean. -/
private lemma power_tangent (x h : ℝ) (n : ℕ) (hx : 0 ≤ x) (hh : 0 < h) :
    (1+(n:ℝ)*(x/h-1))*h^n ≤ x^n := by
  have t := one_add_mul_le_pow (show -2 ≤ x/h-1 by linarith [div_nonneg hx hh.le]) n
  rw [show 1+(x/h-1)=x/h by ring, div_pow] at t
  exact (le_div_iff₀ (pow_pos hh _)).mp t

private lemma jensen (x y h a : ℝ) (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h)
    (ha : 0 < a) (hxy : (a+1)*h ≤ x + a*y) :
    (a+1)*h^n ≤ x^n + a*y^n := by
  have e : 0 ≤ x/h + a*(y/h) - (a+1) := by
    rw [sub_nonneg, ← mul_div_assoc,← add_div,le_div_iff₀ hh]
    exact hxy
  have w := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) e) (pow_pos hh n).le
  linarith only [w, power_tangent x h n hx hh,
    mul_le_mul_of_nonneg_left (power_tangent y h n hy hh) ha.le]

private lemma jensen_ratios (a s i : ℝ) (n : ℕ) (ha : 0 < a)
    (hs : 0 < s) (hi : 0 ≤ i) (hi' : i < s) :
    (a+1)*((a+1)*s/(s+1))^n ≤ (s/(s-i))^n + a*(a*s/(i+1))^n := by
  have hd : 0 < s-i := by linarith
  apply jensen _ _ _ _ n (by positivity) (by positivity) (by positivity) ha
  field_simp
  nlinarith [sq_nonneg ((i+1)-a*(s-i)), mul_nonneg hs.le (sq_nonneg ((i+1)-a*(s-i)))]

private lemma higher (a : ℝ) (r i : ℕ) (hi : i ≤ r) :
    row a (r+1) i = (((r:ℝ)+1)/(r+1-i))*row a r i ∧
    row a (r+1) (i+1) = (a*((r:ℝ)+1)/(i+1))*row a r i := by
  have hri : (i:ℝ) ≤ r := by exact_mod_cast hi
  constructor
  · have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq r i)
    simp only [Nat.cast_mul, Nat.cast_sub (show i ≤ r+1 by omega), Nat.cast_add, Nat.cast_one] at h
    have hd : 0 < (r:ℝ)+1-i := by linarith
    rw [div_mul_eq_mul_div,eq_div_iff hd.ne']
    unfold row
    linear_combination -(a^i)*h
  · have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.add_one_mul_choose_eq r i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (i:ℝ)+1 ≠ 0)]
    unfold row
    rw [pow_succ]
    linear_combination -(a*a^i)*h

private lemma rearrange (a : ℝ) (n r : ℕ) :
    pref a (r+1) (n+1) (r+1) =
      ∑ i ∈ Finset.range (r+1), row a r i *
        ((row a (r+1) i)^n + a*(row a (r+1) (i+1))^n) := by
  have ea (i : ℕ) :
      (row a (r+1) i)^(n+1) =
        row a r i*(row a (r+1) i)^n + a*prev a r i*(row a (r+1) i)^n := by
    rw [pow_succ', ← add_mul, ← pascal]
  unfold pref
  simp_rw [ea]
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ (fun i => row a r i*(row a (r+1) i)^n),
    Finset.sum_range_succ' (fun i => a*prev a r i*(row a (r+1) i)^n)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [hz,prev,zero_mul,mul_zero,add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem denominator_growth (a : ℝ) (n r : ℕ) (ha : 0 < a) :
    (a+1)*((a+1)*((r:ℝ)+1)/(r+1+1))^n * pref a r (n+1) r ≤
      pref a (r+1) (n+1) (r+1) := by
  rw [rearrange,pref,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h' : (i:ℝ) < (r:ℝ)+1 := by exact_mod_cast Finset.mem_range.mp hi
  obtain ⟨e,f⟩ := higher a r i h
  have bound := jensen_ratios a (r+1) i n ha (by positivity) (by positivity) h'
  have hp : 0 ≤ (row a r i)^(n+1) := by unfold row; positivity
  rw [e,f,mul_pow,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right bound hp)
  exact le_of_eq (by rw [pow_succ];ring)

private lemma reserve (R : ℝ) (l : ℕ) (hr : 5 < R) (hl : 2 ≤ l) :
    5*(l:ℝ)/2 < R^(l-1) := by
  induction l,hl using Nat.le_induction with
  | base => norm_num; exact hr
  | succ n hn ih =>
    rw [show n+1-1=n-1+1 by omega,pow_succ]
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [mul_lt_mul_of_pos_right ih (show 0 < R by linarith)]

private lemma ratio_gap (b R s : ℝ) (l : ℕ) (hb : 0 < b) (hr : 5 < R) (hs : 0 < s)
    (hl : 2 ≤ l) (hc : 1 ≤ (l:ℝ)*s*(b-R) - (l-1)*b) :
    R^l + 5*l/(2*s) < b*(b*s/(s+1))^(l-1) := by
  have hr0 : 0 < R := by linarith
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hrb : R ≤ b := by
    by_contra! h
    have : (l:ℝ)*s*(b-R) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    nlinarith
  let h := b*s/(s+1)
  have hp : 0 < h := by unfold h; positivity
  have he : (s+1)*h=b*s := by unfold h; field_simp
  have ht : (R+(l:ℝ)*(h-R))*R^(l-1) ≤ h^l := by
    have ht := power_tangent h R l hp.le hr0
    apply le_trans _ ht
    rw [show R^l=R*R^(l-1) by rw [←pow_succ',show l-1+1=l by omega]]
    exact le_of_eq (by field_simp)
  have hv : s*R + 1 ≤ (s+1)*(R+(l:ℝ)*(h-R)) := by
    linarith only [hc,mul_le_mul_of_nonneg_left hrb (by linarith : 0 ≤ (l:ℝ)-1),
      congrArg (fun x : ℝ => (l:ℝ)*x) he]
  apply lt_of_mul_lt_mul_left _ hs.le
  calc s*(R^l+5*l/(2*s)) = s*R*R^(l-1) + 5*l/2 := by
         rw [show R^l=R*R^(l-1) by rw [←pow_succ',show l-1+1=l by omega]]
         field_simp
    _ < s*R*R^(l-1) + R^(l-1) := add_lt_add_right (reserve R l hr hl) _
    _ = (s*R+1)*R^(l-1) := by ring
    _ ≤ (s+1)*((R+(l:ℝ)*(h-R))*R^(l-1)) :=
      by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ (s+1)*h^l := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = s*(b*(b*s/(s+1))^(l-1)) := by
      rw [show h^l=h*h^(l-1) by rw [←pow_succ',show l-1+1=l by omega],
        ←mul_assoc,he]
      unfold h
      ring

/-- The right half of the location window, plus an extra interval
of length a/l above the line am = (2a+1)r. -/
theorem descent (a l m r : ℕ) (ha : 5 ≤ a) (hl : 2 ≤ l) (hm : 2*r+2 ≤ m)
    (hc : l*(a*m) ≤ l*((2*a+1)*r)+a) :
    pref a m l (r+1) / pref a (r+1) l (r+1) < pref a m l r / pref a r l r := by
  let s := (r:ℝ)+1
  let A := (a:ℝ)
  let R := A*((m:ℝ)-r)/s
  have hs : 0 < s := by unfold s; positivity
  have ha' : 5 ≤ A := by unfold A; exact_mod_cast ha
  have hA : 0 < A := by linarith
  have hM : s < (m:ℝ)-r := by
    unfold s
    linarith [show (2:ℝ)*r+2 ≤ m by exact_mod_cast hm]
  have he : R*s=A*((m:ℝ)-r) := div_mul_cancel₀ _ hs.ne'
  have hr : 5 < R := by
    apply lt_of_mul_lt_mul_right _ hs.le
    rw [he]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha' hs.le)
      (mul_lt_mul_of_pos_left hM hA)
  have hc' : 1 ≤ (l:ℝ)*s*(A+1-R) - (l-1)*(A+1) := by
    have hu : (l:ℝ)*(A*m) ≤ l*((2*A+1)*r)+A := by unfold A; exact_mod_cast hc
    unfold s at he ⊢
    linarith only [hu,congrArg (fun x : ℝ => (l:ℝ)*x) he]
  have K := numerator_growth A R m r l hl (by omega) hA hM.le he (by linarith)
  have H := denominator_growth A (l-1) r hA
  rw [show l-1+1=l by omega] at H
  have hgap := ratio_gap (A+1) R s l (by linarith) hr hs hl hc'
  let T := (A+1)*((A+1)*s/(s+1))^(l-1)
  have H' : pref A m l (r+1) < T*pref A m l r :=
    lt_of_le_of_lt K (mul_lt_mul_of_pos_right hgap (pref_pos _ _ _ _ hA))
  apply (div_lt_div_iff₀ (pref_pos _ _ _ _ hA) (pref_pos _ _ _ _ hA)).mpr
  calc _ < T*pref A m l r*pref A r l r := mul_lt_mul_of_pos_right H' (pref_pos _ _ _ _ hA)
    _ = pref A m l r*(T*pref A r l r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (pref_pos _ _ _ _ hA).le

/-- At exponent two the discrete integration by parts reduces to
a single square at each edge. -/
private lemma pair_square (a s i x y : ℝ) (ha : 1 ≤ a) (hi : i ≤ s)
    (he : a*(s-i)*y=i*x) :
    ((a+1)*s-a*(a*(s-i)-i))*x^2+(a*(a+1)*s+a*(a*(s-i)-i))*y^2 ≤ s*(x+a*y)^2 := by
  have h : 0 ≤ a*(a-1)*(s-i)*(x-y)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (sq_nonneg _)
  linear_combination h - 2*a*(x-y)*he

theorem square_growth (a : ℝ) (r : ℕ) (ha : 1 ≤ a) :
    ((a+1)^2*((r:ℝ)+1)-a*(a+1))*pref a r 2 r ≤ ((r:ℝ)+1)*pref a (r+1) 2 (r+1) := by
  let s := (r:ℝ)+1
  let c := fun i : ℕ => a*(s-i)-i
  let f := fun i : ℕ => ((a+1)*s-a*c i)*(row a r i)^2
  let g := fun i : ℕ => (a*(a+1)*s+a*c i)*(prev a r i)^2
  have he : (∑ i ∈ Finset.range (r+2), (f i + g i)) =
      ((a+1)^2*((r:ℝ)+1)-a*(a+1))*pref a r 2 r := by
    rw [Finset.sum_add_distrib,Finset.sum_range_succ f,Finset.sum_range_succ' g]
    have hf : f (r+1)=0 := by simp [f,row]
    have hg : g 0=0 := by simp [g,prev]
    rw [hf,hg,add_zero,add_zero,←Finset.sum_add_distrib,pref,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,g,c,s,prev,Nat.cast_succ]
    ring
  rw [←he,pref,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hir := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ii : (i:ℝ) ≤ s := by unfold s; exact_mod_cast hir
  rw [pascal]
  exact pair_square _ _ _ _ _ ha ii (row_link a r i hir)

private lemma square_threshold (a m r : ℕ) (ha : 5 ≤ a)
    (hw : (a*m+a+2)/(2*a+1)=r)
    (hd : a^2 ∣ 2*r+1) :
    (a+1)^2 < 4*(r+1) ∧ 2*(a*m) ≤ 2*((2*a+1)*r)+a+1 := by
  have hs := Nat.le_of_dvd (by omega) hd
  have hw' := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw] at hw'
  obtain ⟨j,hj⟩ := hd
  have h : 2*m ≤ 4*r+a*j+1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left a h]
  constructor
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left a h]

private lemma square_gap (a R s : ℝ) (ha : 5 ≤ a) (hr : 0 < R) (hs : 0 < s)
    (hh : (a+1)^2 < 4*s) (hk : 2*s*R ≤ 2*s*(a+1)-(a+1)) :
    s*(R^2+5*2/(2*s)) < (a+1)^2*s-a*(a+1) := by
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*s*R) hk 2
  rw [mul_add]
  have he : s*(5*2/(2*s))=5 := by field_simp
  rw [he]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*s by positivity)
  nlinarith [mul_le_mul_of_nonneg_right ha hs.le]

theorem square_descent (a m r : ℕ) (ha : 5 ≤ a) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r) (hd : a^2 ∣ 2*r+1) :
    pref a m 2 (r+1) / pref a (r+1) 2 (r+1) < pref a m 2 r / pref a r 2 r := by
  let s := (r:ℝ)+1
  let A := (a:ℝ)
  let R := A*((m:ℝ)-r)/s
  have hs : 0 < s := by unfold s; positivity
  have ha' : 5 ≤ A := by unfold A; exact_mod_cast ha
  have hA : 0 < A := by linarith
  have hM : s < (m:ℝ)-r := by
    unfold s
    linarith [show (2:ℝ)*r+2 ≤ m by exact_mod_cast hm]
  have he : R*s=A*((m:ℝ)-r) := div_mul_cancel₀ _ hs.ne'
  have hr : 5 < R := by
    apply lt_of_mul_lt_mul_right _ hs.le
    rw [he]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha' hs.le)
      (mul_lt_mul_of_pos_left hM hA)
  obtain ⟨hh,hk⟩ := square_threshold a m r ha hw hd
  have hh' : (A+1)^2 < 4*s := by unfold A s; exact_mod_cast hh
  have hk' : 2*s*R ≤ 2*s*(A+1)-(A+1) := by
    have hx : 2*(A*m) ≤ 2*((2*A+1)*r)+A+1 := by unfold A; exact_mod_cast hk
    unfold s at he ⊢
    linarith only [hx,he]
  have K := numerator_growth A R m r 2 (by omega) (by omega) hA hM.le he (by linarith)
  have H := square_growth A r (by linarith)
  have hgap := square_gap A R s ha' (by linarith) hs hh' hk'
  let T := (A+1)^2*s-A*(A+1)
  have h : s*pref A m 2 (r+1) < T*pref A m 2 r := by
    have W := mul_le_mul_of_nonneg_left K hs.le
    rw [← mul_assoc] at W
    simp only [Nat.cast_ofNat] at W
    exact lt_of_le_of_lt W (mul_lt_mul_of_pos_right hgap (pref_pos _ _ _ _ hA))
  apply (div_lt_div_iff₀ (pref_pos _ _ _ _ hA) (pref_pos _ _ _ _ hA)).mpr
  apply lt_of_mul_lt_mul_left _ hs.le
  rw [← mul_assoc]
  calc _ < T*pref A m 2 r*pref A r 2 r := mul_lt_mul_of_pos_right h (pref_pos _ _ _ _ hA)
    _ = pref A m 2 r*(T*pref A r 2 r) := by ring
    _ ≤ pref A m 2 r*(s*pref A (r+1) 2 (r+1)) :=
      mul_le_mul_of_nonneg_left H (pref_pos _ _ _ _ hA).le
    _ = _ := by ring

open OMA.S_arxiv_2604_14639

theorem right_low (l a m r : ℕ) (hl : 0 < l) (ha : 5 ≤ a) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r)
    (hf : (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l)
    (hc : l ≤ 2 ∨ l*(a*m) ≤ l*((2*a+1)*r)+a) :
    x m l a r ≠ x m l a (r+1) := by
  by_cases h : l=1
  · subst l
    have hh : a ∣ 1 := by
      have : (a:ℤ) ∣ 1 := by simpa using hf
      exact_mod_cast this
    have := Nat.le_of_dvd (by decide : (0:ℕ)<1) hh
    omega
  apply ne_of_gt
  rcases hc with he|hg
  · have : l=2 := by omega
    subst l
    have hd : (a:ℤ)^2 ∣ 2*(r:ℤ)+1 := by
      rwa [show 2*(r:ℤ)+1=((r:ℤ)+1)^2-(r:ℤ)^2 by ring]
    exact square_descent a m r ha hm hw (by exact_mod_cast hd)
  · exact descent a l m r ha (by omega) hm hg

end RightWindow

/-!
# Weight three for the Byun–Poznanović sequence

For arXiv:2604.14639, Conjecture 1.1(c). Scott Schubr's Theorem 8.1
in the seventh edition of *Location and uniqueness of the maximum in
generalized Glasby–Paseman sequences* treats this weight. Here the proof
extends the left-side argument at this weight. It uses a finite base-three test, a clipped quadratic row coefficient and
a first-moment inequality for the prefix. The first digit argument
uses the same LTE principle as pRizz's R1.H3.R1.H2.R1.

A tie forces the first r base-(3^l) blocks of the two denominator tails
to agree. The height certificate uses up to seven blocks. Once
r+1 ≥ 65536 l^3, the ratio of successive complete rows strictly exceeds
the ratio of successive prefixes. Summing pointwise inequalities verifies
both comparisons without estimates for infinite series. The monotonicity
of the prefix growth extends the result to every m with 3m ≤ 7r+2.
-/

namespace WeightThree

/-- The nonconstant part of a power sum with its first factor 3^l removed. -/
def digit (l n i : ℕ) :=
  (3^i * (n.descFactorial (i+1) / (i+1).factorial))^l

def tail (l n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tail l n i + digit l n i

private lemma digit_eq (l n i : ℕ) : digit l n i = (3^i * n.choose (i+1))^l := by
  rw [digit, ← Nat.choose_eq_descFactorial_div_factorial]

private lemma cast_desc (n i k : ℕ) :
    (n.descFactorial (i+1) : ZMod k) = ((n : ZMod k)-i)*n.descFactorial i := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  by_cases h : i ≤ n
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < i)]
    simp

private lemma desc_eq (n m i k : ℕ) (he : n ≡ m [MOD k]) :
    n.descFactorial i ≡ m.descFactorial i [MOD k] := by
  rw [← ZMod.natCast_eq_natCast_iff] at he ⊢
  induction i with
  | zero => simp
  | succ i ih => rw [cast_desc, cast_desc, ih, he]

private lemma digit_mod (n m i k l : ℕ) (he : n ≡ m [MOD 3^k]) (hi : i < 7) :
    digit l n i ≡ digit l m i [MOD 3^k] := by
  have hu : (i+1).factorial ∣ 560*3^i := by interval_cases i <;> decide
  obtain ⟨c,hc⟩ := hu
  rw [digit_eq, digit_eq]
  apply Nat.ModEq.pow
  apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd (3^k) 560=1 from
    ((show Nat.Coprime 3 560 by decide).pow_left k).gcd_eq_one)
  rw [← mul_assoc, ← mul_assoc, hc, mul_assoc, mul_assoc,
    mul_left_comm (Nat.factorial _) c, mul_left_comm (Nat.factorial _) c,
    ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (desc_eq n m (i+1) _ he).mul_left _

private lemma tail_mod (n m k l : ℕ) (he : n ≡ m [MOD 3^k]) {b : ℕ} (hb : b ≤ 7) :
    tail l n b ≡ tail l m b [MOD 3^k] := by
  induction b with
  | zero => exact Nat.ModEq.refl _
  | succ i ih =>
    rw [tail, tail]
    exact (ih (by omega)).add (digit_mod n m i k l he (by omega))

private lemma cut_tail (n l j k : ℕ) (hj : 7 ≤ j) (hk : k ≤ 7*l) :
    tail l n j ≡ tail l n 7 [MOD 3^k] := by
  induction j,hj using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ i hi ih =>
    have dv : 3^k ∣ digit l n i := by
      rw [digit_eq,mul_pow,←pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hk.trans (Nat.mul_le_mul_right l hi))) _
    rw [tail]
    simpa using ih.add dv.modEq_zero_nat

def passAt (l k n : ℕ) : Bool :=
  let modulus := 3^(min k (7*l))
  tail l n 7 % modulus == tail l (n+1) 7 % modulus

def check (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, n => decide (65536*l^3 ≤ n+1)
  | f+1, k, n =>
    if 65536*l^3 ≤ n+1 then true
    else if passAt l k n then
      check l f (k+1) n && check l f (k+1) (n+3^k) && check l f (k+1) (n+2*3^k)
    else true

private lemma pass_of (l k r n : ℕ) (hr : 7 ≤ r)
    (hd : tail l r r ≡ tail l (r+1) (r+1) [MOD 3^(l*r)])
    (he : n ≡ r [MOD 3^k]) : passAt l k n = true := by
  let t := min k (7*l)
  have hk : t ≤ 7*l := min_le_right _ _
  have ht : t ≤ l*r := hk.trans (by rw [mul_comm l]; exact Nat.mul_le_mul_right l hr)
  have hu : n ≡ r [MOD 3^t] := he.of_dvd (pow_dvd_pow _ (min_le_left _ _))
  have ha := tail_mod n r t l hu (le_refl 7)
  have hb := tail_mod (n+1) (r+1) t l (hu.add_right 1) (le_refl 7)
  have hv := cut_tail r l r t hr hk
  have hw := cut_tail (r+1) l (r+1) t (by omega) hk
  have HH := ha.trans (hv.symm.trans ((hd.of_dvd (pow_dvd_pow _ ht)).trans
    (hw.trans hb.symm)))
  exact beq_iff_eq.mpr HH

private lemma sound (l f k r n j : ℕ) (hr : 7 ≤ r)
    (hd : tail l r r ≡ tail l (r+1) (r+1) [MOD 3^(l*r)])
    (he : r = n+3^k*j) (hc : check l f k n = true) :
    65536*l^3 ≤ r+1 := by
  induction f generalizing k n j with
  | zero =>
    rw [check, decide_eq_true_eq] at hc
    omega
  | succ f ih =>
    by_cases hb : 65536*l^3 ≤ n+1
    · omega
    have hx : n ≡ r [MOD 3^k] := by rw [he,add_comm]; exact Nat.ModEq.modulus_mul_add.symm
    rw [check, if_neg hb, if_pos (pass_of l k r n hr hd hx)] at hc
    simp only [Bool.and_eq_true] at hc
    have hdiv := Nat.div_add_mod j 3
    have hi : j%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hh : j%3
    · apply ih (k+1) n (j/3) _ hc.1.1
      rw [pow_succ, he]
      nlinarith [congrArg (fun i => 3^k*i) (show j=3*(j/3) by omega)]
    · apply ih (k+1) (n+3^k) (j/3) _ hc.1.2
      rw [pow_succ, he]
      nlinarith [congrArg (fun i => 3^k*i) (show j=3*(j/3)+1 by omega)]
    · apply ih (k+1) (n+2*3^k) (j/3) _ hc.2
      rw [pow_succ, he]
      nlinarith [congrArg (fun i => 3^k*i) (show j=3*(j/3)+2 by omega)]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
private theorem all_checks : ∀ b : Fin 10, check (2*b.val+2) 22 1 1 = true := by
  decide +kernel

theorem height_small (l q : ℕ) (hl : 0<l) (hu : l<22) (he : Even l)
    (hr : 7 ≤ 3*q+1)
    (hd : tail l (3*q+1) (3*q+1) ≡ tail l (3*q+1+1) (3*q+1+1)
      [MOD 3^(l*(3*q+1))]) : 65536*l^3 ≤ 3*q+1+1 := by
  apply sound l 22 1 (3*q+1) 1 q hr hd (by ring)
  obtain ⟨w,hw⟩ := he
  have hc := all_checks ⟨w-1, by omega⟩
  change check (2*(w-1)+2) 22 1 1 = true at hc
  rw [show 2*(w-1)+2=l by omega] at hc
  exact hc

/-- The first base-three digit controls large exponents uniformly. -/
private lemma first_size {l q : ℕ} (hl : 0 < l) (he : Even l)
    (hd : 3^l ∣ (3*q+1+1)^l-(3*q+1)^l) :
    3^l ≤ (2*(3*q+1)+1)*l := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let r := 3*q+1
  have lt : r^l < (r+1)^l := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have lt2 : r^2 < (r+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by decide)
  have e : (r+1)^2-r^2=2*r+1 := by rw [show (r+1)^2=r^2+(2*r+1) by ring]; omega
  have div : 3 ∣ (r+1)^2-r^2 := by rw [e]; unfold r; omega
  have nd : ¬ 3 ∣ (r+1)^2 := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    unfold r at this
    omega
  obtain ⟨k,hk⟩ := he
  rw [← two_mul] at hk
  have hk0 : k ≠ 0 := by omega
  have hv := (Nat.pow_dvd_iff_le_padicValNat Nat.prime_three.ne_one
      (Nat.sub_ne_zero_of_lt lt)).mp hd
  rw [hk,pow_mul,pow_mul,padicValNat.pow_sub_pow (by decide : Odd 3)
    lt2 div nd hk0] at hv
  have dv : 3^l ∣ ((r+1)^2-r^2)*k := by
    apply (Nat.pow_dvd_iff_le_padicValNat Nat.prime_three.ne_one
      (mul_ne_zero (Nat.sub_ne_zero_of_lt lt2) hk0)).mpr
    rw [padicValNat.mul (Nat.sub_ne_zero_of_lt lt2) hk0,hk]
    exact hv
  rw [e] at dv
  exact (Nat.le_of_dvd (by positivity) dv).trans (Nat.mul_le_mul_left _ (by omega))

private lemma exp_bound (l : ℕ) (hl : 22 ≤ l) : 131072*l^4 ≤ 3^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 3 l]
    apply le_trans _ (Nat.mul_le_mul_right 3 ih)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
    nlinarith [Nat.zero_le (t^3), Nat.zero_le (t^4)]

private lemma small_row (l : ℕ) (hl : 4 ≤ l) : 9*l < 3^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

theorem height (l q : ℕ) (hl : 0<l) (he : Even l) (hq : 0<q)
    (hf : 3^l ∣ (3*q+1+1)^l-(3*q+1)^l)
    (hd : tail l (3*q+1) (3*q+1) ≡ tail l (3*q+1+1) (3*q+1+1)
      [MOD 3^(l*(3*q+1))]) : 65536*l^3 ≤ 3*q+1+1 := by
  have h := first_size hl he hf
  by_cases hlarge : 22 ≤ l
  · apply Nat.le_of_mul_le_mul_right _ hl
    nlinarith [exp_bound l hlarge]
  by_cases hr : 7 ≤ 3*q+1
  · exact height_small l q hl (by omega) he hr hd
  have eq : q=1 := by omega
  subst q
  by_cases hu : 4 ≤ l
  · have := small_row l hu
    norm_num at h
    omega
  obtain ⟨k,hk⟩ := he
  have eq' : l=2 := by omega
  rw [eq'] at hd
  exact False.elim ((by decide : ¬ tail 2 4 4 ≡ tail 2 5 5 [MOD 3^(2*4)]) hd)

private lemma pos_taylor (l : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : l*x ≤ 1/2) :
    (1+x)^l ≤ 1+l*x+(l:ℝ)*(l-1)/2*x^2*(1+2*l*x) := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    push_cast at hu ⊢
    have h := ih (by linarith)
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right h (show 0 ≤ 1+x by linarith)).trans
    have w : 0 ≤ ((5*(l:ℝ)^2 + 3*l)/2 - l^2*((l:ℝ)-1)*x) * x^3 := by
      apply mul_nonneg _ (by positivity)
      have hm : (l:ℝ)*x ≤ 1/2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg (l:ℝ)),
        show 0 ≤ (l:ℝ)^2*x by positivity]
    linarith only [w]

private lemma neg_taylor (l : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-x)^l ≤ 1-l*x+(l:ℝ)*(l-1)/2*x^2 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)).trans
    push_cast
    have w : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
      cases l with
      | zero => norm_num
      | succ l => push_cast; nlinarith
    linarith only [mul_nonneg w (show 0≤x^3 by positivity)]

private lemma reciprocal (l : ℕ) (x : ℝ) (hx : -1 ≤ x) :
    (1-l*x)*(1+x)^l ≤ 1 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    push_cast
    rw [pow_succ]
    have hh : 0 ≤ (1+x)^l := pow_nonneg (by linarith) _
    have hf : (1-((l:ℝ)+1)*x)*(1+x) ≤ 1-l*x := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ l+1 by positivity) (sq_nonneg x)]
    linarith only [ih, mul_le_mul_of_nonneg_right hf hh]

noncomputable def qcoef (L : ℝ) := (L-1)/(2*L)
noncomputable def beta (L : ℝ) := 1/2-7/(16*L)
noncomputable def raw (L z : ℝ) := 1+beta L*z+4*z*|z|
noncomputable def cap (L z : ℝ) := min 4 (max 0 (raw L z))
noncomputable def step (L s : ℝ) := 4*L/s
noncomputable def loss (L s : ℝ) := (2*L-3/2)/s

private lemma coef_bound (L : ℝ) (hL : 2 ≤ L) :
    0 ≤ qcoef L ∧ qcoef L ≤ 1/2 ∧ 0 ≤ beta L ∧ beta L ≤ 1/2 ∧
    beta L - qcoef L = 1/(16*L) := by
  have p : 0 < L := by linarith
  unfold beta qcoef
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals field_simp
  all_goals linarith

private lemma upper_pos (l : ℕ) (hl : 2 ≤ l) (t z : ℝ)
    (he : z=l*t) (ht : 0≤t) (hz : z≤1/2) :
    (1+t)^l ≤ 1+z+qcoef l*z^2*(1+2*z) := by
  have hp : (0:ℝ) < l := by exact_mod_cast (by omega : 0<l)
  apply (pos_taylor l t ht (he ▸ hz)).trans
  rw [he,qcoef]
  exact le_of_eq (by field_simp)

private lemma upper_neg (l : ℕ) (hl : 2 ≤ l) (t z : ℝ)
    (he : z=l*t) (ht : 0≤t) (hu : t≤1) :
    (1-t)^l ≤ 1-z+qcoef l*z^2 := by
  have hp : (0:ℝ) < l := by exact_mod_cast (by omega : 0<l)
  apply (neg_taylor l t ht hu).trans
  rw [he,qcoef]
  exact le_of_eq (by field_simp)

private lemma core (l : ℕ) (hl : 2 ≤ l) (t z u : ℝ)
    (he : z=l*t) (ht : -3 ≤ t) (ht1 : t≤1)
    (hu : u=raw l z) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    u*(1-t)^l + (4-u)*(1+t/3)^l + 4/3*(beta l-qcoef l)*z^2 ≤ 4 ∧
    (1-t)^l ≤ 2 := by
  have hL : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hp : (0:ℝ)<l := by linarith
  obtain ⟨q0,q1,b0,b1,_⟩ := coef_bound l hL
  rw [raw] at hu
  have range : -1/2 ≤ z ∧ z ≤ 1 := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h] at hu
      constructor
      · linarith
      · nlinarith [mul_nonneg b0 h]
    · rw [abs_of_nonpos h] at hu
      constructor
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 h]
      · linarith
  refine ⟨?_,?_⟩
  · obtain ⟨A,B,V,W,Q⟩ : ∃ A B : ℝ,
        (1-t)^l ≤ 1-z+qcoef l*z^2*(1+A) ∧
        (1+t/3)^l ≤ 1+z/3+qcoef l*(z/3)^2*(1+B) ∧
        u*(1+A)+(4-u)*(1+B)/9 ≤ 4/3+5*|z| := by
      rcases le_total 0 t with h | h
      · have hz : 0 ≤ z := by rw [he]; positivity
        have v := upper_neg l hl t z he h ht1
        have w := upper_pos l hl (t/3) (z/3) (by rw [he]; ring) (by positivity)
          (by linarith [range.2])
        refine ⟨0,2*(z/3),by simpa using v,w,?_⟩
        rw [abs_of_nonneg hz] at hu ⊢
        nlinarith [mul_le_mul_of_nonneg_right b1 hz,
          mul_nonneg hz (sub_nonneg.mpr range.2), mul_nonneg hu0 hz]
      · have hz : z ≤ 0 := by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos hp.le h
        have v := upper_pos l hl (-t) (-z) (by rw [he]; ring) (by linarith) (by linarith [range.1])
        have w := upper_neg l hl (-(t/3)) (-(z/3)) (by rw [he]; ring) (by linarith) (by linarith)
        refine ⟨2*(-z),0,?_,?_,?_⟩
        · simpa only [sub_eq_add_neg, neg_sq] using v
        · simpa only [sub_neg_eq_add,neg_sq,add_zero,mul_one] using w
        · rw [abs_of_nonpos hz] at hu ⊢
          have u1 : u ≤ 1 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 hz]
          nlinarith [mul_le_mul_of_nonpos_right u1 hz]
    have hh : qcoef l * (u*(1+A)+(4-u)*(1+B)/9) ≤ 4/3*qcoef l+5/2*|z| := by
      linarith only [mul_le_mul_of_nonneg_left Q q0,
        mul_le_mul_of_nonneg_right q1 (abs_nonneg z)]
    calc
      _ ≤ u*(1-z+qcoef l*z^2*(1+A))+(4-u)*(1+z/3+qcoef l*(z/3)^2*(1+B))
          +4/3*(beta l-qcoef l)*z^2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left V hu0)
          (mul_le_mul_of_nonneg_left W (by linarith))) le_rfl
      _ = 4 + (qcoef l*(u*(1+A)+(4-u)*(1+B)/9)-4/3*qcoef l-16/3*|z|)*z^2 := by
        rw [hu]
        ring
      _ ≤ 4 := by
        exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (by linarith [abs_nonneg z]) (sq_nonneg _))
  · have h := reciprocal l (-t) (by linarith)
    rw [mul_neg, ←he, sub_neg_eq_add, ← sub_eq_add_neg] at h
    nlinarith [mul_le_mul_of_nonneg_right range.1 (pow_nonneg (sub_nonneg.mpr ht1) l)]

private lemma raw_delta (L z d : ℝ) (hd : 0 ≤ d) :
    raw L (z+d) ≤ raw L z + beta L*d+8*|z| *d+4*d^2 := by
  unfold raw
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (add_nonneg h hd)]
    linarith
  · rw [abs_of_nonpos h]
    rcases le_total 0 (z+d) with k|k
    · rw [abs_of_nonneg k]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ z+2*d)]
    · rw [abs_of_nonpos k]
      nlinarith

private lemma big_bounds (L s : ℝ) (hL : 2 ≤ L) (hs : 65536*L^3 ≤ s) :
    0 < s ∧ 512*L^2 ≤ s ∧ 1000*L ≤ s ∧ 0 ≤ step L s ∧ step L s ≤ 1/100 ∧
    0 ≤ loss L s := by
  have p : 0 < L := by linarith
  have h2 : 512*L^2 ≤ s := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have h1 : 1000*L ≤ s := by nlinarith
  have h0 : 0<s := by linarith
  unfold step loss
  refine ⟨h0,h2,h1,by positivity, ?_, div_nonneg (by linarith) h0.le⟩
  rw [div_le_iff₀ h0]
  linarith

private lemma budget (L s z V : ℝ) (hL : 2 ≤ L) (hs : 65536*L^3 ≤ s)
    (hlo : 0 ≤ raw L z) (hv : 0 ≤ V) (hv' : V ≤ 2) :
    (cap L (z+step L s) - raw L z - loss L s)*V ≤
      4/3*(beta L-qcoef L)*z^2 := by
  obtain ⟨p,h2,_,d0,_,_⟩ := big_bounds L s hL hs
  obtain ⟨_,_,b0,_,be⟩ := coef_bound L hL
  have lp : 0 < L := by linarith
  let d := step L s
  have dc : cap L (z+d) ≤ raw L z+beta L*d+8*|z| *d+4*d^2 := by
    apply (min_le_right _ _).trans
    exact max_le (by unfold d; positivity) (raw_delta _ _ _ d0)
  have eq : beta L*d + 8*|z| *d + 4*d^2 - loss L s =
      (-1/4+32*L*|z|)/s + 64*L^2/s^2 := by
    unfold d step beta loss
    field_simp
    ring
  have hw : 64*L^2/s^2 ≤ (1/8)/s := by
    rw [div_le_div_iff₀ (by positivity : 0 < s^2) p]
    nlinarith [mul_le_mul_of_nonneg_right h2 p.le]
  have err : cap L (z+d)-raw L z-loss L s ≤ (-1/8+32*L*|z|)/s := by
    have aux : (-1/4+32*L*|z|)/s+(1/8)/s = (-1/8+32*L*|z|)/s := by ring
    linarith
  rw [be]
  rcases le_total (cap L (z+d)-raw L z-loss L s) 0 with h|h
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h hv) (by positivity)
  apply (mul_le_mul err hv' hv (h.trans err)).trans
  have sq : 0 ≤ L*(256*L*|z| -3/2)^2 := mul_nonneg lp.le (sq_nonneg _)
  have bounds : 768*L^2*|z| ≤ s*z^2+3*L := by
    have alt : 0 ≤ L*(256*L*|z| -3/2)^2 := sq
    rw [sub_sq,mul_pow,mul_pow,sq_abs] at alt
    linarith only [alt,mul_le_mul_of_nonneg_right hs (sq_nonneg z),lp]
  field_simp
  nlinarith

private lemma near_edge (L z d : ℝ) (hL : 2 ≤ L) (hd : 0 ≤ d) (hd' : d ≤ 1/100)
    (h : raw L z < 0) (h' : 0 < raw L (z+d)) :
    -3/5 ≤ z ∧ z ≤ -2/5 ∧ cap L (z+d) ≤ 6*d := by
  obtain ⟨_,_,b0,b1,_⟩ := coef_bound L hL
  have hz : z ≤ 0 := by
    by_contra! hh
    rw [raw,abs_of_pos hh] at h
    nlinarith [mul_nonneg b0 hh.le]
  have hz' : z ≤ -2/5 := by
    rw [raw,abs_of_nonpos hz] at h
    by_contra! hh
    nlinarith [mul_le_mul_of_nonpos_right b1 hz,
      mul_nonpos_of_nonpos_of_nonneg hz (show 0 ≤ z+2/5 by linarith)]
  have hzd : z+d ≤ 0 := by linarith
  have hy : -3/5 ≤ z := by
    rw [raw,abs_of_nonpos hzd] at h'
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 hzd,
      sq_nonneg (z+d+1/2)]
  refine ⟨hy,hz', ?_⟩
  apply (min_le_right _ _).trans
  rw [max_eq_right h'.le]
  apply (raw_delta L z d hd).trans
  rw [abs_of_nonpos hz]
  nlinarith [mul_le_mul_of_nonneg_right b1 hd,
    mul_le_mul_of_nonneg_right hy hd,mul_le_mul_of_nonneg_right hd' hd]

theorem point_lower (l : ℕ) (hl : 2 ≤ l) (s t : ℝ) (hs : 65536*(l:ℝ)^3 ≤ s)
    (ht : -3 ≤ t) (ht' : t ≤ 1) :
    let z := (l:ℝ)*t
    (cap l (z+step l s)-loss l s)*(1-t)^l+(4-cap l z)*(1+t/3)^l ≤ 4 := by
  intro z
  have he : z = (l:ℝ)*t := rfl
  have hL : (2:ℝ) ≤ l := by exact_mod_cast hl
  have lp : (0:ℝ)<l := by linarith
  obtain ⟨_,_,_,d0,d1,H⟩ := big_bounds l s hL hs
  obtain ⟨_,_,b0,b1,_⟩ := coef_bound l hL
  have v0 : 0 ≤ (1-t)^l := pow_nonneg (by linarith) l
  have w0 : 0 ≤ (1+t/3)^l := pow_nonneg (by linarith) l
  by_cases high : 4 ≤ raw l z
  · have hu : cap l z = 4 := min_eq_left (high.trans (le_max_right _ _))
    have hzn : 0 ≤ t := by
      by_contra! hw
      have hz : z ≤ 0 := by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos lp.le hw.le
      rw [raw, abs_of_nonpos hz] at high
      nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 hz]
    have hv : (1-t)^l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hu' : cap l (z+step l s) ≤ 4 := min_le_left _ _
    rw [hu, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right (by linarith : cap l (z+step l s)-loss l s ≤ 4)
      v0).trans (by linarith)
  by_cases low : raw l z < 0
  · have hu : cap l z = 0 := by unfold cap; rw [max_eq_left low.le]; norm_num
    rw [hu, sub_zero]
    by_cases next : 0 < raw l (z+step l s)
    · obtain ⟨h1,h2,hcap⟩ := near_edge _ _ _ hL d0 d1 low next
      have hv : (1-t)^l ≤ 3 := by
        have h := reciprocal l (-t) (by linarith)
        rw [mul_neg, ←he, sub_neg_eq_add, ← sub_eq_add_neg] at h
        nlinarith [mul_le_mul_of_nonneg_right h1 v0]
      have hw : (1+t/3)^l ≤ 15/17 := by
        have h := reciprocal l (t/3) (by linarith)
        rw [←mul_div_assoc,←he] at h
        nlinarith [mul_le_mul_of_nonneg_right h2 w0]
      have le : cap l (z+step l s)-loss l s ≤ 6/100 := by linarith
      linarith [mul_le_mul_of_nonneg_right le v0]
    · have hu' : cap l (z+step l s)=0 := by
        unfold cap
        rw [max_eq_left (le_of_not_gt next)]
        norm_num
      have hzn : t ≤ 0 := by
        by_contra! hw
        have hz : 0 ≤ z := by rw [he]; positivity
        rw [raw, abs_of_nonneg hz] at low
        nlinarith [mul_nonneg b0 hz]
      have hw : (1+t/3)^l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [hu']
      nlinarith [mul_nonneg H v0]
  have hu : cap l z = raw l z := by
    unfold cap
    rw [max_eq_right (le_of_not_gt low),min_eq_right (le_of_not_ge high)]
  rw [hu]
  have h := core l hl t z _ he ht ht' rfl (le_of_not_gt low) (le_of_not_ge high)
  linarith only [h.1,budget l s z _ hL hs (le_of_not_gt low) v0 h.2]

noncomputable def row (a : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * a^i

noncomputable def prev (a : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => row a r i

noncomputable def angle (a : ℝ) (r i : ℕ) : ℝ :=
  (a+1)*i/((r : ℝ)+1)-a

private lemma pascal (a : ℝ) (r i : ℕ) :
    row a (r+1) i = row a r i + a*prev a r i := by
  cases i with
  | zero => simp [row, prev]
  | succ i =>
    simp only [row, prev, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

private lemma row_x (a : ℝ) (r i : ℕ) (ha : 0 < a) (hi : i ≤ r+1) :
    (1-angle a r i) * (row a (r+1) i/(a+1)) = row a r i := by
  have hb : 0 < a+1 := by linarith
  have hs : (0:ℝ) < r+1 := by positivity
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq r i)
  simp only [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one] at h
  have ht : 1-angle a r i = (a+1)*((r:ℝ)+1-i)/(r+1) := by
    unfold angle
    field_simp
    ring
  rw [ht]
  unfold row
  field_simp
  first | linear_combination -(a^i)*h | linear_combination -h

private lemma row_y (a : ℝ) (r i : ℕ) (ha : 0 < a) (hi : i ≤ r+1) :
    (1+angle a r i/a) * (row a (r+1) i/(a+1)) = prev a r i := by
  have hx := row_x a r i ha hi
  have hy := pascal a r i
  have hb : 0 < a+1 := by linarith
  have hx' : (1-angle a r i)*row a (r+1) i = (a+1)*row a r i := by
    rw [← mul_div_assoc, div_eq_iff hb.ne'] at hx
    simpa [mul_comm] using hx
  field_simp
  linear_combination (a+1)*hy - hx'

private lemma flux_sum (a h : ℝ) (l r : ℕ) (hl : 0 < l) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range (r+2), ((g (i+1)-h)*(row a r i)^l +
      (a+1-g i)*(prev a r i)^l)) =
      (a+1-h) * (∑ i ∈ Finset.range (r+1), (row a r i)^l) := by
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun i => (g (i+1)-h)*(row a r i)^l),
      Finset.sum_range_succ' (fun i => (a+1-g i)*(prev a r i)^l)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [hz, prev, zero_pow hl.ne', mul_zero, add_zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma row_lower (l r i : ℕ) (hl : 2 ≤ l) (hi : i ≤ r+1)
    (hs : 65536*(l:ℝ)^3 ≤ (r:ℝ)+1) :
    let f := fun i => cap l ((l:ℝ)*angle 3 r i)
    (f (i+1)-loss l (r+1))*(row 3 r i)^l + (3+1-f i)*(prev 3 r i)^l ≤
        (3+1)*(row 3 (r+1) i/(3+1))^l := by
  intro f
  have p : (0:ℝ)<r+1 := by positivity
  have ht : -3 ≤ angle 3 r i := by
    unfold angle
    linarith [show (0:ℝ) ≤ (3+1)*(i:ℝ)/(r+1) by positivity]
  have ht' : angle 3 r i ≤ 1 := by
    unfold angle
    rw [sub_le_iff_le_add, div_le_iff₀ p]
    have hii : (i:ℝ) ≤ r+1 := by exact_mod_cast hi
    linarith
  have hg : f (i+1) = cap l ((l:ℝ)*angle 3 r i+step l (r+1)) := by
    unfold f angle step
    congr 1
    push_cast
    field_simp
    ring
  have bound := point_lower l hl _ (angle 3 r i) hs ht ht'
  have pos : 0 ≤ (row 3 (r+1) i/(3+1))^l := by unfold row; positivity
  have main := mul_le_mul_of_nonneg_right bound pos
  rw [add_mul (_ * _) (_ * _), mul_assoc, mul_assoc, ← mul_pow, ← mul_pow,
    row_x 3 r i (by norm_num) hi, row_y 3 r i (by norm_num) hi] at main
  rw [hg]
  norm_num only [show (3:ℝ)+1=4 by norm_num] at main ⊢
  exact main

noncomputable def pref (m l r : ℕ) :=
  ∑ i ∈ Finset.range (r+1), (row 3 m i)^l

theorem denominator_growth (l r : ℕ) (hl : 2 ≤ l)
    (hs : 65536*(l:ℝ)^3 ≤ (r:ℝ)+1) :
    4^l * (1-loss l (r+1)/4) * pref r l r ≤ pref (r+1) l (r+1) := by
  let h := loss l (r+1)
  let f := fun i => cap l ((l:ℝ)*angle 3 r i)
  have H : (∑ i ∈ Finset.range (r+2), ((f (i+1)-h)*(row 3 r i)^l +
        (3+1-f i)*(prev 3 r i)^l)) ≤
      ∑ i ∈ Finset.range (r+2), (3+1)*(row 3 (r+1) i/(3+1))^l := by
    apply Finset.sum_le_sum
    intro i hi
    exact row_lower l r i hl (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hs
  rw [flux_sum 3 h l r (by omega) f, ← Finset.mul_sum] at H
  simp only [div_pow, ← Finset.sum_div,show (3:ℝ)+1=4 by norm_num] at H
  change (4-h)*pref r l r ≤ 4*(pref (r+1) l (r+1)/4^l) at H
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<4^l)] at H
  change 4^l*(1-h/4)*pref r l r ≤ pref (r+1) l (r+1)
  linarith only [H]

noncomputable def gain (r : ℕ) : ℝ := 4-2/((r:ℝ)+1)

private lemma gain_bounds (m r : ℕ) (hm : 3*((m:ℝ)-r)=4*((r:ℝ)+1)-2) :
    ((r:ℝ)+1 ≤ (m:ℝ)-r) ∧ 3 ≤ gain r ∧
    gain r*((r:ℝ)+1)=3*((m:ℝ)-r) := by
  have rp : (0:ℝ) < r+1 := by positivity
  have hr : 1 ≤ r := by
    by_contra! h
    rw [show r=0 by omega] at hm
    norm_num at hm
    have hc : 3*m=2 := by exact_mod_cast hm
    omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold gain
  refine ⟨by linarith, ?_, ?_⟩
  · have : 2/((r:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ rp]; linarith
    linarith
  · rw [sub_mul,div_mul_cancel₀ _ rp.ne']
    linarith

private lemma large_power (l : ℕ) (hl : 2 ≤ l) : (8:ℝ)*l ≤ 4^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    linarith

private lemma gain_gap (r l : ℕ) (hl : 2 ≤ l)
    (hs : 65536*(l:ℝ)^3 ≤ (r:ℝ)+1) :
    gain r ^ l + 5*l/(2*((r:ℝ)+1)) < 4^l*(1-loss l (r+1)/4) := by
  let s := (r:ℝ)+1
  have hp : 0 < s := by unfold s; positivity
  have hL : (2:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (1:ℝ) ≤ s := by unfold s; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have h1 : 1/(2*s) ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < 2*s)]; linarith
  have h2 : 2*(l:ℝ)*((l:ℝ)-1) < s := by
    change 65536*(l:ℝ)^3 ≤ s at hs
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (l:ℝ))]
  have hh : (1-1/(2*s))^l < 1-(l:ℝ)/(2*s)+1/(16*s) := by
    apply lt_of_le_of_lt (neg_taylor l _ (by positivity) h1)
    field_simp
    linarith
  have hw : 5*(l:ℝ)/(2*s) ≤ (4:ℝ)^l*(5/(16*s)) := by
    field_simp
    linarith [large_power l hl]
  have eq : gain r = 4*(1-1/(2*s)) := by unfold gain s; field_simp; ring
  rw [eq,mul_pow]
  change 4^l*(1-1/(2*s))^l + 5*(l:ℝ)/(2*s) < 4^l*(1-loss l s/4)
  apply lt_of_lt_of_eq (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hh (show (0:ℝ) < 4^l by positivity)) hw)
  unfold loss
  field_simp; ring

theorem numerator_growth (m r l : ℕ) (hl : 2 ≤ l) (hr : r < m)
    (hm : 3*((m:ℝ)-r)=4*((r:ℝ)+1)-2)
    (hs : 65536*(l:ℝ)^3 ≤ (r:ℝ)+1) :
    pref m l (r+1) < 4^l * (1-loss l (r+1)/4) * pref m l r := by
  obtain ⟨hk,hg,he⟩ := gain_bounds m r hm
  have h := RightWindow.numerator_growth 3 (gain r) m r l hl hr (by norm_num) hk he hg
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (gain_gap r l hl hs)
    (RightWindow.pref_pos 3 m l r (by norm_num)))

def N (m l r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r+1), (m.choose i * 3^i)^l

private lemma N_eq (m l r : ℕ) : N m l r = 1+3^l*tail l m r := by
  induction r with
  | zero => simp [N,tail]
  | succ r ih =>
    unfold N at ih ⊢
    rw [Finset.sum_range_succ _ (r+1),ih,tail,digit,← Nat.choose_eq_descFactorial_div_factorial,pow_succ' 3 r]
    rw [show m.choose (r+1)*(3*3^r) = 3*(3^r*m.choose (r+1)) by ring,
      mul_pow 3]
    ring

private lemma N_coprime (m l r : ℕ) (hl : 0 < l) : Nat.Coprime 3 (N m l r) := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h
  rw [N_eq, add_comm] at h
  have hv : 3 ∣ 3^l*tail l m r := dvd_mul_of_dvd_left (dvd_pow_self _ hl.ne') _
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right hv).mp h)

theorem cross_tail (m l r : ℕ) (hl : 0 < l)
    (hc : N m l r * N (r+1) l (r+1) = N m l (r+1) * N r l r) :
    tail l r r ≡ tail l (r+1) (r+1) [MOD 3^(l*r)] := by
  let d := 3^(l*(r+1))
  have hm : N m l r ≡ N m l (r+1) [MOD d] := by
    unfold N d
    rw [Finset.sum_range_succ _ (r+1), Nat.left_modEq_add_iff, mul_pow, ← pow_mul,
      mul_comm (r+1) l]
    exact dvd_mul_left _ _
  have hmult : N m l r * N r l r ≡ N m l r * N (r+1) l (r+1) [MOD d] := by
    rw [hc]
    exact hm.mul_right _
  have cd : Nat.Coprime d (N m l r) := (N_coprime m l r hl).pow_left _
  have h := Nat.ModEq.cancel_left_of_coprime cd.gcd_eq_one hmult
  rw [N_eq,N_eq] at h
  have h' := Nat.ModEq.add_left_cancel' 1 h
  have e : d=3^l*3^(l*r) := by unfold d; rw [mul_add,mul_one,pow_add,mul_comm]
  rw [e] at h'
  exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^l ≠ 0) h'

private lemma pref_cast (m l r : ℕ) :
    (N m l r : ℝ) = pref m l r := by
  simp [N,pref,row]

private lemma pref_pos (m l r : ℕ) : 0 < pref m l r := by
  rw [←pref_cast,N_eq]
  positivity

/-- Each consecutive prefix growth ratio increases with the top row.
The binomial factorization counts a nested pair of subsets in two orders. -/
private lemma choose_cross {m M i s : ℕ} (hm : m ≤ M) (hi : i ≤ s) :
    m.choose s * M.choose i ≤ M.choose s * m.choose i := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hi)
  rw [mul_right_comm, mul_right_comm (M.choose s),
    Nat.choose_mul hi, Nat.choose_mul hi]
  rw [mul_right_comm, mul_right_comm (M.choose i),mul_comm (M.choose i)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hm i))

theorem prefix_cross (m M l r : ℕ) (hm : m ≤ M) :
    pref m l (r+1) * pref M l r ≤ pref M l (r+1) * pref m l r := by
  unfold pref
  rw [Finset.sum_range_succ _ (r+1),Finset.sum_range_succ _ (r+1),
    add_mul,add_mul,mul_comm (∑ i ∈ Finset.range (r+1), (row 3 m i)^l)]
  apply add_le_add le_rfl
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h : (m.choose (r+1) : ℝ) * M.choose i ≤ (M.choose (r+1) : ℝ) * m.choose i := by
    exact_mod_cast choose_cross hm (Finset.mem_range.mp hi).le
  unfold row
  rw [← mul_pow,← mul_pow,mul_mul_mul_comm,mul_mul_mul_comm (M.choose (r+1) : ℝ)]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (by positivity)) _

private lemma lower_m (m M l r : ℕ) (A : ℝ) (hm : m ≤ M)
    (hk : pref M l (r+1) < A*pref M l r) :
    pref m l (r+1) < A*pref m l r := by
  apply lt_of_mul_lt_mul_right _ (pref_pos M l r).le
  calc _ ≤ _ := prefix_cross m M l r hm
    _ < A*pref M l r*pref m l r := mul_lt_mul_of_pos_right hk (pref_pos m l r)
    _ = _ := mul_right_comm _ _ _

private lemma first_block (l n j : ℕ) (hj : 1 ≤ j) :
    tail l n j ≡ n^l [MOD 3^l] := by
  induction j,hj using Nat.le_induction with
  | base =>
    simp [tail,digit_eq]
    exact Nat.ModEq.refl _
  | succ i hi ih =>
    have dv : 3^l ∣ digit l n i := by
      rw [digit_eq,mul_pow,←pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
    rw [tail]
    simpa using ih.add dv.modEq_zero_nat

private lemma into_class (l r : ℕ) (hl : 0 < l) (hr : 1 ≤ r)
    (hd : tail l r r ≡ tail l (r+1) (r+1) [MOD 3^(l*r)]) :
    ∃ q, 0 < q ∧ r=3*q+1 ∧ Even l ∧ 3^l ∣ (3*q+1+1)^l-(3*q+1)^l := by
  have hf : r^l ≡ (r+1)^l [MOD 3^l] :=
    (first_block l r r hr).symm.trans ((hd.of_dvd (pow_dvd_pow _ (by nlinarith))).trans
      (first_block l (r+1) (r+1) (by omega)))
  have hf' : 3^l ∣ (r+1)^l-r^l := by
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_succ _) _)).mp hf
  have h1 : 1 < r := by
    by_contra! h
    have eq : r=1 := by omega
    subst r
    have hi : 0 < (1+1)^l-1^l := Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_left (by decide) hl.ne')
    have hdv := Nat.le_of_dvd hi hf'
    have hb : (1+1)^l < 3^l := Nat.pow_lt_pow_left (by decide) hl.ne'
    exact (not_le_of_gt hb) (hdv.trans (Nat.sub_le _ _))
  have hc : (r:ZMod 3)^l = ((r:ZMod 3)+1)^l := by
    have h := hf.of_dvd (dvd_pow_self _ hl.ne')
    rw [← ZMod.natCast_eq_natCast_iff] at h
    push_cast at h
    exact h
  have hres : (r:ZMod 3)=1 := by
    have hr0 : (r:ZMod 3) ≠ 0 := by
      intro h
      rw [h,zero_pow hl.ne',zero_add,one_pow] at hc
      exact zero_ne_one hc
    have hr' : (r:ZMod 3)+1 ≠ 0 := by
      intro h
      have hneg : (r:ZMod 3) = -1 := eq_neg_of_add_eq_zero_left h
      rw [h,zero_pow hl.ne', hneg] at hc
      rcases Nat.even_or_odd l with he|he
      · rw [he.neg_one_pow] at hc
        exact one_ne_zero hc
      · rw [he.neg_one_pow] at hc
        exact (by decide : (-1:ZMod 3) ≠ 0) hc
    exact (by decide : ∀ z : ZMod 3, z ≠ 0 → z+1 ≠ 0 → z=1) _ hr0 hr'
  have hev : Even l := by
    rw [hres,one_pow,show (1:ZMod 3)+1=-1 by decide] at hc
    rcases Nat.even_or_odd l with h|h
    · exact h
    rw [h.neg_one_pow] at hc
    exact False.elim ((by decide : (1:ZMod 3) ≠ -1) hc)
  have hrem : r%3=1 := by
    have h : r ≡ 1 [MOD 3] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
      exact hres
    exact h
  refine ⟨r/3,by omega,by omega,hev,?_⟩
  rwa [show 3*(r/3)+1=r by omega]

/-- The no-tie conclusion holds on the entire half-line 3m ≤ 7r+2. -/
theorem no_three_both (l m r : ℕ) (hl : 0 < l) (hr : 1 ≤ r)
    (hm : 3*m ≤ 7*r+2) :
    pref m l r / pref r l r ≠ pref m l (r+1) / pref (r+1) l (r+1) := by
  intro ht
  have hcross : pref m l r * pref (r+1) l (r+1) = pref m l (r+1) * pref r l r :=
    (div_eq_div_iff (ne_of_gt (pref_pos r l r))
      (ne_of_gt (pref_pos (r+1) l (r+1)))).mp ht
  have hcross' : N m l r * N (r+1) l (r+1) = N m l (r+1) * N r l r := by
    rw [←pref_cast,←pref_cast,←pref_cast,←pref_cast] at hcross
    exact_mod_cast hcross
  have hd := cross_tail m l r hl hcross'
  obtain ⟨q,hq,heq,he,hf⟩ := into_class l r hl hr hd
  have h2 : 2 ≤ l := by obtain ⟨k,hk⟩ := he; omega
  have htall : 65536*l^3 ≤ r+1 := by
    rw [heq] at hd ⊢
    exact height l q hl he hq hf hd
  have hs : 65536*(l:ℝ)^3 ≤ (r:ℝ)+1 := by exact_mod_cast htall
  let M := 7*q+3
  have hM : 3*((M:ℝ)-r)=4*((r:ℝ)+1)-2 := by
    unfold M
    rw [heq]
    push_cast
    ring
  have H := denominator_growth l r h2 hs
  have K := numerator_growth M r l h2 (by unfold M; omega) hM hs
  let A := 4^l * (1-loss l (r+1)/4)
  have k := lower_m m M l r A (by unfold M; omega) K
  have hbad : pref m l (r+1)*pref r l r < pref m l r*pref (r+1) l (r+1) := by
    calc _ < A*pref m l r*pref r l r := mul_lt_mul_of_pos_right k (pref_pos _ _ _)
      _ = pref m l r*(A*pref r l r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (pref_pos _ _ _).le
  exact hbad.ne hcross.symm

open OMA.S_arxiv_2604_14639

theorem no_three_halfline (l m r : ℕ) (hl : 0 < l) (hr : 1 ≤ r) (hm : 3*m ≤ 7*r+2) :
    x m l 3 r ≠ x m l 3 (r+1) :=
  no_three_both l m r hl hr hm

theorem no_three_right (l m r : ℕ) (hl : 0 < l) (hr : 1 ≤ r)
    (hm : (3*m+3+2)/(2*3+1)=r) :
    x m l 3 r ≠ x m l 3 (r+1) :=
  no_three_halfline l m r hl hr (by omega)

end WeightThree

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2.H1 := by
  intro l a m r hl ha hoa hr hm hw hf hc
  by_cases h : a=3
  · subst a
    simpa only [Nat.cast_ofNat] using WeightThree.no_three_right l m r hl hr hw
  have ha5 : 5 ≤ a := by
    obtain ⟨k,hk⟩ := hoa
    omega
  exact RightWindow.right_low l a m r hl ha5 hm hw hf (hc.resolve_left h)
