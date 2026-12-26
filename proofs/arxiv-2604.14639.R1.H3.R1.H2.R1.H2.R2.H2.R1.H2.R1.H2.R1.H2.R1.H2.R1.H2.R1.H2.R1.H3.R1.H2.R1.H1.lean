import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Linear row bound and exclusion of multiples of six at prime power weights

Seok Hyun Byun and Svetlana Poznanović, Conjecture 1.1(c),
https://arxiv.org/abs/2604.14639.

The window comes from @i-kacba in R1.H3.R1 and the prime and digit
conditions from @pRizz in R1.H3.R1.H2.R1. We use @JinhyeokYun's
earlier numerator comparison, centered-tie moments and cyclotomic
bounds in the preceding reductions. Scott Schubr's first asymptotic
correction in Theorem 8.5 of the eighth edition of Location and
uniqueness of the maximum in generalized Glasby–Paseman sequences,
https://doi.org/10.5281/zenodo.25612362, motivates the main term.
All estimates here are finite and uniform in the exponent.

Write n for the exponent, s=r+1, b=a+1, p=1/a, h=b/s, t=a−bi/s
in column i. With Z the normalized weight in row s, consecutive
terms of row r are X=(1+t)^n Z and Y=(1−pt)^n Z. The key new
identity with W=X−Y, m=1+(1−p)t/2, z=(1+p)t/(2m) is
  tX = (t/2 + m G_n(z)/(1+p)) W,
  G_1=1,  G_{n+1}=(G_n+z²)/(1+G_n).
Signed estimates through degree six follow by induction on n.
Summing against powers of t times W couples the fourth and fifth
moments. The identity for the fourth moment cancels the leading
third-moment correction, giving enough uniformity when n²h ≤ 2.

If 2s > nb² then n ≤ a and a ≥ 37 give nh ≤ 1/18, n²h ≤ 2.
Writing D for the sum of X, we obtain
  |s²(D−∑Z) − (n−1)sD/2| ≤ 9nbD/25.
A first comparison of the numerator and denominator gives a bound
of two on the discrepancy |n(b−u)−(n−1)b/2|, u=am−(2a+1)r.
This implies b−u ≤ b/2 and sharpens the numerator estimate by
a factor of four. The discrepancy is then strictly less than one.
Oddness of a forces the central equality.

In the ordinary case 2s ≤ nb², the preceding cyclotomic estimates
now give n < 3w for the sum w of distinct degrees. At a=p^e,
n divides p−1 and the center is impossible. We have
3s² < (p a²)², hence en < (2e+1)φ(d) for the exact order d.
This eliminates the former n=3d exception and every multiple of six.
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

private lemma pref_pos (a : ℝ) (m l r : ℕ) (ha : 0 < a) : 0 < pref a m l r := by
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
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r) (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) (hl : 1 ≤ l) :
    R ^ l * (prev a m i)^l ≤ (row a m i)^l ∧
    (1-(2*l/((r:ℝ)+1))*((r:ℝ)+1-i))*(row a m i)^l ≤ R ^ l*(prev a m i)^l ∧
    R ^ l*(prev a m i)^l ≤ (1-1/((r:ℝ)+1))*(row a m i)^l := by
  let s := (r:ℝ)+1
  let y := (m:ℝ)-r
  let j := s-i
  have hs : 0 < s := by unfold s; positivity
  have hj : 0 ≤ j := by unfold j s; linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]
  have hy : s ≤ y := hm
  have hh : R*s=a*y := he
  have hlink : a*(y+j)*prev a m i = i*row a m i := by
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
    linear_combination ((y+j)*prev a m i)*hh + y*hlink
  rw [← mul_pow,eq,mul_pow]
  have pos : 0 ≤ (row a m i)^l := by unfold row; positivity
  refine ⟨mul_le_of_le_one_left pos (pow_le_one₀ u0 u1), ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_right _ pos
    have hb := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) l
    rw [show 1+(u-1)=u by ring] at hb
    apply le_trans _ hb
    change 1 - 2*l/s*j ≤ 1+(l:ℝ)*(u-1)
    have em : 2*(l:ℝ)/s*j=l*(2*j/s) := by ring
    rw [em]
    linarith [mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α:=ℝ) l)]
  · have h3 : u ≤ 1-1/s := by
      unfold u
      rw [div_le_iff₀ den,show (1-1/s)*(s*(y+j))=(s-1)*(y+j) by field_simp]
      have hi' : (i:ℝ) ≤ s-1 := by unfold s; linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]
      nlinarith [mul_le_mul_of_nonneg_right hi' yp.le,
        mul_nonneg (show 0 ≤ s-1 by linarith [Nat.cast_nonneg (α:=ℝ) i]) hj]
    exact mul_le_mul_of_nonneg_right ((show u^l ≤ u by
      simpa using pow_le_pow_of_le_one u0 u1 hl).trans h3) pos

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
    (R^l + 1/((r:ℝ)+1))*pref a m l r ≤ pref a m l (r+1) ∧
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
    exact mul_le_mul_of_nonneg_left (row_step a R m r i l hr hj ha hm he (by omega)).1 (by linarith)
  have hw : pref a m l r - c*moment a m l r ≤ B*(pref a m l r - (row a m r)^l) := by
    rw [← prev_sum a m r l (by omega)]
    unfold pref moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [←mul_assoc, ← one_sub_mul]
    exact (row_step a R m r i l hr hj ha hm he (by omega)).2.1
  have hh := combine B (pref a m l r) (moment a m l r) ((row a m r)^l) c hc hB hu hw hx.le
  have hsum : pref a m l (r+1) = pref a m l r + B*(row a m r)^l := by
    unfold pref B
    rw [Finset.sum_range_succ,edge a R m r hr.le he,mul_pow]
  have hlo : B*(pref a m l r - (row a m r)^l) ≤ (1-1/((r:ℝ)+1))*pref a m l r := by
    rw [← prev_sum a m r l (by omega)]
    unfold pref
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (row_step a R m r i l hr hj ha hm he (by omega)).2.2
  rw [hsum]
  constructor
  · change (B+1/((r:ℝ)+1))*pref a m l r ≤ _
    linarith only [hlo]
  rw [show 5/4*c=5*(l:ℝ)/(2*((r:ℝ)+1)) by unfold c; field_simp; ring] at hh
  exact hh

end RightWindow

namespace Coupled
noncomputable section

def G (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => (G z (n+1)+z^2)/(1+G z (n+1))

def g₂ (n : ℝ) := (n^2-1)/(3*n)
def g₄ (n : ℝ) := (n^2-1)*(n^2-4)/(45*n)

def H (n y : ℝ) := y - 1/n
def R (n y z : ℝ) := g₂ n*z^2-H n y
def T (n y z : ℝ) := g₄ n*z^4-R n y z

lemma g₂_bounds (n : ℝ) (hn : 1 ≤ n) :
    0 ≤ g₂ n ∧ g₂ n ≤ n/3 := by
  have h : 0 < n := by linarith
  unfold g₂
  constructor <;> field_simp <;> nlinarith

lemma g₄_bounds (n : ℝ) (hn : n=1 ∨ 2 ≤ n) :
    0 ≤ g₄ n ∧ g₄ n ≤ n^3/45 := by
  rcases hn with h|h
  · rw [h];norm_num [g₄]
  have h' : 0 < n := by linarith
  unfold g₄
  constructor
  · exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by positivity)
  field_simp
  nlinarith

private lemma recurrence (n y y' z : ℝ) (hn : 1 ≤ n)
    (he : (1+y)*y'=y+z^2) :
    (1+y)*H (n+1) y'=z^2+n/(n+1)*H n y ∧
    (1+y)*R (n+1) y' z=n/(n+1)*R n y z+g₂ (n+1)*z^2*H n y ∧
    (1+y)*T (n+1) y' z=n/(n+1)*T n y z+g₂ (n+1)*z^2*R n y z+
      g₄ (n+1)*z^4*H n y := by
  have h : 0 < n := by linarith
  have he₂ : (1+1/n)*g₂ (n+1)=1+n/(n+1)*g₂ n := by
    unfold g₂;field_simp;ring
  have he₄ : (1+1/n)*g₄ (n+1)=n/(n+1)*g₄ n+g₂ (n+1)*g₂ n := by
    unfold g₄ g₂;field_simp;ring
  have hH : (1+y)*H (n+1) y'=z^2+n/(n+1)*H n y := by
    unfold H
    field_simp
    linear_combination (n+1)*he
  have hR : (1+y)*R (n+1) y' z=n/(n+1)*R n y z+g₂ (n+1)*z^2*H n y := by
    unfold R
    unfold H at *
    linear_combination z^2*he₂ - hH
  refine ⟨hH,hR,?_⟩
  unfold T
  unfold R at *
  unfold H at *
  linear_combination z^4*he₄ - hR

private lemma sixth_step (n : ℝ) (hn : 0 < n) :
    n/(n+1)*(2*n^5/945)+(n+1)/3*(n^3/45)+(n+1)^3/45*(n/3) ≤
      (1+1/n)*(2*(n+1)^5/945) := by
  field_simp
  rw [←sub_nonneg]
  ring_nf
  positivity

private lemma induction_step (n y y' z : ℝ) (hn : 1 ≤ n) (he : (1+y)*y'=y+z^2)
    (hH : 0 ≤ H n y) (hR : 0 ≤ R n y z) (hT : 0 ≤ T n y z)
    (hu : T n y z ≤ 2*n^5/945*z^6) :
    0 ≤ H (n+1) y' ∧ 0 ≤ R (n+1) y' z ∧ 0 ≤ T (n+1) y' z ∧
      T (n+1) y' z ≤ 2*(n+1)^5/945*z^6 := by
  have h : 0 < n := by linarith
  have hy : 1/n ≤ y := sub_nonneg.mp hH
  have hy' : 0<1+y := by linarith [show 0<1/n by positivity]
  have h₂ := g₂_bounds n hn
  have h₂' := g₂_bounds (n+1) (by linarith)
  have h₄' := g₄_bounds (n+1) (Or.inr (by linarith))
  have h₄ : g₄ n ≤ n^3/45 := by
    unfold g₄
    field_simp
    nlinarith
  obtain ⟨e₁,e₂,e₃⟩ := recurrence n y y' z hn he
  have h₂p := h₂'.1
  have h₄p := h₄'.1
  have hH' : H n y ≤ n/3*z^2 :=
    (sub_nonneg.mp hR).trans (mul_le_mul_of_nonneg_right h₂.2 (sq_nonneg z))
  have hR' : R n y z ≤ n^3/45*z^4 :=
    (sub_nonneg.mp hT).trans (mul_le_mul_of_nonneg_right h₄ (by positivity))
  refine ⟨?_,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ hy'
    rw [e₁]
    positivity
  · apply nonneg_of_mul_nonneg_right _ hy'
    rw [e₂]
    positivity
  · apply nonneg_of_mul_nonneg_right _ hy'
    rw [e₃]
    positivity
  apply le_of_mul_le_mul_left _ hy'
  rw [e₃]
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ n/(n+1) by positivity)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_right h₂'.2 (sq_nonneg z)) hR' hR (by positivity)
  have h₆ := mul_le_mul (mul_le_mul_of_nonneg_right h₄'.2 (show 0 ≤ z^4 by positivity)) hH' hH
    (by positivity)
  have hb := mul_le_mul_of_nonneg_right (sixth_step n h) (show 0 ≤ z^6 by positivity)
  have hh := mul_le_mul_of_nonneg_right hy (show 0 ≤ 2*(n+1)^5/945*z^6 by positivity)
  linarith only [h₁,h₅,h₆,hb,hh]

theorem expansion (z : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ H n (G z n) ∧ 0 ≤ R n (G z n) z ∧ 0 ≤ T n (G z n) z ∧
      T n (G z n) z ≤ 2*(n:ℝ)^5/945*z^6 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [G,H,R,T,g₂,g₄];positivity
  | succ n hn ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by positivity
    have ha : 0<1+G z n := by
      have := sub_nonneg.mp ih.1
      linarith [show 0 < 1/(n:ℝ) by positivity]
    have he : (1+G z n)*G z (n+1)=G z n+z^2 := by
      cases n with
      | zero => omega
      | succ i =>
        rw [show G z (i+1+1)=(G z (i+1)+z^2)/(1+G z (i+1)) from rfl,
          mul_div_cancel₀ _ ha.ne']
    rw [Nat.cast_succ]
    exact induction_step n _ _ _ hn' he ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

private lemma gstep (z : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (1+G z n)*G z (n+1)=G z n+z^2 := by
  have hy := sub_nonneg.mp (expansion z n hn).1
  have h : 0<1+G z n := by linarith [show 0 < 1/(n:ℝ) by positivity]
  cases n with
  | zero => omega
  | succ i =>
    rw [show G z (i+1+1)=(G z (i+1)+z^2)/(1+G z (i+1)) from rfl,
      mul_div_cancel₀ _ h.ne']

theorem geometric (z m x y : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hx : x=m*(1+z)) (hy : y=m*(1-z)) :
    G z n*(x^n-y^n)=z*(x^n+y^n) := by
  induction n,hn using Nat.le_induction with
  | base => rw [hx,hy,pow_one,pow_one,show G z 1=1 from rfl];ring
  | succ n hn ih =>
    have e₁ : x^(n+1)-y^(n+1)=m*((1+G z n)*(x^n-y^n)) := by
      rw [pow_succ,pow_succ]
      linarith only [congrArg (fun u => m*u) ih,
        congrArg (fun u => x^n*u) hx,congrArg (fun u => y^n*u) hy]
    have e₂ : z*(x^(n+1)+y^(n+1))=m*((G z n+z^2)*(x^n-y^n)) := by
      rw [pow_succ,pow_succ]
      linarith only [congrArg (fun u => m*u) ih,
        congrArg (fun u => z*x^n*u) hx,congrArg (fun u => z*y^n*u) hy]
    rw [e₁,e₂,←gstep z n hn]
    ring

def mid (p t : ℝ) := 1+(1-p)/2*t
def frac (p t : ℝ) := (1+p)*t/(2*mid p t)
def wt (n : ℕ) (p t : ℝ) := t/2+mid p t/(1+p)*G (frac p t) n

theorem geom_column (p t a : ℝ) (n : ℕ) (hn : 1 ≤ n) (hp : 0 < p)
    (hm : 0 < mid p t) :
    wt n p t * ((1+t)^n*a-(1-p*t)^n*a) = t*((1+t)^n*a) := by
  have hx : 1+t=mid p t*(1+frac p t) := by
    unfold frac;field_simp;unfold mid;ring
  have hy : 1-p*t=mid p t*(1-frac p t) := by
    unfold frac;field_simp;unfold mid;ring
  have h := geometric _ _ _ _ n hn hx hy
  unfold wt
  rw [←sub_mul,←mul_assoc,←mul_assoc t]
  congr 1
  rw [add_mul,mul_assoc _ (G _ _),h,frac]
  field_simp;ring

def c (p : ℝ) := (1-p)/2
def A (n p : ℝ) := 1/(n*(1+p))
def B (n p : ℝ) := 1/2+c p*A n p
def U (n p : ℝ) := (1+p)*g₂ n/4
def V (n p : ℝ) := (1+p)^3*g₄ n/16
def V' (n p : ℝ) := V n p-(c p)^2*U n p
def L (n p : ℝ) := (1+p)^5*n^5/30240

structure Coeff (n p : ℝ) : Prop where
  hn : 7 ≤ n
  hp : 0 < p
  hp' : p≤1/37
  hc : 0 ≤ c p
  hc' : c p ≤ 1/2
  hA : 0 ≤ A n p
  hAn : 37/38 ≤ n*A n p
  hAn' : n*A n p ≤ 1
  hB : 1/2 ≤ B n p
  hB' : B n p ≤ 4/7
  hU : 0 ≤ U n p
  hU' : U n p ≤ 43/500*n
  hV : 0 ≤ V n p
  hV' : V n p ≤ n^3/625
  hW : |V' n p| ≤ n^3/625
  hL : L n p ≤ n^5/25000

theorem coefficients (n p : ℝ) (hn : 7 ≤ n) (hp : 0 < p) (hp' : p≤1/37) :
    Coeff n p := by
  have hn0 : 0 < n := by linarith
  have hc : 0 ≤ c p := by unfold c;linarith
  have hc' : c p ≤ 1/2 := by unfold c;linarith
  have hA : 0 ≤ A n p := by unfold A;positivity
  have hAn : 37/38 ≤ n*A n p := by unfold A;field_simp;linarith
  have hAn' : n*A n p ≤ 1 := by unfold A;field_simp;linarith
  have hB : 1/2 ≤ B n p := by unfold B;exact le_add_of_nonneg_right (mul_nonneg hc hA)
  have hB' : B n p ≤ 4/7 := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_right hc' hA,mul_le_mul_of_nonneg_right hn hA,hAn']
  obtain ⟨hg,hg'⟩ := g₂_bounds n (by linarith)
  obtain ⟨hk,hk'⟩ := g₄_bounds n (Or.inr (by linarith))
  have hh : 1+p ≤ 38/37 := by linarith
  have hU : 0 ≤ U n p := by unfold U;positivity
  have hU' : U n p ≤ 43/500*n := by
    unfold U
    linarith only [mul_le_mul hh hg' hg (by norm_num),hn]
  have hV : 0 ≤ V n p := by unfold V;positivity
  have hV' : V n p ≤ n^3/625 := by
    unfold V
    linarith only [mul_le_mul (pow_le_pow_left₀ (by positivity) hh 3) hk' hk
      (by norm_num),show 0 ≤ n^3 by positivity]
  have hw : (c p)^2*U n p ≤ n^3/625 := by
    linarith only [mul_le_mul (pow_le_pow_left₀ hc hc' 2) hU' hU (by norm_num),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn 2) hn0.le,hn]
  have hW : |V' n p| ≤ n^3/625 := by
    unfold V'
    rw [abs_le]
    constructor <;> linarith only [hV',hV,hw,mul_nonneg (sq_nonneg (c p)) hU]
  have hL : L n p ≤ n^5/25000 := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 5)
      (show 0 ≤ n^5 by positivity),show 0 ≤ n^5 by positivity]
  exact ⟨hn,hp,hp',hc,hc',hA,hAn,hAn',hB,hB',hU,hU',hV,hV',hW,hL⟩

def Q (n : ℕ) (p t : ℝ) := wt n p t-A n p-B n p*t

private lemma Q_exact (n : ℕ) (p t : ℝ) (hn : 7 ≤ n) (hp : 0 < p) :
    Q n p t = mid p t/(1+p)*H n (G (frac p t) n) := by
  have hn0 : (0:ℝ) < n := by positivity
  unfold Q wt H B A c mid
  field_simp
  ring

theorem tangent_expansion (n : ℕ) (p t : ℝ) (hn : 7 ≤ n) (hp : 0 < p)
    (hm : 0 < mid p t) :
    let m := mid p t
    let q := Q n p t
    let u := U n p*t^2/m
    let v := V n p*t^4/m^3
    0 ≤ q ∧ q ≤ u ∧ u ≤ q+v ∧ q+v ≤ u+L n p*t^6/m^5 := by
  intro m q u v
  have hm' : 0 < m := hm
  let z := frac p t
  let y := G z n
  let b := m/(1+p)
  have hb : 0 ≤ b := by unfold b;positivity
  have hq : q=b*H n y := Q_exact n p t hn hp
  have hu : u=b*(g₂ n*z^2) := by
    unfold u U b z frac
    change (1+p)*g₂ n/4*t^2/m=m/(1+p)*(g₂ n*((1+p)*t/(2*m))^2)
    field_simp; ring
  have hv : v=b*(g₄ n*z^4) := by
    unfold v V b z frac
    change (1+p)^3*g₄ n/16*t^4/m^3=m/(1+p)*(g₄ n*((1+p)*t/(2*m))^4)
    field_simp; ring
  have hL : L n p*t^6/m^5=b*(2*(n:ℝ)^5/945*z^6) := by
    unfold L b z frac
    change (1+p)^5*(n:ℝ)^5/30240*t^6/m^5=m/(1+p)*(2*(n:ℝ)^5/945*((1+p)*t/(2*m))^6)
    field_simp; ring
  obtain ⟨h₁,h₂,h₃,h₄⟩ := expansion z n (by omega)
  have eq : q+v-u=b*T n y z := by unfold T R;rw [hq,hu,hv];ring
  refine ⟨hq.symm ▸ mul_nonneg hb h₁,?_,?_,?_⟩
  · rw [hq,hu]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h₂) hb
  · exact sub_nonneg.mp (by rw [eq];exact mul_nonneg hb h₃)
  · rw [hL]
    linarith only [eq,mul_le_mul_of_nonneg_left h₄ hb]

private lemma mid_shift (n p t : ℝ) (co : Coeff n p) (ht : -1 ≤ t) :
    1/2 ≤ mid p t ∧ |mid p t - 1| ≤ |t|/2 ∧
    |1/mid p t - 1| ≤ |t| ∧ |1/(mid p t)^3 - 1| ≤ 7*|t| := by
  let m := mid p t
  have he : m=1+c p*t := rfl
  have hm : 1/2 ≤ m := by linarith only [he,co.hc',mul_le_mul_of_nonneg_left ht co.hc]
  have hm' : 0 < m := by linarith
  have hs : |m-1|≤|t|/2 := by
    rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg co.hc]
    linarith only [mul_le_mul_of_nonneg_right co.hc' (abs_nonneg t)]
  have hv : |1/m-1| ≤ |t| := by
    rw [show 1/m-1=-(m-1)/m by field_simp;ring,abs_div,abs_neg,abs_of_pos hm',
      div_le_iff₀ hm']
    linarith only [hs,mul_le_mul_of_nonneg_left hm (abs_nonneg t)]
  refine ⟨hm,hs,hv,?_⟩
  have h2 : 1/m≤2 := by rw [div_le_iff₀ hm'];linarith
  have h0 : 0≤1/m := by positivity
  have h3 : 1/m*(1/m)+1/m+1≤7 := by nlinarith
  have eq : 1/m^3-1=(1/m-1)*(1/m*(1/m)+1/m+1) := by field_simp;ring
  change |1/m^3-1| ≤ _
  rw [eq,abs_mul,abs_of_nonneg (show 0≤1/m*(1/m)+1/m+1 by positivity),mul_comm (7:ℝ)]
  exact mul_le_mul hv h3 (by positivity) (abs_nonneg _)

private lemma reciprocal_cap (u m t d : ℝ) (j k : ℕ) (hm : 3/4 ≤ m)
    (h : d ≤ u*t^j/m^k) (hd : 0 ≤ d) :
    d ≤ u*t^j*(4/3)^k := by
  have hm' : 0 < m := by linarith
  have hi : d*(3/4)^k ≤ u*t^j :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm k) hd).trans
      ((le_div_iff₀ (by positivity : 0 < m^k)).mp h)
  have h₂ := mul_le_mul_of_nonneg_right hi (show 0≤(4/3:ℝ)^k by positivity)
  rwa [mul_assoc d,←mul_pow,show (3/4:ℝ)*(4/3)=1 by norm_num,one_pow,mul_one] at h₂

private lemma small_cubic (n p x m d : ℝ) (co : Coeff n p) (hx : 0 ≤ x) (hm : 3/4 ≤ m)
    (hd : 0 ≤ d) (h₁ : d ≤ U n p*x^2/m) (h₂ : d ≤ V n p*x^4/m^3) :
    d ≤ 21/1000*n^2*x^3 := by
  have hu : d ≤ 43/500*n*x^2*(4/3)^1 :=
    (reciprocal_cap (U n p) m x d 2 1 hm (by simpa only [pow_one] using h₁) hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co.hU' (by positivity)) (by positivity))
  have hv : d ≤ n^3/625*x^4*(4/3)^3 :=
    (reciprocal_cap _ _ _ _ 4 3 hm h₂ hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co.hV' (by positivity)) (by positivity))
  have hn : 0 < n := by linarith [co.hn]
  have h₃ : d^2 ≤ (21/1000*n^2*x^3)^2 := by
    linarith only [mul_le_mul hu hv hd (hd.trans hu),show 0 ≤ n^4*x^6 by positivity]
  exact le_of_sq_le_sq h₃ (by positivity)

private lemma small_fifth (n p x m d : ℝ) (co : Coeff n p) (hx : 0 ≤ x) (hm : 3/4 ≤ m)
    (hd : 0 ≤ d) (h₁ : d ≤ V n p*x^4/m^3) (h₂ : d ≤ L n p*x^6/m^5) :
    d ≤ n^4/1000*x^5 := by
  have hv : d ≤ n^3/625*x^4*(4/3)^3 :=
    (reciprocal_cap _ _ _ _ 4 3 hm h₁ hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co.hV' (by positivity)) (by positivity))
  have hL : d ≤ n^5/25000*x^6*(4/3)^5 :=
    (reciprocal_cap _ _ _ _ 6 5 hm h₂ hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co.hL (by positivity)) (by positivity))
  have h₃ : d^2 ≤ (n^4/1000*x^5)^2 := by
    linarith only [mul_le_mul hv hL hd (hd.trans hv),show 0 ≤ n^8*x^10 by positivity]
  exact le_of_sq_le_sq h₃ (by positivity)

private lemma upper_q (n p t q : ℝ) (co : Coeff n p) (ht : -1 ≤ t)
    (hq : q ≤ U n p*t^2/mid p t) :
    q ≤ 2*U n p*t^2 ∧ q ≤ U n p*(t^2-c p*t^3+2*(c p)^2*t^4) := by
  let m := mid p t
  have hm : 1/2 ≤ m := (mid_shift n p t co ht).1
  have hm' : 0 < m := by linarith
  have hi : 1/m≤2 := (div_le_iff₀ hm').mpr (by linarith)
  have hu := co.hU
  have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ U n p*t^2 by positivity)
  rw [show U n p*t^2*(1/m)=U n p*t^2/m by ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hi (show 0 ≤ U n p*(c p)^2*t^4 by positivity)
  have h₁ : U n p*t^2/m=U n p*(t^2-c p*t^3)+U n p*(c p)^2*t^4*(1/m) := by
    field_simp
    rw [show m=1+c p*t by rfl]
    ring
  change q ≤ U n p*t^2/m at hq
  constructor
  · linarith only [hq,h₂]
  · linarith only [hq,h₁,h₃]

private lemma error_cubic (n p t q : ℝ) (co : Coeff n p) (ht : -1 ≤ t)
    (hq0 : 0 ≤ q) (hq : q ≤ U n p*t^2/mid p t)
    (hv : U n p*t^2/mid p t ≤ q+V n p*t^4/(mid p t)^3) :
    |q-U n p*t^2| ≤ n^2/30*|t|^3 := by
  have hU := co.hU
  have hn := co.hn
  have hx : |t|^2=t^2 := sq_abs _
  have h₀ : U n p ≤ 43/3500*n^2 := by nlinarith [co.hU']
  have he : U n p*t^2 ≤ 43/3500*n^2*|t|^2 := by rw [hx];exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg t)
  by_cases h : 1/2 ≤ |t|
  · have h₂ := (upper_q n p t q co ht hq).1
    have h₁ : U n p*t^2 ≤ n^2/30*|t|^3 := by
      linarith only [he,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n^2*|t|^2),
        show 0 ≤ n^2*|t|^2 by positivity]
    rw [abs_le]
    constructor <;> linarith only [h₁,hq0,h₂]
  obtain ⟨_,hs,h₁,_⟩ := mid_shift n p t co ht
  have hm : 3/4 ≤ mid p t := by linarith [(abs_le.mp hs).1]
  have h₃ : U n p*t^2/mid p t-q ≤ 21/1000*n^2*|t|^3 := by
    refine small_cubic _ _ _ _ _ co (abs_nonneg _) hm (sub_nonneg.mpr hq) ?_ ?_
    · rw [hx];linarith only [hq0]
    · rw [show |t|^4=t^4 by rw [show 4=(2*2:ℕ) by rfl,pow_mul,hx,pow_mul]]
      linarith only [hv]
  have hshift := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ U n p*t^2 by positivity)
  have hdiff : |U n p*t^2/mid p t-U n p*t^2| ≤ 43/3500*n^2*|t|^3 := by
    rw [show U n p*t^2/mid p t-U n p*t^2=U n p*t^2*(1/mid p t-1) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ U n p*t^2)]
    linarith only [hshift,mul_le_mul_of_nonneg_right he (abs_nonneg t)]
  rw [abs_le] at hdiff ⊢
  constructor <;> linarith only [hdiff,h₃,hq,show 0 ≤ n^2*|t|^3 by positivity]

private lemma error_fifth (n p t q : ℝ) (co : Coeff n p) (ht : -1 ≤ t)
    (hq : q ≤ U n p*t^2/mid p t)
    (hv : U n p*t^2/mid p t ≤ q+V n p*t^4/(mid p t)^3)
    (hL : q+V n p*t^4/(mid p t)^3 ≤ U n p*t^2/mid p t+L n p*t^6/(mid p t)^5) :
    |q-U n p*t^2+c p*U n p*t^3+V' n p*t^4| ≤ (n^4/1000+n^3/80)*|t|^5 := by
  have hU := co.hU
  have hV := co.hV
  have hn := co.hn
  have hn0 : 0 < n := by linarith
  let m := mid p t
  let u := U n p*t^2/m
  let v := V n p*t^4/m^3
  let d := q+v-u
  let du := -(c p)^3*U n p*t^5/m
  let dv := V n p*t^4*(1-1/m^3)
  obtain ⟨hm,hs,_,h₁⟩ := mid_shift n p t co ht
  change 1/2 ≤ m at hm
  have hm' : 0 < m := by linarith
  have hx : |t|^4=t^4 := by rw [show 4=(2*2:ℕ) by rfl,pow_mul,sq_abs,pow_mul]
  have hx' : |t|^6=t^6 := by rw [show 6=(2*3:ℕ) by rfl,pow_mul,sq_abs,pow_mul]
  have hdu : |du| ≤ U n p/4*|t|^5 := by
    unfold du
    rw [abs_div,abs_of_pos hm',abs_mul,abs_mul,abs_neg,
      abs_of_nonneg (pow_nonneg co.hc _),abs_of_nonneg hU,abs_pow,div_le_iff₀ hm']
    have h₀ : (c p)^3 ≤ m/4 := by linarith only [pow_le_pow_left₀ co.hc co.hc' 3,hm]
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ U n p*|t|^5 by positivity)]
  have hdv : |dv| ≤ 7*V n p*|t|^5 := by
    unfold dv
    rw [abs_mul,abs_of_nonneg (show 0 ≤ V n p*t^4 by positivity),abs_sub_comm]
    change |1/m^3-1| ≤ _ at h₁
    rw [show |t|^5=|t|^4*|t| by ring,hx]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ V n p*t^4 by positivity)]
  have hcoef : U n p/4+7*V n p ≤ n^3/80 := by
    linarith only [co.hU',co.hV',hn,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn 2) hn0.le]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (show 0≤|t|^5 by positivity)
  have hd0 : 0 ≤ d := sub_nonneg.mpr hv
  have hdv' : d ≤ v := by change q ≤ u at hq;unfold d;linarith only [hq]
  have hE : q-U n p*t^2+c p*U n p*t^3+V' n p*t^4=du+dv+d := by
    unfold du dv d u v V'
    field_simp
    rw [show m=1+c p*t from rfl]
    ring
  rw [hE,abs_le]
  have hr : 0 ≤ n^4*|t|^5 := by positivity
  obtain ⟨hdu0,hdu1⟩ := abs_le.mp hdu
  obtain ⟨hdv0,hdv1⟩ := abs_le.mp hdv
  constructor
  · linarith only [hdu0,hdv0,hd0,hcoef',hr]
  by_cases h : 1/2 ≤ |t|
  · have hlarge : dv+d ≤ V n p*t^4 := by
      unfold dv
      unfold v at hdv'
      rw [show V n p*t^4/m^3=V n p*t^4*(1/m^3) by ring] at hdv'
      linarith only [hdv']
    have hhi : V n p*t^4 ≤ 7*V n p*|t|^5 := by
      have h' : 1 ≤ 7*|t| := by linarith
      rw [show |t|^5=|t|^4*|t| by ring,hx]
      linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ V n p*t^4 by positivity)]
    linarith only [hdu1,hlarge,hhi,hcoef',hr]
  have hm₀ : 3/4 ≤ m := by change |m-1|≤_ at hs;linarith [(abs_le.mp hs).1]
  have hsmall : d ≤ n^4/1000*|t|^5 := by
    refine small_fifth _ _ _ _ _ co (abs_nonneg _) hm₀ hd0 ?_ ?_
    · rw [hx];exact hdv'
    · rw [hx']
      exact sub_le_iff_le_add'.mpr hL
  linarith only [hdu1,hdv1,hsmall,hcoef']

theorem local_bounds (n : ℕ) (p t : ℝ) (hn : 7 ≤ n) (co : Coeff n p) (ht : -1 ≤ t) :
    let N := (n:ℝ)
    let q := Q n p t
    0 ≤ q ∧ q ≤ 2*U N p*t^2 ∧ q ≤ U N p*(t^2-c p*t^3+2*(c p)^2*t^4) ∧
    |q-U N p*t^2| ≤ N^2/30*|t|^3 ∧
    |q-U N p*t^2+c p*U N p*t^3+V' N p*t^4| ≤ (N^4/1000+N^3/80)*|t|^5 := by
  have hm := (mid_shift _ _ _ co ht).1
  obtain ⟨hq0,hq,hv,hL⟩ := tangent_expansion n p t hn co.hp (by linarith)
  obtain ⟨hU,hV⟩ := upper_q _ _ _ _ co ht hq
  exact ⟨hq0,hU,hV,error_cubic _ _ _ _ co ht hq0 hq hv,error_fifth _ _ _ _ co ht hq hv hL⟩

def b₂ (n p : ℝ) := (n+1)*p/2
def b₃ (n p : ℝ) := (n+1)*(n+2)*p^2/6
def b₄ (n p : ℝ) := (n+1)*(n+2)*(n+3)*p^3/24

def P (n y : ℝ) := 1+n*y+n*(n+1)/2*y^2+n*(n+1)*(n+2)/6*y^3
def B₄ (n : ℝ) := n*(n+1)*(n+2)*(n+3)/24

theorem b_bounds (n p : ℝ) (co : Coeff n p) (hnp : n*p≤1) :
    0 ≤ b₂ n p ∧ b₂ n p ≤ 257/500 ∧
    0 ≤ b₃ n p ∧ b₃ n p ≤ 91/500 ∧
    0 ≤ b₄ n p ∧ b₄ n p ≤ 1/20 := by
  have hn : 0 < n := by linarith [co.hn]
  have hp := co.hp
  have h₁ : (n+1)*p ≤ 38/37 := by linarith [co.hp']
  have h₂ : (n+2)*p ≤ 39/37 := by linarith [co.hp']
  have h₃ : (n+3)*p ≤ 40/37 := by linarith [co.hp']
  have h₄ := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
  have h₅ := mul_le_mul h₄ h₃ (by positivity) (by norm_num)
  unfold b₂ b₃ b₄
  refine ⟨by positivity,?_,by positivity,?_,by positivity,?_⟩ <;>
    linarith only [h₁,h₄,h₅]

private lemma reciprocal (n : ℕ) (y b : ℝ) (hy : 0≤1-y) (hb : 1 ≤ b) (hb' : 1-y ≤ b) :
    0 ≤ 1-P n y*(1-y)^n ∧ 1-P n y*(1-y)^n ≤ B₄ n*y^4*b^n := by
  induction n with
  | zero => norm_num [P,B₄]
  | succ n ih =>
    let N := (n:ℝ)
    let d := (N+1)*(N+2)*(N+3)/6
    have hd : 0 ≤ d := by unfold d N;positivity
    have eq : 1-P (n+1) y*(1-y)^(n+1)=1-P n y*(1-y)^n+d*y^4*(1-y)^n := by
      unfold d N P
      rw [pow_succ]
      ring
    have hh : B₄ (n+1)=B₄ n+d := by unfold d N B₄;ring
    rw [Nat.cast_succ,eq,hh,pow_succ b]
    have h₁ : (1-y)^n ≤ b^n := pow_le_pow_left₀ hy hb' n
    have hb0 : 0 ≤ b := by linarith
    have ht : 0 ≤ B₄ n := by unfold B₄;positivity
    constructor
    · exact add_nonneg ih.1 (by positivity)
    linarith only [ih.2,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d*y^4 by positivity),
      mul_le_mul_of_nonneg_left hb (show 0≤(B₄ n+d)*y^4*b^n by positivity)]

theorem binomial_bound (n : ℕ) (p t Z : ℝ) (hp : 0 < p) (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t)
    (hz : 0 ≤ Z) :
    let N := (n:ℝ)
    let X := (1+t)^n*Z
    let Y := (1-p*t)^n*Z
    let E := Z-Y-N*p*(t*Y+b₂ N p*(t^2*Y)+b₃ N p*(t^3*Y))
    0 ≤ E ∧ E ≤ N*p*b₄ N p*(t^4*(X+Y)) := by
  intro N X Y E
  let b := max (1+t) (1-p*t)
  have hb : 1 ≤ b := by
    rcases le_total 0 t with h|h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by nlinarith)
  have hb' : b^n*Z ≤ X+Y := by
    unfold b X Y
    rcases le_total (1+t) (1-p*t) with h|h
    · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hlo,hhi⟩ := reciprocal n (p*t) b hy hb (le_max_right _ _)
  have e : E = (1-P n (p*t)*(1-p*t)^n)*Z := by
    unfold E Y N P b₂ b₃;ring
  have hh : 0 ≤ B₄ n*(p*t)^4 := by unfold B₄;positivity
  rw [e]
  refine ⟨mul_nonneg hlo hz,?_⟩
  have hu := mul_le_mul_of_nonneg_right hhi hz
  rw [mul_assoc (B₄ _ * _) (b^n) Z] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left hb' hh).trans_eq
    (by unfold B₄ b₄ N;ring))

private lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x*(x^n-y^n) ≤ n*x^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ih hy,
      mul_nonneg (show 0≤(n:ℝ)*x^n by positivity) (sq_nonneg (x-y))]

theorem first_column (n : ℕ) (hn : 7 ≤ n) (p t Z : ℝ) (hp : 0 < p) (hx : 0 ≤ 1+t)
    (hy : 0 ≤ 1-p*t) (hz : 0 ≤ Z) :
    let X := (1+t)^n*Z
    let Y := (1-p*t)^n*Z
    let W := X-Y
    0 ≤ X ∧ 0 ≤ t*W ∧ 0 ≤ t*X-A n p*W ∧ t*X-A n p*W ≤ t*W := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 0 ≤ t*((1+t)^n*Z-(1-p*t)^n*Z) := by
    rcases le_total 0 t with h|h
    · apply mul_nonneg h
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hy (by nlinarith) n) hz)
    · apply mul_nonneg_of_nonpos_of_nonpos h
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx (by nlinarith) n) hz)
  have h1 := mul_le_mul_of_nonneg_right (tangent _ _ hx hy n) hz
  have h2 := mul_le_mul_of_nonneg_right (tangent _ _ hy hx n) hz
  dsimp only
  refine ⟨by positivity,ht,?_⟩
  unfold A
  constructor
  · field_simp
    rw [mul_comm t p]
    linarith only [h1,ht]
  · field_simp
    rw [mul_comm t p]
    linarith only [h2,mul_nonneg hp.le ht]

structure Moments (n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅ : ℝ) : Prop where
  co : Coeff n p
  hh : 0 < h
  hx : n*h ≤ 1/18
  hy : n^2*h ≤ 2
  hd : 0 ≤ D
  hm : 0 ≤ M
  hm' : M ≤ h*D
  hm2 : 0 ≤ M₂
  hs3 : 0 ≤ S₃
  hs5 : 0 ≤ S₅
  e₂ : S₂=h*(2*M-h*D)
  e₃ : S₃=h*(3*M₂-3*h*M+h^2*D)
  e₄ : S₄=h*(4*M₃-6*h*M₂+4*h^2*M-h^3*D)
  e₅ : S₅=h*(5*M₄-10*h*M₃+10*h^2*M₂-5*h^3*M+h^4*D)
  m₂ : 0 ≤ M₂-A n p*(h*D)-B n p*S₂
  m₂' : M₂-A n p*(h*D)-B n p*S₂ ≤ 2*U n p*S₃
  m₂'' : M₂-A n p*(h*D)-B n p*S₂ ≤ U n p*(S₃-c p*S₄+2*(c p)^2*S₅)
  m₄ : M₄-A n p*S₃-B n p*S₄ ≤ 2*U n p*S₅
  m₃ : |M₃-A n p*S₂-B n p*S₃-U n p*S₄| ≤ n^2/30*S₅
  m₁ : |M-B n p*(h*D)-U n p*S₂+c p*U n p*S₃+V' n p*S₄| ≤ (n^4/1000+n^3/80)*S₅

namespace Moments
variable {n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅ : ℝ}
variable (w : Moments n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅)

include w

theorem second : |S₂| ≤ h^2*D := by
  rw [w.e₂,abs_le]
  constructor <;> linarith only [mul_nonneg w.hh.le w.hm,
    mul_le_mul_of_nonneg_left w.hm' w.hh.le]

theorem third : 2*A n p*(h^2*D) ≤ S₃ ∧ n*S₃ ≤ 33/10*(h^2*D) := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hB : 0 ≤ B n p := by linarith [w.co.hB]
  have hB₂ : |B n p*S₂| ≤ 4/7*(h^2*D) := by
    rw [abs_mul,abs_of_nonneg hB]
    exact mul_le_mul w.co.hB' w.second (abs_nonneg _) (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hB₂
  have he := congrArg (fun t => n*t) w.e₃
  have hx' := mul_le_mul_of_nonneg_right w.hx (show 0 ≤ h^2*D by positivity)
  have hA := mul_le_mul_of_nonneg_right w.co.hAn (show 0 ≤ h^2*D by positivity)
  have hA' := mul_le_mul_of_nonneg_right w.co.hAn' (show 0 ≤ h^2*D by positivity)
  have hpos : 0 ≤ h^2*D := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,hx',hA,hpos,
      mul_le_mul_of_nonneg_left w.m₂ (show 0 ≤ n*h by positivity),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n*h by positivity),
      mul_le_mul_of_nonneg_left w.hm' (show 0 ≤ n*h^2 by positivity),
      show 0 ≤ n*h^3*D by positivity]
  · have hU : U n p*h ≤ 43/9000 := by
      linarith only [mul_le_mul_of_nonneg_right w.co.hU' hh.le,w.hx]
    linarith only [he,hx',hA',hpos,
      mul_le_mul_of_nonneg_left w.m₂' (show 0 ≤ n*h by positivity),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ n*h by positivity),
      mul_le_mul_of_nonneg_left w.hm (show 0 ≤ n*h^2 by positivity),
      mul_le_mul_of_nonneg_right hU (mul_nonneg hn.le w.hs3)]

end Moments

namespace Moments
variable {n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅ : ℝ}
variable (w : Moments n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅)
include w

theorem hsmall : h ≤ 1/126 := by nlinarith [w.hx,w.co.hn,w.hh]

theorem uSmall : U n p*h ≤ 43/9000 := by
  linarith only [mul_le_mul_of_nonneg_right w.co.hU' w.hh.le,w.hx]

theorem fourth_raw :
    49/50*n*|S₄| ≤ 5*h^3*D+1/135*n^2*S₅ := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hs₃ := w.hs3
  have hs₅ := w.hs5
  let E := M₃-A n p*S₂-B n p*S₃-U n p*S₄
  have he : (1-4*U n p*h)*S₄=h*((4*A n p-h)*S₂+4*c p*A n p*S₃+4*E) := by
    unfold E B
    linarith only [w.e₄,congrArg (fun t => 2*h*t) w.e₃,congrArg (fun t => h^2*t) w.e₂]
  have h₁ : 0 ≤ n*(4*A n p-h) := by linarith only [w.co.hAn,w.hx]
  have h₂ : n*(4*A n p-h)≤4 := by linarith only [w.co.hAn',mul_nonneg hn.le hh.le]
  have hs2 : |n*(4*A n p-h)*S₂| ≤ 4*h^2*D := by
    rw [abs_mul,abs_of_nonneg h₁]
    linarith only [mul_le_mul h₂ w.second (abs_nonneg _) (by norm_num)]
  have hs3 : 0 ≤ n*(4*c p*A n p)*S₃ ∧ n*(4*c p*A n p)*S₃ ≤ h^2*D := by
    have hc := w.co.hc
    have hA := w.co.hA
    refine ⟨by positivity,?_⟩
    have h₀ := mul_le_mul w.co.hc' w.co.hAn' (mul_nonneg hn.le hA) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h₀ hs₃,
      mul_le_mul_of_nonneg_right w.co.hn hs₃,w.third.2,hs₃]
  have hs5 : n*h*4*|E| ≤ 1/135*n^2*S₅ := by
    have he₃ : |E| ≤ n^2/30*S₅ := w.m₃
    linarith only [mul_le_mul w.hx he₃ (abs_nonneg _) (by norm_num)]
  have hp : 49/50 ≤ 1-4*U n p*h := by linarith only [w.uSmall]
  have he' : (1-4*U n p*h)*(n*S₄)=h*(n*(4*A n p-h)*S₂)+
      h*(n*(4*c p*A n p)*S₃)+(n*h*4)*E := by
    linarith only [congrArg (fun t => n*t) he]
  have hleft := mul_le_mul_of_nonneg_right hp (mul_nonneg hn.le (abs_nonneg S₄))
  have hright := abs_add_le (h*(n*(4*A n p-h)*S₂)+h*(n*(4*c p*A n p)*S₃)) ((n*h*4)*E)
  rw [←he',abs_mul,abs_mul n S₄,abs_of_pos hn,abs_of_nonneg (by linarith : 0≤1-4*U n p*h),
    abs_mul (n*h*4),abs_of_nonneg (show 0 ≤ n*h*4 by positivity)] at hright
  have hmid := abs_add_le (h*(n*(4*A n p-h)*S₂)) (h*(n*(4*c p*A n p)*S₃))
  rw [abs_mul h,abs_mul h,abs_of_pos hh,abs_of_nonneg hs3.1] at hmid
  linarith only [hleft,hright,hmid,hs5,mul_le_mul_of_nonneg_left hs2 hh.le,
    mul_le_mul_of_nonneg_left hs3.2 hh.le]

theorem fifth_raw :
    19/20*n^2*S₅ ≤ 17*h^3*D+1/40*n*|S₄| := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hs₃ := w.hs3
  have hs₅ := w.hs5
  have he : S₅=h*(5*M₄-5/2*S₄-5*h^2*M₂+5*h^3*M-3/2*h^4*D) := by
    linarith only [w.e₅,congrArg (fun t => h*t) w.e₄]
  have hA := mul_le_mul w.co.hAn' w.third.2 (mul_nonneg hn.le hs₃) (by norm_num)
  have hb : n*(B n p-1/2) ≤ 1/2 := by
    unfold B
    linarith only [mul_le_mul w.co.hc' w.co.hAn' (mul_nonneg hn.le w.co.hA) (by norm_num)]
  have hB : n*(B n p-1/2)*S₄ ≤ 1/2*|S₄| :=
    (mul_le_mul_of_nonneg_left (le_abs_self S₄) (mul_nonneg hn.le (sub_nonneg.mpr w.co.hB))).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left hA hh.le
  have h₂ := mul_le_mul_of_nonneg_left hB (mul_nonneg hn.le hh.le)
  have h₂' := mul_le_mul_of_nonneg_right w.hsmall (mul_nonneg hn.le (abs_nonneg S₄))
  have h₃ := mul_le_mul_of_nonneg_right w.uSmall (mul_nonneg (sq_nonneg n) hs₅)
  have h₄ := mul_le_mul_of_nonneg_left w.m₄ (show 0 ≤ n^2*h by positivity)
  have h₅ := mul_le_mul_of_nonneg_left w.hm' (show 0 ≤ n^2*h^4 by positivity)
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hn.le hh.le) w.hx 2)
    (show 0 ≤ h^3*D by positivity)
  linarith only [congrArg (fun t => n^2*t) he,h₁,h₂,h₂',h₃,h₄,h₅,h₆,
    mul_nonneg (show 0 ≤ n^2*h^3 by positivity) w.hm2,
    show 0 ≤ n^2*h^5*D by positivity,show 0 ≤ h^3*D by positivity,
    show 0 ≤ n^2*S₅ by positivity,show 0 ≤ n*|S₄| by positivity]

theorem higher : n*|S₄| ≤ 6*h^3*D ∧ n^2*S₅ ≤ 19*h^3*D := by
  have hh := w.hh
  have hD := w.hd
  constructor <;> linarith only [w.fourth_raw,w.fifth_raw,show 0 ≤ h^3*D by positivity]

theorem offset : |M-B n p*(h*D)| ≤ 7/50*h^2*D := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hs₅ := w.hs5
  have hU := w.co.hU
  have hc := w.co.hc
  let E := M-B n p*(h*D)
  let u := c p*U n p*(S₃-2*A n p*(h^2*D))
  let v := V' n p*S₄
  have heq : M-B n p*(h*D)-U n p*S₂+c p*U n p*S₃+V' n p*S₄ =
      (1-2*U n p*h)*E + u + v := by
    unfold E u v B
    linarith only [congrArg (fun t => U n p*t) w.e₂]
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg hc hU) (sub_nonneg.mpr w.third.1)
  have hu' : u ≤ 59/1000*h^2*D := by
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul w.co.hc' w.co.hU' hU (by norm_num))
      (sub_nonneg.mpr w.third.1)
    unfold u
    linarith only [ht,w.third.2,
      mul_le_mul_of_nonneg_right w.co.hAn (show 0 ≤ h^2*D by positivity),
      show 0 ≤ h^2*D by positivity]
  have hv : |v| ≤ 1/50*h^2*D := by
    unfold v
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right w.co.hW (abs_nonneg S₄),
      mul_le_mul_of_nonneg_left w.higher.1 (sq_nonneg n),
      mul_le_mul_of_nonneg_right w.hy (show 0 ≤ h^2*D by positivity),
      show 0 ≤ h^2*D by positivity]
  have hR : |(1-2*U n p*h)*E+u+v| ≤ 13/250*h^2*D := by
    rw [←heq]
    apply le_trans w.m₁
    linarith only [mul_le_mul_of_nonneg_left w.higher.2 (sq_nonneg n),
      mul_le_mul_of_nonneg_left w.higher.2 hn.le,
      mul_le_mul_of_nonneg_right w.hy (show 0 ≤ h^2*D by positivity),
      mul_le_mul_of_nonneg_right w.hx (show 0 ≤ h^2*D by positivity),
      show 0 ≤ h^2*D by positivity]
  have hE : |(1-2*U n p*h)*E| ≤ 131/1000*h^2*D := by
    rw [abs_le] at hR hv ⊢
    constructor <;> linarith only [hR,hv,hu,hu',show 0 ≤ h^2*D by positivity]
  have h₀ : 99/100 ≤ 1-2*U n p*h := by linarith only [w.uSmall]
  rw [abs_mul,abs_of_nonneg (show 0≤1-2*U n p*h by linarith only [h₀])] at hE
  change |E| ≤ _
  linarith only [hE,mul_le_mul_of_nonneg_right h₀ (abs_nonneg E),
    show 0 ≤ h^2*D by positivity]

theorem skew : -(7/25*h^3*D) ≤ S₂ ∧ n*|S₂| ≤ 51/50*h^2*D := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hc := w.co.hc
  have hA := w.co.hA
  have he : S₂=2*c p*A n p*(h^2*D)+2*h*(M-B n p*(h*D)) := by
    unfold B
    rw [w.e₂]
    ring
  obtain ⟨h₁,h₂⟩ := abs_le.mp w.offset
  have h₃ : -(7/25*h^3*D) ≤ S₂ := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ hh.le,
      show 0 ≤ c p*A n p*h^2*D by positivity]
  refine ⟨h₃,?_⟩
  rw [←abs_of_pos hn,←abs_mul,abs_le]
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul w.co.hc' w.co.hAn'
    (mul_nonneg hn.le hA) (by norm_num)) (show 0 ≤ h^2*D by positivity)
  have ht := mul_le_mul_of_nonneg_right w.hx (show 0 ≤ h^2*D by positivity)
  constructor <;> linarith only [hb,ht,congrArg (fun t => n*t) he,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hn.le hh.le),
    mul_le_mul_of_nonneg_left h₃ hn.le,show 0 ≤ h^2*D by positivity]

end Moments

namespace Moments
variable {n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅ : ℝ}
variable (w : Moments n p h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅)
include w

theorem second_small : |S₂| ≤ 51/350*h^2*D := by
  linarith only [w.skew.2,mul_le_mul_of_nonneg_right w.co.hn (abs_nonneg S₂)]

theorem lower_b : (1-B n p)*S₂ ≤ 51/700*h^2*D := by
  have h : 0≤1-B n p := by linarith [w.co.hB']
  have h' : 1-B n p ≤ 1/2 := by linarith [w.co.hB]
  apply (mul_le_mul_of_nonneg_left (le_abs_self S₂) h).trans
  linarith only [mul_le_mul h' w.second_small (abs_nonneg S₂) (by norm_num)]

theorem y_second : |M₂-S₂-A n p*(h*D)| ≤ 29/100*h^2*D := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hs₅ := w.hs5
  have hc := w.co.hc
  have hU := w.co.hU
  have hcoef : 0≤1-B n p := by linarith [w.co.hB']
  have hcoef' : 1-B n p ≤ 1/2 := by linarith [w.co.hB]
  have hS₂' : -(1-B n p)*S₂ ≤ 7/50*h^3*D := by
    have hb := mul_le_mul_of_nonneg_left w.skew.1 hcoef
    linarith only [hb,mul_le_mul_of_nonneg_right hcoef' (show 0 ≤ h^3*D by positivity)]
  have hS₃ := mul_le_mul_of_nonneg_right w.co.hU' w.hs3
  have hS₄ : -(U n p*c p)*S₄ ≤ 129/500*h^3*D := by
    have hb := mul_le_mul w.co.hU' w.co.hc' hc (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg S₄),w.higher.1,
      mul_le_mul_of_nonneg_left (neg_le_abs S₄) (mul_nonneg hU hc)]
  have hS₅ : 2*U n p*(c p)^2*S₅ ≤ 817/7000*h^3*D := by
    have hb := mul_le_mul w.co.hU' (pow_le_pow_left₀ hc w.co.hc' 2)
      (sq_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hb hs₅,w.higher.2,
      mul_le_mul_of_nonneg_right w.co.hn (mul_nonneg hn.le hs₅)]
  have he := mul_le_mul_of_nonneg_right w.hsmall (show 0 ≤ h^2*D by positivity)
  rw [abs_le]
  constructor
  · linarith only [w.lower_b,w.m₂,show 0 ≤ h^2*D by positivity]
  linarith only [w.m₂'',hS₂',hS₃,w.third.2,hS₄,hS₅,he,show 0 ≤ h^2*D by positivity]

theorem y_third : n*|M₃-S₃| ≤ 19/10*h^2*D := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have hb : 0≤1-B n p := by linarith [w.co.hB']
  have hb' : 1-B n p ≤ 1/2 := by linarith [w.co.hB]
  have h₀ : |n*A n p*S₂| ≤ 51/350*h^2*D := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hn.le w.co.hA)]
    simpa only [one_mul] using mul_le_mul w.co.hAn' w.second_small
      (abs_nonneg S₂) (by norm_num)
  have h₁ : 0 ≤ n*(1-B n p)*S₃ ∧ n*(1-B n p)*S₃≤33/20*h^2*D := by
    refine ⟨mul_nonneg (mul_nonneg hn.le hb) w.hs3,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg hn.le w.hs3),w.third.2]
  have h₂ : |n*U n p*S₄| ≤ 129/250*n*h^3*D := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hn.le w.co.hU)]
    linarith only [mul_le_mul_of_nonneg_right w.co.hU' (mul_nonneg hn.le (abs_nonneg S₄)),
      mul_le_mul_of_nonneg_left w.higher.1 hn.le]
  have h₃ := mul_le_mul_of_nonneg_left w.higher.2 hn.le
  have h₄ := mul_le_mul_of_nonneg_right w.hx (show 0 ≤ h^2*D by positivity)
  obtain ⟨h₅,h₆⟩ := abs_le.mp w.m₃
  rw [←abs_of_pos hn,←abs_mul,abs_le]
  rw [abs_le] at h₀ h₂
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₅ hn.le,
    mul_le_mul_of_nonneg_left h₆ hn.le,show 0 ≤ h^2*D by positivity]

theorem y_fourth : n^2*(2*M₄-S₄) ≤ 36/5*h^2*D := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hh := w.hh
  have hD := w.hd
  have h₀ : n*(2*B n p-1) ≤ 1 := by
    unfold B
    linarith only [mul_le_mul w.co.hc' w.co.hAn' (mul_nonneg hn.le w.co.hA) (by norm_num)]
  have hh₀ : 0 ≤ n*(2*B n p-1) := mul_nonneg hn.le (by linarith [w.co.hB])
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self S₄) (mul_nonneg hn.le hh₀)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg hn.le (abs_nonneg S₄))
  have h₃ := mul_le_mul w.co.hAn' w.third.2 (mul_nonneg hn.le w.hs3) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_right w.co.hU' (mul_nonneg (sq_nonneg n) w.hs5)
  linarith only [h₁,h₂,h₃,h₄,w.higher.1,mul_le_mul_of_nonneg_left w.higher.2 hn.le,
    mul_le_mul_of_nonneg_left w.m₄ (sq_nonneg n),
    mul_le_mul_of_nonneg_right w.hx (show 0 ≤ h^2*D by positivity),
    mul_le_mul_of_nonneg_right w.hsmall (show 0 ≤ h^2*D by positivity),
    show 0 ≤ h^2*D by positivity]

omit w in
private lemma leading (n p : ℝ) (hn : 0 < n) (hp : 0 < p) :
    (1+p)*n*(1-B n p-b₂ n p*A n p)=(n-1)/2 := by
  unfold B c b₂ A
  field_simp;ring

theorem denominator_error (Z : ℝ) (hnp : n*p≤1)
    (hZ : 0 ≤ Z-D-n*p*((M-h*D)+b₂ n p*(M₂-S₂)+b₃ n p*(M₃-S₃)) ∧
      Z-D-n*p*((M-h*D)+b₂ n p*(M₂-S₂)+b₃ n p*(M₃-S₃)) ≤
        n*p*b₄ n p*(2*M₄-S₄)) :
    |(1+p)*(D-Z)-p*((n-1)/2)*h*D| ≤ 9/25*n*p*h^2*D := by
  have hn : 0 < n := by linarith [w.co.hn]
  have hp := w.co.hp
  have hh := w.hh
  have hD := w.hd
  have h0 : 0 ≤ h^2*D := by positivity
  obtain ⟨hb₂,hb₂',hb₃,hb₃',hb₄,hb₄'⟩ := b_bounds n p w.co hnp
  have h₁ := w.offset
  have h₂ : |b₂ n p*(M₂-S₂-A n p*(h*D))| ≤ 257/500*(29/100*h^2*D) := by
    rw [abs_mul,abs_of_nonneg hb₂]
    exact mul_le_mul hb₂' w.y_second (abs_nonneg _) (by norm_num)
  have h₃ : |b₃ n p*(M₃-S₃)| ≤ 91/500*(19/70*h^2*D) := by
    rw [abs_mul,abs_of_nonneg hb₃]
    refine mul_le_mul hb₃' ?_ (abs_nonneg _) (by norm_num)
    linarith only [w.y_third,mul_le_mul_of_nonneg_right w.co.hn (abs_nonneg (M₃-S₃))]
  have h₄ : b₄ n p*(2*M₄-S₄) ≤ 1/20*(36/245*h^2*D) := by
    have hv : 2*M₄-S₄ ≤ 36/245*h^2*D := by
      rcases le_total 0 (2*M₄-S₄) with h|h
      · linarith only [w.y_fourth,mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) w.co.hn 2) h]
      exact h.trans (by positivity)
    exact (mul_le_mul_of_nonneg_left hv hb₄).trans
      (mul_le_mul_of_nonneg_right hb₄' (by positivity))
  have hr : |D-Z-n*p*(1-B n p-b₂ n p*A n p)*(h*D)| ≤ 7/20*n*p*h^2*D := by
    rw [abs_le] at h₁ h₂ h₃ ⊢
    have hnp' := mul_nonneg hn.le hp.le
    constructor <;> linarith only [hZ,mul_le_mul_of_nonneg_left h₁.1 hnp',
      mul_le_mul_of_nonneg_left h₁.2 hnp',mul_le_mul_of_nonneg_left h₂.1 hnp',
      mul_le_mul_of_nonneg_left h₂.2 hnp',mul_le_mul_of_nonneg_left h₃.1 hnp',
      mul_le_mul_of_nonneg_left h₃.2 hnp',mul_le_mul_of_nonneg_left h₄ hnp',
      mul_nonneg hnp' h0]
  have eq : (1+p)*(D-Z)-p*((n-1)/2)*h*D=
      (1+p)*(D-Z-n*p*(1-B n p-b₂ n p*A n p)*(h*D)) := by
    linarith only [congrArg (fun t => p*h*D*t) (leading n p hn hp)]
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤1+p)]
  have hu : 1+p ≤ 38/37 := by linarith only [w.co.hp']
  linarith only [mul_le_mul hu hr (abs_nonneg _) (by norm_num),
    show 0 ≤ n*p*h^2*D by positivity]

end Moments

structure Local (n p t X Y Z : ℝ) : Prop where
  hx : 0 ≤ X
  hs : 0 ≤ t*(X-Y)
  hm : 0 ≤ t*X-A n p*(X-Y)
  hm' : t*X-A n p*(X-Y) ≤ t*(X-Y)
  m₂ : 0 ≤ t^2*X-A n p*(t*(X-Y))-B n p*(t^2*(X-Y))
  m₂' : t^2*X-A n p*(t*(X-Y))-B n p*(t^2*(X-Y)) ≤ 2*U n p*(t^3*(X-Y))
  m₂'' : t^2*X-A n p*(t*(X-Y))-B n p*(t^2*(X-Y)) ≤
    U n p*(t^3*(X-Y)-c p*(t^4*(X-Y))+2*(c p)^2*(t^5*(X-Y)))
  m₄ : t^4*X-A n p*(t^3*(X-Y))-B n p*(t^4*(X-Y)) ≤ 2*U n p*(t^5*(X-Y))
  m₃ : |t^3*X-A n p*(t^2*(X-Y))-B n p*(t^3*(X-Y))-U n p*(t^4*(X-Y))| ≤
    n^2/30*(t^5*(X-Y))
  m₁ : |t*X-A n p*(X-Y)-B n p*(t*(X-Y))-U n p*(t^2*(X-Y))+
      c p*U n p*(t^3*(X-Y))+V' n p*(t^4*(X-Y))| ≤ (n^4/1000+n^3/80)*(t^5*(X-Y))
  z₀ : 0 ≤ Z-Y-n*p*((t*X-t*(X-Y))+b₂ n p*(t^2*X-t^2*(X-Y))+b₃ n p*(t^3*X-t^3*(X-Y)))
  z₁ : Z-Y-n*p*((t*X-t*(X-Y))+b₂ n p*(t^2*X-t^2*(X-Y))+b₃ n p*(t^3*X-t^3*(X-Y))) ≤
    n*p*b₄ n p*(2*(t^4*X)-t^4*(X-Y))

private lemma column_finish (n p t X Y Z q : ℝ)
    (ht : 0 ≤ X ∧ 0 ≤ t*(X-Y) ∧ 0 ≤ t*X-A n p*(X-Y) ∧ t*X-A n p*(X-Y) ≤ t*(X-Y))
    (hw : t*X-A n p*(X-Y)-B n p*(t*(X-Y))=q*(X-Y))
    (hq : 0 ≤ q ∧ q ≤ 2*U n p*t^2 ∧ q ≤ U n p*(t^2-c p*t^3+2*(c p)^2*t^4) ∧
      |q-U n p*t^2| ≤ n^2/30*|t|^3 ∧
      |q-U n p*t^2+c p*U n p*t^3+V' n p*t^4| ≤ (n^4/1000+n^3/80)*|t|^5)
    (hz : 0 ≤ Z-Y-n*p*(t*Y+b₂ n p*(t^2*Y)+b₃ n p*(t^3*Y)) ∧
      Z-Y-n*p*(t*Y+b₂ n p*(t^2*Y)+b₃ n p*(t^3*Y)) ≤ n*p*b₄ n p*(t^4*(X+Y))) :
    Local n p t X Y Z := by
  obtain ⟨hx,hs,hm,hm'⟩ := ht
  obtain ⟨hq,hq',hq'',h₃,h₁⟩ := hq
  have hs₃ : 0 ≤ t^3*(X-Y) := by linarith only [mul_nonneg (sq_nonneg t) hs]
  have hs₅ : 0 ≤ t^5*(X-Y) := by linarith only [mul_nonneg (show 0 ≤ t^4 by positivity) hs]
  have h₂ := congrArg (fun z => t*z) hw
  have h₄ := congrArg (fun z => t^3*z) hw
  refine ⟨hx,hs,hm,hm',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h₂,mul_nonneg hq hs]
  · linarith only [h₂,mul_le_mul_of_nonneg_right hq' hs]
  · linarith only [h₂,mul_le_mul_of_nonneg_right hq'' hs]
  · linarith only [h₄,mul_le_mul_of_nonneg_right hq' hs₃]
  · have he : t^3*X-A n p*(t^2*(X-Y))-B n p*(t^3*(X-Y))-U n p*(t^4*(X-Y))=
        (q-U n p*t^2)*(t^2*(X-Y)) := by
      linarith only [congrArg (fun z => t^2*z) hw]
    rw [he,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _))
    rw [mul_assoc,← abs_pow,← abs_mul,←mul_assoc (t^3),←pow_add,abs_of_nonneg hs₅]
  · have he : t*X-A n p*(X-Y)-B n p*(t*(X-Y))-U n p*(t^2*(X-Y))+
        c p*U n p*(t^3*(X-Y))+V' n p*(t^4*(X-Y))=
        (q-U n p*t^2+c p*U n p*t^3+V' n p*t^4)*(X-Y) := by linarith only [hw]
    rw [he,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    rw [mul_assoc,←abs_pow,←abs_mul,abs_of_nonneg hs₅]
  · linarith only [hz.1]
  · linarith only [hz.2]

theorem column (n : ℕ) (p t Z : ℝ) (hn : 7 ≤ n) (co : Coeff n p) (hx : 0 ≤ 1+t)
    (hy : 0 ≤ 1-p*t) (hz : 0 ≤ Z) :
    Local n p t ((1+t)^n*Z) ((1-p*t)^n*Z) Z := by
  have ht : -1 ≤ t := by linarith
  have hm : 0 < mid p t := by unfold mid;nlinarith [co.hp,co.hp']
  apply column_finish _ _ _ _ _ _ _ (first_column n hn p t Z co.hp hx hy hz) _
    (local_bounds n p t hn co ht) (binomial_bound n p t Z co.hp hx hy hz)
  unfold Q
  linarith only [geom_column p t Z n (by omega) co.hp hm]

private lemma sum_shift (I : Finset ℕ) (x y t : ℕ → ℝ) (h : ℝ)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i) :
    (∑ i ∈ I, y i) = (∑ i ∈ I, x i) ∧
    (∑ i ∈ I, t i * y i) = (∑ i ∈ I, t i*x i) - h*(∑ i ∈ I, x i) ∧
    (∑ i ∈ I, t i*(x i-y i)) = h*(∑ i ∈ I, x i) ∧
    (∑ i ∈ I, (t i)^2*(x i-y i)) =
      h*(2*(∑ i ∈ I, t i*x i)-h*(∑ i ∈ I, x i)) ∧
    (∑ i ∈ I, (t i)^3*(x i-y i)) =
      h*(3*(∑ i ∈ I, (t i)^2*x i)-3*h*(∑ i ∈ I, t i*x i)+h^2*(∑ i ∈ I, x i)) ∧
    (∑ i ∈ I, (t i)^4*(x i-y i)) =
      h*(4*(∑ i ∈ I, (t i)^3*x i)-6*h*(∑ i ∈ I, (t i)^2*x i)+
          4*h^2*(∑ i ∈ I, t i*x i)-h^3*(∑ i ∈ I, x i)) ∧
    (∑ i ∈ I, (t i)^5*(x i-y i)) =
      h*(5*(∑ i ∈ I, (t i)^4*x i)-10*h*(∑ i ∈ I, (t i)^3*x i)+
          10*h^2*(∑ i ∈ I, (t i)^2*x i)-5*h^3*(∑ i ∈ I, t i*x i)+h^4*(∑ i ∈ I, x i)) := by
  have t0 := ht (fun _ => 1)
  simp only [one_mul,sub_self,zero_mul,Finset.sum_sub_distrib,Finset.sum_const_zero] at t0
  have t1 := ht (fun x => x)
  simp only [sub_sub_cancel,← Finset.mul_sum] at t1
  refine ⟨(sub_eq_zero.mp t0).symm,?_,t1,?_,?_,?_,?_⟩
  · simp only [mul_sub,Finset.sum_sub_distrib] at t1
    linarith
  · rw [ht (fun t => t^2)]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [ht (fun t => t^3)]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

  · rw [ht (fun t => t^4)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [ht (fun t => t^5)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem aggregate (n : ℕ) (I : Finset ℕ) (x y z t : ℕ → ℝ) (p h : ℝ)
    (co : Coeff n p) (hnp : (n:ℝ)*p ≤ 1) (hh : 0 < h) (hx : (n:ℝ)*h ≤ 1/18)
    (hu : (n:ℝ)^2*h ≤ 2)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i)
    (hk : ∀ i ∈ I, Local n p (t i) (x i) (y i) (z i)) :
    |(1+p)*((∑ i ∈ I, x i)-(∑ i ∈ I, z i))-p*(((n:ℝ)-1)/2)*h*(∑ i ∈ I, x i)| ≤
      9/25*n*p*h^2*(∑ i ∈ I, x i) := by
  obtain ⟨hy,_,e1,e2,e3,e4,e5⟩ := sum_shift I x y t h ht
  have hD := Finset.sum_nonneg (s:=I) fun i hi => (hk i hi).hx
  have hM₂ := Finset.sum_nonneg (s:=I) fun i hi => mul_nonneg (sq_nonneg (t i)) (hk i hi).hx
  have s3 := Finset.sum_nonneg (s:=I) (f:=fun i => (t i)^3*(x i-y i)) fun i hi => by
    linarith only [mul_nonneg (sq_nonneg (t i)) (hk i hi).hs]
  have s5 := Finset.sum_nonneg (s:=I) (f:=fun i => (t i)^5*(x i-y i)) fun i hi => by
    linarith only [mul_nonneg (show 0 ≤ (t i)^4 by positivity) (hk i hi).hs]
  have hM0 := Finset.sum_nonneg (s:=I) fun i hi => (hk i hi).hm
  have hM1 := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).hm'
  have m₂ := Finset.sum_nonneg (s:=I) fun i hi => (hk i hi).m₂
  have m₂' := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).m₂'
  have m₂'' := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).m₂''
  have m₄ := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).m₄
  have m₃ := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).m₃
  have m₁ := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).m₁
  have z₀ := Finset.sum_nonneg (s:=I) fun i hi => (hk i hi).z₀
  have z₁ := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).z₁
  replace m₃ := (Finset.abs_sum_le_sum_abs ..).trans m₃
  replace m₁ := (Finset.abs_sum_le_sum_abs ..).trans m₁
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    hy,e1,sub_self,mul_zero,sub_zero] at hM0 hM1 m₂ m₂' m₂'' m₄ m₃ m₁ z₀ z₁
  have hw := Moments.mk co hh hx hu hD hM0 hM1 hM₂ s3 s5 e2 e3 e4 e5 m₂ m₂' m₂'' m₄ m₃ m₁
  exact hw.denominator_error _ hnp ⟨z₀,z₁⟩

open RightWindow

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

private lemma weighted_shift (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (r : ℕ) (t : ℕ → ℝ) (h : ℝ)
    (he : ∀ i : ℕ, t (i+1)=t i-h) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.range (r+2), f (t i)*((row a r i)^n-(prev a r i)^n) =
      ∑ i ∈ Finset.range (r+2), (f (t i)-f (t i-h))*(row a r i)^n := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ' (fun i => f (t i)*(prev a r i)^n),
    Finset.sum_range_succ (fun i => f (t i-h)*(row a r i)^n)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [he,prev,hz,zero_pow (by omega : n ≠ 0),mul_zero,add_zero]

private lemma restore (a s n D Z : ℝ) (ha : 0 < a) (hs : 0 < s)
    (hh : |(1+1/a)*(D-Z)-1/a*((n-1)/2)*((a+1)/s)*D| ≤ 9/25*n*(1/a)*((a+1)/s)^2*D) :
    |s^2*(D-Z)-(n-1)/2*s*D| ≤ 9/25*n*(a+1)*D := by
  have hb : 0 < a+1 := by linarith
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ s^2*a/(a+1) by positivity)
  rw [←abs_of_nonneg (show 0 ≤ s^2*a/(a+1) by positivity),←abs_mul,
    abs_of_nonneg (show 0 ≤ s^2*a/(a+1) by positivity)] at h
  convert h using 1
  · rfl
  · field_simp
  · field_simp

theorem growth (n : ℕ) (hn : 7 ≤ n) (a : ℝ) (r : ℕ) (ha : 37 ≤ a)
    (hna : (n:ℝ) ≤ a) (hs : (n:ℝ)*(a+1)^2 ≤ 2*((r:ℝ)+1)) :
    |((r:ℝ)+1)^2*(pref a r n r - pref a (r+1) n (r+1)/(a+1)^n) -
      ((n:ℝ)-1)/2*((r:ℝ)+1)*pref a r n r| ≤ 9/25*(n:ℝ)*(a+1)*pref a r n r := by
  let s := (r:ℝ)+1
  let D := pref a r n r
  let Z := pref a (r+1) n (r+1)/(a+1)^n
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by unfold s; positivity
  let p := 1/a
  let h := (a+1)/s
  let t := fun i : ℕ => -angle a r i
  let I := Finset.range (r+2)
  let X := fun i : ℕ => (row a r i)^n
  let Y := fun i : ℕ => (prev a r i)^n
  let W := fun i : ℕ => (row a (r+1) i/(a+1))^n
  have eD : D=∑ i ∈ I, X i := by
    unfold I X D pref
    rw [Finset.sum_range_succ _ (r+1)]
    simp [row,show n ≠ 0 by omega]
  have eZ : Z=∑ i ∈ I, W i := by
    unfold Z I W pref
    simp only [div_pow, ← Finset.sum_div]
  have et (i : ℕ) : t (i+1)=t i-h := by
    unfold t h s angle
    push_cast
    ring
  have pp : 0 < p := by unfold p; positivity
  have hh : 0 < h := by unfold h; positivity
  have hu : (n:ℝ)^2*h ≤ 2 := by
    unfold h s
    field_simp
    linarith only [hs,mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ a+1 by linarith)
      (show 0 ≤ (n:ℝ)*(a+1) by positivity)]
  have hx : (n:ℝ)*h ≤ 1/18 := by
    unfold h s
    field_simp
    linarith only [hs,mul_le_mul_of_nonneg_right (show 36 ≤ a+1 by linarith)
      (show 0 ≤ (n:ℝ)*(a+1) by positivity)]
  have hc : (n:ℝ)*p ≤ 1 := by unfold p; field_simp; assumption
  have cpp : p ≤ 1/37 := by unfold p; field_simp; assumption
  have co := coefficients n p (by exact_mod_cast hn) pp cpp
  apply restore a s n D Z ha0 hs0
  rw [eD,eZ]
  apply aggregate n I X Y W t p h co hc hh hx hu (weighted_shift n (by omega) a r t h et)
  · intro i hi
    have hir : i ≤ r+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h₁ : -1 ≤ t i := by
      unfold t angle
      have hx : (a+1)*(i:ℝ)/(r+1) ≤ a+1 := by
        rw [div_le_iff₀ (by positivity : 0 < (r:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hir) (by positivity)
      linarith
    have h₂ : 0 ≤ 1-p*t i := by
      have hj : t i ≤ a := by
        unfold t angle
        linarith [show 0 ≤ (a+1)*(i:ℝ)/(r+1) by positivity]
      unfold p
      field_simp
      linarith
    have hx : row a r i=(1+t i)*(row a (r+1) i/(a+1)) := by
      rw [← row_x a r i ha0 hir]
      rfl
    have hy : prev a r i=(1-p*t i)*(row a (r+1) i/(a+1)) := by
      rw [← row_y a r i ha0 hir]
      unfold p t
      ring
    unfold X Y W
    rw [hx,hy,mul_pow,mul_pow]
    exact column n p (t i) _ hn co (by linarith) h₂ (by unfold row; positivity)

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
    linarith only [mul_nonneg w (show 0 ≤ x^3 by positivity)]

private lemma taylor_row (l : ℕ) (b s d R k : ℝ) (hl : 4 ≤ l)
    (hb : 0 < b) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ b)
    (he : d=s*(b-R)) (hk : d ≤ k*b) :
    (b*s^2-l*d*s)*b^l ≤ b*s^2*R^l ∧
      b*s^2*R^l ≤ (b*s^2-l*d*s+(l:ℝ)^2*b/2*k^2)*b^l := by
  have sp : 0 < s := by linarith
  have hl' : (4:ℝ) ≤ l := by exact_mod_cast hl
  let t := d/(s*b)
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < s*b)]
    nlinarith
  have te : t*(s*b)=d := div_mul_cancel₀ _ (by positivity)
  have r : R=(1-t)*b := by
    apply mul_left_cancel₀ sp.ne'
    linarith only [he,te]
  have low : 1-(l:ℝ)*t ≤ (1-t)^l := by
    have h := one_add_mul_le_pow (show -2 ≤ -t by linarith) l
    simpa [sub_eq_add_neg] using h
  have high := neg_taylor l t t0 t1
  rw [r,mul_pow,← mul_assoc]
  have ets : (l:ℝ)*(s*b*t)*s=l*d*s := by rw [mul_comm (s*b) t,te]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [ets,mul_le_mul_of_nonneg_left low (show 0 ≤ b*s^2 by positivity)]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht : s*t ≤ k := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [te,hk]
    have ht' : (s*t)^2 ≤ k^2 := pow_le_pow_left₀ (mul_nonneg sp.le t0) ht 2
    have h := mul_le_mul (show (l:ℝ)*(l-1) ≤ (l:ℝ)^2 by linarith) ht'
      (sq_nonneg _) (sq_nonneg (l:ℝ))
    linarith only [ets,mul_le_mul_of_nonneg_left high (show 0 ≤ b*s^2 by positivity),
      mul_le_mul_of_nonneg_left h hb.le]

private lemma strong_power (l : ℕ) (b : ℝ) (hl : 7 ≤ l) (hb : 6 ≤ b) :
    200*l*b ≤ b^l := by
  induction l,hl using Nat.le_induction with
  | base =>
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hb 6
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ b)]
  | succ n hn ih =>
    have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    have h : 200*((n:ℝ)+1) ≤ 200*n*b := by nlinarith
    exact mul_le_mul_of_nonneg_right (h.trans ih) (by linarith)

private lemma scaled_growth (l : ℕ) (b s G D E : ℝ)
    (hb : 0 < b) (hd : 0 < D) (hg : G*D=E)
    (hw : -(9/25*l*b*D) ≤ s^2*(D-E/b^l)-(((l:ℝ)-1)/2)*s*D ∧
      s^2*(D-E/b^l)-(((l:ℝ)-1)/2)*s*D ≤ (9/25*l)*b*D) :
    (s^2-(((l:ℝ)-1)/2)*s-(9/25*l)*b)*b^l ≤ s^2*G ∧
    s^2*G ≤ (s^2-(((l:ℝ)-1)/2)*s+(9/25*l)*b)*b^l := by
  have hc : s^2*(D-E/b^l)-(((l:ℝ)-1)/2)*s*D =
      ((s^2-(((l:ℝ)-1)/2)*s)*b^l*D-s^2*E)/b^l := by
    field_simp
    ring
  rw [hc,le_div_iff₀ (by positivity : 0 < b^l),div_le_iff₀ (by positivity : 0 < b^l)] at hw
  rw [← hg] at hw
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [hw.1,hw.2]

private lemma logic_gap (l : ℕ) (b s d G R : ℝ) (hl : 7 ≤ l) (hb : 38 ≤ b) (hs : 1 ≤ s)
    (hlb : (l:ℝ) ≤ b) (hbig : (l:ℝ)*b^2 < 2*s)
    (ht : ∀ k : ℝ, d ≤ k*b → (b*s^2-l*d*s)*b^l ≤ b*s^2*R^l ∧
      b*s^2*R^l ≤ (b*s^2-l*d*s+(l:ℝ)^2*b/2*k^2)*b^l)
    (hd' : d ≤ b)
    (hn : R^l+1/s ≤ G ∧ G ≤ R^l+5*l/(2*s))
    (hd : (s^2-(((l:ℝ)-1)/2)*s-(9/25*l)*b)*b^l ≤ s^2*G ∧
      s^2*G ≤ (s^2-(((l:ℝ)-1)/2)*s+(9/25*l)*b)*b^l) :
    ((l:ℝ)-1)/2*b-1 < (l:ℝ)*d ∧ (l:ℝ)*d < ((l:ℝ)-1)/2*b+1 := by
  have sp : 0 < s := by linarith
  have bp : 0 < b := by linarith
  have tp : 0 < b^l := by positivity
  have u₁ : b*s^2*R^l + b*s ≤ b*s^2*G := by
    have h := mul_le_mul_of_nonneg_left hn.1 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(1/s)=b*s by field_simp] at h
  have u₂ : b*s^2*G ≤ b*s^2*R^l + 5*l*b*s/2 := by
    have h := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(5*l/(2*s))=5*l*b*s/2 by field_simp] at h
  have v₁ := mul_le_mul_of_nonneg_left hd.1 bp.le
  have v₂ := mul_le_mul_of_nonneg_left hd.2 bp.le
  have ht1 := ht 1 (by simpa using hd')
  have h₁ : (((l:ℝ)-1)/2*b-l*d)*s ≤ 9/25*l*b^2 := by
    apply le_of_mul_le_mul_right _ tp
    linarith only [ht1.1,u₁,v₂,show 0 ≤ b*s by positivity]
  have h₂ (k : ℝ) (hk : d ≤ k*b) :
      ((l:ℝ)*d-((l:ℝ)-1)/2*b)*s ≤ (9/25+k^2/2)*l*b^2+s/80 := by
    have h := mul_le_mul_of_nonneg_right (strong_power l b hl (by linarith)) sp.le
    have h' := mul_le_mul_of_nonneg_right hlb (show 0 ≤ (l:ℝ)*b*k^2*b^l by positivity)
    apply le_of_mul_le_mul_right _ tp
    linarith only [h,h',(ht k hk).2,u₂,v₁]
  have h₃ : (l:ℝ)*d < ((l:ℝ)-1)/2*b+2 := by
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [h₂ 1 (by simpa using hd'),hbig,sp]
  have h₄ : d ≤ 1/2*b := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < l by omega) : (0:ℝ) < l)
    linarith only [h₃,hb]
  constructor
  · apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [h₁,hbig,sp]
  · apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [h₂ _ h₄,hbig,sp]

open RightWindow

theorem linear_height (l a m r : ℕ) (hl : 7 ≤ l) (ha : 37 ≤ a) (ho : Odd a)
    (hm : 2*r+2 ≤ m) (hw : (a*m+a+2)/(2*a+1)=r)
    (hc : l*((2*a+1)*r)+a < l*(a*m)) (hla : l ≤ a-1)
    (ht : pref a m l r / pref a r l r = pref a m l (r+1) / pref a (r+1) l (r+1)) :
    2*(r+1) ≤ l*(a+1)^2 ∨
      2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) := by
  rcases le_or_gt (2*(r+1)) (l*(a+1)^2) with h6|h6
  · exact Or.inl h6
  right
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  have hu : (2*a+1)*r ≤ a*m := by
    by_contra! h
    have := Nat.mul_le_mul_left l h.le
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hu' : u+2 ≤ a := by omega
  let A := (a:ℝ)
  let b := A+1
  let s := (r:ℝ)+1
  let d := b-u
  let R := A*((m:ℝ)-r)/s
  have hA : 37 ≤ A := by unfold A; exact_mod_cast ha
  have hAp : 0 < A := by linarith
  have hb : 38 ≤ b := by unfold b; linarith
  have hbp : 0 < b := by linarith
  have hsp : 0 < s := by unfold s; positivity
  have h6' : (l:ℝ)*b^2 < 2*s := by unfold b A s; exact_mod_cast h6
  have hla' : (l:ℝ) ≤ A := by unfold A; exact_mod_cast (show l ≤ a by omega)
  have hs : 1 ≤ s := by unfold s; exact le_add_of_nonneg_left (by positivity)
  have hM : s < (m:ℝ)-r := by
    unfold s
    linarith [show (2:ℝ)*r+2 ≤ m by exact_mod_cast hm]
  have he : R*s=A*((m:ℝ)-r) := div_mul_cancel₀ _ hsp.ne'
  have hr : 3 ≤ R := by
    apply le_of_mul_le_mul_right _ hsp
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hsp.le)
      (mul_le_mul_of_nonneg_left hM.le hAp.le)
  have hd : 0 ≤ d := by
    unfold d b
    linarith [show (u:ℝ)+2 ≤ A by unfold A; exact_mod_cast hu']
  have hd' : d ≤ b := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) u]
  have he' : d=s*(b-R) := by
    have hu : A*m=(2*A+1)*r+u := by unfold A; exact_mod_cast hu
    unfold d b s
    unfold s at he
    linarith only [hu,he]
  let G := pref A m l (r+1) / pref A m l r
  have np := pref_pos A m l r hAp
  have dp := pref_pos A r l r hAp
  have ep := pref_pos A (r+1) l (r+1) hAp
  have hG : G*pref A r l r = pref A (r+1) l (r+1) := by
    unfold G
    rw [div_mul_eq_mul_div,div_eq_iff np.ne',mul_comm (pref A (r+1) l (r+1))]
    exact ((div_eq_div_iff dp.ne' ep.ne').mp ht).symm
  have hN := numerator_growth A R m r l (by omega) (by omega) hAp hM.le he hr
  have hg : R^l+1/s ≤ G ∧ G ≤ R^l+5*l/(2*s) :=
    ⟨(le_div_iff₀ np).mpr hN.1,(div_le_iff₀ np).mpr hN.2⟩
  have hD := growth l hl A r hA hla' h6'.le
  have hlow := scaled_growth l b s G _ _ hbp dp hG (abs_le.mp hD)
  have hpow := fun k => taylor_row l b s d R k (by omega) hbp hs hd hd' he'
  obtain ⟨h₁,h₂⟩ := logic_gap l b s d G R hl hb hs (by unfold b;linarith) h6' hpow hd' hg hlow
  unfold d at h₁ h₂
  have h₁' : 2*(l:ℝ)*u < (l+1)*b+2 := by linarith only [h₁]
  have h₂' : ((l:ℝ)+1)*b < 2*l*u+2 := by linarith only [h₂]
  unfold b A at h₁' h₂'
  have h₁'' : 2*l*u < (l+1)*(a+1)+2 := by exact_mod_cast h₁'
  have h₂'' : (l+1)*(a+1) < 2*l*u+2 := by exact_mod_cast h₂'
  obtain ⟨v,hv⟩ := ho
  have eq : (l+1)*(a+1)=2*((l+1)*(v+1)) := by rw [hv];ring
  rw [hu,mul_add,mul_assoc 2 l u]
  rw [mul_assoc 2 l u] at h₁'' h₂''
  omega

open Finset Nat

private lemma totient_mul_upper (a b : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc p a]
    by_cases h : p ∣ a*b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left p ih
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul (by omega) ih

private lemma totient_ratio (a b : ℕ) (h : a ∣ b) :
    a*b.totient ≤ b*a.totient := by
  obtain ⟨k,hk⟩ := h
  rw [hk,mul_assoc a k a.totient,mul_comm a k]
  exact Nat.mul_le_mul_left a (totient_mul_upper k a)

private lemma class_even (l e q : ℕ) (hl2 : 2 ∣ l)
    (hq : q.Prime) (hodd : Odd q) (hq' : q ∣ l) (hφ : e*l < (2*e+1)*l.totient) :
    2*e+1 < q := by
  have h2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by have := Nat.odd_iff.mp hodd; omega)
  have h := totient_ratio (2*q) l (h2.mul_dvd_of_dvd_of_dvd hl2 hq')
  rw [Nat.totient_mul h2,Nat.totient_prime hq,Nat.totient_prime Nat.prime_two] at h
  by_contra! hh
  have hs : (2*e+1)*(q-1) ≤ 2*q*e := by
    have hp := hq.two_le
    linarith only [congrArg (fun x => (2*e+1)*x) (Nat.sub_add_cancel (by omega : 1 ≤ q)),hh]
  linarith only [Nat.mul_le_mul_left (2*e+1) h,Nat.mul_le_mul_left l hs,
    Nat.mul_lt_mul_of_pos_left hφ hq.pos]

private lemma class_six (l e : ℕ) (he : 0 < e)
    (hφ : e*l < (2*e+1)*l.totient) : ¬6 ∣ l := by
  intro h
  have h1 := totient_ratio 6 l h
  rw [show Nat.totient 6=2 by decide +kernel] at h1
  have he' : 2*e+1 ≤ 3*e := by omega
  have hc : 3*l.totient ≤ l := by omega
  linarith only [Nat.mul_le_mul_right l.totient he',Nat.mul_le_mul_left e hc,hφ]

private lemma prime_linear (l p a e r d : ℕ) (ha : 37 ≤ a)
    (hpow : a=p^e) (hp : p.Prime) (he : 0 < e) (hlp : l ≤ p-1)
    (hrow : 2*(r+1) ≤ l*(a+1)^2)
    (hd : 3 ≤ d) (hdv : d ∣ l)
    (hord : l=d ∨ (Odd d ∧ l=2*d) ∨ (Odd d ∧ e=1 ∧ l=3*d))
    (hcmp : (p^(e*l))^2 ≤ (3*(r+1)^2)^d.totient) :
    e*l < (2*e+1)*d.totient ∧ e*l < (2*e+1)*l.totient ∧
    (l=d ∨ (Odd d ∧ l=2*d)) ∧ ¬6 ∣ l ∧
    (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → 2*e+1 < q) := by
  have h₁ : 10*(a+1)^2 ≤ 11*a^2 := by nlinarith
  have h₂ : 20*(r+1) ≤ 11*p*a^2 := by
    linarith only [hrow,Nat.mul_le_mul_left l h₁,
      Nat.mul_le_mul_right (a^2) (show l ≤ p by omega)]
  have h₃ : 3*(r+1)^2 < (p*a^2)^2 := by
    linarith only [Nat.pow_le_pow_left h₂ 2,show 0<(r+1)^2 by positivity]
  have h₄ := hcmp.trans_lt (Nat.pow_lt_pow_left h₃
    (Nat.totient_pos.mpr (by omega : 0 < d)).ne')
  rw [hpow,←pow_mul p e 2,←pow_succ' p,←pow_mul,←pow_mul,←pow_mul] at h₄
  have h₅ : e*l < (2*e+1)*d.totient := by
    by_contra! h
    apply not_lt_of_ge _ h₄
    exact Nat.pow_le_pow_right hp.pos (by linarith only [h])
  have h₆ := h₅.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.totient_pos.mpr (by omega : 0 < l)) (Nat.totient_dvd_of_dvd hdv)))
  refine ⟨h₅,h₆,?_,class_six l e he h₆,
    fun h q hq hq' hq'' => class_even l e q h hq hq' hq'' h₆⟩
  rcases hord with h|h|⟨_,he,hl⟩
  · exact Or.inl h
  · exact Or.inr h
  rw [he,hl] at h₅
  have := Nat.totient_le d
  omega

private lemma propagate (A B k n : ℕ) (hA : 0 < A) (hAB : A ≤ B)
    (hbase : 3*k*A^k < B^k) (hstep : (k+1)*A ≤ k*B) (hn : k ≤ n) :
    3*n*A^n < B^n := by
  induction n,hn using Nat.le_induction with
  | base => exact hbase
  | succ n nh ih =>
    have h : (n+1)*A ≤ n*B := by nlinarith
    rw [pow_succ A,pow_succ B]
    linarith only [Nat.mul_le_mul_right (A^n) h,
      Nat.mul_lt_mul_of_pos_right ih (show 0 < B by omega)]

private lemma scaled (A B X a n : ℕ) (ha : 0 < a)
    (h : B*X ≤ A*a^3) (hk : 3*n*A^n < B^n) : 3*n*X^n < a^(3*n) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=B^n)
  have h₁ := Nat.pow_le_pow_left h n
  rw [mul_pow,mul_pow,←pow_mul a] at h₁
  linarith only [Nat.mul_le_mul_left (3*n) h₁,
    Nat.mul_lt_mul_of_pos_right hk (show 0 < a^(3*n) by positivity)]

private lemma equality_gap (a n r : ℕ) (ha : 39 ≤ a) (hn : 3 ≤ n)
    (hl : 3*n < 4*(Nat.sqrt a+1)) (hs : 2*(r+1) ≤ 3*n*(a+1)^2)
    (hap : ¬a.Prime) (hao : Odd a) (h3 : 3∣a → 2∣3*n) :
    3*n*(2*r+1)^n < a^(3*n) := by
  by_cases h : 8 ≤ n
  · have hh : 3*(3*n)+4 ≤ 2*a := by
      by_cases h7 : 7 ≤ Nat.sqrt a
      · nlinarith [Nat.sqrt_le a]
      have h39 : a ≠ 39 ∨ 2∣3*n := or_iff_not_imp_left.mpr fun h => h3 (by omega)
      have h41 : a ≠ 41 := by intro h;rw [h] at hap;exact hap (by decide)
      have := Nat.odd_iff.mp hao
      omega
    have hb := propagate 2 3 8 n (by decide) (by decide) (by decide) (by decide) h
    apply scaled 2 3 _ _ _ (by omega) _ hb
    linarith only [Nat.mul_le_mul_right ((a+1)^2) hh,hs,Nat.zero_le a]
  have hb : 3*n*(3*n)^n < 35^n := by interval_cases n <;> decide
  apply scaled (3*n) 35 _ _ _ (by omega) _ hb
  linarith only [Nat.mul_le_mul_left (3*n) (show 35*(a+1)^2 ≤ a^3 by
    nlinarith [Nat.mul_le_mul_right ((a+1)^2) ha]),Nat.mul_le_mul_left 35 hs]

private lemma ordinary_gap (a n l r : ℕ) (ha : 37 ≤ a) (hl : 7 ≤ l) (hla : l ≤ a-1)
    (hl' : l < 4*(Nat.sqrt a+1)) (hs : 2*(r+1) ≤ l*(a+1)^2)
    (hap : ¬a.Prime) (hao : Odd a) (h3 : 3∣a → 2∣l)
    (hdiv : a^l ≤ Nat.gcd l (a^l)*(2*r+1)^n) : l<3*n := by
  have ha' : 39 ≤ a := by
    have h37 : a ≠ 37 := by intro h;rw [h] at hap; exact hap (by decide)
    have := Nat.odd_iff.mp hao
    omega
  have hgl : Nat.gcd l (a^l) ≤ l := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hh := hdiv.trans (Nat.mul_le_mul_right _ hgl)
  by_contra! h
  rcases eq_or_lt_of_le h with he|he
  · subst l
    exact (not_lt_of_ge hh) (equality_gap a n r ha' (by omega) hl' hs hap hao h3)
  have h0 : l+2 ≤ a := by
    by_cases h6 : Nat.sqrt a ≤ 6
    · omega
    nlinarith [Nat.sqrt_le a]
  have hrow : 2*r+1 ≤ a^3 := by
    linarith only [Nat.mul_le_mul_right ((a+1)^2) h0,hs,Nat.zero_le a]
  have hu : l*(2*r+1)^n < a^l := by
    calc
      _ ≤ l*(a^3)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrow n)
      _ < a*(a^3)^n := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = a^(3*n+1) := by rw [←pow_mul,←pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) he
  exact (not_lt_of_ge hh) hu

theorem refined_window (l a m r : ℕ) (hl : 7 ≤ l) (ha : 37 ≤ a) (ho : Odd a)
    (hm : 2*r+2 ≤ m) (hw : (a*m+a+2)/(2*a+1)=r)
    (hc : l*((2*a+1)*r)+a < l*(a*m)) (hla : l ≤ a-1)
    (hco : ¬a.Prime → l < 4*(Nat.sqrt a+1))
    (hpp : ∀ p e : ℕ, p.Prime → 0 < e → a=p^e → l ∣ p-1)
    (hwit : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1)
    (hres : 2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
      ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ l ∣ p-1)
    (hcy : let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
      let w := (a.primeFactors.image f).sum Nat.totient
      a^l ≤ Nat.gcd l (a^l)*(2*r+1)^w ∧
      l < 4*w ∧ w ≤ a.primeFactors.card*l.totient ∧
      (∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ a →
        let d := f p
        let k := e*l-padicValNat p l
        2 ≤ d ∧ d ∣ Nat.gcd l (p-1) ∧ p^k ∣ (r+1)^d-r^d ∧
        p^k ≤ (2*r+1)^d.totient ∧
        (¬ p ∣ 2*r+1 → 3 ≤ d ∧ (p^k)^2 ≤ (3*(r+1)^2)^d.totient)) ∧
      (∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
        let d := f p
        3 ≤ d ∧ d ∣ l ∧ e*l < 2*(e+1)*d.totient ∧ e*l < 2*(e+1)*l.totient ∧
        (l=d ∨ (Odd d ∧ l=2*d) ∨ (Odd d ∧ e=1 ∧ l=3*d)) ∧
        ¬210 ∣ l ∧ (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → e+1 < q)))
    (ht : RightWindow.pref a m l r / RightWindow.pref a r l r =
      RightWindow.pref a m l (r+1) / RightWindow.pref a (r+1) l (r+1)) :
    let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
    let w := (a.primeFactors.image f).sum Nat.totient
    ((2*(r+1) ≤ l*(a+1)^2 ∧ l < 3*w) ∨
      2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1)) ∧
    (∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
      let d := f p
      2*(r+1) ≤ l*(a+1)^2 ∧
      e*l < (2*e+1)*d.totient ∧ e*l < (2*e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d)) ∧ ¬6 ∣ l ∧
      (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → 2*e+1 < q)) := by
  let f := fun p : ℕ => orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)
  obtain ⟨hdiv,_,_,hsz,hprior⟩ := hcy
  have hbound := linear_height l a m r hl ha ho hm hw hc hla ht
  have hprime : ∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
      let d := f p
      2*(r+1) ≤ l*(a+1)^2 ∧
      e*l < (2*e+1)*d.totient ∧ e*l < (2*e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d)) ∧ ¬6 ∣ l ∧
      (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → 2*e+1 < q) := by
    intro p e hp he hpow
    have hd := hpp p e hp he hpow
    have hid (q : ℕ) (hq : q.Prime) (hqa : q ∣ a) : q=p := by
      rw [hpow] at hqa
      exact ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqa)).resolve_left hq.ne_one
    have hr : 2*(r+1) ≤ l*(a+1)^2 := by
      rcases hbound with h|h
      · exact h
      obtain ⟨q,hq,hqa,hn⟩ := hres h
      rw [hid q hq hqa] at hn
      exact (hn hd).elim
    obtain ⟨q,hq,hqa,hno⟩ := hwit
    rw [hid q hq hqa] at hno
    have h₀ : padicValNat p l=0 := by
      by_contra! h
      have h₁ : p ∣ l := (dvd_pow_self p h).trans pow_padicValNat_dvd
      have hp2 := hp.two_le
      have := Nat.le_of_dvd (by omega : 0 < p-1) (h₁.trans hd)
      omega
    have hs := ((hsz p e hp he (dvd_of_eq hpow.symm)).2.2.2.2 hno).2
    rw [h₀,Nat.sub_zero] at hs
    obtain ⟨hd3,hdv,_,_,hord,_⟩ := hprior p e hp he hpow
    have hlp := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le;omega) hd
    exact ⟨hr,prime_linear l p a e r _ ha hpow hp he hlp hr hd3 hdv hord hs⟩
  refine ⟨?_,hprime⟩
  rcases hbound with h|h
  · refine Or.inl ⟨h,?_⟩
    by_cases hp : a.Prime
    · have hf := (hprime a 1 hp (by decide) (pow_one _).symm).2.1
      have hs : a.primeFactors={a} := by
        simpa only [pow_one] using (Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) hp)
      simpa only [hs,Finset.image_singleton,Finset.sum_singleton,one_mul,
        show 2*1+1=(3:ℕ) by decide,f] using hf
    have h3 (hv : 3 ∣ a) : 2 ∣ l := by
      obtain ⟨hdv,hg,_⟩ := hsz 3 1 (by decide) (by decide) (by simpa using hv)
      have h2 := Nat.le_of_dvd (by decide : 0<3-1) (hg.trans (Nat.gcd_dvd_right _ _))
      have hh : f 3 ∣ l := hg.trans (Nat.gcd_dvd_left _ _)
      rw [show f 3=2 from Nat.le_antisymm h2 hdv] at hh
      exact hh
    exact ordinary_gap a _ l r ha hl hla (hco hp) h hp ho h3 hdiv
  · exact Or.inr h

end
end Coupled

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := Coupled.refined_window
