import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Explicit finite bounds at each odd weight of the right boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Scott Schubr's Theorem 1.2 in the seventh edition of *Location and
uniqueness of the maximum in generalized Glasby–Paseman sequences*
establishes eventual uniqueness at each fixed odd weight. Here a
discrete proof gives numerical bounds on both the exponent and the
row, uniform in the weight. The arithmetic input is pRizz's prime
divisor condition in R1.H3.R1.H2.R1. We use and extend the prefix
and Pascal identities from the preceding H1 proofs on this branch.

Put b=a+1, s=r+1, u=am−(2a+1)r. The normalized growth of the
complete rows differs from 1−(l−1)/(2s) by at most 4l³b/(3s²).
To see this, let t=a−bi/s at each column. Its two adjacent entries
are proportional to 1+t and 1−t/a. The finite geometric sums below
give a second-order estimate for their l-th powers, uniform on the
whole interval −1≤t≤a. The first three moments of the difference
of the powers telescope along the row.

For R=a(m−r)/s the prefix growth is between R^l+1/s and R^l+5l/(2s).
The lower correction 1/s controls even the equality 2lu=(l+1)b.
Otherwise the integer gap gives a polynomial row bound. Combining
it with the prime divisor condition yields l<12a in every case.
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

namespace UniformRight
open RightWindow

noncomputable def geo (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x^i

noncomputable def C (p t : ℝ) (n : ℕ) : ℝ :=
  (geo (1+t) n+p*geo (1-p*t) n)/(1+p)

noncomputable def U (p t : ℝ) (n : ℕ) : ℝ :=
  (geo (1+t) n-p^2*geo (1-p*t) n)/(1+p)

noncomputable def V (p t : ℝ) (n : ℕ) : ℝ :=
  (geo (1+t) n+p^3*geo (1-p*t) n)/(1+p)

noncomputable def S (p t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, C p t i

private lemma geo_succ (x : ℝ) (n : ℕ) : geo x (n+1)=geo x n+x^n :=
  Finset.sum_range_succ _ _

private lemma geo_pow (x : ℝ) (n : ℕ) : x^n=1+(x-1)*geo x n := by
  induction n with
  | zero => simp [geo]
  | succ i ih => rw [geo_succ,pow_succ,ih]; ring

private lemma geo_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ geo x n := by
  exact Finset.sum_nonneg (fun _ _ => pow_nonneg hx _)

private lemma C_succ (p t : ℝ) (n : ℕ) (hp : 0 < p) :
    C p t (n+1)=C p t n + 1 + t*U p t n := by
  unfold C U
  rw [geo_succ,geo_succ,geo_pow (1+t),geo_pow (1-p*t)]
  field_simp
  ring

private lemma U_succ (p t : ℝ) (n : ℕ) (hp : 0 < p) :
    U p t (n+1)=U p t n + (1-p) + t*V p t n := by
  unfold U V
  rw [geo_succ,geo_succ,geo_pow (1+t),geo_pow (1-p*t)]
  field_simp
  ring

private lemma geo_difference (p t : ℝ) (n : ℕ) (hp : 0 < p) :
    (1+t)^n-(1-p*t)^n = (1+p)*t*C p t n := by
  rw [geo_pow (1+t),geo_pow (1-p*t),C]
  field_simp
  ring

private lemma geo_defect (p t : ℝ) (n : ℕ) (hp : 0 < p) :
    p*(1+t)^n+(1-p*t)^n-(1+p) = p*(1+p)*t^2*S p t n := by
  have h : geo (1+t) n - geo (1-p*t) n = (1+p)*t*S p t n := by
    unfold S geo
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => geo_difference p t i hp)
  rw [geo_pow (1+t),geo_pow (1-p*t)]
  linear_combination p*t*h

private lemma C_nonneg (p t : ℝ) (n : ℕ) (hp : 0 < p)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) : 0 ≤ C p t n := by
  unfold C
  have := geo_nonneg hx n
  have := geo_nonneg hy n
  positivity

private lemma C_le (p t : ℝ) (n : ℕ) (hp : 0 < p)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) : C p t n ≤ C p t (n+1) := by
  unfold C
  rw [geo_succ,geo_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [pow_nonneg hx n,mul_nonneg hp.le (pow_nonneg hy n)]

private lemma C_controls (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    0 ≤ V p t n ∧ V p t n ≤ C p t n ∧ |U p t n| ≤ C p t n := by
  have gx := geo_nonneg hx n
  have gy := geo_nonneg hy n
  have hb : 0 < 1+p := by linarith
  unfold U V C
  refine ⟨by positivity,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ hb.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_of_le_one hp.le hp' (by decide : 1 ≤ 3)) gy)
  · rw [abs_div,abs_of_pos hb]
    apply div_le_div_of_nonneg_right _ hb.le
    rw [abs_le]
    have := mul_le_mul_of_nonneg_right (show p^2 ≤ p by nlinarith) gy
    constructor <;> linarith [mul_nonneg hp.le gy,mul_nonneg (sq_nonneg p) gy]

private lemma U_error (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    0 ≤ t*(U p t n-(n:ℝ)*(1-p)) ∧
      t*(U p t n-(n:ℝ)*(1-p)) ≤ (n:ℝ)*t^2*C p t n := by
  induction n with
  | zero => simp [U,geo]
  | succ n ih =>
    obtain ⟨v0,v1,_⟩ := C_controls p t n hp hp' hx hy
    have h := C_le p t n hp hx hy
    rw [U_succ p t n hp,Nat.cast_succ]
    constructor
    · linarith only [ih.1,mul_nonneg (sq_nonneg t) v0]
    · linarith only [ih.2,mul_le_mul_of_nonneg_left v1 (sq_nonneg t),
        mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*t^2 by positivity)]

private lemma C_linear (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    |C p t n-(n:ℝ)| ≤ (n:ℝ)*|t| *C p t n := by
  induction n with
  | zero => simp [C,geo]
  | succ n ih =>
    have hu := (C_controls p t n hp hp' hx hy).2.2
    have h := C_le p t n hp hx hy
    rw [C_succ p t n hp,Nat.cast_succ,show C p t n+1+t*U p t n-((n:ℝ)+1)=
      (C p t n-n)+t*U p t n by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    rw [← C_succ p t n hp]
    linarith only [ih,mul_le_mul_of_nonneg_left hu (abs_nonneg t),
      mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*|t| by positivity)]

private lemma C_error (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    let E := C p t n-(n:ℝ)-(1-p)*n*(n-1)/2*t
    0 ≤ E ∧ E ≤ (n:ℝ)*(n-1)/2*t^2*C p t n := by
  induction n with
  | zero => simp [C,geo]
  | succ n ih =>
    dsimp only at ih ⊢
    have h := C_le p t n hp hx hy
    have v := U_error p t n hp hp' hx hy
    have e := C_succ p t n hp
    rw [Nat.cast_succ]
    constructor
    · linarith only [ih.1,v.1,e]
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*n/2*t^2 by positivity)
      linarith only [ih.2,v.2,e,h']

private lemma S_error (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    let E := S p t n-(n:ℝ)*(n-1)/2-(1-p)*n*(n-1)*(n-2)/6*t
    0 ≤ E ∧ E ≤ (n:ℝ)*(n-1)*(n-2)/6*t^2*C p t n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    dsimp only at ih ⊢
    have h := C_le p t n hp hx hy
    have v := C_error p t n hp hp' hx hy
    have e : S p t (n+1) = S p t n + C p t n := Finset.sum_range_succ _ _
    rw [Nat.cast_succ]
    constructor
    · linarith only [ih.1,v.1,e]
    · have nn : 0 ≤ (n:ℝ)*(n-1) := by
        cases n with
        | zero => norm_num
        | succ k => push_cast; ring_nf; positivity
      have h' := mul_le_mul_of_nonneg_left h
        (show 0 ≤ ((n:ℝ)+1)*((n:ℝ)*(n-1))/6*t^2 by positivity)
      linarith only [ih.2,v.2,e,h']

noncomputable def alpha (n : ℕ) : ℝ := ((n:ℝ)-1)/2
noncomputable def beta (n : ℕ) (p : ℝ) : ℝ := (1-p)*((n:ℝ)^2-1)/12
noncomputable def bound (n : ℕ) : ℝ := (n:ℝ)^3/3

theorem beta_bounds (p : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 1 ≤ n) :
    0 ≤ beta n p ∧ beta n p ≤ (n:ℝ)^2/12 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold beta
  constructor <;> nlinarith [mul_nonneg hp.le (show 0 ≤ (n:ℝ)^2-1 by nlinarith),
    mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ (n:ℝ)^2-1 by nlinarith)]

theorem uniform_error (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 1 ≤ n)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    let E := S p t n-alpha n*C p t n+beta n p*t*C p t n
    (-bound n*t^2*C p t n ≤ E ∧ E ≤ bound n*t^2*C p t n) := by
  intro E
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ca : 0 ≤ alpha n := by unfold alpha; linarith
  obtain ⟨hb,hb'⟩ := beta_bounds p n hp hp' hn
  obtain ⟨hC,hC'⟩ := C_error p t n hp hp' hx hy
  obtain ⟨hS,hS'⟩ := S_error p t n hp hp' hx hy
  have hT : |beta n p*t*(C p t n-n)| ≤ (n:ℝ)^3/12*t^2*C p t n := by
    rw [abs_mul,abs_mul,abs_of_nonneg hb]
    apply le_trans (mul_le_mul_of_nonneg_left (C_linear p t n hp hp' hx hy)
      (mul_nonneg hb (abs_nonneg t)))
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb' (abs_nonneg t))
      (mul_nonneg (by positivity) (C_nonneg p t n hp hx hy)))
    have ht : |t| * |t| = t^2 := by rw [←sq, sq_abs]
    exact le_of_eq (by linear_combination ((n:ℝ)^3/12*C p t n)*ht)
  have hpos := mul_nonneg (sq_nonneg t) (C_nonneg p t n hp hx hy)
  have hn1 : (n:ℝ)*(n-1)*(n-2)/6 ≤ (n:ℝ)^3/4 := by
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]
  have hn2 : alpha n*((n:ℝ)*(n-1)/2) ≤ (n:ℝ)^3/4 := by
    unfold alpha
    nlinarith
  have he := mul_nonneg ca hC
  have he' := mul_le_mul_of_nonneg_left hC' ca
  have t1 := mul_le_mul_of_nonneg_right hn1 hpos
  have t2 := mul_le_mul_of_nonneg_right hn2 hpos
  obtain ⟨T,T'⟩ := abs_le.mp hT
  unfold E alpha beta bound
  unfold alpha at he he' t2
  unfold beta at T T'
  constructor <;> linarith only [he,he',hS,hS',T,T',t1,t2]

private lemma upper_tangent (x y : ℝ) (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : 1 ≤ n) : x^n-y^n ≤ n*(x-y)*x^(n-1) := by
  rcases lt_or_eq_of_le hx with h|h
  · have ht := one_add_mul_le_pow (show -2 ≤ y/x-1 by linarith [div_nonneg hy h.le]) n
    rw [show 1+(y/x-1)=y/x by ring,div_pow] at ht
    have hc := (le_div_iff₀ (pow_pos h n)).mp ht
    rw [show x^n=x*x^(n-1) by rw [←pow_succ',show n-1+1=n by omega]] at hc ⊢
    field_simp at hc
    linarith only [hc]
  · subst x
    rcases eq_or_lt_of_le hn with he|he
    · subst n
      simp
    rw [zero_pow (by omega : n≠0),zero_pow (by omega : n-1≠0)]
    linarith [pow_nonneg hy n]

theorem uniform_local (p t z x y : ℝ) (n : ℕ)
    (hp : 0 < p) (hp' : p ≤ 1) (hn : 1 ≤ n)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) (hz : 0 ≤ z)
    (ex : x=(1+t)*z) (ey : y=(1-p*t)*z) :
    let W := x^n-y^n
    let E := p*x^n+y^n-(1+p)*z^n-(p*alpha n)*(t*W)+(p*beta n p)*(t^2*W)
    W ≤ n*(1+p)*(t*x^n) ∧ n*(1+p)*(t*y^n) ≤ W ∧
    t^2*x^n ≤ t*W+t^2*W ∧
    -(p*bound n)*(t^3*W) ≤ E ∧ E ≤ (p*bound n)*(t^3*W) := by
  intro W E
  have e : W=(1+p)*t*C p t n*z^n := by
    unfold W
    rw [ex,ey,mul_pow,mul_pow,←sub_mul,geo_difference p t n hp]
  have z0 := pow_nonneg hz n
  have np := (show (0:ℝ) ≤ n by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · have h := upper_tangent _ _ n hx hy hn
    have h' := mul_le_mul_of_nonneg_right h z0
    have hj := mul_nonneg (mul_nonneg (mul_nonneg np (show 0 ≤ 1+p by positivity))
      (sq_nonneg t)) (mul_nonneg (pow_nonneg hx (n-1)) z0)
    unfold W
    rw [ex,ey,mul_pow,mul_pow]
    rw [show (1+t)^n=(1+t)*(1+t)^(n-1) by
      rw [←pow_succ',show n-1+1=n by omega]] at h' ⊢
    linarith only [h',hj]
  · have h := upper_tangent _ _ n hy hx hn
    have h' := mul_le_mul_of_nonneg_right h z0
    have hj := mul_nonneg (mul_nonneg (mul_nonneg np (show 0 ≤ p*(1+p) by positivity))
      (sq_nonneg t)) (mul_nonneg (pow_nonneg hy (n-1)) z0)
    unfold W
    rw [ex,ey,mul_pow,mul_pow]
    rw [show (1-p*t)^n=(1-p*t)*(1-p*t)^(n-1) by
      rw [←pow_succ',show n-1+1=n by omega]] at h' ⊢
    linarith only [h',hj]
  · have he : (1+t)^(n-1) ≤ (1+p)*C p t n := by
      rw [C,mul_div_cancel₀ _ (show 1+p ≠ 0 by positivity)]
      have h : (1+t)^(n-1) ≤ geo (1+t) n := by
        exact Finset.single_le_sum (f:=fun i => (1+t)^i) (fun i _ => pow_nonneg hx i)
          (Finset.mem_range.mpr (show n-1 < n by omega))
      linarith [mul_nonneg hp.le (geo_nonneg hy n)]
    rw [ex,e,mul_pow,show (1+t)^n=(1+t)*(1+t)^(n-1) by
      rw [←pow_succ',show n-1+1=n by omega]]
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hx (sq_nonneg t)) z0)]
  · let D := S p t n-alpha n*C p t n+beta n p*t*C p t n
    let K := p*(1+p)*t^2*z^n
    have he : E = K*D := by
      have h := geo_defect p t n hp
      unfold E
      rw [e,ex,ey,mul_pow,mul_pow]
      unfold K D
      linear_combination z^n*h
    obtain ⟨h₁,h₂⟩ := uniform_error p t n hp hp' hn hx hy
    have kp : 0 ≤ K := by unfold K; positivity
    rw [he,e]
    unfold D
    have i := mul_le_mul_of_nonneg_left h₁ kp
    have j := mul_le_mul_of_nonneg_left h₂ kp
    unfold K at i j ⊢
    constructor <;> linarith only [i,j]

noncomputable def radius (n : ℕ) : ℝ := 4*(n:ℝ)^3/3

private lemma scalar (n : ℕ) (hn : 1 ≤ n) (p h D M M₂ S₁ S₂ S₃ Z : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (hh' : h ≤ 1/6)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hm' : M ≤ h*D)
    (hv : M₂ ≤ S₁+S₂)
    (e₁ : S₁=h*D) (e₂ : S₂=h*(2*M-h*D)) (e₃ : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hlo : -(p*bound n)*S₃ ≤ p*D+D-(1+p)*Z-(p*alpha n)*S₁+(p*beta n p)*S₂)
    (hhi : p*D+D-(1+p)*Z-(p*alpha n)*S₁+(p*beta n p)*S₂ ≤ p*bound n*S₃) :
    -(radius n)*p*h^2*D ≤ (1+p)*(D-Z)-(p*alpha n)*h*D ∧
    (1+p)*(D-Z)-(p*alpha n)*h*D ≤ radius n*p*h^2*D := by
  have h2 : -(h^2*D) ≤ S₂ ∧ S₂ ≤ h^2*D := by
    constructor <;> nlinarith [mul_nonneg hh.le hm,mul_le_mul_of_nonneg_left hm' hh.le]
  have h3 : S₃ ≤ 11/3*h^2*D := by
    have hm₂ : M₂ ≤ h*D+h^2*D := by linarith [h2.2]
    nlinarith [mul_nonneg (sq_nonneg h) hm, mul_le_mul_of_nonneg_left hm₂ hh.le,
      mul_le_mul_of_nonneg_right hh' (show 0 ≤ h^2*D by positivity)]
  have hc := beta_bounds p n hp hp' hn
  have hu : -((n:ℝ)^2/12)*(h^2*D) ≤ beta n p*S₂ ∧ beta n p*S₂ ≤ (n:ℝ)^2/12*(h^2*D) := by
    have := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ h^2*D by positivity)
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 hc.1,mul_le_mul_of_nonneg_left h2.2 hc.1]
  have h' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ p*bound n by unfold bound; positivity)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_right hn' (show 0 ≤ p*(n:ℝ)^2*h^2*D by positivity)
  unfold bound at h' hlo hhi
  unfold radius
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hp.le,
    mul_le_mul_of_nonneg_left hu.2 hp.le,h',hh, congrArg (fun u : ℝ => p*alpha n*u) e₁,
    hlo,hhi,show 0 ≤ p*(n:ℝ)^3*h^2*D by positivity]

private lemma sum_shift (I : Finset ℕ) (x y t : ℕ → ℝ) (h : ℝ)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i) :
    (∑ i ∈ I, y i) = (∑ i ∈ I, x i) ∧
    (∑ i ∈ I, t i * y i) = (∑ i ∈ I, t i*x i) - h*(∑ i ∈ I, x i) ∧
    (∑ i ∈ I, t i*(x i-y i)) = h*(∑ i ∈ I, x i) ∧
    (∑ i ∈ I, (t i)^2*(x i-y i)) =
      h*(2*(∑ i ∈ I, t i*x i)-h*(∑ i ∈ I, x i)) ∧
    (∑ i ∈ I, (t i)^3*(x i-y i)) =
      h*(3*(∑ i ∈ I, (t i)^2*x i)-3*h*(∑ i ∈ I, t i*x i)+h^2*(∑ i ∈ I, x i)) := by
  have t0 := ht (fun _ => 1)
  simp only [one_mul,sub_self,zero_mul,Finset.sum_sub_distrib,Finset.sum_const_zero] at t0
  have t1 := ht (fun x => x)
  simp only [sub_sub_cancel,← Finset.mul_sum] at t1
  refine ⟨(sub_eq_zero.mp t0).symm,?_,t1,?_,?_⟩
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

private lemma aggregate (n : ℕ) (hn : 1 ≤ n) (I : Finset ℕ) (x y z t : ℕ → ℝ) (p h : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (hh' : h ≤ 1/6)
    (hd : 0 ≤ ∑ i ∈ I, x i)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i)
    (hk : ∀ i ∈ I,
      let W := x i - y i
      let E := p*x i+y i-(1+p)*z i-(p*alpha n)*(t i*W)+(p*beta n p)*((t i)^2*W)
      W ≤ n*(1+p)*(t i*x i) ∧ n*(1+p)*(t i*y i) ≤ W ∧
      (t i)^2*x i ≤ t i*W+(t i)^2*W ∧
      -(p*bound n)*((t i)^3*W) ≤ E ∧ E ≤ p*bound n*((t i)^3*W)) :
    let D := ∑ i ∈ I, x i
    let Z := ∑ i ∈ I, z i
    (-(radius n)*p*h^2*D ≤ (1+p)*(D-Z)-(p*alpha n)*h*D ∧
    (1+p)*(D-Z)-(p*alpha n)*h*D ≤ radius n*p*h^2*D) := by
  intro D Z
  obtain ⟨hy,hy',e₁,e₂,e₃⟩ := sum_shift I x y t h ht
  have h₁ := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).1)
  have h₂ := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.1)
  have h₃ := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.1)
  have hlo := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.2.1)
  have hhi := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.2.2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hy,hy',
    sub_self] at h₁ h₂ h₃ hlo hhi
  apply scalar n hn _ _ _ _ _ _ _ _ _ hp hp' hh hh' hd _ _ h₃ e₁ e₂ e₃ hlo hhi
  · exact nonneg_of_mul_nonneg_right h₁ (by positivity)
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₂ (by positivity))

noncomputable def angle (a : ℝ) (r i : ℕ) : ℝ :=
  (a+1)*i/((r : ℝ)+1)-a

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

private lemma clear_scale (n : ℕ) (a s D Z : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h :
      let p := 1/a
      let h := (a+1)/s
      (-(radius n)*p*h^2*D ≤ (1+p)*(D-Z)-(p*alpha n)*h*D ∧
      (1+p)*(D-Z)-(p*alpha n)*h*D ≤ radius n*p*h^2*D)) :
    -(radius n)*(a+1)*D ≤ s^2*(D-Z)-alpha n*s*D ∧
    s^2*(D-Z)-alpha n*s*D ≤ radius n*(a+1)*D := by
  dsimp only at h
  have hb : 0 < a+1 := by linarith
  have hp : 0 < a*s^2/(a+1) := by positivity
  have e : a*s^2/(a+1)*((1+1/a)*(D-Z)-(1/a*alpha n)*((a+1)/s)*D)=s^2*(D-Z)-alpha n*s*D := by
    field_simp
  have e' (c : ℝ) : a*s^2/(a+1)*(c*(1/a)*((a+1)/s)^2*D)=c*(a+1)*D := by
    field_simp
  have hi := mul_le_mul_of_nonneg_left h.1 hp.le
  have hj := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [e,e'] at hi hj
  exact ⟨hi,hj⟩

/-- A finite error estimate uniform in the exponent and the weight. -/
theorem growth (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (r : ℕ) (ha : 5 ≤ a) (hs : 6*(a+1) ≤ (r:ℝ)+1) :
    let s := (r:ℝ)+1
    let D := pref a r n r
    let Z := pref a (r+1) n (r+1)/(a+1)^n
    (-(radius n)*(a+1)*D ≤ s^2*(D-Z)-alpha n*s*D ∧
    s^2*(D-Z)-alpha n*s*D ≤ radius n*(a+1)*D) := by
  intro s D Z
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
  have pu : p ≤ 1 := by unfold p; field_simp; linarith
  have hh : 0 < h := by unfold h; positivity
  have hu : h ≤ 1/6 := by
    unfold h s
    field_simp
    linarith
  apply clear_scale n a s D Z ha0 hs0
  rw [eD,eZ]
  apply aggregate n hn I X Y W t p h pp pu hh hu _ (weighted_shift n hn a r t h et)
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
    exact uniform_local p (t i) _ _ _ n pp pu hn (by linarith) h₂ (by unfold row; positivity) hx hy
  · apply Finset.sum_nonneg
    intro i _
    unfold X row
    positivity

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

private lemma taylor_row (l : ℕ) (b s d R : ℝ) (hl : 4 ≤ l)
    (hb : 0 < b) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ b)
    (he : d=s*(b-R)) :
    (b*s^2-l*d*s)*b^l ≤ b*s^2*R^l ∧
      b*s^2*R^l ≤ (b*s^2-l*d*s+(l:ℝ)^2*b/2)*b^l := by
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
    have ht : s*t ≤ 1 := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [te,hd']
    have ht' : (s*t)^2 ≤ 1 := by nlinarith [mul_nonneg sp.le t0]
    have h := mul_le_mul (show (l:ℝ)*(l-1) ≤ (l:ℝ)^2 by linarith) ht'
      (sq_nonneg _) (sq_nonneg (l:ℝ))
    linarith only [ets,mul_le_mul_of_nonneg_left high (show 0 ≤ b*s^2 by positivity),
      mul_le_mul_of_nonneg_left h hb.le]

private lemma strong_power (l : ℕ) (b : ℝ) (hl : 4 ≤ l) (hb : 6 ≤ b) :
    10*l*b ≤ b^l := by
  induction l,hl using Nat.le_induction with
  | base =>
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hb 3
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ b)]
  | succ n hn ih =>
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    have h : 10*((n:ℝ)+1) ≤ 10*n*b := by nlinarith
    exact mul_le_mul_of_nonneg_right (h.trans ih) (by linarith)

private lemma scaled_growth (l : ℕ) (b s G D E : ℝ)
    (hb : 0 < b) (hd : 0 < D) (hg : G*D=E)
    (hw : -(radius l)*b*D ≤ s^2*(D-E/b^l)-alpha l*s*D ∧
      s^2*(D-E/b^l)-alpha l*s*D ≤ radius l*b*D) :
    (s^2-alpha l*s-radius l*b)*b^l ≤ s^2*G ∧
    s^2*G ≤ (s^2-alpha l*s+radius l*b)*b^l := by
  have hc : s^2*(D-E/b^l)-alpha l*s*D =
      ((s^2-alpha l*s)*b^l*D-s^2*E)/b^l := by
    field_simp
    ring
  rw [hc,le_div_iff₀ (by positivity : 0 < b^l),div_le_iff₀ (by positivity : 0 < b^l)] at hw
  rw [← hg] at hw
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [hw.1,hw.2]

private lemma logic_gap (l : ℕ) (b s d G R : ℝ) (hl : 4 ≤ l) (hb : 6 ≤ b) (hs : 1 ≤ s)
    (ht : (b*s^2-l*d*s)*b^l ≤ b*s^2*R^l ∧
      b*s^2*R^l ≤ (b*s^2-l*d*s+(l:ℝ)^2*b/2)*b^l)
    (hn : R^l+1/s ≤ G ∧ G ≤ R^l+5*l/(2*s))
    (hd : (s^2-alpha l*s-radius l*b)*b^l ≤ s^2*G ∧
      s^2*G ≤ (s^2-alpha l*s+radius l*b)*b^l)
    (hj : alpha l*b=(l:ℝ)*d ∨ alpha l*b+1/2 ≤ (l:ℝ)*d ∨
       (l:ℝ)*d+1/2 ≤ alpha l*b) :
    s ≤ 8*(l:ℝ)^3*b^2 ∨ (alpha l*b=(l:ℝ)*d ∧ s ≤ 8*(l:ℝ)^3*b^(l+1)) := by
  have sp : 0 < s := by linarith
  have bp : 0 < b := by linarith
  have l₀ : (4:ℝ) ≤ l := by exact_mod_cast hl
  have tp : 0 < b^l := by positivity
  have u₁ : b*s^2*R^l + b*s ≤ b*s^2*G := by
    have h := mul_le_mul_of_nonneg_left hn.1 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(1/s)=b*s by field_simp] at h
  have u₂ : b*s^2*G ≤ b*s^2*R^l + 5*l*b*s/2 := by
    have h := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(5*l/(2*s))=5*l*b*s/2 by field_simp] at h
  have v₁ := mul_le_mul_of_nonneg_left hd.1 bp.le
  have v₂ := mul_le_mul_of_nonneg_left hd.2 bp.le
  unfold radius at v₁ v₂
  rcases hj with he|he|he
  · right
    refine ⟨he,?_⟩
    rw [pow_succ b l]
    apply le_of_mul_le_mul_left _ bp
    linarith only [ht.1,u₁,v₂,congrArg (fun x : ℝ => x*s*b^l) he,
      show 0 ≤ (l:ℝ)^3*b^l*b^2 by positivity]
  · left
    have h := mul_le_mul_of_nonneg_right (strong_power l b hl hb) sp.le
    have h' := mul_le_mul_of_nonneg_right he (show 0 ≤ s*b^l by positivity)
    have hh : (l:ℝ)^2*b*b^l ≤ (l:ℝ)^3*b^2*b^l := by
      have hf : 1 ≤ (l:ℝ)*b := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (l:ℝ)^2*b*b^l by positivity)]
    apply le_of_mul_le_mul_right _ tp
    linarith only [h,h',hh,ht.2,u₂,v₁,show 0 ≤ (l:ℝ)^3*b^2*b^l by positivity]
  · left
    have h' := mul_le_mul_of_nonneg_right he (show 0 ≤ s*b^l by positivity)
    apply le_of_mul_le_mul_right _ tp
    linarith only [h',ht.1,u₁,v₂,show 0 ≤ b*s by positivity,
      show 0 ≤ (l:ℝ)^3*b^2*b^l by positivity]

theorem analytic_height (a m r l u : ℕ) (ha : 5 ≤ a) (hl : 4 ≤ l) (hm : 2*r+2 ≤ m)
    (hu : a*m=(2*a+1)*r+u) (hu' : u+2 ≤ a)
    (ht : pref a m l r / pref a r l r = pref a m l (r+1) / pref a (r+1) l (r+1)) :
    r+1 ≤ 8*l^3*(a+1)^2 ∨
      (2*l*u=(l+1)*(a+1) ∧ r+1 ≤ 8*l^3*(a+1)^(l+1)) := by
  by_cases h6 : 6*(a+1) ≤ r+1
  · let A := (a:ℝ)
    let b := A+1
    let s := (r:ℝ)+1
    let d := b-u
    let R := A*((m:ℝ)-r)/s
    have hA : 5 ≤ A := by unfold A; exact_mod_cast ha
    have hAp : 0 < A := by linarith
    have hb : 6 ≤ b := by unfold b; linarith
    have hbp : 0 < b := by linarith
    have hsp : 0 < s := by unfold s; positivity
    have h6' : 6*b ≤ s := by unfold b A s; exact_mod_cast h6
    have hs : 1 ≤ s := by linarith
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
    have hj : alpha l*b=(l:ℝ)*d ∨ alpha l*b+1/2 ≤ (l:ℝ)*d ∨
        (l:ℝ)*d+1/2 ≤ alpha l*b := by
      unfold alpha d
      rcases lt_trichotomy (2*l*u) ((l+1)*(a+1)) with h|h|h
      · right; left
        have h' : 2*(l:ℝ)*u+1 ≤ (l+1)*b := by unfold b A; exact_mod_cast Nat.succ_le_of_lt h
        linarith only [h']
      · left
        have h' : 2*(l:ℝ)*u = (l+1)*b := by unfold b A; exact_mod_cast h
        linarith only [h']
      · right; right
        have h' : ((l:ℝ)+1)*b+1 ≤ 2*l*u := by unfold b A; exact_mod_cast Nat.succ_le_of_lt h
        linarith only [h']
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
    have hD := growth l (by omega) A r hA h6'
    have hlow := scaled_growth l b s G _ _ hbp dp hG hD
    have hpow := taylor_row l b s d R hl hbp hs hd hd' he'
    rcases logic_gap l b s d G R hl hb hs hpow hg hlow hj with h|⟨e,h⟩
    · left
      unfold b A s at h
      exact_mod_cast h
    · right
      have e' : 2*(l:ℝ)*u=(l+1)*b := by unfold alpha d at e; linarith only [e]
      unfold b A s at h
      unfold b A at e'
      exact ⟨by exact_mod_cast e',by exact_mod_cast h⟩
  · left
    have h' := Nat.one_le_pow 3 l (by omega)
    nlinarith [Nat.mul_le_mul_right ((a+1)^2) h']

private lemma power_step (k : ℕ) (hk : 12 ≤ k) : (k+2)^5 ≤ 3*(k+1)^5 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hk
  nlinarith [Nat.zero_le (z^5),Nat.zero_le (z^4),Nat.zero_le (z^3),Nat.zero_le (z^2)]

private lemma power_floor (p k : ℕ) (hp : 3 ≤ p) (hk : 12 ≤ k)
    (he : p=3 ∧ 20 ≤ k ∨ 5 ≤ p) :
    ((k+1)*p)^5 ≤ 12*p^k := by
  have grow (n : ℕ) (hn : 12 ≤ n) (h : ((n+1)*p)^5 ≤ 12*p^n) :
      ((n+1+1)*p)^5 ≤ 12*p^(n+1) := by
    rw [mul_pow]
    calc _ ≤ 3*(n+1)^5*p^5 := Nat.mul_le_mul_right _ (power_step n hn)
      _ = 3*((n+1)*p)^5 := by ring
      _ ≤ p*(12*p^n) := Nat.mul_le_mul hp h
      _ = _ := by ring
  rcases he with ⟨rfl,h20⟩|h5
  · induction k,h20 using Nat.le_induction with
    | base => decide
    | succ j hj ih => exact grow j (by omega) (ih (by omega))
  · induction k,hk using Nat.le_induction with
    | base =>
      rw [mul_pow,show p^12=p^7*p^5 by ring]
      have e : 13^5 ≤ 12*p^7 := by
        exact le_trans (by decide : 13^5 ≤ 12*5^7) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _))
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ e
    | succ j hj ih => exact grow j hj ih

theorem exponent_bound (l a r : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hl : 4 ≤ l)
    (hh : r+1 ≤ 8*l^3*(a+1)^2)
    (ht : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    l < 12*a := by
  by_contra! h
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a≠1)
  have hple := Nat.le_of_dvd (by omega : 0 < a) hpa
  have hop : Odd p := by
    rcases Nat.even_or_odd p with he | he
    · obtain ⟨k,hk⟩ := hpa
      exact False.elim ((Nat.not_even_iff_odd.mpr ho) (hk.symm ▸ he.mul_right k))
    · exact he
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hop; omega
  let d := Nat.gcd l (p-1)
  obtain ⟨hd,hdv⟩ := ht p 1 hp hop (by decide) (by simpa using hpa)
  rw [one_mul] at hdv
  have hp_d : p^(l-padicValNat p l) ≤ (r+1)^d :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self r)
      (by omega : d ≠ 0))) hdv).trans (Nat.sub_le _ _)
  have hval : p^padicValNat p l ≤ l := Nat.le_of_dvd (by omega) (pow_padicValNat_dvd)
  let M := max l (r+1)
  have hmp : 0 < M := by unfold M;omega
  have hel : p^l ≤ M^p := by
    calc _ ≤ p^(padicValNat p l + (l-padicValNat p l)) :=
           Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ l*(r+1)^d := by rw [pow_add];exact Nat.mul_le_mul hval hp_d
      _ ≤ M*M^d := Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (le_max_right _ _) _)
      _ = M^(d+1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hmp (by
        have : d ≤ p-1 := Nat.gcd_le_right _ (by omega)
        omega)
  let k := l/p
  have hk : 12 ≤ k := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hk' : p=3 ∧ 20 ≤ k ∨ 5 ≤ p := by
    have := Nat.odd_iff.mp hop
    rcases eq_or_lt_of_le hp3 with h3|h3
    · left
      exact ⟨h3.symm,(Nat.le_div_iff_mul_le hp.pos).mpr (by omega)⟩
    · right; omega
  have hpk : p^k ≤ M := by
    by_contra! e
    have hgt := Nat.pow_lt_pow_left e hp.ne_zero
    rw [←pow_mul] at hgt
    exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self l p)) hel)) hgt
  have hm : 12*M ≤ l^5 := by
    have e : 96*(a+1)^2 ≤ l^2 := by nlinarith [show 10*(a+1) ≤ l by omega]
    unfold M
    rcases le_total l (r+1) with ht|ht
    · rw [max_eq_right ht]
      nlinarith only [hh,Nat.mul_le_mul_left (l^3) e]
    · rw [max_eq_left ht]
      have hl4 := Nat.pow_le_pow_left hl 4
      nlinarith only [Nat.mul_le_mul_left l (le_trans (by decide : 12 ≤ 4^4) hl4)]
  have hg := power_floor p k hp3 hk hk'
  have hx : l < (k+1)*p := by rw [mul_comm];exact Nat.lt_mul_div_succ _ hp.pos
  exact (Nat.not_lt_of_ge (hg.trans ((Nat.mul_le_mul_left 12 hpk).trans hm)))
    (Nat.pow_lt_pow_left hx (by decide))

private lemma resonance (l a u : ℕ) (ho : Odd a)
    (he : 2*l*u=(l+1)*(a+1)) : 2*l ∣ a+1 := by
  obtain ⟨v,hv⟩ := ho
  have h : a+1=2*(v+1) := by omega
  rw [h] at he
  have e : l*u=(l+1)*(v+1) := by nlinarith
  have hk : v+1 ≤ u := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left l h.le]
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨w,?_⟩
  rw [hw] at e
  nlinarith

theorem bounded (l a m r : ℕ) (hl : 4 ≤ l) (ha : 5 ≤ a) (ho : Odd a) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r) (hc : l*((2*a+1)*r)+a < l*(a*m))
    (hp : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d)
    (ht : pref a m l r / pref a r l r = pref a m l (r+1) / pref a (r+1) l (r+1)) :
    l < 12*a ∧ (r+1 ≤ 8*l^3*(a+1)^2 ∨
      (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) ∧
       2*l ∣ a+1 ∧ r+1 ≤ 8*l^3*(a+1)^(l+1))) := by
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  have hu : (2*a+1)*r ≤ a*m := by
    by_contra! h
    have := Nat.mul_le_mul_left l h.le
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hu' : u+2 ≤ a := by omega
  rcases analytic_height a m r l u ha hl hm hu hu' ht with h | ⟨he,hb⟩
  · exact ⟨exponent_bound l a r ha ho hl h hp, Or.inl h⟩
  · have hv := resonance l a u ho he
    have hlea := Nat.le_of_dvd (by omega : 0 < a+1) hv
    refine ⟨by omega, Or.inr ⟨?_,hv,hb⟩⟩
    rw [hu,mul_add,he]

end UniformRight

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := UniformRight.bounded
