import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A square-root exponent bound and a prime power restriction

Seok Hyun Byun and Svetlana Poznanović, Conjecture 1.1(c),
https://arxiv.org/abs/2604.14639.

The adjacent comparison is from @i-kacba in R1.H3.R1. The hypothesis
on powers of each prime is due to @pRizz in R1.H3.R1.H2.R1. The earlier
right-boundary proofs of @JinhyeokYun supply the numerator estimate,
shift identities for the denominator and the exceptional-center tests.
We include the needed numerator proof below. Scott Schubr's estimates
in the eighth edition of Location and uniqueness of the maximum in
generalized Glasby–Paseman sequences, https://doi.org/10.5281/zenodo.25612362,
provide related asymptotic context. No asymptotic estimates are assumed.

Write s=r+1, b=a+1, u=am−(2a+1)r and J=2ℓu−(ℓ+1)b. A second-order
local expansion and a one-sided quadratic test for the variance give
s≤24ℓb or 4|J|s≤3ℓ²b². At the exceptional center J=0 we use the
polynomial bound explicitly supplied as a premise of this step.

For p^e dividing a, put d=gcd(ℓ,p−1). Splitting even d by a difference
of squares, and using 2d≤p−1 for odd d, gives p^(eℓ)≤ℓ s^((p−1)/2).
For composite a, application at the least prime factor gives a
square-root bound on ℓ, including at J=0 via a gap to the cofactor.
If a=p^e, the distance of 2ℓu from (ℓ+1)b gives a sharper estimate
when d is a proper divisor of ℓ. This forces d=ℓ. The small weights
are excluded by unique lifting of the finite residue classes modulo p
to p^k with 7≤k≤9. All finite checks use the Lean kernel.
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

namespace StrongRight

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

noncomputable def alpha (n : ℕ) : ℝ := ((n:ℝ)-1)/2
noncomputable def beta (n : ℕ) (p : ℝ) : ℝ := (1-p)*((n:ℝ)^2-1)/12
noncomputable def bound (n : ℕ) : ℝ := 3*(n:ℝ)^3/80

theorem beta_bounds (p : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 1 ≤ n) :
    0 ≤ beta n p ∧ beta n p ≤ (n:ℝ)^2/12 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold beta
  constructor <;> nlinarith [mul_nonneg hp.le (show 0 ≤ (n:ℝ)^2-1 by nlinarith),
    mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ (n:ℝ)^2-1 by nlinarith)]

noncomputable def fixedBeta (N : ℝ) := (N^2-1)/12
noncomputable def tri (N i : ℝ) := i*(N-i)/2
noncomputable def kernel (N i : ℝ) := i*(N-i)*(N-2*i-3)/12

private lemma kernel_bound (N i : ℝ) (hn : 7 ≤ N) (hi : 0 ≤ i) (hi' : i ≤ N) :
    -(N^3/48) ≤ kernel N i ∧ kernel N i ≤ N^3/48 := by
  have hN : 0 ≤ N := by linarith
  have hu (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ N) :
      k*(N-k)*(N-2*k) ≤ N^3/8 := by
    rcases le_total (2*k) N with h|h
    · have h0 : k*(N-2*k) ≤ N^2/8 := by nlinarith [sq_nonneg (N-4*k)]
      linarith only [mul_le_mul_of_nonneg_left h0 hN,
        mul_nonneg (sq_nonneg k) (sub_nonneg.mpr h)]
    · linarith only [mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hk')) (sub_nonneg.mpr h),
        show 0≤N^3 by positivity]
  have h₁ := hu i hi hi'
  have h₂ := hu (N-i) (by linarith) (by linarith)
  have h₃ : 3*i*(N-i) ≤ N^3/8 := by
    linarith only [sq_nonneg (N-2*i),
      mul_le_mul_of_nonneg_right hn (sq_nonneg N),sq_nonneg N]
  unfold kernel
  constructor <;> linarith only [h₁,h₂,h₃,mul_nonneg hi (sub_nonneg.mpr hi'),show 0≤N^3 by positivity]

noncomputable def antiderivative (p t N : ℝ) (i : ℕ) :=
  ((i:ℝ)-N)*C p t i + tri N i * (1+t*U p t i) +
    (1-p)*t*kernel N i + t^2*kernel N i * V p t i

private lemma telescope_point (p t : ℝ) (n i : ℕ) (hp : 0 < p) :
    C p t i + (beta n p*t-alpha n)*(C p t (i+1)-C p t i) =
    (antiderivative p t n (i+1)-antiderivative p t n i) -
       t^2*(kernel n ((i:ℝ)+1)*(V p t (i+1)-V p t i)+p*fixedBeta n*C p t i) := by
  have e : (1-p)*U p t i - V p t i = -p*C p t i := by
    unfold U V C
    field_simp
    ring
  have f : kernel n ((i:ℝ)+1)-kernel n i=fixedBeta n-tri n ((i:ℝ)+1) := by
    unfold kernel fixedBeta tri
    ring
  have g : tri n ((i:ℝ)+1)-tri n i=alpha n-i := by unfold tri alpha;ring
  have h : beta n p=(1-p)*fixedBeta n := by unfold beta fixedBeta;ring
  unfold antiderivative
  rw [C_succ p t i hp,U_succ p t i hp,h,Nat.cast_succ]
  rw [show kernel n ((i:ℝ)+1)=kernel n i + (fixedBeta n-tri n ((i:ℝ)+1)) by linarith only [f],
      show tri n ((i:ℝ)+1)=tri n i+(alpha n-i) by linarith only [g]]
  unfold alpha
  linear_combination t^2*fixedBeta n*e

private lemma telescope_total (p t : ℝ) (n : ℕ) (hp : 0 < p) :
    S p t n-alpha n*C p t n+beta n p*t*C p t n =
      -(t^2)*(∑ i ∈ Finset.range n,
        (kernel n ((i:ℝ)+1)*(V p t (i+1)-V p t i)+p*fixedBeta n*C p t i)) := by
  have h := Finset.sum_congr (s₁:=Finset.range n) rfl (fun i _ => telescope_point p t n i hp)
  have h0 : antiderivative p t n 0=0 := by simp [antiderivative,tri,kernel,C,geo]
  have hn : antiderivative p t n n=0 := by simp [antiderivative,tri,kernel]
  have hc : C p t 0 = 0 := by simp [C,geo]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_range_sub,
    Finset.sum_sub_distrib,Finset.sum_range_sub,←Finset.mul_sum,h0,hn,hc] at h
  unfold S
  linarith only [h]

private lemma upper_S (p t : ℝ) (n : ℕ) (hp : 0 < p)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    0 ≤ S p t n ∧ S p t n ≤ n*C p t n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h := C_le p t n hp hx hy
    have h₀ := C_nonneg p t n hp hx hy
    rw [show S p t (n+1) = S p t n + C p t n from Finset.sum_range_succ _ _,Nat.cast_succ]
    constructor
    · exact add_nonneg ih.1 h₀
    · linarith only [ih.2,h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]

private lemma V_increasing (p t : ℝ) (i : ℕ) (hp : 0 < p)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) : 0 ≤ V p t (i+1)-V p t i := by
  apply sub_nonneg.mpr
  unfold V
  rw [geo_succ,geo_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [pow_nonneg hx i,mul_nonneg (show 0 ≤ p^3 by positivity) (pow_nonneg hy i)]

theorem uniform_error (p t : ℝ) (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1/5) (hn : 7 ≤ n)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    let E := S p t n-alpha n*C p t n+beta n p*t*C p t n
    (-bound n*t^2*C p t n ≤ E ∧ E ≤ bound n*t^2*C p t n) := by
  intro E
  have nn : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hk (i : ℕ) (hi : i ∈ Finset.range n) :
      -((n:ℝ)^3/48)*(V p t (i+1)-V p t i) ≤
        kernel n ((i:ℝ)+1)*(V p t (i+1)-V p t i) ∧
      kernel n ((i:ℝ)+1)*(V p t (i+1)-V p t i) ≤
        ((n:ℝ)^3/48)*(V p t (i+1)-V p t i) := by
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    have h₀ := V_increasing p t i hp hx hy
    obtain ⟨h₁,h₂⟩ := kernel_bound _ _ nn (by positivity) hi'
    exact ⟨mul_le_mul_of_nonneg_right h₁ h₀,mul_le_mul_of_nonneg_right h₂ h₀⟩
  have hl := Finset.sum_le_sum (s:=Finset.range n) (fun i hi => (hk i hi).1)
  have hu := Finset.sum_le_sum (s:=Finset.range n) (fun i hi => (hk i hi).2)
  have hv : V p t 0 = 0 := by simp [V,geo]
  rw [←Finset.mul_sum,Finset.sum_range_sub,hv,sub_zero] at hl hu
  have hvc := (C_controls p t n hp (by linarith) hx hy).2.1
  obtain ⟨hs,hsc⟩ := upper_S p t n hp hx hy
  have hb : 0 ≤ p*fixedBeta n ∧ p*fixedBeta n ≤ (n:ℝ)^2/60 := by
    unfold fixedBeta
    constructor <;> nlinarith [mul_nonneg hp.le (show 0 ≤ (n:ℝ)^2-1 by nlinarith),
      mul_le_mul_of_nonneg_right hp' (sq_nonneg (n:ℝ))]
  have hpos := C_nonneg p t n hp hx hy
  have h₁ := mul_nonneg hb.1 hs
  have h₂ := mul_le_mul hb.2 hsc hs (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hvc (show 0 ≤ (n:ℝ)^3 by positivity)
  unfold E bound
  rw [telescope_total p t n hp,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold S at h₁ h₂
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t),
    mul_le_mul_of_nonneg_left hu (sq_nonneg t),mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),mul_le_mul_of_nonneg_left h₃ (sq_nonneg t),
    show 0 ≤ t^2*(n:ℝ)^3*C p t n by positivity]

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
    (hp : 0 < p) (hp' : p ≤ 1/5) (hn7 : 7 ≤ n)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) (hz : 0 ≤ z)
    (ex : x=(1+t)*z) (ey : y=(1-p*t)*z) :
    let W := x^n-y^n
    let E := p*x^n+y^n-(1+p)*z^n-(p*alpha n)*(t*W)+(p*beta n p)*(t^2*W)
    W ≤ n*(1+p)*(t*x^n) ∧ n*(1+p)*(t*y^n) ≤ W ∧
    t^2*x^n ≤ t*W+t^2*W ∧
    -(p*bound n)*(t^3*W) ≤ E ∧ E ≤ (p*bound n)*(t^3*W) := by
  intro W E
  have hn : 1 ≤ n := by omega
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
    obtain ⟨h₁,h₂⟩ := uniform_error p t n hp hp' hn7 hx hy
    have kp : 0 ≤ K := by unfold K; positivity
    rw [he,e]
    unfold D
    have i := mul_le_mul_of_nonneg_left h₁ kp
    have j := mul_le_mul_of_nonneg_left h₂ kp
    unfold K at i j ⊢
    constructor <;> linarith only [i,j]

end StrongRight

namespace NarrowRight
open StrongRight
open RightWindow

noncomputable def radius (n : ℕ) : ℝ := 13*(n:ℝ)^2/48

private lemma scalar (n : ℕ) (hn : 1 ≤ n) (p h D M M₂ S₁ S₂ S₃ Z : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (hh' : (n:ℝ)*h ≤ 1/24)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hm' : M ≤ h*D)
    (hv : 7*(n:ℝ)*M₂ ≤ 8*S₁+64*n*h^2*D)
    (e₁ : S₁=h*D) (e₂ : S₂=h*(2*M-h*D)) (e₃ : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hlo : -(p*bound n)*S₃ ≤ p*D+D-(1+p)*Z-(p*alpha n)*S₁+(p*beta n p)*S₂)
    (hhi : p*D+D-(1+p)*Z-(p*alpha n)*S₁+(p*beta n p)*S₂ ≤ p*bound n*S₃) :
    -(radius n)*p*h^2*D ≤ (1+p)*(D-Z)-(p*alpha n)*h*D ∧
    (1+p)*(D-Z)-(p*alpha n)*h*D ≤ radius n*p*h^2*D := by
  have h2 : -(h^2*D) ≤ S₂ ∧ S₂ ≤ h^2*D := by
    constructor <;> nlinarith [mul_nonneg hh.le hm,mul_le_mul_of_nonneg_left hm' hh.le]
  have hm₂ : (n:ℝ)*M₂ ≤ 8/5*h*D := by
    linarith only [hv,e₁,mul_le_mul_of_nonneg_right hh' (show 0 ≤ h*D by positivity),
      show 0 ≤ h*D by positivity]
  have h3 : (n:ℝ)*S₃ ≤ 5*h^2*D := by
    rw [e₃]
    linarith only [mul_le_mul_of_nonneg_left hm₂ hh.le,
      mul_le_mul_of_nonneg_right hh' (show 0 ≤ h^2*D by positivity),
      show 0 ≤ (n:ℝ)*h^2*M by positivity, show 0 ≤ h^2*D by positivity]
  have hc := beta_bounds p n hp hp' hn
  have hu : -((n:ℝ)^2/12)*(h^2*D) ≤ beta n p*S₂ ∧ beta n p*S₂ ≤ (n:ℝ)^2/12*(h^2*D) := by
    have := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ h^2*D by positivity)
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 hc.1,mul_le_mul_of_nonneg_left h2.2 hc.1]
  have h' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ p*(n:ℝ)^2 by positivity)
  unfold bound at hlo hhi
  unfold radius
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hp.le,
    mul_le_mul_of_nonneg_left hu.2 hp.le,h',congrArg (fun u : ℝ => p*alpha n*u) e₁,hlo,hhi]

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

noncomputable def truncSq (t : ℝ) := (max t 0)^2

private lemma variance (p n t x y h : ℝ) (hp : 0 < p) (hn : 0 < n) (hh : 0 < h)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x-y ≤ n*(1+p)*(t*x)) (h₂ : n*(1+p)*(t*y) ≤ x-y) :
    7*n*(t^2*x) ≤ 8*(t*(x-y))+64*n*h^2*x +
      8*n*(truncSq t*(x-y)-(truncSq t-truncSq (t-h))*x) := by
  have a : n*(t^2*x) ≤ t*(x-y)+n*(truncSq t*(x-y)) := by
    unfold truncSq
    rcases le_total t 0 with ht|ht
    · rw [max_eq_right ht]
      linarith only [mul_le_mul_of_nonneg_left h₁ (neg_nonneg.mpr ht),
        show 0 ≤ p*n*t^2*x by positivity]
    · rw [max_eq_left ht]
      linarith only [mul_le_mul_of_nonneg_left h₂ ht,show 0 ≤ p*n*t^2*y by positivity]
  have b : 8*(truncSq t-truncSq (t-h)) ≤ t^2+64*h^2 := by
    unfold truncSq
    rcases le_total t 0 with ht|ht
    · rw [max_eq_right ht]
      nlinarith [sq_nonneg (max (t-h) 0)]
    rw [max_eq_left ht]
    rcases le_total (t-h) 0 with ht'|ht'
    · rw [max_eq_right ht']
      nlinarith
    · rw [max_eq_left ht']
      linarith only [sq_nonneg (t-8*h),sq_nonneg h]
  linarith only [a,mul_le_mul_of_nonneg_right b (mul_nonneg hn.le hx)]

private lemma aggregate (n : ℕ) (hn : 1 ≤ n) (I : Finset ℕ) (x y z t : ℕ → ℝ) (p h : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (hh' : (n:ℝ)*h ≤ 1/24)
    (hd : ∀ i ∈ I, 0 ≤ x i ∧ 0 ≤ y i)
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
  have h₃ := Finset.sum_le_sum (s:=I) (fun i hi =>
    variance p n (t i) (x i) (y i) h hp (by positivity) hh (hd i hi).1 (hd i hi).2
      (hk i hi).1 (hk i hi).2.1)
  have hD := Finset.sum_nonneg (s:=I) (fun i hi => (hd i hi).1)
  have hlo := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.2.1)
  have hhi := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.2.2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hy,hy',
    sub_self] at h₁ h₂ hlo hhi
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ht truncSq,sub_self,mul_zero,add_zero] at h₃
  apply scalar n hn _ _ _ _ _ _ _ _ _ hp hp' hh hh' hD _ _ h₃ e₁ e₂ e₃ hlo hhi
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
theorem growth (n : ℕ) (hn7 : 7 ≤ n) (a : ℝ) (r : ℕ) (ha : 5 ≤ a) (hs : 24*n*(a+1) ≤ (r:ℝ)+1) :
    let s := (r:ℝ)+1
    let D := pref a r n r
    let Z := pref a (r+1) n (r+1)/(a+1)^n
    (-(radius n)*(a+1)*D ≤ s^2*(D-Z)-alpha n*s*D ∧
    s^2*(D-Z)-alpha n*s*D ≤ radius n*(a+1)*D) := by
  intro s D Z
  have hn : 1 ≤ n := by omega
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
  have pu : p ≤ 1/5 := by unfold p; field_simp; linarith
  have hh : 0 < h := by unfold h; positivity
  have hu : (n:ℝ)*h ≤ 1/24 := by
    unfold h s
    field_simp
    linarith
  apply clear_scale n a s D Z ha0 hs0
  rw [eD,eZ]
  apply aggregate n hn I X Y W t p h pp (by linarith) hh hu _ (weighted_shift n hn a r t h et)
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
    exact uniform_local p (t i) _ _ _ n pp pu hn7 (by linarith) h₂ (by unfold row; positivity) hx hy
  · intro i _
    constructor
    · unfold X row; positivity
    · unfold Y
      cases i <;> simp only [prev,row] <;> positivity

end NarrowRight

namespace NarrowRight
open StrongRight
open RightWindow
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

private lemma logic_gap (l : ℕ) (b s d G R : ℝ) (hl : 7 ≤ l) (hb : 6 ≤ b) (hs : 1 ≤ s)
    (ht : (b*s^2-l*d*s)*b^l ≤ b*s^2*R^l ∧
      b*s^2*R^l ≤ (b*s^2-l*d*s+(l:ℝ)^2*b/2)*b^l)
    (hn : R^l+1/s ≤ G ∧ G ≤ R^l+5*l/(2*s))
    (hd : (s^2-alpha l*s-radius l*b)*b^l ≤ s^2*G ∧
      s^2*G ≤ (s^2-alpha l*s+radius l*b)*b^l)
    (hj : (l:ℝ)*d ≤ alpha l*b ∨ alpha l*b+1 ≤ (l:ℝ)*d) :
    8*alpha l*b*s ≤ 8*l*d*s+3*(l:ℝ)^2*b^2 ∧
    8*l*d*s ≤ 8*alpha l*b*s+3*(l:ℝ)^2*b^2 ∧
    (alpha l*b=(l:ℝ)*d → 3*s ≤ (l:ℝ)^2*b^(l+1)) := by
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
  unfold radius at v₁ v₂
  have hpos : 0 ≤ (l:ℝ)^2*b^l*b^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ tp
    linarith only [ht.1,u₁,v₂,hpos,show 0 ≤ b*s by positivity]
  · rcases hj with he|he
    · linarith only [mul_le_mul_of_nonneg_right he sp.le,show 0 ≤ (l:ℝ)^2*b^2 by positivity]
    have h := mul_le_mul_of_nonneg_right (strong_power l b hl hb) sp.le
    have h' := mul_le_mul_of_nonneg_right he (show 0 ≤ s*b^l by positivity)
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ (l:ℝ)^2*b*b^l by positivity)
    apply le_of_mul_le_mul_right _ tp
    linarith only [h,h',hh,ht.2,u₂,v₁,hpos]
  · intro he
    rw [pow_succ b l]
    apply le_of_mul_le_mul_left _ bp
    linarith only [ht.1,u₁,v₂,congrArg (fun x : ℝ => x*s*b^l) he,hpos]

theorem analytic_height (a m r l u : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hl : 7 ≤ l) (hm : 2*r+2 ≤ m)
    (hu : a*m=(2*a+1)*r+u) (hu' : u+2 ≤ a)
    (ht : pref a m l r / pref a r l r = pref a m l (r+1) / pref a (r+1) l (r+1)) :
    r+1 ≤ 24*l*(a+1) ∨
      (8*l*u*(r+1) ≤ 4*(l+1)*(a+1)*(r+1)+3*l^2*(a+1)^2 ∧
       4*(l+1)*(a+1)*(r+1) ≤ 8*l*u*(r+1)+3*l^2*(a+1)^2 ∧
       (2*l*u=(l+1)*(a+1) → 3*(r+1) ≤ l^2*(a+1)^(l+1))) := by
  by_cases h6 : 24*l*(a+1) ≤ r+1
  · right
    let A := (a:ℝ)
    let b := A+1
    let s := (r:ℝ)+1
    let d := b-u
    let R := A*((m:ℝ)-r)/s
    have hA : 5 ≤ A := by unfold A; exact_mod_cast ha
    have hAp : 0 < A := by linarith
    have hb : 6 ≤ b := by unfold b; linarith
    have hbp : 0 < b := by linarith
    have hsp : 0 < s := by unfold s; positivity
    have h6' : 24*l*b ≤ s := by unfold b A s; exact_mod_cast h6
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
    have hj : (l:ℝ)*d ≤ alpha l*b ∨ alpha l*b+1 ≤ (l:ℝ)*d := by
      unfold alpha d
      obtain ⟨v,hv⟩ := ho
      have eq : (l+1)*(a+1)=2*((l+1)*(v+1)) := by rw [hv];ring
      rcases lt_or_ge (2*l*u) ((l+1)*(a+1)) with h|h
      · right
        have h' : 2*(l:ℝ)*u+2 ≤ (l+1)*b := by
          unfold b A
          exact_mod_cast (show 2*l*u+2 ≤ (l+1)*(a+1) by rw [mul_assoc 2] at h ⊢;omega)
        linarith only [h']
      · left
        have h' : ((l:ℝ)+1)*b ≤ 2*l*u := by unfold b A; exact_mod_cast h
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
    have hpow := taylor_row l b s d R (by omega) hbp hs hd hd' he'
    obtain ⟨h₁,h₂,h₃⟩ := logic_gap l b s d G R hl hb hs hpow hg hlow hj
    have h₁' : 8*(l:ℝ)*u*s ≤ 4*(l+1)*b*s+3*(l:ℝ)^2*b^2 := by
      unfold alpha d at h₁
      linarith only [h₁]
    have h₂' : 4*((l:ℝ)+1)*b*s ≤ 8*l*u*s+3*(l:ℝ)^2*b^2 := by
      unfold alpha d at h₂
      linarith only [h₂]
    unfold b A s at h₁' h₂'
    refine ⟨by exact_mod_cast h₁',by exact_mod_cast h₂',?_⟩
    intro heq
    have h' : 2*(l:ℝ)*u = (l+1)*b := by unfold b A; exact_mod_cast heq
    have h := h₃ (by unfold alpha d;linarith only [h'])
    unfold b A s at h
    exact_mod_cast h
  · left;omega

end NarrowRight

namespace OrderRight

private lemma difference_bound (r d : ℕ) :
    (r+1)^d ≤ r^d+d*(r+1)^(d-1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_sub_cancel,pow_succ,pow_succ r n]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel] at ih
      have h := Nat.mul_le_mul_right r ih
      have h' := Nat.mul_le_mul_left ((n+1)*(r+1)^n) (Nat.le_succ r)
      rw [pow_succ (r+1) n] at *
      linarith only [h,h']

private lemma prime_split (p j b r : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    (hj : 1 ≤ j) (hd : p^b ∣ (r+1)^(2*j)-r^(2*j)) :
    p^b ≤ 2*(r+1)^j := by
  let x := (r+1)^j
  let y := r^j
  have hxy : y<x := Nat.pow_lt_pow_left (by omega) (by omega)
  have hd' : p^b ∣ (x-y)*(x+y) := by
    have h : (r+1)^(2*j)-r^(2*j)=(x-y)*(x+y) := by
      rw [mul_comm 2 j,pow_mul,pow_mul,Nat.sub_mul]
      change x^2-y^2=x*(x+y)-y*(x+y)
      rw [show x*(x+y)=x^2+x*y by ring,show y*(x+y)=y^2+x*y by ring]
      omega
    rwa [←h]
  by_cases h : p ∣ x-y
  · have hn : ¬ p ∣ x+y := by
      intro h'
      have h2 : p ∣ 2*x := by
        rw [show 2*x=(x-y)+(x+y) by omega]
        exact dvd_add h h'
      have hx := (hp.dvd_mul.mp h2).resolve_left
        (fun h => (by have := Nat.le_of_dvd (show 0<2 by decide) h;omega))
      have hy : p ∣ y := (Nat.dvd_add_right hx).mp h'
      have hxr : p ∣ r+1 := hp.dvd_of_dvd_pow hx
      have hyr : p ∣ r := hp.dvd_of_dvd_pow hy
      exact hp.not_dvd_one ((Nat.dvd_add_right hyr).mp hxr)
    have h0 := ((hp.coprime_iff_not_dvd.mpr hn).pow_left b).dvd_of_dvd_mul_right hd'
    exact (Nat.le_of_dvd (by omega : 0 < x-y) h0).trans (by change x-y ≤ 2*x; omega)
  · have h0 := ((hp.coprime_iff_not_dvd.mpr h).pow_left b).dvd_of_dvd_mul_left hd'
    exact (Nat.le_of_dvd (by omega : 0 < x+y) h0).trans (by change x+y ≤ 2*x; omega)

private lemma factor_in_quotient (l p d t : ℕ) (hp : p.Prime)
    (hd : d ∣ p-1) (ht : l=d*t) : p^padicValNat p l ∣ t := by
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have h' := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le;omega) (h.trans hd)
    have := hp.two_le
    omega)
  apply (hc.pow_left _).dvd_of_dvd_mul_left
  rw [←ht]
  exact pow_padicValNat_dvd

theorem primary_bounds (l p e r d : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (h2 : 2 ≤ d)
    (h : p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    (p^e)^l ≤ p^padicValNat p l * (d*(r+1)^(d-1)) ∧
    (∀ j, d=2*j → (p^e)^l ≤ 2*p^padicValNat p l * (r+1)^j) := by
  let v := padicValNat p l
  have h0 : (p^e)^l ≤ p^v * p^(e*l-v) := by
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  constructor
  · have hg := Nat.pow_lt_pow_left (by omega : r<r+1) (by omega : d ≠ 0)
    have hv := Nat.le_of_dvd (Nat.sub_pos_of_lt hg) h
    exact h0.trans (Nat.mul_le_mul_left (p^v) (hv.trans (by have := difference_bound r d;omega)))
  · intro j hj
    rw [hj] at h
    have he := prime_split p j (e*l-v) r hp h3 (by omega) h
    exact h0.trans (by rw [mul_comm 2 (p^padicValNat p l),mul_assoc]
                       exact Nat.mul_le_mul_left (p^v) he)

private lemma half_odd (p d : ℕ) (h3 : 3 ≤ p) (ho : Odd p) (hd : Odd d) (hdp : d ∣ p-1) :
    2*d ≤ p-1 := by
  have hp1 := Nat.odd_iff.mp ho
  have hd1 := Nat.odd_iff.mp hd
  obtain ⟨k,hk⟩ := hdp
  have hk2 : 2 ≤ k := by
    by_contra! hh
    rcases (show k=0 ∨ k=1 by omega) with h|h
    · rw [h,mul_zero] at hk
      omega
    · rw [h,mul_one] at hk;omega
  rw [hk,mul_comm 2 d]
  exact Nat.mul_le_mul_left d hk2

theorem prime_height (l p e r d : ℕ) (hl : 7 ≤ l) (hp : p.Prime) (ho : Odd p)
    (hdp : d ∣ p-1) (hdl : d ∣ l) (h2 : 2 ≤ d)
    (h : p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    (p^e)^l ≤ l*(r+1)^((p-1)/2) := by
  have hp1 := Nat.odd_iff.mp ho
  have h3 : 3 ≤ p := by have := hp.two_le;omega
  obtain ⟨t,ht⟩ := hdl
  have ht0 : 0 < t := by by_contra! e;rw [show t=0 by omega,mul_zero] at ht;omega
  have htv := Nat.le_of_dvd ht0 (factor_in_quotient l p d t hp hdp ht)
  have hval : d*p^padicValNat p l ≤ l := (Nat.mul_le_mul_left d htv).trans_eq ht.symm
  obtain ⟨ha,hb⟩ := primary_bounds l p e r d hp h3 h2 h
  rcases Nat.even_or_odd d with hd|hd
  · obtain ⟨j,hj⟩ := hd
    have hj' : d=2*j := by omega
    have hdp' := Nat.le_of_dvd (by omega : 0<p-1) hdp
    exact (hb j hj').trans (Nat.mul_le_mul
      ((Nat.mul_le_mul_right _ h2).trans hval) (Nat.pow_le_pow_right (by omega) (by omega)))
  · have hdp' := half_odd p d h3 ho hd hdp
    rw [←mul_assoc,mul_comm _ d] at ha
    exact ha.trans (Nat.mul_le_mul hval (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma power_step (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    (n+1)^j ≤ 3*n^j := by
  have hn' : (0:ℝ) < n := by positivity
  have h : ((n:ℝ)+1)^j ≤ 3*(n:ℝ)^j := by
    have hp := Real.add_one_le_exp (1/(n:ℝ))
    have hp' := pow_le_pow_left₀ (show 0 ≤ 1/(n:ℝ)+1 by positivity) hp j
    have he : Real.exp (1/(n:ℝ)) ^ j ≤ Real.exp (1/(n:ℝ)) ^ n :=
      pow_le_pow_right₀ (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]) hj
    rw [←Real.exp_nat_mul _ n,show (n:ℝ)*(1/(n:ℝ))=1 by field_simp] at he
    have hv := mul_le_mul_of_nonneg_right ((hp'.trans he).trans Real.exp_one_lt_three.le)
      (show 0 ≤ (n:ℝ)^j by positivity)
    rwa [←mul_pow,show (1/(n:ℝ)+1)*n=(n:ℝ)+1 by field_simp; ring] at hv
  exact_mod_cast h

private lemma power_compare (a n : ℕ) (ha : 3 ≤ a) (hn : a ≤ n) :
    n^a ≤ a^n := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [pow_succ a]
    exact (power_step n a (by omega) hn).trans (by
      rw [mul_comm]
      exact Nat.mul_le_mul ih ha)

private lemma propagate (a c q b m k n : ℕ) (ha : 3 ≤ a) (hk : 2*m+1 ≤ k)
    (hn : k ≤ n) (h : c*k*(2*k^2*b)^m < q*a^k) :
    c*n*(2*n^2*b)^m < q*a^n := by
  have id (x : ℕ) : c*x*(2*x^2*b)^m = c*(2*b)^m*x^(2*m+1) := by
    rw [pow_succ x (2*m),pow_mul x 2 m,mul_pow,mul_pow,mul_pow]
    ring
  rw [id] at h ⊢
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have h' := Nat.mul_le_mul_left (c*(2*b)^m) (power_step n (2*m+1) (by omega) (by omega))
    rw [pow_succ a,←mul_assoc]
    exact h'.trans_lt (by
      rw [←mul_assoc,mul_right_comm]
      exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<3)).trans_le (Nat.mul_le_mul_left _ ha))

/-- Resonance forces a gap between the smallest factor and its cofactor.
The two differences of products have opposite offsets by two. -/
theorem cofactor_gap (a l : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hco : ¬a.Prime)
    (hres : 2*l ∣ a+1) (hd : ∀ q : ℕ, q.Prime → q ∣ a → 3 ≤ Nat.gcd l (q-1)) :
    5 ≤ a.minFac ∧ a.minFac+4 ≤ Nat.sqrt a + 1 := by
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p ∣ a := Nat.minFac_dvd a
  have hpo := ho.of_dvd_nat he
  have hp5 : 5 ≤ p := by
    have h1 := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega)
      (Nat.gcd_dvd_right l (p-1))
    have h2 := hd p hp he
    have h3 := Nat.odd_iff.mp hpo
    omega
  obtain ⟨q,hq⟩ := he
  have qd : q ∣ a := hq ▸ dvd_mul_left q p
  have hqo := ho.of_dvd_nat qd
  have hq2 : 2 ≤ q := by
    by_contra! hh
    interval_cases q
    · simp at hq; omega
    · rw [mul_one] at hq
      exact hco (hq.symm ▸ hp)
  have pq : p ≤ q := Nat.minFac_le_of_dvd hq2 qd
  have step (x y : ℕ) (hx : x.Prime) (hy : Odd y) (hxy : a=x*y) :
      2*Nat.gcd l (x-1) ∣ a+1 ∧ 2*Nat.gcd l (x-1) ∣ (x-1)*(y+1) ∧
      6 ≤ 2*Nat.gcd l (x-1) := by
    have h2 : 2 ∣ y+1 := by obtain ⟨k,rfl⟩ := hy; exact ⟨k+1,by omega⟩
    refine ⟨dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left _ _)) hres,?_,?_⟩
    · rw [mul_comm (x-1)]
      exact Nat.mul_dvd_mul h2 (Nat.gcd_dvd_right _ _)
    · have := hd x hx (by rw [hxy]; exact dvd_mul_right x y)
      omega
  have hgap : p+8 ≤ q := by
    by_cases hqpr : q.Prime
    · obtain ⟨h1,h2,h3⟩ := step p q hp hqo hq
      obtain ⟨h4,h5,h6⟩ := step q p hqpr hpo (by rw [hq,mul_comm])
      have k1 : a+1 = (p-1)*(q+1)+(q-p+2) := by
        rw [hq,Nat.sub_mul,one_mul]
        have eq : p*(q+1)=p*q+p := by ring
        have ge : q+1 ≤ p*(q+1) := by nlinarith
        omega
      rw [k1] at h1
      have k2 := Nat.le_of_dvd (show 0 < q-p+2 by omega) ((Nat.dvd_add_right h2).mp h1)
      have k3 : (q-1)*(p+1)=a+1+(q-p-2) := by
        rw [hq,Nat.sub_mul,one_mul]
        have eq : q*(p+1)=p*q+q := by ring
        have ge : p+1 ≤ q*(p+1) := by nlinarith
        omega
      rw [k3] at h5
      have k4 := Nat.le_of_dvd (show 0 < q-p-2 by omega) ((Nat.dvd_add_right h4).mp h5)
      omega
    · have hqf := Nat.minFac_prime (show q≠1 by omega)
      have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd hqf.two_le
        (dvd_trans (Nat.minFac_dvd q) qd)
      have hf := Nat.minFac_sq_le_self (show 0<q by omega) hqpr
      nlinarith
  have hh : (p+3)^2 ≤ a := by
    rw [hq]
    nlinarith
  have hh' := Nat.lt_succ_sqrt' a
  have ht : p+3 < Nat.sqrt a+1 := by
    by_contra! h
    exact (not_le_of_gt hh') ((Nat.pow_le_pow_left h 2).trans hh)
  exact ⟨hp5,ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem resonant_base_small :
    ∀ t p : Fin 64, 5 ≤ p.val → p.val+4 ≤ t.val →
      4*t.val*(16*1000000*t.val^4)^((p.val-1)/2) < p.val^(4*t.val) := by
  decide +kernel

theorem resonance_four (a p T l : ℕ) (hp : p = a.minFac) (ha : 5 ≤ a) (ho : Odd a)
    (hco : ¬ a.Prime) (hT : T = Nat.sqrt a + 1)
    (hres : 2*l ∣ a+1) (hd : ∀ q : ℕ, q.Prime → q ∣ a → 3 ≤ Nat.gcd l (q-1)) :
    4*T*(16*1000000*T^4)^((p-1)/2) < p^(4*T) := by
  obtain ⟨h5,hg⟩ := cofactor_gap a l ha ho hco hres hd
  rw [← hp] at h5 hg
  rw [← hT] at hg
  by_cases ht : T<64
  · exact resonant_base_small ⟨T,ht⟩ ⟨p,by omega⟩ h5 hg
  let j := (p-1)/2
  have hj : p=2*j+1 := by
    have hpo := ho.of_dvd_nat (show p ∣ a by rw [hp]; exact Nat.minFac_dvd _)
    unfold j
    have := Nat.odd_iff.mp hpo
    omega
  have ht' : 64 ≤ T := by omega
  have h0 : 16*1000000*T^4 ≤ T^8 := by
    have h1 := (show 16*1000000 ≤ 64^4 by decide).trans (Nat.pow_le_pow_left ht' 4)
    exact (Nat.mul_le_mul_right (T^4) h1).trans (by rw [← pow_add])
  have h2 : 4*T<T^4 := by
    have h3 := (show 4<64^3 by decide).trans_le (Nat.pow_le_pow_left ht' 3)
    rw [show 4=(3+1:ℕ) by rfl,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right h3 (by omega)
  calc
    _ ≤ 4*T*(T^8)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 j)
    _ < T^4*(T^8)^j := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ = (T^p)^4 := by
      simp only [←pow_mul,←pow_add]
      congr 1
      omega
    _ ≤ (p^T)^4 := Nat.pow_le_pow_left (power_compare p T (by omega) (by omega)) 4
    _ = _ := by rw [←pow_mul,mul_comm T]

private lemma composite_base (a p t j : ℕ) (hp : 3 ≤ p) (ht : p<t)
    (hb : a+1 ≤ t^2) (hj : p=2*j+1) :
    4*t*(2*(4*t)^2*(a+1)^2)^j < p^(4*t) := by
  have ht4 : 4 ≤ t := by omega
  have h0 : 4*32^j < t^3*(t^2)^j := by
    by_cases h : 6 ≤ t
    · have h1 : 4<t^3 := lt_of_lt_of_le (by decide : 4<6^3) (Nat.pow_le_pow_left h _)
      have h2 : 32 ≤ t^2 := le_trans (by decide : 32≤6^2) (Nat.pow_le_pow_left h _)
      exact (Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0<32^j)).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 j))
    rw [show j=1 by omega]
    exact lt_of_lt_of_le (by decide : 4*32^1<4^3*(4^2)^1) (Nat.mul_le_mul
      (Nat.pow_le_pow_left ht4 3) (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht4 2) 1))
  have h1 : 2*(4*t)^2*(a+1)^2 ≤ 32*t^6 := by
    calc
      _ ≤ 2*(4*t)^2*(t^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = _ := by ring
  calc
    _ ≤ 4*t*(32*t^6)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 j)
    _ = (4*32^j)*(t*(t^6)^j) := by rw [mul_pow];ring
    _ < (t^3*(t^2)^j)*(t*(t^6)^j) := Nat.mul_lt_mul_of_pos_right h0 (by positivity)
    _ = (t^p)^4 := by
      simp only [←pow_mul,←pow_add,←pow_succ']
      congr 1
      omega
    _ ≤ (p^t)^4 := Nat.pow_le_pow_left (power_compare p t hp ht.le) 4
    _ = _ := by rw [←pow_mul,mul_comm t]

theorem composite_exponent (a l r : ℕ) (ha : 5 ≤ a) (ho : Odd a)
    (hl : 7 ≤ l) (hs : r+1 ≤ 2*l^2*(a+1)^2 ∨
      (2*l ∣ a+1 ∧ (∀ q : ℕ, q.Prime → q ∣ a → 3 ≤ Nat.gcd l (q-1)) ∧
        r+1 < 1000000*l^2*(a+1))) (hc : ¬a.Prime)
    (hd : ∀ p e : ℕ, p.Prime → Odd p → 0<e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    l < 4*(Nat.sqrt a+1) := by
  let p := Nat.minFac a
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ha' : p ∣ a := Nat.minFac_dvd a
  have hpo := ho.of_dvd_nat ha'
  have h3 : 3 ≤ p := by have := Nat.odd_iff.mp hpo;have := hp.two_le;omega
  have hbound : p^2 ≤ a := Nat.minFac_sq_le_self (by omega) hc
  let t := Nat.sqrt a+1
  have hb : a+1 ≤ t^2 := Nat.lt_succ_sqrt' a
  have hpt : p<t := by
    by_contra! h
    exact (not_le_of_gt (show a<t^2 by omega)) ((Nat.pow_le_pow_left h 2).trans hbound)
  obtain ⟨h₂,h₃⟩ := hd p 1 hp hpo (by decide) (by simpa only [pow_one] using ha')
  have hh := prime_height l p 1 r _ hl hp hpo (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) h₂ h₃
  rw [pow_one] at hh
  let j := (p-1)/2
  have hj : p=2*j+1 := by unfold j;have := Nat.odd_iff.mp hpo;omega
  by_contra! h
  have aux (b : ℕ) (h₀ : 4*t*(2*(4*t)^2*b)^j < p^(4*t)) (hb' : r+1 ≤ 2*l^2*b) :
      False := by
    have h1 := propagate p 1 1 b j (4*t) l h3 (by omega) h
      (by simpa only [one_mul] using h₀)
    rw [one_mul,one_mul] at h1
    exact not_lt_of_ge (hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' j))) h1
  rcases hs with hs|⟨hres,hg,hn⟩
  · exact aux ((a+1)^2) (composite_base a p t j h3 hpt hb hj) hs
  have h0 := resonance_four a p t l rfl ha ho hc rfl hres hg
  refine aux (500000*(a+1)) ?_ ?_
  · apply lt_of_le_of_lt _ h0
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    linarith only [Nat.mul_le_mul_left (16000000*t^2) hb]
  · linarith only [hn]

def Envelope (l a u s : ℕ) : Prop :=
  s ≤ 24*l*(a+1) ∨
    (8*l*u*s ≤ 4*(l+1)*(a+1)*s+3*l^2*(a+1)^2 ∧
     4*(l+1)*(a+1)*s ≤ 8*l*u*s+3*l^2*(a+1)^2 ∧
     (2*l*u=(l+1)*(a+1) → 3*s ≤ l^2*(a+1)^(l+1)))

def Apart (l a u g : ℕ) : Prop :=
    2*l*u+2*g ≤ (l+1)*(a+1) ∨ (l+1)*(a+1)+2*g ≤ 2*l*u

private lemma apart_one (l a u : ℕ) (ho : Odd a) (hne : 2*l*u≠(l+1)*(a+1)) :
    Apart l a u 1 := by
  obtain ⟨v,hv⟩ := ho
  have h : (l+1)*(a+1)=2*((l+1)*(v+1)) := by rw [hv];ring
  unfold Apart
  rw [mul_assoc 2] at hne ⊢
  omega

private lemma offset_bound (l a u s g : ℕ) (hw : Envelope l a u s) (hd : Apart l a u g) :
    s ≤ 24*l*(a+1) ∨ 8*g*s ≤ 3*l^2*(a+1)^2 := by
  rcases hw with h|⟨h₁,h₂,_⟩
  · exact Or.inl h
  right
  rcases hd with hd|hd
  · linarith only [h₂,Nat.mul_le_mul_right s hd]
  · linarith only [h₁,Nat.mul_le_mul_right s hd]

theorem usual_row (l a u s : ℕ) (hl : 7 ≤ l) (ha : 5 ≤ a) (ho : Odd a)
    (hw : Envelope l a u s) (hne : 2*l*u≠(l+1)*(a+1)) :
    7*s ≤ 4*l^2*(a+1)^2 := by
  rcases offset_bound l a u s 1 hw (apart_one l a u ho hne) with h|h
  · have he : 42 ≤ l*(a+1) := by nlinarith
    linarith only [h,Nat.mul_le_mul_left (4*l*(a+1)) he]
  · linarith only [h,show 0 ≤ s by omega]

private lemma compress (l a u s d g k : ℕ)
    (hw : Envelope l a u s) (hd : Apart l a u g) (hg : 0<g)
    (hl : 216*d^2*(a+1) ≤ l*a^k)
    (hb : 27*d^2*(a+1)^2 ≤ 8*g*a^k) :
    9*d^2*s ≤ l^2*a^k := by
  rcases offset_bound _ _ _ _ _ hw hd with h|h
  · linarith only [Nat.mul_le_mul_left (9*d^2) h,Nat.mul_le_mul_left l hl]
  · apply Nat.le_of_mul_le_mul_left _ hg
    linarith only [Nat.mul_le_mul_left (9*d^2) h,Nat.mul_le_mul_left (l^2) hb]

private lemma even_compress (l a u s d : ℕ) (ha : 37 ≤ a) (ho : Odd a) (hd : d<a)
    (hl : 2*d ≤ l) (hw : Envelope l a u s) (hne : 2*l*u≠(l+1)*(a+1)) :
    9*d^2*s ≤ l^2*a^4 := by
  have hda : d*(a+1) ≤ a^2 := by nlinarith
  have h₁ : 216*d^2*(a+1) ≤ l*a^4 := by
    have h : 108 ≤ a^2 := by nlinarith
    linarith only [Nat.mul_le_mul_left (216*d) hda,
      Nat.mul_le_mul_left (2*d*a^2) h,Nat.mul_le_mul_right (a^4) hl]
  by_cases h : 2*d<a
  · have h' : 2*d*(a+1) ≤ a^2 := by nlinarith
    apply compress l a u s d 1 _ hw (apart_one l a u ho hne) (by decide) h₁
    linarith only [Nat.pow_le_pow_left h' 2,show 0≤a^4 by positivity]
  have hg : Apart l a u 4 := by
    have hm := Nat.odd_iff.mp ho
    rcases (show 2*u ≤ a+1 ∨ a+1+2 ≤ 2*u by omega) with hu|hu
    · left;linarith only [Nat.mul_le_mul_left l hu,ha]
    · right;linarith only [Nat.mul_le_mul_left l hu,h,hl,ha]
  apply compress l a u s d 4 _ hw hg (by decide) h₁
  linarith only [Nat.pow_le_pow_left hda 2,show 0≤a^4 by positivity]

private lemma odd_dist (l a u d : ℕ) (hd : d=Nat.gcd l (a-1)) (he : 3 ≤ d)
    (hl : 3*d ≤ l) (ha : 2*d ∣ a-1) (ha' : 37 ≤ a) (hu : 2*u≠a+1)
    (ho : Odd a) : ∃ g, 0<g ∧ Apart l a u g ∧ 57*d^2 ≤ 16*g*a := by
  obtain ⟨k,hk⟩ := ha
  have ha2 : a=2*d*k+1 := by omega
  have hk0 : 0<k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at ha2;omega
  by_cases hk1 : k=1
  · rw [hk1,mul_one] at ha2
    refine ⟨2*d-1,by omega,?_,?_⟩
    · have hm := Nat.odd_iff.mp ho
      rcases (show 2*u+2≤a+1 ∨ a+1+2≤2*u by omega) with h|h
      · left;linarith only [Nat.mul_le_mul_left l h,ha2,hl,Nat.sub_add_cancel
          (show 1 ≤ 2*d by omega),he]
      · right;linarith only [Nat.mul_le_mul_left l h,ha2,hl,Nat.sub_add_cancel
          (show 1 ≤ 2*d by omega)]
    · rw [ha2]
      have hv : (2*d-1)+1=2*d := Nat.sub_add_cancel (by omega)
      linarith only [Nat.pow_le_pow_left he 2,
        congrArg (fun x : ℕ => 16*x*(2*d+1)) hv]
  have hak : 4*d+1 ≤ a := by nlinarith [show 2 ≤ k by omega]
  refine ⟨d-1,by omega,?_,?_⟩
  · have hdl : d ∣ l := hd.symm ▸ Nat.gcd_dvd_left _ _
    obtain ⟨t,ht⟩ := hdl
    let b := d*k+1
    have hb : a+1=2*b := by rw [ha2];unfold b;ring
    have hv : t*u ≠ t*b+k := by
      intro h
      have htk : t ∣ k := (Nat.dvd_add_right (dvd_mul_right t b)).mp
        (show t ∣ t*b+k by rw [←h];exact dvd_mul_right _ _)
      have ht' : l ∣ a-1 := by
        rw [hk,ht,mul_assoc 2]
        exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl d) htk) _
      rw [Nat.gcd_eq_left ht'] at hd
      omega
    unfold Apart
    have e₁ : 2*l*u=2*d*(t*u) := by rw [ht];ring
    have e₂ : (l+1)*(a+1)=2*d*(t*b+k)+2 := by
      rw [ht,hb];unfold b;ring
    have ed := Nat.sub_add_cancel (show 1 ≤ d by omega)
    rcases lt_or_gt_of_ne hv with hh|hh
    · left;linarith only [Nat.mul_le_mul_left (2*d) (Nat.succ_le_of_lt hh),e₁,e₂,ed]
    · right;linarith only [Nat.mul_le_mul_left (2*d) (Nat.succ_le_of_lt hh),e₁,e₂,ed]
  · have hv := Nat.sub_add_cancel (show 1 ≤ d by omega)
    by_cases h : 8 ≤ d
    · have h₁ : 0 ≤ (d-8)*(7*d+8) := Nat.zero_le _
      rw [Nat.sub_mul] at h₁
      have h₂ : 7*d^2 ≥ 48*d+16 := by nlinarith
      linarith only [h₂,Nat.mul_le_mul_left (16*(d-1)) hak,
        congrArg (fun x : ℕ => 16*x*(4*d+1)) hv]
    · have h₂ : d^2 ≤ 10*(d-1) := by nlinarith
      linarith only [h₂,Nat.mul_le_mul_left (16*(d-1)) ha',Nat.zero_le (d-1)]

private lemma odd_compress (l a u s d p e : ℕ) (ha : 37 ≤ a) (ho : Odd a)
    (he : 3 ≤ d) (hgp : d=Nat.gcd l (p-1)) (hp : p.Prime) (hape : a=p^e)
    (he0 : 0<e) (hd : 2*d ∣ p-1) (hl : 3*d ≤ l) (hw : Envelope l a u s)
    (hne : 2*l*u≠(l+1)*(a+1)) (hu : 2*u≠a+1) :
    9*d^2*s ≤ l^2*a^3 := by
  have hp' : p ≤ a := by rw [hape];exact Nat.le_self_pow he0.ne' _
  have hd' := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le;omega) hd
  have hga : ∃ g, 0<g ∧ Apart l a u g ∧ 57*d^2 ≤ 16*g*a := by
    by_cases h : e=1
    · rw [h,pow_one] at hape
      rw [←hape] at hgp hd
      exact odd_dist l a u d hgp he hl hd ha hu ho
    have he2 : p^2 ≤ a := by rw [hape];exact Nat.pow_le_pow_right hp.pos (by omega)
    refine ⟨1,by decide,apart_one l a u ho hne,?_⟩
    nlinarith [Nat.pow_le_pow_left (show 2*d ≤ p by omega) 2]
  obtain ⟨g,hg,hdis,hg'⟩ := hga
  apply compress l a u s d g _ hw hdis hg
  · have h : 2*d*(a+1) ≤ a^2 := by nlinarith [show 2*d<a by omega]
    linarith only [Nat.mul_le_mul_left (108*d) h,
      Nat.mul_le_mul_left (3*d*a^2) ha,Nat.mul_le_mul_right (a^3) hl,Nat.zero_le (d*a^2)]
  · have h : 18*(a+1)^2 ≤ 19*a^2 := by nlinarith
    linarith only [Nat.mul_le_mul_left (d^2) h,Nat.mul_le_mul_right (a^2) hg']

private lemma even_ratio (a t : ℕ) (ha : 37 ≤ a) (ht : 2 ≤ t) :
    t^3*a^4 ≤ 8*a^(2*t) := by
  induction t,ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [show 2*(t+1)=2*t+2 by ring,pow_add]
    have h := Nat.pow_le_pow_left (show t+1≤2*t by omega) 3
    have h₁ : 8 ≤ a^2 := by nlinarith
    linarith only [Nat.mul_le_mul_right (a^4) h,Nat.mul_le_mul_left 8 ih,
      Nat.mul_le_mul_left (8*a^(2*t)) h₁]

private lemma even_sep (t j : ℕ) (ht : 2≤t) (hj : 2≤j) :
    2*t*8^j < (9*t)^j := by
  induction j,hj using Nat.le_induction with
  | base => nlinarith
  | succ j hj ih =>
    rw [pow_succ,pow_succ,←mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<8)).trans_le
      (Nat.mul_le_mul_left _ (by omega))

private lemma odd_ratio (a t : ℕ) (ha : 37 ≤ a) (ht : 3 ≤ t) :
    t^2*a^3 ≤ 9*a^t := by
  induction t,ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ a t]
    have h := Nat.pow_le_pow_left (show t+1≤2*t by omega) 2
    linarith only [Nat.mul_le_mul_right (a^3) h,Nat.mul_le_mul_left 4 ih,
      Nat.mul_le_mul_left (9*a^t) (show 4≤a by omega)]

private lemma odd_sep (a d t : ℕ) (hd : d<a) (ha : 37≤a) (ht : 1 ≤ t) :
    t*d < a^t := by
  induction t,ht using Nat.le_induction with
  | base => simpa only [one_mul,pow_one]
  | succ t ht ih =>
    rw [pow_succ]
    have h : t+1≤2*t := by omega
    linarith only [Nat.mul_le_mul_right d h,ih,
      Nat.mul_le_mul_left (a^t) (show 2≤a by omega)]

theorem power_restriction (a p e l r d u : ℕ)
    (ha : 37 ≤ a) (ho : Odd a) (hl : 7 ≤ l) (hp : p.Prime) (he : 0<e)
    (hpow : a=p^e) (hd : d=Nat.gcd l (p-1)) (h3 : 3 ≤ d)
    (h : p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d)
    (hw : Envelope l a u (r+1)) (hne : 2*l*u≠(l+1)*(a+1))
    (hu : 2*u≠a+1) : l ∣ p-1 := by
  have hdp : d ∣ p-1 := hd.symm ▸ Nat.gcd_dvd_right l (p-1)
  have hdl : d ∣ l := hd.symm ▸ Nat.gcd_dvd_left l (p-1)
  have hlt := Nat.le_of_dvd (by have := hp.two_le;omega : 0<p-1) hdp
  have hp3 : 3 ≤ p := by omega
  have hpo := hp.odd_of_ne_two (by omega)
  have hpda : p ∣ a := by
    rw [hpow]
    exact dvd_pow_self _ he.ne'
  have hpa := Nat.le_of_dvd (by omega : 0<a) hpda
  obtain ⟨t,ht⟩ := hdl
  have ht0 : 0<t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at ht;omega
  have htv := Nat.le_of_dvd ht0 (factor_in_quotient l p d t hp hdp ht)
  by_cases ht1 : t=1
  · rw [ht,ht1,mul_one];exact hdp
  have ht2 : 2 ≤ t := by omega
  obtain ⟨h₁,h₂⟩ := primary_bounds l p e r d hp hp3 (by omega) h
  rw [←hpow] at h₁ h₂
  rcases Nat.even_or_odd d with hed|hod
  · obtain ⟨j,hj⟩ := hed
    have heq : d=2*j := by omega
    have hv := h₂ j heq
    have hk : 2*d ≤ l := by rw [ht,mul_comm 2];exact Nat.mul_le_mul_left d ht2
    have hg := even_compress l a u (r+1) d ha ho (by omega) hk hw hne
    have hg' : 9*(r+1) ≤ t^2*a^4 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
      rw [ht] at hg
      linarith only [hg]
    have hga : 9*t*(r+1) ≤ 8*a^(2*t) := by
      linarith only [Nat.mul_le_mul_left t hg',even_ratio a t ha ht2]
    have hu' := Nat.pow_le_pow_left hga j
    rw [mul_pow,mul_pow (8:ℕ),←pow_mul a,show 2*t*j=l by rw [ht,heq];ring] at hu'
    have hmain := hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 htv))
    have hbig := even_sep t j ht2 (by omega)
    exfalso
    linarith only [hu',Nat.mul_le_mul_left (8^j) hmain,
      Nat.mul_lt_mul_of_pos_right hbig (show 0 < (r+1)^j by positivity)]
  · have h2d : 2*d ∣ p-1 := by
      obtain ⟨k,hk⟩ := hdp
      have hok : 2 ∣ k := by
        have h₁ := Nat.odd_iff.mp hpo
        have h₂ := Nat.odd_iff.mp hod
        have hdk : 2 ∣ d*k := by omega
        exact (Nat.prime_two.dvd_mul.mp hdk).resolve_left (by omega)
      rw [hk,mul_comm 2]
      exact mul_dvd_mul (dvd_refl d) hok
    have holo : Odd l := by
      rcases Nat.even_or_odd l with h|h
      · have hd2 : 2 ∣ d := by
          rw [hd]
          exact Nat.dvd_gcd (even_iff_two_dvd.mp h) (by have := Nat.odd_iff.mp hpo;omega)
        have := Nat.odd_iff.mp hod
        omega
      exact h
    have hot := Nat.odd_iff.mp (holo.of_dvd_nat (show t ∣ l by rw [ht];exact dvd_mul_left _ _))
    have ht3 : 3 ≤ t := by omega
    have hk : 3*d ≤ l := by rw [ht,mul_comm 3];exact Nat.mul_le_mul_left d ht3
    have hg := odd_compress l a u (r+1) d p e ha ho h3 hd hp hpow he h2d hk hw hne hu
    have hg' : 9*(r+1) ≤ t^2*a^3 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
      rw [ht] at hg
      linarith only [hg]
    have hg₁ : r+1 ≤ a^t := by have := odd_ratio a t ha ht3;omega
    have hmain : a^l ≤ t*d*(a^t)^(d-1) := by
      rw [←mul_assoc] at h₁
      exact h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ htv) (Nat.pow_le_pow_left hg₁ _))
    have hsup := odd_sep a d t (by omega) ha (by omega)
    exfalso
    apply not_lt_of_ge hmain
    calc
      _ < a^t*(a^t)^(d-1) := Nat.mul_lt_mul_of_pos_right hsup (by positivity)
      _ = a^l := by rw [←pow_succ',Nat.sub_add_cancel (by omega),←pow_mul,ht,mul_comm]

private def iterateRoot (p i : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 =>
    let x := iterateRoot p i k
    let q := p^9
    (x+q-(x*(x+1)*((x+1)^(p-1)-x^(p-1)))%q)%q

private def sample (p i k : ℕ) : ℕ := iterateRoot p i 8 % p^k

private def cutoff (p k : ℕ) :=
  if k=7 then 67081 else if k=8 then 50067 else max 788544 ((12*p)^2*(p+1)^2)

set_option maxHeartbeats 1000000 in
private lemma table :
    ∀ q : Fin 37, 5 ≤ q.val → q.val.Prime →
    ∀ i : Fin 37, 0 < i.val → i.val+1<q.val →
    ∀ j : Fin 10, 7 ≤ j.val → (j.val=7 → 8 ≤ q.val) →
    let p := q.val
    let x := sample p i.val j.val
    x%p=i.val ∧ cutoff p j.val<x ∧ x<p^j.val ∧
      p^j.val ∣ (x+1)^(p-1)-x^(p-1) := by decide +kernel

private lemma valuation_zero (p n : ℕ) (hn : ¬p ∣ n) : padicValNat p n=0 := by
  by_contra! h
  exact hn ((dvd_pow_self p h).trans pow_padicValNat_dvd)

private lemma not_dvd_pair (p r d : ℕ) (hp : p.Prime) (hd : 0<d)
    (h : p ∣ (r+1)^d-r^d) : ¬p ∣ r ∧ ¬p ∣ r+1 := by
  have h' : (r+1)^d = r^d + ((r+1)^d-r^d) :=
    (Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) d)).symm
  constructor
  · intro hx
    have hr := hx.trans (dvd_pow_self _ hd.ne')
    have hr' : p ∣ (r+1)^d := by rw [h'];exact dvd_add hr h
    exact hp.not_dvd_one ((Nat.dvd_add_right hx).mp (hp.dvd_of_dvd_pow hr'))
  · intro hx
    have hr := hx.trans (dvd_pow_self _ hd.ne')
    rw [h'] at hr
    exact hp.not_dvd_one ((Nat.dvd_add_right
      (hp.dvd_of_dvd_pow ((Nat.dvd_add_left h).mp hr))).mp hx)

private lemma small_no_root (p r k : ℕ) (hp : p.Prime) (hb : 5 ≤ p) (hu : p<37)
    (hk : 7 ≤ k) (hk' : k ≤ 9) (hp7 : k=7 → 8 ≤ p)
    (hr : r+1 ≤ cutoff p k) (hf : p^k ∣ (r+1)^(p-1)-r^(p-1)) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hnr,hnr'⟩ := not_dvd_pair _ _ _ hp (by omega : 0<p-1)
    ((dvd_pow_self p (by omega : k ≠ 0)).trans hf)
  have hi : r%p < p := Nat.mod_lt _ hp.pos
  have h₀ : 0<r%p := by rw [Nat.dvd_iff_mod_eq_zero] at hnr;omega
  have h₁ : r%p+1<p := by
    by_contra! h
    apply hnr'
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<p),
      show r%p+1=p by omega,Nat.mod_self]
  obtain ⟨hx,hg,hb',hd⟩ := table ⟨p,hu⟩ hb hp ⟨r%p,by omega⟩ h₀ h₁ ⟨k,by omega⟩ hk hp7
  dsimp only at hx hg hb' hd
  let x := sample p (r%p) k
  have hxr : r<x := by unfold x;omega
  let A := x*(r+1)
  let B := (x+1)*r
  have he : B<A := by unfold A B;nlinarith
  have he' : A-B=x-r := by unfold A B;rw [mul_add,add_mul,mul_one,one_mul];omega
  have hm : p ∣ A-B := by
    rw [he']
    exact (Nat.modEq_iff_dvd' hxr.le).mp (show r ≡ x [MOD p] from hx.symm)
  have hnd : ¬p ∣ A := by
    intro h
    have hx' : p ∣ x := (hp.dvd_mul.mp h).resolve_right hnr'
    rw [Nat.dvd_iff_mod_eq_zero] at hx'
    unfold x at hx'
    omega
  have h6 : p^k ∣ A^(p-1)-B^(p-1) := by
    have hA : r^(p-1) ≡ (r+1)^(p-1) [MOD p^k] :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) _)).mpr hf
    have hB : x^(p-1) ≡ (x+1)^(p-1) [MOD p^k] :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) _)).mpr hd
    apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left he.le _)).mp
    unfold A B
    rw [mul_pow,mul_pow]
    exact hB.symm.mul hA
  have hpos := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left he (by omega : p-1≠0))
  have hv := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hpos).mp h6
  have hnd' : ¬p ∣ p-1 := fun h =>
    (by have := Nat.le_of_dvd (show 0<p-1 by omega) h;omega)
  rw [padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) he hm hnd (by omega),
    valuation_zero p _ hnd',add_zero,he'] at hv
  have hdv := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.sub_ne_zero_of_lt hxr)).mpr hv
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxr) hdv
  unfold x at *
  omega

private lemma val_weak (p v : ℕ) (hp : 5 ≤ p) : 1+4*v ≤ p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    nlinarith

private lemma short_seven (p l r d : ℕ) (hp : p.Prime) (hp' : 5 ≤ p)
    (hu : p<37) (hl : 7 ≤ l) (hd : 3 ≤ d) (hdl : d ∣ l) (hdp : d ∣ p-1)
    (hf : p^(l-padicValNat p l) ∣ (r+1)^d-r^d)
    (hr7 : l=7 → r+1 ≤ 67081) (hr8 : l=8 → r+1 ≤ 50067)
    (hr : r+1 ≤ max 788544 ((12*p)^2*(p+1)^2)) : False := by
  obtain ⟨t,ht⟩ := hdl
  have ht0 : 0<t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at ht;omega
  have htv := Nat.le_of_dvd ht0 (factor_in_quotient l p d t hp hdp ht)
  have hv : 3*(1+4*padicValNat p l) ≤ l :=
    (Nat.mul_le_mul hd ((val_weak p _ hp').trans htv)).trans_eq ht.symm
  let k := min l 9
  have hk : k ≤ l-padicValNat p l := by unfold k;omega
  have hk7 : k=7 → 8 ≤ p := by
    intro he
    have he' : l=7 := by unfold k at he;omega
    have hd7 := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp
      (show d ∣ 7 by rw [←he',ht];exact dvd_mul_right _ _)
    have := Nat.le_of_dvd (show 0<p-1 by omega) hdp
    omega
  refine small_no_root p r k hp hp' hu (by unfold k;omega) (by unfold k;omega) hk7 ?_ ?_
  · unfold cutoff
    split_ifs with h₁ h₂
    · exact hr7 (by unfold k at *;omega)
    · exact hr8 (by unfold k at *;omega)
    · exact hr
  · have he : r^d ≡ (r+1)^d [MOD p^k] :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) d)).mpr
        ((Nat.pow_dvd_pow p hk).trans hf)
    apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega) _)).mp
    obtain ⟨w,hw⟩ := hdp
    rw [hw,pow_mul,pow_mul]
    exact he.pow w

private lemma ordinary_weight (l a r p : ℕ) (hl : 7 ≤ l) (ha : 5 ≤ a) (ho : Odd a)
    (hl' : l<12*a) (hco : ¬a.Prime → l < 4*(Nat.sqrt a+1))
    (hp : p.Prime) (hpa : p ∣ a) (hd : 3 ≤ Nat.gcd l (p-1))
    (hf : p^(l-padicValNat p l) ∣ (r+1)^(Nat.gcd l (p-1))-r^(Nat.gcd l (p-1)))
    (hrow : 7*(r+1) ≤ 4*l^2*(a+1)^2) : 37 ≤ a := by
  by_contra! hs
  have hpa' := Nat.le_of_dvd (by omega : 0<a) hpa
  have hd' := Nat.le_of_dvd (by have := hp.two_le;omega : 0<p-1)
    (Nat.gcd_dvd_right l (p-1))
  have hp' : 5 ≤ p := by have := Nat.odd_iff.mp (ho.of_dvd_nat hpa);omega
  have hb : (a+1)^2 ≤ 37^2 := Nat.pow_le_pow_left (by omega) _
  have h0 := hrow.trans (Nat.mul_le_mul_left _ hb)
  refine short_seven p l r _ hp hp' (by omega) hl hd (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) hf ?_ ?_ ?_
  · intro h7;rw [h7] at h0;omega
  · intro h8;rw [h8] at h0;omega
  by_cases hh : a.Prime
  · have h := ((Nat.dvd_prime hh).mp hpa).resolve_left hp.ne_one
    rw [h]
    apply le_max_of_le_right
    have hl2 := Nat.pow_le_pow_left hl'.le 2
    linarith only [hrow,Nat.mul_le_mul_right ((a+1)^2) hl2,Nat.zero_le (r+1)]
  · have hs' : Nat.sqrt a ≤ 5 := by
      have h35 : a≤35 := by have := Nat.odd_iff.mp ho;omega
      nlinarith [Nat.sqrt_le a]
    have h24 : l ≤ 24 := by have := hco hh;omega
    have hh' := h0.trans (Nat.mul_le_mul_right (37^2)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h24 2)))
    exact le_max_of_le_left (by omega)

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

open RightWindow

theorem reduce_window (l a m r : ℕ) (hl : 7 ≤ l) (ha : 5 ≤ a) (ho : Odd a)
    (hm : 2*r+2 ≤ m) (hw : (a*m+a+2)/(2*a+1)=r)
    (hc : l*((2*a+1)*r)+a < l*(a*m)) (hl' : l<12*a)
    (hval : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d)
    (hp0 : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1))
    (hres : 2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
      (∀ p : ℕ, p.Prime → p ∣ a → 3 ≤ Nat.gcd l (p-1)) ∧
      (∀ d : ℕ, 3 ≤ d → d ∣ l → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1) ∧
      (2*l ≤ a+1 → r+1 < 1000000*l^2*(a+1)))
    (ht : pref a m l r / pref a r l r = pref a m l (r+1) / pref a (r+1) l (r+1)) :
    37 ≤ a ∧ l ≤ a-1 ∧ (¬a.Prime → l < 4*(Nat.sqrt a+1)) ∧
    (∀ p e : ℕ, p.Prime → 0 < e → a=p^e → l ∣ p-1) ∧
    (7*(r+1) ≤ 4*l^2*(a+1)^2 ∨
      (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) ∧
       2*l ∣ a+1 ∧ r+1 < 1000000*l^2*(a+1))) := by
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  have hu : (2*a+1)*r ≤ a*m := by
    by_contra! h
    have := Nat.mul_le_mul_left l h.le
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hu' : u+2 ≤ a := by omega
  have henv : Envelope l a u (r+1) := NarrowRight.analytic_height a m r l u ha ho hl hm hu hu' ht
  have hcen (he : 2*l*u=(l+1)*(a+1)) :
      2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) := by rw [hu,mul_add,he]
  have hres' (he : 2*l*u=(l+1)*(a+1)) :
      2*l ∣ a+1 ∧ (∀ p : ℕ, p.Prime → p ∣ a → 3 ≤ Nat.gcd l (p-1)) ∧
      r+1 < 1000000*l^2*(a+1) := by
    have hv := resonance l a u ho he
    obtain ⟨hg,_,hs⟩ := hres (hcen he)
    exact ⟨hv,hg,hs (Nat.le_of_dvd (by omega) hv)⟩
  have hco (hn : ¬a.Prime) : l < 4*(Nat.sqrt a+1) := by
    refine composite_exponent a l r ha ho hl ?_ hn hval
    by_cases he : 2*l*u=(l+1)*(a+1)
    · exact Or.inr (hres' he)
    left
    have := usual_row l a u (r+1) hl ha ho henv he
    linarith only [this,Nat.zero_le (r+1)]
  obtain ⟨q,hq,hqa,hnd,hd⟩ := hp0
  have hid (p e : ℕ) (hp : p.Prime) (hpow : a=p^e) (z : ℕ)
      (hz : z.Prime) (hza : z ∣ a) : z=p := by
    rw [hpow] at hza
    exact ((Nat.dvd_prime hp).mp (hz.dvd_of_dvd_pow hza)).resolve_left hz.ne_one
  have hne (p e : ℕ) (hp : p.Prime) (hpow : a=p^e) : 2*l*u ≠ (l+1)*(a+1) := by
    intro he
    obtain ⟨z,hz,hza,hz'⟩ := (hres (hcen he)).2.1 _ hd (Nat.gcd_dvd_left _ _)
    have h : z=q := (hid p e hp hpow z hz hza).trans (hid p e hp hpow q hq hqa).symm
    rw [h] at hz'
    exact hz' (Nat.gcd_dvd_right _ _)
  have ha' : 37 ≤ a := by
    by_cases he : 2*l*u=(l+1)*(a+1)
    · obtain ⟨hv,hg,_⟩ := hres' he
      have hn : ¬a.Prime := fun hp => hne a 1 hp (pow_one _).symm he
      obtain ⟨hp5,hgap⟩ := cofactor_gap a l ha ho hn hv hg
      nlinarith [Nat.sqrt_le a]
    have hv := (hval q 1 hq (ho.of_dvd_nat hqa) (by decide) (by simpa only [pow_one])).2
    rw [one_mul] at hv
    exact ordinary_weight l a r q hl ha ho hl' hco hq hqa hd hv
      (usual_row l a u (r+1) hl ha ho henv he)
  have h2u : 2*u≠a+1 := by
    intro hh
    have hx : 2*(a*m)=a*(4*r+1)+(2*r+1) := by rw [hu];linarith only [hh]
    have hg : a ∣ a*(4*r+1)+(2*r+1) := by rw [←hx];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact hnd (hqa.trans ((Nat.dvd_add_right (dvd_mul_right _ _)).mp hg))
  have hpp (p e : ℕ) (hp : p.Prime) (he : 0<e) (hpow : a=p^e) : l ∣ p-1 := by
    have hpq := hid p e hp hpow q hq hqa
    subst p
    exact power_restriction a q e l r _ u ha' ho hl hq he hpow rfl hd
      (hval q e hq (ho.of_dvd_nat hqa) he (dvd_of_eq hpow.symm)).2 henv (hne q e hq hpow) h2u
  refine ⟨ha',?_,hco,hpp,?_⟩
  · by_cases hp : a.Prime
    · exact Nat.le_of_dvd (by omega) (hpp a 1 hp (by decide) (pow_one _).symm)
    have hh := hco hp
    have hs : 4*(Nat.sqrt a+1) ≤ a := by
      by_cases h6 : Nat.sqrt a ≤ 6
      · omega
      nlinarith [Nat.sqrt_le a]
    omega
  · by_cases he : 2*l*u=(l+1)*(a+1)
    · exact Or.inr ⟨hcen he,(hres' he).1,(hres' he).2.2⟩
    exact Or.inl (usual_row l a u (r+1) hl ha ho henv he)

end OrderRight

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := OrderRight.reduce_window
