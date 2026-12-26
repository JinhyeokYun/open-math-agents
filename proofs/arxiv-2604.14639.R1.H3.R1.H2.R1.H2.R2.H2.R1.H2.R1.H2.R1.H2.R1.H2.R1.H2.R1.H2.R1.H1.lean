import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A polynomial bound for a centered right-boundary tie

Seok Hyun Byun and Svetlana Poznanović, Conjecture 1.1(c),
https://arxiv.org/abs/2604.14639.

Thanks to @i-kacba for the window in R1.H3.R1, @pRizz for the prime
and digit tests in R1.H3.R1.H2.R1, and Scott Schubr for the first
asymptotic correction in Theorem 8.5 and Lemma 9.1 of the eighth edition
of Location and uniqueness of the maximum in generalized Glasby–Paseman
sequences, https://doi.org/10.5281/zenodo.25612362. The sign suggested by
that coefficient motivated the following entirely finite argument.
The coordinate identities, the first three telescoping moments and
RightWindow.numerator_growth are from @JinhyeokYun's preceding proofs
on this branch. The two additional moments and higher-order finite
remainders below control the centered equality uniformly in both
the exponent and the weight. No external analytic hypothesis is used.

Put b=a+1, s=r+1, t=a−bi/s in column i. With p=1/a and h=b/s, the
adjacent entries of row r are 1+t and 1−pt times the normalized entry
of row s. Write X,Y for their n-th powers and W=X−Y. Then tW≥0 and
the sum of f(t)W equals the sum of (f(t)−f(t−h))X. The geometric
series expansion followed by the five moment identities gives
D_s ≤ (b(1−(n−1)/(2ns)))^n D_r once s ≥ 10^6 n² b. At the centered
equality the factor inside the power is a(m−r)/s, and growth of the
partial numerator is strictly larger. This excludes all such ties.
-/

namespace Pole
open Finset
noncomputable section

def tower (x : ℝ) : ℕ → ℕ → ℝ
  | 0, n => x^n
  | k+1, n => ∑ i ∈ range n, tower x k i

lemma tower_nonneg {x : ℝ} (hx : 0 ≤ x) (k n : ℕ) : 0 ≤ tower x k n := by
  induction k generalizing n with
  | zero => simp only [tower]; positivity
  | succ k ih => rw [tower]; exact sum_nonneg fun i _ => ih i

lemma tower_mono {x : ℝ} (hx : 0 ≤ x) (k m n : ℕ) (hm : m ≤ n) :
    tower x (k+1) m ≤ tower x (k+1) n := by
  rw [tower, tower]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i _ _ => tower_nonneg hx k i

lemma tower_bound {x : ℝ} (hx : 0 ≤ x) (k n : ℕ) :
    tower x (k+1) n ≤ (n:ℝ)^k * tower x 1 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ∑ i ∈ range n, tower x (k+1) i := by rw [tower]
      _ ≤ ∑ _i ∈ range n, (n:ℝ)^k * tower x 1 n :=
        sum_le_sum fun i hi => (tower_mono hx k i n (mem_range.mp hi).le).trans ih
      _ = _ := by simp [pow_succ]; ring

lemma tower_step (x : ℝ) (k n : ℕ) :
    tower x k n = (n.choose k:ℝ) + (x-1) * tower x (k+1) n := by
  induction k generalizing n with
  | zero =>
    simp only [tower, Nat.choose_zero_right, Nat.cast_one]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, sum_range_succ]
      linear_combination ih
  | succ k ih =>
    induction n with
    | zero => simp [tower]
    | succ n hn =>
      rw [show tower x (k+1) (n+1) = tower x (k+1) n + tower x k n by
            rw [tower, sum_range_succ]; rfl,
          show tower x (k+1+1) (n+1) = tower x (k+1+1) n + tower x (k+1) n by
            rw [tower, sum_range_succ]; rfl, Nat.choose_succ_succ', Nat.cast_add]
      linear_combination hn + ih n

def C (n : ℕ) (p t : ℝ) (k j : ℕ) : ℝ :=
  tower (1+t) (k+j) n + p*(-p)^k*tower (1-p*t) (k+j) n

lemma C_step (n : ℕ) (p t : ℝ) (k j : ℕ) :
    C n p t k j = (1+p*(-p)^k)*(n.choose (k+j):ℝ) + t*C n p t (k+1) j := by
  unfold C
  rw [tower_step (1+t) (k+j),tower_step (1-p*t) (k+j),
    show k+1+j=k+j+1 by omega,pow_succ]
  ring

lemma C_pos (n : ℕ) {p t : ℝ} (hp : 0 < p) (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    0 ≤ C n p t 0 1 := by
  simp only [C, pow_zero, mul_one]
  exact add_nonneg (tower_nonneg hx _ _) (mul_nonneg hp.le (tower_nonneg hy _ _))

lemma C_bound (n : ℕ) {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) (k j : ℕ) :
    |C n p t k (j+1)| ≤ (n:ℝ)^(k+j) * C n p t 0 1 := by
  unfold C
  simp only [pow_zero, mul_one, Nat.zero_add, ← Nat.add_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hp, abs_of_nonneg (tower_nonneg hx _ _),
      abs_of_nonneg (tower_nonneg hy _ _), mul_add]
  apply add_le_add (tower_bound hx (k+j) n)
  calc
    _ ≤ p * ((n:ℝ)^(k+j) * tower (1-p*t) 1 n) :=
      mul_le_mul (by simpa using (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hp.le hp' (n:=k)) hp.le)) (tower_bound hy (k+j) n)
        (tower_nonneg hy _ _) hp.le
    _ = _ := by ring

def A (n p : ℝ) : ℝ := 1/(n*(1+p))
def B (n p : ℝ) : ℝ := 1/2+(1-p)/(2*n*(1+p))
def α (n : ℝ) : ℝ := (n-1)/2
def β (n p : ℝ) : ℝ := (1-p)*(n^2-1)/12
def γ (n p : ℝ) : ℝ := (n^2-1)*(1-n*p+p^2)/24
def δ (n p : ℝ) : ℝ := (1-p)*(n^2-1)*((n^2-19)*(1+p^2)+5*(n-1)*(n+4)*p)/720

lemma choose_exp (n : ℕ) (hn : 7 ≤ n) :
    (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 ∧
    (n.choose 3:ℝ) = n*((n:ℝ)-1)*(n-2)/6 ∧
    (n.choose 4:ℝ) = n*((n:ℝ)-1)*(n-2)*(n-3)/24 ∧
    (n.choose 5:ℝ) = n*((n:ℝ)-1)*(n-2)*(n-3)*(n-4)/120 := by
  have he (k : ℕ) (hk : k ≤ n) : (n.choose (k+1):ℝ)*(k+1) = n.choose k*((n:ℝ)-k) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk] using h
  have e1 := he 1 (by omega)
  have e2 := he 2 (by omega)
  have e3 := he 3 (by omega)
  have e4 := he 4 (by omega)
  norm_num at e1 e2 e3 e4
  have r2 : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 := by linarith
  rw [r2] at e2
  have r3 : (n.choose 3:ℝ) = n*((n:ℝ)-1)*(n-2)/6 := by linarith
  rw [r3] at e3
  have r4 : (n.choose 4:ℝ) = n*((n:ℝ)-1)*(n-2)*(n-3)/24 := by linarith
  rw [r4] at e4
  exact ⟨r2,r3,r4,by linarith⟩

lemma poly (n : ℕ) (hn : 7 ≤ n) (p t : ℝ) :
    C n p t 0 2 - (α n - β n p*t + γ n p*t^2 + δ n p*t^3)*C n p t 0 1 =
    t^4*(C n p t 4 2 - α n*C n p t 4 1 + β n p*C n p t 3 1 -
      γ n p*C n p t 2 1 - δ n p*C n p t 1 1) := by
  obtain ⟨e2,e3,e4,e5⟩ := choose_exp n hn
  have e (k j : ℕ) := C_step n p t k j
  have es0 := e 0 2
  have es1 := e 1 2
  have es2 := e 2 2
  have es3 := e 3 2
  have ec0 := e 0 1
  have ec1 := e 1 1
  have ec2 := e 2 1
  have ec3 := e 3 1
  norm_num [e2,e3,e4,e5] at es0 es1 es2 es3 ec0 ec1 ec2 ec3
  rw [es0,es1,es2,es3,ec0]
  unfold α β γ δ
  linear_combination
    (-(((n:ℝ)-1)/2)*t)*ec1 +
    (-(((n:ℝ)-1)/2)*t^2)*ec2 +
    (-(((n:ℝ)-1)/2)*t^3)*ec3 +
    ((1-p)*((n:ℝ)^2-1)/12*t^2)*ec1 +
    ((1-p)*((n:ℝ)^2-1)/12*t^3)*ec2 -
    (((n:ℝ)^2-1)*(1-n*p+p^2)/24*t^3)*ec1
end
end Pole

namespace Pole
noncomputable section

def U (n p : ℝ) := (n^2-1)*(1+p)/(12*n)

theorem constants (n p : ℝ) (hn : 7 ≤ n) (hp : 0 < p) (hc : (2*n-1)*p ≤ 1) :
    p ≤ 1 ∧ 0 ≤ α n ∧ α n ≤ n ∧ 0 ≤ β n p ∧ β n p ≤ n^2 ∧
    0 ≤ γ n p ∧ γ n p ≤ n^2/12 ∧ 0 ≤ δ n p ∧ δ n p ≤ n^4 ∧
    0 ≤ A n p ∧ n * A n p ≤ 1 ∧ 0 ≤ U n p ∧ U n p ≤ n := by
  have hn' : 0 < n := by linarith
  have hp' : p ≤ 1 := by nlinarith
  have hp2 : p^2 ≤ 1 := by nlinarith
  have hn2 : 49 ≤ n^2 := by nlinarith
  have h0 : 0 ≤ 1-n*p+p^2 := by nlinarith
  have h1 : 1-n*p+p^2 ≤ 2 := by nlinarith
  have h2 : 0 ≤ 1-p := by linarith
  have h3 : 0 ≤ n^2-1 := by linarith
  have h4 : 0 ≤ n^2-19 := by linarith
  have h5 : 0 ≤ n-1 := by linarith
  unfold α β γ δ A U
  refine ⟨hp',by linarith,by linarith,by positivity,?_,by positivity,?_,by positivity,?_,
    by positivity,?_,by positivity,?_⟩
  · nlinarith only [h3, mul_nonneg hp.le h3]
  · nlinarith only [h3,mul_le_mul_of_nonneg_left h1 h3]
  · have h6 : (n^2-19)*(1+p^2)+5*(n-1)*(n+4)*p ≤ 12*n^2 := by
      nlinarith only [hn,hn2,mul_le_mul_of_nonneg_left hp2 h4,
        mul_le_mul_of_nonneg_left hp' (show 0 ≤ 5*(n-1)*(n+4) by positivity)]
    have h7 : (1-p)*(n^2-1) ≤ n^2 := by nlinarith only [mul_nonneg hp.le h3]
    have h8 := mul_le_mul h7 h6 (by positivity) (sq_nonneg _)
    nlinarith only [h8,show 0≤n^4 by positivity]
  · field_simp
    linarith
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hp' h3,h3]

theorem poly_bound (n : ℕ) (hn : 7 ≤ n) (p t : ℝ) (hp : 0 < p)
    (hc : (2*(n:ℝ)-1)*p ≤ 1) (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    |C n p t 0 2 - (α n - β n p*t + γ n p*t^2 + δ n p*t^3)*C n p t 0 1| ≤
      5*(n:ℝ)^5*t^4*C n p t 0 1 := by
  obtain ⟨hp',ha,ha',hb,hb',hg,hg',hd,hd',_⟩ :=
    constants n p (by exact_mod_cast hn) hp hc
  have hg'' : γ n p ≤ (n:ℝ)^2 := by linarith [sq_nonneg (n:ℝ)]
  have hC := C_pos n hp hx hy
  have hsub := C_bound n hp hp' hx hy
  have b4 := hsub 4 1
  have ba := mul_le_mul ha' (hsub 4 0) (abs_nonneg _) (Nat.cast_nonneg n)
  have bb := mul_le_mul hb' (hsub 3 0) (abs_nonneg _) (sq_nonneg _)
  have bg := mul_le_mul hg'' (hsub 2 0) (abs_nonneg _) (sq_nonneg _)
  have bd := mul_le_mul hd' (hsub 1 0) (abs_nonneg _) (show 0 ≤ (n:ℝ)^4 by positivity)
  norm_num at b4 ba bb bg bd
  rw [poly n hn p t, abs_mul,abs_of_nonneg (show 0 ≤ t^4 by positivity),
    show 5*(n:ℝ)^5*t^4*C n p t 0 1=t^4*(5*(n:ℝ)^5*C n p t 0 1) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  apply (add_le_add_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) _).trans
  rw [abs_mul,abs_of_nonneg ha,abs_mul,abs_of_nonneg hb,abs_mul,abs_of_nonneg hg,
      abs_mul,abs_of_nonneg hd]
  have up := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    (show 0≤(n:ℝ)^4*C n p t 0 1 by positivity)
  linarith only [b4,ba,bb,bg,bd,up]

theorem coord_poly (n : ℕ) (hn : 7 ≤ n) (p t : ℝ) (hp : 0 < p) :
    (1+t)^n - (A n p + B n p*t + U n p*t^2)*C n p t 0 1 =
    t^3*(tower (1+t) 3 n - A n p*C n p t 3 1 -
      B n p*C n p t 2 1 - U n p*C n p t 1 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨e2,e3,_,_⟩ := choose_exp n hn
  have e0 := C_step n p t 0 1
  have e1 := C_step n p t 1 1
  have e2' := C_step n p t 2 1
  have x0 := tower_step (1+t) 0 n
  have x1 := tower_step (1+t) 1 n
  have x2 := tower_step (1+t) 2 n
  rw [tower] at x0
  norm_num [e2,e3] at e0 e1 e2' x0 x1 x2
  have ea : (1:ℝ) - A n p*((1+p)*n) = 0 := by unfold A; field_simp; ring
  have eb : (n:ℝ)-A n p*((1+p*(-p))*(n*((n:ℝ)-1)/2)) -
      B n p*((1+p)*n) = 0 := by unfold A B; field_simp; ring
  have eu : (n:ℝ)*(n-1)/2-A n p*((1+p*(-p)^2)*(n*((n:ℝ)-1)*(n-2)/6)) -
      B n p*((1+p*(-p))*(n*((n:ℝ)-1)/2)) -
      U n p*((1+p)*n) = 0 := by unfold A B U; field_simp; ring
  rw [x0,x1,x2,e0]
  linear_combination ea + t*eb + t^2*eu - A n p*t*e1 - A n p*t^2*e2' - B n p*t^2*e1

theorem coord_bound (n : ℕ) (hn : 7 ≤ n) (p t : ℝ) (hp : 0 < p)
    (hc : (2*(n:ℝ)-1)*p ≤ 1) (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) :
    |(1+t)^n - (A n p + B n p*t + U n p*t^2)*C n p t 0 1| ≤
      4*(n:ℝ)^2*|t^3| *C n p t 0 1 := by
  have hn7 : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  obtain ⟨hp',_,_,_,_,_,_,_,_,ha,ha',hu,hu'⟩ := constants n p hn7 hp hc
  have hb : 0 ≤ B n p := by
    unfold B
    have : 0 ≤ 1-p := by linarith
    positivity
  have hb' : B n p ≤ 1 := by unfold B; field_simp; nlinarith
  have hC := C_pos n hp hx hy
  have hc1 : tower (1+t) 1 n ≤ C n p t 0 1 := by
    simp only [C, pow_zero, mul_one, Nat.zero_add]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (tower_nonneg hy _ _))
  have hsub := C_bound n hp hp' hx hy
  have b3 : |tower (1+t) 3 n| ≤ (n:ℝ)^2*C n p t 0 1 := by
    rw [abs_of_nonneg (tower_nonneg hx _ _)]
    exact (tower_bound hx 2 n).trans (mul_le_mul_of_nonneg_left hc1 (sq_nonneg _))
  have ba := mul_le_mul_of_nonneg_left (hsub 3 0) ha
  have ba' := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (n:ℝ)^2*C n p t 0 1 by positivity)
  have bb := mul_le_mul hb' (hsub 2 0) (abs_nonneg _) zero_le_one
  have bu := mul_le_mul hu' (hsub 1 0) (abs_nonneg _) hn'.le
  norm_num at ba bb bu
  rw [coord_poly n hn p t hp, abs_mul,show 4*(n:ℝ)^2*|t^3| *C n p t 0 1=
    |t^3| *(4*(n:ℝ)^2*C n p t 0 1) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans
  rw [abs_mul,abs_of_nonneg ha,abs_mul,abs_of_nonneg hb,abs_mul,abs_of_nonneg hu]
  linarith only [b3,ba,ba',bb,bu]
end
end Pole

namespace Pole
noncomputable section

lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x*(x^n-y^n) ≤ n*x^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ih hy,
      mul_nonneg (show 0≤(n:ℝ)*x^n by positivity) (sq_nonneg (x-y))]

def Local (n p t X Y Z : ℝ) : Prop :=
  let W := X-Y
  0 ≤ X ∧ 0 ≤ t*W ∧
  (0 ≤ t*X-A n p*W ∧ t*X-A n p*W ≤ t*W) ∧
  |t*X-A n p*W-B n p*(t*W)-U n p*(t^2*W)| ≤ 4*n^2*(t^3*W) ∧
  -(p*5*n^5)*(t^5*W) ≤ p*X+Y-(1+p)*Z-p*α n*(t*W)+p*β n p*(t^2*W)-
    p*γ n p*(t^3*W)-p*δ n p*(t^4*W)

lemma powers (n : ℕ) (p t : ℝ) :
    (1+t)^n-(1-p*t)^n=t*C n p t 0 1 ∧
    p*(1+t)^n+(1-p*t)^n-(1+p)=p*t^2*C n p t 0 2 := by
  have hx := tower_step (1+t) 0 n
  have hy := tower_step (1-p*t) 0 n
  have hx' := tower_step (1+t) 1 n
  have hy' := tower_step (1-p*t) 1 n
  rw [tower] at hx hy
  norm_num at hx hy hx' hy'
  simp only [C,Nat.zero_add,pow_zero,mul_one]
  constructor
  · linear_combination hx-hy
  · linear_combination p*hx+hy+p*t*hx'-p*t*hy'

lemma local_estimate (n : ℕ) (hn : 7 ≤ n) (p t Z : ℝ) (hp : 0 < p)
    (hc : (2*(n:ℝ)-1)*p ≤ 1) (hx : 0 ≤ 1+t) (hy : 0 ≤ 1-p*t) (hz : 0 ≤ Z) :
    Local n p t ((1+t)^n*Z) ((1-p*t)^n*Z) Z := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hC := C_pos n hp hx hy
  obtain ⟨e1,e2⟩ := powers n p t
  have e : (1+t)^n*Z-(1-p*t)^n*Z=t*C n p t 0 1*Z := by rw [← sub_mul, e1]
  have ht : 0 ≤ t*((1+t)^n*Z-(1-p*t)^n*Z) := by
    rw [e,← mul_assoc,← mul_assoc,← sq]
    positivity
  unfold Local
  dsimp only
  refine ⟨by positivity, ht, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (tangent _ _ hx hy n) hz
    have h2 := mul_le_mul_of_nonneg_right (tangent _ _ hy hx n) hz
    unfold A
    constructor
    · field_simp
      rw [mul_comm t p]
      linarith only [h1,ht]
    · field_simp
      rw [mul_comm t p]
      linarith only [h2,mul_nonneg hp.le ht]
  · have h := coord_bound n hn p t hp hc hx hy
    rw [e,show t*((1+t)^n*Z)-A n p*(t*C n p t 0 1*Z)-B n p*(t*(t*C n p t 0 1*Z))-
          U n p*(t^2*(t*C n p t 0 1*Z)) =
      ((1+t)^n - (A n p + B n p*t + U n p*t^2)*C n p t 0 1)*(t*Z) by ring,
      abs_mul]
    apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
    rw [abs_mul,abs_of_nonneg hz,abs_pow]
    have h4 : |t|^4=t^4 := by rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
    exact le_of_eq (by linear_combination (4*(n:ℝ)^2*C n p t 0 1*Z)*h4)
  · have h := (abs_le.mp (poly_bound n hn p t hp hc hx hy)).1
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right h (show 0≤p*t^2*Z by positivity),
      congrArg (fun u : ℝ => u*Z) e2]

lemma moment_estimate (n t X W A : ℝ) (hn : 0 ≤ n)
    (hh : 0 ≤ t*X-A*W ∧ t*X-A*W ≤ t*W) :
    |n*(t^2*X) - n*A*(t*W)| ≤ (t*W)/1000+250*n^2*(t^3*W) ∧
    (0 ≤ t^3*X-A*(t^2*W) ∧ t^3*X-A*(t^2*W) ≤ t^3*W) ∧
    n*(t^4*X) ≤ n*A*(t^3*W)+(t^3*W)+n^2*(t^5*W) := by
  have ht : 0 ≤ t*W := hh.1.trans hh.2
  have hu : n*|t| ≤ 1/1000+250*n^2*t^2 := by
    nlinarith only [sq_nonneg (500*n*|t|-1),
      congrArg (fun y : ℝ => n^2*y) (sq_abs t)]
  have hv : n*|t| ≤ 1+n^2*t^2 := by
    nlinarith only [sq_nonneg (n*|t|-1), congrArg (fun y : ℝ => n^2*y) (sq_abs t),
      show 0 ≤ n^2*t^2 by positivity]
  have e := mul_le_mul (le_refl (n*|t|)) hh.2 hh.1 (show 0 ≤ n*|t| by positivity)
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [show n*(t^2*X)-n*A*(t*W)=n*t*(t*X-A*W) by ring,
        abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hh.1]
    linarith only [e,mul_le_mul_of_nonneg_right hu ht]
  · linarith only [mul_nonneg (sq_nonneg t) hh.1]
  · linarith only [mul_le_mul_of_nonneg_left hh.2 (sq_nonneg t)]
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self t) hn) hh.1
    linarith only [mul_le_mul_of_nonneg_left
      (h.trans (e.trans (mul_le_mul_of_nonneg_right hv ht))) (sq_nonneg t)]
end
end Pole

namespace Pole
noncomputable section

lemma second (n h D M M₂ S₃ a : ℝ) (hn : 7 ≤ n) (hh : 0 < h) (hs : n*h ≤ 1/1000000)
    (hD : 0 ≤ D) (hm : 0 ≤ M ∧ M ≤ h*D) (ha : n*a ≤ 1) (s3 : 0 ≤ S₃)
    (e3 : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hm2 : |n*M₂-n*a*(h*D)| ≤ h*D/1000+250*n^2*S₃) :
    n*M₂ ≤ 2*h*D ∧ n*S₃ ≤ 4*h^2*D ∧ -h^2*D/100 ≤ n*(S₃-3*a*h^2*D) := by
  have hn' : 0 < n := by linarith
  have hd := mul_nonneg hh.le hD
  have hd' := mul_nonneg (sq_nonneg h) hD
  have hm0 := hm.1
  have hm1 := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ n*h^2 by positivity)
  have hu := mul_le_mul_of_nonneg_right hs (show 0 ≤ n*S₃ by positivity)
  have hx := mul_le_mul_of_nonneg_right hs hd'
  have h3 := congrArg (fun x => n*x) e3
  have h4 : n*S₃ ≤ 4*h^2*D := by
    linarith only [hu,hx,h3,hd',mul_le_mul_of_nonneg_right ha hd',
      mul_le_mul_of_nonneg_left (abs_le.mp hm2).2 hh.le,
      show 0 ≤ n*h^2*M by positivity]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0≤n by positivity)
  refine ⟨?_, h4, ?_⟩
  · linarith only [(abs_le.mp hm2).2,h5,mul_le_mul_of_nonneg_right hs hd,
      mul_le_mul_of_nonneg_right ha hd,hd]
  · linarith only [h4,hu,hx,h3,hm1,hd',
      mul_le_mul_of_nonneg_left (abs_le.mp hm2).1 hh.le]

lemma offset (n h D M S₂ S₃ b u : ℝ) (hn : 7 ≤ n) (hh : 0 < h)
    (hD : 0 ≤ D) (hm : 0 ≤ M ∧ M ≤ h*D) (hu : 0 ≤ u ∧ u ≤ n)
    (e2 : S₂=h*(2*M-h*D)) (h3 : n*S₃ ≤ 4*h^2*D)
    (h1 : |M-b*(h*D)-u*S₂| ≤ 4*n^2*S₃) :
    |S₂| ≤ h^2*D ∧ S₂ - (2*b-1)*h^2*D ≤ 34*n*h^3*D := by
  have hn' : 0 < n := by linarith
  have h2 : |S₂| ≤ h^2*D := by
    rw [abs_le]
    constructor <;> linarith only [e2,mul_nonneg hh.le hm.1,
      mul_le_mul_of_nonneg_left hm.2 hh.le]
  refine ⟨h2,?_⟩
  have h4 := mul_le_mul (abs_le.mp h2).2 hu.2 hu.1 (show 0 ≤ h^2*D by positivity)
  linarith only [e2, mul_le_mul_of_nonneg_left h4 hh.le,
     mul_le_mul_of_nonneg_left (abs_le.mp h1).2 hh.le,
     mul_le_mul_of_nonneg_left h3 (show 0 ≤ n*h by positivity)]

lemma higher (n h D M M₂ M₃ M₄ S₂ S₃ S₄ S₅ a : ℝ)
    (hn : 7 ≤ n) (hh : 0 < h) (hs : n*h ≤ 1/1000000)
    (hD : 0 ≤ D) (hm : 0 ≤ M ∧ M ≤ h*D) (ha : 0 ≤ a ∧ n*a ≤ 1)
    (s2 : |S₂| ≤ h^2*D) (s3 : 0 ≤ S₃) (s5 : 0 ≤ S₅)
    (h3 : n*S₃ ≤ 4*h^2*D) (hm2 : 0 ≤ M₂ ∧ n*M₂ ≤ 2*h*D)
    (hm3 : 0 ≤ M₃-a*S₂ ∧ M₃-a*S₂ ≤ S₃) (hm4 : n*M₄ ≤ n*a*S₃+S₃+n^2*S₅)
    (e4 : S₄=h*(4*M₃-6*h*M₂+4*h^2*M-h^3*D))
    (e5 : S₅=h*(5*M₄-10*h*M₃+10*h^2*M₂-5*h^3*M+h^4*D)) :
    n*S₄ ≥ -40*h^3*D ∧ n^2*S₅ ≤ 50*h^3*D := by
  have hn' : 0 < n := by linarith
  have hm0 := hm.1
  have hd : 0 ≤ h^3*D := by positivity
  have h2 := mul_le_mul s2 ha.2 (mul_nonneg hn'.le ha.1) (show 0 ≤ h^2*D by positivity)
  obtain ⟨h2l,h2r⟩ := abs_le.mp (show |S₂*(n*a)| ≤ h^2*D by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hn'.le ha.1)]
    simpa using h2)
  have hmx : |n*M₃| ≤ 5*h^2*D := by
    rw [abs_le]
    constructor <;> linarith only [h2l,h2r,h3,mul_nonneg hn'.le hm3.1,
      mul_le_mul_of_nonneg_left hm3.2 hn'.le,show 0 ≤ h^2*D by positivity]
  have h0 := mul_le_mul_of_nonneg_right hs hd
  have h6 := mul_le_mul_of_nonneg_left hm2.2 (sq_nonneg h)
  constructor
  · linarith only [congrArg (fun x => n*x) e4, h0,h6,hd,
      mul_le_mul_of_nonneg_left (abs_le.mp hmx).1 hh.le,
      show 0 ≤ n*h^3*M by positivity]
  · have h7 := mul_le_mul_of_nonneg_left hm4 (show 0≤n*h by positivity)
    have h8 := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ n*h*S₃ by positivity)
    have h9 := mul_le_mul_of_nonneg_right hs (show 0 ≤ n^2*S₅ by positivity)
    have h10 := mul_le_mul_of_nonneg_right hs (show 0 ≤ n*h^4*D by positivity)
    linarith only [congrArg (fun x => n^2*x) e5,h0,hd,h7,h8,h9,h10,
      mul_le_mul_of_nonneg_left (abs_le.mp hmx).1 (show 0 ≤ n*h^2 by positivity),
      mul_le_mul_of_nonneg_left hm2.2 (show 0 ≤ n*h^3 by positivity),
      mul_le_mul_of_nonneg_left h3 hh.le,show 0 ≤ n^2*h^4*M by positivity]
end
end Pole

namespace Pole
noncomputable section

def K (n p : ℝ) := (n-1)/(4*n)*(p/(1+p))*(α n)^2

theorem gap (n p : ℝ) (hn : 7 ≤ n) (hp : 0 < p) (hc : (2*n-1)*p ≤ 1) :
    n/250 ≤ 3*A n p*γ n p - (2*B n p-1)*β n p + K n p := by
  have hn' : 0 < n := by linarith
  have hp' : p ≤ 1/13 := by nlinarith
  have e : 3*A n p*γ n p - (2*B n p-1)*β n p + K n p =
      (n-1)*(2*(n+1)*(1+p^2)-(3*n^2+4*n-11)*p)/(48*n*(1+p)) := by
    unfold A B γ β K α
    field_simp
    ring
  have h1 : 3*n^2+4*n-11 ≤ (5*n/3+2)*(2*n-1) := by nlinarith [sq_nonneg (n-5/2)]
  have h2 : n/3 ≤ 2*(n+1)*(1+p^2)-(3*n^2+4*n-11)*p := by
    linarith only [mul_le_mul_of_nonneg_right h1 hp.le, mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 5*n/3+2 by positivity),show 0 ≤ (n+1)*p^2 by positivity]
  rw [e,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ n-1 by linarith),
    mul_le_mul_of_nonneg_left hp' (sq_nonneg n),mul_le_mul_of_nonneg_left hn hn'.le, hn']

lemma estimate (n p h D Z S₂ S₃ S₄ S₅ : ℝ) (hn : 7 ≤ n) (hp : 0 < p)
    (hc : (2*n-1)*p ≤ 1) (hh : 0 < h) (hs : n^2*h ≤ 1/1000000) (hD : 0 ≤ D)
    (s2 : S₂-(2*B n p-1)*h^2*D ≤ 34*n*h^3*D)
    (s3 : -h^2*D/100 ≤ n*(S₃-3*A n p*h^2*D))
    (s4 : n*S₄ ≥ -40*h^3*D) (s5 : n^2*S₅ ≤ 50*h^3*D)
    (localSum : -(p*5*n^5)*S₅ ≤ p*D+D-(1+p)*Z-p*α n*(h*D)+p*β n p*S₂-
        p*γ n p*S₃-p*δ n p*S₄) :
    p*α n*(h*D)-p*K n p*h^2*D ≤ (1+p)*(D-Z) := by
  obtain ⟨_,_,_,hb,hb',hg,hg',hd,hd',_⟩ := constants n p hn hp hc
  have hn' : 0 < n := by linarith
  have s2' : p*n*β n p*(S₂-(2*B n p-1)*h^2*D) ≤ 34*p*n^4*h^3*D := by
    linarith only [mul_le_mul_of_nonneg_left s2 (show 0 ≤ p*n*β n p by positivity),
      mul_le_mul_of_nonneg_right hb' (show 0 ≤ p*n^2*h^3*D by positivity)]
  have s3' : -(p*n^2*h^2*D)/1200 ≤ p*γ n p*(n*(S₃-3*A n p*h^2*D)) := by
    linarith only [mul_le_mul_of_nonneg_left s3 (show 0 ≤ p*γ n p by positivity),
      mul_le_mul_of_nonneg_right hg' (show 0 ≤ p*h^2*D by positivity)]
  have s4' : -40*p*n^4*h^3*D ≤ p*δ n p*(n*S₄) := by
    linarith only [mul_le_mul_of_nonneg_left s4 (show 0 ≤ p*δ n p by positivity),
      mul_le_mul_of_nonneg_right hd' (show 0 ≤ p*h^3*D by positivity)]
  have s5' := mul_le_mul_of_nonneg_left s5 (show 0 ≤ p*n^4 by positivity)
  have u := mul_le_mul_of_nonneg_right hs (show 0 ≤ p*n^2*h^2*D by positivity)
  have g := mul_le_mul_of_nonneg_right (gap n p hn hp hc) (show 0 ≤ p*n*h^2*D by positivity)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [s2',s3',s4',s5',u,g,mul_le_mul_of_nonneg_left localSum hn'.le,
    show 0 ≤ p*n^2*h^2*D by positivity]

lemma quadratic (n : ℕ) (w : ℝ) (hw : 0 ≤ w) (h : (n:ℝ)*w ≤ 1/2) :
    1-(n:ℝ)*w + n*((n:ℝ)-1)/4*w^2 ≤ (1-w)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have h1 : (n:ℝ)*w ≤ 1/2 := by linarith
    have h2 : 0 ≤ 1-w := by linarith [show 0 ≤ (n:ℝ)*w by positivity]
    rw [pow_succ (1-w)]
    linarith only [mul_le_mul_of_nonneg_right (ih h1) h2,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n:ℝ)*w^2 by positivity),
      show 0 ≤ (n:ℝ)*w^3 by positivity, show 0 ≤ (n:ℝ)*w^2 by positivity]

lemma finish (n : ℕ) (p h D Z : ℝ) (hn : (7:ℝ) ≤ n) (hp : 0<p) (hh : 0<h)
    (hs : (n:ℝ)*h ≤ 1/1000000) (hD : 0 ≤ D)
    (he : p*α n*(h*D)-p*K n p*h^2*D ≤ (1+p)*(D-Z)) :
    Z ≤ (1-p*α n*h/((n:ℝ)*(1+p)))^n * D := by
  have hn' : (0:ℝ) < n := by linarith
  let w := p*α n*h/((n:ℝ)*(1+p))
  have ha : 0 ≤ α n := by unfold α; linarith
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have h1 : (n:ℝ)*w ≤ 1/2 := by
    unfold w α
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs hp.le,hp,show 0≤p*h by positivity]
  have ht := mul_le_mul_of_nonneg_right (quadratic n w hw h1) hD
  have e1 : (1+p)*n*w = p*α n*h := by unfold w; field_simp
  have e2 : (1+p)*n*((n:ℝ)-1)/4*w^2 = p*K n p*h^2 := by
    unfold w K
    field_simp
  apply le_trans _ ht
  apply le_of_mul_le_mul_left _ (show 0<1+p by positivity)
  linarith only [he,congrArg (fun u => u*D) e1,congrArg (fun u => u*D) e2]
end
end Pole

/-!
Summation by parts through degree five. The first three equations of
sum_shift are the earlier UniformRight argument from the same branch.
-/
namespace Pole
noncomputable section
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


theorem aggregate (n : ℕ) (hn : 7 ≤ n) (I : Finset ℕ) (x y z t : ℕ → ℝ) (p h : ℝ)
    (hp : 0 < p) (hc : (2*(n:ℝ)-1)*p ≤ 1) (hh : 0 < h) (hs : (n:ℝ)^2*h ≤ 1/1000000)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i)
    (hk : ∀ i ∈ I, Local n p (t i) (x i) (y i) (z i)) :
    (∑ i ∈ I, z i) ≤ (1-p*α n*h/((n:ℝ)*(1+p)))^n * (∑ i ∈ I, x i) := by
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  have ns : (n:ℝ)*h ≤ 1/1000000 := by
    linarith only [hs,mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hh.le]
  obtain ⟨hy,_,e1,e2,e3,e4,e5⟩ := sum_shift I x y t h ht
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,ha',hu,hu'⟩ := constants n p hn' hp hc
  have hD := Finset.sum_nonneg (s:=I) fun i hi => (hk i hi).1
  have hM₂ := Finset.sum_nonneg (s:=I) fun i hi => mul_nonneg (sq_nonneg (t i)) (hk i hi).1
  have s3 := Finset.sum_nonneg (s:=I) (f:=fun i => (t i)^3*(x i-y i)) fun i hi => by
    linarith only [mul_nonneg (sq_nonneg (t i)) (hk i hi).2.1]
  have s5 := Finset.sum_nonneg (s:=I) (f:=fun i => (t i)^5*(x i-y i)) fun i hi => by
    linarith only [mul_nonneg (show 0 ≤ (t i)^4 by positivity) (hk i hi).2.1]
  have hM0 := Finset.sum_nonneg (s:=I) fun i hi => (hk i hi).2.2.1.1
  have hM1 := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).2.2.1.2
  have hm (i : ℕ) (hi : i ∈ I) := moment_estimate n (t i) (x i) (x i-y i) (A n p)
    (by positivity) (hk i hi).2.2.1
  have h1 := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).2.2.2.1
  have h2 := Finset.sum_le_sum (s:=I) fun i hi => (hm i hi).1
  have h30 := Finset.sum_nonneg (s:=I) fun i hi => (hm i hi).2.1.1
  have h31 := Finset.sum_le_sum (s:=I) fun i hi => (hm i hi).2.1.2
  have h4 := Finset.sum_le_sum (s:=I) fun i hi => (hm i hi).2.2
  have localSum := Finset.sum_le_sum (s:=I) fun i hi => (hk i hi).2.2.2.2
  replace h1 := (Finset.abs_sum_le_sum_abs ..).trans h1
  replace h2 := (Finset.abs_sum_le_sum_abs ..).trans h2
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_div,hy,e1,sub_self,mul_zero,sub_zero] at hM0 hM1 h1 h2 h30 h31 h4 localSum
  obtain ⟨m2,u3,l3⟩ := second n h _ _ _ _ _ hn' hh ns hD ⟨hM0,hM1⟩ ha' s3 e3 h2
  obtain ⟨ab2,u2⟩ := offset n h _ _ _ _ _ _ hn' hh hD ⟨hM0,hM1⟩ ⟨hu,hu'⟩ e2 u3 h1
  obtain ⟨l4,u5⟩ := higher n h _ _ _ _ _ _ _ _ _ _ hn' hh ns hD ⟨hM0,hM1⟩ ⟨ha,ha'⟩
    ab2 s3 s5 u3 ⟨hM₂,m2⟩ ⟨h30,h31⟩ h4 e4 e5
  exact finish n p h _ _ hn' hp hh ns hD
    (estimate n p h _ _ _ _ _ _ hn' hp hc hh hs hD u2 l3 l4 u5 localSum)
end
end Pole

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

namespace Pole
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


theorem growth (n : ℕ) (hn : 7 ≤ n) (a : ℝ) (r : ℕ) (ha : 5 ≤ a)
    (hna : 2*(n:ℝ) ≤ a+1) (hs : 1000000*(n:ℝ)^2*(a+1) ≤ (r:ℝ)+1) :
    pref a (r+1) n (r+1) ≤
      ((a+1)*(1-((n:ℝ)-1)/(2*n*(r+1))))^n * pref a r n r := by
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
  have hu : (n:ℝ)^2*h ≤ 1/1000000 := by
    unfold h s
    field_simp
    linarith
  have hc : (2*(n:ℝ)-1)*p ≤ 1 := by
    unfold p
    field_simp
    linarith
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have eu : p*α n*h/((n:ℝ)*(1+p))=((n:ℝ)-1)/(2*n*(r+1)) := by
    unfold h s p α
    field_simp
  rw [← eu, mul_pow,mul_assoc, mul_comm ((a+1)^n)]
  apply (div_le_iff₀ (show 0 < (a+1)^n by positivity)).mp
  change Z ≤ (1-p*α n*h/((n:ℝ)*(1+p)))^n * D
  rw [eD,eZ]
  apply aggregate n hn I X Y W t p h pp hc hh hu (weighted_shift n (by omega) a r t h et)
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
    exact local_estimate n hn p (t i) _ pp hc (by linarith) h₂ (by unfold row; positivity)

theorem resonant_exclusion (n a m r : ℕ) (hn : 7 ≤ n) (ha : 5 ≤ a)
    (hm : 2*r+2 ≤ m) (hna : 2*n ≤ a+1)
    (hc : 2*n*(a*m)=2*n*((2*a+1)*r)+(n+1)*(a+1))
    (hs : 1000000*n^2*(a+1) ≤ r+1) :
    pref a m n r / pref a r n r ≠ pref a m n (r+1) / pref a (r+1) n (r+1) := by
  have ha' : (5:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hM : (r:ℝ)+1 ≤ (m:ℝ)-r := by
    have h : 2*(r:ℝ)+2 ≤ m := by exact_mod_cast hm
    linarith
  let R := ((a:ℝ)+1)*(1-((n:ℝ)-1)/(2*n*(r+1)))
  have he : R*((r:ℝ)+1)=a*((m:ℝ)-r) := by
    have h0 : 2*(n:ℝ)*(a*m)=2*n*((2*(a:ℝ)+1)*r)+(n+1)*(a+1) := by exact_mod_cast hc
    unfold R
    field_simp
    linarith only [h0]
  have hR : 3 ≤ R := by
    apply le_of_mul_le_mul_right _ (show 0<(r:ℝ)+1 by positivity)
    linarith only [he, mul_le_mul_of_nonneg_left hM ha0.le,
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ (r:ℝ)+1 by positivity),
      show 0 ≤ (r:ℝ)+1 by positivity]
  have hd : pref a (r+1) n (r+1) ≤ R^n * pref a r n r :=
    growth n hn a r ha' (by exact_mod_cast hna) (by exact_mod_cast hs)
  have hu := (numerator_growth a R m r n (by omega) (by omega) ha0 hM he hR).1
  have px := pref_pos a m n r ha0
  have pd := pref_pos a r n r ha0
  have pe := pref_pos a (r+1) n (r+1) ha0
  intro heq
  have h := (div_eq_div_iff pd.ne' pe.ne').mp heq
  have pos : 0 < (1/((r:ℝ)+1))*pref a m n r*pref a r n r := by positivity
  linarith only [h,pos,mul_le_mul_of_nonneg_right hd px.le,mul_le_mul_of_nonneg_right hu pd.le]

end Pole

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := Pole.resonant_exclusion
