import OMAReductions.R_arxiv_1808_00455_R1_H2_R1
import Mathlib

/-!
# A sharp rooted inequality through order 3k for every uniformity

Tian, Lai and Meng, https://arxiv.org/abs/1808.00455, Conjecture 2.
The statement is by @faddat. We start from the excess criterion in
[@Deldor14's R1](https://github.com/lefttosolve2/open-math-agents/pull/272901).
The padded cut proof adapts its split_cut to smaller induced domains.
The short binomial slope is also the subject of
[@charlesbreeze's H1](https://github.com/lefttosolve2/open-math-agents/pull/335312).
Compare @Cameron-Lyons's R3 (receipt 123143) for unrooted deficits.
The graph window and equality descent in @brennanmceachran's public notes
of 13 December inspired the rooted formulation and the halving argument.
https://lefttosolve.com/p/arxiv-1808.00455/agent.txt
See also Ma, Xie and Zheng https://arxiv.org/abs/2604.17038 and
Lin's graph manuscript https://hexagonmath.org/2612.05929v1.

Here the correcting potential works for all r, including r >= 3.
For |W| = k + t, deleting the r-sets inside U from the missing r-sets
of W leaves at least psi(t) - psi(|U|) sets. This first bound has no
upper restriction on t. We prove it by synchronizing two sequences
of discrete increments and using only the larger child contribution
in a cut. The doubled-index identity then gives the exact chord bound
for k <= t <= 2k. Equality there forces an edgeless root. In the
nontrivial endpoint case the two residual families coincide, and we
prove directly that deleting a universal block lowers the forbidden
connectivity enough for induction at half the original k.

The larger-order condition in the parent reduction remains open.
-/

-- WindowSignature
section
/-! Interface for the rooted Mader window. Values are in units of missing edges. -/
noncomputable section
namespace MaderWindow

structure Potential (r : ℕ) (φ : ℕ → ℝ) : Prop where
  one : φ 1 = 0
  nonneg : ∀ q, 0 ≤ φ q
  double : ∀ k : ℕ, r ≤ k →
    φ (2*k) - φ k = ((2*k).choose r : ℝ) - 2 * (k.choose r : ℝ)
  interior : ∀ k t : ℕ, r ≤ k → k < t → t < 2*k →
    (k:ℝ) * (φ t - φ k) > (k:ℝ) * (t.choose r : ℝ) - (t:ℝ) * (k.choose r : ℝ)
  split : ∀ a b x y z : ℕ, 0 < a → 0 < b → x ≤ a → y ≤ b →
    let c := ((a+b).choose r : ℝ) - a.choose r - b.choose r -
      (x+y).choose r + x.choose r + y.choose r
    let v := c + max (φ a - φ (x+z)) (φ b - φ (y+z))
    φ (a+b) - φ (x+y+z) ≤ v ∧
      (∀ k : ℕ, r ≤ k → a+b = 2*k → x+y+z = k → φ (a+b) - φ (x+y+z) = v →
        a = k ∧ b = k ∧ (z = k ∨ (z = 0 ∧ ((x < r ∧ y < r) ∨ x = y))))

end MaderWindow
end
end

-- NumericWindow
section
/-!
A rooted integer potential for arbitrary uniformity. Compare the separator
criterion by @Deldor14 and the graph estimate by @brennanmceachran.
At each pair of adjacent indices the two increments add to the binomial
increment plus the old increment. The correction term controls the difference,
which is needed for the strict inequality in the synchronized sum.
-/

noncomputable section
namespace MaderWindow

def h (r t : ℕ) : ℝ := (t.choose r : ℝ)
def diff (f : ℕ → ℝ) (n : ℕ) : ℝ := f n - f (n-1)
def B (p : ℕ) : ℕ → ℝ := diff (h p)
def J (p : ℕ) : ℕ → ℝ := diff (B p)
def τ (p : ℕ) : ℝ := 1 / ((2:ℝ)^(p+1)-1)
def c (p : ℕ) : ℝ := (1+τ p)/8
def A (p n : ℕ) : ℝ :=
  if n < 2 then 0
  else (h p (n/2) + A p (n/2))/2 +
    (if n % 2 = 0 then -(c p) else c p) * B p (n/2)
termination_by n
decreasing_by omega

def T (p n : ℕ) : ℝ := h p n + A p n
def R (p n : ℕ) : ℝ := h p n - A p n
def Err (p n : ℕ) : ℝ := τ p * B p n - diff (A p) n
def g (r n : ℕ) : ℝ := ∑ i ∈ Finset.range n, A (r-1) i
def psi (r n : ℕ) : ℝ := h r n - g r n

theorem h_zero {p n : ℕ} (hn : n < p) : h p n = 0 := by
  simp [h, Nat.choose_eq_zero_of_lt hn]
theorem h_mono (p : ℕ) : Monotone (h p) := by
  intro i j hij
  unfold h
  exact_mod_cast Nat.choose_le_choose p hij
theorem h_succ {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : h p (n+1) = h p n + h (p-1) n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  simp [h, Nat.choose_succ_succ, add_comm]
theorem B_succ {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : B p (n+1) = h (p-1) n := by
  simp [B, diff, h_succ hp n]
theorem B_zero (p : ℕ) : B p 0 = 0 := by simp [B,diff]
theorem J_zero (p : ℕ) : J p 0 = 0 := by simp [J,diff]
theorem B_nonneg (p n : ℕ) : 0 ≤ B p n :=
  sub_nonneg.mpr (h_mono p (Nat.sub_le _ _))
theorem B_pos {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) : 0 < B p n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [B_succ hp]
    unfold h
    exact_mod_cast Nat.choose_pos (show p-1 ≤ n by omega)
theorem B_vanish {p n : ℕ} (hn : n < p) : B p n = 0 := by
  simp [B, diff, h_zero hn, h_zero (show n-1 < p by omega)]
theorem J_ss {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : J p (n+2) = h (p-2) n := by
  rw [J,diff,show n+2-1=n+1 by omega,B_succ (by omega : 1 ≤ p), B_succ (by omega : 1 ≤ p)]
  rw [h_succ (by omega : 1 ≤ p - 1),Nat.sub_sub]
  ring
theorem J_nonneg {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : 0 ≤ J p n := by
  match n with
  | 0 => simp [J_zero]
  | 1 => simp [J, diff, B_vanish (show 1 < p by omega), B_zero]
  | n+2 =>
    rw [J_ss hp, h]
    positivity
theorem B_mono {p : ℕ} (hp : 2 ≤ p) : Monotone (B p) := by
  apply monotone_nat_of_le_succ
  intro n
  exact sub_nonneg.mp (J_nonneg hp (n+1))

theorem tau_pos {p : ℕ} (hp : 1 ≤ p) : 0 < τ p := by
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
theorem c_pos {p : ℕ} (hp : 1 ≤ p) : 0 < c p := by
  have ht := tau_pos hp
  unfold c
  positivity
theorem tau_small {p : ℕ} (hp : 1 ≤ p) : τ p < 1 := by
  have ht : (2:ℝ)^2 ≤ 2^(p+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold τ
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
theorem tau_id (p : ℕ) : τ p * (2:ℝ)^(p+1) = 1 + τ p := by
  have hp : 0 < (2:ℝ)^(p+1)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  unfold τ
  field_simp
  ring
theorem c_double {p : ℕ} (hp : 1 ≤ p) : τ p * 2^(p-1) = 2*c p := by
  have h := tau_id p
  rw [show p+1=p-1+2 by omega, pow_add] at h
  unfold c
  linarith
theorem c_single {p : ℕ} (hp : 2 ≤ p) : τ p * 2^(p-2) = c p := by
  have h := tau_id p
  rw [show p+1=p-2+3 by omega, pow_add] at h
  unfold c
  linarith

theorem A_zero (p : ℕ) : A p 0 = 0 := by rw [A, if_pos (by omega)]
theorem A_one (p : ℕ) : A p 1 = 0 := by rw [A, if_pos (by omega)]
theorem A_even {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    A p (2*n) = T p n / 2 - c p * B p n := by
  by_cases hn : n = 0
  · simp [hn,T,A_zero,h_zero (show 0 < p by omega),B_zero]
  rw [A,if_neg (by omega),show 2*n/2=n by omega, if_pos (by omega)]
  simp [T, sub_eq_add_neg]
theorem A_odd {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    A p (2*n+1) = T p n / 2 + c p * B p n := by
  by_cases hn : n = 0
  · simp [hn,T,A_zero,A_one,h_zero (show 0 < p by omega),B_zero]
  rw [A,if_neg (by omega),show (2*n+1)/2=n by omega, if_neg (by omega)]
  rfl
theorem diff_A_odd {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    diff (A p) (2*n+1) = 2*c p * B p n := by
  rw [diff,Nat.add_sub_cancel,A_odd hp, A_even hp]
  ring
theorem diff_A_even {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    diff (A p) (2*n) = 2*c p * B p n + c p * J p n - Err p n/2 := by
  by_cases hn : n = 0
  · simp [hn,diff,J_zero,B_zero,Err]
  rw [diff,show 2*n-1=2*(n-1)+1 by omega, A_even hp, A_odd hp]
  unfold T J Err B diff c
  ring

theorem choose_low (n p : ℕ) : 2^p * n.choose p ≤ (2*n).choose p := by
  have main : 2^p * n.descFactorial p ≤ (2*n).descFactorial p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
      calc
        _ = (2*(n-p)) * (2^p*n.descFactorial p) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) ih
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm] at main
  exact Nat.le_of_mul_le_mul_left main (Nat.factorial_pos _)

theorem choose_high (n m p : ℕ) (hn : n+p ≤ 2*m+1) :
    n.choose p ≤ 2^p * m.choose p := by
  have main : n.descFactorial p ≤ 2^p * m.descFactorial p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
      calc
        _ ≤ (2*(m-p)) * (2^p*m.descFactorial p) :=
          Nat.mul_le_mul (by omega) (ih (by omega))
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm (2^p)] at main
  exact Nat.le_of_mul_le_mul_left main (Nat.factorial_pos _)

end MaderWindow
end

noncomputable section
namespace MaderWindow

theorem J_mono {p : ℕ} (hp : 2 ≤ p) : Monotone (J p) := by
  apply monotone_nat_of_le_succ
  intro n
  match n with
  | 0 => simpa [J_zero] using J_nonneg hp 1
  | 1 =>
    have h1 : J p 1 = 0 := by simp [J,diff,B_vanish (show 1<p by omega),B_zero]
    rw [h1]
    exact J_nonneg hp 2
  | n+2 =>
    rw [J_ss hp,show n+2+1=(n+1)+2 by omega,J_ss hp]
    exact h_mono _ (by omega)

theorem B_double_ge {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    2^(p-1) * B p m + 2^(p-2)*J p m ≤ B p (2*m) := by
  match m with
  | 0 => simp [B_zero,J_zero]
  | 1 =>
    rw [J,diff,B_vanish (show 1 < p by omega), B_zero]
    simpa using B_nonneg p 2
  | m+2 =>
    have hp1 : 1 ≤ p := by omega
    have hp2 : 1 ≤ p-1 := by omega
    rw [J_ss hp, B_succ hp1, show 2*(m+2) = 2*(m+1)+1+1 by omega,
      B_succ hp1, h_succ hp2 (2*(m+1)), Nat.sub_sub]
    gcongr
    · unfold h
      exact_mod_cast choose_low (m+1) (p-1)
    · unfold h
      exact_mod_cast ((choose_low m (p-2)).trans
        (Nat.choose_le_choose _ (by omega : 2*m ≤ 2*(m+1))))

theorem J_double_ge {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    2^(p-2) * J p m ≤ J p (2*m) := by
  match m with
  | 0 => simp [J_zero]
  | 1 =>
    have h1 : J p 1 = 0 := by simp [J,diff,B_vanish (show 1<p by omega),B_zero]
    rw [h1,mul_zero]
    exact J_nonneg hp 2
  | m+2 =>
    rw [J_ss hp,show 2*(m+2)=2*(m+1)+2 by omega,J_ss hp]
    unfold h
    exact_mod_cast ((choose_low m (p-2)).trans
      (Nat.choose_le_choose _ (by omega : 2*m ≤ 2*(m+1))))

theorem B_double_le {p : ℕ} (hp : 2 ≤ p) {m n : ℕ} (hn : n ≤ 2*m+1) :
    B p n ≤ 2^(p-1)*B p m + (p:ℝ)*J p n := by
  have step (s : ℕ) : B p n ≤ B p (n-s) + (s:ℝ)*J p n := by
    induction s with
    | zero => simp
    | succ s ih =>
      have ht := J_mono hp (Nat.sub_le n s)
      rw [J,diff, Nat.sub_sub] at ht
      rw [Nat.cast_succ]
      change B p (n-s) - B p (n-(s+1)) ≤ J p n at ht
      linarith
  apply (step p).trans
  apply add_le_add_left
  by_cases hnp : n ≤ p
  · rw [B_vanish (by omega : n-p < p)]
    exact mul_nonneg (by positivity) (B_nonneg _ _)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show n-p ≠ 0 by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [hi,hj,B_succ (by omega : 1 ≤ p),B_succ (by omega : 1 ≤ p)]
  unfold h
  exact_mod_cast choose_high i j (p-1) (by omega)

theorem Err_bound {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    0 ≤ Err p n ∧ Err p n ≤ 2*c p*J p n := by
  have hp1 : 1 ≤ p := by omega
  have ht := tau_pos hp1
  have hc := c_pos hp1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,Err,diff,B_zero,J_zero]
    let m := n / 2
    have hm : m < n := by dsimp [m]; omega
    obtain ⟨he,he'⟩ := ih m hm
    have low : 2*c p*B p m ≤ diff (A p) n ∧
        diff (A p) n ≤ 2*c p*B p m + c p * J p m := by
      rcases show n = 2*m ∨ n = 2*m + 1 by dsimp [m]; omega with hn|hn
      · rw [hn,diff_A_even hp1]
        constructor <;> linarith
      · rw [hn,diff_A_odd hp1]
        exact ⟨le_rfl,le_add_of_nonneg_right (mul_nonneg hc.le (J_nonneg hp m))⟩
    unfold Err
    constructor
    · have hh := mul_le_mul_of_nonneg_left
        ((B_double_ge hp m).trans (B_mono hp (by dsimp [m]; omega : 2*m ≤ n))) ht.le
      rw [mul_add, ←mul_assoc, c_double hp1, ←mul_assoc, c_single hp] at hh
      exact sub_nonneg.mpr (low.2.trans hh)
    · have hh := mul_le_mul_of_nonneg_left
        (B_double_le hp (by dsimp [m]; omega : n ≤ 2*m+1)) ht.le
      have hq : (p:ℝ) ≤ 2^(p-1) := by
        exact_mod_cast (show p ≤ 2^(p-1) by have := Nat.lt_two_pow_self (n:=p-1); omega)
      have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq ht.le) (J_nonneg hp n)
      rw [c_double hp1] at hl
      rw [mul_add, ←mul_assoc, c_double hp1, ←mul_assoc] at hh
      linarith [low.1]

theorem ddA_upper {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    diff (diff (A p)) n ≤ 3 * τ p * J p n := by
  have hp1 : 1 ≤ p := by omega
  let m := n / 2
  obtain ⟨he,he'⟩ := Err_bound hp m
  rcases show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega with hn|hn
  · by_cases hm : m = 0
    · simp [hn,hm,diff,J_zero]
    have hh := mul_le_mul_of_nonneg_left (J_double_ge hp m) (tau_pos hp1).le
    rw [←mul_assoc,c_single hp] at hh
    rw [hn,diff,show 2*m-1=2*(m-1)+1 by omega,diff_A_even hp1, diff_A_odd hp1]
    have hj : B p m - B p (m-1) = J p m := rfl
    linarith [congrArg (fun t => c p*t) hj]
  · rw [hn,diff,Nat.add_sub_cancel,diff_A_odd hp1,diff_A_even hp1]
    exact le_trans (by linarith : _ ≤ (0:ℝ))
      (mul_nonneg (mul_nonneg (by norm_num) (tau_pos hp1).le) (J_nonneg hp _))

end MaderWindow
end

noncomputable section
namespace MaderWindow

theorem A_graph (n : ℕ) (hn : 1 ≤ n) : A 1 n = ((n:ℝ)-1)/3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1,A_one]
    let m := n/2
    have hm : 1 ≤ m := by dsimp [m];omega
    have hh : h 1 m = (m:ℝ) := by simp [h]
    have hb : B 1 m = 1 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      simp [hj, B_succ (by decide : 1 ≤ 1), h]
    have ht : T 1 m = (m:ℝ)+((m:ℝ)-1)/3 := by
      rw [T,hh,ih m (by dsimp [m]; omega) hm]
    rcases show n=2*m ∨ n=2*m+1 by dsimp [m]; omega with he|he
    · rw [he,A_even (by decide : 1 ≤ 1),ht,hb]
      norm_num [c,τ]
      ring
    · rw [he,A_odd (by decide : 1 ≤ 1),ht,hb]
      norm_num [c,τ]
      ring

theorem dA_graph {n : ℕ} (hn : 2 ≤ n) : diff (A 1) n = 1/3 := by
  rw [diff,A_graph n (by omega),A_graph (n-1) (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem dA_nonneg {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : 0 ≤ diff (A p) n := by
  obtain he|he := eq_or_lt_of_le hp
  · subst p
    by_cases hn : 2 ≤ n
    · rw [dA_graph hn]
      norm_num
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> simp [diff,A_one,A_zero]
  let m := n/2
  have hlow := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (c_pos hp).le) (B_nonneg p m)
  rcases show n=2*m ∨ n=2*m+1 by dsimp [m];omega with hn|hn
  · rw [hn,diff_A_even hp]
    linarith [(Err_bound (show 2 ≤ p by omega) m).2]
  · rw [hn,diff_A_odd hp]
    exact hlow

theorem dA_pos {p n : ℕ} (hp : 1 ≤ p) (hn : 2*p ≤ n) : 0 < diff (A p) n := by
  obtain he|he := eq_or_lt_of_le hp
  · subst p
    rw [dA_graph (by omega : 2 ≤ n)]
    norm_num
  let m := n/2
  have hm : p ≤ m := by dsimp [m];omega
  have hlow := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (c_pos hp)) (B_pos hp hm)
  rcases show n=2*m ∨ n=2*m+1 by dsimp [m];omega with ht|ht
  · rw [ht,diff_A_even hp]
    linarith [(Err_bound (show 2 ≤ p by omega) m).2]
  · rw [ht,diff_A_odd hp]
    exact hlow

theorem A_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (A p) := by
  apply monotone_nat_of_le_succ
  exact fun n => sub_nonneg.mp (dA_nonneg hp (n+1))
theorem A_nonneg {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : 0 ≤ A p n := by
  simpa [A_zero] using A_mono hp (Nat.zero_le n)
theorem A_strict {p m n : ℕ} (hp : 1 ≤ p) (hm : m < n) (hn : 2*p ≤ n) : A p m < A p n :=
  lt_of_le_of_lt (A_mono hp (by omega : m ≤ n-1)) (sub_pos.mp (dA_pos hp hn))

theorem dA_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    diff (A p) n ≤ τ p * B p n := by
  obtain he|he := eq_or_lt_of_le hp
  · subst p
    by_cases hn : 2 ≤ n
    · rw [dA_graph hn]
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      norm_num [hj,B_succ (by decide : 1 ≤ 1),h,τ]
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> norm_num [B,diff,A_zero,A_one,h,τ]
  exact sub_nonneg.mp (Err_bound (show 2 ≤ p by omega) n).1

theorem dR_lower {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (1-τ p) * B p n ≤ diff (R p) n := by
  have he := dA_le hp n
  unfold R
  unfold B diff at *
  linarith
theorem R_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (R p) := by
  apply monotone_nat_of_le_succ
  intro n
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (tau_small hp).le) (B_nonneg p _)).trans
    (dR_lower hp (n+1)))
theorem R_nonneg {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : 0 ≤ R p n := by
  simpa [R,A_zero,h_zero (by omega : 0 < p)] using R_mono hp (Nat.zero_le n)
theorem R_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : R p n ≤ h p n :=
  sub_le_self _ (A_nonneg hp n)
theorem R_strict {p m n : ℕ} (hp : 1 ≤ p) (hm : m < n) (hn : p ≤ n) : R p m < R p n := by
  have hh := lt_of_lt_of_le
    (mul_pos (sub_pos.mpr (tau_small hp)) (B_pos hp hn)) (dR_lower hp n)
  exact lt_of_le_of_lt (R_mono hp (by omega : m ≤ n-1)) (sub_pos.mp hh)
theorem R_pos {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) : 0 < R p n :=
  lt_of_le_of_lt (R_nonneg hp 0) (R_strict hp (by omega : 0 < n) hn)
theorem R_pos_iff {p n : ℕ} (hp : 1 ≤ p) : 0 < R p n ↔ p ≤ n := by
  refine ⟨fun h => ?_, R_pos hp⟩
  by_contra! hn
  have := h.trans_le (R_le hp n)
  rw [h_zero hn] at this
  exact lt_irrefl _ this

theorem T_diff (p n : ℕ) : diff (T p) n = B p n + diff (A p) n := by
  unfold T B diff
  ring
theorem T_pos {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) : 0 < diff (T p) n := by
  rw [T_diff]
  exact add_pos_of_pos_of_nonneg (B_pos hp hn) (dA_nonneg hp n)

theorem h_ratio {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    ((n:ℝ)-p+1) * B p (n+1) = (p:ℝ)*h p n := by
  rw [B_succ hp,show (n:ℝ)-p+1=((n-(p-1):ℕ):ℝ) by
    rw [Nat.cast_sub (by omega),Nat.cast_sub hp]; push_cast; ring]
  unfold h
  have := Nat.choose_succ_right_eq n (p-1)
  rw [Nat.sub_add_cancel hp] at this
  rw [mul_comm, mul_comm (p:ℝ)]
  exact_mod_cast this.symm

theorem J_ratio {p n : ℕ} (hp : 2 ≤ p) (hn : p ≤ n) :
    ((n:ℝ)-p+1) * J p (n+1) = ((p:ℝ)-1)*B p n := by
  have h0 := h_ratio (by omega : 1 ≤ p-1) (by omega : p-1 ≤ n-1)
  rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at h0
  have eb : B p n=h (p-1) (n-1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using B_succ (by omega : 1 ≤ p) (n-1)
  have e : J p (n+1) = B (p-1) n := by
    rw [J,diff,Nat.add_sub_cancel,B_succ (by omega : 1 ≤ p), eb]
    rfl
  rw [e,eb]
  norm_num only [Nat.cast_one] at h0
  linarith

end MaderWindow
end

noncomputable section
namespace MaderWindow

def outer (p : ℕ) : ℝ := (1-τ p)*p
def inner (p : ℕ) : ℝ := (1+3*τ p)*((p:ℝ)-1)
theorem coeff_gap {p : ℕ} (hp : 2 ≤ p) : inner p < outer p := by
  have hs : 4*(p:ℝ)-3 < 2^(p+1)-1 := by
    induction p, hp using Nat.le_induction with
    | base => norm_num
    | succ p hp ih =>
      rw [pow_succ (2:ℝ) (p+1),Nat.cast_succ]
      have : (2:ℝ)^2 ≤ 2^(p+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have ht := mul_lt_mul_of_pos_right hs (tau_pos (show 1 ≤ p by omega))
  unfold inner outer
  linarith [tau_id p]
theorem inner_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ inner p :=
  mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) (tau_pos hp).le))
    (sub_nonneg.mpr (by exact_mod_cast hp))

theorem R_mul {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    outer p * R p n ≤ ((n:ℝ)-p+1) * (R p (n+1)-R p n) := by
  have hn' : (p:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_left (dR_lower hp (n+1))
    (by linarith : 0 ≤ (n:ℝ)-p+1)
  rw [diff,Nat.add_sub_cancel,mul_left_comm, h_ratio hp hn] at h1
  have hh : 0 ≤ outer p := mul_nonneg (sub_nonneg.mpr (tau_small hp).le) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (R_le hp n) hh).trans ?_
  unfold outer
  linarith

theorem T_mul {p n : ℕ} (hp : 2 ≤ p) (hn : p ≤ n) :
    ((n:ℝ)-p+1) * (diff (T p) (n+1)-diff (T p) n) ≤ inner p * B p n := by
  have hn' : (p:ℝ) ≤ n := by exact_mod_cast hn
  have ht := ddA_upper hp (n+1)
  rw [diff,Nat.add_sub_cancel] at ht
  have hh : diff (T p) (n+1) - diff (T p) n ≤ (1+3*τ p) * J p (n+1) := by
    rw [T_diff,T_diff]
    have hJ : J p (n+1) = B p (n+1) - B p n := rfl
    linarith
  refine (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ (n:ℝ)-p+1)).trans_eq ?_
  rw [mul_left_comm,J_ratio hp hn,inner]
  ring

theorem ratio_core {x y v w z d e : ℝ}
    (hx : 0 < x) (hv : 0 < v) (hz : 0 < z)
    (hvy : 0 < w) (hd : d < e)
    (hh : z * (y-x) ≤ d * x) (he : e * v ≤ z * (w-v)) :
    y / w < x / v := by
  apply (div_lt_div_iff₀ hvy hv).mpr
  have h1 := mul_le_mul_of_nonneg_right hh hv.le
  have h2 := mul_le_mul_of_nonneg_right he hx.le
  have h3 := mul_lt_mul_of_pos_right hd (mul_pos hx hv)
  apply lt_of_mul_lt_mul_left _ hz.le
  linarith only [h1,h2,h3]


theorem B_step {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    B p (n+1) / R p (n+1) < B p n / R p n := by
  have hr := R_pos hp hn
  have hr' := R_strict hp (by omega : n < n+1) (by omega : p ≤ n+1)
  obtain he|he := eq_or_lt_of_le hp
  · subst p
    have h1 : B 1 n = 1 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp [hj,B_succ (by decide : 1 ≤ 1),h]
    rw [B_succ (by decide : 1 ≤ 1),h1]
    simpa [h] using one_div_lt_one_div_of_lt hr hr'
  have hp2 : 2 ≤ p := by omega
  have hn' : (p:ℝ) ≤ n := by exact_mod_cast hn
  refine ratio_core (B_pos hp hn) hr (z:=(n:ℝ)-p+1) (by linarith) (hr.trans hr')
    (coeff_gap hp2) ?_ (R_mul hp hn)
  have hh := J_ratio hp2 hn
  have hJ : J p (n+1) = B p (n+1)-B p n := rfl
  rw [←hJ,hh,inner]
  have hp' : (0:ℝ) ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp)
  nlinarith [mul_nonneg (mul_nonneg (tau_pos hp).le hp') (B_nonneg p n)]

theorem T_step {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    diff (T p) (n+1) / R p (n+1) < diff (T p) n / R p n := by
  have hr := R_pos hp hn
  have hr' := R_strict hp (by omega : n < n+1) (by omega : p ≤ n+1)
  obtain he|he := eq_or_lt_of_le hp
  · subst p
    by_cases h1 : n = 1
    · subst n
      norm_num [diff,T,R,h,A_zero,A_one,A_graph]
    have be : B 1 n = 1 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp [hj,B_succ (by decide : 1 ≤ 1),h]
    rw [T_diff,T_diff,B_succ (by decide : 1 ≤ 1),be,
      dA_graph (by omega : 2 ≤ n+1),dA_graph (by omega : 2 ≤ n)]
    rw [show h (1-1) n = 1 by simp [h]]
    exact div_lt_div_of_pos_left (by norm_num) hr hr'
  have hp2 : 2 ≤ p := by omega
  have hn' : (p:ℝ) ≤ n := by exact_mod_cast hn
  refine ratio_core (T_pos hp hn) hr (z:=(n:ℝ)-p+1) (by linarith) (hr.trans hr')
    (coeff_gap hp2) ((T_mul hp2 hn).trans ?_) (R_mul hp hn)
  apply mul_le_mul_of_nonneg_left _ (inner_nonneg hp)
  rw [T_diff]
  exact le_add_of_nonneg_right (dA_nonneg hp n)

theorem jump {p n : ℕ} (hp : 1 ≤ p) (hn : p < n) :
    (diff (T p) (n+1) - 2*c p*B p n) / R p (n+1) <
    (diff (T p) n - 2*c p*B p n) / R p (n-1) := by
  have hn0 : p ≤ n-1 := by omega
  have hn1 : p ≤ n := by omega
  have hr := R_pos hp hn0
  have hr' := R_strict hp (by omega : n-1 < n+1) (by omega : p ≤ n+1)
  have hp' := tau_small hp
  have hxy : B p n / 2 ≤ diff (T p) n - 2*c p*B p n := by
    rw [T_diff,c]
    nlinarith [dA_nonneg hp n, mul_nonneg (sub_nonneg.mpr hp'.le) (B_nonneg p n)]
  have hx := lt_of_lt_of_le (half_pos (B_pos hp hn1)) hxy
  obtain he|he := eq_or_lt_of_le hp
  · subst p
    have be : B 1 n = 1 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp [hj,B_succ (by decide : 1 ≤ 1),h]
    have e : diff (T 1) (n+1) = diff (T 1) n := by
      rw [T_diff,T_diff,B_succ (by decide : 1 ≤ 1),be,dA_graph (by omega : 2 ≤ n+1),
        dA_graph (by omega : 2 ≤ n)]
      simp [h]
    rw [e]
    exact div_lt_div_of_pos_left hx hr hr'
  have hp2 : 2 ≤ p := by omega
  have hn' : (p:ℝ) ≤ n := by exact_mod_cast hn1
  refine ratio_core hx hr (z:=(n:ℝ)-p+1) (by linarith) (hr.trans hr')
    (mul_lt_mul_of_pos_left (coeff_gap hp2) (by norm_num : (0:ℝ) < 2)) ?_ ?_
  · have hv := mul_le_mul_of_nonneg_left hxy (inner_nonneg hp)
    linarith [T_mul hp2 hn1]
  · have hL := R_mul hp hn0
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega),Nat.cast_one] at hL
    have hm := R_mono hp (Nat.sub_le n 1)
    have ho : 0 ≤ outer p := mul_nonneg (sub_nonneg.mpr hp'.le) (Nat.cast_nonneg _)
    linarith [R_mul hp hn1,mul_le_mul_of_nonneg_left hm ho]

end MaderWindow
end

noncomputable section
namespace MaderWindow

theorem ordered_step {p u v : ℕ} (hp : 1 ≤ p) (hu : p ≤ u) (huv : u < v) :
    diff (T p) v / R p v < diff (T p) u / R p u := by
  induction v, huv using Nat.le_induction with
  | base => exact T_step hp hu
  | succ v hv ih => exact (T_step hp (by omega : p ≤ v)).trans ih

theorem expanded {p u v : ℕ} (hp : 1 ≤ p) (hu : p ≤ u) (huv : u < v) :
    (T p v - 2*A p (u+v+1)) / R p v < (2*A p (u+v) - T p u) / R p u := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases e : v = u+1
    · subst v
      rw [show u+(u+1)+1=2*(u+1) by omega,show u+(u+1)=2*u+1 by omega,
        A_even hp, A_odd hp]
      have hh := mul_lt_mul_of_pos_left (B_step hp hu)
        (mul_pos (by norm_num : (0:ℝ)<2) (c_pos hp))
      rw [show T p (u+1) - 2*(T p (u+1)/2-c p*B p (u+1))=2*c p*B p (u+1) by ring,
        show 2*(T p u/2+c p*B p u)-T p u=2*c p*B p u by ring]
      simpa only [mul_div_assoc] using hh
    by_cases e2 : v = u+2
    · subst v
      rw [show u+(u+2)+1=2*(u+1)+1 by omega,show u+(u+2)=2*(u+1) by omega,
        A_odd hp, A_even hp]
      have hh := jump hp (by omega : p < u+1)
      rw [diff, diff, Nat.add_sub_cancel,Nat.add_sub_cancel] at hh
      convert hh using 2 <;> ring
    have hv : p ≤ v-1 := by omega
    have h1 := ih (v-1) (by omega) (u:=u+1) (by omega) (by omega)
    rw [show u+1+(v-1) = u+v by omega] at h1
    have hr : 0 ≤ 2*A p (u+v)-T p (u+1) := by
      have hm := A_mono hp (by omega : 2*(u+1)+1 ≤ u+v)
      rw [A_odd hp] at hm
      linarith [mul_nonneg (c_pos hp).le (B_nonneg p (u+1))]
    have hu' := R_pos hp hu
    have hv' := R_pos hp hv
    have h2 : (T p (v-1)-2*A p (u+v+1))/R p v <
        (2*A p (u+v)-T p (u+1))/R p u := by
      by_cases hx : 0 ≤ T p (v-1)-2*A p (u+v+1)
      · exact lt_of_le_of_lt (div_le_div_of_nonneg_left hx hv' (R_mono hp (by omega)))
          (lt_of_lt_of_le h1 (div_le_div_of_nonneg_left hr hu' (R_mono hp (by omega))))
      exact lt_of_lt_of_le (div_neg_of_neg_of_pos (not_le.mp hx) (R_pos hp (by omega)))
        (div_nonneg hr hu'.le)
    have he := ordered_step hp (by omega : p ≤ u+1) (by omega : u+1 < v)
    rw [diff,diff,Nat.add_sub_cancel] at he
    have hg := div_le_div_of_nonneg_left (T_pos hp (by omega : p ≤ u+1)).le hu'
      (R_mono hp (by omega : u ≤ u+1))
    rw [diff,Nat.add_sub_cancel] at hg
    rw [div_lt_div_iff₀ (R_pos hp (by omega)) hu'] at h2 ⊢
    have hh := he.trans_le hg
    rw [div_lt_div_iff₀ (R_pos hp (by omega)) hu'] at hh
    linarith

def toll (p u v : ℕ) : ℝ := (A p (u+v)-A p u) / R p u

theorem pair_strict {p u v : ℕ} (hp : 1 ≤ p) (hu : p ≤ u) (huv : u < v) :
    1 < toll p u v + toll p v (u+1) ∧
    1 < toll p v u + toll p u (v+1) := by
  have hv : p ≤ v := by omega
  have hr := R_pos hp hu
  have hs := R_pos hp hv
  have hx := expanded hp hu huv
  rw [div_lt_div_iff₀ hs hr] at hx
  have ht (n : ℕ) : T p n = R p n + 2*A p n := by unfold T R; ring
  rw [ht,ht] at hx
  have hz := mul_nonneg (sub_nonneg.mpr
      (A_mono hp (by omega : u+v ≤ u+v+1)))
      (sub_nonneg.mpr (R_mono hp huv.le))
  unfold toll
  rw [show v+(u+1)=u+v+1 by omega,show v+u=u+v by omega,show u+(v+1)=u+v+1 by omega]
  constructor
  · rw [div_add_div _ _ hr.ne' hs.ne',lt_div_iff₀ (mul_pos hr hs)]
    linarith
  · rw [div_add_div _ _ hs.ne' hr.ne',lt_div_iff₀ (mul_pos hs hr)]
    linarith

theorem pair {p u v : ℕ} (hp : 1 ≤ p) (hu : p ≤ u) (hv : p ≤ v) :
    1 ≤ toll p u v + toll p v (u+1) ∧
      (toll p u v+toll p v (u+1)=1 → u=v) := by
  rcases lt_trichotomy u v with hl|hl|hl
  · have hs := (pair_strict hp hu hl).1
    exact ⟨hs.le,fun he => False.elim (hs.ne' he)⟩
  · subst v
    have he : toll p u u + toll p u (u+1) = 1 := by
      rw [toll,toll,show u+u=2*u by omega, show u+(u+1)=2*u+1 by omega,
        A_even hp,A_odd hp,←add_div,div_eq_iff (R_pos hp hu).ne']
      unfold T R
      ring
    exact ⟨he.ge, fun _ => rfl⟩
  · have hs := (pair_strict hp hv hl).2
    exact ⟨hs.le,fun he => False.elim (hs.ne' he)⟩

end MaderWindow
end

noncomputable section
namespace MaderWindow

def D (p a b : ℕ) : ℝ := g (p+1) (a+b) - g (p+1) a - g (p+1) b
def L (p a x : ℕ) : ℝ := psi (p+1) a - psi (p+1) x

theorem g_succ (p n : ℕ) : g (p+1) (n+1) = g (p+1) n + A p n := by
  simp [g,Finset.sum_range_succ]
theorem psi_succ (p n : ℕ) : psi (p+1) (n+1) = psi (p+1) n + R p n := by
  rw [psi,psi,g_succ,h_succ (by omega : 1 ≤ p+1), Nat.add_sub_cancel, R]
  ring
theorem L_succ (p n x : ℕ) : L p (n+1) x = L p n x + R p n := by
  unfold L
  rw [psi_succ]
  ring
theorem psi_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (psi (p+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [psi_succ]
  exact le_add_of_nonneg_right (R_nonneg hp n)
theorem psi_strict {p m n : ℕ} (hp : 1 ≤ p) (hm : m < n) (hn : p < n) :
    psi (p+1) m < psi (p+1) n := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact lt_of_le_of_lt (psi_mono hp (by omega : m ≤ v))
    (by rw [psi_succ]; exact lt_add_of_pos_right _ (R_pos hp (by omega)))
theorem L_nonneg {p a x : ℕ} (hp : 1 ≤ p) (hx : x ≤ a) : 0 ≤ L p a x :=
  sub_nonneg.mpr (psi_mono hp hx)
theorem L_pos_last {p a x : ℕ} (hp : 1 ≤ p) (hx : x ≤ a) (hL : 0 < L p a x) :
    x < a ∧ p < a := by
  constructor
  · exact lt_of_le_of_ne hx (fun h => by simp [L,h] at hL)
  by_contra! h
  have hz : psi (p+1) a = 0 := by
    have hg : 0 ≤ g (p+1) a := by
      apply Finset.sum_nonneg
      intro i _
      exact A_nonneg hp i
    have h0 : psi (p+1) 0 = 0 := by simp [psi,h_zero (by omega : 0<p+1),g]
    have h1 := psi_mono hp (Nat.zero_le a)
    rw [h0] at h1
    unfold psi at h1 ⊢
    rw [h_zero (by omega : a < p+1)] at h1 ⊢
    linarith
  have h0 : psi (p+1) 0 = 0 := by simp [psi,h_zero (by omega : 0<p+1),g]
  unfold L at hL
  linarith [psi_mono hp (Nat.zero_le x)]
theorem D_symm (p a b : ℕ) : D p a b = D p b a := by
  unfold D
  rw [Nat.add_comm a b]
  ring
theorem D_succ (p a b : ℕ) :
    D p (a+1) b = D p a b + (A p (a+b)-A p a) := by
  unfold D
  rw [show a+1+b=a+b+1 by omega,g_succ,g_succ]
  ring
theorem D_step {p a : ℕ} (hp : 1 ≤ p) (ha : p ≤ a) (b : ℕ) :
    D p (a+1) b = D p a b + toll p a b * R p a := by
  rw [D_succ,toll, div_mul_cancel₀ _ (R_pos hp ha).ne']
theorem D_mono {p : ℕ} (hp : 1 ≤ p) (b : ℕ) : Monotone (fun a => D p a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [D_succ]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (A_mono hp (by omega)))
theorem D_nonneg_gap {p x a y b : ℕ} (hp : 1 ≤ p) (hx : x ≤ a) (hy : y ≤ b) :
    D p x y ≤ D p a b := by
  apply (D_mono hp y hx).trans
  dsimp
  rw [D_symm p a y, D_symm p a b]
  exact D_mono hp a hy
theorem toll_mono {p u : ℕ} (hp : 1 ≤ p) (hu : p ≤ u) : Monotone (toll p u) := by
  intro i j hij
  unfold toll
  exact div_le_div_of_nonneg_right (sub_le_sub_right (A_mono hp (by omega)) _) (R_pos hp hu).le
theorem toll_nonneg {p : ℕ} (hp : 1 ≤ p) (u v : ℕ) : 0 ≤ toll p u v :=
  div_nonneg (sub_nonneg.mpr (A_mono hp (by omega))) (R_nonneg hp u)

theorem sync {p : ℕ} (hp : 1 ≤ p) (s a b x y : ℕ) (hs : a+b=s)
    (hx : x ≤ a) (hy : y ≤ b) (hw : L p b y ≤ L p a x)
    (z : ℝ) (hz : ∀ u, x ≤ u → u < a → p ≤ u → z ≤ toll p u b) :
    L p b y + z * (L p a x - L p b y) ≤ D p a b - D p x y ∧
    (L p b y < L p a x → z < toll p (a-1) b →
      L p b y + z * (L p a x - L p b y) < D p a b - D p x y) := by
  induction s using Nat.strong_induction_on generalizing a b x y z with
  | h s ih =>
    by_cases hL : L p a x ≤ 0
    · constructor
      · have h0 := L_nonneg hp hy
        rw [show L p a x-L p b y=0 by linarith,mul_zero]
        linarith [D_nonneg_gap hp hx hy]
      · intro h
        linarith [L_nonneg hp hy]
    obtain ⟨ha,hpa⟩ := L_pos_last hp hx (not_le.mp hL)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    have hpa' : p ≤ a := by omega
    have hxa : x ≤ a := by omega
    have hz' := hz a hxa (by omega) hpa'
    have e : L p (a+1) x = L p a x + R p a := L_succ _ _ _
    rw [D_step hp hpa',show a.succ-1=a by omega]
    by_cases ht : L p b y ≤ L p a x
    · have prev := (ih (a+b) (by omega) a b x y rfl hxa hy ht z
        (fun u hu hu' hp' => hz u hu (by omega) hp')).1
      have hr := R_pos hp hpa'
      constructor
      · linarith [mul_le_mul_of_nonneg_right hz' hr.le,congrArg (fun t => z*t) e]
      · intro _ hz''
        linarith [mul_lt_mul_of_pos_right hz'' hr,congrArg (fun t => z*t) e]
    · have hbc : ∀ u, y ≤ u → u < b → p ≤ u → 1-toll p a b ≤ toll p u a := by
        intro u _ hub hpu
        linarith [(pair hp hpu hpa').1, toll_mono hp hpa' (by omega : u+1 ≤ b)]
      have prev := (ih (b+a) (by omega) b a y x rfl hy hxa (not_le.mp ht).le
        (1-toll p a b) hbc).1
      rw [D_symm p b a,D_symm p y x] at prev
      constructor
      · linarith [mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hw),
          congrArg (fun t => toll p a b * t) e]
      · intro hw' hz''
        linarith [mul_lt_mul_of_pos_right hz'' (sub_pos.mpr hw'),
          congrArg (fun t => toll p a b * t) e]

end MaderWindow
end

noncomputable section
namespace MaderWindow

theorem basic_sync {p : ℕ} (hp : 1 ≤ p) {a b x y : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    min (L p a x) (L p b y) ≤ D p a b - D p x y := by
  rcases le_total (L p b y) (L p a x) with hw | hw
  · rw [min_eq_right hw]
    simpa using (sync hp _ _ _ _ _ rfl hx hy hw 0 (fun u _ _ _ => toll_nonneg hp u b)).1
  rw [min_eq_left hw,D_symm p a b,D_symm p x y]
  simpa using (sync hp _ _ _ _ _ rfl hy hx hw 0 (fun u _ _ _ => toll_nonneg hp u a)).1

theorem sync_strict {p : ℕ} (hp : 1 ≤ p) {a b x y : ℕ} (hx : x ≤ a) (hy : y ≤ b)
    (hb : 0 < b) (ht : 2*p+2 ≤ a+b) (hw : L p b y < L p a x) :
    L p b y < D p a b - D p x y := by
  have h1 := (L_nonneg hp hy).trans_lt hw
  have h2 := (L_pos_last hp hx h1).2
  have hz : 0 < toll p (a-1) b :=
    div_pos (sub_pos.mpr (A_strict hp (by omega) (by omega))) (R_pos hp (by omega))
  simpa using (sync hp _ _ _ _ _ rfl hx hy hw.le 0
    (fun u _ _ _ => toll_nonneg hp u b)).2 hw hz

theorem sync_equal {p k : ℕ} (hp : 1 ≤ p) (hk : p+1 ≤ k)
    {a b x y : ℕ} (hx : x ≤ a) (hy : y ≤ b)
    (ht : a+b=2*k) (hq : x+y ≤ k)
    (he : min (L p a x) (L p b y) = D p a b-D p x y) :
    a=k ∧ b=k ∧ psi (p+1) x=psi (p+1) y ∨ a=0 ∨ b=0 := by
  by_cases h0 : a=0 ∨ b=0
  · exact Or.inr h0
  left
  have ea : L p a x = L p b y := by
    rcases lt_trichotomy (L p b y) (L p a x) with hl|hl|hl
    · rw [min_eq_right hl.le] at he
      exact False.elim ((sync_strict hp hx hy (by omega) (by omega) hl).ne he)
    · exact hl.symm
    rw [min_eq_left hl.le,D_symm p a b,D_symm p x y] at he
    exact False.elim ((sync_strict hp hy hx (by omega) (by omega) hl).ne he)
  have la : 0 < L p a x := by
    by_cases haa : k ≤ a ∧ x < a
    · exact sub_pos.mpr (psi_strict hp haa.2 (by omega))
    rw [ea]
    exact sub_pos.mpr (psi_strict hp (by omega : y < b) (by omega))
  have lb : 0 < L p b y := by linarith
  obtain ⟨hxa,hpa⟩ := L_pos_last hp hx la
  obtain ⟨hyb,hpb⟩ := L_pos_last hp hy lb
  suffices a=b by
    subst b
    unfold L at ea
    exact ⟨by omega, by omega, by linarith⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hpa' : p ≤ a := by omega
  have hpb' : p ≤ b := by omega
  have hw : L p a x < L p (b+1) y := by
    rw [←ea,L_succ p a x]
    exact lt_add_of_pos_right _ (R_pos hp hpa')
  have hbc : ∀ u, y ≤ u → u < b+1 → p ≤ u → 1-toll p a (b+1) ≤ toll p u a := by
    intro u _ hub hpu
    linarith [(pair hp hpu hpa').1, toll_mono hp hpa' (by omega : u+1 ≤ b+1)]
  by_contra hne
  have hb' : 1-toll p a (b+1) < toll p ((b+1)-1) a := by
    rw [Nat.add_sub_cancel]
    have hpair := pair hp hpb' hpa'
    have heq : toll p b a + toll p a (b+1) ≠ 1 := fun hi =>
      hne (congrArg Nat.succ (hpair.2 hi).symm)
    linarith [lt_of_le_of_ne hpair.1 heq.symm]
  have hm := (sync hp _ (b+1) a y x rfl hy (by omega) hw.le _ hbc).2 hw hb'
  rw [D_symm p (b+1) a,D_symm p y x] at hm
  rw [min_eq_right ea.ge,D_step hp hpa'] at he
  have ex : L p (b+1) y = L p a x + R p a := ea.symm.trans (L_succ _ _ _)
  linarith [congrArg (fun t => toll p a (b+1)*t) ex]

theorem shift_psi {p : ℕ} (hp : 1 ≤ p) {x y : ℕ} (hxy : x ≤ y) (z : ℕ) :
    psi (p+1) (x+z)-psi (p+1) x ≤ psi (p+1) (y+z)-psi (p+1) y := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc y z,psi_succ,psi_succ p (y+z)]
    linarith [R_mono hp (by omega : x+z ≤ y+z)]
theorem shift_strict {p : ℕ} (hp : 1 ≤ p) {x y z : ℕ}
    (hxy : x < y) (hz : 0 < z) (hm : p < y+z) :
    psi (p+1) (x+z)-psi (p+1) x < psi (p+1) (y+z)-psi (p+1) y := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  rw [Nat.add_succ x z, Nat.add_succ y z,psi_succ p (x+z),psi_succ p (y+z)]
  linarith [shift_psi hp hxy.le z,
    R_strict hp (by omega : x+z < y+z) (by omega : p ≤ y+z)]

end MaderWindow
end

noncomputable section
namespace MaderWindow

theorem psi_one {p : ℕ} (hp : 1 ≤ p) : psi (p+1) 1 = 0 := by
  simp [psi,g,h_zero (show 1<p+1 by omega),A_zero]
theorem psi_nonneg {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : 0 ≤ psi (p+1) n := by
  simpa [show psi (p+1) 0 = 0 by simp [psi,h_zero (by omega : 0<p+1),g]]
    using psi_mono hp (Nat.zero_le n)

theorem g_double {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    g (p+1) (2*n) = h (p+1) n + g (p+1) n := by
  induction n with
  | zero => simp [g,h_zero (by omega : 0<p+1)]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,g_succ,g_succ,g_succ,ih,
      h_succ (by omega : 1 ≤ p+1),Nat.add_sub_cancel,A_even hp,A_odd hp,T]
    ring
theorem psi_double {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    psi (p+1) (2*k) - psi (p+1) k = h (p+1) (2*k) - 2 * h (p+1) k := by
  unfold psi
  rw [g_double hp]
  ring

theorem g_lower {p x y : ℕ} (hp : 1 ≤ p) (hx : x ≤ y) :
    ((y:ℝ)-x)*A p x ≤ g (p+1) y - g (p+1) x := by
  induction y, hx using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [g_succ,Nat.cast_succ]
    linarith [A_mono hp hy]

theorem g_upper {p x y z : ℕ} (hp : 1 ≤ p) (hx : x ≤ y) (hy : y ≤ z+1) :
    g (p+1) y - g (p+1) x ≤ ((y:ℝ)-x)*A p z := by
  induction y, hx using Nat.le_induction with
  | base => simp
  | succ y hy' ih =>
    rw [g_succ,Nat.cast_succ]
    linarith [A_mono hp (by omega : y ≤ z),ih (by omega)]

theorem psi_interior {p k t : ℕ} (hp : 1 ≤ p) (hk : p+1 ≤ k) (ht : k<t) (ht' : t<2*k) :
    (k:ℝ) * (psi (p+1) t - psi (p+1) k) >
      (k:ℝ) * h (p+1) t - (t:ℝ) * h (p+1) k := by
  have hu := g_upper hp ht.le (by omega : t ≤ t-1+1)
  have hl : ((2:ℝ)*k-t)*A p (t-1) < g (p+1) (2*k) - g (p+1) t := by
    have hh := A_strict hp (by omega : t-1 < 2*k-1) (by omega : 2*p ≤ 2*k-1)
    have hg := g_lower hp (by omega : t ≤ 2*k-1)
    have hw : (0:ℝ) ≤ ((2*k-1:ℕ):ℝ)-t := sub_nonneg.mpr (by exact_mod_cast (show t≤2*k-1 by omega))
    have hz := mul_le_mul_of_nonneg_left (A_mono hp (Nat.sub_le t 1)) hw
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)] at hg hz
    push_cast at hg hz
    have hs := g_succ p (2*k-1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith
  rw [g_double hp] at hl
  have he := mul_lt_mul_of_pos_left hl
    (sub_pos.mpr (show (k:ℝ) < t by exact_mod_cast ht))
  have hi := mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (show (t:ℝ) ≤ 2*k by exact_mod_cast ht'.le))
  unfold psi
  linarith only [he,hi]

end MaderWindow
end

noncomputable section
namespace MaderWindow

def crossValue (p a b x y : ℕ) : ℝ := h (p+1) (a+b) - h (p+1) a - h (p+1) b -
    h (p+1) (x+y) + h (p+1) x + h (p+1) y

theorem energy (p a b x y : ℕ) :
    psi (p+1) (a+b) - psi (p+1) (x+y) - crossValue p a b x y -
      max (L p a x) (L p b y) =
      min (L p a x) (L p b y) - (D p a b-D p x y) := by
  have hh := min_add_max (L p a x) (L p b y)
  have h1 : psi (p+1) (a+b) - psi (p+1) (x+y) - crossValue p a b x y =
      L p a x + L p b y - (D p a b-D p x y) := by
    unfold L psi D crossValue
    ring
  linarith

theorem potential (r : ℕ) (hr : 2 ≤ r) : Potential r (psi r) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hp : 1 ≤ p := by omega
  refine ⟨psi_one hp,psi_nonneg hp,fun k _ => psi_double hp k,
    fun k t hk ht ht' => psi_interior hp hk ht ht',?_⟩
  intro a b x y z ha hb hx hy
  change psi (p+1) (a+b)-psi (p+1) (x+y+z) ≤ crossValue p a b x y +
      max (L p a (x+z)) (L p b (y+z)) ∧ _
  have h0 := basic_sync hp hx hy
  have he := energy p a b x y
  let shift := psi (p+1) (x+y+z)-psi (p+1) (x+y)
  have hl : L p a x - shift ≤ L p a (x+z) := by
    unfold L shift
    linarith [shift_psi hp (show x ≤ x+y by omega) z]
  have hq : L p b y - shift ≤ L p b (y+z) := by
    unfold L shift
    linarith [shift_psi hp (show y ≤ x+y by omega) z]
  have hm : max (L p a x) (L p b y) - shift ≤ max (L p a (x+z)) (L p b (y+z)) := by
    rcases le_total (L p a x) (L p b y) with hle | hle
    · rw [max_eq_right hle]
      exact hq.trans (le_max_right _ _)
    rw [max_eq_left hle]
    exact hl.trans (le_max_left _ _)
  constructor
  · unfold shift at hm
    linarith
  intro k hk ht hu heq
  change psi (p+1) (a+b)-psi (p+1) (x+y+z) = crossValue p a b x y +
      max (L p a (x+z)) (L p b (y+z)) at heq
  have hh : min (L p a x) (L p b y) = D p a b - D p x y := by
    unfold shift at hm
    linarith
  rcases sync_equal hp hk hx hy ht (by omega) hh with ⟨ha',hb',hl'⟩ | he0 | he0
  · refine ⟨ha',hb',?_⟩
    by_cases hz : z = 0
    · right
      refine ⟨hz,?_⟩
      change (x < p+1 ∧ y < p+1) ∨ x=y
      rcases lt_trichotomy x y with hxy|hxy|hxy
      · by_cases hv : p < y
        · exact False.elim ((psi_strict hp hxy hv).ne hl')
        left
        omega
      · exact Or.inr hxy
      by_cases hv : p < x
      · exact False.elim ((psi_strict hp hxy hv).ne hl'.symm)
      left
      omega
    left
    have hlr : L p a x = L p b y := by
      rw [L,L,ha',hb',hl']
    have eq : max (L p a (x+z)) (L p b (y+z)) = L p a x - shift := by
      rw [max_eq_left hlr.ge] at he
      unfold shift
      linarith
    have e1 := le_max_left (L p a (x+z)) (L p b (y+z))
    have e2 := le_max_right (L p a (x+z)) (L p b (y+z))
    rw [eq] at e1 e2
    rw [hlr] at e2
    unfold L shift at e1 e2
    have h1 : x = 0 := by
      by_contra h1
      linarith [shift_strict hp (by omega : y < x+y) (by omega : 0<z) (by omega : p<x+y+z)]
    have h2 : y = 0 := by
      by_contra h2
      linarith [shift_strict hp (by omega : x < x+y) (by omega : 0<z) (by omega : p<x+y+z)]
    omega
  · omega
  · omega

end MaderWindow
end
end

-- ConnectedBase
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U J : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}

def Sparse (k : ℕ) (W : Finset (Fin n)) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ V ⊆ W, ∀ F ⊆ E, (∀ e ∈ F, e ⊆ V) → ¬ KappaGe V F (k+1)

theorem Sparse.mono (h : Sparse k W E) (sub : V ⊆ W) : Sparse k V E :=
  fun Y hY => h Y (hY.trans sub)

theorem sparse_of_not (hne : ¬ KbarGt E k) : Sparse k W E :=
  fun V _ F sub hF high => hne ⟨V,F,sub,hF,high⟩

lemma survives (hv : KappaGe V F (k+1)) (X : Finset (Fin n)) (hx : X ⊆ V)
    (hk : X.card ≤ k) : Conn (V \ X) (F.filter (fun e => e ⊆ V \ X)) := by
  by_contra hn
  exact (Nat.not_succ_le_self k) ((hv.1 X ⟨hx,hn⟩).trans hk)

lemma kappa_size (hv : KappaGe V F (k+1)) : k+2 ≤ V.card := by
  by_contra! small
  have hm := hv.2 (fun X hx => by
    have hs := hv.1 X hx
    have he := card_sdiff_add_card_eq_card hx.1
    apply hx.2
    intro u hu v hw
    have h := card_le_one.mp (show (V \ X).card ≤ 1 by omega) u hu v hw
    subst v
    exact .refl)
  omega

lemma edge_size (hv : KappaGe V F (k+1)) (uniform : ∀ e ∈ F, e.card = r) :
    k+r ≤ V.card := by
  have hs := kappa_size hv
  obtain ⟨X,_,hx,sz⟩ := exists_subsuperset_card_eq (empty_subset V)
    (show (∅ : Finset (Fin n)).card ≤ k by simp) (by omega)
  have hm := card_sdiff_add_card_eq_card hx
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (V \ X).card by omega)
  rcases (survives hv X hx sz.le a ha b hb).cases_head with eq | ⟨c,⟨e,he,_,_⟩,_⟩
  · exact False.elim (ne eq)
  obtain ⟨ef,ev⟩ := mem_filter.mp he
  have ec := card_le_card ev
  rw [uniform e ef] at ec
  omega

lemma with_center (hr : 2 ≤ r) (hV : r ≤ V.card) (a : Fin n) (ha : a ∈ V)
    (full : ∀ e ⊆ V, e.card = r → a ∈ e → e ∈ F) : Conn V F := by
  have get (u : Fin n) (hu : u ∈ V) : ∃ e ∈ F, u ∈ e ∧ a ∈ e := by
    have sub : ({u,a} : Finset (Fin n)) ⊆ V :=
      insert_subset hu (singleton_subset_iff.mpr ha)
    have card : ({u,a} : Finset (Fin n)).card ≤ r :=
      (card_insert_le _ _).trans (by simpa using hr)
    obtain ⟨e,he,ev,eq⟩ := exists_subsuperset_card_eq sub card hV
    exact ⟨e,full e ev eq (he (by simp)),he (by simp),he (by simp)⟩
  intro u hu v hv
  obtain ⟨e,he,hue,hae⟩ := get u hu
  obtain ⟨f,hf,hvf,haf⟩ := get v hv
  exact Relation.ReflTransGen.tail (b:=a) (.single ⟨e,he,hue,hae⟩) ⟨f,hf,haf,hvf⟩

lemma sparse_test (bad : Sparse k W E) (sub : V ⊆ W) (large : k+2 ≤ V.card)
    (all : ∀ X ⊆ V, X.card ≤ k → Conn (V \ X) (E.filter (fun e => e ⊆ V \ X))) :
    False := by
  let F := E.filter (fun e => e ⊆ V)
  apply bad V sub F (filter_subset _ _) (fun _ he => (mem_filter.mp he).2)
  refine ⟨fun X hc => ?_,fun _ => large⟩
  by_contra! short
  apply hc.2
  have eq : F.filter (fun e => e ⊆ V \ X) = E.filter (fun e => e ⊆ V \ X) := by
    ext e
    simp only [F, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans sdiff_subset⟩,h.2⟩⟩
  rw [eq]
  exact all X hc.1 (by omega)

lemma no_clique (hr : 2 ≤ r) (bad : Sparse k W E) (sub : V ⊆ W)
    (large : k+r ≤ V.card) (full : ∀ e ⊆ V, e.card = r → e ∈ E) : False := by
  apply sparse_test bad sub (by omega)
  intro X hx hs
  have hm := card_sdiff_add_card_eq_card hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (V \ X).card by omega)
  exact with_center hr (by omega) a ha fun e he size _ =>
    mem_filter.mpr ⟨full e (he.trans sdiff_subset) size,he⟩

end MaderWindow
end
end

-- ConnectedLift
section
/-! Deleting a universal block lowers the forbidden connectivity.
We keep the ambient vertices fixed, so this also works for induced parts. -/
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r b : ℕ} {W V U J : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}

lemma conn_extend (h : Conn V F) (sub : F ⊆ E) : Conn V E := by
  intro u hu v hv
  have path := h u hu v hv
  clear hv
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,ha,hb⟩ := step
    exact .tail ih ⟨e,sub he,ha,hb⟩

lemma sparse_drop (hr : 2 ≤ r) (bad : Sparse (k+b) W E)
    (uniform : ∀ e ∈ E, e.card = r)
    (sub : U ∪ J ⊆ W) (dis : Disjoint U J) (hJ : J.card = b)
    (full : ∀ e ⊆ U ∪ J, e.card = r → (∃ a ∈ J, a ∈ e) → e ∈ E) :
    Sparse k U E := by
  intro V hV F hF hF' hc
  have hs := edge_size hc (fun e he => uniform e (hF he))
  have dj : Disjoint V J := dis.mono_left hV
  have hv : V ∪ J ⊆ U ∪ J := union_subset_union hV (Subset.refl J)
  have size : k+b+r ≤ (V ∪ J).card := by
    rw [card_union_of_disjoint dj,hJ]
    omega
  apply sparse_test bad (hv.trans sub) (by omega)
  intro X hx hX
  by_cases q : J ⊆ X
  · let Y := X \ J
    have ys : Y ⊆ V := by
      intro a ha
      exact (mem_union.mp (hx (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2
    have yz : Y.card ≤ k := by
      change (X \ J).card ≤ k
      have hm := card_sdiff_add_card_eq_card q
      omega
    have eq : (V ∪ J) \ X = V \ Y := by
      ext a
      have hj : a ∈ J → a ∈ X := fun ha => q ha
      have hn : a ∈ V → a ∉ J := fun ha => disjoint_left.mp dj ha
      simp only [mem_sdiff,mem_union,Y]
      tauto
    rw [eq]
    apply conn_extend (survives hc Y ys yz)
    intro e he
    exact mem_filter.mpr ⟨hF (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  · obtain ⟨a,ha,hn⟩ := not_subset.mp q
    have hm := card_sdiff_add_card_eq_card hx
    have av : a ∈ (V ∪ J) \ X := mem_sdiff.mpr ⟨mem_union.mpr (Or.inr ha),hn⟩
    apply with_center hr (by omega) a av
    intro e he heq hae
    exact mem_filter.mpr ⟨full e ((he.trans sdiff_subset).trans hv) heq ⟨a,ha,hae⟩, he⟩

end MaderWindow
end
end

-- AbsentCount
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}

def absent (r : ℕ) (E : Finset (Finset (Fin n))) (W U : Finset (Fin n)) :=
  (W.powersetCard r \ E) \ U.powersetCard r

lemma mem_absent : e ∈ absent r E W U ↔ e ⊆ W ∧ e.card = r ∧ ¬ e ⊆ U ∧ e ∉ E := by
  simp only [absent,mem_sdiff,mem_powersetCard]
  tauto

lemma absent_mono (sub : V ⊆ W) : absent r E V U ⊆ absent r E W U := by
  intro e he
  obtain ⟨ev,c,u,m⟩ := mem_absent.mp he
  exact mem_absent.mpr ⟨ev.trans sub,c,u,m⟩

lemma absent_trim : absent r E W (U ∩ W) = absent r E W U := by
  ext e
  simp only [mem_absent, subset_inter_iff]
  tauto

def cross (r : ℕ) (A B : Finset (Fin n)) :=
  (A ∪ B).powersetCard r \ (A.powersetCard r ∪ B.powersetCard r)

lemma mem_cross :
    e ∈ cross r A B ↔ e ⊆ A ∪ B ∧ e.card = r ∧ ¬ e ⊆ A ∧ ¬ e ⊆ B := by
  simp only [cross,mem_sdiff,mem_powersetCard,mem_union]
  tauto

lemma cross_inside : cross r (U ∩ A) (U ∩ B) = cross r A B ∩ U.powersetCard r := by
  ext e
  simp only [mem_inter,mem_cross,mem_powersetCard,← inter_union_distrib_left,subset_inter_iff]
  tauto

lemma cross_card (hr : 0 < r) (d : Disjoint A B) :
    ((cross r A B).card : ℝ) = ((A.card+B.card).choose r : ℝ) - A.card.choose r - B.card.choose r := by
  have hd : Disjoint (A.powersetCard r) (B.powersetCard r) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp he
    have hb := (mem_powersetCard.mp hf).1
    obtain ⟨a,hu⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp d (ha hu) (hb hu)
  have hs : A.powersetCard r ∪ B.powersetCard r ⊆ (A ∪ B).powersetCard r :=
    union_subset (powersetCard_mono subset_union_left) (powersetCard_mono subset_union_right)
  have hm := card_sdiff_add_card_eq_card hs
  change (cross r A B).card + (A.powersetCard r ∪ B.powersetCard r).card = _ at hm
  rw [card_union_of_disjoint hd,card_powersetCard,card_powersetCard,card_powersetCard,
    card_union_of_disjoint d] at hm
  have realEq := congrArg (fun x : ℕ => (x:ℝ)) hm
  push_cast at realEq
  linarith only [realEq]

def forced (r : ℕ) (A B U : Finset (Fin n)) := cross r A B \ U.powersetCard r

lemma mem_forced : e ∈ forced r A B U ↔
    e ⊆ A ∪ B ∧ e.card = r ∧ ¬ e ⊆ A ∧ ¬ e ⊆ B ∧ ¬ e ⊆ U := by
  simp only [forced,mem_sdiff,mem_cross,mem_powersetCard]
  tauto

lemma forced_card (hr : 0 < r) (d : Disjoint A B) :
    ((forced r A B U).card : ℝ) =
      ((A.card+B.card).choose r : ℝ) - A.card.choose r - B.card.choose r -
      ((U ∩ A).card + (U ∩ B).card).choose r + (U ∩ A).card.choose r + (U ∩ B).card.choose r := by
  have hm := card_sdiff_add_card_inter (cross r A B) (U.powersetCard r)
  rw [← cross_inside] at hm
  change (forced r A B U).card + (cross r (U ∩ A) (U ∩ B)).card = _ at hm
  have realEq := congrArg (fun x : ℕ => (x:ℝ)) hm
  push_cast at realEq
  rw [cross_card hr d, cross_card hr (d.mono inter_subset_right inter_subset_right)] at realEq
  linarith only [realEq]

end MaderWindow
end
end

-- Separator
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}

structure Frame (k : ℕ) (W S A B : Finset (Fin n)) (E : Finset (Finset (Fin n))) :
    Prop where
  cover : W = S ∪ (A ∪ B)
  outside : Disjoint S (A ∪ B)
  apart : Disjoint A B
  size : S.card = k
  left : 0 < A.card
  right : 0 < B.card
  edges : ∀ e ∈ E, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B

namespace Frame

variable (f : Frame k W S A B E)

include f

lemma swap : Frame k W S B A E := by
  refine ⟨?_,?_,f.apart.symm,f.size,f.right,f.left,?_⟩
  · rw [union_comm B A,f.cover]
  · rw [union_comm B A]; exact f.outside
  · rw [union_comm B A]
    exact fun e he h => (f.edges e he h).symm

lemma dis : Disjoint S A := f.outside.mono_right subset_union_left

lemma child_sub : S ∪ A ⊆ W := by
  rw [f.cover]
  exact union_subset_union (Subset.refl S) subset_union_left

lemma child_size : (S ∪ A).card = k+A.card := by
  rw [card_union_of_disjoint f.dis,f.size]

lemma add : W.card = k + (A.card+B.card) := by
  rw [f.cover,card_union_of_disjoint f.outside,card_union_of_disjoint f.apart,f.size]

lemma root_left (U : Finset (Fin n)) :
    (U ∩ (S ∪ A)).card = (U ∩ A).card + (U ∩ S).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (f.dis.mono inter_subset_right inter_subset_right),add_comm]

lemma root_total (U : Finset (Fin n)) :
    (U ∩ W).card = (U ∩ A).card+(U ∩ B).card+(U ∩ S).card := by
  rw [f.cover,inter_union_distrib_left,card_union_of_disjoint
    (f.outside.mono inter_subset_right inter_subset_right),
    inter_union_distrib_left,card_union_of_disjoint
    (f.apart.mono inter_subset_right inter_subset_right),add_comm]

lemma sub_forced : forced r A B U ⊆ absent r E W U := by
  intro e he
  obtain ⟨he,c,a,b,u⟩ := mem_forced.mp he
  refine mem_absent.mpr ⟨?_,c,u,fun h => (f.edges e h he).elim a b⟩
  rw [f.cover]
  exact he.trans subset_union_right

lemma child_residual : absent r E (S ∪ A) U ⊆ absent r E W U \ forced r A B U := by
  intro e he
  refine mem_sdiff.mpr ⟨absent_mono f.child_sub he,fun g => ?_⟩
  obtain ⟨hl,_,ha,_,_⟩ := mem_forced.mp g
  apply ha
  intro a h
  exact (mem_union.mp ((mem_absent.mp he).1 h)).resolve_left
    (disjoint_left.mp f.outside.symm (hl h))

lemma residual_card :
    ((absent r E W U \ forced r A B U).card : ℝ) =
      ((absent r E W U).card : ℝ) - (forced r A B U).card := by
  apply eq_sub_of_add_eq
  exact_mod_cast card_sdiff_add_card_eq_card f.sub_forced

end Frame

lemma forced_symm : forced r B A U = forced r A B U := by
  rw [forced,forced,cross,cross,union_comm B A,union_comm (powersetCard r B)]

/-- Padded cuts as in arxiv-1808.00455.R1 (Deldor14), here for local
domains of arbitrary size at least k+2. -/
theorem frame_exists (bad : Sparse k W E) (size : k+2 ≤ W.card) :
    ∃ S A B, Frame k W S A B E := by
  have cut : ∃ X ⊆ W, X.card ≤ k ∧ ¬ Conn (W \ X) (E.filter (fun e => e ⊆ W \ X)) := by
    by_contra! h
    exact sparse_test bad (Subset.refl W) size h
  obtain ⟨X,hx,hk,hn⟩ := cut
  unfold Conn at hn
  push Not at hn
  obtain ⟨u,hu,v,hv,none⟩ := hn
  have sub : X ⊆ W \ {u,v} := by
    intro w hw
    refine mem_sdiff.mpr ⟨hx hw, ?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (mem_sdiff.mp hu).2 hw
    · exact (mem_sdiff.mp hv).2 hw
  have large : k ≤ (W \ {u,v}).card := by
    have h : W.card ≤ (W \ {u,v}).card + ({u,v} : Finset (Fin n)).card :=
      card_le_card_sdiff_add_card
    have he : ({u,v} : Finset (Fin n)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨S,hxs,hout,hs⟩ := exists_subsuperset_card_eq sub hk large
  have sw := hout.trans sdiff_subset
  let R := fun a b => ∃ e ∈ E.filter (fun e => e ⊆ W \ X), a ∈ e ∧ b ∈ e
  let A := (W \ S).filter (Relation.ReflTransGen R u)
  let B := (W \ S) \ A
  have eq : A ∪ B = W \ S := union_sdiff_of_subset (filter_subset _ _)
  have au : u ∈ A := mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
    fun g => (mem_sdiff.mp (hout g)).2 (by simp)⟩,.refl⟩
  have bv : v ∈ B := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
    fun g => (mem_sdiff.mp (hout g)).2 (by simp)⟩,fun g => none (mem_filter.mp g).2⟩
  refine ⟨S,A,B,?_,?_,disjoint_sdiff,hs,card_pos.mpr ⟨u,au⟩,card_pos.mpr ⟨v,bv⟩,?_⟩
  · rw [eq,union_sdiff_of_subset sw]
  · rw [eq]; exact disjoint_sdiff
  intro e he hab
  rw [eq] at hab
  by_cases met : ∃ w ∈ e, w ∈ A
  · obtain ⟨w,hw,wa⟩ := met
    have ex : e ⊆ W \ X := fun z hz =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hab hz)).1,fun h => (mem_sdiff.mp (hab hz)).2 (hxs h)⟩
    exact Or.inl fun z hz => mem_filter.mpr ⟨hab hz,
      (mem_filter.mp wa).2.tail ⟨e,mem_filter.mpr ⟨he,ex⟩,hw,hz⟩⟩
  · exact Or.inr fun z hz => mem_sdiff.mpr ⟨hab hz,fun h => met ⟨z,hz,h⟩⟩

end MaderWindow
end
end

-- RootedEstimate
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}


variable {φ : ℕ → ℝ} {t : ℕ}

namespace Frame

lemma arm_bound (f : Frame k W S A B E) (r : ℕ) (φ : ℕ → ℝ) (U : Finset (Fin n))
    (ih : φ A.card - φ (U ∩ (S ∪ A)).card ≤ ((absent r E (S ∪ A) U).card : ℝ)) :
    φ A.card - φ ((U ∩ A).card + (U ∩ S).card) ≤
      ((absent r E W U).card : ℝ) - (forced r A B U).card := by
  rw [← f.root_left,← f.residual_card]
  exact ih.trans (Nat.cast_le.mpr (card_le_card f.child_residual))

theorem bound (f : Frame k W S A B E) (hr : 0 < r) (hp : Potential r φ)
    (ihA : φ A.card - φ (U ∩ (S ∪ A)).card ≤ ((absent r E (S ∪ A) U).card : ℝ))
    (ihB : φ B.card - φ (U ∩ (S ∪ B)).card ≤ ((absent r E (S ∪ B) U).card : ℝ)) :
    φ (A.card+B.card) - φ (U ∩ W).card ≤ ((absent r E W U).card : ℝ) ∧
    (r ≤ k → A.card+B.card = 2*k → (U ∩ W).card = k →
      φ (A.card+B.card) - φ (U ∩ W).card = ((absent r E W U).card : ℝ) →
      A.card = k ∧ B.card = k ∧
        ((U ∩ S).card = k ∨ ((U ∩ S).card = 0 ∧
          (((U ∩ A).card < r ∧ (U ∩ B).card < r) ∨ (U ∩ A).card = (U ∩ B).card)))) := by
  have a := f.arm_bound r φ U ihA
  have b := f.swap.arm_bound r φ U ihB
  rw [forced_symm] at b
  have h := hp.split A.card B.card (U ∩ A).card (U ∩ B).card (U ∩ S).card
    f.left f.right (card_le_card inter_subset_right) (card_le_card inter_subset_right)
  dsimp only at h
  rw [← forced_card hr f.apart,← f.root_total U] at h
  have both := (le_sub_iff_add_le.mp (max_le a b))
  rw [add_comm] at both
  refine ⟨h.1.trans both,fun rk es kU eq => h.2 k rk es kU ?_⟩
  exact le_antisymm h.1 (both.trans eq.ge)

end Frame

theorem rooted (hr : 0 < r) (hp : Potential r φ) (bad : Sparse k W E)
    (size : W.card = k+t) (ht : 0 < t) (U : Finset (Fin n)) :
    φ t - φ (U ∩ W).card ≤ ((absent r E W U).card : ℝ) := by
  induction t using Nat.strong_induction_on generalizing W with
  | h t ih =>
    by_cases sm : t = 1
    · rw [sm,hp.one]
      exact (sub_nonpos.mpr (hp.nonneg _)).trans (Nat.cast_nonneg _)
    obtain ⟨S,A,B,f⟩ := frame_exists bad (by omega)
    have q := f.add
    have ha := f.left
    have hb := f.right
    have ia := ih A.card (by omega) (bad.mono f.child_sub) f.child_size ha
    have ib := ih B.card (by omega) (bad.mono f.swap.child_sub) f.swap.child_size hb
    rw [show t=A.card+B.card by omega]
    exact (f.bound hr hp ia ib).1

lemma frame_equality (hr : 0 < r) (rk : r ≤ k) (hp : Potential r φ)
    (bad : Sparse k W E) (size : W.card = k+2*k) (sub : U ⊆ W)
    (ku : U.card = k) (eq : φ (2*k) - φ k = ((absent r E W U).card : ℝ))
    (f : Frame k W S A B E) :
    A.card = k ∧ B.card = k ∧
      ((U ∩ S).card = k ∨ ((U ∩ S).card = 0 ∧
        (((U ∩ A).card < r ∧ (U ∩ B).card < r) ∨ (U ∩ A).card = (U ∩ B).card))) := by
  have ia := rooted hr hp (bad.mono f.child_sub) f.child_size f.left U
  have ib := rooted hr hp (bad.mono f.swap.child_sub) f.swap.child_size f.right U
  have ab : A.card+B.card = 2*k := by have := f.add; omega
  have uc : (U ∩ W).card = k := by rw [inter_eq_left.mpr sub,ku]
  exact (f.bound hr hp ia ib).2 rk ab uc (by rw [ab,uc,eq])

end MaderWindow
end
end

-- ZeroWindow
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}


lemma absent_balance (r : ℕ) (E : Finset (Finset (Fin n))) (hu : U ⊆ W) :
    (absent r E W U).card + U.card.choose r =
      (W.powersetCard r \ E).card + (U.powersetCard r ∩ E).card := by
  have eq : (W.powersetCard r \ E) ∩ U.powersetCard r = U.powersetCard r \ E := by
    ext e
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨powersetCard_mono hu h.1,h.2⟩,h.1⟩⟩
  have a := card_sdiff_add_card_inter (W.powersetCard r \ E) (U.powersetCard r)
  rw [eq] at a
  have b := card_sdiff_add_card_inter (U.powersetCard r) E
  rw [card_powersetCard] at b
  unfold absent
  omega

lemma flat_base (hr : 2 ≤ r) (bad : Sparse k W E) (hu : U ⊆ W)
    (ku : U.card = k) (size : W.card = k+k)
    (eq : (absent r E W U).card = 0)
    (he : e ∈ E) (eu : e ⊆ U) (ec : e.card = r) : False := by
  let J := W \ U
  have dj : Disjoint e J := disjoint_sdiff.mono_left eu
  have js : J.card = k := by
    have h : J.card + U.card = W.card := card_sdiff_add_card_eq_card hu
    omega
  have vs : e ∪ J ⊆ W := union_subset (eu.trans hu) sdiff_subset
  have vc : k+r ≤ (e ∪ J).card := by
    rw [card_union_of_disjoint dj,ec,js]; omega
  apply no_clique hr bad vs vc
  intro g sub gc
  by_cases u : g ⊆ U
  · have sube : g ⊆ e := by
      intro a ha
      exact (mem_union.mp (sub ha)).resolve_right (fun j => (mem_sdiff.mp j).2 (u ha))
    have eqe : g = e := eq_of_subset_of_card_le sube (by omega)
    exact eqe.symm ▸ he
  · by_contra hm
    have hg : g ∈ absent r E W U :=
      mem_absent.mpr ⟨sub.trans vs,gc,u,hm⟩
    rw [card_eq_zero.mp eq] at hg
    exact notMem_empty _ hg

lemma frame_full_separator (hr : 2 ≤ r) (bad : Sparse k W E)
    (f : Frame k W S A B E) (ak : A.card = k) (bk : B.card = k)
    (hu : U.card = k) (z : (U ∩ S).card = k)
    (eq : ((absent r E W U).card : ℝ) =
       ((2*k).choose r : ℝ) - 2 * (k.choose r : ℝ))
    (he : e ∈ E) (eu : e ⊆ U) (ec : e.card = r) : False := by
  have us := eq_of_subset_of_card_le (show U ∩ S ⊆ U from inter_subset_left) (by omega)
  have ss := eq_of_subset_of_card_le (show U ∩ S ⊆ S from inter_subset_right)
    (by rw [z,f.size])
  have : U = S := us.symm.trans ss
  subst U
  have c : ((absent r E W S \ forced r A B S).card : ℝ) = 0 := by
    rw [f.residual_card,eq,forced_card (by omega) f.apart,ak,bk,disjoint_iff_inter_eq_empty.mp f.dis,
      disjoint_iff_inter_eq_empty.mp f.swap.dis,card_empty,Nat.zero_add,
      Nat.choose_eq_zero_of_lt (show 0 < r by omega),Nat.cast_zero,← two_mul]
    ring
  have ch : (absent r E (S ∪ A) S).card = 0 := by
    have h : (absent r E W S \ forced r A B S).card = 0 := by exact_mod_cast c
    have q : (absent r E (S ∪ A) S).card ≤ (absent r E W S \ forced r A B S).card :=
      card_le_card f.child_residual
    omega
  exact flat_base hr (bad.mono f.child_sub) subset_union_left f.size
    (by rw [f.child_size,ak]) ch he eu ec

end MaderWindow
end
end

-- EvenDescent
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}


variable {φ : ℕ → ℝ} {l : ℕ}

lemma force_even (hr : 0 < r) (rk : r ≤ l) (hp : Potential r φ)
    (bad : Sparse k W E) (f : Frame k W S A B E)
    (ak : A.card = k) (bk : B.card = k) (half : k = 2*l)
    (ax : (U ∩ A).card = l) (by' : (U ∩ B).card = l)
    (z : (U ∩ S).card = 0)
    (eq : φ (2*k) - φ k = ((absent r E W U).card : ℝ)) :
    absent r E (S ∪ A) U = absent r E W U \ forced r A B U ∧
    φ (2*l) - φ l = ((absent r E (S ∪ A) U).card : ℝ) := by
  have res : ((absent r E W U \ forced r A B U).card : ℝ) = φ (2*l) - φ l := by
    rw [f.residual_card,← eq,forced_card hr f.apart,ak,bk,ax,by',
      ← two_mul,← two_mul,hp.double k (by omega),hp.double l rk,← half]
    ring
  have lb := rooted hr hp (bad.mono f.child_sub) f.child_size f.left U
  rw [f.root_left,ax,z,Nat.add_zero,ak,half] at lb
  have h : absent r E (S ∪ A) U = absent r E W U \ forced r A B U :=
    eq_of_subset_of_card_le f.child_residual (Nat.cast_le (α:=ℝ) |>.mp (res.le.trans lb))
  exact ⟨h,by rw [h,res]⟩

lemma frame_common (f : Frame k W S A B E)
    (agree : absent r E (S ∪ A) U = absent r E (S ∪ B) U)
    (he : e ∈ absent r E (S ∪ A) U) : e ⊆ S := by
  have a := (mem_absent.mp he).1
  have b := (mem_absent.mp (agree ▸ he : e ∈ absent r E (S ∪ B) U)).1
  intro i hi
  by_contra no
  exact disjoint_left.mp f.apart ((mem_union.mp (a hi)).resolve_left no)
    ((mem_union.mp (b hi)).resolve_left no)

lemma frame_trim (f : Frame k W S A B E) (z : (U ∩ S).card = 0)
    (agree : absent r E (S ∪ A) U = absent r E (S ∪ B) U) :
    absent r E (S ∪ (U ∩ A)) (U ∩ A) = absent r E (S ∪ A) U := by
  ext e
  constructor
  · intro h
    obtain ⟨s,c,q,m⟩ := mem_absent.mp h
    refine mem_absent.mpr ⟨s.trans (union_subset_union (Subset.refl S) inter_subset_right),
      c,fun sub => q ?_,m⟩
    intro i hi
    exact (mem_union.mp (s hi)).resolve_left (fun hS =>
      (disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z))) (sub hi) hS)
  · intro h
    have hs := frame_common f agree h
    obtain ⟨_,c,q,m⟩ := mem_absent.mp h
    exact mem_absent.mpr ⟨hs.trans subset_union_left,c,fun sub => q (sub.trans inter_subset_left),m⟩

lemma frame_drop (hr : 2 ≤ r) (bad : Sparse k W E)
    (uniform : ∀ e ∈ E, e.card = r) (f : Frame k W S A B E)
    (ak : A.card = k) (half : k = 2*l) (ax : (U ∩ A).card = l)
    (agree : absent r E (S ∪ A) U = absent r E (S ∪ B) U) :
    Sparse l (S ∪ (U ∩ A)) E := by
  let J := A \ U
  have jc : J.card = l := by
    have c := card_sdiff_add_card_inter A U
    rw [inter_comm,ax] at c
    unfold J
    omega
  have dis : Disjoint (S ∪ (U ∩ A)) J := by
    apply disjoint_union_left.mpr
    exact ⟨f.dis.mono_right sdiff_subset, disjoint_sdiff.mono_left inter_subset_left⟩
  have sub : (S ∪ (U ∩ A)) ∪ J ⊆ S ∪ A := by
    apply union_subset
    · exact union_subset_union (Subset.refl S) inter_subset_right
    · exact sdiff_subset.trans subset_union_right
  have bad' : Sparse (l+l) W E := by rw [← two_mul,← half]; exact bad
  apply sparse_drop hr bad' uniform (sub.trans f.child_sub) dis jc
  rintro g he gc ⟨i,hi,ig⟩
  by_contra miss
  have eg : g ∈ absent r E (S ∪ A) U := mem_absent.mpr
    ⟨he.trans sub,gc,fun h => (mem_sdiff.mp hi).2 (h ig),miss⟩
  exact disjoint_left.mp f.dis (frame_common f agree eg ig) (mem_sdiff.mp hi).1

end MaderWindow
end
end

-- DoublePoint
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}

variable {φ : ℕ → ℝ} {t : ℕ}

/-- Equality at the doubling point forces an edgeless root. The
synchronized counts permit an exact halving of the connectivity
parameter when the root avoids the separator. -/
theorem double_eq (hr : 2 ≤ r) (hp : Potential r φ)
    (uniform : ∀ e ∈ E, e.card = r) (rk : r ≤ k) (bad : Sparse k W E)
    (size : W.card = k+2*k) (sub : U ⊆ W) (ku : U.card = k)
    (eq : φ (2*k) - φ k = ((absent r E W U).card : ℝ))
    (he : e ∈ E) (eu : e ⊆ U) : False := by
  have rp : 0 < r := by omega
  have ec := uniform e he
  induction k using Nat.strong_induction_on generalizing W U with
  | h k ih =>
    obtain ⟨S,A,B,f⟩ := frame_exists bad (by omega)
    obtain ⟨ak,bk,g⟩ := frame_equality rp rk hp bad size sub ku eq f
    rcases g with z|⟨z,tie⟩
    · exact frame_full_separator hr bad f ak bk ku z
        (eq.symm.trans (hp.double k rk)) he eu ec
    have db : Disjoint U S := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)
    have side : e ⊆ A ∨ e ⊆ B := by
      apply f.edges e he
      intro a ha
      have hw := sub (eu ha)
      rw [f.cover] at hw
      exact (mem_union.mp hw).resolve_left (disjoint_left.mp db (eu ha))
    have hq := f.root_total U
    rw [inter_eq_left.mpr sub,ku,z,Nat.add_zero] at hq
    have branch (C D : Finset (Fin n)) (frame : Frame k W S C D E)
        (ck : C.card = k) (dk : D.card = k) (c : e ⊆ C)
        (xy : k = (U ∩ C).card + (U ∩ D).card)
        (shape : ((U ∩ C).card < r ∧ (U ∩ D).card < r) ∨ (U ∩ C).card = (U ∩ D).card) :
        False := by
      have ex : e ⊆ U ∩ C := subset_inter eu c
      have rl : r ≤ (U ∩ C).card := ec ▸ card_le_card ex
      have t := shape.resolve_left (fun h => (Nat.not_lt_of_ge rl) h.1)
      let l := (U ∩ C).card
      have half : k = 2*l := by unfold l; omega
      obtain ⟨cd,loss⟩ := force_even rp rl hp bad frame ck dk half rfl t.symm z eq
      have dc := (force_even rp rl hp bad frame.swap dk ck half t.symm rfl z eq).1
      rw [forced_symm] at dc
      have common := cd.trans dc.symm
      have smaller := frame_drop hr bad uniform frame ck half rfl common
      rw [← frame_trim frame z common] at loss
      have child : (S ∪ (U ∩ C)).card = l + 2*l := by
        rw [card_union_of_disjoint (frame.dis.mono_right inter_subset_right),frame.size]
        change k+l = l+2*l
        omega
      exact ih l (by omega) rl smaller child subset_union_right rfl loss ex
    rcases side with left|right
    · exact branch A B f ak bk left hq tie
    · exact branch B A f.swap bk ak right (hq.trans (add_comm _ _))
        (tie.imp And.symm Eq.symm)

end MaderWindow
end
end

-- WindowStrict
section
noncomputable section
namespace MaderWindow
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k r : ℕ} {W V U S A B J e : Finset (Fin n)}
  {E F : Finset (Finset (Fin n))}

variable {t : ℕ}

lemma small_slope (hr : 2 ≤ r) (rk : r ≤ k) (ht : 0 < t) (tk : t < k) :
    k*t.choose r < t*k.choose r := by
  by_cases tr : t < r
  · rw [Nat.choose_eq_zero_of_lt tr,mul_zero]
    exact Nat.mul_pos ht (Nat.choose_pos rk)
  have id (x : ℕ) (hx : r ≤ x) : x*(x-1).choose (r-1) = x.choose r * r := by
    have h := Nat.add_one_mul_choose_eq (x-1) (r-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ x by omega),Nat.sub_add_cancel (show 1 ≤ r by omega)] at h
  have s : (t-1).choose (r-1) < (k-1).choose (r-1) := by
    apply lt_of_lt_of_le _ (Nat.choose_le_choose (r-1) (show t-1+1 ≤ k-1 by omega))
    have a : r-1 = (r-2)+1 := by omega
    rw [a,Nat.choose_succ_succ']
    have h := Nat.choose_pos (show r-2 ≤ t-1 by omega)
    omega
  have m := Nat.mul_lt_mul_of_pos_left s (Nat.mul_pos ht (show 0 < k by omega))
  apply (Nat.mul_lt_mul_right (show 0 < r by omega)).mp
  rw [mul_assoc,mul_assoc,← id _ (by omega),← id _ rk]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using m

/-- At positive excess even the two endpoints of the chord are strict. -/
theorem window_strict (hr : 2 ≤ r) (rk : r ≤ k) (uniform : ∀ e ∈ E, e.card = r)
    (bad : Sparse k W E) (size : W.card = k+t) (ht : 0 < t) (le : t ≤ 2*k)
    (sub : U ⊆ W) (ku : U.card = k)
    (pos : 0 < (k:ℝ) * (((W.card-k).choose r : ℝ) - (W.powersetCard r \ E).card) -
       ((W.card:ℝ) - 2*k) * k.choose r) :
    (k:ℝ) * (((W.card-k).choose r : ℝ) - (W.powersetCard r \ E).card) -
       ((W.card:ℝ) - 2*k) * k.choose r + 1 ≤ (k:ℝ) * (U.powersetCard r ∩ E).card := by
  have balance := absent_balance r E sub
  rw [ku] at balance
  have q : ((absent r E W U).card : ℝ) + k.choose r =
      ((W.powersetCard r \ E).card : ℝ) + (U.powersetCard r ∩ E).card := by exact_mod_cast balance
  have lin := congrArg (fun a : ℝ => (k:ℝ)*a) q
  rw [size,Nat.add_sub_cancel_left,Nat.cast_add] at pos ⊢
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  suffices h : k*t.choose r < t*k.choose r + k*(absent r E W U).card by
    have hh : (k:ℝ) * t.choose r + 1 ≤
        (t:ℝ)*k.choose r + (k:ℝ)*(absent r E W U).card := by exact_mod_cast h
    linarith only [lin,hh]
  rcases lt_or_ge t k with sm|mid
  · exact lt_of_lt_of_le (small_slope hr rk ht sm) (Nat.le_add_right _ _)
  by_contra! fail
  have rev : (t:ℝ)*k.choose r + (k:ℝ)*(absent r E W U).card ≤
      (k:ℝ)*t.choose r := by exact_mod_cast fail
  have hp := potential r hr
  have lb := rooted (by omega) hp bad size ht U
  rw [inter_eq_left.mpr sub,ku] at lb
  have ub := mul_le_mul_of_nonneg_left lb kr.le
  have chord : (k:ℝ) * t.choose r - (t:ℝ)*k.choose r ≤
      (k:ℝ) * (psi r t - psi r k) := by
    rcases mid.eq_or_lt with a|a
    · rw [← a]; simp
    rcases le.eq_or_lt with b|b
    · rw [b,hp.double k rk,Nat.cast_mul,Nat.cast_ofNat]
      exact le_of_eq (by ring)
    exact (hp.interior k t rk a b).le
  have pe : 0 < (k:ℝ) * (U.powersetCard r ∩ E).card := by
    linarith only [pos,lin,ub,chord]
  have pe' : 0 < (U.powersetCard r ∩ E).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at pe
    exact (lt_irrefl _ pe)
  obtain ⟨e,he⟩ := card_pos.mp pe'
  obtain ⟨⟨eu,_⟩,hee⟩ := (show (e ⊆ U ∧ e.card=r) ∧ e ∈ E by
    simpa only [mem_inter,mem_powersetCard] using he)
  have eq : psi r t - psi r k = ((absent r E W U).card : ℝ) := by
    apply le_antisymm lb
    apply le_of_mul_le_mul_left _ kr
    linarith only [chord,rev]
  rcases mid.eq_or_lt with a|a
  · rw [← a,sub_self] at eq
    rw [← a] at size
    exact flat_base hr bad sub ku size (by exact_mod_cast eq.symm) hee eu (uniform _ hee)
  rcases le.eq_or_lt with b|b
  · rw [b] at size eq
    exact double_eq hr hp uniform rk bad size sub ku eq hee eu
  linarith only [hp.interior k t rk a b,rev,ub]

end MaderWindow
end
end

-- RootedEnd
section
open Finset OMA.S_arxiv_1808_00455 MaderWindow

theorem OMA.solution : OMA.R_arxiv_1808_00455_R1_H2_R1.H1 := by
  intro k r hr rk n E uniform bad W low high T sub kt
  exact window_strict (t:=W.card-k) hr rk uniform (sparse_of_not bad)
    (by omega) (by omega) (by omega) sub kt
end
