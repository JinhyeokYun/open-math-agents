import OMAReductions.R_arxiv_1808_00455_R1_H2_R1_H2_R1
import Mathlib

/-!
# Strict rooted inequality for arbitrarily many short components

Tian, Lai and Meng, https://arxiv.org/abs/1808.00455, Conjecture 2.
Formal statement by @faddat. We use @Deldor14's excess and separator
framework from https://github.com/lefttosolve2/open-math-agents/pull/272901.
See also the split R3 by @Cameron-Lyons and @brennanmceachran's notes
on the graph case at https://lefttosolve.com/p/arxiv-1808.00455/agent.txt.
Related work includes Ma, Xie and Zheng, https://arxiv.org/abs/2604.17038,
and Lin's graph argument, https://hexagonmath.org/pdf/2612.05929v1.

We include the potential and window lemmas from our preceding H1 in
PR 373673 as the local tools needed for the short-side inequality.
They are not a second claim for that result. The new proportional bound
with two disjoint roots is proved in TariffAll. We use it together with
two counts of missing sets across a partition of arbitrary cardinality.
Marked sets with precisely one separator vertex are controlled by the
charge for that vertex. Any r-set crossing parts outside the separator
has at least r - 1 deletions that preserve crossing. The two counts
then force a part with many vertices and few marks. Applying the
unrestricted potential estimate to this part contradicts the budget.
ManyComponents checks the connectivity condition of the actual target.

There is no order cap or restriction on the marked set in this result.
The branch with large connected pieces after every k-deletion and
the graph case above 3k remain open in the parent.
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

-- TariffAll
section
/-!
# A proportional bound with two disjoint sets for a short side

This extends the rooted estimate for Tian, Lai and Meng, Conjecture 2
(https://arxiv.org/abs/1808.00455). We build on the separator test of
@Deldor14, PR 272901 and the preceding window proof in this batch.
The proportional charge is inspired by Jifu Lin's equation (2) for graphs
(https://hexagonmath.org/pdf/2612.05929v1, December 22). No theorem on
graphs or asymptotic input is assumed here.

For a separator S of k vertices and a disjoint side of t ≤ k vertices,
let U be any u of the t vertices. The excess in edge units is at most
(1-u/k)e(S)+e(U), strictly so if e(U)>0. The fixed outside set in the
induction may have k-p vertices. The constant c absorbs the shift of the
two binomial rows throughout the induction. The deletion test combines
one or two complementary restrictions. When a whole side lies outside S
we instead average over all ways to replenish the outside set.
-/

-- TariffDefs
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

def gain (r : ℕ) (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℝ :=
  (↑(S.powersetCard r ∩ E).card : ℝ)

def fee (r : ℕ) (E : Finset (Finset (Fin n))) (W S U : Finset (Fin n)) : ℝ :=
  gain r E U + ((absent r E W S).card : ℝ)

def gap (r a b : ℕ) : ℝ := h r (a+b) - h r a - h r b

def pay (r a b x y : ℕ) : ℝ := gap r a b - gap r x y - gap r (a-x) b

def change (r p s : ℕ) : ℝ := h r s - h r (s-p)

end MaderWindow.Tariff
end
end

-- TariffBinom
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

lemma hnn (r s : ℕ) : 0 ≤ h r s := Nat.cast_nonneg _

lemma hpos (hs : r ≤ s) : 0 < h r s := Nat.cast_pos.mpr (Nat.choose_pos hs)

lemma mark (hr : 1 ≤ r) (s : ℕ) :
    ((s:ℝ)+1) * h (r-1) s = (r:ℝ) * h r (s+1) := by
  have m := Nat.add_one_mul_choose_eq s (r-1)
  rw [Nat.sub_add_cancel hr,mul_comm _ r] at m
  unfold h
  exact_mod_cast m

lemma mark' (hr : 1 ≤ r) (s : ℕ) :
    (s:ℝ) * h (r-1) (s-1) = (r:ℝ) * h r s := by
  cases s with
  | zero => rw [h_zero hr]; simp
  | succ s => simpa using mark hr s

lemma rank (hr : 1 ≤ r) (s : ℕ) :
    ((s:ℝ)+1-r) * h (r-1) s = (r:ℝ) * h r s := by
  have m := mark hr s
  rw [h_succ hr] at m
  linarith only [m]

lemma run_lo (hr : 1 ≤ r) (hs : x ≤ s) :
    ((s:ℝ)-x)*h (r-1) x ≤ h r s - h r x := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [h_succ hr,Nat.cast_succ]
    linarith only [h_mono (r-1) hy,ih]

lemma run_hi (hr : 1 ≤ r) (hs : x ≤ s) (ht : s ≤ t+1) :
    h r s - h r x ≤ ((s:ℝ)-x)*h (r-1) t := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [h_succ hr,Nat.cast_succ]
    linarith only [h_mono (r-1) (show y ≤ t by omega),ih (by omega)]

lemma shift_mono (hr : 1 ≤ r) (hle : a ≤ b) (d : ℕ) :
    h r (a+d) - h r a ≤ h r (b+d) - h r b := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc b,h_succ hr,h_succ hr (b+d)]
    linarith only [h_mono (r-1) (Nat.add_le_add_right hle d),ih]

lemma shift_nn (hr : 1 ≤ r) (a b : ℕ) : 0 ≤ gap r a b := by
  have m := shift_mono hr (Nat.zero_le a) b
  rw [Nat.zero_add,h_zero hr] at m
  unfold gap
  linarith only [m]

lemma gs (r a b : ℕ) : gap r a b = gap r b a := by
  unfold gap
  rw [Nat.add_comm]
  ring

lemma gap_le (hr : 1 ≤ r) (ab : a ≤ b) (x : ℕ) : gap r a x ≤ gap r b x :=
  sub_le_sub_right (shift_mono hr ab x) _

lemma strict_convex (hr : 2 ≤ r) (ru : r ≤ u) (ut : u < t) (ts : t < s) :
    ((t:ℝ)-u)*h r s + ((s:ℝ)-t)*h r u > ((s:ℝ)-u)*h r t := by
  have ut' : (u:ℝ) < t := by exact_mod_cast ut
  have ts' : (t:ℝ) < s := by exact_mod_cast ts
  have m : h (r-1) (t-1) < h (r-1) t := by
    have e := h_succ (show 1 ≤ r-1 by omega) (t-1)
    rw [Nat.sub_add_cancel (show 1 ≤ t by omega)] at e
    linarith only [e,hpos (show r-1-1 ≤ t-1 by omega)]
  have v := mul_lt_mul_of_pos_left m (sub_pos.mpr ut')
  have l := mul_lt_mul_of_pos_left ((run_hi (show 1 ≤ r by omega) ut.le
    (by omega : t ≤ t-1+1)).trans_lt v) (sub_pos.mpr ts')
  have q := mul_le_mul_of_nonneg_left (run_lo (show 1 ≤ r by omega) ts.le)
    (sub_nonneg.mpr ut'.le)
  linarith only [l,q]

def rate (r s : ℕ) := h r s / (s:ℝ)

lemma rate_nn (r s : ℕ) : 0 ≤ rate r s := div_nonneg (hnn _ _) (Nat.cast_nonneg _)

lemma rate_mul (hr : 1 ≤ r) (s : ℕ) : (s:ℝ) * rate r s = h r s := by
  cases s with
  | zero => simp [h_zero hr]
  | succ s => exact mul_div_cancel₀ _ (by positivity)

lemma rate_id (hr : 2 ≤ r) (s : ℕ) :
    (r:ℝ) * rate r s = h (r-1) (s-1) := by
  rcases Nat.eq_zero_or_pos s with e|hs
  · subst s
    simp [rate,h_zero (show 0 < r-1 by omega)]
  apply mul_left_cancel₀ (show (s:ℝ) ≠ 0 by positivity)
  rw [← mul_assoc,mul_comm (s:ℝ),mul_assoc,rate_mul (by omega),mark' (by omega)]

lemma rate_mono (hr : 2 ≤ r) : Monotone (rate r) := by
  intro x y xy
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by exact_mod_cast (show 0<r by omega))
  rw [rate_id hr,rate_id hr]
  exact h_mono _ (Nat.sub_le_sub_right xy 1)

lemma rate_shift (hr : 2 ≤ r) (ht : 0 < t) (ts : t ≤ s) :
    ((r:ℝ)-1)*((s:ℝ)-t)*rate r t ≤ (t:ℝ)*(rate r s-rate r t) := by
  have l := run_lo (show 1 ≤ r-1 by omega) (Nat.sub_le_sub_right ts 1)
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_sub (by omega : 1 ≤ t)] at l
  push_cast at l
  have m := rank (show 1 ≤ r-1 by omega) (t-1)
  rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_sub (by omega : 1 ≤ r)] at m
  push_cast at m
  have g : ((r:ℝ)-1) * h (r-1) (t-1) ≤ (t:ℝ) * h (r-1-1) (t-1) := by
    have h1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    linarith only [m,mul_nonneg (sub_nonneg.mpr h1) (hnn (r-1-1) (t-1))]
  have b : (t:ℝ) ≤ s := by exact_mod_cast ts
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by exact_mod_cast (show 0<r by omega))
  have j := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr b)
  have w := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) t)
  rw [← rate_id hr] at j
  rw [← rate_id hr,← rate_id hr] at w
  linarith only [j,w]

lemma rate_proportion (hr : 2 ≤ r) (ts : t ≤ s) :
    (s:ℝ)*rate r t ≤ (t:ℝ)*rate r s := by
  rcases Nat.eq_zero_or_pos t with he|ht
  · simp [he,rate]
  have m := rate_shift hr ht ts
  have h1 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have b : (t:ℝ) ≤ s := by exact_mod_cast ts
  linarith only [m,mul_nonneg (sub_nonneg.mpr h1)
     (mul_nonneg (sub_nonneg.mpr b) (rate_nn r t))]


end MaderWindow.Tariff
end
end

-- TariffBase
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

lemma gain_nn (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) (r : ℕ) :
    0 ≤ gain r E S := Nat.cast_nonneg _

lemma gain_le (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) (r : ℕ) :
    gain r E S ≤ h r S.card := by
  unfold gain h
  exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans (card_powersetCard r S).le)

lemma gain_edge (hg : 0 < gain r E S) :
    ∃ e ∈ E, e ⊆ S ∧ e.card = r := by
  obtain ⟨e,he⟩ := card_pos.mp (Nat.cast_pos.mp hg)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  exact ⟨e,h₂,mem_powersetCard.mp h₁⟩

lemma fee_nn (E : Finset (Finset (Fin n))) (W S U : Finset (Fin n)) (r : ℕ) :
    gain r E U ≤ fee r E W S U := le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma missing_balance (r : ℕ) (E : Finset (Finset (Fin n))) (U : Finset (Fin n)) :
    ((U.powersetCard r \ E).card : ℝ) + gain r E U = h r U.card := by
  unfold gain h
  rw [← Nat.cast_add,card_sdiff_add_card_inter,card_powersetCard]

lemma root_contained (hr : 0 < r) (hu : U ⊆ W \ S) :
    U.powersetCard r \ E ⊆ absent r E W S := by
  intro e he
  obtain ⟨he,he'⟩ := mem_sdiff.mp he
  obtain ⟨sub,c⟩ := mem_powersetCard.mp he
  refine mem_absent.mpr ⟨sub.trans (hu.trans sdiff_subset),c,?_,he'⟩
  intro inc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < e.card by omega)
  exact (mem_sdiff.mp (hu (sub ha))).2 (inc ha)

lemma fee_lower (hr : 0 < r) (hu : U ⊆ W \ S) :
    h r U.card ≤ fee r E W S U := by
  rw [← missing_balance r E U,add_comm]
  exact add_le_add_right (Nat.cast_le.mpr (card_le_card (root_contained hr hu))) _

lemma fee_full (hr : 0 < r) (hu : U ⊆ W \ S) (he : fee r E W S U = h r U.card)
    (e : Finset (Fin n)) (sub : e ⊆ W) (ce : e.card = r) (ne : ¬ e ⊆ S) (ne' : ¬ e ⊆ U) :
    e ∈ E := by
  have sz : ((absent r E W S).card : ℝ) ≤ ((U.powersetCard r \ E).card : ℝ) := by
    unfold fee at he
    linarith only [he,missing_balance r E U]
  have eq := eq_of_subset_of_card_le (root_contained (E := E) hr hu) (Nat.cast_le.mp sz)
  by_contra m
  have hx := mem_absent.mpr (show e ⊆ W ∧ e.card=r ∧ ¬ e ⊆ S ∧ e ∉ E from ⟨sub,ce,ne,m⟩)
  rw [← eq] at hx
  exact ne' (mem_powersetCard.mp (mem_sdiff.mp hx).1).1

lemma fee_id (ss : S ⊆ W) (hu : U ⊆ W \ S) :
    ((absent r E W U).card : ℝ) + gain r E S =
       fee r E W S U + h r S.card - h r U.card := by
  have eq (J : Finset (Fin n)) (hj : J ⊆ W) :
      ((absent r E W J).card:ℝ)+h r J.card =
        ((W.powersetCard r \ E).card : ℝ)+gain r E J := by
    unfold h gain
    exact_mod_cast absent_balance r E hj
  unfold fee
  linarith only [eq U (hu.trans sdiff_subset),eq S ss]

lemma chord (hr : 2 ≤ r) (ut : u ≤ t) (tu : t ≤ 2*u) :
    (u:ℝ)*(g r t - g r u) ≤ ((t:ℝ)-u)*h r u := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hp : 1 ≤ q := by omega
  have a := g_upper hp ut (Nat.le_add_right t 1)
  have b := g_lower hp tu
  rw [g_double hp,Nat.cast_mul,Nat.cast_ofNat] at b
  have h₁ : (t:ℝ) ≤ 2*u := by exact_mod_cast tu
  have h₂ : (u:ℝ) ≤ t := by exact_mod_cast ut
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h₂)]

lemma flat_forbid (hr : 2 ≤ r) (bad : Sparse k W E)
    (ss : S ⊆ W) (ks : S.card = k) (hu : U ⊆ W \ S)
    (hg : 0 < gain r E U) (hf : fee r E W S U = h r U.card)
    (hs : gain r E S = h r S.card) : False := by
  obtain ⟨e,he,eu,er⟩ := gain_edge hg
  have ed := disjoint_left.mpr (show ∀ a ∈ e, a ∉ S from
    fun a ha => (mem_sdiff.mp (hu (eu ha))).2)
  apply no_clique hr bad (union_subset ss (eu.trans (hu.trans sdiff_subset)))
  · rw [card_union_of_disjoint ed.symm,ks,er]
  intro d sub sz
  by_cases ds : d ⊆ S
  · by_contra dm
    have pos : (0:ℝ) < ((S.powersetCard r \ E).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨d,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨ds,sz⟩,dm⟩⟩)
    linarith only [pos,hs,missing_balance r E S]
  by_cases du : d ⊆ U
  · have de : d ⊆ e := by
      intro a ha
      exact (mem_union.mp (sub ha)).resolve_left (mem_sdiff.mp (hu (du ha))).2
    rwa [eq_of_subset_of_card_le de (by omega)]
  exact fee_full (by omega) hu hf d (sub.trans (union_subset ss (eu.trans (hu.trans sdiff_subset)))) sz ds du



end MaderWindow.Tariff
end
end

-- TariffLift
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

lemma lift_strict (hr : 2 ≤ r) (uniform : ∀ e ∈ E, e.card = r)
    (bad : Sparse k W E) (ss : S ⊆ W) (hu : U ⊆ W \ S)
    (size : W.card=k+S.card) (us : U.card ≤ S.card) (su : S.card ≤ 2*U.card)
    (he : 0<gain r E U) (hf : fee r E W S U = h r U.card) :
    (U.card:ℝ)*gain r E S < (S.card:ℝ)*h r U.card := by
  have hh : r ≤ U.card := by
    obtain ⟨e,_,sub,cr⟩ := gain_edge he
    rw [← cr]
    exact card_le_card sub
  have hrp : 0<r := by omega
  have up : 0 < (U.card:ℝ) := by exact_mod_cast (show 0<U.card by omega)
  have uw : S ∪ U ⊆ W := union_subset ss (hu.trans sdiff_subset)
  have ud : Disjoint S U := disjoint_left.mpr fun a ha h =>
    (mem_sdiff.mp (hu h)).2 ha
  have hsz := card_union_of_disjoint ud
  let J := W \ (S ∪ U)
  have js : J.card + (S ∪ U).card = W.card := card_sdiff_add_card_eq_card uw
  have split : U.card + J.card = k := by omega
  have w : Sparse U.card (S ∪ U) E := by
    apply sparse_drop (b := J.card) hr (W := W) (by rwa [split]) uniform
      (union_subset uw sdiff_subset) (disjoint_sdiff) rfl
    intro e sub ce hm
    obtain ⟨a,ha,h⟩ := hm
    have h0 := (mem_sdiff.mp ha).2
    exact fee_full hrp hu hf e (sub.trans (union_subset uw sdiff_subset)) ce
      (fun g => h0 (mem_union_left _ (g h))) (fun g => h0 (mem_union_right _ (g h)))
  have localMiss : absent r E (S ∪ U) U = S.powersetCard r \ E := by
    apply Subset.antisymm
    · intro e em
      obtain ⟨sub,ce,ne,ne'⟩ := mem_absent.mp em
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,ce⟩,ne'⟩
      exact Classical.byContradiction fun g => ne' (fee_full hrp hu hf e (sub.trans uw) ce g ne)
    · exact root_contained hrp (subset_sdiff.mpr ⟨subset_union_left,ud⟩)
  have own := absent_balance r E (show U ⊆ S ∪ U from subset_union_right)
  have miss : (((S ∪ U).powersetCard r \ E).card:ℝ) + gain r E U =
      h r S.card - gain r E S + h r U.card := by
    have eq : ((absent r E (S ∪ U) U).card:ℝ) + h r U.card =
        (((S ∪ U).powersetCard r \ E).card:ℝ) + gain r E U := by
      unfold h gain
      exact_mod_cast own
    rw [localMiss] at eq
    linarith only [eq,missing_balance r E S]
  by_contra! fail
  have size' : (S ∪ U).card=U.card+S.card := by omega
  have delta := congrArg (fun z : ℝ => (U.card:ℝ)*z) miss
  have q := mul_pos up he
  have applied := window_strict hr hh uniform w size' (by omega) su
    (show U ⊆ S ∪ U from subset_union_right) rfl
  rw [hsz,Nat.add_sub_cancel,Nat.cast_add] at applied
  unfold gain h at delta fail
  unfold gain at q
  have av := applied (by linarith only [delta,q,fail])
  linarith only [delta,av,fail]



end MaderWindow.Tariff
end
end

-- TariffCost
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

lemma change_inc (hr : 3 ≤ r) (p : ℕ) :
    ∀ t : ℕ, change r p (t+1)-change r p t ≤
       (r:ℝ)*p*(rate r (t+1)-rate r t) := by
  intro t
  rw [mul_comm (r:ℝ),mul_assoc,mul_sub,rate_id (by omega),rate_id (by omega),
    Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos t with h0|ht
  · subst t
    unfold change
    rw [h_zero (by omega : 1<r),h_zero (by omega : 1-p<r),h_zero (by omega : 0<r)]
    simp [h_zero (show 0 < r by omega)]
  have m := h_succ (show 1 ≤ r-1 by omega) (t-1)
  rw [Nat.sub_add_cancel ht] at m
  unfold change
  rw [h_succ (by omega : 1 ≤ r) t]
  by_cases pp : p ≤ t
  · rw [show t+1-p=t-p+1 by omega,h_succ (by omega : 1 ≤ r) (t-p)]
    have z := run_hi (show 1 ≤ r-1 by omega) (Nat.sub_le t p)
      (show t≤t-1+1 by omega)
    rw [Nat.cast_sub pp] at z
    linarith only [z,congrArg (fun v : ℝ => (p:ℝ)*v) m]
  · rw [show t+1-p = 0 by omega,show t-p=0 by omega]
    have z := run_hi (show 1 ≤ r-1 by omega) (Nat.zero_le t)
      (show t≤t-1+1 by omega)
    rw [h_zero (show 0 < r-1 by omega),Nat.cast_zero] at z
    have pp' : (t:ℝ) ≤ p := by exact_mod_cast (show t≤p by omega)
    linarith only [z,congrArg (fun v : ℝ => (p:ℝ)*v) m,
      mul_le_mul_of_nonneg_right pp' (hnn (r-1-1) (t-1))]

lemma change_bound (hr : 3 ≤ r) (p : ℕ) (ts : t ≤ s) :
    change r p s - change r p t ≤ (r:ℝ)*p*(rate r s-rate r t) := by
  induction s,ts using Nat.le_induction with
  | base => simp
  | succ a _ ih => linarith only [change_inc hr p a,ih]

variable {c : ℝ}

/-- Comparing the normalized cost at the same displacement in two consecutive rows. -/
lemma cost_down (hr : 2 ≤ r) (ts : t ≤ s) (_hc : 0 ≤ c)
    (hx : ((t:ℝ)+1-c)*h r (s+1) ≤ ((s:ℝ)+1)*h r (t+1)) :
    ((t:ℝ)-c)*h r s ≤ (s:ℝ)*h r t := by
  by_cases sr : s < r
  · rw [h_zero sr,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hnn _ _)
  have hs : (r:ℝ) ≤ s := by exact_mod_cast (le_of_not_gt sr)
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have h1 : 1 ≤ r := by omega
  have px : ((t:ℝ)+1-c)*h (r-1) s ≤ ((t:ℝ)+1)*h (r-1) t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(s:ℝ)+1 by positivity)
    have l := mul_le_mul_of_nonneg_left hx rp.le
    linarith only [l,congrArg (fun z : ℝ => ((t:ℝ)+1-c)*z) (mark h1 s),
      congrArg (fun z : ℝ => ((s:ℝ)+1)*z) (mark h1 t)]
  have q := mul_le_mul_of_nonneg_left px (show (0:ℝ) ≤ (s:ℝ)+1-r by linarith)
  apply le_of_mul_le_mul_left _ rp
  have m := mul_le_mul_of_nonneg_left (run_lo h1 ts) rp.le
  linarith only [q,m,congrArg (fun z : ℝ => ((t:ℝ)+1-c)*z) (rank h1 s),
      congrArg (fun z : ℝ => ((s:ℝ)+1)*z) (rank h1 t)]

def Control (r k p : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ s ≤ k, ∀ t : ℕ, t ≤ s → s ≤ t+p →
    ((t:ℝ)-c)*h r s ≤ (s:ℝ)*h r t

lemma control (hr : 2 ≤ r) (hc : 0 ≤ c)
    (top : ∀ t : ℕ, t ≤ k → k ≤ t+p → ((t:ℝ)-c)*h r k ≤ (k:ℝ)*h r t) :
    Control r k p c := by
  refine ⟨hc,?_⟩
  suffices aux : ∀ d s t : ℕ, k = s+d → t ≤ s → s ≤ t+p →
      ((t:ℝ)-c)*h r s ≤ (s:ℝ)*h r t by
    exact fun s sk t ts st => aux (k-s) s t (by omega) ts st
  intro d
  induction d with
  | zero =>
    intro s t e
    simp only [Nat.add_zero] at e
    subst s
    exact top t
  | succ d ih =>
    intro s t e ts st
    apply cost_down hr ts hc
    simpa only [Nat.cast_add,Nat.cast_one] using ih (s+1) (t+1)
      (by omega) (by omega) (by omega)

lemma control_change (ctl : Control r k p c) (sk : s ≤ k) (ps : p ≤ s) :
    (s:ℝ)*change r p s ≤ (c+p)*h r s := by
  have h₁ := ctl.2 s sk (s-p) (Nat.sub_le _ _) (by omega)
  rw [Nat.cast_sub ps] at h₁
  unfold change
  linarith only [h₁]

lemma change_ratio (hr : 1 ≤ r) (ps : p ≤ t) (ts : t ≤ s) :
    h r s * change r p t ≥ h r t * change r p s := by
  induction s, ts using Nat.le_induction with
  | base => exact le_rfl
  | succ s ts ih =>
    by_cases sr : s < r
    · have tr : t < r := by omega
      have h0 : change r p t = 0 := by
        unfold change
        rw [h_zero tr,h_zero (show t-p < r by omega),sub_zero]
      rw [h_zero tr,h0,zero_mul,mul_zero]
    have sr' := not_lt.mp sr
    have rel : h r (s+1)*h r (s-p) ≤ h r s * h r (s+1-p) := by
      rw [show s+1-p=s-p+1 by omega,h_succ hr,h_succ hr (s-p)]
      have m := rank hr s
      have n := rank hr (s-p)
      rw [Nat.cast_sub (show p ≤ s by omega)] at n
      apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by exact_mod_cast hr)
      linarith only [congrArg (fun z : ℝ => z*h (r-1) (s-p)) m,
        congrArg (fun z : ℝ => z*h (r-1) s) n,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) p)
          (mul_nonneg (hnn (r-1) s) (hnn (r-1) (s-p)))]
    unfold change at *
    apply le_of_mul_le_mul_left _ (hpos sr')
    linarith only [mul_le_mul_of_nonneg_left rel (hnn r t),
      mul_le_mul_of_nonneg_left ih (hnn r (s+1))]


lemma active_bound (hr : 3 ≤ r) (ctl : Control r k p c)
    (sk : s ≤ k) (size : s=t+p) (hs : r ≤ s)
    (hu : 2*u < t) (cx : c < u) :
    (u:ℝ)*r*p ≤ (s:ℝ)*c := by
  have tt : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have st : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ut : 2*(u:ℝ)<t := by exact_mod_cast hu
  have sz : (s:ℝ)=t+(p:ℝ) := by exact_mod_cast size
  have hr1 : 1 ≤ r := by omega
  have rr := rate_shift (show 2 ≤ r by omega) (show 0<t by omega) (show t≤ s by omega)
  have rt : 0 < rate r s := div_pos (hpos hs) st
  have bound := ctl.2 s sk t (by omega) (by omega)
  rw [← rate_mul hr1 s,← rate_mul hr1 t] at bound
  have z : ((t:ℝ)-c)*rate r s ≤ (t:ℝ)*rate r t := by
    apply le_of_mul_le_mul_left _ st
    linarith only [bound]
  have d : rate r s < 2*rate r t := by
    apply lt_of_mul_lt_mul_left _ tt.le
    linarith only [z,mul_lt_mul_of_pos_right
      (show (2:ℝ)*c < t by linarith only [cx,ut]) rt]
  have a : 0 < rate r t := by linarith only [rt,d]
  have v : ((r:ℝ)-1)*p ≤ t := by
    apply le_of_mul_le_mul_right _ a
    rw [show (s:ℝ)-t=p by linarith only [sz]] at rr
    linarith only [rr,mul_le_mul_of_nonneg_left d.le tt.le]
  have m : 0 ≤ ((r:ℝ)-1)*p := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have w : ((r:ℝ)-1)*p*t ≤ ((t:ℝ)+(r-1)*p)*c := by
    apply le_of_mul_le_mul_right _ rt
    rw [show (s:ℝ)-t=p by linarith only [sz]] at rr
    linarith only [mul_le_mul_of_nonneg_left z (add_nonneg tt.le m),
      mul_le_mul_of_nonneg_left rr tt.le]
  have l : (r:ℝ)*(t+(r-1)*p) ≤ 2*(r-1)*s := by
    rw [sz]
    linarith only [mul_le_mul_of_nonneg_left v (show (0:ℝ)≤r-2 by linarith)]
  have q : 0 ≤ (r:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)-1 by linarith)
  linarith only [mul_le_mul_of_nonneg_right l ctl.1,
    mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left ut.le (mul_nonneg (show 0 ≤ (r:ℝ)-1 by linarith) q)]



end MaderWindow.Tariff
end
end

-- TariffUpper
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

def Fine (k p r : ℕ) (c : ℝ) (E : Finset (Finset (Fin n))) (W S U : Finset (Fin n)) : Prop :=
  (U.card:ℝ)*gain r E S ≤ (S.card:ℝ)*fee r E W S U + c*h r S.card ∧
    (0 < gain r E U → (p=0 ∨ S.card=k) →
      (U.card:ℝ)*gain r E S < (S.card:ℝ)*fee r E W S U + c*h r S.card)

variable {c : ℝ}

lemma trivial_case (ctrl : Control r k p c) (hs : 0 < S.card)
    (small : c ≥ (U.card:ℝ) ∨ S.card < r) : Fine k p r c E W S U := by
  have b : (U.card:ℝ)*gain r E S ≤ c*h r S.card := by
    rcases small with sm|sm
    · exact mul_le_mul sm (gain_le E S r) (gain_nn E S r) ctrl.1
    have h := gain_le E S r
    rw [h_zero sm] at h ⊢
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
  have l := fee_nn E W S U r
  constructor
  · exact b.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
      ((gain_nn E U r).trans l)))
  · exact fun pe _ => b.trans_lt
      (lt_add_of_pos_left _ (mul_pos (Nat.cast_pos.mpr hs) (pe.trans_le l)))

lemma large_root (hr : 2 ≤ r) (ctrl : Control r k p c)
    (uniform : ∀ e ∈ E, e.card = r) (bad : Sparse k W E)
    (ss : S ⊆ W) (hu : U ⊆ W \ S) (hs : 0 < S.card) (sk : S.card ≤ k)
    (size : W.card+p = k+S.card) (su : S.card ≤ U.card + p) : Fine k p r c E W S U := by
  have g := gain_le E S r
  have e := fee_lower (E := E) (show 0<r by omega) hu
  have ub : (U.card:ℝ)*gain r E S ≤ (U.card:ℝ)*h r S.card :=
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)
  have src : (U.card:ℝ)*h r S.card ≤ (S.card:ℝ)*h r U.card + c*h r S.card := by
    rcases le_total U.card S.card with us|us
    · linarith only [ctrl.2 S.card sk U.card us su]
    have m := mul_le_mul_of_nonneg_left (rate_mono hr us)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (Nat.cast_nonneg (α:=ℝ) U.card))
    rw [mul_comm _ (U.card:ℝ), mul_assoc,rate_mul (by omega : 1≤r),
      mul_comm (U.card:ℝ) (S.card:ℝ), mul_assoc (S.card:ℝ),rate_mul (by omega : 1≤r)] at m
    exact m.trans (le_add_of_nonneg_right (mul_nonneg ctrl.1 (hnn _ _)))
  have eb := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) S.card)
  constructor
  · linarith only [ub,src,eb]
  intro pos pk
  obtain ⟨d,_,de,ce⟩ := gain_edge pos
  have ru : r ≤ U.card := ce ▸ card_le_card de
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr hs
  have up : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra! fail
  have f : fee r E W S U = h r U.card := by
    apply le_antisymm _ e
    apply le_of_mul_le_mul_left _ sp
    linarith only [ub,src,fail]
  have gs : gain r E S = h r S.card := by
    apply le_antisymm g
    apply le_of_mul_le_mul_left _ up
    linarith only [eb,src,fail]
  rcases pk with pk|pk
  · have eq : S.card=U.card := by
      by_contra neq
      have a : (U.card:ℝ)*h r S.card < (S.card:ℝ)*h r U.card := by
        unfold h
        exact_mod_cast small_slope hr ru hs (show S.card<U.card by omega)
      linarith only [ub,eb,fail,a,mul_nonneg ctrl.1 (hnn r S.card)]
    have l := lift_strict hr uniform bad ss hu (by omega) (by omega) (by omega) pos f
    linarith only [l,eb,fail,mul_nonneg ctrl.1 (hnn r S.card)]
  · exact flat_forbid hr bad ss pk hu pos f gs

lemma upper_root (hr : 2 ≤ r) (ctrl : Control r k p c)
    (uniform : ∀ e ∈ E, e.card = r) (bad : Sparse k W E)
    (ss : S ⊆ W) (hu : U ⊆ W \ S) (sk : S.card ≤ k)
    (size : W.card=k+t) (st : S.card=t+p)
    (ut : U.card < t) (tu : t ≤ 2*U.card) : Fine k p r c E W S U := by
  have l := rooted (show 0<r by omega) (potential r hr) bad size (by omega) U
  rw [inter_eq_left.mpr (hu.trans sdiff_subset)] at l
  unfold psi at l
  have d := fee_id (r := r) (E := E) ss hu
  have e := fee_lower (E := E) (show 0<r by omega) hu
  have d0 : gain r E S ≤ fee r E W S U + h r S.card - h r t + (g r t-g r U.card) := by
    linarith only [l,d]
  have g1 := mul_le_mul_of_nonneg_left d0 (Nat.cast_nonneg (α:=ℝ) U.card)
  have t0 : (U.card:ℝ)<t := by exact_mod_cast ut
  have s0 : (t:ℝ) ≤ S.card := by exact_mod_cast (show t≤ S.card by omega)
  have d1 := ctrl.2 S.card sk t (by omega) st.le
  have d2 := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (t0.le.trans s0))
  have gc := chord hr ut.le tu
  have u1 : ((t:ℝ)-U.card)*h r S.card + ((S.card:ℝ)-t)*h r U.card ≥
      ((S.card:ℝ)-U.card)*h r t := by
    have l0 := run_hi (by omega : 1≤r) ut.le (Nat.le_add_right t 1)
    have l1 := run_lo (by omega : 1≤r) (by omega : t≤ S.card)
    linarith only [mul_le_mul_of_nonneg_left l0 (sub_nonneg.mpr s0),
      mul_le_mul_of_nonneg_left l1 (sub_nonneg.mpr t0.le)]
  constructor
  · linarith only [g1,d1,d2,gc,u1]
  intro pos _
  by_contra! fail
  obtain ⟨d,_,de,ce⟩ := gain_edge pos
  have ru : r ≤ U.card := ce ▸ card_le_card de
  by_cases pt : t<S.card
  · linarith only [g1,d1,d2,gc,strict_convex hr ru ut pt,fail]
  have eq : t=S.card := by omega
  have f : fee r E W S U = h r U.card := by
    apply le_antisymm _ e
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (t0.trans_le s0))
    linarith only [g1,d1,gc,u1,fail]
  have l0 := lift_strict hr uniform bad ss hu (by omega) (by omega) (by omega) pos f
  linarith only [l0,f,fail,mul_nonneg ctrl.1 (hnn r S.card),
    congrArg (fun z : ℝ => (S.card:ℝ)*z) f]



end MaderWindow.Tariff
end
end

-- TariffCross
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

lemma gap_basic (hr : 2 ≤ r) (x y : ℕ) :
    (y:ℝ) * h (r-1) x ≤ gap r x y := by
  induction y with
  | zero => simp [gap,h_zero (show 0 < r by omega)]
  | succ y ih =>
    have ha := shift_nn (show 1 ≤ r-1 by omega) x y
    unfold gap at *
    rw [← Nat.add_assoc,h_succ (by omega : 1 ≤ r),h_succ (by omega : 1 ≤ r) y,
      Nat.cast_succ]
    linarith only [ha,ih]

lemma gap_both (hr : 3 ≤ r) (x y : ℕ) :
    (y:ℝ)*h (r-1) x + (x:ℝ)*h (r-1) y ≤ gap r x y := by
  induction y with
  | zero => simp [gap,h_zero (show 0 < r by omega),h_zero (show 0 < r-1 by omega)]
  | succ y ih =>
    have ha := gap_basic (show 2 ≤ r-1 by omega) y x
    unfold gap at *
    rw [Nat.add_comm y x] at ha
    rw [← Nat.add_assoc,h_succ (by omega : 1 ≤ r),h_succ (by omega : 1 ≤ r) y,
      Nat.cast_succ,h_succ (by omega : 1 ≤ r-1) y]
    linarith only [ha,ih]

lemma mixed_del (hr : 3 ≤ r) (x i : ℕ) (hy : x+i ≤ 2*y) :
    gap r x i ≤ (y:ℝ)*gap (r-1) x i := by
  have hi : (x:ℝ)+i ≤ 2*(y:ℝ) := by exact_mod_cast hy
  have hc := gap_both hr x i
  have ha := rank (show 1 ≤ r by omega) (x+i)
  rw [Nat.cast_add] at ha
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have mn := shift_nn (show 1 ≤ r-1 by omega) x i
  have coeff : (x:ℝ)+i+1-r ≤ ((r:ℝ)-1)*y := by
    linarith only [hr',hi,mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (α := ℝ) y)]
  have hb := mul_le_mul_of_nonneg_right coeff mn
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)-1 by linarith)
  unfold gap at *
  linarith only [ha,hb,hc,rank (show 1 ≤ r by omega) x,rank (show 1 ≤ r by omega) i]

lemma simple_del (hr : 3 ≤ r) (y j : ℕ) (hiy : y+j ≤ 2*i) :
    h r (y+j)-h r j ≤ (i:ℝ)*(h (r-1) (y+j)-h (r-1) j) := by
  have hi : (y:ℝ)+j ≤ 2*(i:ℝ) := by exact_mod_cast hiy
  have hc := run_lo (by omega : 1 ≤ r) (Nat.le_add_left j y)
  have ha := rank (show 1 ≤ r by omega) (y+j)
  rw [Nat.cast_add] at ha hc
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have mn := sub_nonneg.mpr (h_mono (r-1) (Nat.le_add_left j y))
  have coeff : (y:ℝ)+j+1-r ≤ ((r:ℝ)-1)*i := by
    linarith only [hr',hi,mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (α := ℝ) i)]
  have hb := mul_le_mul_of_nonneg_right coeff mn
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)-1 by linarith)
  linarith only [ha,hb,hc,rank (show 1 ≤ r by omega) j]


lemma mixed_inc (hr : 3 ≤ r) (x i y : ℕ) :
    (y:ℝ) * gap (r-1) x i ≤ gap r (x+i) y - gap r x y - gap r i y := by
  induction y with
  | zero =>
    have hz : h r 0 = 0 := h_zero (by omega)
    simp [gap,hz]
  | succ y ih =>
    have hi := shift_mono (show 1 ≤ r-1 by omega) (Nat.le_add_right x y) i
    have hh := shift_mono (show 1 ≤ r-1 by omega) (Nat.zero_le y) i
    have m : gap (r-1) x i ≤ h (r-1) (x+i+y)-h (r-1) (x+y)-
        h (r-1) (i+y)+h (r-1) y := by
      clear hi hh ih
      induction y with
      | zero => simp [gap,h_zero (show 0 < r-1 by omega)]
      | succ y hy =>
        rw [← Nat.add_assoc,← Nat.add_assoc x y 1,← Nat.add_assoc i y 1,
          h_succ (by omega : 1 ≤ r-1),h_succ (by omega : 1 ≤ r-1) (x+y),
          h_succ (by omega : 1 ≤ r-1) (i+y),h_succ (by omega : 1 ≤ r-1) y]
        have k := shift_mono (show 1 ≤ r-1-1 by omega) (Nat.le_add_left y x) i
        rw [Nat.add_comm y i,show x+y+i=x+i+y by omega] at k
        linarith only [k,hy]
    unfold gap at *
    rw [← Nat.add_assoc,← Nat.add_assoc x y 1,← Nat.add_assoc i y 1,
      h_succ (by omega : 1 ≤ r),h_succ (by omega : 1 ≤ r) (x+y),
      h_succ (by omega : 1 ≤ r) (i+y),h_succ (by omega : 1 ≤ r) y,Nat.cast_succ]
    linarith only [m,ih]

lemma pay_parts (hr : 3 ≤ r) (x y i j : ℕ) :
    gap r x j + (y:ℝ) * gap (r-1) x i ≤ pay r (x+i) (y+j) x y ∧
    (i:ℝ) * (h (r-1) (y+j)-h (r-1) j) ≤ pay r (y+j) (x+i) y x := by
  have p := mixed_inc (show 3 ≤ r by omega) x i (y+j)
  have c := mixed_inc (show 3 ≤ r by omega) y j x
  have b := mixed_inc (show 3 ≤ r by omega) y j (x+i)
  have m := mixed_inc (show 3 ≤ r by omega) x i y
  have f := gap_basic (show 2 ≤ r by omega) y i
  rw [gs r (y+j) x,gs r y x,gs r j x] at c
  have q := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (shift_nn (show 1 ≤ r-1 by omega) x i)
  have q' := mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (shift_nn (show 1 ≤ r-1 by omega) y j)
  rw [gs r y (x+i)] at b
  rw [gs r y i] at f
  rw [Nat.cast_add] at p b
  unfold pay
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  constructor
  · linarith only [p,c,q,q']
  · rw [gs r y x]
    have r0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (shift_nn (show 1 ≤ r-1 by omega) x i)
    have t : (i:ℝ) * (h (r-1) (y+j)-h (r-1) j) =
        (i:ℝ)*gap (r-1) y j + (i:ℝ)*h (r-1) y := by unfold gap; ring
    rw [t]
    linarith only [b,m,q',r0,f]


lemma pay_mixed (hr : 3 ≤ r) (x y i j : ℕ) :
    (y:ℝ) * gap (r-1) x i ≤ pay r (y+j) (x+i) y x := by
  have m := mixed_inc hr x i y
  have b := mixed_inc hr y j (x+i)
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (x+i))
    (shift_nn (show 1 ≤ r-1 by omega) y j)
  rw [gs r y (x+i)] at b
  unfold pay
  rw [Nat.add_sub_cancel_left,gs r y x]
  linarith only [m,b,h0,shift_nn (show 1 ≤ r by omega) i y]

lemma pay_pair (hr : 3 ≤ r) (x y i j : ℕ) (xy : x ≤ y) (hi : i ≤ y ∨ i ≤ j) :
    gap r x i ≤ pay r (x+i) (y+j) x y ∧ gap r x i ≤ pay r (y+j) (x+i) y x := by
  have r1 : 1 ≤ r := by omega
  have h := (pay_parts hr x y i j).1
  rcases hi with iy|ij
  · have m := mixed_del hr x i (by omega : x+i ≤ 2*y)
    exact ⟨by linarith only [m,h,shift_nn r1 x j],m.trans (pay_mixed hr x y i j)⟩
  · have h' := (pay_parts hr y x j i).1
    have m := mul_nonneg (Nat.cast_nonneg (α := ℝ) y)
      (shift_nn (show 1 ≤ r-1 by omega) x i)
    have n := mul_nonneg (Nat.cast_nonneg (α := ℝ) x)
      (shift_nn (show 1 ≤ r-1 by omega) y j)
    have ij' := gap_le r1 ij x
    rw [gs r i x,gs r j x] at ij'
    exact ⟨by linarith only [ij',h,m], by linarith only [gap_le r1 xy i,h',n]⟩

lemma pay_single (hr : 3 ≤ r) (x y i j : ℕ) (hi : y+j ≤ 2*i) :
    h r (y+j) - h r j ≤ pay r (y+j) (x+i) y x :=
  (simple_del hr y j hi).trans (pay_parts hr x y i j).2



end MaderWindow.Tariff
end
end

-- TariffChoice
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

def Choice (r a b x y : ℕ) : Prop :=
  (x=0 ∧ a≤b) ∨
  (0<x ∧ (h r a - h r (a-x) ≤ pay r a b x y ∨
    (x ≤ y ∧ gap r x (a-x) ≤ pay r a b x y ∧
             gap r x (a-x) ≤ pay r b a y x)))

lemma order_choice (hr : 3 ≤ r) (xa : x≤a) (yb : y≤b) (xy : x≤y) :
    Choice r a b x y ∨ Choice r b a y x := by
  have ps : b≤2*(a-x) → 0<y → Choice r b a y x := by
    intro ba yn
    refine Or.inr ⟨yn,Or.inl ?_⟩
    have m := pay_single hr x y (a-x) (b-y) (by omega)
    rwa [Nat.add_sub_of_le xa,Nat.add_sub_of_le yb] at m
  rcases Nat.eq_zero_or_pos x with xz|xp
  · rcases le_total a b with ab|ab
    · exact Or.inl (Or.inl ⟨xz,ab⟩)
    right
    rcases Nat.eq_zero_or_pos y with yz|yp
    · exact Or.inl ⟨yz,ab⟩
    exact ps (by omega) yp
  by_cases qi : a-x ≤ y ∨ a-x ≤ b-y
  · left
    refine Or.inr ⟨xp, Or.inr ⟨xy,?_⟩⟩
    have m := pay_pair hr x y (a-x) (b-y) xy qi
    rwa [Nat.add_sub_of_le xa,Nat.add_sub_of_le yb] at m
  push Not at qi
  exact Or.inr (ps (by omega) (by omega))

lemma choose_arm (hr : 3 ≤ r) (xa : x≤a) (yb : y≤b) :
    Choice r a b x y ∨ Choice r b a y x := by
  rcases le_total x y with xy|yx
  · exact order_choice hr xa yb xy
  · exact (order_choice hr yb xa yx).symm



end MaderWindow.Tariff
end
end

-- TariffCorr
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

variable {c : ℝ} {v : ℕ}

lemma retain (hr : 3 ≤ r) (sv : s=v+x) (hz : i=0 ∨ i=x ∧ x ≤ v) :
    7*h r i ≤ h r s - h r v := by
  rcases hz with h0|⟨ix,xv⟩
  · rw [h_zero (show i<r by omega),mul_zero]
    exact sub_nonneg.mpr (h_mono _ (by omega))
  rw [ix]
  have power : 8*x.choose r ≤ (2*x).choose r :=
    (Nat.mul_le_mul_right _ (show 8 ≤ 2^r from Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hr)).trans
      (choose_low x r)
  have p : 8 * h r x ≤ h r (2*x) := by unfold h; exact_mod_cast power
  have d := shift_mono (show 1 ≤ r by omega) xv x
  rw [← two_mul,← sv] at d
  linarith only [d,p]

lemma correction (hr : 3 ≤ r) (ctl : Control r k p c)
    (sk : s ≤ k) (size : s=t+p) (hs : r ≤ s) (hu : 2*u<t) (cx : c < u)
    (sv : s=v+x) (pv : p ≤ v) (hx : 0<x) (hz : i=0 ∨ i=x ∧ x≤v) :
    let d := c * (h r s - h r v - h r i) - (u:ℝ)*(change r p s - change r p v)
    0 ≤ d ∧ (0<p → 0<d) := by
  have st : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have ur : 0<(u:ℝ) := ctl.1.trans_lt cx
  have rc : (3:ℝ)≤r := by exact_mod_cast hr
  have ut : 2*(u:ℝ)<s := by exact_mod_cast (show 2*u<s by omega)
  have z := active_bound hr ctl sk size hs hu cx
  have zz : 6*(u:ℝ)*(c+p)≤5*s*c := by
    linarith only [mul_le_mul_of_nonneg_right ut.le ctl.1,z,
       mul_le_mul_of_nonneg_right rc (mul_nonneg ur.le (Nat.cast_nonneg (α := ℝ) p))]
  have left := control_change ctl sk (show p≤ s by omega)
  have right := change_ratio (show 1 ≤ r by omega) pv (show v≤ s by omega)
  have ts : 0 < h r s := hpos hs
  have hi : h r v < h r s := by
    have hi := h_succ (show 1 ≤ r by omega) (s-1)
    rw [Nat.sub_add_cancel (show 1≤ s by omega)] at hi
    linarith only [h_mono r (show v≤ s-1 by omega), hi,
        hpos (show r-1≤ s-1 by omega)]
  have l : 6*(u:ℝ)*(change r p s - change r p v) ≤ 5*c*(h r s-h r v) := by
    apply le_of_mul_le_mul_left _ (mul_pos st ts)
    linarith only [mul_le_mul_of_nonneg_left right
      (show 0 ≤ 6*(u:ℝ)*s by positivity),
      mul_le_mul_of_nonneg_left left (mul_nonneg
         (show (0:ℝ)≤6*u by positivity) (sub_nonneg.mpr hi.le)),
      mul_le_mul_of_nonneg_right zz (mul_nonneg ts.le (sub_nonneg.mpr hi.le))]
  have keep := mul_le_mul_of_nonneg_left (retain hr sv hz) ctl.1
  dsimp only
  constructor
  · linarith only [keep,l,mul_nonneg ctl.1 (sub_nonneg.mpr hi.le)]
  · intro pp
    have cp : 0<c := pos_of_mul_pos_right
       (lt_of_lt_of_le (show 0 < (u:ℝ)*r*p by positivity) z) st.le
    linarith only [keep,l,mul_pos cp (sub_pos.mpr hi)]


end MaderWindow.Tariff
end
end

-- TariffMerge
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

variable {v : ℕ} {c Z Q Q' F F' P I G G' : ℝ}

lemma single_allow (hr : 3 ≤ r) (hu : 2*u ≤ s) (sv : v+x=s)
    (ha : x≤a) (cost : h r a - h r (a-x) ≤ Q)
    (lo : Q ≤ F) (hi : I ≤ h r x) :
    (u:ℝ)*(I+gap r x (a-x)) ≤
      (x:ℝ)*F + c*h r 0 + ((v:ℝ)-u)*Q := by
  have nn : 0 ≤ Q := (sub_nonneg.mpr (h_mono _ (Nat.sub_le _ _))).trans cost
  have uv : 2*(u:ℝ) ≤ s := by exact_mod_cast hu
  have vv : (v:ℝ)+x=s := by exact_mod_cast sv
  have z : I+gap r x (a-x) ≤ Q := by
    unfold gap
    rw [Nat.add_sub_of_le ha]
    linarith only [hi,cost]
  rw [h_zero (show 0 < r by omega)]
  rw [← vv] at uv
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) x),
    mul_le_mul_of_nonneg_right uv nn]

lemma pair_allow (hr : 3 ≤ r) (hu : 2*u ≤ s) (sv : v+x=s) (xv : x≤v)
    (cost : gap r x (a-x) ≤ Q) (cost' : gap r x (a-x) ≤ Q')
    (lo : F'+Q' ≤ F)
    (hi : (u:ℝ)*I ≤ (x:ℝ)*F' + c*h r x) :
    (u:ℝ)*(I+gap r x (a-x)) ≤
      (x:ℝ)*F + c*h r x + ((v:ℝ)-u)*Q := by
  have uv : 2*(u:ℝ) ≤ s := by exact_mod_cast hu
  have vv : (v:ℝ)+x=s := by exact_mod_cast sv
  have pv : (u:ℝ) ≤ v := by exact_mod_cast (show u≤v by omega)
  rw [← vv] at uv
  have m := mul_le_mul_of_nonneg_right uv (shift_nn (show 1≤r by omega) x (a-x))
  linarith only [hi,m,
    mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr pv),
    mul_le_mul_of_nonneg_left (show F'+gap r x (a-x)≤F by linarith only [lo,cost'])
       (Nat.cast_nonneg (α:=ℝ) x)]

lemma combine (hr : 3 ≤ r) (ctl : Control r k p c)
    (sk : s ≤ k) (size : s=t+p) (hs : r ≤ s) (hu : 2*u<t) (cx : c < u)
    (sv : v+x=s) (pv : p ≤ v) (hx : 0<x) (hz : i=0 ∨ i=x ∧ x≤v)
    (gain : G ≤ G' + I + Z + Q + (change r p s-change r p v))
    (fee : F'+Q ≤ F)
    (allow : (u:ℝ)*(I+Z) ≤ (x:ℝ)*F + c*h r i + ((v:ℝ)-u)*Q)
    (ih : (u:ℝ)*G' ≤ (v:ℝ)*F' + c*h r v) :
    (u:ℝ)*G ≤ (s:ℝ)*F + c*h r s ∧
    ((p=0 → (u:ℝ)*G' < (v:ℝ)*F' + c*h r v) →
         (u:ℝ)*G < (s:ℝ)*F + c*h r s) := by
  have m := correction hr ctl sk size hs hu cx sv.symm pv hx hz
  dsimp only at m
  have g := mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) u)
  have l := mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α:=ℝ) v)
  have d : (v:ℝ)+x=s := by exact_mod_cast sv
  have e := congrArg (fun z : ℝ => z*F) d
  constructor
  · linarith only [g,l,allow,ih,e,m.1]
  intro h0
  rcases Nat.eq_zero_or_pos p with pp|pp
  · linarith only [g,l,allow,h0 pp,e,m.1]
  · linarith only [g,l,allow,ih,e,m.2 pp]



end MaderWindow.Tariff
end
end

-- TariffAverage
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

variable {c G F : ℝ} {v : ℕ}

/-- An averaging inequality in real scalars, after removing the common
factor h(r,s-a)/(s-a) from the term involving the smaller correction. -/
lemma avg_core {d e C H J S V A I U Z : ℝ}
    (va : S=V+A) (ia : I≤A) (st : 0<S) (vt : 0<V) (ht : 0<H) (jt : 0≤J)
    (gg : 0≤G) (gL : U*G ≥ S*F+C*(S*H))
    (av : (V*(1-(V*J)/(S*H))+(U-I)*((V*J)/(S*H)))*G ≤
       V*(F+d-e+Z)+C*(V*J)) (en : 0 ≤ e) :
    (S-U)*(H-J)*G ≤ S*H*(d+Z-C*(H-J)) := by
  have lit := mul_le_mul_of_nonneg_left av (mul_pos st ht).le
  have mv : S*H*(V*J/(S*H))=V*J := mul_div_cancel₀ _ (mul_pos st ht).ne'
  have ma : S*H*(1-V*J/(S*H)) = S*H-V*J := by
    rw [mul_sub,mul_one,mv]
  have ia' := mul_nonneg (sub_nonneg.mpr ia) (mul_nonneg jt gg)
  have l : (S*H-V*J+(U-I)*J)*G ≤ S*H*(F+d+Z+C*J) := by
    apply le_of_mul_le_mul_left _ vt
    linarith only [lit,congrArg (fun z : ℝ => V*z*G) ma,
      congrArg (fun z : ℝ => (U-I)*z*G) mv,
      mul_nonneg (mul_pos st ht).le (mul_nonneg vt.le en)]
  rw [show S*H-V*J+(U-I)*J=(S-U)*(H-J)+U*H+(A-I)*J by rw [va]; ring] at l
  linarith only [l,ia',mul_le_mul_of_nonneg_left gL ht.le]

lemma positive_cross (hr : 2 ≤ r) (ab : a ≤ b) (ap : 0<a) (rt : r≤a+b) :
    0 < gap r a b ∧ ((a:ℝ)+b)*h r a ≤ (a:ℝ)*gap r a b := by
  have hp := gap_basic hr a b
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have ar : (a:ℝ) ≤ b := by exact_mod_cast ab
  have r2 : (2:ℝ)≤r := by exact_mod_cast hr
  have r1 : 1 ≤ r := by omega
  constructor
  · rcases lt_or_ge b r with lt|le
    · unfold gap
      rw [h_zero (show a<r by omega),h_zero lt,sub_zero,sub_zero]
      exact hpos rt
    rw [gs]
    exact (mul_pos (Nat.cast_pos.mpr ap) (hpos (show r-1≤b by omega))).trans_le
      (gap_basic hr b a)
  have coeff : (a:ℝ)+b ≤ (r:ℝ)*b := by
    linarith only [ar,mul_le_mul_of_nonneg_right r2 bp.le]
  have n : (r:ℝ)*h r a ≤ (a:ℝ)*h (r-1) a := by
    linarith only [rank r1 a,mul_nonneg
      (show 0≤(r:ℝ)-1 by linarith only [r2]) (hnn (r-1) a)]
  linarith only [mul_le_mul_of_nonneg_right coeff (hnn r a),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left n bp.le]

lemma avg_pay {d H J S V A T U : ℝ}
    (hp : 0<S) (hu : 0<U) (hh : 0<H) (ha : 0<A) (ht : T ≤ S)
    (hu' : 2*U<T) (hf : 0<F) (hv : V+A=S)
    (sl : S*J ≤ V*H) (pay : T*d ≤ A*F) :
    U*H*d < (S-U)*(H-J)*F := by
  have tt : 0<T := by linarith
  have m : U*S < (S-U)*T := by
    linarith only [mul_lt_mul_of_pos_left hu' hp,
      mul_le_mul_of_nonneg_left ht hu.le]
  have q : A*H ≤ S*(H-J) := by
    linarith only [sl,congrArg (fun z : ℝ => z*H) hv]
  apply lt_of_mul_lt_mul_left _ (mul_pos hp tt).le
  linarith only [mul_le_mul_of_nonneg_left pay
      (mul_nonneg (mul_nonneg hp.le hu.le) hh.le),
    mul_lt_mul_of_pos_right m (mul_pos hh (mul_pos ha hf)),
    mul_le_mul_of_nonneg_right q
      (mul_nonneg (mul_nonneg (show 0≤S-U by linarith) tt.le) hf.le)]

lemma avg_contra {d H J S U Z C P : ℝ}
    (hs : 0<S) (hu : 0<U) (hh : 0<H) (jh : J ≤ H)
    (gL : U*G ≥ S*F+C*(S*H))
    (coeff : U*P ≤ S*C)
    (chg : Z ≤ P*(H-J))
    (pay : U*H*d < (S-U)*(H-J)*F)
    (av : (S-U)*(H-J)*G ≤ S*H*(d+Z-C*(H-J))) (us : U≤S) : False := by
  have c₁ := mul_le_mul_of_nonneg_left gL (mul_nonneg (sub_nonneg.mpr us) (sub_nonneg.mpr jh))
  have c₂ := mul_le_mul_of_nonneg_left av hu.le
  have c₃ := mul_le_mul_of_nonneg_left chg (mul_nonneg (mul_pos hs hh).le hu.le)
  have c₄ := mul_le_mul_of_nonneg_left coeff (mul_nonneg (mul_pos hs hh).le (sub_nonneg.mpr jh))
  linarith only [c₁,c₂,c₃,c₄,mul_lt_mul_of_pos_left pay hs]



end MaderWindow.Tariff
end
end

-- TariffResize
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

variable {v : ℕ} {c G F : ℝ}

lemma avg_resize (hr : 3 ≤ r) (ctl : Control r k p c)
    (sk : s ≤ k) (size : s=t+p) (hs : r ≤ s) (hu : 2*u<t) (cx : c < u)
    (sv : v+a=s) (ap : 0<a) (ab : a ≤ b) (atb : a+b=t) (ia : i ≤ a)
    (gg : 0≤G) (hf : gap r a b ≤ F)
    (av : ((v:ℝ)*(1-h r v/h r s)+((u:ℝ)-i)*(h r v/h r s))*G ≤
      (v:ℝ)*(F+h r a-h r i+(change r p s - change r p v))+c*h r v) :
    (u:ℝ)*G < (s:ℝ)*F + c*h r s := by
  have st : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have vt : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have up : (0:ℝ)<u := ctl.1.trans_lt cx
  have ht : (0:ℝ)<rate r s := div_pos (hpos hs) st
  have aa : (0:ℝ)<a := Nat.cast_pos.mpr ap
  have hs' : (t:ℝ) ≤ s := by exact_mod_cast (show t ≤ s by omega)
  have hu' : 2*(u:ℝ) < t := by exact_mod_cast hu
  have hvs : (v:ℝ) + a = s := by exact_mod_cast sv
  have ia' : (i:ℝ) ≤ a := by exact_mod_cast ia
  have h2 : 2 ≤ r := by omega
  have h1 : 1 ≤ r := by omega
  have tr : r ≤ t := by
    by_contra! h
    have t0 := ctl.2 s sk t (by omega) size.le
    rw [h_zero h,mul_zero] at t0
    exact (not_lt.mpr t0) (mul_pos (sub_pos.mpr (show c<(t:ℝ) by linarith)) (hpos hs))
  have ⟨gp,hx⟩ := positive_cross h2 ab ap (by omega : r≤a+b)
  have tail : (t:ℝ)*h r a ≤ (a:ℝ)*F := by
    rw [← atb,Nat.cast_add]
    exact hx.trans (mul_le_mul_of_nonneg_left hf aa.le)
  have py := avg_pay st up ht aa hs' hu' (gp.trans_le hf) hvs
    (rate_proportion h2 (by omega : v ≤ s)) tail
  by_contra! fail
  rw [← rate_mul h1 s] at fail
  rw [← rate_mul h1 v,← rate_mul h1 s] at av
  have z := avg_core hvs.symm ia' st vt ht (rate_nn r v) gg fail av (hnn r i)
  have ac : (u:ℝ)*((r:ℝ)*p) ≤ (s:ℝ)*c := by
    rw [← mul_assoc]
    exact active_bound hr ctl sk size hs hu cx
  exact avg_contra st up ht (rate_mono h2 (by omega : v ≤ s)) fail ac
    (change_bound hr p (by omega : v≤ s)) py z (by linarith)



end MaderWindow.Tariff
end
end

-- TariffFrame
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D V T : Finset (Fin n)} {E : Finset (Finset (Fin n))}

private lemma fee_count {X Y Z : Finset (Finset (Fin n))} (dx : Disjoint X Y)
    (xz : X ⊆ Z) (yz : Y ⊆ Z) :
    (X.card : ℝ) + (Y.card : ℝ) ≤ Z.card := by
  have q := card_le_card (union_subset xz yz)
  rw [card_union_of_disjoint dx] at q
  exact_mod_cast q

private lemma joint_loss (SU : U ⊆ S) :
    ((absent r E S U).card : ℝ) = h r S.card - gain r E S - h r U.card + gain r E U := by
  have sub : U.powersetCard r \ E ⊆ S.powersetCard r \ E := by
    intro e he
    exact mem_sdiff.mpr ⟨powersetCard_mono SU (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  have eq : (S.powersetCard r \ E) \ (U.powersetCard r \ E) = absent r E S U := by
    ext e
    simp only [mem_sdiff,absent]
    tauto
  have w := card_sdiff_add_card_eq_card sub
  rw [eq] at w
  have q := card_sdiff_add_card_inter (S.powersetCard r) E
  have z := card_sdiff_add_card_inter (U.powersetCard r) E
  rw [card_powersetCard] at q z
  unfold gain h
  have ww := congrArg (fun x : ℕ => (x : ℝ)) w
  have qq := congrArg (fun x : ℕ => (x : ℝ)) q
  have zz := congrArg (fun x : ℕ => (x : ℝ)) z
  push_cast at ww qq zz
  linarith only [ww,qq,zz]

/-- Double count incidences with all b-subsets, allowing either sign of the multiplier. -/
private lemma edge_mean (rs : r ≤ S.card) (bs : b ≤ S.card) (w : ℝ) :
    ∃ V ⊆ S, V.card = b ∧ w * (h r b / h r S.card * gain r E S) ≤ w * gain r E V := by
  have hn : (S.powersetCard b).Nonempty := card_pos.mp (by
    rw [card_powersetCard]
    exact Nat.choose_pos bs)
  by_cases rb : r ≤ b
  · let H := S.powersetCard r ∩ E
    let f := fun V : Finset (Fin n) => (V.powersetCard r ∩ E).card
    have cnt : (∑ V ∈ S.powersetCard b, f V) =
        H.card * (S.card - r).choose (b-r) := by
      let rel := fun V e : Finset (Fin n) => e ⊆ V
      calc
        _ = ∑ V ∈ S.powersetCard b, (H.bipartiteAbove rel V).card := by
          apply sum_congr rfl
          intro V hV
          have hs := (mem_powersetCard.mp hV).1
          unfold f
          congr 1
          ext e
          simp only [H,mem_bipartiteAbove,rel,mem_inter,mem_powersetCard]
          exact ⟨fun z => ⟨⟨⟨z.1.1.trans hs,z.1.2⟩,z.2⟩,z.1.1⟩,
            fun z => ⟨⟨z.2,z.1.1.2⟩,z.1.2⟩⟩
        _ = ∑ _e ∈ H, (S.card-r).choose (b-r) := by
          rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
          apply sum_congr rfl
          intro e he
          obtain ⟨he,ec⟩ := mem_powersetCard.mp (mem_inter.mp he).1
          exact (card_filter_powersetCard_subset e S b he (ec ▸ rb)).trans (by rw [ec])
        _ = _ := by rw [sum_const,smul_eq_mul]
    have avg : (∑ V ∈ S.powersetCard b, f V * S.card.choose r) =
        ∑ _V ∈ S.powersetCard b, b.choose r * H.card := by
      rw [← sum_mul,cnt,sum_const,smul_eq_mul,card_powersetCard,← mul_assoc, Nat.choose_mul rb]
      ring
    have avgR : (∑ _V ∈ S.powersetCard b, h r b / h r S.card * gain r E S) =
        ∑ V ∈ S.powersetCard b, gain r E V := by
      simp_rw [div_mul_eq_mul_div]
      rw [← sum_div,div_eq_iff (show h r S.card ≠ 0 by
        exact ne_of_gt (by unfold h; exact_mod_cast Nat.choose_pos rs)),sum_mul]
      unfold h gain
      exact_mod_cast avg.symm
    have avgW : (∑ _V ∈ S.powersetCard b, w * (h r b / h r S.card * gain r E S)) ≤
        ∑ V ∈ S.powersetCard b, w * gain r E V := by
      rw [← mul_sum,avgR,mul_sum]
    obtain ⟨V,hV,hg⟩ := exists_le_of_sum_le hn avgW
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hV
    exact ⟨V,sub,sz,hg⟩
  · obtain ⟨V,hV⟩ := hn
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hV
    refine ⟨V,sub,sz,?_⟩
    have hc := card_le_card (inter_subset_left (s₁ := V.powersetCard r) (s₂ := E))
    rw [card_powersetCard,sz,Nat.choose_eq_zero_of_lt (lt_of_not_ge rb)] at hc
    simp [h,gain,Nat.choose_eq_zero_of_lt (lt_of_not_ge rb),Nat.eq_zero_of_le_zero hc]

private lemma fee_trim (hr : 0 < r) (f : Frame k W D A B E)
    (vw : V ⊆ W) (vs : V ∩ S ⊆ T) (dh : Disjoint V (S ∩ A)) :
    fee r E V T U + pay r A.card B.card (S ∩ A).card (S ∩ B).card ≤ fee r E W S U := by
  have sub : absent r E V T ⊆ absent r E W S := by
    intro e he
    obtain ⟨ev,sz,et,en⟩ := mem_absent.mp he
    exact mem_absent.mpr ⟨ev.trans vw,sz,fun es => et ((subset_inter ev es).trans vs),en⟩
  have inc : absent r E V T ∩ forced r A B S ⊆ cross r (A \ S) B := by
    intro e he
    have ev := (mem_absent.mp (mem_inter.mp he).1).1
    obtain ⟨eab,sz,ea,eb,_⟩ := mem_forced.mp (mem_inter.mp he).2
    refine mem_cross.mpr ⟨?_,sz,fun h => ea (h.trans sdiff_subset),eb⟩
    intro v hv
    rcases mem_union.mp (eab hv) with ha|hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,fun hs =>
        disjoint_left.mp dh (ev hv) (mem_inter.mpr ⟨hs,ha⟩)⟩)
    exact mem_union_right _ hb
  have q := card_le_card (union_subset sub f.sub_forced)
  have cnt := Nat.add_le_add q (card_le_card inc)
  rw [card_union_add_card_inter] at cnt
  have c := Nat.cast_le (α:=ℝ) |>.mpr cnt
  push_cast at c
  rw [forced_card hr f.apart,cross_card hr (f.apart.mono_left sdiff_subset),
      card_sdiff] at c
  unfold fee pay gap h
  linarith only [c]

lemma fee_remove (hr : 0 < r) (f : Frame k W D A B E) (_ss : S ⊆ W)
    (_hu : U ⊆ W \ S) :
    fee r E (W \ (S ∩ A)) (S \ A) U +
      pay r A.card B.card (S ∩ A).card (S ∩ B).card ≤ fee r E W S U := by
  apply fee_trim hr f sdiff_subset
  · intro i hi
    obtain ⟨hv,hs⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hs,fun ha => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hs,ha⟩)⟩
  · exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

lemma fee_keep (hr : 0 < r) (f : Frame k W D A B E) (_ss : S ⊆ W)
    (_hu : U ⊆ W \ S) :
    fee r E (W \ (S \ A)) (S ∩ A) U +
      pay r B.card A.card (S ∩ B).card (S ∩ A).card ≤ fee r E W S U := by
  apply fee_trim hr f.swap sdiff_subset
  · intro i hi
    obtain ⟨hv,hs⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hs,Classical.byContradiction fun ha => (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨hs,ha⟩)⟩
  · apply disjoint_left.mpr
    intro i hi h
    obtain ⟨hs,hb⟩ := mem_inter.mp h
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨hs,fun ha => disjoint_left.mp f.apart ha hb⟩)

lemma gain_remove (hr : 0 < r) (f : Frame k W D A B E) (_ss : S ⊆ W)
    (sz : S.card = A.card + B.card + p) :
    gain r E S ≤ gain r E (S \ A) + gain r E (S ∩ A) +
      gap r (S ∩ A).card (A.card - (S ∩ A).card) +
      pay r A.card B.card (S ∩ A).card (S ∩ B).card +
      (change r p S.card - change r p (S.card - (S ∩ A).card)) := by
  have sx : (S ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have cm : cross r (S ∩ A) (S ∩ B) ⊆ absent r E S (S \ A) := by
    intro e he
    obtain ⟨es,ec,na,nb⟩ := mem_cross.mp he
    have h : e ⊆ S := es.trans (union_subset inter_subset_left inter_subset_left)
    refine mem_absent.mpr ⟨h,ec,fun va => nb ?_,fun ve => ?_⟩
    · intro i hi
      exact (mem_union.mp (es hi)).resolve_left (fun a => (mem_sdiff.mp (va hi)).2 (mem_inter.mp a).2)
    · have hs : e ⊆ A ∪ B := es.trans (union_subset_union inter_subset_right inter_subset_right)
      exact (f.edges e ve hs).elim (fun a => na (subset_inter h a)) (fun b => nb (subset_inter h b))
  have xm : (S ∩ A).powersetCard r \ E ⊆ absent r E S (S \ A) := by
    intro e he
    obtain ⟨em,ve⟩ := mem_sdiff.mp he
    obtain ⟨es,ec⟩ := mem_powersetCard.mp em
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
    exact mem_absent.mpr ⟨es.trans inter_subset_left,ec,fun va =>
      (mem_sdiff.mp (va hv)).2 (mem_inter.mp (es hv)).2,ve⟩
  have d : Disjoint (cross r (S ∩ A) (S ∩ B)) ((S ∩ A).powersetCard r \ E) := by
    exact disjoint_left.mpr fun e he hf => (mem_cross.mp he).2.2.1
      (mem_powersetCard.mp (mem_sdiff.mp hf).1).1
  have cnt := fee_count d cm xm
  rw [joint_loss sdiff_subset,cross_card hr (f.apart.mono inter_subset_right inter_subset_right),
      card_sdiff (t:=S),inter_comm A S] at cnt
  have q := card_sdiff_add_card_inter ((S ∩ A).powersetCard r) E
  rw [card_powersetCard] at q
  have y := congrArg (fun x : ℕ => (x : ℝ)) q
  push_cast at y
  have w1 : S.card - p = A.card + B.card := by omega
  have w2 : S.card - (S ∩ A).card - p = A.card - (S ∩ A).card + B.card := by omega
  unfold gap pay change
  unfold gap
  rw [Nat.add_sub_of_le sx,w1,w2]
  unfold h gain at cnt ⊢
  linarith only [cnt,y]

private lemma mix_cost (hr : 0 < r) (f : Frame k W D A B E) (U : Finset (Fin n)) :
    gain r E (U \ A) + h r (U ∩ A).card + gap r A.card B.card +
      (((W \ A).powersetCard r \ E).card : ℝ) ≤
    gain r E U + ((W.powersetCard r \ E).card : ℝ) := by
  have wa : A ⊆ W := subset_union_right.trans f.child_sub
  have hi : (U ∩ A).powersetCard r \ E ⊆ W.powersetCard r \ E := by
    intro e he
    exact mem_sdiff.mpr ⟨powersetCard_mono (inter_subset_right.trans wa) (mem_sdiff.mp he).1,
      (mem_sdiff.mp he).2⟩
  have ha : (W \ A).powersetCard r \ E ⊆ W.powersetCard r \ E := by
    intro e he
    exact mem_sdiff.mpr ⟨powersetCard_mono sdiff_subset (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  have hc : cross r A B ⊆ W.powersetCard r \ E := by
    intro e he
    obtain ⟨es,ec,na,nb⟩ := mem_cross.mp he
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨es.trans (by rw [f.cover]; exact subset_union_right),
      ec⟩,fun ve => (f.edges e ve es).elim na nb⟩
  have sep (e V : Finset (Fin n)) (h : e ∈ (U ∩ A).powersetCard r)
      (hv : e ∈ (V \ A).powersetCard r) : False := by
    obtain ⟨es,ec⟩ := mem_powersetCard.mp h
    obtain ⟨v,ev⟩ := card_pos.mp (show 0 < e.card by omega)
    exact (mem_sdiff.mp ((mem_powersetCard.mp hv).1 ev)).2 (mem_inter.mp (es ev)).2
  have d : Disjoint ((U ∩ A).powersetCard r \ E) ((W \ A).powersetCard r \ E) :=
    disjoint_left.mpr fun e he hv => sep e W (mem_sdiff.mp he).1 (mem_sdiff.mp hv).1
  have dc : Disjoint (cross r A B)
      (((U ∩ A).powersetCard r \ E) ∪ ((W \ A).powersetCard r \ E)) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨es,_,na,nb⟩ := mem_cross.mp he
    rcases mem_union.mp hf with h|h
    · exact na ((mem_powersetCard.mp (mem_sdiff.mp h).1).1.trans inter_subset_right)
    · apply nb
      intro i ei
      exact (mem_union.mp (es ei)).resolve_left
        (mem_sdiff.mp ((mem_powersetCard.mp (mem_sdiff.mp h).1).1 ei)).2
  have cnt := fee_count dc hc (union_subset hi ha)
  rw [cross_card hr f.apart,card_union_of_disjoint d,Nat.cast_add] at cnt
  have ed : Disjoint ((U ∩ A).powersetCard r ∩ E) ((U \ A).powersetCard r ∩ E) :=
    disjoint_left.mpr fun e he hv => sep e U (mem_inter.mp he).1 (mem_inter.mp hv).1
  have ge := fee_count ed
    (inter_subset_inter (powersetCard_mono inter_subset_left) (Subset.refl E) :
      (U ∩ A).powersetCard r ∩ E ⊆ U.powersetCard r ∩ E)
    (inter_subset_inter (powersetCard_mono sdiff_subset) (Subset.refl E))
  have q := card_sdiff_add_card_inter ((U ∩ A).powersetCard r) E
  rw [card_powersetCard] at q
  have y := congrArg (fun x : ℕ => (x : ℝ)) q
  push_cast at y
  unfold gain gap h
  linarith only [cnt,ge,y]

lemma avg_lower (hr : 0 < r) (f : Frame k W D A B E) (_ss : S ⊆ W)
    (_hu : U ⊆ W \ S) (hx : (S ∩ A).card = 0) :
    gap r A.card B.card ≤ fee r E W S U := by
  have c := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (f.sub_forced (r:=r) (U:=S)))
  rw [forced_card hr f.apart,hx,zero_add,Nat.choose_eq_zero_of_lt hr,Nat.cast_zero] at c
  unfold fee gap h gain
  linarith only [c,Nat.cast_nonneg (α:=ℝ) (U.powersetCard r ∩ E).card]

lemma avg_fee (hr : 0 < r) (f : Frame k W D A B E) (ss : S ⊆ W)
    (_hu : U ⊆ W \ S) (sz : S.card = A.card + B.card + p)
    (hx : (S ∩ A).card = 0) (_ab : A.card ≤ B.card)
    (hs : r ≤ S.card) (c : ℝ)
    (ih : ∀ V ⊆ S, V.card = S.card - A.card →
       (↑(U \ A).card : ℝ) * gain r E V ≤
         (V.card:ℝ) * fee r E (W \ A) V (U \ A) + c * h r V.card) :
    let i := (U ∩ A).card
    let v := S.card - A.card
    let η := h r v / h r S.card
    ((v:ℝ)*(1-η) + ((U.card:ℝ)-i)*η)*gain r E S ≤
       (v:ℝ) * (fee r E W S U + h r A.card - h r i +
          (change r p S.card - change r p v)) + c * h r v := by
  let v := S.card - A.card
  obtain ⟨V,vs,szV,mean⟩ := edge_mean (E:=E) hs (Nat.sub_le S.card A.card)
    (((U \ A).card : ℝ) - (v : ℝ))
  have va : V ⊆ W \ A := by
    intro i hi
    exact mem_sdiff.mpr ⟨ss (vs hi),fun ha =>
      notMem_empty i ((card_eq_zero.mp hx) ▸ (mem_inter.mpr ⟨vs hi,ha⟩ : i ∈ S ∩ A))⟩
  have money : fee r E (W \ A) V (U \ A) ≤
      fee r E W S U + h r A.card - h r (U ∩ A).card +
       (change r p S.card - change r p v) - gain r E S + gain r E V := by
    have h₁ : S.card - p = A.card + B.card := by omega
    have h₂ : v - p = B.card := by unfold v; omega
    have split (J T : Finset (Fin n)) (sub : T ⊆ J) :
        ((absent r E J T).card : ℝ) =
        ((J.powersetCard r \ E).card : ℝ) - h r T.card + gain r E T := by
      rw [joint_loss sub]
      have eq := card_sdiff_add_card_inter (J.powersetCard r) E
      rw [card_powersetCard] at eq
      have y := congrArg (fun x : ℕ => (x : ℝ)) eq
      push_cast at y
      unfold h gain
      linarith only [y]
    unfold fee change
    rw [split _ _ va,split _ _ ss,h₁,h₂,show V.card = v from szV]
    have m := mix_cost hr f U
    unfold gap at m
    linarith only [m]
  have w := ih V vs szV
  rw [show V.card = v from szV] at w
  have e : ((U \ A).card : ℝ) = (U.card : ℝ) - (U ∩ A).card := by
    have z := congrArg (fun x : ℕ => (x : ℝ)) (card_sdiff_add_card_inter U A)
    push_cast at z
    linarith only [z]
  have inc := mul_le_mul_of_nonneg_left money (Nat.cast_nonneg (α:=ℝ) v)
  dsimp only
  rw [← e]
  change ((v:ℝ)*(1-h r v / h r S.card) + ((U \ A).card:ℝ)*(h r v / h r S.card))*_ ≤ _
  linarith only [w,inc,mean]


end MaderWindow.Tariff
end
end

-- TariffSmall
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

variable {c : ℝ}
def Children (k p r : ℕ) (c : ℝ) (E : Finset (Finset (Fin n))) (W S : Finset (Fin n)) : Prop :=
  ∀ {V T J}, V ⊆ W → T ⊆ V → J ⊆ V \ T →
    0 < T.card → T.card < S.card → V.card + p = k + T.card → Fine k p r c E V T J

lemma avg_step (hr : 3 ≤ r) (ctl : Control r k p c) (f : Frame k W D A B E)
    (ss : S ⊆ W) (hu : U ⊆ W \ S) (sk : S.card ≤ k) (sz : S.card=A.card+B.card+p)
    (hs : r ≤ S.card) (tu : 2*U.card<A.card+B.card) (cx : c<U.card)
    (ih : Children k p r c E W S) (xa : (S ∩ A).card = 0) (ab : A.card ≤ B.card) :
    Fine k p r c E W S U := by
  have rp : 0<r := by omega
  have ap := f.left
  have bp := f.right
  have h : ∀ T ⊆ S, T.card = S.card - A.card →
       (↑(U \ A).card : ℝ) * gain r E T ≤
         (T.card:ℝ) * fee r E (W \ A) T (U \ A) + c * h r T.card := by
    intro T ts size
    have aw : A ⊆ W := (show A ⊆ D ∪ A from subset_union_right).trans f.child_sub
    have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp xa)
    have tw : T ⊆ W \ A := by
      intro a ha
      exact mem_sdiff.mpr ⟨ss (ts ha),disjoint_left.mp dis (ts ha)⟩
    have u1 : U \ A ⊆ (W \ A) \ T := by
      intro a ha
      obtain ⟨a₁,a₂⟩ := mem_sdiff.mp ha
      obtain ⟨a₃,a₄⟩ := mem_sdiff.mp (hu a₁)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a₃,a₂⟩,fun g => a₄ (ts g)⟩
    have ew := card_sdiff_add_card_eq_card aw
    have cf := f.add
    exact (ih sdiff_subset tw u1 (by omega) (by omega) (by omega)).1
  have av := avg_fee rp f ss hu sz xa ab hs c h
  dsimp only at av
  have z := avg_resize hr ctl sk sz hs tu cx
    (show S.card-A.card + A.card=S.card by omega) ap ab rfl
    (card_le_card (show U ∩ A ⊆ A from inter_subset_right))
    (gain_nn E S r) (avg_lower rp f ss hu xa) av
  exact ⟨z.le,fun _ _ => z⟩

lemma charge_step (hr : 3 ≤ r) (ctl : Control r k p c) (f : Frame k W D A B E)
    (ss : S ⊆ W) (hu : U ⊆ W \ S) (sk : S.card ≤ k) (sz : S.card=A.card+B.card+p)
    (hs : r ≤ S.card) (tu : 2*U.card<A.card+B.card) (cx : c<U.card)
    (ih : Children k p r c E W S) (xa : 0<(S ∩ A).card)
    (test : h r A.card - h r (A.card-(S ∩ A).card) ≤
        pay r A.card B.card (S ∩ A).card (S ∩ B).card ∨
      ((S ∩ A).card ≤ (S ∩ B).card ∧
        gap r (S ∩ A).card (A.card - (S ∩ A).card) ≤
          pay r A.card B.card (S ∩ A).card (S ∩ B).card ∧
        gap r (S ∩ A).card (A.card - (S ∩ A).card) ≤
          pay r B.card A.card (S ∩ B).card (S ∩ A).card)) :
    Fine k p r c E W S U := by
  have rp : 0<r := by omega
  have fp := f.add
  have bp := f.right
  have xq := card_le_card (show S ∩ A ⊆ A from inter_subset_right)
  have yq := card_le_card (show S ∩ B ⊆ B from inter_subset_right)
  have eq : (S \ A).card + (S ∩ A).card = S.card := card_sdiff_add_card_inter S A
  have win := card_sdiff_add_card_eq_card (show S ∩ A ⊆ W from inter_subset_left.trans ss)
  have hs1 : S \ A ⊆ W \ (S ∩ A) := by
    intro a ha
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨ss a₁,fun h => a₂ (mem_inter.mp h).2⟩
  have hu1 : U ⊆ (W \ (S ∩ A)) \ (S \ A) := by
    intro a ha
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp (hu ha)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a₁,fun h => a₂ (mem_inter.mp h).1⟩,
      fun h => a₂ (mem_sdiff.mp h).1⟩
  have rem := ih sdiff_subset hs1 hu1 (by omega) (by omega) (by omega)
  have gm := gain_remove rp f ss sz
  rw [show S.card-(S ∩ A).card = (S \ A).card by omega] at gm
  have fm := fee_remove rp f ss hu
  have use_fit (i : ℕ) (hz : i=0 ∨ i=(S ∩ A).card ∧ (S ∩ A).card ≤ (S \ A).card)
      (fit : (U.card:ℝ)*(gain r E (S ∩ A)+gap r (S ∩ A).card (A.card-(S ∩ A).card)) ≤
        ((S ∩ A).card:ℝ)*fee r E W S U + c*h r i + (((S \ A).card:ℝ)-U.card)*
           pay r A.card B.card (S ∩ A).card (S ∩ B).card) : Fine k p r c E W S U := by
    have stored := combine hr ctl sk sz hs tu cx eq (by omega) xa hz gm fm fit rem.1
    exact ⟨stored.1,fun u0 _ => stored.2 fun p0 => rem.2 u0 (Or.inl p0)⟩
  rcases test with test|⟨xy,m₁,m₂⟩
  · have lo := (gain_nn E U r).trans (fee_nn E (W \ (S ∩ A)) (S \ A) U r)
    exact use_fit 0 (Or.inl rfl)
      (single_allow hr (by omega : 2*U.card≤ S.card) eq xq test
        (by linarith only [lo,fm]) (gain_le E _ _))
  have hs2 : S ∩ A ⊆ W \ (S \ A) := by
    intro a ha
    obtain ⟨a₁,a₂⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨ss a₁,fun h => (mem_sdiff.mp h).2 a₂⟩
  have hu2 : U ⊆ (W \ (S \ A)) \ (S ∩ A) := by
    intro a ha
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp (hu ha)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a₁,fun h => a₂ (mem_sdiff.mp h).1⟩,
      fun h => a₂ (mem_inter.mp h).1⟩
  have van := card_sdiff_add_card_eq_card (show S \ A ⊆ W from sdiff_subset.trans ss)
  have ki := ih sdiff_subset hs2 hu2 xa (by omega) (by omega)
  have ord : (S ∩ A).card ≤ (S \ A).card := by omega
  exact use_fit _ (Or.inr ⟨rfl,ord⟩)
      (pair_allow hr (by omega : 2*U.card≤ S.card) eq ord m₁ m₂
        (fee_keep rp f ss hu) ki.1)



end MaderWindow.Tariff
end
end

-- TariffShort
section
noncomputable section
namespace MaderWindow.Tariff
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j : ℕ}
  {W R U S A B J D : Finset (Fin n)} {E : Finset (Finset (Fin n))}

variable {c : ℝ}
theorem bounded (hr : 3 ≤ r) (ctl : Control r k p c)
    (uniform : ∀ e ∈ E, e.card = r) (bad : Sparse k W E)
    (ss : S ⊆ W) (hu : U ⊆ W \ S) (sp : 0 < S.card) (sk : S.card ≤ k)
    (size : W.card+p=k+S.card) : Fine k p r c E W S U := by
  induction S using (measure (fun T : Finset (Fin n) => T.card)).wf.induction generalizing W U with
  | _ S ih =>
    have h2 : 2 ≤ r := by omega
    by_cases trivial : c ≥ (U.card:ℝ) ∨ S.card < r
    · exact trivial_case ctl sp trivial
    push Not at trivial
    obtain ⟨cx,hs⟩ := trivial
    by_cases su : S.card ≤ U.card+p
    · exact large_root h2 ctl uniform bad ss hu sp sk size su
    let t := S.card-p
    have e : S.card=t+p := by unfold t; omega
    have wn : W.card=k+t := by omega
    have ut : U.card<t := by omega
    by_cases tu : t ≤ 2*U.card
    · exact upper_root h2 ctl uniform bad ss hu sk wn e ut tu
    have up : 0 < U.card := Nat.cast_pos.mp (ctl.1.trans_lt cx)
    obtain ⟨D,A,B,f⟩ := frame_exists bad (by omega)
    have mem : Children k p r c E W S := by
      intro V T J vw tv jv tp ts sz
      exact ih T ts (bad.mono vw) tv jv tp (by omega) sz
    have side {A B : Finset (Fin n)} (g : Frame k W D A B E)
        (ch : Choice r A.card B.card (S ∩ A).card (S ∩ B).card) : Fine k p r c E W S U := by
      have ef := g.add
      have z : S.card=A.card+B.card+p := by omega
      have lt : 2*U.card<A.card+B.card := by omega
      rcases ch with ⟨xa,ab⟩|⟨xa,h⟩
      · exact avg_step hr ctl g ss hu sk z hs lt cx mem xa ab
      · exact charge_step hr ctl g ss hu sk z hs lt cx mem xa h
    rcases choose_arm hr (card_le_card (show S ∩ A ⊆ A from inter_subset_right))
        (card_le_card (show S ∩ B ⊆ B from inter_subset_right)) with a|b
    · exact side f a
    · exact side f.swap b

lemma top_coeff (hr : 2 ≤ r) (rk : r ≤ k) (tk : t ≤ k)
    (ph : rate r k ≤ h (r-1) t) :
    ∃ c : ℝ, Control r k (k-t) c ∧ c*h r k = (t:ℝ)*h r k-(k:ℝ)*h r t := by
  let c := ((t:ℝ)*h r k-(k:ℝ)*h r t)/h r k
  have h1 : 1 ≤ r := by omega
  have st := hpos rk
  have h0 : 0 ≤ c := by
    apply div_nonneg _ st.le
    apply sub_nonneg.mpr
    have m := mul_le_mul_of_nonneg_left (rate_mono hr tk)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) t))
    rw [mul_assoc,rate_mul h1,mul_comm (k:ℝ) (t:ℝ),mul_assoc (t:ℝ),rate_mul h1] at m
    exact m
  have eq : c*h r k = (t:ℝ)*h r k-(k:ℝ)*h r t := div_mul_cancel₀ _ st.ne'
  refine ⟨c,control hr h0 ?_,eq⟩
  intro a ak ta
  have at0 : t≤a := by omega
  have at1 : (t:ℝ)≤a := by exact_mod_cast at0
  have w := mul_le_mul_of_nonneg_left ph (sub_nonneg.mpr at1)
  have m := mul_le_mul_of_nonneg_left (w.trans (run_lo h1 at0))
    (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [m,eq,congrArg (fun v : ℝ => ((a:ℝ)-t)*v) (rate_mul h1 k)]

lemma low_coeff (hr : 2 ≤ r) (rk : r ≤ k) (bad : Sparse k W E)
    (ss : S ⊆ W) (ks : S.card=k) (hu : U ⊆ W \ S)
    (size : W.card=k+t) (ph : h (r-1) t ≤ rate r k) :
    let lhs := (U.card:ℝ)*gain r E S
    let rhs := (k:ℝ)*(fee r E W S U-h r t)+(t:ℝ)*h r k
    lhs ≤ rhs ∧ (0<gain r E U → lhs < rhs) := by
  have h1 : 1 ≤ r := by omega
  have ct := card_sdiff_add_card_eq_card ss
  have ut : U.card≤t := by have h := card_le_card hu; omega
  have ur : (U.card:ℝ)≤t := by exact_mod_cast ut
  have m := (run_hi h1 ut (Nat.le_add_right t 1)).trans
    (mul_le_mul_of_nonneg_left ph (sub_nonneg.mpr ur))
  have m1 := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) k)
  have m2 := congrArg (fun z : ℝ => ((t:ℝ)-U.card)*z) (rate_mul h1 k)
  have nf := fee_lower (E := E) h1 hu
  have h3 := mul_le_mul_of_nonneg_left nf (Nat.cast_nonneg (α:=ℝ) k)
  have g := gain_le E S r
  rw [ks] at g
  have h4 := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) U.card)
  dsimp only
  constructor
  · linarith only [m1,m2,h3,h4]
  intro pos
  obtain ⟨e,_,he,ce⟩ := gain_edge pos
  have ru := card_le_card he
  have up : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra! f
  apply flat_forbid hr bad ss ks hu pos
  · apply le_antisymm _ nf
    apply le_of_mul_le_mul_left _ kp
    linarith only [m1,m2,h4,f]
  · rw [ks]
    apply le_antisymm g
    apply le_of_mul_le_mul_left _ up
    linarith only [m1,m2,h3,f]

theorem short (hr : 3 ≤ r) (rk : r ≤ k) (uniform : ∀ e ∈ E, e.card = r)
    (bad : Sparse k W E) (size : W.card = k+t) (_ht : 0<t) (le : t≤ k)
    (sub : S ⊆ W) (ks : S.card=k) (hu : U ⊆ W \ S) :
    let lhs := (U.card:ℝ) * (S.powersetCard r ∩ E).card
    let rhs := (k:ℝ) * (((absent r E W S).card : ℝ) + (U.powersetCard r ∩ E).card - t.choose r) +
      (t:ℝ)*k.choose r
    lhs ≤ rhs ∧ (0 < (U.powersetCard r ∩ E).card → lhs < rhs) := by
  have h2 : 2 ≤ r := by omega
  have res : (U.card:ℝ)*gain r E S ≤ (k:ℝ)*(fee r E W S U-h r t)+(t:ℝ)*h r k ∧
      (0<gain r E U → (U.card:ℝ)*gain r E S <
         (k:ℝ)*(fee r E W S U-h r t)+(t:ℝ)*h r k) := by
    rcases le_total (h (r-1) t) (rate r k) with ph|ph
    · exact low_coeff h2 rk bad sub ks hu size ph
    obtain ⟨c,ctl,eq⟩ := top_coeff h2 rk le ph
    have b := bounded hr ctl uniform bad sub hu (by omega) ks.le (by omega)
    have l := b.1
    have g := fun h => b.2 h (Or.inr ks)
    rw [ks] at l g
    constructor
    · linarith only [l,eq]
    intro z
    linarith only [g z,eq]
  unfold fee gain h at res
  dsimp only
  rw [add_comm (↑(absent r E W S).card : ℝ)]
  exact ⟨res.1,fun e => res.2 (Nat.cast_pos.mpr e)⟩



end MaderWindow.Tariff
end
end
end

-- ManySlope
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

/-- Retaining the first d falling factors only improves the binomial density. -/
lemma power_choose {d : ℕ} (dr : d ≤ r) (ak : a ≤ k) :
    k^d * a.choose r ≤ a^d * k.choose r := by
  induction d generalizing r a k with
  | zero => simpa using Nat.choose_le_choose r ak
  | succ d ih =>
    by_cases small : a < r
    · rw [Nat.choose_eq_zero_of_lt small, mul_zero]
      exact Nat.zero_le _
    obtain _|r := r
    · omega
    obtain _|a := a
    · omega
    obtain _|k := k
    · omega
    have next := ih (show d ≤ r by omega) (show a ≤ k by omega)
    by_cases aa : a = 0
    · subst a
      have eq : r = 0 := by omega
      subst r
      have dd : d = 0 := by omega
      subst d
      simp
    have base : (k+1)^d * a.choose r ≤ (a+1)^d * k.choose r := by
      apply le_of_mul_le_mul_left _ (show 0 < a^d by positivity)
      calc
        _ = (a * (k+1))^d * a.choose r := by rw [mul_pow]; ring
        _ ≤ ((a+1) * k)^d * a.choose r := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
        _ = (a+1)^d * (k^d * a.choose r) := by rw [mul_pow,mul_assoc]
        _ ≤ (a+1)^d * (a^d * k.choose r) := Nat.mul_le_mul_left _ next
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
    rw [mul_assoc,mul_assoc ((a+1)^(d+1)),← Nat.add_one_mul_choose_eq,
        ← Nat.add_one_mul_choose_eq]
    calc
      _ = ((a+1)*(k+1))*((k+1)^d * a.choose r) := by ring
      _ ≤ ((a+1)*(k+1))*((a+1)^d * k.choose r) := Nat.mul_le_mul_left _ base
      _ = _ := by ring

lemma cubic (hr : 3 ≤ r) (hk : 0 < k) (ak : a ≤ k) :
    h r a ≤ ((a:ℝ) / k)^3 * h r k := by
  rw [div_pow,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^3)).mpr
  rw [mul_comm]
  unfold h
  exact_mod_cast power_choose hr ak

lemma R_slope {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    6/7 * h p j ≤ R p j := by
  have small : τ p ≤ 1/7 := by
    have b : (2:ℝ)^3 ≤ 2^(p+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold τ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  induction j with
  | zero => simp [R,A_zero,h_zero (show 0 < p by omega)]
  | succ j ih =>
    have hl := dR_lower (show 1 ≤ p by omega) (j+1)
    have eq := mul_le_mul_of_nonneg_right small (B_nonneg p (j+1))
    unfold diff B at hl eq
    simp only [Nat.add_sub_cancel,diff] at hl eq
    linarith

lemma psi_slope (hr : 3 ≤ r) (qk : q ≤ k) :
    6/7 * (h r k - h r q) ≤ psi r k - psi r q := by
  obtain _|p := r
  · omega
  induction k, qk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [psi_succ,h_succ (show 1 ≤ p+1 by omega),Nat.add_sub_cancel]
    linarith [R_slope (show 2 ≤ p by omega) j]

lemma g_mono (hr : 3 ≤ r) : Monotone (g r) := by
  obtain _|p := r
  · omega
  apply monotone_nat_of_le_succ
  intro i
  rw [g_succ]
  exact le_add_of_nonneg_right (A_nonneg (by omega) _)

end MaderWindow.Many
end
end

-- ManyMax
section
noncomputable section
namespace MaderWindow.Many
open Finset
open scoped Classical
variable {r k a b x q : ℕ}

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {f u : ι → ℝ}

def gap (y : ℝ) : ℝ := y * (1 - y^2)

lemma gap_nonneg {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) : 0 ≤ gap y :=
  mul_nonneg lo (by nlinarith)

omit [DecidableEq ι] in
lemma lower_rest {v : ℝ} (vlo : 2/3 < v) (vhi : v ≤ 1)
    (pos : ∀ i ∈ I, 0 ≤ f i) (mx : ∀ i ∈ I, f i ≤ v) (mass : 1-v ≤ ∑ i ∈ I, f i) :
    gap (1-v) ≤ ∑ i ∈ I, gap (f i) := by
  by_cases b : ∃ i ∈ I, 1-v ≤ f i
  · obtain ⟨i,hi,lo⟩ := b
    have up := mx i hi
    have quad : 0 ≤ 1 - (f i)^2 - f i*(1-v) - (1-v)^2 := by
      have h := mul_le_mul_of_nonneg_right up (sub_nonneg.mpr vhi)
      have h' := mul_self_le_mul_self (pos i hi) up
      nlinarith
    apply le_trans _ (Finset.single_le_sum (f := fun j => gap (f j))
      (fun j hj => gap_nonneg (pos j hj) ((mx j hj).trans vhi)) hi)
    unfold gap
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) quad]
  push Not at b
  have c : 0 ≤ 1 - (1-v)^2 := by nlinarith
  calc
    _ ≤ (∑ i ∈ I, f i)*(1-(1-v)^2) := mul_le_mul_of_nonneg_right mass c
    _ = ∑ i ∈ I, f i*(1-(1-v)^2) := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pow_le_pow_left₀ (pos i hi) (b i hi).le 2) 1) (pos i hi)

lemma max_length {w : ℝ} (wp : 0 < w) (wh : w ≤ 1)
    (pos : ∀ i ∈ I, 0 ≤ f i) (cap : ∀ i ∈ I, f i ≤ 1)
    (mass : 1 < ∑ i ∈ I, f i) (cost : ∑ i ∈ I, gap (f i) ≤ w/2) :
    ∃ i ∈ I, 1-w/4 < f i := by
  have ex : I.Nonempty := nonempty_iff_ne_empty.mpr (by
    rintro rfl
    norm_num at mass)
  obtain ⟨i,hi,mx⟩ := exists_max_image I f ex
  have lo := pos i hi
  have up := cap i hi
  have large : 2/3 < f i := by
    have h : (∑ j ∈ I, f j)*(1-(f i)^2) ≤ ∑ j ∈ I, gap (f j) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pow_le_pow_left₀ (pos j hj) (mx j hj) 2) 1) (pos j hj)
    have c : 0 ≤ 1 - (f i)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right mass.le c]
  have sub := erase_subset i I
  have rest : 1-f i ≤ ∑ j ∈ I.erase i, f j := by
    rw [← add_sum_erase I f hi] at mass
    linarith
  have right := lower_rest large up (fun j hj => pos j (sub hj)) (fun j hj => mx j (sub hj)) rest
  rw [← add_sum_erase I (fun j => gap (f j)) hi] at cost
  have pair : 3 * f i * (1 - f i) ≤ w/2 := by
    have id : gap (f i) + gap (1-f i) = 3*f i*(1-f i) := by unfold gap; ring
    linarith
  refine ⟨i,hi,?_⟩
  rcases up.eq_or_lt with eq|lt
  · linarith
  nlinarith [mul_pos (sub_pos.mpr large) (sub_pos.mpr lt)]

lemma remove_heavy {w : ℝ} (pos : ∀ i ∈ I, 0 ≤ f i) (cap : ∀ i ∈ I, f i ≤ 1)
    (nonneg : ∀ i ∈ I, 0 ≤ u i) (total : ∑ i ∈ I, u i = w)
    (mass : 2 < ∑ i ∈ I, f i) :
    1 < ∑ i ∈ I.filter (fun i => 2 * u i ≤ w), f i := by
  by_cases h : ∀ i ∈ I, 2*u i ≤ w
  · rw [filter_true_of_mem h]
    linarith
  push Not at h
  obtain ⟨i,hi,bi⟩ := h
  have good : I.erase i ⊆ I.filter (fun j => 2 * u j ≤ w) := by
    intro j hj
    have s := single_le_sum (f := u) (fun l hl => nonneg l (mem_of_mem_erase hl)) hj
    rw [← add_sum_erase I u hi] at total
    exact mem_filter.mpr ⟨mem_of_mem_erase hj, by linarith⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := f) good (fun j hj _ => pos j (mem_filter.mp hj).1)
  rw [← add_sum_erase I f hi] at mass
  linarith [cap i hi]

end MaderWindow.Many
end
end

-- ManyExcess
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

def loss (r k a : ℕ) : ℝ := (a:ℝ) * h r k - (k:ℝ) * h r a

lemma hpos (rk : r ≤ k) : 0 < h r k := Nat.cast_pos.mpr (Nat.choose_pos rk)

lemma unit (hk : 0 < k) (ak : a ≤ k) : (a:ℝ)/k ≤ 1 :=
  (div_le_one (by positivity : 0 < (k:ℝ))).mpr (by exact_mod_cast ak)

lemma lower_loss (hr : 3 ≤ r) (rk : r ≤ k) (ak : a ≤ k) :
    gap ((a:ℝ)/k) * ((k:ℝ) * h r k) ≤ loss r k a := by
  have kh : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have b := mul_le_mul_of_nonneg_left (cubic hr (by omega) ak) kh.le
  calc
    _ = (a:ℝ) * h r k - (k:ℝ) * (((a:ℝ)/k)^3 * h r k) := by
      unfold gap
      field_simp
    _ ≤ _ := sub_le_sub_left b _

lemma loss_nonneg (hr : 3 ≤ r) (rk : r ≤ k) (ak : a ≤ k) :
    0 ≤ loss r k a := by
  have := hpos rk
  exact (mul_nonneg (gap_nonneg (by positivity) (unit (by omega) ak)) (by positivity)).trans
    (lower_loss hr rk ak)

lemma cube_tail {y w : ℝ} (wp : 0 ≤ w) (hw : w ≤ 1) (hy : 0 ≤ y) (cap : 2*y+w ≤ 2) :
    7/8 * w ≤ 1-y^3 := by
  by_cases small : y ≤ 1/2
  · nlinarith [pow_le_pow_left₀ hy small 3]
  have b : 0 ≤ (y-1/2)*(1-y)*(y+3/2) := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

lemma psi_tail (hr : 3 ≤ r) (rk : r ≤ k) (xk : x ≤ k) (cap : 2*q+x ≤ 2*k) :
    3/4 * (x:ℝ) * h r k ≤ (k:ℝ) * (psi r k - psi r q) := by
  have kp : 0 < k := by omega
  have kh : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have c : 2*((q:ℝ)/k)+x/k ≤ 2 := by
    rw [← mul_div_assoc, ← add_div]
    exact (div_le_iff₀ kh).mpr (by exact_mod_cast cap)
  have b := cube_tail (by positivity) (unit kp xk) (by positivity) c
  have l := mul_le_mul_of_nonneg_right b (hpos rk).le
  have p := psi_slope hr (show q ≤ k by omega)
  have z : 3/4 * ((x:ℝ)/k) * h r k ≤ psi r k - psi r q := by
    linarith [cubic hr kp (show q ≤ k by omega)]
  calc
    _ = (k:ℝ) * (3/4 * ((x:ℝ)/k) * h r k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left z kh.le

lemma large_cost (hr : 3 ≤ r) (rk : r ≤ k) (xk : x ≤ k) (ak : a ≤ k)
    (cap : 2*q+x ≤ 2*k) (hig : 1 - (x:ℝ)/k/4 < (a:ℝ)/k) :
    (x:ℝ) * h r k < 2 * (loss r k a + (k:ℝ) * (psi r a - psi r q)) := by
  have kh : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have le : (k:ℝ) - (x:ℝ)/4 < (a:ℝ) := by
    field_simp at hig
    linarith
  have b := mul_lt_mul_of_pos_right le (hpos rk)
  have t := psi_tail hr rk xk cap
  have p := mul_le_mul_of_nonneg_left (g_mono hr ak) kh.le
  unfold loss psi at *
  linarith only [b, p, t]

variable {ι : Type*} {I : Finset ι} {v u : ι → ℕ}

lemma prominent (hr : 3 ≤ r) (rk : r ≤ k) (xp : 0 < x) (xk : x ≤ k)
    (bound : ∀ i ∈ I, v i ≤ k) (mass : 2*k < ∑ i ∈ I, v i)
    (total : ∑ i ∈ I, u i = x) (cost : 2*(∑ i ∈ I, loss r k (v i)) ≤ (x:ℝ) * h r k) :
    ∃ i ∈ I, 2 * u i ≤ x ∧ 1 - (x:ℝ)/k/4 < (v i:ℝ)/k := by
  have kp : 0 < k := by omega
  have kh : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  let G := I.filter fun i => 2*(u i:ℝ) ≤ (x:ℝ)
  let f := fun i => (v i:ℝ) / k
  have pos : ∀ i ∈ I, 0 ≤ f i := fun i _ => by unfold f; positivity
  have cap : ∀ i ∈ I, f i ≤ 1 := fun i hi => unit kp (bound i hi)
  have mass' : 2 < ∑ i ∈ I, f i := by
    unfold f
    rw [← sum_div]
    exact (lt_div_iff₀ kh).mpr (by exact_mod_cast mass)
  have m : 1 < ∑ i ∈ G, f i :=
    remove_heavy (u := fun i => (u i:ℝ)) (w := (x:ℝ)) pos cap (fun _ _ => Nat.cast_nonneg _)
      (by exact_mod_cast total) mass'
  have sub : G ⊆ I := filter_subset _ _
  have c : ∑ i ∈ G, gap (f i) ≤ (x:ℝ)/k/2 := by
    apply le_of_mul_le_mul_right _ (mul_pos kh (hpos rk))
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ G, loss r k (v i) := sum_le_sum fun i hi => lower_loss hr rk (bound i (sub hi))
      _ ≤ ∑ i ∈ I, loss r k (v i) := sum_le_sum_of_subset_of_nonneg sub
          (fun i hi _ => loss_nonneg hr rk (bound i hi))
      _ ≤ (x:ℝ)*h r k/2 := by linarith
      _ = _ := by field_simp
  obtain ⟨i,hi,w⟩ := max_length (by positivity) (unit kp xk) (fun i hi => pos i (sub hi))
    (fun i hi => cap i (sub hi)) m c
  obtain ⟨hi,ui⟩ := mem_filter.mp hi
  exact ⟨i,hi,by exact_mod_cast ui,w⟩

end MaderWindow.Many
end
end

-- ManyMixed
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

/-- Mixed sets are contained in no single part. -/
def mixed (r : ℕ) (I : Finset (Finset (Fin n))) (X : Finset (Fin n)) :=
  X.powersetCard r \ I.biUnion (fun A => A.powersetCard r)

lemma mem_mixed :
    e ∈ mixed r I X ↔ e ⊆ X ∧ e.card = r ∧ ∀ A ∈ I, ¬e ⊆ A := by
  simp only [mixed,mem_sdiff,mem_powersetCard,mem_biUnion]
  grind

lemma mixed_inter : mixed r I X ∩ T.powersetCard r = mixed r I (T ∩ X) := by
  ext e
  simp only [mem_inter,mem_mixed,mem_powersetCard,subset_inter_iff]
  tauto

def kept (r : ℕ) (I : Finset (Finset (Fin n))) (X e : Finset (Fin n)) :=
  e.filter fun v => e.erase v ∈ mixed (r-1) I X

lemma kept_size (hr : 3 ≤ r) (dis : (I : Set (Finset (Fin n))).PairwiseDisjoint id)
    (he : e ∈ mixed r I X) :
    r - 1 ≤ (kept r I X e).card := by
  obtain ⟨sub,sz,out⟩ := mem_mixed.mp he
  have blem {v : Fin n} (hv : v ∈ e) (b : e.erase v ∉ mixed (r-1) I X) :
      ∃ A ∈ I, e.erase v ⊆ A := by
    by_contra! no
    exact b (mem_mixed.mpr ⟨(erase_subset _ _).trans sub,
      by rw [card_erase_of_mem hv,sz],no⟩)
  have one : (e.filter (fun v => e.erase v ∉ mixed (r-1) I X)).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨fv,bv⟩ := mem_filter.mp hv
    obtain ⟨fw,bw⟩ := mem_filter.mp hw
    obtain ⟨A,ha,pa⟩ := blem fv bv
    obtain ⟨B,hb,pb⟩ := blem fw bw
    by_contra ne
    by_cases eq : A = B
    · subst B
      apply out A ha
      intro j hj
      by_cases jv : j = v
      · exact pb (mem_erase.mpr ⟨jv ▸ ne,hj⟩)
      exact pa (mem_erase.mpr ⟨jv,hj⟩)
    have four : ¬ e ⊆ ({v,w} : Finset (Fin n)) := by
      intro inc
      have hh := card_le_card inc
      rw [card_pair ne] at hh
      omega
    obtain ⟨j,hj,hj'⟩ := not_subset.mp four
    simp only [mem_insert,mem_singleton,not_or] at hj'
    exact disjoint_left.mp (dis ha hb eq)
      (pa (mem_erase.mpr ⟨hj'.1,hj⟩)) (pb (mem_erase.mpr ⟨hj'.2,hj⟩))
  have tot := card_filter_add_card_filter_not (s := e)
    (fun v => e.erase v ∈ mixed (r-1) I X)
  unfold kept
  omega

lemma deletion_count (hr : 3 ≤ r) (dis : (I : Set (Finset (Fin n))).PairwiseDisjoint id)
    (X : Finset (Fin n)) :
    (r-1) * (mixed r I X).card ≤ X.card * (mixed (r-1) I X).card := by
  let pairs := (mixed r I X).sigma (fun e => kept r I X e)
  calc
    _ = ∑ _e ∈ mixed r I X, (r-1) := by simp [mul_comm]
    _ ≤ pairs.card := by
      unfold pairs
      rw [card_sigma]
      exact sum_le_sum fun _ he => kept_size hr dis he
    _ ≤ (X ×ˢ mixed (r-1) I X).card := by
      apply card_le_card_of_injOn (fun y => (y.2,y.1.erase y.2))
      · rintro ⟨s,v⟩ hp
        obtain ⟨hs, hv⟩ := mem_sigma.mp hp
        obtain ⟨vs,hv⟩ := mem_filter.mp hv
        exact mem_product.mpr ⟨(mem_mixed.mp hs).1 vs, hv⟩
      · rintro ⟨s,v⟩ hp ⟨t,w⟩ hq eq
        have vs : v ∈ s := (mem_filter.mp (mem_sigma.mp hp).2).1
        have wt : w ∈ t := (mem_filter.mp (mem_sigma.mp hq).2).1
        change (v,s.erase v) = (w,t.erase w) at eq
        obtain ⟨rfl,b⟩ := Prod.mk.inj eq
        have st := congrArg (insert v) b
        rw [insert_erase vs,insert_erase wt] at st
        cases st
        rfl
    _ = _ := card_product _ _

end MaderWindow.Many
end
end

-- ManyBridge
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

/-- Marked sets which meet the separator and at least two different parts. -/
def bridge (r : ℕ) (I : Finset (Finset (Fin n))) (D T : Finset (Fin n)) :=
  (T.powersetCard r).filter (fun e =>
    ¬e ⊆ D ∧ ¬Disjoint e D ∧ ∀ A ∈ I, ¬e ⊆ D ∪ A)

lemma mem_bridge : e ∈ bridge r I D T ↔
    e ⊆ T ∧ e.card = r ∧ ¬e ⊆ D ∧ ¬Disjoint e D ∧ ∀ A ∈ I, ¬e ⊆ D ∪ A := by
  simp only [bridge,mem_filter,mem_powersetCard]
  tauto

lemma attach_mem {v : Fin n} (hr : 3 ≤ r) (hv : v ∈ T ∩ D)
    (he : e ∈ mixed (r-1) I (T \ D)) :
    insert v e ∈ bridge r I D T := by
  obtain ⟨vt,vd⟩ := mem_inter.mp hv
  obtain ⟨sub,sz,m⟩ := mem_mixed.mp he
  have vn : v ∉ e := fun h => (mem_sdiff.mp (sub h)).2 vd
  apply mem_bridge.mpr
  refine ⟨insert_subset vt (sub.trans sdiff_subset),?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem vn, sz]
    omega
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < e.card by omega)
    exact fun inc => (mem_sdiff.mp (sub hj)).2 (inc (mem_insert_of_mem hj))
  · exact fun dj => disjoint_left.mp dj (mem_insert_self _ _) vd
  · intro A ha inc
    exact m A ha fun j hj => (mem_union.mp (inc (mem_insert_of_mem hj))).resolve_left
      (mem_sdiff.mp (sub hj)).2

lemma attach_count (hr : 3 ≤ r) (I : Finset (Finset (Fin n))) (D T : Finset (Fin n)) :
    (T ∩ D).card * (mixed (r-1) I (T \ D)).card ≤ (bridge r I D T).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun y => insert y.1 y.2) ?_ ?_
  · intro y h
    exact attach_mem hr (mem_product.mp h).1 (mem_product.mp h).2
  · rintro ⟨v,s⟩ hv ⟨w,t⟩ hw eq
    obtain ⟨vd,hs⟩ := mem_product.mp hv
    obtain ⟨wd,ht⟩ := mem_product.mp hw
    change insert v s = insert w t at eq
    have nvs : v ∉ s := fun h => (mem_sdiff.mp ((mem_mixed.mp hs).1 h)).2 (mem_inter.mp vd).2
    have nvt : v ∉ t := fun h => (mem_sdiff.mp ((mem_mixed.mp ht).1 h)).2 (mem_inter.mp vd).2
    have vw : v = w :=
      (mem_insert.mp (show v ∈ insert w t by rw [← eq]; exact mem_insert_self _ _)).resolve_right nvt
    subst w
    have h := congrArg (fun z => z.erase v) eq
    simp only [erase_insert nvs,erase_insert nvt] at h
    rw [h]

lemma bridge_deduction (hr : 3 ≤ r) (dis : (I : Set (Finset (Fin n))).PairwiseDisjoint id)
    (pos : 0 < (T ∩ D).card)
    (charge : (k:ℝ) * (bridge r I D T).card ≤ ((T ∩ D).card:ℝ) * h r k) :
    2 * k * ((mixed r I (T \ D)).card:ℝ) ≤ ((T \ D).card:ℝ) * h r k := by
  have pairs : 2 * (mixed r I (T \ D)).card ≤
      (T \ D).card * (mixed (r-1) I (T \ D)).card :=
    (Nat.mul_le_mul_right _ (show 2 ≤ r-1 by omega)).trans (deletion_count hr dis _)
  have attaches : ((T ∩ D).card:ℝ) * (mixed (r-1) I (T \ D)).card ≤ (bridge r I D T).card :=
    by exact_mod_cast attach_count hr I D T
  have bd : (k:ℝ) * (mixed (r-1) I (T \ D)).card ≤ h r k := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : 0 < ((T ∩ D).card:ℝ))
    linarith only [charge,mul_le_mul_of_nonneg_left attaches (Nat.cast_nonneg k)]
  have pairs' : 2 * ((mixed r I (T \ D)).card:ℝ) ≤
      ((T \ D).card:ℝ) * (mixed (r-1) I (T \ D)).card := by exact_mod_cast pairs
  linarith only [mul_le_mul_of_nonneg_left pairs' (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (T \ D).card)]

end MaderWindow.Many
end
end

-- ManyPetals
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

structure Petals (k : ℕ) (W D : Finset (Fin n)) (I E : Finset (Finset (Fin n))) :
    Prop where
  sub : D ⊆ W
  size : D.card = k
  cover : I.biUnion id = W \ D
  apart : (I : Set (Finset (Fin n))).PairwiseDisjoint id
  pos : ∀ A ∈ I, 0 < A.card
  edges : ∀ e ∈ E, e ⊆ W \ D → ∃ A ∈ I, e ⊆ A

namespace Petals
variable (c : Petals k W D I E)
include c

lemma off (ha : A ∈ I) : A ⊆ W \ D := by
  rw [← c.cover]
  exact fun _ h => mem_biUnion.mpr ⟨A,ha,h⟩

lemma dis (ha : A ∈ I) : Disjoint D A :=
  disjoint_left.mpr fun _ hd a => (mem_sdiff.mp (c.off ha a)).2 hd

lemma child (ha : A ∈ I) : D ∪ A ⊆ W :=
  union_subset c.sub ((c.off ha).trans sdiff_subset)

lemma child_card (ha : A ∈ I) : (D ∪ A).card = k + A.card := by
  rw [card_union_of_disjoint (c.dis ha),c.size]

lemma cap_card (ha : A ∈ I) (T : Finset (Fin n)) :
    (T ∩ (D ∪ A)).card = (T ∩ D).card + (T ∩ A).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    ((c.dis ha).mono inter_subset_right inter_subset_right)]

lemma count : ∑ A ∈ I, A.card = (W \ D).card := by
  rw [← c.cover, card_biUnion c.apart]
  rfl

lemma root_count (sub : T ⊆ W) : ∑ A ∈ I, (T ∩ A).card = (T \ D).card := by
  have eq : I.biUnion (fun A => T ∩ A) = T \ D := by
    ext i
    constructor
    · intro h
      obtain ⟨A,ha,h⟩ := mem_biUnion.mp h
      obtain ⟨ht,hi⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨ht,(mem_sdiff.mp (c.off ha hi)).2⟩
    · intro h
      obtain ⟨ht,hd⟩ := mem_sdiff.mp h
      have v : i ∈ I.biUnion id := by rw [c.cover]; exact mem_sdiff.mpr ⟨sub ht,hd⟩
      obtain ⟨A,ha,hi⟩ := mem_biUnion.mp v
      exact mem_biUnion.mpr ⟨A,ha,mem_inter.mpr ⟨ht,hi⟩⟩
  rw [← eq,card_biUnion]
  exact fun _ ha _ hb ne => (c.apart ha hb ne).mono inter_subset_right inter_subset_right

lemma forced (he : e ∈ mixed r I (W \ D)) : e ∉ E := by
  intro hi
  obtain ⟨sub,_,out⟩ := mem_mixed.mp he
  obtain ⟨A,ha,sa⟩ := c.edges e hi sub
  exact out A ha sa

omit c in
lemma not_child (he : e ∈ mixed r I (W \ D)) (ha : A ∈ I) :
    ¬e ⊆ D ∪ A := by
  obtain ⟨sub,_,out⟩ := mem_mixed.mp he
  exact fun h => out A ha (fun _ hi =>
    (mem_union.mp (h hi)).resolve_left (mem_sdiff.mp (sub hi)).2)

lemma mixed_count (hr : 0 < r) :
    (mixed r I (W \ D)).card + (∑ A ∈ I, A.card.choose r) = (W \ D).card.choose r := by
  have s : I.biUnion (fun A => A.powersetCard r) ⊆ (W \ D).powersetCard r := by
    intro e he
    obtain ⟨A,ha,h⟩ := mem_biUnion.mp he
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨inc.trans (c.off ha),sz⟩
  have h := card_sdiff_add_card_eq_card s
  have dj : (I : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.powersetCard r) := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro e hA hB
    obtain ⟨s,sz⟩ := mem_powersetCard.mp hA
    obtain ⟨j,hj⟩ := card_pos.mp (sz.symm ▸ hr : 0 < e.card)
    exact disjoint_left.mp (c.apart ha hb ne) (s hj) ((mem_powersetCard.mp hB).1 hj)
  rw [card_biUnion dj] at h
  simpa only [card_powersetCard,mixed] using h

end Petals
end MaderWindow.Many
end
end

-- ManyBalance
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

namespace Petals
variable (c : Petals k W D I E)
include c

lemma crossing_bill (T : Finset (Fin n)) :
    mixed r I (W \ D) \ T.powersetCard r ⊆ absent r E W T := by
  intro e he
  obtain ⟨he,ht⟩ := mem_sdiff.mp he
  obtain ⟨sub,sz,_⟩ := mem_mixed.mp he
  exact mem_absent.mpr ⟨sub.trans sdiff_subset,sz,
    fun t => ht (mem_powersetCard.mpr ⟨t,sz⟩), c.forced he⟩

lemma two_bills (ha : A ∈ I) (T : Finset (Fin n)) :
    (mixed r I (W \ D) \ T.powersetCard r).card + (absent r E (D ∪ A) T).card ≤
      (absent r E W T).card := by
  have dj : Disjoint (mixed r I (W \ D) \ T.powersetCard r) (absent r E (D ∪ A) T) :=
    disjoint_left.mpr fun _ h g => not_child (mem_sdiff.mp h).1 ha (mem_absent.mp g).1
  rw [← card_union_of_disjoint dj]
  exact card_le_card (union_subset (c.crossing_bill T) (absent_mono (c.child ha)))

lemma budget (sub : T ⊆ W)
    (bound : (k:ℝ) * (absent r E W T).card ≤
      k * h r (W \ D).card - ((W \ D).card:ℝ) * h r k)
    (hr : 0 < r) :
    (∑ A ∈ I, ((A.card:ℝ)*h r k - k*h r A.card)) +
      (k:ℝ) * (absent r E W T).card ≤
      (k:ℝ) * (mixed r I (T \ D)).card +
        (k:ℝ) * (mixed r I (W \ D) \ T.powersetCard r).card := by
  have eq : T ∩ (W \ D) = T \ D := by
    ext i
    simp only [mem_inter,mem_sdiff]
    grind
  have cross := card_sdiff_add_card_inter (mixed r I (W \ D)) (T.powersetCard r)
  rw [mixed_inter,eq] at cross
  have cross' : ((mixed r I (W \ D) \ T.powersetCard r).card:ℝ) +
      (mixed r I (T \ D)).card = (mixed r I (W \ D)).card := by exact_mod_cast cross
  have b : ((mixed r I (W \ D)).card:ℝ) + (∑ A ∈ I, h r A.card) = h r (W \ D).card := by
    unfold h
    exact_mod_cast c.mixed_count hr
  have s : (∑ A ∈ I, (A.card:ℝ)) = (W \ D).card := by exact_mod_cast c.count
  rw [sum_sub_distrib,← sum_mul,← mul_sum,s]
  linarith only [congrArg (fun x => (k:ℝ)*x) cross',congrArg (fun x => (k:ℝ)*x) b,bound]

end Petals
end MaderWindow.Many
end
end

-- ManyCollect
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

namespace Petals
variable (c : Petals k W D I E)
include c

lemma local_disjoint {F : Finset (Fin n) → Finset (Finset (Fin n))}
    (incl : ∀ A ∈ I, ∀ e ∈ F A, e ⊆ D ∪ A ∧ ¬e ⊆ D) :
    (I : Set (Finset (Fin n))).PairwiseDisjoint F := by
  intro A ha B hb ne
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨sa,na⟩ := incl A ha e a
  obtain ⟨sb,_⟩ := incl B hb e b
  apply na
  intro j hj
  by_contra nd
  exact disjoint_left.mp (c.apart ha hb ne)
    ((mem_union.mp (sa hj)).resolve_left nd) ((mem_union.mp (sb hj)).resolve_left nd)

lemma bill_all (hr : 0 < r) (sub : T ⊆ W) :
    (bridge r I D T \ E).card + (mixed r I (W \ D)).card +
      (∑ A ∈ I, (absent r E (D ∪ A) D).card) ≤ (absent r E W D).card := by
  let J := bridge r I D T \ E
  let R := mixed r I (W \ D)
  let F := fun A => absent r E (D ∪ A) D
  have bills : J ⊆ absent r E W D := by
    intro e h
    obtain ⟨h,ne⟩ := mem_sdiff.mp h
    obtain ⟨s,sz,d,_⟩ := mem_bridge.mp h
    exact mem_absent.mpr ⟨s.trans sub,sz,d,ne⟩
  have dj : Disjoint J R := by
    apply disjoint_left.mpr
    intro e he g
    apply (mem_bridge.mp (mem_sdiff.mp he).1).2.2.2.1
    exact disjoint_left.mpr fun j hj hd => (mem_sdiff.mp ((mem_mixed.mp g).1 hj)).2 hd
  have forced : R ⊆ absent r E W D := by
    intro e h
    obtain ⟨s,sz,_⟩ := mem_mixed.mp h
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < e.card by omega)
    exact mem_absent.mpr ⟨s.trans sdiff_subset,sz,
      fun d => (mem_sdiff.mp (s hj)).2 (d hj),c.forced h⟩
  have pair : (I : Set (Finset (Fin n))).PairwiseDisjoint F := by
    apply c.local_disjoint
    intro A _ e he
    obtain ⟨s,_,u,_⟩ := mem_absent.mp he
    exact ⟨s,u⟩
  have sep : Disjoint (J ∪ R) (I.biUnion F) := by
    rw [disjoint_biUnion_right]
    intro A ha
    apply disjoint_left.mpr
    intro e h g
    have inc := (mem_absent.mp g).1
    rcases mem_union.mp h with a|b
    · exact (mem_bridge.mp (mem_sdiff.mp a).1).2.2.2.2 A ha inc
    exact not_child b ha inc
  have tail : I.biUnion F ⊆ absent r E W D := by
    intro e he
    obtain ⟨A,ha,h⟩ := mem_biUnion.mp he
    exact absent_mono (c.child ha) h
  have a := card_le_card (union_subset (union_subset bills forced) tail)
  rw [card_union_of_disjoint sep,card_union_of_disjoint dj,card_biUnion pair] at a
  exact a

lemma bill_present (hr : 0 < r) (T : Finset (Fin n)) :
    (bridge r I D T ∩ E).card + (∑ A ∈ I, ((T ∩ A).powersetCard r ∩ E).card) ≤
      (T.powersetCard r ∩ E).card := by
  let F := fun A => (T ∩ A).powersetCard r ∩ E
  have inc {A e : Finset (Fin n)} (h : e ∈ F A) : e ⊆ T ∩ A :=
    (mem_powersetCard.mp (mem_inter.mp h).1).1
  have pair : (I : Set (Finset (Fin n))).PairwiseDisjoint F := by
    apply c.local_disjoint
    intro A ha e he
    obtain ⟨s,sz⟩ := mem_powersetCard.mp (mem_inter.mp he).1
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < e.card by omega)
    exact ⟨(s.trans inter_subset_right).trans subset_union_right,
      fun d => disjoint_left.mp (c.dis ha) (d hj) (mem_inter.mp (s hj)).2⟩
  have dj : Disjoint (bridge r I D T ∩ E) (I.biUnion F) := by
    rw [disjoint_biUnion_right]
    intro A ha
    apply disjoint_left.mpr
    intro e h g
    exact (mem_bridge.mp (mem_inter.mp h).1).2.2.2.2 A ha
      (((inc g).trans inter_subset_right).trans subset_union_right)
  have sub : (bridge r I D T ∩ E) ∪ I.biUnion F ⊆ T.powersetCard r ∩ E := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_inter.mpr ⟨filter_subset _ _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩
    obtain ⟨A,_,ha⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨powersetCard_mono inter_subset_left (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩
  have a := card_le_card sub
  rw [card_union_of_disjoint dj,card_biUnion pair] at a
  exact a

end Petals
end MaderWindow.Many
end
end

-- ManyComponents
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

variable {u v w : Fin n}

def linked (E : Finset (Finset (Fin n))) (X : Finset (Fin n)) (u v : Fin n) :=
  ∃ e ∈ E, e ⊆ X ∧ u ∈ e ∧ v ∈ e

def part (E : Finset (Finset (Fin n))) (X : Finset (Fin n)) (u : Fin n) :=
  X.filter (Relation.ReflTransGen (linked E X) u)

lemma back (h : Relation.ReflTransGen (linked E X) u v) :
    Relation.ReflTransGen (linked E X) v u := by
  induction h with
  | refl => exact .refl
  | tail _ last ih =>
    obtain ⟨e,he,s,a,b⟩ := last
    exact .head ⟨e,he,s,b,a⟩ ih

lemma part_dis (E : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (ne : part E X u ≠ part E X v) : Disjoint (part E X u) (part E X v) := by
  apply disjoint_left.mpr
  intro w hu hv
  have p := (mem_filter.mp hu).2.trans (back (mem_filter.mp hv).2)
  apply ne
  ext i
  simp only [part,mem_filter]
  exact ⟨fun h => ⟨h.1,(back p).trans h.2⟩,fun h => ⟨h.1,p.trans h.2⟩⟩

lemma part_conn (E : Finset (Finset (Fin n))) (X : Finset (Fin n)) (u : Fin n) :
    Conn (part E X u) (E.filter (fun e => e ⊆ part E X u)) := by
  let V := part E X u
  let R := fun a b => ∃ e ∈ E.filter (fun e => e ⊆ V), a ∈ e ∧ b ∈ e
  have pair {j : Fin n} (p : Relation.ReflTransGen (linked E X) u j) :
      Relation.ReflTransGen R u j ∧ Relation.ReflTransGen R j u := by
    induction p with
    | refl => exact ⟨.refl,.refl⟩
    | tail prev last ih =>
      obtain ⟨e,he,s,a,b⟩ := last
      have he' : e ∈ E.filter (fun e => e ⊆ V) :=
        mem_filter.mpr ⟨he,fun _ h => mem_filter.mpr ⟨s h,prev.tail ⟨e,he,s,a,h⟩⟩⟩
      exact ⟨ih.1.tail ⟨e,he',a,b⟩, .head ⟨e,he',b,a⟩ ih.2⟩
  intro j hj l hl
  exact (pair (mem_filter.mp hj).2).2.trans (pair (mem_filter.mp hl).2).1

lemma parts (hr : 0 < r) (uniform : ∀ e ∈ E, e.card = r) (sub : D ⊆ W) (kd : D.card = k)
    (cap : ∀ A ⊆ W \ D, Conn A (E.filter (fun e => e ⊆ A)) → A.card ≤ k) :
    ∃ I, Petals k W D I E ∧ ∀ A ∈ I, A.card ≤ k := by
  let X := W \ D
  let I := X.image (part E X)
  have me {u} (h : u ∈ X) : u ∈ part E X u := mem_filter.mpr ⟨h,.refl⟩
  refine ⟨I,⟨sub,kd,?_,?_,?_,?_⟩,?_⟩
  · ext i
    constructor
    · intro h
      obtain ⟨A,ha,hi⟩ := mem_biUnion.mp h
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).1
    · intro hi
      exact mem_biUnion.mpr ⟨part E X i,mem_image_of_mem _ hi, me hi⟩
  · intro A ha B hb ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact part_dis E X ne
  · intro A ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact card_pos.mpr ⟨u,me hu⟩
  · intro e he se
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < e.card by rwa [uniform _ he])
    exact ⟨part E X u,mem_image_of_mem _ (se hu),
      fun j hj => mem_filter.mpr ⟨se hj,.single ⟨e,he,se,hu,hj⟩⟩⟩
  intro A ha
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  exact cap _ (filter_subset _ _) (part_conn E X u)

end MaderWindow.Many
end
end

-- ManyLedger
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

def edge (r : ℕ) (E : Finset (Finset (Fin n))) (V : Finset (Fin n)) : ℝ :=
  (V.powersetCard r ∩ E).card

def surplus (r k : ℕ) (E : Finset (Finset (Fin n))) (V : Finset (Fin n)) : ℝ :=
  (k : ℝ) * (h r (V.card-k) - (V.powersetCard r \ E).card) -
    ((V.card:ℝ) - 2*k) * h r k

def bill (r k : ℕ) (E : Finset (Finset (Fin n))) (D A : Finset (Fin n)) : ℝ :=
  loss r k A.card + (k:ℝ) * (absent r E (D ∪ A) D).card

lemma ledger (r : ℕ) (E : Finset (Finset (Fin n))) (sub : T ⊆ W) (kt : T.card = k) :
    surplus r k E W = (k:ℝ) * edge r E T - loss r k (W \ T).card -
      (k:ℝ) * (absent r E W T).card := by
  have q := absent_balance r E sub
  rw [kt] at q
  have b : ((absent r E W T).card:ℝ) + h r k =
      ((W.powersetCard r \ E).card:ℝ) + edge r E T := by
    unfold h edge
    exact_mod_cast q
  have wk := card_le_card sub
  rw [kt] at wk
  unfold surplus loss
  rw [card_sdiff_of_subset sub,kt,Nat.cast_sub wk]
  linarith only [congrArg (fun y : ℝ => (k:ℝ)*y) b]

lemma strict_unit (r : ℕ) (E : Finset (Finset (Fin n))) (sub : T ⊆ W) (kt : T.card = k)
    (strict : surplus r k E W < (k:ℝ) * edge r E T) :
    surplus r k E W + 1 ≤ (k:ℝ)*edge r E T := by
  rw [ledger r E sub kt] at strict ⊢
  have a : (k:ℝ)*h r (W \ T).card < ((W \ T).card:ℝ)*h r k +
      (k:ℝ) * (absent r E W T).card := by unfold loss at strict; linarith
  unfold h at a
  have b : k*(W \ T).card.choose r + 1 ≤ (W \ T).card*k.choose r +
      k*(absent r E W T).card := by exact_mod_cast a
  have c : (k:ℝ)*h r (W \ T).card + 1 ≤ ((W \ T).card:ℝ)*h r k +
      (k:ℝ) * (absent r E W T).card := by unfold h; exact_mod_cast b
  unfold loss
  linarith

namespace Petals
variable (c : Petals k W D I E)
include c

lemma child_surplus (r : ℕ) (ha : A ∈ I) :
    surplus r k E (D ∪ A) = (k:ℝ)*edge r E D - bill r k E D A := by
  rw [ledger r E subset_union_left c.size,card_sdiff_of_subset subset_union_left,
    c.child_card ha,c.size,Nat.add_sub_cancel_left,bill]
  ring

lemma parent_charge (sub : T ⊆ W) (kt : T.card = k)
    (bound : (k:ℝ) * edge r E T ≤ surplus r k E W) :
    (k:ℝ) * (absent r E W T).card ≤
      k * h r (W \ D).card - ((W \ D).card:ℝ) * h r k := by
  rw [ledger r E sub kt] at bound
  have eq : (W \ T).card = (W \ D).card := by
    rw [card_sdiff_of_subset c.sub,c.size,card_sdiff_of_subset sub,kt]
  rw [eq,loss] at bound
  linarith

end Petals
end MaderWindow.Many
end
end

-- ManyBank
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

def LocalBound (r k : ℕ) (E I : Finset (Finset (Fin n))) (D T : Finset (Fin n)) : Prop :=
  ∀ A ∈ I,
    let lhs := ((T ∩ A).card:ℝ) * edge r E D
    let rhs := bill r k E D A + (k:ℝ)*edge r E (T ∩ A)
    lhs ≤ rhs ∧ (0 < edge r E (T ∩ A) → lhs < rhs)

def marked (r : ℕ) (E I : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℝ :=
  ∑ A ∈ I, edge r E (T ∩ A)

namespace Petals
variable (c : Petals k W D I E)
include c

lemma withdrawals (hr : 0 < r) (sub : T ⊆ W) :
    surplus r k E W + (k:ℝ)*(bridge r I D T \ E).card + (∑ A ∈ I, bill r k E D A) ≤
      (k:ℝ)*edge r E D := by
  have total : ((bridge r I D T \ E).card:ℝ) + (mixed r I (W \ D)).card +
      (∑ A ∈ I, ((absent r E (D ∪ A) D).card:ℝ)) ≤ (absent r E W D).card :=
    by exact_mod_cast c.bill_all hr sub
  have b : ((mixed r I (W \ D)).card:ℝ) + (∑ A ∈ I, h r A.card) = h r (W \ D).card := by
    unfold h
    exact_mod_cast c.mixed_count hr
  have s : (∑ A ∈ I, (A.card:ℝ)) = (W \ D).card := by exact_mod_cast c.count
  rw [ledger r E c.sub c.size]
  unfold bill loss
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,s]
  linarith only [congrArg (fun y => (k:ℝ)*y) b, mul_le_mul_of_nonneg_left total (Nat.cast_nonneg k)]

lemma incomes (sub : T ⊆ W) (lo : LocalBound r k E I D T) :
    let left := ((T \ D).card:ℝ) * edge r E D
    let right := (∑ A ∈ I, bill r k E D A) + (k:ℝ) * marked r E I T
    left ≤ right ∧ (0 < marked r E I T → left < right) := by
  dsimp only
  have s : (∑ A ∈ I, ((T ∩ A).card:ℝ)) = (T \ D).card := by exact_mod_cast c.root_count sub
  rw [← s, sum_mul,marked,mul_sum,← sum_add_distrib]
  constructor
  · exact sum_le_sum fun A ha => (lo A ha).1
  intro pos
  apply sum_lt_sum (fun A ha => (lo A ha).1)
  by_contra! none
  apply (not_le.mpr pos)
  exact sum_nonpos fun A ha => le_of_not_gt fun h => (none A ha).not_gt ((lo A ha).2 h)

lemma bridge_charged (hr : 0 < r) (sub : T ⊆ W) (kt : T.card = k)
    (lo : LocalBound r k E I D T) (pos : 0 < surplus r k E W)
    (bad : (k:ℝ)*edge r E T ≤ surplus r k E W) :
    0 < (T ∩ D).card ∧
      (k:ℝ) * (bridge r I D T).card ≤ ((T ∩ D).card:ℝ) * h r k := by
  have inc := c.incomes sub lo
  have out := c.withdrawals hr sub
  have f : ((bridge r I D T ∩ E).card:ℝ) + marked r E I T ≤ edge r E T := by
    unfold marked edge
    exact_mod_cast c.bill_present hr T
  have eq : ((bridge r I D T \ E).card:ℝ) + (bridge r I D T ∩ E).card =
      (bridge r I D T).card := by exact_mod_cast card_sdiff_add_card_inter (bridge r I D T) E
  have root : ((T \ D).card:ℝ) + ((T ∩ D).card:ℝ) = (k:ℝ) := by
    exact_mod_cast (card_sdiff_add_card_inter T D).trans kt
  have b := congrArg (fun y => y*edge r E D) root
  have kk := Nat.cast_nonneg (α:=ℝ) k
  have cap : edge r E D ≤ h r k := by
    have hi := card_le_card (inter_subset_left (s₁ := D.powersetCard r) (s₂ := E))
    rw [card_powersetCard,c.size] at hi
    exact Nat.cast_le.mpr hi
  have c1 : (k:ℝ) * (bridge r I D T).card ≤ ((T ∩ D).card:ℝ) * edge r E D := by
    linarith only [inc.1,out,bad,b,congrArg (fun y => (k:ℝ)*y) eq,mul_le_mul_of_nonneg_left f kk]
  refine ⟨?_,c1.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))⟩
  by_contra! small
  rw [Nat.eq_zero_of_le_zero small,Nat.cast_zero,add_zero] at root
  rw [root] at inc
  have pe : 0 < marked r E I T := by
    by_contra! low
    linarith only [inc.1,pos,out,mul_nonpos_of_nonneg_of_nonpos kk low,
      mul_nonneg kk (Nat.cast_nonneg (bridge r I D T \ E).card)]
  linarith only [inc.2 pe,out,bad,mul_le_mul_of_nonneg_left f kk,
    mul_nonneg kk (Nat.cast_nonneg (bridge r I D T \ E).card),
    mul_nonneg kk (Nat.cast_nonneg (bridge r I D T ∩ E).card)]

end Petals
end MaderWindow.Many
end
end

-- ManyCost
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

namespace Petals
variable (c : Petals k W D I E)
include c

lemma bounds (sub : T ⊆ W) (kt : T.card = k)
    (hr : 3 ≤ r) (rk : r ≤ k) (cap : ∀ A ∈ I, A.card ≤ k)
    (bad : (k:ℝ)*edge r E T ≤ surplus r k E W)
    (low : 2 * k * ((mixed r I (T \ D)).card:ℝ) ≤ ((T \ D).card:ℝ) * h r k) :
    2*(∑ A ∈ I, loss r k A.card) ≤ ((T \ D).card:ℝ) * h r k ∧
      ∀ A ∈ I, 2*(loss r k A.card + (k:ℝ)*(absent r E (D ∪ A) T).card) ≤
        ((T \ D).card:ℝ) * h r k := by
  have b := c.budget sub (c.parent_charge sub kt bad) (by omega)
  change (∑ A ∈ I, loss r k A.card) + _ ≤ _ at b
  have kk := Nat.cast_nonneg (α:=ℝ) k
  constructor
  · have le := card_le_card (c.crossing_bill (r:=r) T)
    linarith only [low,b,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) kk]
  intro A ha
  have single : loss r k A.card ≤ ∑ A ∈ I, loss r k A.card :=
    single_le_sum (f := fun J => loss r k J.card) (fun J hj => loss_nonneg hr rk (cap J hj)) ha
  have pair : ((mixed r I (W \ D) \ T.powersetCard r).card:ℝ) + (absent r E (D ∪ A) T).card ≤
      (absent r E W T).card := by exact_mod_cast c.two_bills (r:=r) ha T
  linarith only [low,b,single,mul_le_mul_of_nonneg_left pair kk]

lemma cost_failure (sub : T ⊆ W) (kt : T.card = k)
    (hr : 3 ≤ r) (rk : r ≤ k) (cap : ∀ A ∈ I, A.card ≤ k)
    (sparse : Sparse k W E) (size : 3*k < W.card)
    (bad : (k:ℝ)*edge r E T ≤ surplus r k E W)
    (low : 2 * k * ((mixed r I (T \ D)).card:ℝ) ≤ ((T \ D).card:ℝ) * h r k)
    (xp : 0 < (T \ D).card) : False := by
  obtain ⟨cost,single⟩ := c.bounds sub kt hr rk cap bad low
  have mass : 2*k < ∑ A ∈ I, A.card := by
    rw [c.count,card_sdiff_of_subset c.sub,c.size]
    omega
  have total := card_sdiff_add_card_inter T D
  have xk : (T \ D).card ≤ k := by omega
  obtain ⟨A,ha,share,big⟩ := prominent hr rk xp xk cap mass (c.root_count sub) cost
  have q : 2 * (T ∩ (D ∪ A)).card + (T \ D).card ≤ 2*k := by
    rw [c.cap_card ha]
    omega
  have b := large_cost hr rk xk (cap A ha) q big
  have lb := rooted (by omega) (potential r (by omega)) (sparse.mono (c.child ha))
    (c.child_card ha) (c.pos A ha) T
  linarith only [b,single A ha,mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α:=ℝ) k)]

end Petals
end MaderWindow.Many
end
end

-- ManyConclusion
section
noncomputable section
namespace MaderWindow.Many
open Finset OMA.S_arxiv_1808_00455
open scoped Classical
variable {r k a b x q : ℕ}

variable {n : ℕ} {W V U S X Z A D T e : Finset (Fin n)}
  {E I : Finset (Finset (Fin n))}

namespace Petals
variable (c : Petals k W D I E)
include c

lemma left_edge (hr : 3 ≤ r) (rk : r ≤ k) (cap : ∀ A ∈ I, A.card ≤ k)
    (pos : 0 < surplus r k E W) : 0 < (k:ℝ) * edge r E D := by
  have b := c.withdrawals (r:=r) (by omega) c.sub
  have h : 0 ≤ ∑ A ∈ I, bill r k E D A := by
    apply sum_nonneg
    intro A ha
    exact add_nonneg (loss_nonneg hr rk (cap A ha)) (by positivity)
  linarith only [pos,b,h,show 0 ≤ (k:ℝ)*(bridge r I D D \ E).card by positivity]

theorem many (hr : 3 ≤ r) (rk : r ≤ k) (size : 3*k < W.card)
    (uniform : ∀ e ∈ E, e.card = r) (sparse : Sparse k W E)
    (cap : ∀ A ∈ I, A.card ≤ k) (sub : T ⊆ W) (kt : T.card = k)
    (lo : LocalBound r k E I D T) (pos : 0 < surplus r k E W) :
    surplus r k E W + 1 ≤ (k:ℝ)*edge r E T := by
  apply strict_unit r E sub kt
  by_contra! bad
  obtain ⟨zd,b⟩ := c.bridge_charged (by omega) sub kt lo pos bad
  have lim := bridge_deduction hr c.apart zd b
  by_cases xp : 0 < (T \ D).card
  · exact c.cost_failure sub kt hr rk cap sparse size bad lim xp
  have ew : T = D := by
    apply eq_of_subset_of_card_le _ (c.size.trans kt.symm).le
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  subst T
  have ex : I.Nonempty := by
    have m : 2*k < ∑ A ∈ I, A.card := by
      rw [c.count,card_sdiff_of_subset c.sub,c.size]
      omega
    exact nonempty_iff_ne_empty.mpr (fun w => by rw [w,sum_empty] at m; omega)
  obtain ⟨A,ha⟩ := ex
  have single := (c.bounds sub kt hr rk cap bad lim).2 A ha
  rw [show (D \ D).card = 0 by omega,Nat.cast_zero,zero_mul] at single
  have le : (k:ℝ)*edge r E D ≤ surplus r k E (D ∪ A) := by
    rw [c.child_surplus r ha,bill]
    linarith only [single]
  have p := (c.left_edge hr rk cap pos).trans_le le
  have chk : surplus r k E (D ∪ A) + 1 ≤ (k:ℝ)*edge r E D :=
    window_strict (by omega) rk uniform (sparse.mono (c.child ha))
      (c.child_card ha) (c.pos _ ha) (by have := cap A ha; omega) subset_union_left c.size p
  linarith only [chk,le]

end Petals
end MaderWindow.Many
end
end

-- ManyEnd
section
open Finset OMA.S_arxiv_1808_00455 MaderWindow MaderWindow.Many
open scoped Classical

theorem OMA.solution : OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1.H1 := by
  intro k r hr rk n E uniform bad W size D sd kd left T st kt
  have sparse : Sparse k W E := sparse_of_not bad
  obtain ⟨I,c,cap⟩ := parts (by omega) uniform sd kd left
  apply c.many hr rk size uniform sparse cap st kt
  intro A ha
  have root : T ∩ A ⊆ (D ∪ A) \ D := by
    intro v hv
    have va := (mem_inter.mp hv).2
    exact mem_sdiff.mpr ⟨mem_union_right _ va,(mem_sdiff.mp (c.off ha va)).2⟩
  have b := MaderWindow.Tariff.short hr rk uniform (sparse.mono (c.child ha)) (c.child_card ha)
    (c.pos A ha) (cap A ha) subset_union_left kd root
  dsimp only [bill,loss,edge,h] at b ⊢
  refine ⟨by linarith only [b.1],?_⟩
  intro ep
  have g : 0 < ((T ∩ A).powersetCard r ∩ E).card := Nat.cast_pos.mp ep
  linarith only [b.2 g]
end
