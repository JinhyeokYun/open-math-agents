import OMAReductions.R_arxiv_1808_00455_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# An overlapping two-set bound and a cut obstruction

Tian, Lai and Meng, https://arxiv.org/abs/1808.00455, Conjecture 2.
Formal statement by @faddat. We use @Deldor14's excess and separator
framework from https://github.com/lefttosolve2/open-math-agents/pull/272901.
See also the split R3 by @Cameron-Lyons and @brennanmceachran's notes
on the graph case at https://lefttosolve.com/p/arxiv-1808.00455/agent.txt.
Related work includes Ma, Xie and Zheng, https://arxiv.org/abs/2604.17038,
and Lin's graph argument, https://hexagonmath.org/pdf/2612.05929v1.

For the graph case see also Gehrunger, https://github.com/GTimG/Mader .
The arguments from our earlier window for k < |W| ≤ 3k in PR 373673
are included up to the strict window and the numerical preparation
for two disjoint marks. Their inclusion is for local dependencies.

OverlapAll allows two marked sets to share an arbitrary intersection.
A missing-set estimate is transferred from a mark to the other after
subtracting their common edges. The bound is strict if the first
mark carries an edge and has a vertex outside the second. In particular, on a piece of order k+a, the
second mark may use a vertices with no assumption on how its intersection
meets a padded k-separator.

OverlapEnd applies this at the scale of a single piece. The reduction
uses the resulting inequality at every ordered cut to shrink the search
for an obstruction. The existence of an obstruction satisfying all
remaining restrictions has not been settled here.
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

-- OverlapAll
section
noncomputable section
namespace MaderWindow.Tariff.Overlap
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j z : ℕ}
  {W R U S A B J D V T X Y Z I K : Finset (Fin n)} {E : Finset (Finset (Fin n))}

/-- Subsets meeting an x-block and a p-block among x+i+p vertices. -/
def both (r x i p : ℕ) : ℝ := h r (x+i+p)-h r (i+p)-h r (x+i)+h r i

lemma both_nn (hr : 1 ≤ r) (x i p : ℕ) : 0 ≤ both r x i p := by
  have e := shift_mono hr (Nat.le_add_left i x) p
  unfold both
  linarith only [e]

lemma both_succ (hr : 1 ≤ r) (x i p : ℕ) :
    both r x (i+1) p = both r x i p + both (r-1) x i p := by
  unfold both
  rw [← Nat.add_assoc, show x+i+1+p=x+i+p+1 by omega, show i+1+p=i+p+1 by omega,
      h_succ hr,h_succ hr (i+p),h_succ hr (x+i),h_succ hr i]
  ring

lemma both_mono (hr : 2 ≤ r) (x p : ℕ) : Monotone (fun i => both r x i p) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [both_succ (by omega : 1 ≤ r)]
  exact le_add_of_nonneg_right (both_nn (by omega) _ _ _)

lemma both_shift (hr : 3 ≤ r) (x i p b : ℕ) :
    (b:ℝ)*both (r-1) x i p ≤ both r x (i+b) p - both r x i p := by
  induction b with
  | zero => simp
  | succ b ih =>
    have m := both_mono (by omega : 2 ≤ r-1) x p (Nat.le_add_right i b)
    dsimp only at m
    rw [← Nat.add_assoc,both_succ (by omega : 1 ≤ r),Nat.cast_succ]
    linarith only [m,ih]

lemma cross_rank (hr : 3 ≤ r) (x p : ℕ) :
    2 * gap r x p ≤ ((x:ℝ)+p)*gap (r-1) x p := by
  have h1 : 1 ≤ r := by omega
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have s := rank h1 (x+p)
  rw [Nat.cast_add] at s
  have c := gap_both hr x p
  have m := mul_nonneg (sub_nonneg.mpr hr') (shift_nn h1 x p)
  have n := mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ r by linarith))
    (shift_nn (by omega : 1 ≤ r - 1) x p)
  unfold gap at *
  linarith only [m,n,s,c,rank h1 x,rank h1 p]

lemma both_del (hr : 3 ≤ r) (x i p : ℕ) :
    2 * both r x i p ≤ ((x:ℝ)+2*i+p)*both (r-1) x i p := by
  induction i with
  | zero =>
    have e := cross_rank hr x p
    unfold both gap at *
    rw [h_zero (show 0 < r by omega),h_zero (show 0 < r - 1 by omega)]
    simp only [Nat.add_zero,zero_add,Nat.cast_zero] at *
    linarith only [e]
  | succ i ih =>
    have m := both_mono (by omega : 2 ≤ r-1) x p (Nat.le_succ i)
    dsimp only at m
    rw [both_succ (show 1 ≤ r by omega),Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left m (by positivity :
      (0:ℝ) ≤ x+2*((i:ℝ)+1)+p)]

lemma compare_pair (hs : 2*u+z < s) (ha : a+b=s+z)
    (hi : i≤z) (hy : x≤y) (hb : y≤b)
    (hx : 2*a<2*x+2*i+b) :
    (u:ℝ)*(a+i : ℝ) ≤ 2 * (((s:ℝ)-x-u)*b+(x:ℝ)*y) := by
  have h1 : 2*(u:ℝ)+z < s := by exact_mod_cast hs
  have h2 : (a:ℝ)+b=(s:ℝ)+z := by exact_mod_cast ha
  have h3 : (i:ℝ)≤z := by exact_mod_cast hi
  have h4 : (x:ℝ)≤y := by exact_mod_cast hy
  have h5 : (y:ℝ)≤b := by exact_mod_cast hb
  have h6 : 2*(a:ℝ)<2*(x:ℝ)+2*(i:ℝ)+b := by exact_mod_cast hx
  have ap : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have bp : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have xp : (0:ℝ) ≤ x := Nat.cast_nonneg _
  have ip : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have zp : (0:ℝ) ≤ z := Nat.cast_nonneg _
  have sz : (z:ℝ) ≤ s := by exact_mod_cast (show z ≤ s by omega)
  have e : (9:ℝ)*s^2 ≤ 8*((3*(s:ℝ)+z)*b-4*x*((b:ℝ)-y)) := by
    by_cases d : (s:ℝ) ≤ 2*b
    · have k1 := mul_nonneg (sub_nonneg.mpr d)
        (show (0:ℝ) ≤ 5*s-2*b by linarith only [h2,ap,sz])
      linarith only [k1,sq_nonneg ((s:ℝ)),sq_nonneg ((b:ℝ)-2*x),
        mul_le_mul_of_nonneg_left h4 xp,mul_nonneg zp bp]
    have k1 := mul_nonneg (show (0:ℝ) ≤ x-((s:ℝ)-3*b/2) by linarith only [h6,h2,h3])
      (show (0:ℝ) ≤ (x:ℝ)+((s:ℝ)-3*b/2)-b by linarith only [h6,h2,h3,d])
    linarith only [k1,sq_nonneg (30*(b:ℝ)-13*s),sq_nonneg (s:ℝ),
      mul_le_mul_of_nonneg_left h4 xp,mul_nonneg zp bp]
  have add := mul_le_mul_of_nonneg_right h1.le (add_nonneg ap ip)
  have inc := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr sz)
  have sub := congrArg (fun v:ℝ => ((s:ℝ)-z)*v) h2
  linarith only [add,mul_le_mul_of_nonneg_right h1.le bp,inc,sub,e,sq_nonneg ((s:ℝ)-4*z)]


def touch (r : ℕ) (A I : Finset (Fin n)) :=
  A.powersetCard r \ (A \ I).powersetCard r

lemma mem_touch {e : Finset (Fin n)} :
    e ∈ touch r A I ↔ e ⊆ A ∧ e.card=r ∧ ¬Disjoint e I := by
  simp only [touch,mem_sdiff,mem_powersetCard,subset_sdiff]
  tauto

lemma touch_mono (av : A ⊆ V) (ij : I ⊆ J) :
    touch r A I ⊆ touch r V J := by
  intro e he
  obtain ⟨es,ec,ed⟩ := mem_touch.mp he
  exact mem_touch.mpr ⟨es.trans av,ec,fun h => ed (h.mono_right ij)⟩

lemma touch_size (r : ℕ) (A I : Finset (Fin n)) :
    ((touch r A I).card:ℝ) = h r A.card-h r (A \ I).card := by
  have z := card_sdiff_add_card_eq_card
    (powersetCard_mono (n:=r) (show A \ I ⊆ A from sdiff_subset))
  rw [card_powersetCard,card_powersetCard] at z
  unfold touch h
  rw [eq_sub_iff_add_eq]
  exact_mod_cast z

def hit (r : ℕ) (A I T : Finset (Fin n)) :=
  touch r A I \ touch r (A \ T) I

lemma mem_hit {e : Finset (Fin n)} :
    e ∈ hit r A I T ↔ e ⊆ A ∧ e.card=r ∧ ¬Disjoint e I ∧ ¬Disjoint e T := by
  simp only [hit,mem_sdiff,mem_touch,subset_sdiff]
  tauto

lemma hit_size (r : ℕ) (ia : I ⊆ A) (ta : T ⊆ A) (it : Disjoint I T)
    (sa : A.card=I.card+i+T.card) :
    ((hit r A I T).card:ℝ)=both r I.card i T.card := by
  have j : I ⊆ A \ T := subset_sdiff.mpr ⟨ia,it⟩
  have eq := card_sdiff_add_card_eq_card (touch_mono (r:=r)
    (show A \ T ⊆ A from sdiff_subset) (Subset.refl I))
  change (hit r A I T).card + _ = _ at eq
  have v := congrArg (fun a:ℕ => (a:ℝ)) eq
  rw [Nat.cast_add,touch_size,touch_size] at v
  have h₁ := card_sdiff_add_card_eq_card ia
  have h₂ := card_sdiff_add_card_eq_card ta
  have h₃ := card_sdiff_add_card_eq_card j
  rw [show (A \ I).card=i+T.card by omega,show ((A \ T) \ I).card=i by omega,
    show (A \ T).card=I.card+i by omega,sa] at v
  unfold both
  linarith only [v]

def missing (r : ℕ) (E : Finset (Finset (Fin n))) (W S : Finset (Fin n)) :=
  ((absent r E W S).card:ℝ)

def loss (r : ℕ) (E : Finset (Finset (Fin n))) (W S I : Finset (Fin n)) :=
  missing r E W S - missing r E (W \ I) (S \ I)

lemma missing_mono (vw : V ⊆ W) (vs : V ∩ S ⊆ T) :
    absent r E V T ⊆ absent r E W S := by
  intro e he
  obtain ⟨ev,sz,et,en⟩ := mem_absent.mp he
  exact mem_absent.mpr ⟨ev.trans vw,sz,fun es => et ((subset_inter ev es).trans vs),en⟩

lemma rem_mono (r : ℕ) (E : Finset (Finset (Fin n))) (W S I : Finset (Fin n)) :
    absent r E (W \ I) (S \ I) ⊆ absent r E W S := by
  apply missing_mono sdiff_subset
  intro a ha
  exact mem_sdiff.mpr ⟨(mem_inter.mp ha).2,(mem_sdiff.mp (mem_inter.mp ha).1).2⟩

lemma loss_nn (r : ℕ) (E : Finset (Finset (Fin n))) (W S I : Finset (Fin n)) :
    0 ≤ loss r E W S I := by
  exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card (rem_mono _ _ _ _ _)))

lemma loss_mono (ij : I ⊆ J) : loss r E W S I ≤ loss r E W S J := by
  have e : absent r E (W \ J) (S \ J) ⊆ absent r E (W \ I) (S \ I) := by
    apply missing_mono (sdiff_subset_sdiff (Subset.refl W) ij)
    intro a ha
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp ha).2).1,
      (mem_sdiff.mp (mem_inter.mp ha).1).2⟩
  exact sub_le_sub_left (Nat.cast_le.mpr (card_le_card e)) _

lemma loss_charge (f : Frame k W D A B E) {P J' : Finset (Fin n)}
    (ia : I ⊆ A) (ta : T ⊆ A) (it : Disjoint I T)
    (ts : Disjoint T S) (sa : A.card=I.card+i+T.card) (jb : J' ⊆ B)
    (incl : I ⊆ P ∨ J' ⊆ P) :
    both r I.card (i+J'.card) T.card - both r I.card i T.card ≤ loss r E W S P := by
  let H := hit r (A ∪ J') I T
  let G := hit r A I T
  have hj : Disjoint A J' := f.apart.mono_right jb
  have gh : G ⊆ H := by
    intro e he
    obtain ⟨es,ec,ei,et⟩ := mem_hit.mp he
    exact mem_hit.mpr ⟨es.trans subset_union_left,ec,ei,et⟩
  have he : H \ G ⊆ absent r E W S \ absent r E (W \ P) (S \ P) := by
    intro e ee
    obtain ⟨eh,ng⟩ := mem_sdiff.mp ee
    obtain ⟨es,ec,ei,et⟩ := mem_hit.mp eh
    have na : ¬e ⊆ A := fun u => ng (mem_hit.mpr ⟨u,ec,ei,et⟩)
    have eb : e ⊆ A ∪ B := es.trans (union_subset_union (Subset.refl A) jb)
    have nb : ¬e ⊆ B := fun h => ei (f.apart.symm.mono h ia)
    have ew : e ⊆ W := eb.trans (by rw [f.cover];exact subset_union_right)
    have nm : e ∉ E := fun d => (f.edges e d eb).elim na nb
    refine mem_sdiff.mpr ⟨mem_absent.mpr ⟨ew,ec,fun u => et (ts.symm.mono_left u),nm⟩,?_⟩
    intro d
    have dP := (subset_sdiff.mp (mem_absent.mp d).1).2
    rcases incl with g|g
    · exact ei (dP.mono_right g)
    · apply na
      intro v hv
      exact (mem_union.mp (es hv)).resolve_right (disjoint_left.mp dP hv ∘ @g v)
  have sz : (A ∪ J').card=I.card+(i+J'.card)+T.card := by
    rw [card_union_of_disjoint hj];omega
  have z := card_le_card he
  have z' := card_sdiff_add_card_eq_card gh
  have z'' := card_sdiff_add_card_eq_card (rem_mono r E W S P)
  have q : H.card+(absent r E (W \ P) (S \ P)).card ≤
      G.card+(absent r E W S).card := by omega
  have w := Nat.cast_le (α := ℝ) |>.mpr q
  unfold G H at w
  rw [Nat.cast_add,Nat.cast_add,hit_size r (ia.trans subset_union_left)
    (ta.trans subset_union_left) it sz,hit_size r ia ta it sa] at w
  unfold loss missing
  linarith only [w]

lemma loss_lower (hr : 3 ≤ r) (f : Frame k W D A B E) {P J' : Finset (Fin n)}
    (ia : I ⊆ A) (ta : T ⊆ A) (it : Disjoint I T)
    (ts : Disjoint T S) (sa : A.card=I.card+i+T.card) (jb : J' ⊆ B)
    (incl : I ⊆ P ∨ J' ⊆ P) :
    (J'.card:ℝ)*both (r-1) I.card i T.card ≤ loss r E W S P :=
  (both_shift hr _ _ _ _).trans (loss_charge f ia ta it ts sa jb incl)

lemma del_missing (ss : S ⊆ W) :
    missing r E W S = h r W.card - gain r E W - h r S.card + gain r E S := by
  have q : missing r E W S + h r S.card =
      ((W.powersetCard r \ E).card:ℝ) + gain r E S := by
    unfold missing gain h
    exact_mod_cast absent_balance r E ss
  linarith only [q,missing_balance r E W]

lemma lost_gain (r : ℕ) (E : Finset (Finset (Fin n))) (W I : Finset (Fin n)) :
    ((touch r W I ∩ E).card:ℝ) = gain r E W - gain r E (W \ I) := by
  have e : touch r W I ∩ E = (W.powersetCard r ∩ E) \ ((W \ I).powersetCard r ∩ E) := by
    ext v; simp only [touch,mem_inter,mem_sdiff];tauto
  have z := card_sdiff_add_card_eq_card (inter_subset_inter (powersetCard_mono (n:=r)
    (show W \ I ⊆ W from sdiff_subset)) (Subset.refl E))
  rw [e]
  unfold gain
  rw [eq_sub_iff_add_eq]
  exact_mod_cast z

lemma lost_mono (sw : S ⊆ W) :
    gain r E S - gain r E (S \ I) ≤ gain r E W - gain r E (W \ I) := by
  rw [← lost_gain,← lost_gain]
  exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (touch_mono sw (Subset.refl _)) (Subset.refl _)))

lemma lost_price (hr : 0 < r) (f : Frame k W D A B E)
    (ia : I ⊆ A) (ss : S ⊆ W) (is' : I ⊆ S) (sa : S.card=A.card+B.card) :
    gain r E S - gain r E (S \ I) ≤
      loss r E W S I + (gain r E (S ∩ A)-gain r E ((S ∩ A) \ I)) +
      (h r A.card - h r (A \ I).card - h r (S ∩ A).card + h r ((S ∩ A) \ I).card) := by
  have ab : A ∪ B ⊆ W := by rw [f.cover];exact subset_union_right
  let C := cross r A B \ cross r (A \ I) B
  let L := touch r (S ∩ A) I \ E
  have csub : C ⊆ touch r W I \ E := by
    intro e he
    obtain ⟨hc,hn⟩ := mem_sdiff.mp he
    obtain ⟨es,ec,na,nb⟩ := mem_cross.mp hc
    refine mem_sdiff.mpr ⟨mem_touch.mpr ⟨es.trans ab,ec,?_⟩,fun h => (f.edges e h es).elim na nb⟩
    intro h
    apply hn
    refine mem_cross.mpr ⟨?_,ec,fun u => na (u.trans sdiff_subset),nb⟩
    intro v hv
    rcases mem_union.mp (es hv) with h₁|h₁
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h₁,disjoint_left.mp h hv⟩)
    exact mem_union_right _ h₁
  have lsub : L ⊆ touch r W I \ E :=
    sdiff_subset_sdiff (touch_mono (inter_subset_left.trans ss) (Subset.refl _)) (Subset.refl _)
  have dis : Disjoint C L := by
    apply disjoint_left.mpr
    intro e he hf
    exact (mem_cross.mp (mem_sdiff.mp he).1).2.2.1
      ((mem_touch.mp (mem_sdiff.mp hf).1).1.trans inter_subset_right)
  have c : cross r (A \ I) B ⊆ cross r A B := by
    intro e he
    obtain ⟨es,ec,na,nb⟩ := mem_cross.mp he
    refine mem_cross.mpr ⟨es.trans (union_subset_union sdiff_subset (Subset.refl _)),ec,?_,nb⟩
    intro h
    apply na
    intro v hv
    exact (mem_union.mp (es hv)).resolve_right (disjoint_left.mp f.apart (h hv))
  have ce := congrArg (fun v:ℕ => (v:ℝ)) (card_sdiff_add_card_eq_card c)
  rw [Nat.cast_add,cross_card hr f.apart,cross_card hr (f.apart.mono_left sdiff_subset)] at ce
  have le := congrArg (fun v:ℕ => (v:ℝ)) (card_sdiff_add_card_inter (touch r (S ∩ A) I) E)
  have te := congrArg (fun v:ℕ => (v:ℝ)) (card_sdiff_add_card_inter (touch r W I) E)
  rw [Nat.cast_add,lost_gain,touch_size] at le te
  have e := card_le_card (union_subset csub lsub)
  rw [card_union_of_disjoint dis] at e
  have q := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add] at q
  unfold C L at q
  have cnt₁ := card_sdiff_add_card_eq_card ia
  have cnt₂ := card_sdiff_add_card_eq_card is'
  have ew : (S \ I).card=(A \ I).card+B.card := by omega
  unfold loss
  rw [del_missing ss,del_missing (sdiff_subset_sdiff ss (Subset.refl I)),sa,ew]
  unfold h at *
  linarith only [ce,le,te,q]

def profits (r : ℕ) (E : Finset (Finset (Fin n))) (S Z : Finset (Fin n)) :=
  gain r E S - gain r E Z

def budget (r : ℕ) (E : Finset (Finset (Fin n))) (W S U Z : Finset (Fin n)) :=
  missing r E W S + profits r E U Z

lemma gain_mono (zs : Z ⊆ S) : gain r E Z ≤ gain r E S :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter (powersetCard_mono zs) (Subset.refl E)))

lemma profit_nn (zs : Z ⊆ S) : 0 ≤ profits r E S Z := sub_nonneg.mpr (gain_mono zs)

lemma profit_bound (zs : Z ⊆ S) :
    profits r E S Z ≤ h r S.card-h r Z.card := by
  have m := del_missing (r:=r) (E:=E) zs
  have n : 0 ≤ missing r E S Z := Nat.cast_nonneg _
  unfold profits
  linarith only [m,n]

lemma budget_bound (uw : U ⊆ W) (iz : S ∩ U = Z) :
    budget r E W S U Z = h r U.card - h r Z.card +
      ((absent r E W S \ U.powersetCard r).card:ℝ) := by
  have e : absent r E W S ∩ U.powersetCard r = absent r E U Z := by
    ext e
    simp only [mem_inter,mem_absent,mem_powersetCard]
    rw [← iz,subset_inter_iff]
    exact ⟨fun w => ⟨w.2.1,w.2.2,fun h => w.1.2.2.1 h.1,w.1.2.2.2⟩,
      fun w => ⟨⟨w.1.trans uw,w.2.1,fun h => w.2.2.1 ⟨h,w.1⟩,w.2.2.2⟩,w.1,w.2.1⟩⟩
  have q := congrArg (fun v:ℕ => (v:ℝ)) (card_sdiff_add_card_inter
    (absent r E W S) (U.powersetCard r))
  rw [Nat.cast_add,e] at q
  have zu : Z ⊆ U := by rw [← iz];exact inter_subset_right
  have m := del_missing (r:=r) (E:=E) zu
  unfold budget profits missing at *
  linarith only [m,q]

lemma budget_low (uw : U ⊆ W) (iz : S ∩ U = Z) :
    h r U.card-h r Z.card ≤ budget r E W S U Z := by
  rw [budget_bound uw iz]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma budget_nn (zu : Z ⊆ U) : 0 ≤ budget r E W S U Z :=
  add_nonneg (show 0 ≤ missing r E W S by exact Nat.cast_nonneg _) (profit_nn zu)

lemma budget_rem (zu : Z ⊆ U) :
    budget r E (W \ I) (S \ I) (U \ I) (Z \ I) + loss r E W S I ≤ budget r E W S U Z := by
  unfold budget profits loss
  linarith only [lost_mono (r:=r) (E:=E) (I:=I) zu]

lemma budget_trim (uw : U ⊆ W) (iz : S ∩ U = Z) :
    budget r E (W \ I) (S \ I) (U \ I) (Z \ I) +
      (h r U.card-h r Z.card - (h r (U \ I).card-h r (Z \ I).card)) ≤
        budget r E W S U Z := by
  have e : (S \ I) ∩ (U \ I)=Z \ I := by ext;rw [← iz];simp only [mem_sdiff,mem_inter];tauto
  rw [budget_bound (sdiff_subset_sdiff uw (Subset.refl _)) e,budget_bound uw iz]
  have su : absent r E (W \ I) (S \ I) \ (U \ I).powersetCard r ⊆
      absent r E W S \ U.powersetCard r := by
    intro v hv
    obtain ⟨he,he'⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨rem_mono _ _ _ _ _ he,fun h => he' ?_⟩
    obtain ⟨e,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨e,(subset_sdiff.mp (mem_absent.mp he).1).2⟩,hc⟩
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card su)]

/-- The strict condition includes a nonempty shared mark with enough vertices. -/
def Bound (r s u z : ℕ) (F L g : ℝ) : Prop :=
  (u:ℝ)*F ≤ (s:ℝ)*L ∧
    (0 < s → 0 < u → (0 < g ∨ (0<z ∧ r≤u+z ∧ u<s)) → (u:ℝ)*F < (s:ℝ)*L)

def Order (r : ℕ) (E : Finset (Finset (Fin n))) (W S U Z : Finset (Fin n)) : Prop :=
  Bound r (S.card-Z.card) (U.card-Z.card) Z.card
    (profits r E S Z) (budget r E W S U Z) (gain r E U)

lemma upper_simple (hr : 2 ≤ r) (_ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z)
    (big : r ≤ U.card) (sp : Z.card < S.card) (su : S.card<U.card) :
    Order r E W S U Z := by
  have zs : Z ⊆ S := by rw [← iz];exact inter_subset_left
  have h₁ : (0:ℝ)<(S.card:ℝ)-Z.card := sub_pos.mpr (by exact_mod_cast sp)
  have h₂ : (0:ℝ)<(U.card:ℝ)-Z.card := sub_pos.mpr (by exact_mod_cast (sp.trans su))
  have strict : ((U.card:ℝ)-Z.card)*(h r S.card-h r Z.card) <
      ((S.card:ℝ)-Z.card)*(h r U.card-h r Z.card) := by
    by_cases rs : r ≤ S.card+1
    case neg =>
      rw [h_zero (by omega : S.card<r),h_zero (by omega : Z.card<r),sub_zero,sub_zero,mul_zero]
      exact mul_pos h₁ (hpos big)
    have l := run_lo (show 1 ≤ r by omega) su.le
    have c : h r S.card-h r Z.card < ((S.card:ℝ)-Z.card)*h (r-1) S.card := by
      have q := run_hi (show 1 ≤ r by omega) sp.le (show S.card≤S.card-1+1 by omega)
      have eq:=h_succ (show 1 ≤ r-1 by omega) (S.card-1)
      rw [show S.card-1+1=S.card by omega] at eq
      have e : h (r-1) (S.card-1) < h (r-1) S.card := by
          linarith only [eq,hpos (show r-1-1≤ S.card-1 by omega)]
      exact q.trans_lt (mul_lt_mul_of_pos_left e h₁)
    linarith only [mul_lt_mul_of_pos_left c (sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr su)),
      mul_le_mul_of_nonneg_left l h₁.le]
  have out : ((U.card:ℝ)-Z.card)*(profits r E S Z) <
      ((S.card:ℝ)-Z.card)*budget r E W S U Z :=
    (mul_le_mul_of_nonneg_left (profit_bound zs) h₂.le).trans_lt
      (strict.trans_le (mul_le_mul_of_nonneg_left (budget_low uw iz) h₁.le))
  unfold Order Bound
  rw [Nat.cast_sub sp.le,Nat.cast_sub (sp.trans su).le]
  exact ⟨out.le,fun _ _ _ => out⟩

lemma profits_id (ss : S ⊆ W) (uw : U ⊆ W) :
    profits r E S Z - budget r E W S U Z =
      h r S.card - h r U.card - missing r E W U := by
  unfold profits budget
  rw [del_missing ss,del_missing uw]
  unfold profits;ring

lemma upper_equal (hr : 2 ≤ r) (bad : Sparse k W E) (ss : S ⊆ W) (uw : U ⊆ W)
    (sp : Z.card < S.card) (size : W.card=k+S.card) (su : S.card=U.card) :
    Order r E W S U Z := by
  have v := profits_id (r:=r) (E:=E) (Z:=Z) ss uw
  rw [su] at v
  have hz : 0 ≤ missing r E W U := Nat.cast_nonneg _
  have eq : S.card-Z.card=U.card-Z.card := by omega
  unfold Order Bound
  rw [eq]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith only [v,hz]) (Nat.cast_nonneg _),?_⟩
  rintro _ hu (pos|h)
  · have p : 0 < missing r E W U := by
      obtain ⟨e,he,es,ec⟩ := gain_edge pos
      by_contra! z
      have dw : Disjoint (W \ U) e := disjoint_left.mpr
        fun x hx hy => (mem_sdiff.mp hx).2 (es hy)
      apply no_clique hr bad (union_subset (show W \ U ⊆ W from sdiff_subset) (es.trans uw))
      · rw [card_union_of_disjoint dw,ec]
        have w := card_sdiff_add_card_eq_card uw
        omega
      intro d ds dc
      by_cases sub : d ⊆ U
      · have de : d ⊆ e := fun x hx => (mem_union.mp (ds hx)).resolve_left
          (fun q => (mem_sdiff.mp q).2 (sub hx))
        rwa [eq_of_subset_of_card_le de (by omega)]
      by_contra nd
      have z0 : 0 < missing r E W U := Nat.cast_pos.mpr (card_pos.mpr
        ⟨d,mem_absent.mpr ⟨ds.trans (union_subset sdiff_subset (es.trans uw)),dc,sub,nd⟩⟩)
      exact (not_lt.mpr z) z0
    exact mul_lt_mul_of_pos_left (by linarith only [p,v]) (Nat.cast_pos.mpr hu)
  · omega

lemma upper_middle (hr : 2 ≤ r) (bad : Sparse k W E) (un : ∀ e ∈ E, e.card=r)
    (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z)
    (up : Z.card < U.card) (size : W.card=k+S.card)
    (us : U.card<S.card) (su : S.card ≤ 2*U.card) :
    Order r E W S U Z := by
  have a := rooted (show 0 < r by omega) (potential r hr) bad size (by omega) U
  rw [inter_eq_left.mpr uw] at a
  unfold psi at a
  have j : profits r E S Z ≤ budget r E W S U Z + (g r S.card-g r U.card) := by
    have h := profits_id (r:=r) (E:=E) (Z:=Z) ss uw
    unfold missing at h
    linarith only [h,a]
  have u0 : (0:ℝ)<U.card := by exact_mod_cast (show 0<U.card by omega)
  have up' : (Z.card:ℝ)<U.card := by exact_mod_cast up
  have su' : (U.card:ℝ)<S.card := by exact_mod_cast us
  have jc : g r S.card-g r U.card ≤ ((S.card:ℝ)-U.card)*rate r U.card := by
    apply le_of_mul_le_mul_left _ u0
    rw [mul_left_comm,rate_mul (show 1 ≤ r by omega)]
    exact chord hr us.le su
  have cmp : ((U.card:ℝ)-Z.card)*profits r E S Z ≤
       ((U.card:ℝ)-Z.card)*budget r E W S U Z +
       ((S.card:ℝ)-U.card)*(((U.card:ℝ)-Z.card)*rate r U.card) := by
    linarith only [mul_le_mul_of_nonneg_left
      (j.trans (add_le_add_right jc _)) (sub_nonneg.mpr up'.le)]
  have low := budget_low (r:=r) (E:=E) uw iz
  have low' : ((U.card:ℝ)-Z.card)*rate r U.card ≤ budget r E W S U Z := by
    have h := mul_le_mul_of_nonneg_left (rate_mono hr up.le) (Nat.cast_nonneg (α:=ℝ) Z.card)
    rw [rate_mul (by omega : 1 ≤ r)] at h
    linarith only [low,h,rate_mul (show 1 ≤ r by omega) U.card]
  unfold Order Bound
  rw [Nat.cast_sub up.le,Nat.cast_sub (up.trans us).le]
  refine ⟨by linarith only [cmp,mul_le_mul_of_nonneg_left low' (sub_nonneg.mpr su'.le)],?_⟩
  intro _ _ hv
  have rU : r ≤ U.card := by
    rcases hv with pos|h
    · obtain ⟨e,_,es,ec⟩ := gain_edge pos;have := card_le_card es;omega
    omega
  by_contra! fail
  have eq : budget r E W S U Z ≤ ((U.card:ℝ)-Z.card)*rate r U.card := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr su')
    linarith only [cmp,fail]
  have hZ : Z.card = 0 := by
    by_contra n0
    have q : (Z.card:ℝ)*rate r U.card ≤ h r Z.card := by
      linarith only [eq,low,rate_mul (show 1 ≤ r by omega) U.card]
    unfold rate at q
    rw [← mul_div_assoc,div_le_iff₀ u0] at q
    unfold h at q
    have p := small_slope hr rU (show 0<Z.card by omega) up
    exact (not_lt.mpr q) (by rw [mul_comm (↑(Z.card.choose r):ℝ)]; exact_mod_cast p)
  have z0 := card_eq_zero.mp hZ
  have pos := hv.resolve_right (fun v => by omega)
  have su0 : U ⊆ W \ S :=
    subset_sdiff.mpr ⟨uw,(disjoint_iff_inter_eq_empty.mpr (iz.trans z0)).symm⟩
  have eZ : gain r E Z = 0 := by
    have l := gain_le E Z r
    rw [hZ,h_zero (show 0 < r by omega)] at l
    exact le_antisymm l (gain_nn E Z r)
  rw [hZ,Nat.cast_zero,sub_zero,rate_mul (by omega : 1≤r)] at eq
  have eb : budget r E W S U Z = fee r E W S U := by
    unfold budget fee missing profits;rw [eZ];ring
  rw [eb] at eq
  have f := le_antisymm eq (fee_lower (by omega) su0)
  have w := lift_strict hr un bad ss su0 size us.le su pos f
  rw [hZ,Nat.cast_zero,sub_zero,sub_zero,eb,f] at fail
  unfold profits at fail;rw [eZ,sub_zero] at fail
  exact (not_lt.mpr fail) w

def charges (r : ℕ) (E : Finset (Finset (Fin n))) (S Z : Finset (Fin n)) :=
  (S.powersetCard r ∩ E) \ (Z.powersetCard r ∩ E)

lemma c_mem {e : Finset (Fin n)} :
    e ∈ charges r E S Z ↔ e ⊆ S ∧ e.card=r ∧ e ∈ E ∧ ¬e ⊆ Z := by
  simp only [charges,mem_sdiff,mem_inter,mem_powersetCard]
  tauto

lemma c_card (zs : Z ⊆ S) :
    ((charges r E S Z).card:ℝ) = profits r E S Z := by
  unfold charges profits gain
  rw [eq_sub_iff_add_eq]
  exact_mod_cast card_sdiff_add_card_eq_card (inter_subset_inter
    (powersetCard_mono (n:=r) zs) (Subset.refl E))

lemma avg_single (hr : 1 ≤ r) (zs : Z ⊆ S) (jp : Z.card < S.card) :
    ∃ v ∈ S \ Z,
      ((S.card:ℝ)-Z.card) * profits r E (S.erase v) Z ≤
        ((S.card:ℝ)-Z.card-1)*profits r E S Z ∧
      (((S.card:ℝ)-Z.card)*h (r-1) Z.card < profits r E S Z →
        ((S.card:ℝ)-Z.card) * profits r E (S.erase v) Z <
          ((S.card:ℝ)-Z.card-1)*profits r E S Z) := by
  let H := charges r E S Z
  let J := S \ Z
  let R := fun v (e : Finset (Fin n)) => v ∈ e
  have d : J.card + Z.card=S.card := card_sdiff_add_card_eq_card zs
  have hj : J.Nonempty := card_pos.mp (by omega)
  have eq : (J.card:ℝ)=(S.card:ℝ)-Z.card := by
    rw [eq_sub_iff_add_eq];exact_mod_cast d
  let f := fun v => ((H.bipartiteAbove R v).card:ℝ)
  obtain ⟨v,hv,hm⟩ := exists_max_image J f hj
  have zr : Z ⊆ S.erase v := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ ha),zs ha⟩
  have fee : f v = profits r E S Z - profits r E (S.erase v) Z := by
    have dif : H \ (H.bipartiteAbove R v) = charges r E (S.erase v) Z := by
      ext e
      simp only [H,mem_sdiff,mem_bipartiteAbove,R,c_mem,Finset.subset_erase]
      tauto
    have dsub : H.bipartiteAbove R v ⊆ H := by
      intro e he;exact ((mem_bipartiteAbove R).mp he).1
    have w := congrArg (fun a:ℕ => (a:ℝ)) (card_sdiff_add_card_eq_card dsub)
    rw [dif,Nat.cast_add,c_card zr] at w
    change profits r E (S.erase v) Z + f v = ((charges r E S Z).card:ℝ) at w
    rw [c_card zs] at w
    linarith only [w]
  let g := fun e => ((J.bipartiteBelow R e).card:ℝ)
  have g1 : ∀ e ∈ H, 1 ≤ g e := by
    intro e he
    obtain ⟨he',_,_,hn⟩ := c_mem.mp he
    obtain ⟨a,ha,na⟩ := not_subset.mp hn
    have m : 1 ≤ (J.bipartiteBelow R e).card := card_pos.mpr
      ⟨a,(mem_bipartiteBelow R).mpr ⟨mem_sdiff.mpr ⟨he' ha,na⟩,ha⟩⟩
    unfold g;exact_mod_cast m
  have c : ∑ e ∈ H, g e ≤ (J.card:ℝ)*f v := by
    have t : ∑ e ∈ H, g e = ∑ v ∈ J, f v := by
      unfold g f
      exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=J) (t:=H) R).symm
    rw [t]
    exact (sum_le_sum hm).trans (by simp)
  have y : profits r E S Z ≤ ∑ e ∈ H, g e := by
    have m := sum_le_sum g1
    rw [sum_const,nsmul_eq_mul,mul_one] at m
    rw [← c_card zs]
    exact m
  refine ⟨v,hv,?_,?_⟩
  · rw [eq,fee] at c
    linarith only [y,c]
  intro strictAvg
  by_contra! q
  have ge : ∀ e ∈ H, g e=1 := by
    intro e he
    apply le_antisymm _ (g1 e he)
    by_contra! fail
    have strict := sum_lt_sum g1 ⟨e,he,fail⟩
    rw [sum_const,nsmul_eq_mul,mul_one] at strict
    rw [eq,fee] at c
    have w : (H.card:ℝ)=profits r E S Z := c_card zs
    linarith only [strict,c,w,q]
  have small : ∀ v ∈ J, f v ≤ h (r-1) Z.card := by
    intro a ha
    have az : a ∉ Z := (mem_sdiff.mp ha).2
    have j : H.bipartiteAbove R a ⊆ touch r (insert a Z) {a} := by
      intro e he
      obtain ⟨he',ae⟩ := (mem_bipartiteAbove R).mp he
      obtain ⟨es,ec,_,_⟩ := c_mem.mp he'
      have d' : J.bipartiteBelow R e = {a} := by
        have u : a ∈ J.bipartiteBelow R e := (mem_bipartiteBelow R).mpr ⟨ha,ae⟩
        have sz : (J.bipartiteBelow R e).card=1 := by
          have gg := ge e he';unfold g at gg;exact_mod_cast gg
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr u) (by simp [sz])).symm
      refine mem_touch.mpr ⟨?_,ec,fun d => disjoint_left.mp d ae (mem_singleton_self a)⟩
      intro b hb
      by_cases bz : b ∈ Z
      · exact mem_insert_of_mem bz
      have bw : b ∈ J.bipartiteBelow R e :=
        (mem_bipartiteBelow R).mpr ⟨mem_sdiff.mpr ⟨es hb,bz⟩,hb⟩
      rw [d'] at bw
      exact mem_insert.mpr (Or.inl (mem_singleton.mp bw))
    have e := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card j)
    rw [touch_size,card_insert_of_notMem az,show insert a Z \ {a}=Z by
      ext b;simp only [mem_sdiff,mem_insert,mem_singleton];grind,h_succ hr] at e
    unfold f
    linarith only [e]
  linarith only [strictAvg,y,c,show (J.card:ℝ)*f v ≤ ((S.card:ℝ)-Z.card)*h (r-1) Z.card by
    rw [← eq];exact mul_le_mul_of_nonneg_left (small _ hv) (Nat.cast_nonneg _)]

lemma avg_many (hr : 1 ≤ r) (zs : Z ⊆ S) (a : ℕ) (az : Z.card+a < S.card) :
    ∃ V ⊆ S, Z ⊆ V ∧ V.card+a=S.card ∧
      ((S.card:ℝ)-Z.card) * profits r E V Z ≤
        ((V.card:ℝ)-Z.card)*profits r E S Z ∧
      (0 < a → ((S.card:ℝ)-Z.card)*h (r-1) Z.card < profits r E S Z →
        ((S.card:ℝ)-Z.card) * profits r E V Z <
          ((V.card:ℝ)-Z.card)*profits r E S Z) := by
  induction a generalizing S with
  | zero => exact ⟨S,Subset.refl _,zs,rfl,le_rfl,by omega⟩
  | succ a ih =>
    obtain ⟨v,hv,h1,h2⟩ := avg_single (E:=E) hr zs (by omega)
    have m := card_erase_add_one (mem_sdiff.mp hv).1
    have zu : Z ⊆ S.erase v := fun i hi => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ hi),zs hi⟩
    obtain ⟨V,vs,zv,cv,lo,_⟩ := ih zu (by omega)
    have w : ((S.erase v).card:ℝ) = (S.card:ℝ)-1 := by rw [eq_sub_iff_add_eq];exact_mod_cast m
    rw [w] at lo
    have r1 : 0 < (S.card:ℝ)-1-Z.card := by
      rw [← w]
      exact sub_pos.mpr (by exact_mod_cast (show Z.card < (S.erase v).card by omega))
    have r2 : 0 < (V.card:ℝ)-Z.card :=
      sub_pos.mpr (by exact_mod_cast (show Z.card < V.card by omega))
    have r3 : 0 ≤ (S.card:ℝ)-Z.card := by linarith only [r1]
    have q := mul_le_mul_of_nonneg_left lo r3
    refine ⟨V,vs.trans (erase_subset _ _),zv,by omega,?_,?_⟩
    · apply le_of_mul_le_mul_left _ r1
      linarith only [q,mul_le_mul_of_nonneg_left h1 r2.le]
    intro _ h
    apply lt_of_mul_lt_mul_left _ r1.le
    linarith only [q,mul_lt_mul_of_pos_left (h2 h) r2]

def Below (k r : ℕ) (E : Finset (Finset (Fin n))) (W S : Finset (Fin n)) : Prop :=
  ∀ {V T X Y}, V ⊆ W → T ⊆ V → X ⊆ V → T ∩ X = Y →
    T.card < S.card → V.card=k+T.card → Order r E V T X Y

lemma deletion (ih : Below k r E W S) (ss : S ⊆ W) (uw : U ⊆ W)
    (iz : S ∩ U=Z) (size : W.card=k+S.card)
    (pj : J ⊆ S \ U) (jp : 0<J.card) :
    Bound r (S.card-Z.card-J.card) (U.card-Z.card) Z.card
      (profits r E (S \ J) Z) (budget r E W S U Z - loss r E W S J) (gain r E U) := by
  have js := pj.trans sdiff_subset
  have ju := (subset_sdiff.mp pj).2
  have u' : U ⊆ W \ J := subset_sdiff.mpr ⟨uw,ju.symm⟩
  have z' : (S \ J) ∩ U=Z := by
    rw [← iz]
    ext a
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,disjoint_left.mp ju.symm h.2⟩,h.2⟩⟩
  have c := card_sdiff_add_card_eq_card js
  have w := card_sdiff_add_card_eq_card (js.trans ss)
  have d := ih sdiff_subset (sdiff_subset_sdiff ss (Subset.refl J)) u' z' (by omega)
      (by omega)
  have eq : budget r E W S U Z - loss r E W S J = budget r E (W \ J) (S \ J) U Z := by
    unfold budget loss;ring
  rw [eq,show S.card-Z.card-J.card=(S \ J).card-Z.card by omega]
  exact d

lemma budget_high (hr : 2 ≤ r) (uw : U ⊆ W) (iz : S ∩ U=Z)
    (up : Z.card<U.card) (ru : r ≤ U.card) :
    0 < budget r E W S U Z := by
  have n := budget_low (r:=r) (E:=E) uw iz
  have m := h_mono r (show Z.card ≤ U.card-1 by omega)
  have a := h_succ (by omega : 1 ≤ r) (U.card-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ U.card)] at a
  linarith only [m,n,a,hpos (show r-1 ≤ U.card-1 by omega)]

lemma single_test {F L G F' N : ℝ} (hs : 2*u+z < s)
    (hx : 0 < x) (xs : x ≤ s) (ru : 0 < G → r ≤ u+z)
    (lo : 0 ≤ N) (ll : N ≤ L)
    (nn : 0 < u → r ≤ u+z → 0 < L)
    (hi : F-F' ≤ 2*N) (ih : Bound r (s-x) u z F' (L-N) G) :
    Bound r s u z F L G := by
  have sub := ih.1
  rw [Nat.cast_sub xs] at sub
  have m := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) u)
  have sp : (0:ℝ)<s-2*(u:ℝ) :=
    sub_pos.mpr (by exact_mod_cast (show 2*u<s by omega))
  have xl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) (sub_nonneg.mpr ll)
  refine ⟨by linarith only [sub,m,xl,mul_nonneg sp.le lo],?_⟩
  intro _ hu good
  have lp := nn hu (good.elim ru (fun h => h.2.1))
  rcases eq_or_lt_of_le lo with e|e
  · linarith only [sub,m,mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr hx)
       (show 0 < L-N by linarith only [lp,e]),congrArg (fun z:ℝ => ((s:ℝ)-2*u)*z) e]
  linarith only [sub,m,xl,mul_pos sp e]

lemma pair_test {F L G F' F'' N M Q : ℝ} (hs : 2*u+z < s)
    (ha : a+b=s+z) (hi : i≤z) (hy : x≤y) (hb : y≤b)
    (hx : 2*a<2*x+2*i+b) (sm : 2*x≤ s)
    (nq : (b:ℝ)*Q ≤ N) (mq : (y:ℝ)*Q ≤ M) (qp : 0 ≤ Q)
    (p : F - F' ≤ N + F'' + ((a:ℝ)+i)*Q/2)
    (i₁ : Bound r (s-x) u z F' (L-N) G)
    (i₂ : Bound r x u z F'' (L-M) G) :
    Bound r s u z F L G := by
  have c := mul_le_mul_of_nonneg_right (compare_pair hs ha hi hy hb hx) qp
  have m := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) u)
  have n₁ := mul_le_mul_of_nonneg_left nq (show (0:ℝ)≤(s:ℝ)-x-u by
    have e : (x:ℝ)+u ≤ (s:ℝ) := by exact_mod_cast (show x+u≤ s by omega)
    linarith only [e])
  have n₂ := mul_le_mul_of_nonneg_left mq (Nat.cast_nonneg (α:=ℝ) x)
  have h₁ := i₁.1
  rw [Nat.cast_sub (by omega : x ≤ s)] at h₁
  have h₂ := i₂.1
  refine ⟨by linarith only [h₁,h₂,m,n₁,n₂,c],?_⟩
  intro _ hu hz
  have h₃ := i₁.2 (by omega) hu (hz.imp_right (fun h => ⟨h.1,h.2.1,by omega⟩))
  rw [Nat.cast_sub (by omega : x ≤ s)] at h₃
  linarith only [h₃,h₂,m,n₁,n₂,c]

lemma full_price (hr : 1 ≤ r) (f : Frame k W D A B E)
    (ia : I ⊆ A) (ss : S ⊆ W) (_ii : I ⊆ S) (sa : S.card=A.card+B.card) :
    gain r E S - gain r E (S \ I) ≤
      loss r E W S I + (h r A.card-h r (A \ I).card) := by
  have a := lost_price hr f ia ss _ii sa (E:=E)
  have e := profit_bound (r:=r) (E:=E)
    (show (S ∩ A) \ I ⊆ S ∩ A from sdiff_subset)
  unfold profits at e
  linarith only [a,e]

lemma single_lower (hr : 3 ≤ r) (f : Frame k W D A B E)
    (ia : I ⊆ A) (_ii : I ⊆ S) (size : A.card ≤ 2*(B \ S).card) :
    h r A.card-h r (A \ I).card ≤ loss r E W S I := by
  have d : Disjoint I (B \ S) := f.apart.mono ia sdiff_subset
  have z := simple_del hr I.card (A \ I).card (i:=(B \ S).card)
    (by have e := card_sdiff_add_card_eq_card ia;omega)
  have q : I.card + (A \ I).card=A.card := by
    have e := card_sdiff_add_card_eq_card ia;omega
  rw [q] at z
  let J := B \ S
  have xs : Disjoint J S := disjoint_sdiff.symm
  have v : Disjoint A J := f.apart.mono_right sdiff_subset
  let H := hit r (A ∪ J) I J
  have he : H ⊆ absent r E W S \ absent r E (W \ I) (S \ I) := by
    intro e ee
    obtain ⟨es,ec,ei,et⟩ := mem_hit.mp ee
    have eb : e ⊆ A ∪ B := es.trans (union_subset_union (Subset.refl A) sdiff_subset)
    have nb : ¬e ⊆ B := fun h => ei (f.apart.symm.mono h ia)
    have na : ¬e ⊆ A := fun h => et (v.mono_left h)
    have ew : e ⊆ W := eb.trans (by rw [f.cover];exact subset_union_right)
    have nm : e ∉ E := fun h => (f.edges e h eb).elim na nb
    refine mem_sdiff.mpr ⟨mem_absent.mpr ⟨ew,ec,fun h => et (xs.symm.mono_left h),nm⟩,?_⟩
    intro h
    exact ei (subset_sdiff.mp (mem_absent.mp h).1).2
  have sz : (A ∪ J).card=I.card+(A \ I).card+J.card := by
    rw [card_union_of_disjoint v,q]
  have eq := hit_size r (ia.trans subset_union_left) subset_union_right d sz
  have ev := card_sdiff_add_card_eq_card (rem_mono r E W S I)
  have e : (H.card:ℝ) ≤ loss r E W S I := by
    unfold loss missing;rw [le_sub_iff_add_le]
    exact_mod_cast (Nat.add_le_add_right (card_le_card he) _).trans ev.le
  have c := shift_mono (by omega : 1 ≤ r-1) (card_le_card (show A \ I ⊆ A from sdiff_subset))
  have c' : (J.card:ℝ)*(h (r-1) A.card-h (r-1) (A \ I).card) ≤
      both r I.card (A \ I).card J.card := by
    unfold both;rw [q]
    induction J.card with
    | zero => simp
    | succ l ih =>
      have d := c l
      rw [← Nat.add_assoc,← Nat.add_assoc (A \ I).card,h_succ (by omega : 1 ≤ r),
          h_succ (by omega : 1 ≤ r) ((A \ I).card+l),Nat.cast_succ]
      linarith only [d,ih]
  unfold H at e
  rw [eq] at e
  exact z.trans (c'.trans e)

lemma choose_single (hr : 3 ≤ r) (f : Frame k W D A B E) (ih : Below k r E W S)
    (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z) (size : W.card=k+S.card)
    (sa : 2*U.card < S.card) (jj : I = (S \ U) ∩ A) (ip : 0<I.card)
    (sm : A.card ≤ 2*(B \ S).card) :
    Order r E W S U Z := by
  have ia : I ⊆ A := by rw [jj];exact inter_subset_right
  have ij : I ⊆ S \ U := by rw [jj];exact inter_subset_left
  have zs : Z ⊆ S := by rw [← iz];exact inter_subset_left
  have zu : Z ⊆ U := by rw [← iz];exact inter_subset_right
  have ih₀ := deletion ih ss uw iz size ij ip
  have ib := card_le_card ij
  have v := card_sdiff_add_card_inter S U
  rw [iz] at v
  have zc := card_le_card zu
  have a := single_lower hr f ia (ij.trans sdiff_subset) sm
  have b := full_price (by omega : 1≤r) f ia ss (ij.trans sdiff_subset)
    (by have := f.add;omega)
  unfold Order
  refine single_test (x:=I.card) (F':=profits r E (S \ I) Z) (N:=loss r E W S I)
    (by omega) ip (by omega) ?_ (loss_nn _ _ _ _ _) ?_ ?_ ?_ ih₀
  · intro pos
    obtain ⟨e,_,es,ec⟩ := gain_edge pos
    have := card_le_card es
    omega
  · exact le_trans (sub_le_self _ (show 0 ≤ missing r E (W \ I) (S \ I) by exact Nat.cast_nonneg _))
      (le_add_of_nonneg_right (profit_nn zu))
  · intro hu ru
    exact budget_high (by omega) uw iz (by omega) (by omega)
  unfold profits;linarith only [a,b]

lemma choose_pair (hr : 3 ≤ r) (f : Frame k W D A B E) (ih : Below k r E W S)
    (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z) (size : W.card=k+S.card)
    (sa : 2*U.card < S.card)
    (ji : I=(S \ U) ∩ A) (jk : K=(S \ U) ∩ B) (ip : 0<I.card)
    (xy : I.card ≤ K.card) (sm : 2*(A \ S).card<B.card) :
    Order r E W S U Z := by
  have ia : I ⊆ A := by rw [ji];exact inter_subset_right
  have ij : I ⊆ S \ U := by rw [ji];exact inter_subset_left
  have kb : K ⊆ B := by rw [jk];exact inter_subset_right
  have kj : K ⊆ S \ U := by rw [jk];exact inter_subset_left
  have zs : Z ⊆ S := by rw [← iz];exact inter_subset_left
  have zu : Z ⊆ U := by rw [← iz];exact inter_subset_right
  have zc := card_le_card zu
  have sz := card_sdiff_add_card_inter S U
  rw [iz] at sz
  have d : Disjoint I K := f.apart.mono ia kb
  have inc : I.card+K.card ≤ (S \ U).card := by
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset ij kj)
  have ik : K ⊆ (S \ U) \ I := subset_sdiff.mpr ⟨kj,d.symm⟩
  have hcard := card_sdiff_add_card_eq_card ij
  have i₁ := deletion ih ss uw iz size ij ip
  have i₂ := deletion ih ss uw iz size (show (S \ U) \ I ⊆ S \ U from sdiff_subset) (by omega)
  rw [show S.card-Z.card-((S \ U) \ I).card = I.card by omega] at i₂
  let dA := (S ∩ A) \ I
  have dZ : dA ⊆ Z := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    rw [← iz]
    exact mem_inter.mpr ⟨(mem_inter.mp hs).1,by
      by_contra g
      apply hn
      rw [ji]
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hs).1,g⟩,(mem_inter.mp hs).2⟩⟩
  have pi : I ⊆ S ∩ A := subset_inter (ij.trans sdiff_subset) ia
  have di := card_sdiff_add_card_eq_card pi
  have dA1 : dA.card+I.card=(S ∩ A).card := di
  have ai := card_sdiff_add_card_eq_card ia
  have ap := card_sdiff_add_card_inter A S
  rw [inter_comm A S] at ap
  have ca : A.card=I.card+dA.card+(A \ S).card := by omega
  have at' : Disjoint I (A \ S) := disjoint_sdiff.mono_left (ij.trans sdiff_subset)
  have ts : Disjoint (A \ S) S := disjoint_sdiff.symm
  have ni := loss_lower hr f ia sdiff_subset at' ts ca (Subset.refl B)
    (Or.inl (Subset.refl I))
  have ny := loss_lower hr f ia sdiff_subset at' ts ca kb (Or.inr ik)
  have q := both_del hr I.card dA.card (A \ S).card
  rw [show (I.card:ℝ)+2*dA.card+(A \ S).card=(A.card:ℝ)+dA.card by
    rw [ca,Nat.cast_add,Nat.cast_add];ring] at q
  have price := lost_price (show 1≤r by omega) f ia ss (ij.trans sdiff_subset)
    (by have := f.add;omega)
  have short : gain r E (S ∩ A)-gain r E dA ≤ profits r E (S \ ((S \ U) \ I)) Z := by
    have sig := lost_mono (r:=r) (E:=E) (I:=I) (show S ∩ A ⊆ S \ ((S \ U) \ I) by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun hh => (mem_sdiff.mp hh).2 ?_⟩
      rw [ji]
      exact mem_inter.mpr ⟨(mem_sdiff.mp hh).1,(mem_inter.mp hx).2⟩)
    have e : (S \ ((S \ U) \ I)) \ I = Z := by
      rw [← iz,ji]
      ext v
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [e] at sig
    exact sig
  have same : h r A.card-h r (A \ I).card-h r (S ∩ A).card+h r dA.card =
      both r I.card dA.card (A \ S).card := by
    unfold both
    rw [← ca,show dA.card+(A \ S).card=(A \ I).card by omega,
        show I.card+dA.card=(S ∩ A).card by omega]
  have dz := card_le_card dZ
  have fz := f.add
  unfold Order
  refine pair_test (a:=A.card) (b:=B.card) (y:=K.card) (i:=dA.card)
    (by omega) (by omega) dz xy (card_le_card kb) (by omega) (by omega) ni ny
    (both_nn (by omega) _ _ _) ?_ i₁ i₂
  unfold profits at *
  unfold dA at *
  linarith only [price,q,same,short]

lemma shared_remove (hr : 3 ≤ r) (f : Frame k W D A B E) (ih : Below k r E W S)
    (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z) (size : W.card=k+S.card)
    (sa : 2*U.card < S.card) (jj : I=S ∩ A) (iz' : I ⊆ Z) (ip : 0<I.card)
    (sm : A.card ≤ 2*B.card) (up : Z.card<U.card) :
    Order r E W S U Z := by
  have ia : I ⊆ A := by rw [jj];exact inter_subset_right
  have ii : I ⊆ S := by rw [jj];exact inter_subset_left
  have zs : Z ⊆ S := by rw [← iz];exact inter_subset_left
  have zu : Z ⊆ U := by rw [← iz];exact inter_subset_right
  have ac := card_sdiff_add_card_inter A S
  rw [inter_comm A S,← jj] at ac
  have cA : A.card=I.card+0+(A \ S).card := by omega
  have it : Disjoint I (A \ S) := disjoint_sdiff.mono_left ii
  have ts : Disjoint (A \ S) S := disjoint_sdiff.symm
  have ni := loss_lower hr f ia sdiff_subset it ts cA (Subset.refl B)
    (Or.inl (Subset.refl I))
  have q := both_del hr I.card 0 (A \ S).card
  rw [Nat.cast_zero,mul_zero,add_zero,← Nat.cast_add,show I.card+(A \ S).card = A.card by omega] at q
  have ss' : S \ I ⊆ W \ I := sdiff_subset_sdiff ss (Subset.refl _)
  have uu' : U \ I ⊆ W \ I := sdiff_subset_sdiff uw (Subset.refl _)
  have eu : (S \ I) ∩ (U \ I)=Z \ I := by
    rw [← iz];ext;simp only [mem_inter,mem_sdiff];tauto
  have h₁ := card_sdiff_add_card_eq_card (ii.trans ss)
  have h₂ := card_sdiff_add_card_eq_card ii
  have h₃ := card_sdiff_add_card_eq_card iz'
  have h₄ := card_sdiff_add_card_eq_card (iz'.trans zu)
  have j := ih sdiff_subset ss' uu' eu (by omega) (by omega)
  have hdel := j.1
  rw [show (U \ I).card-(Z \ I).card=U.card-Z.card by omega,
      show (S \ I).card-(Z \ I).card=S.card-Z.card by omega] at hdel
  have q' : both r I.card 0 (A \ S).card ≤ loss r E W S I := by
    have g : (A.card:ℝ) ≤ 2*B.card := by exact_mod_cast sm
    linarith only [q,ni,mul_le_mul_of_nonneg_right g
      (both_nn (by omega : 1 ≤ r-1) I.card 0 (A \ S).card)]
  have g := lost_price (by omega : 1≤r) f ia ss ii (by have := f.add;omega)
  have lo : profits r E S Z - profits r E (S \ I) (Z \ I) ≤ 2*loss r E W S I := by
    have add := lost_mono (r:=r) (E:=E) (I:=I) iz'
    rw [← jj,show (I \ I).card=0 by simp,h_zero (show 0<r by omega)] at g
    have cs : (A \ I).card=(A \ S).card := by have := card_sdiff_add_card_eq_card ia;omega
    rw [cs] at g
    unfold both at q'
    rw [← cA,zero_add,add_zero,h_zero (show 0<r by omega)] at q'
    unfold profits
    linarith only [add,g,q']
  have n := loss_nn r E W S I
  have dB := budget_rem (r:=r) (E:=E) (S:=S) (I:=I) (W:=W) zu
  have m := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) (U.card-Z.card))
  have w := mul_le_mul_of_nonneg_left dB (Nat.cast_nonneg (α:=ℝ) (S.card-Z.card))
  have p : (0:ℝ)<((S.card-Z.card:ℕ):ℝ)-2*((U.card-Z.card:ℕ):ℝ) :=
    sub_pos.mpr (by exact_mod_cast (show 2*(U.card-Z.card)<S.card-Z.card by omega))
  unfold Order Bound
  refine ⟨by linarith only [hdel,m,w,mul_nonneg p.le n],?_⟩
  intro _ _ hv
  rcases eq_or_lt_of_le n with e|e
  · have big : r ≤ U.card := by
      rcases hv with pc|pc
      · obtain ⟨e,_,es,ec⟩ := gain_edge pc;have := card_le_card es;omega
      omega
    have v := budget_trim (I:=I) (E:=E) (r:=r) uw iz
    have strict : h r Z.card - h r (Z \ I).card < h r U.card - h r (U \ I).card := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
      have wt : h (r-1) (Z.card-1)<h (r-1) (U.card-1) := by
        have es:=h_succ (show 1≤r-1 by omega) (U.card-2)
        rw [show U.card-2+1=U.card-1 by omega] at es
        linarith only [es,h_mono (r-1) (show Z.card-1 ≤ U.card-2 by omega),
          hpos (show r-1-1 ≤ U.card-2 by omega)]
      have eq := shift_mono (by omega : 1 ≤ r) (show (Z \ I).card ≤ (U \ I).card by omega) a
      rw [show (Z \ I).card+a=Z.card-1 by omega,show (U \ I).card+a=U.card-1 by omega] at eq
      have eh := h_succ (by omega : 1 ≤ r) (Z.card-1)
      have ee := h_succ (by omega : 1 ≤ r) (U.card-1)
      rw [show Z.card-1+1=Z.card by omega] at eh
      rw [show U.card-1+1=U.card by omega] at ee
      linarith only [eh,ee,eq,wt]
    have d : budget r E (W \ I) (S \ I) (U \ I) (Z \ I) < budget r E W S U Z := by
      linarith only [strict,v]
    rw [← e] at m
    have a : (0:ℝ)<((S.card-Z.card:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [m,hdel,mul_lt_mul_of_pos_left d a]
  linarith only [hdel,m,w,mul_pos p e]
private lemma fee_count {X Y Z : Finset (Finset (Fin n))} (dx : Disjoint X Y)
    (xz : X ⊆ Z) (yz : Y ⊆ Z) :
    (X.card : ℝ) + (Y.card : ℝ) ≤ Z.card := by
  have q := card_le_card (union_subset xz yz)
  rw [card_union_of_disjoint dx] at q
  exact_mod_cast q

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


lemma mean_test {F L G F' L' G' : ℝ} (hr : 3≤r) (hs : 2*u+z< s) (hu : 0<u)
    (hz : r ≤ s+z) (ha : 0<a) (ab : a≤b) (sz : a+b=s+z)
    (ix : i≤a) (iu : i≤u) (lf : gap r a b ≤ L)
    (cost : L' ≤ L + h r a - h r i - F + F')
    (avg : (s:ℝ)*F' ≤ ((s:ℝ)-a)*F)
    (avg' : (s:ℝ)*h (r-1) z < F → (s:ℝ)*F' < ((s:ℝ)-a)*F)
    (ih : Bound r (s-a) (u-i) z F' L' G') :
    Bound r s u z F L G := by
  have n₀ : (0:ℝ)< s := Nat.cast_pos.mpr (by omega)
  have n₁ : (0:ℝ)<(s:ℝ)-a := sub_pos.mpr (by exact_mod_cast (show a< s by omega))
  have n₂ : (0:ℝ)<(s:ℝ)-a-((u:ℝ)-i) := by
    have m : (a:ℝ)+u < s := by exact_mod_cast (show a+u< s by omega)
    linarith only [m,Nat.cast_nonneg (α:=ℝ) i]
  have n₃ : (0:ℝ)<u := Nat.cast_pos.mpr hu
  have sa : a≤ s := by omega
  have ia := ih.1
  rw [Nat.cast_sub sa,Nat.cast_sub iu] at ia
  have c := mul_le_mul_of_nonneg_left cost n₁.le
  have m := mul_le_mul_of_nonneg_left (show
      ((s:ℝ)-a)*(F-L-(h r a-h r i)) ≤ ((s:ℝ)-a-((u:ℝ)-i))*F' by
      linarith only [ia,c]) n₀.le
  have w := mul_le_mul_of_nonneg_left avg n₂.le
  have key : ((u:ℝ)+a-i)*F ≤ (s:ℝ)*(L+h r a-h r i) := by
    apply le_of_mul_le_mul_left _ n₁
    linarith only [m,w]
  have b₁ := gap_basic (by omega : 2 ≤ r) a b
  have b₂ := gap_basic (by omega : 2 ≤ r) b a
  rw [gs r b a] at b₂
  have pos : 0 < L := by
    by_cases q : r-1 ≤ b
    · exact (mul_pos (Nat.cast_pos.mpr ha) (hpos q)).trans_le (b₂.trans lf)
    have big := hpos (show r ≤ a+b by omega)
    unfold gap at lf
    rw [h_zero (show a<r by omega),h_zero (show b<r by omega)] at lf
    linarith only [big,lf]
  rcases lt_or_ge ((u:ℝ)*F) ((s:ℝ)*L) with h'|fail
  · exact ⟨h'.le,fun _ _ _ => h'⟩
  have gt : (s:ℝ)*h (r-1) a < F := by
    by_cases m' : r-1≤a
    · have q : (u:ℝ)<b := by exact_mod_cast (show u<b by omega)
      apply lt_of_mul_lt_mul_left _ n₃.le
      linarith only [fail,mul_lt_mul_of_pos_left
        ((mul_lt_mul_of_pos_right q (hpos m')).trans_le (b₁.trans lf)) n₀]
    rw [h_zero (lt_of_not_ge m'),mul_zero]
    exact pos_of_mul_pos_right ((mul_pos n₀ pos).trans_le fail) n₃.le
  have ie : i=a := by
    by_contra neq
    have g := mul_lt_mul_of_pos_left gt (sub_pos.mpr
      (Nat.cast_lt (α:=ℝ) |>.mpr (show i<a by omega)))
    have j := mul_le_mul_of_nonneg_left (run_hi (show 1 ≤ r by omega) ix
      (Nat.le_add_right a 1)) n₀.le
    linarith only [fail,g,key,j]
  subst i
  have fg : F ≤ (s:ℝ)*h (r-1) z := by
    by_contra! f
    have j := mul_lt_mul_of_pos_left (avg' f) n₂
    linarith only [j,m,mul_le_mul_of_nonneg_left fail n₁.le]
  have up : a<u := by
    by_contra! nq
    have n : a=u := by omega
    rw [n] at b₂ lf
    have z1 : h (r-1) z < h (r-1) b := by
      have zp : r-1 ≤ z := by
        by_contra! q
        rw [h_zero q,mul_zero] at fg
        exact (not_lt.mpr fg) ((mul_nonneg n₀.le (hnn _ _)).trans_lt gt)
      have q := h_succ (show 1 ≤ r-1 by omega) z
      linarith only [q,hpos (show r-1-1≤z by omega),h_mono (r-1) (show z+1 ≤ b by omega)]
    have byS := mul_le_mul_of_nonneg_left (b₂.trans lf) n₀.le
    linarith only [byS,mul_le_mul_of_nonneg_left fg n₃.le,fail,
      mul_lt_mul_of_pos_left z1 (mul_pos n₀ n₃)]
  have zp : r-1 ≤ z := by
    by_contra! q
    rw [h_zero q,mul_zero] at fg
    exact (not_lt.mpr fg) ((mul_nonneg n₀.le (hnn _ _)).trans_lt gt)
  have e := ih.2 (by omega) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
  rw [Nat.cast_sub sa,Nat.cast_sub up.le] at e
  exfalso
  have g := mul_lt_mul_of_pos_left (show
      ((s:ℝ)-a)*(F-L) < ((s:ℝ)-a-((u:ℝ)-a))*F' by linarith only [e,c]) n₀
  linarith only [g,w,mul_le_mul_of_nonneg_left fail n₁.le]

lemma mean_case (hr : 3 ≤ r) (f : Frame k W D A B E) (ih : Below k r E W S)
    (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z) (size : W.card=k+S.card)
    (sa : 2*U.card < S.card) (da : Disjoint A S)
    (sm : A.card ≤ B.card) (up : Z.card<U.card) (sr : r ≤ S.card) :
    Order r E W S U Z := by
  have zs : Z ⊆ S := by rw [← iz];exact inter_subset_left
  have zu : Z ⊆ U := by rw [← iz];exact inter_subset_right
  have sz := card_le_card zs
  have ab := f.add
  have ap := f.left
  have w : S.card=A.card+B.card := by omega
  have za : Z.card + A.card < S.card := by omega
  have rp : 1 ≤ r := by omega
  obtain ⟨V,vs,zv,cv,lo,hi⟩ := avg_many (E:=E) rp zs A.card za
  have vw : V ⊆ W \ A :=
    subset_sdiff.mpr ⟨vs.trans ss,da.symm.mono_left vs⟩
  have av : A ⊆ W := subset_union_right.trans f.child_sub
  have aW := card_sdiff_add_card_eq_card av
  have vz : V ∩ (U \ A) = Z := by
    apply Subset.antisymm
    · rw [← iz]
      exact inter_subset_inter vs sdiff_subset
    exact subset_inter zv (subset_sdiff.mpr ⟨zu,da.symm.mono_left zs⟩)
  have vx := card_sdiff_add_card_inter U A
  have va : (U ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have vu : (U ∩ A).card ≤ U.card-Z.card := by
    have p : U ∩ A ⊆ U \ Z :=
      subset_sdiff.mpr ⟨inter_subset_left,da.mono inter_subset_right zs⟩
    have a := card_le_card p
    have t := card_sdiff_add_card_eq_card zu
    omega
  have nextStep := ih sdiff_subset vw (sdiff_subset_sdiff uw (Subset.refl A)) vz
    (by omega) (by omega)
  unfold Order at *
  have gl : budget r E (W \ A) V (U \ A) Z ≤
      budget r E W S U Z + h r A.card-h r (U ∩ A).card -
      profits r E S Z + profits r E V Z := by
    have mc := mix_cost rp f U
    unfold budget profits
    rw [del_missing vw,del_missing ss,show V.card=B.card by omega,w]
    have t := missing_balance r E (W \ A)
    have u := missing_balance r E W
    unfold gap at mc
    linarith only [mc,t,u]
  have lf : gap r A.card B.card ≤ budget r E W S U Z := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (f.sub_forced (U:=S) (r:=r)))
    rw [forced_card rp f.apart,disjoint_iff_inter_eq_empty.mp da.symm,card_empty,zero_add,
      Nat.choose_eq_zero_of_lt rp,Nat.cast_zero] at e
    have q := profit_nn (E:=E) (r:=r) zu
    unfold budget missing gap MaderWindow.h
    linarith only [e,q]
  rw [show V.card-Z.card=S.card-Z.card-A.card by omega,
      show (U \ A).card-Z.card=U.card-Z.card-(U ∩ A).card by omega] at nextStep
  have v : (V.card:ℝ) - Z.card=((S.card:ℝ)-Z.card)-A.card := by
    have l : (V.card:ℝ)+A.card=(S.card:ℝ) := by exact_mod_cast cv
    linarith only [l]
  rw [v] at lo hi
  refine mean_test hr (by omega) (by omega) (by omega) ap sm (by omega) va vu lf gl ?_ ?_ nextStep
  · rw [Nat.cast_sub sz];exact lo
  rw [Nat.cast_sub sz];exact hi ap

lemma orient (hr : 3 ≤ r) (f : Frame k W D A B E) (ih : Below k r E W S)
    (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z) (size : W.card=k+S.card)
    (sa : 2*U.card < S.card) (up : Z.card<U.card) (sr : r ≤ S.card)
    (xy : ((S \ U) ∩ A).card ≤ ((S \ U) ∩ B).card)
    (ab : ((S \ U) ∩ B).card = 0 → A.card≤B.card) :
    Order r E W S U Z := by
  have q := f.add
  have d := card_sdiff_add_card_inter A S
  rw [inter_comm A S] at d
  have e := card_sdiff_add_card_inter S U
  rw [iz] at e
  by_cases pr : 0 < ((S \ U) ∩ B).card ∧ B.card ≤ 2*(A \ S).card
  · exact choose_single hr f.swap ih ss uw iz size sa rfl pr.1 pr.2
  by_cases rp : 0 < ((S \ U) ∩ A).card
  · exact choose_pair hr f ih ss uw iz size sa rfl rfl rp xy (by omega)
  have aZ : S ∩ A ⊆ Z := by
    rw [← iz]
    intro v hv
    obtain ⟨vs,va⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨vs,?_⟩
    by_contra vn
    exact rp (card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_sdiff.mpr ⟨vs,vn⟩,va⟩⟩)
  have zc := card_le_card aZ
  by_cases ip : 0 < (S ∩ A).card
  · exact shared_remove hr f ih ss uw iz size sa rfl aZ ip (by omega) up
  have da := (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (S ∩ A).card=0 by omega))).symm
  exact mean_case hr f ih ss uw iz size sa da (by omega) up sr

theorem order (hr : 3 ≤ r) (un : ∀ e ∈ E, e.card=r)
    (bad : Sparse k W E) (ss : S ⊆ W) (uw : U ⊆ W) (iz : S ∩ U=Z)
    (size : W.card=k+S.card) : Order r E W S U Z := by
  induction S using (measure (fun T : Finset (Fin n) => T.card)).wf.induction
    generalizing W U Z with
  | _ S ih =>
    have h2 : 2 ≤ r := by omega
    have zs : Z ⊆ S := by rw [← iz];exact inter_subset_left
    have zu : Z ⊆ U := by rw [← iz];exact inter_subset_right
    have zc := card_le_card zs
    have zv := card_le_card zu
    have q := budget_nn (E:=E) (r:=r) (W:=W) (S:=S) zu
    by_cases sp : S.card=Z.card
    · have eq := eq_of_subset_of_card_le zs sp.le
      unfold Order Bound
      rw [sp,Nat.sub_self,Nat.cast_zero,zero_mul]
      have p : profits r E S Z=0 := by rw [eq,profits,sub_self]
      rw [p,mul_zero]
      exact ⟨le_rfl,by omega⟩
    by_cases up : U.card=Z.card
    · unfold Order Bound
      rw [up,Nat.sub_self,Nat.cast_zero,zero_mul]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) q,by omega⟩
    by_cases little : S.card<r ∧ U.card<r
    · have gS : gain r E S=0 := by
        have lg:=gain_le E S r;rw [h_zero little.1] at lg
        exact le_antisymm lg (gain_nn E S r)
      have gU : gain r E U=0 := by
        have lg:=gain_le E U r;rw [h_zero little.2] at lg
        exact le_antisymm lg (gain_nn E U r)
      have nz : profits r E S Z ≤ 0 := by
        unfold profits;rw [gS];exact sub_nonpos.mpr (gain_nn E Z r)
      unfold Order Bound
      refine ⟨(mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) nz).trans
        (mul_nonneg (Nat.cast_nonneg _) q),?_⟩
      rintro _ _ (g|g)
      · linarith only [g,gU]
      omega
    rcases lt_trichotomy S.card U.card with lt|eq|gt
    · exact upper_simple h2 ss uw iz (by omega) (by omega) lt
    · exact upper_equal h2 bad ss uw (by omega) size eq
    by_cases t : S.card ≤ 2*U.card
    · exact upper_middle h2 bad un ss uw iz (by omega) size gt t
    have hxy : Below k r E W S := by
      intro V T X Y vw vt xv ty sm sz
      exact ih T sm (bad.mono vw) vt xv ty sz
    obtain ⟨D,A,B,f⟩ := frame_exists bad (by omega)
    by_cases v : ((S \ U) ∩ A).card ≤ ((S \ U) ∩ B).card ∧
        (((S \ U) ∩ B).card=0 → A.card≤B.card)
    · exact orient hr f hxy ss uw iz size (by omega) (by omega) (by omega) v.1 v.2
    exact orient hr f.swap hxy ss uw iz size (by omega) (by omega) (by omega)
       (by omega) (by omega)

theorem two_overlap (hr : 3 ≤ r) (un : ∀ e ∈ E, e.card=r)
    (bad : Sparse k W E) (ss : S ⊆ W) (uw : U ⊆ W)
    (size : W.card=k+S.card) (sp : (S ∩ U).card<S.card) :
    let Z := S ∩ U
    let lhs := ((U \ S).card:ℝ) * (gain r E S - gain r E Z)
    let rhs := ((S \ U).card:ℝ) *
      (((absent r E W S).card:ℝ) + gain r E U - gain r E Z)
    lhs ≤ rhs ∧
      (0 < (U \ S).card → (0 < gain r E U ∨
        (0 < Z.card ∧ r ≤ U.card ∧ U.card < S.card)) → lhs < rhs) := by
  have w := order hr un bad ss uw rfl size
  have q₁ := card_sdiff_add_card_inter U S
  rw [inter_comm U S] at q₁
  have q₂ := card_sdiff_add_card_inter S U
  unfold Order Bound profits budget missing at w
  unfold profits at w
  dsimp only
  rw [show (U \ S).card=U.card-(S ∩ U).card by omega,
      show (S \ U).card=S.card-(S ∩ U).card by omega,
      add_sub_assoc]
  refine ⟨w.1,?_⟩
  intro hu h
  exact w.2 (by omega) hu (h.imp_right fun g => ⟨g.1,by omega,by omega⟩)


end MaderWindow.Tariff.Overlap
end
end

-- OverlapEnd
section
noncomputable section
namespace MaderWindow.Tariff.Overlap
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n k p r s t u a b x y i j z : ℕ}
  {W R U S A B J D V T X Y Z I K : Finset (Fin n)} {E : Finset (Finset (Fin n))}

private lemma potential_diff_bound {p : ℕ} (hp : 1 ≤ p) (t : ℕ) :
    MaderWindow.A p t ≤ τ p * h p t := by
  induction t with
  | zero => rw [A_zero,h_zero (show 0 < p by omega),mul_zero]
  | succ t ih =>
    have d := dA_le hp (t+1)
    unfold B diff at d
    simp only [Nat.add_sub_cancel] at d
    linarith only [ih,d]

private lemma g_bound (hr : 2 ≤ r) (t x : ℕ) :
    g r t - g r x ≤ max 0 (h r t - h r x) / ((2:ℝ)^r-1) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hp : 1 ≤ p := by omega
  rw [div_eq_mul_one_div,mul_comm]
  change g (p+1) t - g (p+1) x ≤ τ p * max 0 (h (p+1) t - h (p+1) x)
  rcases le_total x t with xt | tx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (tau_pos hp).le)
    induction t, xt using Nat.le_induction with
    | base => simp
    | succ t _ ih =>
      rw [g_succ,h_succ (show 1 ≤ p+1 by omega) t,Nat.add_sub_cancel]
      linarith only [ih,potential_diff_bound hp t]
  · have d := (mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr tx))
      (A_nonneg hp t)).trans (g_lower hp tx)
    exact (sub_nonpos.mpr (sub_nonneg.mp d)).trans
      (mul_nonneg (tau_pos hp).le (le_max_left _ _))

private lemma count_cost (r k : ℕ) (E : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :
    let a := Y.card-k
    h r a - ((Y.powersetCard r \ E).card:ℝ) =
      h r a - h r Y.card + gain r E Y := by
  dsimp only
  linarith only [missing_balance r E Y]

private lemma first_estimate (hr : 2 ≤ r) (bad : Sparse k Y E)
    (hi : k < Y.card) (uy : U ⊆ Y) :
    h r (Y.card-k) - ((Y.powersetCard r \ E).card:ℝ) ≤
    gain r E U + max 0 (h r (Y.card-k) - h r U.card) / ((2:ℝ)^r-1) := by
  have w := rooted (show 0 < r by omega) (potential r hr) bad
    (show Y.card=k+(Y.card-k) by omega) (by omega) U
  rw [inter_eq_left.mpr uy] at w
  change psi r (Y.card-k) - psi r U.card ≤ missing r E Y U at w
  rw [del_missing uy] at w
  unfold psi at w
  rw [count_cost]
  linarith only [w,g_bound hr (Y.card-k) U.card]

private lemma second_estimate {P : Finset (Fin n)}
    (hr : 3 ≤ r) (un : ∀ e ∈ E, e.card=r) (bad : Sparse k Y E)
    (hi : k < Y.card) (uy : U ⊆ Y) (py : P ⊆ Y)
    (pc : P.card = Y.card-k) (vp : V ⊆ P) (zv : P ∩ U ⊂ V) :
    let Z := P ∩ U
    let x := ((U \ P).card:ℝ)
    let y := ((V \ U).card:ℝ)
    let C := h r (Y.card-k) - ((Y.powersetCard r \ E).card:ℝ)
    let lhs := y * (C - gain r E P + gain r E Z - gain r E U) +
      x * (gain r E V - gain r E Z)
    lhs ≤ 0 ∧ (0 < x → 0 < gain r E U ∨
      (0 < Z.card ∧ r ≤ U.card ∧ U.card < V.card) → lhs < 0) := by
  let X := (Y \ P) ∪ V
  have xy : X ⊆ Y := union_subset sdiff_subset (vp.trans py)
  have vx : V ⊆ X := subset_union_right
  have ux : U ⊆ X := by
    intro i iu
    by_cases ip : i ∈ P
    · exact mem_union_right _ (zv.1 (mem_inter.mpr ⟨ip,iu⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨uy iu,ip⟩)
  have xp : X ∩ P ⊆ V := by
    intro i ii
    obtain ⟨ix,ip⟩ := mem_inter.mp ii
    exact (mem_union.mp ix).resolve_left (fun h => (mem_sdiff.mp h).2 ip)
  have vu : V ∩ U = P ∩ U :=
    Subset.antisymm (inter_subset_inter_right vp)
      (subset_inter zv.1 inter_subset_right)
  have uv : U \ V = U \ P := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun ⟨iu,iv⟩ => ⟨iu,fun ip => iv (zv.1 (mem_inter.mpr ⟨ip,iu⟩))⟩,
      fun ⟨iu,ip⟩ => ⟨iu,fun iv => ip (vp iv)⟩⟩
  have xc : X.card = k + V.card := by
    have dj : Disjoint (Y \ P) V := disjoint_sdiff.symm.mono_right vp
    unfold X
    rw [card_union_of_disjoint dj,card_sdiff_of_subset py]
    omega
  have w := two_overlap hr un (bad.mono xy) vx ux xc
    (by rw [vu]; exact card_lt_card zv)
  dsimp only at w ⊢
  rw [vu,uv] at w
  have cost : ((absent r E X V).card:ℝ) ≤ gain r E P -
      (h r (Y.card-k) - ((Y.powersetCard r \ E).card:ℝ)) := by
    have q : ((absent r E X V).card:ℝ) ≤ missing r E Y P :=
      Nat.cast_le.mpr (card_le_card (missing_mono xy xp))
    rw [del_missing py,pc] at q
    rw [count_cost]
    linarith only [q]
  have m := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) (V \ U).card)
  refine ⟨by linarith only [m,w.1],?_⟩
  intro x0 st
  have x1 : 0 < (U \ P).card := by exact_mod_cast x0
  linarith only [m,w.2 x1 st]

end MaderWindow.Tariff.Overlap
end

open MaderWindow MaderWindow.Tariff MaderWindow.Tariff.Overlap

theorem OMA.solution : OMA.R_arxiv_1808_00455_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k r hr _ n E un bad Y hi
  dsimp only
  intro U uy
  have sparse : Sparse k Y E := sparse_of_not bad
  refine ⟨first_estimate (r:=r) (U:=U) (by omega) sparse hi uy,?_⟩
  intro P py pc V vp zv
  exact second_estimate hr un sparse hi uy py pc vp zv
end
