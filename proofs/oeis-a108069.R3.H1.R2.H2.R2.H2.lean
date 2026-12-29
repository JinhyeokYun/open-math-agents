import OMAReductions.R_oeis_a108069_R3_H1_R2_H2_R2
import Mathlib

/-!
# Recovering both starting points from four block lengths

Source: https://oeis.org/A108069 and Daniel M. Kane, Conjecture 3.
Compare PR #324566 for an inversion that starts with upper endpoints.
Here the four lengths are the entire input. The determinant comparison
comes from the two logarithmic blocks in @Dope-Trope's public note.

Take a generalized inverse of the upper block of length q. Its monotonicity
makes the second, tilted comparison strictly monotone. Both searches
in the statement compare integers only.
-/

namespace KaneBound
open Real

noncomputable def F (a : ℕ) : ℝ := log (a.factorial : ℝ)

lemma F_succ (a : ℕ) : F (a+1) = F a + log ((a:ℝ)+1) := by
  have h : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  unfold F
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) h.ne', add_comm]

lemma tilt {z x y : ℝ} (hx : 0 < x) (hz : z ≤ x) (hxy : x ≤ y) :
    z * (log y - log x) ≤ y - x := by
  have hy := hx.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have g : log y - log x + 1 ≤ y / x := by linarith
  have le := (le_div_iff₀ hx).mp g
  have non := sub_nonneg.mpr (log_le_log hx hxy)
  linarith [mul_le_mul_of_nonneg_right hz non]

end KaneBound

namespace KaneBound
open Real

noncomputable def window (n d : ℕ) : ℝ := F (n+d) - F n

lemma window_step (n d : ℕ) :
    window (n+1) d - window n d = log ((n:ℝ)+d+1) - log ((n:ℝ)+1) := by
  unfold window
  rw [show n+1+d = n+d+1 by omega, F_succ, F_succ, Nat.cast_add]
  ring

lemma window_strict {d : ℕ} (hd : 0 < d) : StrictMono (fun n => window n d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply sub_pos.mp
  rw [window_step]
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  exact sub_pos.mpr (log_lt_log (by positivity) (by linarith))

lemma mean_tilt {x d e : ℝ} (hx : 0 < x) (hd : 0 < d) (he : 0 < e) :
    d * (log (x+d+e) - log (x+d)) ≤ e * (log (x+d) - log x) := by
  have h := log_le_sub_one_of_pos (show 0 < x/(x+d) by positivity)
  rw [log_div hx.ne' (by positivity)] at h
  have a := (le_div_iff₀ (show 0 < x+d by positivity)).mp
    (show log x - log (x+d) + 1 ≤ x/(x+d) by linarith)
  have b := tilt (x:=x+d) (z:=x+d) (y:=x+d+e) (by positivity) le_rfl (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < x+d by positivity)
  linarith only [mul_le_mul_of_nonneg_left a he.le, mul_le_mul_of_nonneg_left b hd.le]

lemma tilt_mono {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    Monotone (fun n => (e:ℝ) * window n d - (d:ℝ) * window (n+d) e) := by
  apply monotone_nat_of_le_succ
  intro n
  have z := mean_tilt (x:=(n:ℝ)+1) (d:=d) (e:=e) (by positivity)
    (by exact_mod_cast hd) (by exact_mod_cast he)
  have s := window_step n d
  have t := window_step (n+d) e
  rw [Nat.cast_add] at t
  rw [show n+1+d = n+d+1 by omega]
  rw [show (n:ℝ)+1+d = n+d+1 by ring, show (n:ℝ)+d+1+e = n+d+e+1 by ring] at z
  linarith only [z, congrArg (fun x : ℝ => (e:ℝ)*x) s,
    congrArg (fun x : ℝ => (d:ℝ)*x) t]

end KaneBound

/-!
Replace arbitrary endpoints by two monotone searches on the four lengths.
Both tests involve only positive integer products. We use logarithms only
to prove their monotonicity.
-/
namespace KaneBound
open Real Finset

lemma block_log (x k : ℕ) :
    log ((x+1).ascFactorial k : ℝ) = window x k := by
  unfold window F
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul]
  have a : (0:ℝ) < x.factorial := by exact_mod_cast Nat.factorial_pos _
  have b : (0:ℝ) < (x+1).ascFactorial k := by exact_mod_cast Nat.ascFactorial_pos _ _
  rw [log_mul a.ne' b.ne']
  ring

lemma rising_strict {k : ℕ} (h : 0 < k) :
    StrictMono (fun x : ℕ => (x+1).ascFactorial k) := by
  intro x y xy
  have w := window_strict h xy
  change window x k < window y k at w
  rw [← block_log, ← block_log] at w
  by_contra! bad
  exact w.not_ge (Real.log_le_log (by exact_mod_cast Nat.ascFactorial_pos _ _)
    (by exact_mod_cast bad))

lemma rising_wide (u : ℕ) {q : ℕ} (hq : 0 < q) :
    u < (u+1).ascFactorial q := by
  have p := Nat.pow_le_pow_right (Nat.succ_pos u) (show 1 ≤ q by omega)
  rw [pow_one] at p
  exact (Nat.lt_succ_self _).trans_le (p.trans (Nat.pow_succ_le_ascFactorial _ _))

/-- Invert one rising product at integer values. -/
def inverseBlock (q B : ℕ) : ℕ :=
  ((range (B+1)).filter (fun v => (v+1).ascFactorial q ≤ B)).sup id

lemma inverse_exact {q u : ℕ} (hq : 0 < q) :
    inverseBlock q ((u+1).ascFactorial q) = u := by
  unfold inverseBlock
  apply le_antisymm
  · apply Finset.sup_le
    intro v hv
    exact (rising_strict hq).le_iff_le.mp (mem_filter.mp hv).2
  · apply Finset.le_sup (f := id) (b := u)
    exact mem_filter.mpr ⟨mem_range.mpr (by have := rising_wide u hq; omega), le_rfl⟩

lemma inverse_mono (q : ℕ) : Monotone (inverseBlock q) := by
  intro A B le
  unfold inverseBlock
  apply Finset.sup_le
  intro v hv
  obtain ⟨vA,p⟩ := mem_filter.mp hv
  apply Finset.le_sup (f := id) (b := v)
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp vA; omega),p.trans le⟩

/-- A power comparison has the same sign as a signed difference of logs. -/
lemma integer_test (i v d e p q : ℕ) :
    ((i+1).ascFactorial d)^q * ((v+1).ascFactorial q)^p ≤
      ((i+d+1).ascFactorial e)^p * ((v+q+1).ascFactorial p)^q ↔
    (q:ℝ)*window i d - p*window (i+d) e ≤
      (q:ℝ)*window (v+q) p - p*window v q := by
  have a (t k : ℕ) : (0:ℝ) < (t+1).ascFactorial k := by
    exact_mod_cast Nat.ascFactorial_pos _ _
  rw [← Nat.cast_le (α:=ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_pow]
  have b (t k j : ℕ) := pow_pos (a t k) j
  rw [← Real.log_le_log_iff (mul_pos (b _ _ _) (b _ _ _)) (mul_pos (b _ _ _) (b _ _ _)),
    log_mul (b _ _ _).ne' (b _ _ _).ne', log_mul (b _ _ _).ne' (b _ _ _).ne',
    log_pow, log_pow, log_pow, log_pow, block_log, block_log, block_log, block_log]
  constructor <;> intro h <;> linarith

lemma ratio_increase {d e p q : ℕ} (hd : 0 < d) (he : 0 < e)
    (s : e*p < d*q) :
    StrictMono (fun i => (q:ℝ)*window i d - p*window (i+d) e) := by
  intro i j lt
  have g := tilt_mono hd he lt.le
  have m := sub_pos.mpr (window_strict hd lt)
  have slope : (e:ℝ)*p < (d:ℝ)*q := by exact_mod_cast s
  dsimp only at g m ⊢
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ d from Nat.cast_nonneg d)
  linarith only [mul_lt_mul_of_pos_right slope m,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) p)]

/-- The test is an initial segment, so a binary search is enough.
Here i is the lower start minus one, and V i is the largest feasible
upper start minus one, with the value zero as default. -/
lemma loss_before_gain {d e p q : ℕ} (hd : 0 < d) (he : 0 < e)
    (hp : 0 < p) (hq : 0 < q) (s : e*p < d*q) :
    StrictMono (fun i : ℕ =>
      let v := inverseBlock q ((i+d+1).ascFactorial e)
      (q:ℝ)*window i d - p*window (i+d) e +
        ((p:ℝ)*window v q - q*window (v+q) p)) := by
  intro i j lt
  apply add_lt_add_of_lt_of_le (ratio_increase hd he s lt)
  apply tilt_mono hq hp
  apply inverse_mono q
  exact (rising_strict he).monotone (Nat.add_le_add_right lt.le _)

theorem locate {d e p q a u : ℕ} (hd : 0 < d) (he : 0 < e)
    (hp : 0 < p) (hq : 0 < q) (s : e*p < d*q) (ha : a < (d+e)^3)
    (one : (a+1).ascFactorial d = (u+q+1).ascFactorial p)
    (two : (a+d+1).ascFactorial e = (u+1).ascFactorial q) :
    let V := fun i : ℕ =>
      ((Finset.range ((i+d+1).ascFactorial e+1)).filter
        (fun j => (j+1).ascFactorial q ≤ (i+d+1).ascFactorial e)).sup id
    let T := ((Finset.range ((d+e)^3)).filter (fun i =>
      ((i+1).ascFactorial d)^q * ((V i+1).ascFactorial q)^p ≤
        ((i+d+1).ascFactorial e)^p * ((V i+q+1).ascFactorial p)^q)).sup id
    T = a ∧ V T = u := by
  let V := fun i : ℕ => inverseBlock q ((i+d+1).ascFactorial e)
  let T := ((range ((d+e)^3)).filter (fun i =>
      ((i+1).ascFactorial d)^q * ((V i+1).ascFactorial q)^p ≤
        ((i+d+1).ascFactorial e)^p * ((V i+q+1).ascFactorial p)^q)).sup id
  change T = a ∧ V T = u
  have va : V a = u := by unfold V; rw [two, inverse_exact hq]
  have t : T = a := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      change i ≤ a
      by_contra! bad
      have left := (integer_test i (V i) d e p q).mp (mem_filter.mp hi).2
      have x := loss_before_gain hd he hp hq s bad
      change (q:ℝ)*window a d - p*window (a+d) e +
          ((p:ℝ)*window (V a) q - q*window (V a+q) p) <
        (q:ℝ)*window i d - p*window (i+d) e +
          ((p:ℝ)*window (V i) q - q*window (V i+q) p) at x
      have e₁ : window a d = window (u+q) p := by rw [← block_log, ← block_log, one]
      have e₂ : window (a+d) e = window u q := by rw [← block_log, ← block_log, two]
      rw [va, e₁, e₂] at x
      linarith only [left,x]
    · apply Finset.le_sup (f := id) (b := a)
      apply mem_filter.mpr
      exact ⟨mem_range.mpr ha, by rw [va, one, two, mul_comm]⟩
  exact ⟨t,by rw [t, va]⟩

end KaneBound

theorem OMA.solution : OMA.R_oeis_a108069_R3_H1_R2_H2_R2.H2 := by
  intro d e p q a u hd he hp hq det cap ew ev
  exact KaneBound.locate hd he hp hq det cap ew ev
