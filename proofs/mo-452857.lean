import OMAStatements.S_mo_452857

-- Problem: mo-452857, a sequence whose block sums give OEIS A343685.
-- Proof: with s(n) = sum_(k < 2^n) b(k), splitting k < 2^(n+1) into 2k and 2k+1 and using
-- wt(2k) = wt(k), wt(2k+1) = wt(k)+1, g(2k, j) = g(k, j) (j >= 1), g(2k+1, j+1) = g(k, j) gives, for the weights
-- H(m, j) = (-1)^j j! m! / (j+m+1)! (which satisfy H(m+1, j) = H(m, j) + H(m, j+1)) and
-- G(n, m) = sum_(k < 2^n) sum_(j < wt k) H(m, j) b(g(k, j+1)), the relation G(n+1, m) = s(n)/(m+1) + G(n, m+1).
-- Hence G(n, m) = sum_(i<n) s(i)/(m+n-i) and s(n+1) = 2 s(n) + sum_(i<=n) s(i)/(n+1-i), which is the recurrence of
-- a(n)/n!.

namespace W11

open OMA.S_mo_452857

lemma wt_zero : wt 0 = 0 := by
  rw [wt]

lemma wt_double (k : ℕ) : wt (2 * k) = wt k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h, wt]
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    rw [h1, h2, add_zero]

lemma wt_double_succ (k : ℕ) : wt (2 * k + 1) = wt k + 1 := by
  rw [wt]
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [h1, h2]

lemma f_zero : f 0 = 0 := by
  rw [f]

lemma f_double (k : ℕ) : f (2 * k) = k := by
  cases k with
  | zero => exact f_zero
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h, f]
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    rw [if_pos h2, h1]

lemma f_double_succ (k : ℕ) : f (2 * k + 1) = f k := by
  rw [f]
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
  rw [if_neg h2, h1]

lemma g_zero (k : ℕ) : g k 0 = k := rfl

lemma g_even (k : ℕ) (j : ℕ) : g (2 * k) (j + 1) = g k (j + 1) := by
  induction j with
  | zero =>
    show f (2 * k - 1) = f (k - 1)
    cases k with
    | zero => rfl
    | succ k =>
      have h : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h, f_double_succ, Nat.add_sub_cancel]
  | succ j ih =>
    show f (g (2 * k) (j + 1) - 1) = f (g k (j + 1) - 1)
    rw [ih]

lemma g_odd (k : ℕ) (j : ℕ) : g (2 * k + 1) (j + 1) = g k j := by
  induction j with
  | zero =>
    show f (2 * k + 1 - 1) = k
    rw [Nat.add_sub_cancel, f_double]
  | succ j ih =>
    show f (g (2 * k + 1) (j + 1) - 1) = f (g k j - 1)
    rw [ih]

lemma sum_Icc_one (F : ℕ → ℚ) (w : ℕ) :
    ∑ j ∈ Finset.Icc 1 w, F j = ∑ j ∈ Finset.range w, F (j + 1) := by
  induction w with
  | zero => simp
  | succ w ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_double (F : ℕ → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), F k = ∑ k ∈ Finset.range N, (F (2 * k) + F (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- `H m j = (-1)^j * integral of x^j (1-x)^m over [0,1]` -/
noncomputable def H (m j : ℕ) : ℚ :=
  (-1) ^ j * ((j.factorial : ℚ) * (m.factorial : ℚ)) / ((j + m + 1).factorial : ℚ)

lemma H_succ (m j : ℕ) : H (m + 1) j = H m j + H m (j + 1) := by
  unfold H
  have e1 : j + (m + 1) + 1 = (j + m + 1) + 1 := by ring
  have e2 : j + 1 + m + 1 = (j + m + 1) + 1 := by ring
  rw [e1, e2]
  have h3 : (((j + m + 1) + 1).factorial : ℚ) = ((j : ℚ) + m + 2) * ((j + m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h1, h2, h3, pow_succ]
  have hpos : ((j + m + 1).factorial : ℚ) ≠ 0 := by positivity
  have hpos2 : ((j : ℚ) + m + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma H_zero_right (m : ℕ) : H m 0 = 1 / ((m : ℚ) + 1) := by
  unfold H
  have e1 : 0 + m + 1 = m + 1 := by ring
  rw [e1, Nat.factorial_succ, Nat.factorial_zero]
  have hpos : (m.factorial : ℚ) ≠ 0 := by positivity
  have hpos2 : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma H_zero_left (j : ℕ) : H 0 j = (-1) ^ j / ((j : ℚ) + 1) := by
  unfold H
  have e1 : j + 0 + 1 = j + 1 := by ring
  rw [e1, Nat.factorial_succ, Nat.factorial_zero]
  have hpos : (j.factorial : ℚ) ≠ 0 := by positivity
  have hpos2 : ((j : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

noncomputable def G (b : ℕ → ℚ) (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.range (wt k), H m j * b (g k (j + 1))

lemma G_succ (b : ℕ → ℚ) (n m : ℕ) :
    G b (n + 1) m = H m 0 * (∑ k ∈ Finset.range (2 ^ n), b k) + G b n (m + 1) := by
  unfold G
  rw [pow_succ', sum_double, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [wt_double, wt_double_succ, Finset.sum_range_succ']
  simp only [g_even, g_odd, g_zero]
  have h : ∑ j ∈ Finset.range (wt k), H (m + 1) j * b (g k (j + 1))
      = ∑ j ∈ Finset.range (wt k), H m j * b (g k (j + 1))
        + ∑ j ∈ Finset.range (wt k), H m (j + 1) * b (g k (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [H_succ]; ring)
  rw [h]
  ring

lemma G_closed (b : ℕ → ℚ) (n : ℕ) : ∀ m : ℕ,
    G b n m = ∑ i ∈ Finset.range n,
      (∑ k ∈ Finset.range (2 ^ i), b k) / ((m : ℚ) + (n : ℚ) - (i : ℚ)) := by
  induction n with
  | zero =>
    intro m
    simp [G, wt_zero]
  | succ n ih =>
    intro m
    rw [G_succ, ih (m + 1), Finset.sum_range_succ, H_zero_right]
    have h : ∀ i ∈ Finset.range n,
        (∑ k ∈ Finset.range (2 ^ i), b k) / (((m + 1 : ℕ) : ℚ) + (n : ℚ) - (i : ℚ))
        = (∑ k ∈ Finset.range (2 ^ i), b k) / ((m : ℚ) + ((n + 1 : ℕ) : ℚ) - (i : ℚ)) := by
      intro i _
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl h]
    have h2 : (m : ℚ) + ((n + 1 : ℕ) : ℚ) - (n : ℚ) = (m : ℚ) + 1 := by
      push_cast
      ring
    rw [h2]
    ring

lemma s_succ (b : ℕ → ℚ)
    (hb : ∀ n : ℕ, 1 ≤ n → b n = b (n / 2) +
      ∑ j ∈ Finset.Icc 1 (wt n), (-1 : ℚ) ^ (j - 1) / (j : ℚ) * b (g n j)) (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (n + 1)), b k
      = 2 * ∑ k ∈ Finset.range (2 ^ n), b k + G b (n + 1) 0 := by
  have hb' : ∀ k, b k = b (k / 2) + ∑ j ∈ Finset.range (wt k), H 0 j * b (g k (j + 1)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [wt_zero]
    · rw [hb k hk, sum_Icc_one]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [H_zero_left, Nat.add_sub_cancel]
      push_cast
      ring
  have h1 : ∑ k ∈ Finset.range (2 ^ (n + 1)), b k
      = ∑ k ∈ Finset.range (2 ^ (n + 1)),
          (b (k / 2) + ∑ j ∈ Finset.range (wt k), H 0 j * b (g k (j + 1))) :=
    Finset.sum_congr rfl (fun k _ => hb' k)
  rw [h1, Finset.sum_add_distrib]
  congr 1
  rw [pow_succ', sum_double, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e1 : 2 * k / 2 = k := by omega
  have e2 : (2 * k + 1) / 2 = k := by omega
  rw [e1, e2]
  ring

lemma term_id (i d : ℕ) (x : ℚ) :
    ((i + d + 1).factorial : ℚ) * (x / ((d : ℚ) + 1))
      = ((i + d + 1).choose i : ℚ) * (d.factorial : ℚ) * ((i.factorial : ℚ) * x) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + d + 1 by omega)
  have e : i + d + 1 - i = d + 1 := by omega
  rw [e, Nat.factorial_succ] at h
  have hq : ((i + d + 1).choose i : ℚ) * (i.factorial : ℚ) * (((d : ℚ) + 1) * (d.factorial : ℚ))
      = ((i + d + 1).factorial : ℚ) := by
    exact_mod_cast h
  rw [← hq]
  have hpos2 : ((d : ℚ) + 1) ≠ 0 := by positivity
  field_simp

end W11

theorem OMA.solution : type_of% @OMA.S_mo_452857.main := by
  intro a b ha0 ha hb0 hb n
  have hs := W11.s_succ b hb
  have hG := W11.G_closed b
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [hb0, ha0]
    | succ n =>
      have h1 := congrArg (Int.cast : ℤ → ℚ) (ha (n + 1) (by omega))
      push_cast at h1
      rw [h1, hs n, hG (n + 1) 0, mul_add]
      congr 1
      · have h2 := ih n (by omega)
        rw [Nat.factorial_succ]
        push_cast
        rw [← h2]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ n := by
          have := Finset.mem_range.mp hi
          omega
        obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
        have e : i + d + 1 - i - 1 = d := by omega
        rw [e, ← ih i (by omega)]
        have hden : ((0 : ℕ) : ℚ) + ((i + d + 1 : ℕ) : ℚ) - (i : ℚ) = (d : ℚ) + 1 := by
          push_cast
          ring
        rw [hden]
        exact W11.term_id i d _

