import OMAStatements.S_mo_479037

-- Problem: mo-479037, an in-place algorithm for the diagonal of a Schroeder-type table.
-- Proof: the table is symmetric, T q n k = T q k n. Invariant of the passes: for i < m and every e with
-- i + 1 + 2 e <= 2 m - i,   q^i * run q m i (i + 1 + 2 e) = T q i (i + e).
-- Inside pass i + 1 one shows alternately, for the entries W' = q^(i+1) * run q m (i+1),
--   W'(i + 2 + 2 e) = T (i+1) (i+1+e)   and   W'(i + 3 + 2 e) = T (i+1) (i+1+e) + T i (i+1+e),
-- from the diagonal rule (with symmetry) for e = 0 and the off-diagonal rule of T for e > 0.
-- The entry t_(i+2) = q^(i+1) nu_(i+2) is the case e = 0.

namespace W11

open OMA.S_mo_479037

lemma T_zero_left (q : ℤ) (k : ℕ) : T q 0 k = 1 := by
  rw [T]

lemma T_zero_right (q : ℤ) (n : ℕ) : T q n 0 = 1 := by
  cases n with
  | zero => rw [T]
  | succ n => rw [T]

lemma T_succ (q : ℤ) (n k : ℕ) : T q (n + 1) (k + 1) =
    if n = k then q * T q n n + T q (n + 1) k
    else T q (n + 1) k + T q n (k + 1) + T q n k := by
  rw [T]

lemma T_symm (q : ℤ) : ∀ n k : ℕ, T q n k = T q k n := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [T_zero_left, T_zero_right]
  | succ n ihn =>
    intro k
    induction k with
    | zero => rw [T_zero_left, T_zero_right]
    | succ k ihk =>
      rw [T_succ, T_succ]
      by_cases h : n = k
      · subst h
        simp
      · have h' : ¬ (k = n) := fun h'' => h h''.symm
        rw [if_neg h, if_neg h', ihk, ihn (k + 1), ihn k]
        ring

lemma T_diag (q : ℤ) (i : ℕ) : T q (i + 1) (i + 1) = q * T q i i + T q i (i + 1) := by
  rw [T_succ, if_pos rfl, T_symm q (i + 1) i]

lemma T_off (q : ℤ) (i e : ℕ) :
    T q (i + 1) (i + 1 + e + 1) = T q (i + 1) (i + 1 + e) + T q i (i + 1 + e + 1) + T q i (i + 1 + e) := by
  have h : ¬ (i = i + 1 + e) := by omega
  rw [T_succ, if_neg h]

lemma pass_outside (q : ℤ) (m i : ℕ) (nu : ℕ → ℚ) (j : ℕ) (h : j ≤ i) :
    pass q m i nu j = nu j := by
  cases j with
  | zero => rfl
  | succ j =>
    have h' : ¬ (i + 1 ≤ j + 1 ∧ j + 1 ≤ 2 * m - i) := by omega
    show (if i + 1 ≤ j + 1 ∧ j + 1 ≤ 2 * m - i then
      1 / (q : ℚ) * nu (j + 1 + (j + 1 - i) % 2) + pass q m i nu j else nu (j + 1)) = nu (j + 1)
    rw [if_neg h']

lemma pass_inside (q : ℤ) (m i : ℕ) (nu : ℕ → ℚ) (j : ℕ) (h1 : i + 1 ≤ j + 1)
    (h2 : j + 1 ≤ 2 * m - i) :
    pass q m i nu (j + 1) = 1 / (q : ℚ) * nu (j + 1 + (j + 1 - i) % 2) + pass q m i nu j := by
  show (if i + 1 ≤ j + 1 ∧ j + 1 ≤ 2 * m - i then
      1 / (q : ℚ) * nu (j + 1 + (j + 1 - i) % 2) + pass q m i nu j else nu (j + 1)) = _
  rw [if_pos ⟨h1, h2⟩]

lemma run_fixed (q : ℤ) (m i : ℕ) : run q m (i + 1) (i + 1) = run q m i (i + 1) :=
  pass_outside q m (i + 1) (run q m i) (i + 1) (le_refl _)

lemma run_odd (q : ℤ) (m i e : ℕ) (hw : i + 2 + 2 * e ≤ 2 * m - (i + 1)) :
    run q m (i + 1) (i + 2 + 2 * e)
      = 1 / (q : ℚ) * run q m i (i + 3 + 2 * e) + run q m (i + 1) (i + 1 + 2 * e) := by
  have h := pass_inside q m (i + 1) (run q m i) (i + 1 + 2 * e) (by omega) (by omega)
  have e1 : i + 1 + 2 * e + 1 + (i + 1 + 2 * e + 1 - (i + 1)) % 2 = i + 3 + 2 * e := by omega
  rw [e1] at h
  have e2 : i + 2 + 2 * e = i + 1 + 2 * e + 1 := by omega
  rw [e2]
  exact h

lemma run_even (q : ℤ) (m i e : ℕ) (hw : i + 3 + 2 * e ≤ 2 * m - (i + 1)) :
    run q m (i + 1) (i + 3 + 2 * e)
      = 1 / (q : ℚ) * run q m i (i + 3 + 2 * e) + run q m (i + 1) (i + 2 + 2 * e) := by
  have h := pass_inside q m (i + 1) (run q m i) (i + 2 + 2 * e) (by omega) (by omega)
  have e1 : (i + 2 + 2 * e + 1 - (i + 1)) % 2 = 0 := by omega
  rw [e1, Nat.add_zero] at h
  have e2 : i + 3 + 2 * e = i + 2 + 2 * e + 1 := by omega
  rw [e2]
  exact h

lemma step_eq (q : ℚ) (hq : q ≠ 0) (i : ℕ) (x y : ℚ) :
    q ^ (i + 1) * (1 / q * x + y) = q ^ i * x + q ^ (i + 1) * y := by
  rw [pow_succ]
  field_simp

lemma inv (q : ℤ) (hq : q ≠ 0) (m : ℕ) : ∀ i, i < m → ∀ e, i + 1 + 2 * e ≤ 2 * m - i →
    (q : ℚ) ^ i * run q m i (i + 1 + 2 * e) = (T q i (i + e) : ℚ) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  intro i
  induction i with
  | zero =>
    intro _ e _
    show (q : ℚ) ^ 0 * 1 = _
    rw [T_zero_left]
    simp
  | succ i ih =>
    intro hi
    have IH := ih (by omega)
    have IH3 : ∀ e, i + 3 + 2 * e ≤ 2 * m - i →
        (q : ℚ) ^ i * run q m i (i + 3 + 2 * e) = (T q i (i + 1 + e) : ℚ) := by
      intro e he
      have h := IH (e + 1) (by omega)
      have e3 : i + 1 + 2 * (e + 1) = i + 3 + 2 * e := by ring
      have e4 : i + (e + 1) = i + 1 + e := by ring
      rw [e3, e4] at h
      exact h
    have ha : (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 1) = (q : ℚ) * (T q i i : ℚ) := by
      have h0 : (q : ℚ) ^ i * run q m i (i + 1) = (T q i i : ℚ) := IH 0 (by omega)
      rw [run_fixed, pow_succ, ← h0]
      ring
    have hBA : ∀ e,
        (i + 2 + 2 * e ≤ 2 * m - (i + 1) →
          (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2 + 2 * e) = (T q (i + 1) (i + 1 + e) : ℚ)) →
        (i + 3 + 2 * e ≤ 2 * m - (i + 1) →
          (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 3 + 2 * e)
            = (T q (i + 1) (i + 1 + e) : ℚ) + (T q i (i + 1 + e) : ℚ)) := by
      intro e hA hw
      rw [run_even q m i e hw, step_eq _ hq', IH3 e (by omega), hA (by omega)]
      ring
    have hAB : ∀ e,
        (i + 2 + 2 * e ≤ 2 * m - (i + 1) →
          (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2 + 2 * e) = (T q (i + 1) (i + 1 + e) : ℚ)) ∧
        (i + 3 + 2 * e ≤ 2 * m - (i + 1) →
          (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 3 + 2 * e)
            = (T q (i + 1) (i + 1 + e) : ℚ) + (T q i (i + 1 + e) : ℚ)) := by
      intro e
      induction e with
      | zero =>
        have hA0 : i + 2 + 2 * 0 ≤ 2 * m - (i + 1) →
            (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2 + 2 * 0) = (T q (i + 1) (i + 1 + 0) : ℚ) := by
          intro hw
          rw [run_odd q m i 0 hw, step_eq _ hq', IH3 0 (by omega)]
          show ((T q i (i + 1) : ℤ) : ℚ) + (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 1)
            = ((T q (i + 1) (i + 1) : ℤ) : ℚ)
          rw [ha, T_diag]
          push_cast
          ring
        exact ⟨hA0, hBA 0 hA0⟩
      | succ e ihe =>
        have hA1 : i + 2 + 2 * (e + 1) ≤ 2 * m - (i + 1) →
            (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2 + 2 * (e + 1))
              = (T q (i + 1) (i + 1 + (e + 1)) : ℚ) := by
          intro hw
          have hB := ihe.2 (by omega)
          have e5 : i + 1 + 2 * (e + 1) = i + 3 + 2 * e := by ring
          rw [run_odd q m i (e + 1) hw, step_eq _ hq', IH3 (e + 1) (by omega), e5, hB]
          have e6 : i + 1 + (e + 1) = i + 1 + e + 1 := by ring
          rw [e6, T_off]
          push_cast
          ring
        exact ⟨hA1, hBA (e + 1) hA1⟩
    intro e he
    have h := (hAB e).1 (by omega)
    have e7 : i + 1 + 1 + 2 * e = i + 2 + 2 * e := by ring
    rw [e7]
    exact h

lemma tvec_eq (q : ℤ) (hq : q ≠ 0) (m : ℕ) : ∀ i, i < m → ∀ n, 1 ≤ n → n ≤ i + 1 →
    tvec q m i n = (T q (n - 1) (n - 1) : ℚ) := by
  intro i
  induction i with
  | zero =>
    intro _ n h1 h2
    have hn : n = 1 := by omega
    subst hn
    show (if (1 : ℕ) = 1 then (1 : ℚ) else 0) = _
    rw [if_pos rfl, Nat.sub_self, T_zero_left]
    simp
  | succ i ih =>
    intro hi n h1 h2
    show (if n = i + 2 then (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2) else tvec q m i n) = _
    by_cases hn : n = i + 2
    · rw [if_pos hn]
      subst hn
      show (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2) = ((T q (i + 1) (i + 1) : ℤ) : ℚ)
      exact inv q hq m (i + 1) hi 0 (by omega)
    · rw [if_neg hn]
      exact ih (by omega) n h1 (by omega)

end W11

theorem OMA.solution : type_of% @OMA.S_mo_479037.main := by
  intro q hq m n h1 h2
  exact W11.tvec_eq q hq m (m - 1) (by omega) n h1 (by omega)

