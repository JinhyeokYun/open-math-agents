import OMAStatements.S_mo_490088

-- Problem: Algorithm for A103239 (mo-490088)
-- Proof: with T_i the generating series of the entries of the vector after pass i from position i+1 on,
-- the update rule gives X (1 - (i+2) X) T_(i+1) = (1 - X) T_i - a(i) (1 - (i+2) X), where a(i) = run i (i+1).
-- Hence Q_i = X^i (1-X)^(-i) prod_(j<i) (1-(j+2)X) (1-X) T_i satisfies Q_(i+1) + a(i) term(i) = Q_i, Q_0 = 1,
-- and X^(N+1) divides Q_(N+1): the output of the algorithm satisfies the defining identity.
-- Uniqueness: the coefficient of X^N in term(N) is 1, so the identity determines a(N) from a(0..N-1).

namespace W11

open OMA.S_mo_490088 PowerSeries

lemma acc_of_le (i : ℕ) (nu : ℕ → ℕ) (j : ℕ) (h : j ≤ i) : acc i nu j = 0 := by
  cases j with
  | zero => rfl
  | succ j => simp [acc, h]

lemma pass_of_le (i : ℕ) (nu : ℕ → ℕ) (j : ℕ) (h : j ≤ i) : pass i nu j = nu j := by
  show nu j + acc i nu j = nu j
  rw [acc_of_le i nu j h, add_zero]

lemma pass_rec (i : ℕ) (nu : ℕ → ℕ) (j : ℕ) (h : i ≤ j) :
    pass i nu (j + 1) + nu j = nu (j + 1) + (i + 1) * pass i nu j := by
  have h' : ¬ (j + 1 ≤ i) := by omega
  have h2 : acc i nu (j + 1) = acc i nu j + i * (nu j + acc i nu j) := by
    simp [acc, h']
  show nu (j + 1) + acc i nu (j + 1) + nu j = nu (j + 1) + (i + 1) * (nu j + acc i nu j)
  rw [h2]
  ring

lemma run_of_le (i j : ℕ) (h : j ≤ i + 1) : run (i + 1) j = run i j := by
  show pass (i + 1) (run i) j = run i j
  exact pass_of_le _ _ _ h

lemma run_rec (i j : ℕ) (h : i + 1 ≤ j) :
    run (i + 1) (j + 1) + run i j = run i (j + 1) + (i + 2) * run (i + 1) j := by
  show pass (i + 1) (run i) (j + 1) + run i j
      = run i (j + 1) + (i + 2) * pass (i + 1) (run i) j
  exact pass_rec (i + 1) (run i) j h

lemma run_stable (n k : ℕ) : run (n + k) (n + 1) = run n (n + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact run_of_le (n + k) (n + 1) (by omega)

/-- the entries of the vector after pass `i`, from position `i + 1` on -/
noncomputable def tailPS (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (run i (m + (i + 1)) : ℚ))

/-- the same from position `i + 2` on -/
noncomputable def shiftPS (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (run i (m + (i + 1) + 1) : ℚ))

/-- the entries of the vector after pass `i + 1`, from position `i + 1` on -/
noncomputable def headPS (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (run (i + 1) (m + (i + 1)) : ℚ))

lemma tail_eq (i : ℕ) : tailPS i = C ((run i (i + 1) : ℕ) : ℚ) + X * shiftPS i := by
  ext m
  cases m with
  | zero => simp [tailPS, shiftPS]
  | succ m =>
    have e : m + 1 + (i + 1) = m + (i + 1) + 1 := by omega
    simp only [tailPS, shiftPS, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, e]
    rw [if_neg (Nat.succ_ne_zero m), zero_add]

lemma head_eq (i : ℕ) : headPS i = C ((run i (i + 1) : ℕ) : ℚ) + X * tailPS (i + 1) := by
  ext m
  cases m with
  | zero => simp [headPS, tailPS, run_of_le i (i + 1) (le_refl _)]
  | succ m =>
    have e : m + 1 + (i + 1) = m + (i + 1 + 1) := by omega
    simp only [headPS, tailPS, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, e]
    rw [if_neg (Nat.succ_ne_zero m), zero_add]

lemma tail_rec (i : ℕ) :
    tailPS (i + 1) + tailPS i = shiftPS i + C ((i : ℚ) + 2) * headPS i := by
  ext m
  have key := run_rec i (m + (i + 1)) (by omega)
  have key' : ((run (i + 1) (m + (i + 1) + 1) : ℕ) : ℚ) + (run i (m + (i + 1)) : ℕ)
      = (run i (m + (i + 1) + 1) : ℕ) + ((i : ℚ) + 2) * (run (i + 1) (m + (i + 1)) : ℕ) := by
    exact_mod_cast key
  rw [map_add, map_add, PowerSeries.coeff_C_mul]
  simp only [tailPS, shiftPS, headPS, PowerSeries.coeff_mk]
  exact key'

lemma key_eq (i : ℕ) :
    X * (1 - C ((i : ℚ) + 2) * X) * tailPS (i + 1)
      = (1 - X) * tailPS i - C ((run i (i + 1) : ℕ) : ℚ) * (1 - C ((i : ℚ) + 2) * X) := by
  have E1 := tail_eq i
  have E2 := tail_rec i
  rw [head_eq] at E2
  linear_combination X * E2 - E1

noncomputable def prefW (i : ℕ) : PowerSeries ℚ :=
  X ^ i * ((1 - X)⁻¹) ^ i * ∏ j ∈ Finset.range i, (1 - C ((j : ℚ) + 2) * X)

lemma term_eq (i : ℕ) : term i = prefW i * (1 - C ((i : ℚ) + 2) * X) := by
  simp only [term, prefW, Finset.prod_range_succ]
  ring

noncomputable def remQ (i : ℕ) : PowerSeries ℚ := prefW i * ((1 - X) * tailPS i)

lemma hu : (1 - X : PowerSeries ℚ) * (1 - X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma remQ_succ (i : ℕ) :
    remQ (i + 1) + C ((run i (i + 1) : ℕ) : ℚ) * term i = remQ i := by
  have hstar := key_eq i
  have hpref : prefW (i + 1) = prefW i * (X * (1 - X)⁻¹ * (1 - C ((i : ℚ) + 2) * X)) := by
    simp only [prefW, Finset.prod_range_succ, pow_succ]
    ring
  rw [remQ, remQ, hpref, term_eq]
  linear_combination (prefW i * (X * (1 - C ((i : ℚ) + 2) * X) * tailPS (i + 1))) * hu
    + prefW i * hstar

lemma remQ_zero : remQ 0 = 1 := by
  have h1 : tailPS 0 = PowerSeries.mk 1 := by
    ext m
    simp [tailPS, run]
  rw [remQ, h1]
  simp only [prefW, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul]
  rw [mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ

lemma sum_eq (N : ℕ) :
    ∑ n ∈ Finset.range N, C ((run n (n + 1) : ℕ) : ℚ) * term n = 1 - remQ N := by
  induction N with
  | zero => simp [remQ_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← remQ_succ N]
    ring

lemma coeff_remQ (N : ℕ) : coeff N (remQ (N + 1)) = 0 := by
  have h : remQ (N + 1) = X ^ (N + 1) * (((1 - X)⁻¹) ^ (N + 1)
      * (∏ j ∈ Finset.range (N + 1), (1 - C ((j : ℚ) + 2) * X))
      * ((1 - X) * tailPS (N + 1))) := by
    simp only [remQ, prefW]
    ring
  rw [h, PowerSeries.coeff_X_pow_mul']
  simp

lemma isA : IsA103239 (fun n => (run n (n + 1) : ℚ)) := by
  intro N
  show coeff N (∑ n ∈ Finset.range (N + 1), C ((run n (n + 1) : ℕ) : ℚ) * term n) = _
  rw [sum_eq (N + 1), map_sub, coeff_remQ, sub_zero, PowerSeries.coeff_one]

lemma coeff_term_self (N : ℕ) : coeff N (term N) = 1 := by
  have h : term N = X ^ N * (((1 - X)⁻¹) ^ N
      * ∏ j ∈ Finset.range (N + 1), (1 - C ((j : ℚ) + 2) * X)) := by
    simp only [term]
    ring
  rw [h, PowerSeries.coeff_X_pow_mul']
  simp [PowerSeries.constantCoeff_inv, map_prod]

lemma uniq (a : ℕ → ℚ) (ha : IsA103239 a) : ∀ n, a n = (run n (n + 1) : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ N ih =>
    have h1 := ha N
    have h2 := isA N
    have h2' : coeff N (∑ n ∈ Finset.range (N + 1), C ((run n (n + 1) : ℕ) : ℚ) * term n)
        = if N = 0 then 1 else 0 := h2
    rw [Finset.sum_range_succ, map_add] at h1 h2'
    have hs : ∑ n ∈ Finset.range N, C (a n) * term n
        = ∑ n ∈ Finset.range N, C ((run n (n + 1) : ℕ) : ℚ) * term n :=
      Finset.sum_congr rfl (fun n hn => by rw [ih n (Finset.mem_range.mp hn)])
    rw [hs] at h1
    rw [PowerSeries.coeff_C_mul, coeff_term_self, mul_one] at h1 h2'
    linarith

end W11

theorem OMA.solution : type_of% @OMA.S_mo_490088.main := by
  refine ⟨?_, W11.isA⟩
  intro a ha m n hn hnm
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = n' + 1 + k := ⟨m - (n' + 1), by omega⟩
  have e : n' + 1 + k - 1 = n' + k := by omega
  rw [e, W11.run_stable, Nat.add_sub_cancel, W11.uniq a ha n']

