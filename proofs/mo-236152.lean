import OMAStatements.S_mo_236152

-- Problem: Sets of natural numbers which are almost closed under addition
-- Upstream: formal-conjectures statements/mo-236152.lean:0 (declaration OMA.S_mo_236152.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Disproof: A = {n | Nat.log 2 n is even} (dyadic blocks [4^i, 2 * 4^i)).
-- (A + k) minus A lies in the union of the intervals [2^j, 2^j + k), so it has at most
-- k (log2 N + 1) elements below N: A is almost closed. For an additively closed C, choose a
-- shift w in C with 4^j <= w <= 2 * 4^j (a multiple of a positive element of C, if there is
-- one): n |-> n (n not in C) or n + w (n in C) maps the block [4^j, 2 * 4^j) injectively into
-- the symmetric difference below 4 * 4^j, so its density there is at least 1/4.

def OMA.AA : Set ℕ := {n | Even (Nat.log 2 n)}

theorem OMA.count_bound (k N : ℕ) :
    (({n | k ≤ n ∧ n - k ∈ OMA.AA} \ OMA.AA) ∩ Set.Iio N).ncard ≤ (Nat.log 2 N + 1) * k := by
  have hsub : (({n | k ≤ n ∧ n - k ∈ OMA.AA} \ OMA.AA) ∩ Set.Iio N) ⊆
      ((Finset.image (fun p : ℕ × ℕ => 2 ^ p.1 + p.2)
        (Finset.range (Nat.log 2 N + 1) ×ˢ Finset.range k) : Finset ℕ) : Set ℕ) := by
    rintro n ⟨⟨⟨hkn, hmem⟩, hnot⟩, hnN⟩
    simp only [OMA.AA, Set.mem_ofPred_eq] at hmem hnot
    simp only [Set.mem_Iio] at hnN
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hnot (by simp)
    have hle : Nat.log 2 (n - k) ≤ Nat.log 2 n := Nat.log_mono_right (Nat.sub_le n k)
    have hne : Nat.log 2 (n - k) ≠ Nat.log 2 n := by
      intro h
      rw [h] at hmem
      exact hnot hmem
    have hlt : Nat.log 2 (n - k) < Nat.log 2 n := lt_of_le_of_ne hle hne
    have h1 : n - k < 2 ^ Nat.log 2 n := Nat.lt_pow_of_log_lt (by norm_num) hlt
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
    have h3 : Nat.log 2 n ≤ Nat.log 2 N := Nat.log_mono_right (le_of_lt hnN)
    rw [Finset.coe_image]
    refine ⟨(Nat.log 2 n, n - 2 ^ Nat.log 2 n), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      constructor
      · omega
      · omega
    · simp only
      omega
  calc (({n | k ≤ n ∧ n - k ∈ OMA.AA} \ OMA.AA) ∩ Set.Iio N).ncard
      ≤ ((Finset.image (fun p : ℕ × ℕ => 2 ^ p.1 + p.2)
        (Finset.range (Nat.log 2 N + 1) ×ˢ Finset.range k) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.image (fun p : ℕ × ℕ => 2 ^ p.1 + p.2)
        (Finset.range (Nat.log 2 N + 1) ×ˢ Finset.range k)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (Nat.log 2 N + 1) ×ˢ Finset.range k).card := Finset.card_image_le
    _ = (Nat.log 2 N + 1) * k := by simp

theorem OMA.tendsto_bound (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (((Nat.log 2 N + 1) * k : ℕ) : ℝ) / N) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 1 / (1 * (N : ℝ) + 0))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun N : ℕ => (k : ℝ) / N) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h3 : Filter.Tendsto (fun N : ℕ => ((k : ℝ) / Real.log 2) *
      (Real.log (N : ℝ) ^ 1 / (1 * (N : ℝ) + 0)) + (k : ℝ) / N) Filter.atTop (nhds 0) := by
    have := (h1.const_mul ((k : ℝ) / Real.log 2)).add h2
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_ h3
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    have := Real.natLog_le_logb N 2
    simpa [Real.logb] using this
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [pow_one, one_mul, add_zero]
  push_cast
  rw [div_le_iff₀ hN']
  have e : ((k : ℝ) / Real.log 2 * (Real.log N / N) + k / N) * N
      = k * (Real.log N / Real.log 2) + k := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hlog hk]

theorem OMA.AA_almostClosed : OMA.S_mo_236152.AlmostClosed OMA.AA := by
  intro k _
  unfold OMA.S_mo_236152.DensityZero
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity)
    (Filter.Eventually.of_forall fun N => ?_) (OMA.tendsto_bound k)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast OMA.count_bound k N

theorem OMA.lower (C : Set ℕ) (hC : OMA.S_mo_236152.AddClosed C) (i : ℕ) :
    ∃ X : ℕ, i ≤ X ∧ 0 < X ∧ X ≤ ((symmDiff OMA.AA C) ∩ Set.Iio (4 * X)).ncard := by
  classical
  obtain ⟨j, w, hij, hw1, hw2, hwC⟩ : ∃ j w : ℕ, i ≤ j ∧ 2 ^ (2 * j) ≤ w ∧ w ≤ 2 * 2 ^ (2 * j) ∧
      ∀ n ∈ C, 2 ^ (2 * j) ≤ n → n + w ∈ C := by
    by_cases hex : ∃ c ∈ C, 0 < c
    · obtain ⟨c, hcC, hc⟩ := hex
      have hmul : ∀ m : ℕ, (m + 1) * c ∈ C := by
        intro m
        induction m with
        | zero => simpa using hcC
        | succ m ih =>
          have := hC _ ih _ hcC
          have e : (m + 1 + 1) * c = (m + 1) * c + c := by ring
          rw [e]
          exact this
      have e : (2 ^ (2 * max i c) / c + 1) * c = 2 ^ (2 * max i c) / c * c + c := by ring
      refine ⟨max i c, (2 ^ (2 * max i c) / c + 1) * c, le_max_left _ _, ?_, ?_,
        fun n hn _ => hC n hn _ (hmul _)⟩
      · have := Nat.lt_div_mul_add hc (a := 2 ^ (2 * max i c))
        omega
      · have h1 := Nat.div_mul_le_self (2 ^ (2 * max i c)) c
        have h2 : c ≤ 2 ^ (2 * max i c) := by
          have h3 : c < 2 ^ c := Nat.lt_two_pow_self
          have h4 : 2 ^ c ≤ 2 ^ (2 * max i c) :=
            Nat.pow_le_pow_right (by norm_num) (by have := le_max_right i c; omega)
          omega
        omega
    · refine ⟨i, 2 ^ (2 * i), le_refl _, le_refl _, by omega, fun n hn hX => ?_⟩
      exfalso
      exact hex ⟨n, hn, by have : 0 < 2 ^ (2 * i) := by positivity
                           omega⟩
  have hXpos : 0 < 2 ^ (2 * j) := by positivity
  refine ⟨2 ^ (2 * j), ?_, hXpos, ?_⟩
  · have h3 : j < 2 ^ j := Nat.lt_two_pow_self
    have h4 : 2 ^ j ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hinj : Set.InjOn (fun n => if n ∈ C then n + w else n)
        (Finset.Ico (2 ^ (2 * j)) (2 * 2 ^ (2 * j)) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      simp only at hab
      split_ifs at hab <;> omega
    have hsub : (fun n => if n ∈ C then n + w else n) ''
        (Finset.Ico (2 ^ (2 * j)) (2 * 2 ^ (2 * j)) : Set ℕ) ⊆
        (symmDiff OMA.AA C) ∩ Set.Iio (4 * 2 ^ (2 * j)) := by
      rintro _ ⟨n, hn, rfl⟩
      simp only [Finset.coe_Ico, Set.mem_Ico] at hn
      by_cases hnC : n ∈ C
      · simp only [if_pos hnC]
        refine ⟨Or.inr ⟨hwC n hnC hn.1, ?_⟩, by simp only [Set.mem_Iio]; omega⟩
        have hlog : Nat.log 2 (n + w) = 2 * j + 1 := by
          apply Nat.log_eq_of_pow_le_of_lt_pow
          · rw [pow_succ]; omega
          · rw [pow_succ, pow_succ]; omega
        simp only [OMA.AA, Set.mem_ofPred_eq, hlog]
        intro hev
        rcases hev with ⟨r, hr⟩
        omega
      · simp only [if_neg hnC]
        refine ⟨Or.inl ⟨?_, hnC⟩, by simp only [Set.mem_Iio]; omega⟩
        have hlog : Nat.log 2 n = 2 * j := by
          apply Nat.log_eq_of_pow_le_of_lt_pow
          · omega
          · rw [pow_succ]; omega
        simp only [OMA.AA, Set.mem_ofPred_eq, hlog]
        exact even_two_mul j
    calc 2 ^ (2 * j) = (Finset.Ico (2 ^ (2 * j)) (2 * 2 ^ (2 * j))).card := by
          simp only [Nat.card_Ico]; omega
      _ = ((Finset.Ico (2 ^ (2 * j)) (2 * 2 ^ (2 * j)) : Finset ℕ) : Set ℕ).ncard :=
          (Set.ncard_coe_finset _).symm
      _ = ((fun n => if n ∈ C then n + w else n) ''
          (Finset.Ico (2 ^ (2 * j)) (2 * 2 ^ (2 * j)) : Set ℕ)).ncard := hinj.ncard_image.symm
      _ ≤ _ := Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236152.main) := by
  intro h
  obtain ⟨C, hC, hD⟩ := h OMA.AA OMA.AA_almostClosed
  have hev := hD.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨X, hiX, hXpos, hcard⟩ := OMA.lower C hC N₀
  have h1 := hN₀ (4 * X) (by omega)
  have hX' : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hc' : (X : ℝ) ≤ ((symmDiff OMA.AA C ∩ Set.Iio (4 * X)).ncard : ℝ) := by exact_mod_cast hcard
  rw [div_lt_iff₀ (by push_cast; positivity)] at h1
  push_cast at h1
  linarith
