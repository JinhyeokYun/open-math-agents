import OMAReductions.R_oeis_a256174_R1_H2_R2

/-!
# No shorter return next to twice a prime power

For Chai Wah Wu's conjecture https://oeis.org/A256174, continue the
balanced-run reduction in PR 370652. We use the prime-power test there,
the earlier alternating counts of @RoaringRagnar and the positive-run
and projection ideas of @minimumnz and @thehalvo. Related conditional
bounds for large factors are in @moussan's PR 344096.

If either b or b+1 is 2q with q = p^e, the other factor gives the
cofactor 4q ± 2. For p > 7 the only possible nonunit obstructions in
the parent reduce to factors of 1, 3, 5 and 7. Its higher-digit tests
also cover all large powers of 3 and 7. H1 handles 5 by another
projection argument. H2 closes all remaining small powers at once, for
arbitrary run lists. Thus H3 may assume neither neighbor is twice a
prime power. This leaves a mixed-factor problem.
-/

namespace OMA.R_oeis_a256174_R1_H2_R2_H2_R1

/-- The exceptional prime 5 at both signs. -/
def H1 : Prop :=
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
  ∀ e m : ℕ, 0 < e → (m = 4*5^e+2 ∨ m+2 = 4*5^e) →
  ∀ rs : List ℕ, 4 ≤ rs.length → (∀ r ∈ rs, 0 < r) →
    (totals rs).1 < 2*5^e → (totals rs).2 < 2*5^e →
    (pair (5^e*m) rs).1 ≠ (pair (5^e*m) rs).2

/-- Four exceptional cofactors at 3 or 7. -/
def H2 : Prop :=
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
  ∀ q m : ℕ, (q,m) ∈ [(27,110),(81,322),(7,30),(49,198)] →
  ∀ rs : List ℕ, 4 ≤ rs.length → (∀ r ∈ rs, 0 < r) →
    (totals rs).1 < 2*q → (totals rs).2 < 2*q →
    (pair (q*m) rs).1 ≠ (pair (q*m) rs).2

/-- All remaining products avoid twice a prime power on both sides. -/
def H3 : Prop :=
  let totals := fun (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (v.2+r,v.1)) (0,0)
  let pair := fun (n : ℕ) (rs : List ℕ) => rs.foldr (fun r (v : ℕ × ℕ) => (r*v.1+n*v.2,n*v.1)) (1,1)
  let Safe := fun (p : ℕ) (m : ℤ) =>
      let u := (m : ZMod p)
      (u ≠ 1 ∧ 1+u ≠ 0 ∧ 1+u*u ≠ 0 ∧ 1+u+u*u ≠ 0 ∧ 1-u+u*u ≠ 0) ∨
      (p = 3 ∧ ((∃ w : ℤ, m = 2+243*w) ∨ (∃ w : ℤ, -m = 2+243*w))) ∨
      (p = 7 ∧ ((∃ w : ℤ, m = -2+343*w) ∨ (∃ w : ℤ, -m = -2+343*w)))
  ∀ b : ℕ, 0 < b →
  (∀ p e : ℕ, p.Prime → p^e ∣ b*(b+1) → p^e < b) →
  (∀ p e : ℕ, p.Prime → 0 < e → b ≠ 2*p^e ∧ b+1 ≠ 2*p^e) →
  ∀ rs : List ℕ, 4 ≤ rs.length → (∀ r ∈ rs, 0 < r) →
    (totals rs).1 = (totals rs).2 → (totals rs).1 < b →
    (∀ p e m : ℕ, p.Prime → b*(b+1) = p^e*m → Safe p m → 2*p^e ≤ (totals rs).1) →
    (pair (b*(b+1)) rs).1 ≠ (pair (b*(b+1)) rs).2

section Auxiliary

set_option maxRecDepth 4096 in
/-- The four small residual pairs exhaust the nonprime companions. -/
private theorem exceptions {p e b m : ℕ} (h : p = 3 ∧ e < 5 ∨ p = 7 ∧ e < 3)
    (he : 0 < e) (hnb : ¬ b.Prime) (hnc : ¬ (b+1).Prime)
    (pm : (b = 2*p^e ∧ m = 4*p^e+2) ∨ (b+1 = 2*p^e ∧ m+2 = 4*p^e)) :
    (p^e,m) ∈ [(27,110),(81,322),(7,30),(49,198)] := by
  have cases : (2*p^e+1).Prime ∨ (p^e,4*p^e+2) ∈
        [(27,110),(81,322),(7,30),(49,198)] := by
    rcases h with ⟨rfl,hh⟩|⟨rfl,hh⟩ <;> interval_cases e <;> decide +kernel
  have cases' : (2*p^e-1).Prime ∨ (p^e,4*p^e-2) ∈
        [(27,110),(81,322),(7,30),(49,198)] := by
    rcases h with ⟨rfl,hh⟩|⟨rfl,hh⟩ <;> interval_cases e <;> decide +kernel
  rcases pm with ⟨rfl,rfl⟩|⟨hb,hm⟩
  · exact cases.resolve_left hnc
  · rw [show m = 4*p^e-2 by omega]
    rw [← hb, Nat.add_sub_cancel] at cases'
    exact cases'.resolve_left hnb

private theorem big {p e m : ℕ} (hp : p.Prime) (hp' : 7 < p) (he : 0 < e)
    (pm : m = 4*p^e+2 ∨ m+2 = 4*p^e) :
    let u := ((m : ℤ) : ZMod p)
    u ≠ 1 ∧ 1+u ≠ 0 ∧ 1+u*u ≠ 0 ∧ 1+u+u*u ≠ 0 ∧ 1-u+u*u ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro u
  have h : ((p^e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_pow_self p he.ne')
  have hu : u = 2 ∨ u = -2 := by
    dsimp [u]
    rcases pm with h'|h'
    · left
      rw [h']
      push_cast at h ⊢
      rw [h]
      ring
    · right
      have k := congrArg (fun n : ℕ => (n : ZMod p)) h'
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, h, mul_zero] at k
      simpa using eq_neg_of_add_eq_zero_left k
  have nz (n : ℕ) (lo : 0 < n) (hi : n < p) : (n : ZMod p) ≠ 0 :=
    fun h' => (Nat.not_dvd_of_pos_of_lt lo hi) ((ZMod.natCast_eq_zero_iff _ p).mp h')
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast nz 3 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by exact_mod_cast nz 7 (by decide) (by omega)
  rcases hu with hu|hu <;> rw [hu]
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> intro k
    · apply one_ne_zero (α := ZMod p)
      linear_combination k
    · apply h3
      linear_combination k
    · apply h5
      linear_combination k
    · apply h7
      linear_combination k
    · apply h3
      linear_combination k
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> intro k
    · apply h3
      linear_combination -k
    · apply one_ne_zero (α := ZMod p)
      linear_combination -k
    · apply h5
      linear_combination k
    · apply h3
      linear_combination k
    · apply h7
      linear_combination k

end Auxiliary

theorem main : H1 → H2 → H3 → OMA.R_oeis_a256174_R1_H2_R2.H2 := by
  intro h5 hsmall hrest
  unfold OMA.R_oeis_a256174_R1_H2_R2.H2
  intro totals pair Safe b hb fac rs len pos bal short test same
  refine hrest b hb fac ?_ rs len pos bal short test same
  intro p e hp he
  suffices ¬ (b = 2*p^e ∨ b+1 = 2*p^e) from not_or.mp this
  intro hh
  have hnb : ¬ b.Prime := by
    intro h
    have := fac b 1 h (by rw [pow_one]; exact dvd_mul_right b _)
    simp at this
  have hnc : ¬ (b+1).Prime := by
    intro h
    have := fac (b+1) 1 h (by rw [pow_one]; exact dvd_mul_left (b+1) _)
    rw [pow_one] at this
    omega
  obtain ⟨m,pm,factor⟩ : ∃ m : ℕ, ((b = 2*p^e ∧ m = 4*p^e+2) ∨
      (b+1 = 2*p^e ∧ m+2 = 4*p^e)) ∧ b*(b+1) = p^e*m := by
    rcases hh with hh|hh
    · refine ⟨4*p^e+2,.inl ⟨hh,rfl⟩,?_⟩
      rw [hh]
      ring
    · refine ⟨2*b,.inr ⟨hh,by omega⟩,?_⟩
      rw [hh]
      ring
  have sign : m = 4*p^e+2 ∨ m+2 = 4*p^e := pm.imp And.right And.right
  have lt : (totals rs).1 < 2*p^e := by omega
  have lt' : (totals rs).2 < 2*p^e := by omega
  rw [factor] at same
  by_cases p5 : p = 5
  · subst p
    exact h5 e m he sign rs len pos lt lt' same
  by_cases tiny : p = 3 ∧ e < 5 ∨ p = 7 ∧ e < 3
  · exact hsmall (p^e) m (exceptions tiny he hnb hnc pm) rs len pos lt lt' same
  by_cases p2 : p = 2
  · subst p
    have k : 2^(e+1) < b := fac 2 (e+1) hp (by
      rw [pow_succ, mul_comm]
      rcases hh with h|h
      · rw [←h]; exact dvd_mul_right _ _
      · rw [←h]; exact dvd_mul_left _ _)
    rw [pow_succ, mul_comm] at k
    omega
  apply (not_le.mpr lt)
  apply test p e m hp factor
  by_cases p3 : p = 3
  · subst p
    obtain ⟨z,hz⟩ : 243 ∣ 3^e := pow_dvd_pow 3 (show 5 ≤ e by omega)
    refine .inr (.inl ⟨rfl,?_⟩)
    rcases sign with hs|hs
    · exact .inl ⟨4*(z : ℤ),by omega⟩
    · exact .inr ⟨-4*(z : ℤ),by omega⟩
  by_cases p7 : p = 7
  · subst p
    obtain ⟨z,hz⟩ : 343 ∣ 7^e := pow_dvd_pow 7 (show 3 ≤ e by omega)
    refine .inr (.inr ⟨rfl,?_⟩)
    rcases sign with hs|hs
    · exact .inr ⟨-4*(z : ℤ),by omega⟩
    · exact .inl ⟨4*(z : ℤ),by omega⟩
  have large : 7 < p := by
    have lo := hp.two_le
    by_contra! hh'
    interval_cases p <;> contradiction
  exact .inl (big hp large he sign)

end OMA.R_oeis_a256174_R1_H2_R2_H2_R1
