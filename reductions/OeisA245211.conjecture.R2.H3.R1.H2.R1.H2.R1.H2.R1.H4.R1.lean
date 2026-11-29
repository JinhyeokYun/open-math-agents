import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# A new prime-divisor witness modulo five for the remaining squarefree counts

Write r for the number of prime factors and M = (2^r+1)/3. If every prime
divisor of M is 1 modulo 5, the normalized prime cycle has only one visible
multiplier, namely 3. Telescoping the other multipliers forces the prime at
position two to be 0 modulo 5. H1 asks only for the normalized residues in
this special case. H2 is the residual fixed-point problem with a new prime
witness. In particular every count r = 17*5^k lacks such a witness, as
proved below by descending a root of unity of order five.
-/


/-! If only the factor three is visible modulo an odd prime in a normalized
cycle, the prime at position two is zero modulo that prime. -/

namespace A245211Family

theorem single_factor_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (r : ℕ) (hr : 2 ≤ r) (p : ℕ → K) (hperiod : p r = p 0)
    (hpow : (2 : K) ^ r = 2) (hfirst : 2 * p 1 + 1 = 3 * p 0)
    (hrest : ∀ j, 1 ≤ j → j < r → 2 * p (j + 1) + 1 = p j) : p 2 = 0 := by
  have telescope (k : ℕ) (hk : k+1 ≤ r) : (2 : K)^k * (p (k+1)+1) = p 1+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hrest (k+1) (by omega) (by omega)
      have step : 2 * (p (k+1+1)+1) = p (k+1)+1 := by linear_combination h
      rw [pow_succ, mul_assoc, step]
      exact ih (by omega)
  have hr' : r-1+1 = r := by omega
  have t := telescope (r-1) (by omega)
  rw [hr', hperiod] at t
  have hpow' : (2 : K)^(r-1) * 2 = 2 := by rw [← pow_succ,hr',hpow]
  have hback : 2 * (p 0+1) = 2 * (p 1+1) := by
    calc
      _ = ((2 : K)^(r-1) * 2) * (p 0+1) := by rw [hpow']
      _ = 2 * ((2 : K)^(r-1) * (p 0+1)) := by ring
      _ = _ := by rw [t]
  have hzero : p 0 = 1 := by linear_combination -hback - hfirst
  have hone : p 1 = 1 := by
    apply mul_left_cancel₀ h2
    rw [hzero] at hfirst
    linear_combination hfirst
  apply mul_left_cancel₀ h2
  have h := hrest 1 (by decide) (by omega)
  rw [hone] at h
  linear_combination h

end A245211Family


namespace A245211Family

private theorem prime_fifth_step {p x : ℕ} (hp : p.Prime) (h : p ∣ x^5+1) :
    p ∣ x+1 ∨ 5 ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc := (ZMod.natCast_eq_zero_iff (x^5+1) p).mpr h
  push_cast at hc
  have hroot : (-(x : ZMod p))^5 = 1 := by linear_combination -hc
  by_cases htriv : -(x : ZMod p) = 1
  · left
    apply (ZMod.natCast_eq_zero_iff (x+1) p).mp
    push_cast
    linear_combination -htriv
  · right
    have hn : -(x : ZMod p) ≠ 0 := by
      intro hzero
      rw [hzero] at hroot
      norm_num at hroot
    have hord : orderOf (-(x : ZMod p)) = 5 := orderOf_eq_prime hroot htriv
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

theorem primes_of_family (k p : ℕ) (hp : p.Prime) (h : p ∣ 2^(17*5^k)+1) :
    p = 3 ∨ p % 5 = 1 := by
  induction k with
  | zero =>
    have hb : p ∣ 3 * 43691 := by norm_num at h ⊢; exact h
    rcases hp.dvd_mul.mp hb with h3 | h43
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43691)).mp h43
      norm_num [heq]
  | succ k ih =>
    rw [pow_succ 5 k, ← Nat.mul_assoc, pow_mul] at h
    rcases prime_fifth_step hp h with hprev | hfive
    · exact ih hprev
    · have := hp.two_le
      right
      omega

theorem family_mod_nine (k : ℕ) : 2^(17*5^k) % 9 = 2 ∨ 2^(17*5^k) % 9 = 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 5 k, ← Nat.mul_assoc, pow_mul]
    rw [Nat.pow_mod]
    rcases ih with h | h <;> rw [h] <;> decide

end A245211Family

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-- Extract the normalized mod-five residues when all prime factors after
removing one factor three are neutral. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 4 ≤ n.primeFactors.card → Odd n.primeFactors.card →
    OeisA245211.a n = n →
    (∀ t : ℕ, t.Prime → t ∣ (2 ^ n.primeFactors.card + 1) / 3 → t % 5 = 1) →
    ∃ x : ℕ → ZMod 5, x n.primeFactors.card = x 0 ∧ x 2 ≠ 0 ∧
      (2 : ZMod 5)^n.primeFactors.card = 2 ∧ 2*x 1+1 = 3*x 0 ∧
      ∀ j : ℕ, 1 ≤ j → j < n.primeFactors.card → 2*x (j+1)+1 = x j

/-- It remains to exclude fixed points with a nonneutral prime divisor of M. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 295 →
    (∃ t : ℕ, t.Prime ∧ t ∣ (2 ^ n.primeFactors.card + 1) / 3 ∧ t % 5 ≠ 1) →
    OeisA245211.a n ≠ n


lemma no_witness_seventeen_five (k t : ℕ) (ht : t.Prime)
    (hd : t ∣ (2^(17*5^k)+1)/3) : t % 5 = 1 := by
  have hm := A245211Family.family_mod_nine k
  let D := 2^(17*5^k)+1
  have hD : D = 3*(D/3) := by dsimp [D]; omega
  have h3 : ¬3 ∣ D/3 := by dsimp [D]; omega
  have htD : t ∣ D := by
    rw [hD]
    exact dvd_mul_of_dvd_right hd 3
  rcases A245211Family.primes_of_family k t ht htD with h | h
  · subst t
    exact (h3 hd).elim
  · exact h


theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro hc ho n hs hlo hodd hnp hex h115 h133 h161 h185 h187 h205 h295
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hw : (∃ t : ℕ, t.Prime ∧ t ∣ (2 ^ n.primeFactors.card + 1) / 3 ∧ t % 5 ≠ 1)
  · exact ho n hs hlo hodd hnp hex h115 h133 h161 h185 h187 h205 h295 hw
  · intro hfixed
    have hall : ∀ t : ℕ, t.Prime → t ∣ (2 ^ n.primeFactors.card + 1) / 3 → t % 5 = 1 := by
      intro t hp hd
      by_contra hm
      exact hw ⟨t,hp,hd,hm⟩
    obtain ⟨x,hper,hnz,hpow,hfirst,hrest⟩ := hc n hs (by omega) hodd hfixed hall
    exact hnz (A245211Family.single_factor_three (by decide) n.primeFactors.card
      (by omega) x hper hpow hfirst hrest)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
