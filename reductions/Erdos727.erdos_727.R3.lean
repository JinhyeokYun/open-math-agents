import FormalConjectures.ErdosProblems.«727»

-- Reduction Erdos727.erdos_727.R3 of Erdős Problem 727
-- Credit: @JinhyeokYun
-- Source: Elias, Erdős 396, https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5
/-!
Elias's stronger intermediate conclusion for Erdős 396 supplies a descending
product dividing a central binomial coefficient in a prescribed progression.
We isolate the weaker progression statement H1 that suffices here. H2 is a
finite arithmetic transfer from that progression to a doubled product.
The unrestricted conclusion of Erdős 396 alone is not used as a substitute
for H1. No part of the external proof is imported.
-/

namespace OMA.R_Erdos727_erdos_727_R3

private lemma factorialBridge {k t : ℕ} (h : k ≤ t)
    (hd : (2 * t).descFactorial (2 * k) ∣ t.centralBinom) :
    t.factorial ^ 2 ∣ (2 * (t - k)).factorial := by
  have hb : t.centralBinom * t.factorial ^ 2 = (2 * t).factorial := by
    rw [pow_two, ← mul_assoc, Nat.centralBinom_eq_two_mul_choose]
    simpa only [show 2 * t - t = t by omega] using
      Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
  have h2 : 2 * k ≤ 2 * t := by omega
  have hpos : 0 < (2 * t).descFactorial (2 * k) := by
    exact Nat.pos_of_ne_zero (fun e => (Nat.not_lt_of_ge h2)
      (Nat.descFactorial_eq_zero_iff_lt.mp e))
  apply (Nat.mul_dvd_mul_iff_right hpos).mp
  rw [show 2 * (t - k) = 2 * t - 2 * k by omega, Nat.factorial_mul_descFactorial h2,
    ← hb, mul_comm t.centralBinom]
  exact Nat.mul_dvd_mul_left _ hd

/-- Arbitrarily large endpoints for a length-k block. Only primes up to 2k
are constrained, and the congruence depth depends on the prime. -/
def H1 : Prop :=
  ∀ k ≥ 2, ∀ L : ℕ, ∃ t : ℕ, L ≤ t ∧ t.descFactorial k ∣ t.centralBinom ∧
    ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      p ^ ((2 * k + 1).factorial.factorization p + 1) ∣ t + 1

/-- The doubling step at one endpoint, with no asymptotic hypotheses. -/
def H2 : Prop :=
  ∀ k t : ℕ, k ≤ t → t.descFactorial k ∣ t.centralBinom →
    (∀ p : ℕ, p.Prime → p ≤ 2 * k →
      p ^ ((2 * k + 1).factorial.factorization p + 1) ∣ t + 1) →
    (2 * t).descFactorial (2 * k) ∣ t.centralBinom

theorem main : H1 → H2 → type_of% @Erdos727.erdos_727 := by
  intro h1 h2 k hk
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨t, ht, hd, hp⟩ := h1 k hk (L + k + 1)
  have hkt : k ≤ t := by omega
  refine ⟨t - k, ?_, by omega⟩
  change ((t - k + k).factorial) ^ 2 ∣ (2 * (t - k)).factorial
  rw [Nat.sub_add_cancel hkt]
  exact factorialBridge hkt (h2 k t hkt hd hp)

end OMA.R_Erdos727_erdos_727_R3
