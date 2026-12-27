import OMAReductions.R_oeis_a256224_R1
import Mathlib

/-!
# A256224: pressure on finite sets of prime divisors

Source: https://oeis.org/A256224. Statement by @max-otc, tail step by
@perturbedmuffin. The two-prime result of @jh005479-sudo, the ordered
exchange in @TheBeems' work, and @vavo's simultaneous obstruction are
background. This criterion uses occupation frequencies for the actual
greedy stream, with no independence assumption on successive terms.

A is the number of empty labels, U the number containing just p, C the
number meeting other primes but not p, D those meeting both p and other
primes, E those with at least two primes but not p. G counts empty outputs
with p absent at both preceding positions. The first two truncated
indices are immaterial because the deterministic errors are bounded.

Deleting the other primes one at a time suggests weight 1/(q-1) for
adding q to a label. B is the sum of all nonempty subset weights and
B-L retains only subsets of size at least two.
The frequency inequalities are a separate mathematical problem.
-/

namespace OMA.R_oeis_a256224_R1_H2_R2
open Finset Filter OMA.S_oeis_a256224
open scoped Classical

/-- Two charges on actual prefixes and eventual absence of an entire
prime support in the event of an omission. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → (∀ n : ℕ, 1 ≤ n → a n ≠ m) →
  (∃ K : ℕ, ∀ i ≥ K, (a (i+1)).primeFactors ≠ m.primeFactors) ∧
  ∀ p : ℕ,
  let mask (i : ℕ) := m.primeFactors.filter fun q => q ∣ a (i+1)
  let cnt (P : ℕ → Prop) (n : ℕ) := ((range n).filter P).card
  let A := cnt fun i => (mask i).card = 0
  let U := cnt fun i => p ∈ mask i ∧ (mask i).card = 1
  let C := cnt fun i => p ∉ mask i ∧ 1 ≤ (mask i).card
  let D := cnt fun i => p ∈ mask i ∧ 2 ≤ (mask i).card
  let E := cnt fun i => p ∉ mask i ∧ 2 ≤ (mask i).card
  let G := cnt fun i => (mask i).card = 0 ∧ p ∉ mask (i-1) ∧ p ∉ mask (i-2)
  ∃ K : ℕ, ∀ n ≥ K, U n ≤ C n + K ∧ A n ≤ G n + 2 * D n + E n + K

/-- Deletion of other prime labels and insertion of p along one common
subsequence of prefixes. Only needed in the strict range. -/
def H2 : Prop := ∀ m p : ℕ, 100 < m → p ∈ m.primeFactors →
  let T := m.primeFactors.erase p
  let B := (∏ q ∈ T, ((q:ℝ)/((q:ℝ)-1))) - 1
  let L := ∑ q ∈ T, (1:ℝ)/((q:ℝ)-1)
  (p:ℝ)*B + 2*B^2 - L < 1 →
  let mask (i : ℕ) := m.primeFactors.filter fun q => q ∣ a (i+1)
  let cnt (P : ℕ → Prop) (n : ℕ) := ((range n).filter P).card
  let A := cnt fun i => (mask i).card = 0
  let U := cnt fun i => p ∈ mask i ∧ (mask i).card = 1
  let C := cnt fun i => p ∉ mask i ∧ 1 ≤ (mask i).card
  let D := cnt fun i => p ∈ mask i ∧ 2 ≤ (mask i).card
  let E := cnt fun i => p ∉ mask i ∧ 2 ≤ (mask i).card
  let G := cnt fun i => (mask i).card = 0 ∧ p ∉ mask (i-1) ∧ p ∉ mask (i-2)
  ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
  ∃ α u c d e g : ℝ,
    let rate (f : ℕ → ℕ) (x : ℝ) :=
      Tendsto (fun i => (f (s i):ℝ) / (s i:ℝ)) atTop (nhds x)
    rate A α ∧ rate U u ∧ rate C c ∧ rate D d ∧ rate E e ∧ rate G g ∧
    0 < α ∧ c ≤ B*α ∧ d ≤ B*u ∧ e ≤ (B-L)*α ∧ g ≤ ((p:ℝ)-1)*u

/-- On the remaining finite prime sets, recurrence of the exact support
suffices. There is no prescribed exponent or position. -/
def H3 : Prop := ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, Nat.Prime p) →
  (∀ p ∈ S,
    let T := S.erase p
    let B := (∏ q ∈ T, ((q:ℝ)/((q:ℝ)-1))) - 1
    let L := ∑ q ∈ T, (1:ℝ)/((q:ℝ)-1)
    1 ≤ (p:ℝ)*B + 2*B^2 - L) →
  ∀ K : ℕ, ∃ i ≥ K, (a (i+1)).primeFactors = S


lemma pressure (p : ℕ) (hp : 1 ≤ p) (B L : ℝ) (hb : 0 ≤ B)
    {A U C D E G : ℕ → ℕ}
    (charged : ∃ K : ℕ, ∀ n ≥ K, U n ≤ C n + K ∧ A n ≤ G n + 2 * D n + E n + K)
    (freq : ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      ∃ α u c d e g : ℝ,
        let rate (f : ℕ → ℕ) (x : ℝ) :=
          Tendsto (fun i => (f (s i):ℝ) / (s i:ℝ)) atTop (nhds x)
        rate A α ∧ rate U u ∧ rate C c ∧ rate D d ∧ rate E e ∧ rate G g ∧
        0 < α ∧ c ≤ B*α ∧ d ≤ B*u ∧ e ≤ (B-L)*α ∧ g ≤ ((p:ℝ)-1)*u) :
    1 ≤ (p:ℝ)*B + 2*B^2 - L := by
  obtain ⟨K,hK⟩ := charged
  obtain ⟨s,large,α,u,c,d,e,g,h⟩ := freq
  dsimp only at h
  obtain ⟨limA,limU,limC,limD,limE,limG,positive,delC,delD,delE,addG⟩ := h
  have small : Tendsto (fun n => (K:ℝ)/(s n:ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (K:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp large)
  have late : ∀ᶠ n in atTop, K ≤ s n := large.eventually (eventually_ge_atTop K)
  have hU : u ≤ c := by
    have r := limC.add small
    rw [add_zero] at r
    apply le_of_tendsto_of_tendsto limU r
    filter_upwards [late] with n hn
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (hK _ hn).1
  have hA : α ≤ g + 2*d + e := by
    have r := ((limG.add (limD.const_mul 2)).add limE).add small
    rw [add_zero] at r
    apply le_of_tendsto_of_tendsto limA r
    filter_upwards [late] with n hn
    rw [← mul_div_assoc, ← add_div, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (hK _ hn).2
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have w : 0 ≤ (p:ℝ)-1+2*B := by linarith
  apply le_of_mul_le_mul_right _ positive
  rw [one_mul]
  calc
    α ≤ ((p:ℝ)-1+2*B)*u + (B-L)*α := by linarith only [hA, addG, delD, delE]
    _ ≤ ((p:ℝ)-1+2*B)*(B*α) + (B-L)*α :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hU.trans delC) w) _
    _ = ((p:ℝ)*B+2*B^2-L)*α := by ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a256224_R1.H2 := by
  intro h1 h2 h3 m hm
  by_contra! miss
  obtain ⟨⟨K,hK⟩,charged⟩ := h1 m (by omega) miss
  have hn := Nat.nonempty_primeFactors.mpr (show 1 < m by omega)
  have prime : ∀ p ∈ m.primeFactors, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  refine (h3 m.primeFactors hn prime ?_ K).elim (fun i hi => hK i hi.1 hi.2)
  intro p hp
  let T := m.primeFactors.erase p
  let B := (∏ q ∈ T, ((q:ℝ)/((q:ℝ)-1))) - 1
  let L := ∑ q ∈ T, (1:ℝ)/((q:ℝ)-1)
  change 1 ≤ (p:ℝ)*B + 2*B^2 - L
  have hb : 0 ≤ B := by
    apply sub_nonneg.mpr
    apply Finset.one_le_prod
    intro q hq
    have hq' := (prime q (Finset.mem_erase.mp hq).2).two_le
    have : (2:ℝ) ≤ q := by exact_mod_cast hq'
    apply (le_div_iff₀ (by linarith : 0 < (q:ℝ)-1)).mpr
    linarith
  by_contra! metric
  have bound := pressure p (prime p hp).one_le B L hb (charged p) (h2 m p hm hp metric)
  exact (not_lt_of_ge bound) metric

end OMA.R_oeis_a256224_R1_H2_R2
