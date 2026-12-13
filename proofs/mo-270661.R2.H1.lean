import OMAReductions.R_mo_270661_R2
import Mathlib

-- Credit: @JinhyeokYun

open Finset
open OMA.S_mo_270661 (sfp)

namespace Arc270661
theorem core_le_of_same_square_class {a b n q : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0)
    (h : a^2 * n = b^2 * q) : sfp n ≤ q := by
  have hv (p : ℕ) : n.factorization p % 2 = q.factorization p % 2 := by
    have hh := congrArg (fun v : ℕ => v.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero 2 ha) hn,
      Nat.factorization_mul (pow_ne_zero 2 hb) hq, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hh
    omega
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hq)
  let S := n.primeFactors ∪ q.primeFactors
  have hprod : (∏ p ∈ S, p ^ q.factorization p) = q := by
    calc
      _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        symm
        apply Finset.prod_subset (Finset.subset_union_right (s₁ := n.primeFactors))
        intro p _ hp
        have hz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [hz]
      _ = q := (Nat.prod_primeFactors_pow_factorization hq).symm
  calc
    sfp n ∣ ∏ p ∈ n.primeFactors, p ^ q.factorization p := by
      unfold sfp
      rw [Nat.prod_factorization_eq_prod_primeFactors]
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      rw [hv p]
      exact pow_dvd_pow p (Nat.mod_le _ _)
    _ ∣ ∏ p ∈ S, p ^ q.factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = q := hprod
end Arc270661

open Finset
open OMA.S_mo_270661 (sfp)
namespace PellFour

def value (a b : ℕ) : ℕ := (a^2+2*b^2)^3+3*(2*a*b)^3

def factor (a b : ℕ) : Fin 4 → ℕ := ![a+2*b,b,a,a+b]

lemma four_divisors (a b n : ℕ) (h : a^2 = 2*b^2+1)
    (e : value a b = 2*n+3) (i : Fin 4) : (factor a b i)^2 ∣ n+i.val := by
  have h' : (a:ℤ)^2 - 2*b^2 = 1 := sub_eq_iff_eq_add.mpr (by
    rw [add_comm]; exact_mod_cast h)
  unfold value at e
  have eq : ((a:ℤ)^2+2*b^2)^3+3*(2*a*b)^3 = 2*n+3 := by exact_mod_cast e
  let Q : Fin 4 → ℤ := ![
    -(a:ℤ)^4+4*a^3*b-4*a*b^3+4*b^4,
    6*a^4+12*a^3*b+8*b^4,
    a^4+12*a*b^3+12*b^4,
    2*(a:ℤ)^4-4*a^3*b+16*a*b^3-8*b^4]
  have id : (↑(factor a b i):ℤ)^2 * Q i = (n:ℤ)+i.val := by
    have unit := congrArg (fun z : ℤ => z^3) h'
    fin_cases i <;> simp [factor,Q] <;> linarith only [eq,unit]
  exact_mod_cast (show (↑(factor a b i):ℤ)^2 ∣ (n:ℤ)+i.val from ⟨Q i,id.symm⟩)

lemma pair_at (N : ℕ) : ∃ a b : ℕ, N < b ∧ b ≤ 7*(N+1) ∧ b ≤ a ∧ a^2 = 2*b^2+1 := by
  induction N with
  | zero => exact ⟨3,2,by decide,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨a,b,h,size,g,e⟩ := ih
    by_cases hc : N+1 < b
    · exact ⟨a,b,hc,by omega,g,e⟩
    have pos : 0 < b^2 := by
      have : 0 < b := by omega
      positivity
    have cap : a ≤ 2*b := by nlinarith
    refine ⟨3*a+4*b,2*a+3*b,by omega,by omega,by omega,?_⟩
    nlinarith only [e]

theorem scale (X : ℕ) (hx : 0 < X) : ∃ n : ℕ, X^12 ≤ n ∧ n ≤ 2^25*X^12 ∧
    ∀ i : ℕ, i < 4 → (sfp (n+i))^3 ≤ 206^3*n^2 := by
  obtain ⟨a,b,h,size,g,e⟩ := pair_at (X^2-1)
  have h2 : 0 < X^2 := by positivity
  have lb : X^2 ≤ b := by omega
  have ub : b ≤ 7*X^2 := by omega
  have hb : 0 < b := by omega
  have p : 0 < b^6 := by positivity
  have b2 : 0 < b^2 := by positivity
  have cap : a ≤ 2*b := by nlinarith
  have le : 12*b^6 ≤ value a b := by
    have w := Nat.pow_le_pow_left (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 g)) 3
    unfold value
    nlinarith only [w,Nat.zero_le ((a^2+2*b^2)^3),p]
  have hi : value a b ≤ 408*b^6 := by
    unfold value
    apply le_trans (Nat.add_le_add (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.pow_le_pow_left cap 2) (2*b^2)) 3)
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 cap)) 3)))
    exact le_of_eq (by ring)
  have odd : value a b % 2 = 1 := by
    unfold value
    rw [e]
    simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  let n := value a b/2-1
  have en : value a b = 2*n+3 := by unfold n; omega
  have lo : b^6 ≤ n := by omega
  have hi' : n+3 ≤ 206*b^6 := by omega
  refine ⟨n,?_,?_,?_⟩
  · have h6 := Nat.pow_le_pow_left lb 6
    rw [← pow_mul] at h6
    exact h6.trans lo
  · calc
      n ≤ 206*b^6 := by omega
      _ ≤ 206*(7*X^2)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub 6)
      _ = 24235694*X^12 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  intro i ilt
  let D := factor a b ⟨i,ilt⟩
  have hD : b ≤ D := by
    suffices ∀ j : Fin 4, b ≤ factor a b j from this ⟨i,ilt⟩
    intro j
    fin_cases j <;> simp [factor] <;> omega
  obtain ⟨q,hq⟩ : D^2 ∣ n+i := four_divisors a b n e en ⟨i,ilt⟩
  have qpos : q ≠ 0 := by
    intro h
    simp [h] at hq
    omega
  have hle : sfp (n+i) ≤ q := Arc270661.core_le_of_same_square_class
    (a:=1) (b:=D) (by decide) (by omega) (by omega) qpos (by simpa using hq)
  have hu : q ≤ 206*b^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < b^2)
    calc
      b^2*q ≤ D^2*q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 2)
      _ = n+i := hq.symm
      _ ≤ 206*b^6 := by omega
      _ = b^2*(206*b^4) := by ring
  calc
    _ ≤ (206*b^4)^3 := Nat.pow_le_pow_left (hle.trans hu) 3
    _ = 206^3*(b^6)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2)

end PellFour

theorem OMA.solution : OMA.R_mo_270661_R2.H1 := PellFour.scale
