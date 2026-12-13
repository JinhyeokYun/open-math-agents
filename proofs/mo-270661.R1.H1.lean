import OMAReductions.R_mo_270661_R1
import Mathlib

-- Credit: @JinhyeokYun

open Finset
open OMA.S_mo_270661 (sfp)
namespace Arc270661

theorem short {M r L : ℕ} (hm : 0 < M) (hr : r < M) (hL : 0 < L)
    (h : ((L:ℝ) * Real.sin (Real.pi * (r:ℝ) / M))^2 < 1) :
    L*r < M ∨ L*(M-r) < M := by
  have small (a : ℕ) (ha : 2*a ≤ M)
      (hs : Real.sin (Real.pi * (a:ℝ) / M) = Real.sin (Real.pi * (r:ℝ) / M)) :
      L*a < M := by
    have m : 0 < (M:ℝ) := by positivity
    have v : 2*(a:ℝ) ≤ M := by exact_mod_cast ha
    have ang : Real.pi*(a:ℝ)/M ≤ Real.pi/2 := by
      rw [div_le_div_iff₀ m (by norm_num : (0:ℝ)<2)]
      nlinarith [mul_le_mul_of_nonneg_left v Real.pi_pos.le]
    have lo := Real.mul_le_sin (by positivity) ang
    rw [hs, show 2/Real.pi * (Real.pi*(a:ℝ)/M) = 2*(a:ℝ)/M by field_simp] at lo
    have hi : (L:ℝ)*Real.sin (Real.pi * (r:ℝ) / M) < 1 := by nlinarith
    have hi' := (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (L:ℝ))).trans_lt hi
    rw [←mul_div_assoc, div_lt_iff₀ m] at hi'
    have lt : (L:ℝ)*a < M := by nlinarith
    exact_mod_cast lt
  by_cases h' : 2*r ≤ M
  · exact Or.inl (small r h' rfl)
  · refine Or.inr (small (M-r) (by omega) ?_)
    rw [Nat.cast_sub hr.le, show Real.pi*((M:ℝ)-r)/M = Real.pi - Real.pi*r/M by
      field_simp, Real.sin_pi_sub]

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


lemma large_divisor {X n d i : ℕ} (hX : 0 < X) (lo : 2*X^4 ≤ n) (hi : n ≤ 4*X^4)
    (hi' : i < 4) (hd : 3*X ≤ d) (dv : d^2 ∣ n+i) :
    sfp (n+i)^2 < n := by
  have hpos : 0 < X^4 := by positivity
  have hn : 0 < n+i := by omega
  obtain ⟨q,hq⟩ := dv
  have hq' : q ≠ 0 := by intro h; simp [h] at hq; omega
  have hle : sfp (n+i) ≤ q :=
    core_le_of_same_square_class (a:=1) (b:=d) (by decide) (by omega) hn.ne' hq'
      (by simpa using hq)
  have dpos : 0 < d := by omega
  have hu : q ≤ X^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < d^2)
    calc
      d^2*q = n+i := hq.symm
      _ ≤ 9 * X^4 := by omega
      _ = (3*X)^2 * X^2 := by ring
      _ ≤ d^2 * X^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
  exact (Nat.pow_le_pow_left (hle.trans hu) 2).trans_lt (by rw [← pow_mul]; change X^4 < n; omega)

theorem localize (X M r : ℕ) (d : Fin 4 → ℕ) (hX : 0 < X) (hr : r < M)
    (hm : M ≤ 65536*X^8)
    (data : ∀ i : Fin 4, 3*X ≤ d i ∧ (d i)^2 ∣ M ∧ (d i)^2 ∣ 3*X^4+r+i.val)
    (near : ((65536*(X:ℝ)^4)*Real.sin (Real.pi * (r:ℝ) / M))^2 < 1) :
    ∃ n : ℕ, 2*X^4 ≤ n ∧ n ≤ 4*X^4 ∧ ∀ i < 4, sfp (n+i)^2 < n := by
  let L := 65536*X^4
  have hL : 0 < L := by unfold L; positivity
  have bd (x : ℕ) (hx : L*x < M) : x ≤ X^4 := by
    apply Nat.le_of_mul_le_mul_left _ hL
    exact ((hx.le.trans hm).trans (by unfold L; exact le_of_eq (by ring)))
  have h := short (Nat.zero_le _ |>.trans_lt hr) hr hL (by unfold L; push_cast; exact near)
  rcases h with l | l
  · have w := bd _ l
    refine ⟨3*X^4+r,by omega,by omega,fun i hi => ?_⟩
    obtain ⟨a,_,c⟩ := data ⟨i,hi⟩
    exact large_divisor hX (by omega) (by omega) hi a c
  · have w := bd _ l
    refine ⟨3*X^4+r-M,by omega,by omega,fun i hi => ?_⟩
    obtain ⟨a,b,c⟩ := data ⟨i,hi⟩
    apply large_divisor hX (by omega) (by omega) hi a
    rw [show 3*X^4+r-M+i = 3*X^4+r+i-M by omega]
    exact Nat.dvd_sub c b

end Arc270661

open Finset

namespace Arc270661
noncomputable def packet (L : ℕ) (z : ℂ) : ℝ :=
  let S := ∑ j ∈ Finset.range L, z^j
  4*‖S‖^4 - (L:ℝ)^2*‖(1-z)*S^2‖^2

noncomputable def phase (M r : ℕ) : ℂ :=
  Complex.exp (((2 * (Real.pi * (r:ℝ) / M) : ℝ) : ℂ) * Complex.I)

lemma bridge (M r L : ℕ) (h : 0 < packet L (phase M r)) :
    ((L:ℝ) * Real.sin (Real.pi * (r:ℝ) / M))^2 < 1 := by
  let θ := Real.pi*(r:ℝ)/M
  have id : ‖1 - phase M r‖^2 = 4*Real.sin θ^2 := by
    unfold phase
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    change (1-Real.cos (2*θ))*(1-Real.cos (2*θ)) +
      (0-Real.sin (2*θ))*(0-Real.sin (2*θ)) = _
    nlinarith only [Real.sin_sq_add_cos_sq (2*θ), Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  let S := ∑ j ∈ range L, (phase M r)^j
  change 0 < 4*‖S‖^4 - (L:ℝ)^2*‖(1-phase M r)*S^2‖^2 at h
  rw [norm_mul, norm_pow, mul_pow, id] at h
  change ((L:ℝ) * Real.sin θ)^2 < 1
  by_contra! bad
  nlinarith only [h, mul_le_mul_of_nonneg_right bad (by positivity : 0 ≤ ‖S‖^4)]

end Arc270661

theorem OMA.solution : OMA.R_mo_270661_R1.H1 := by
  exact fun X M r d hx hr hm data h =>
    Arc270661.localize X M r d hx hr hm data (by
      have hh := Arc270661.bridge M r (65536*X^4) h
      push_cast at hh
      exact hh)
