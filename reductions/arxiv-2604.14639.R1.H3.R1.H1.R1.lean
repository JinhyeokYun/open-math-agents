import OMAReductions.R_arxiv_2604_14639_R1_H3_R1
import Mathlib

/-!
# The left boundary at arbitrary integer weight

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Start from i-kacba's left window and use the same divisibility premise.
Write q = m − 2r − 1. The two possible indices are aq and aq+1.
Above unit weight the first is impossible. In the second case the weight
divides 2^l−1. H1 excludes ties at every odd weight of five or more,
without an upper bound on the exponent, a lower cutoff on m or a premise
comparing the two nonadjacent scores. H2 deals only with even exponents
on one progression at weight three. H3 retains the two boundary rows at unit weight.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H1_R1
open OMA.S_arxiv_2604_14639

private lemma restrict (a l r q : ℕ) (hl : 0 < l) (ha : 1 < a) (he : r=a*q ∨ r=a*q+1)
    (hd : (a:ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l) :
    r=a*q+1 ∧ a ∣ 2^l-1 := by
  have hd' : a^l ∣ (r+1)^l-r^l := by
    have h : ((a^l:ℕ):ℤ) ∣ (((r+1)^l-r^l:ℕ):ℤ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)]
      push_cast
      exact hd
    exact_mod_cast h
  have h := (ZMod.natCast_eq_zero_iff _ a).mpr ((dvd_pow_self _ hl.ne').trans hd')
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)] at h
  rcases he with he | he
  · rw [he] at h
    push_cast at h
    rw [ZMod.natCast_self,zero_mul,zero_add,one_pow,zero_pow hl.ne',sub_zero] at h
    have hd1 : a ∣ 1 := (ZMod.natCast_eq_zero_iff 1 a).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hd1
    omega
  · refine ⟨he, (ZMod.natCast_eq_zero_iff _ a).mp ?_⟩
    rw [Nat.cast_sub (Nat.one_le_pow l 2 (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [he] at h
    push_cast at h
    rw [ZMod.natCast_self,zero_mul,zero_add,one_pow,one_add_one_eq_two] at h
    exact h

def H1 : Prop := ∀ l a m r : ℕ, 0 < l → 5 ≤ a → Odd a →
  1 ≤ r → 2*r+2 ≤ m → (a*m+a+2)/(2*a+1) = r+1 →
  a*m < (r+1)*(a+1)+a*r →
  (a:ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

def H2 : Prop := ∀ l q : ℕ, 0 < l → Even l → 0 < q →
  (3:ℤ)^l ∣ (((3*q+1:ℕ):ℤ)+1)^l-((3*q+1:ℕ):ℤ)^l →
  x (7*q+3) l 3 (3*q+1) ≠ x (7*q+3) l 3 (3*q+1+1)

def H3 : Prop := ∀ l r m : ℕ, 0 < l → 1 ≤ r → (m = 3*r ∨ m = 3*r+1) →
  x m l 1 r ≠ x m l 1 (r+1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R1_H3_R1.H1 := by
  intro hlarge hsmall hone l a m r hl ha ho _ _ _ hr hm hc hs hd _
  by_cases hh : 5 ≤ a
  · exact hlarge l a m r hl hh ho hr hm hc hs hd
  have hw := (Nat.le_div_iff_mul_le (show 0 < 2*a+1 by omega)).mp hc.ge
  by_cases h1 : a=1
  · subst a
    rw [Nat.cast_one]
    apply hone l r m hl hr
    simp only [one_mul,mul_one] at hw hs
    omega
  let q := m-(2*r+1)
  have hq : q+(2*r+1)=m := Nat.sub_add_cancel (by omega)
  have hqm := congrArg (fun t => a*t) hq
  change a*(q+(2*r+1))=a*m at hqm
  have hu : a*q ≤ r := by nlinarith
  have hv : r ≤ a*q+1 := by nlinarith
  obtain ⟨he,hres⟩ := restrict a l r q hl (by omega) (by omega) hd
  have hm' : m=(2*a+1)*q+3 := by nlinarith
  have hpos : 0 < q := by omega
  have hthree : a=3 := by obtain ⟨j,hj⟩ := ho; omega
  subst a
  have hev : Even l := by
    rcases Nat.even_or_odd l with he | ho'
    · exact he
    exfalso
    have z := (ZMod.natCast_eq_zero_iff _ 3).mpr hres
    rw [Nat.cast_sub (Nat.one_le_pow l 2 (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
    rw [show (2:ZMod 3) = -1 from by decide, ho'.neg_one_pow] at z
    exact (by decide : (-1:ZMod 3) - 1 ≠ 0) z
  rw [he] at hd
  rw [hm',he,show ((3:ℕ):ℝ)=3 from by norm_num]
  exact hsmall l q hl hev hpos hd

end OMA.R_arxiv_2604_14639_R1_H3_R1_H1_R1
