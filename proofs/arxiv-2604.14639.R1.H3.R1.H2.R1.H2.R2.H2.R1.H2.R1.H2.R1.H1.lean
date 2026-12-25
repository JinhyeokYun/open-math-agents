import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Excluding simultaneous order two and restricting the exceptional equality

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
This uses the explicit bound of the parent step and the two digit
conditions and prime test from pRizz's R1.H3.R1.H2.R1.

If every prime p dividing a divides 2r+1, apply LTE to the squares
(r+1)^2 and r^2. Combining the resulting valuations gives a^l ∣ l(2r+1).
Together with the polynomial row bound this forces a < 100 and l < 10.
It suffices to check the quotient z=l(2r+1)/a^l in a finite range at
those weights. Lean checks the second digit after reconstructing r
from this quotient. No bound is imposed as an extra hypothesis.

The exceptional equality implies a ∣ l(2r+1)+1. Multiplying the
first-digit relation by (−2l)^l modulo a eliminates r. Also,
if every prime dividing a were 1 modulo a divisor d≥3 of l, then
a would be both 1 and −1 modulo d.
-/

namespace RightPrime

private lemma lift_pair (l a r p e : ℕ) (hl : 0 < l) (hp : p.Prime) (ho : Odd p)
    (he : p^e ∣ a) (hr : p ∣ 2*r+1) (hf : a^l ∣ (r+1)^l-r^l) :
    p^(e*l) ∣ l*(2*r+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have ht' := Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by decide : 2≠0)
  have eq : (r+1)^2-r^2=2*r+1 := by
    rw [show (r+1)^2=r^2+(2*r+1) by ring];omega
  have hd : p ∣ (r+1)^2-r^2 := by rwa [eq]
  have nd : ¬ p ∣ (r+1)^2 := by
    intro h
    have hx := hp.dvd_of_dvd_pow h
    have hy : p ∣ 2*(r+1) := dvd_mul_of_dvd_right hx _
    have hu : p ∣ 1 := by
      rw [show 2*(r+1)=2*r+1+1 by omega] at hy
      exact (Nat.dvd_add_right hr).mp hy
    exact hp.not_dvd_one hu
  have hq : p^(e*l) ∣ ((r+1)^2)^l-(r^2)^l := by
    rw [←pow_mul ((r+1):ℕ),←pow_mul r]
    have hdv := (pow_dvd_pow_of_dvd he l).trans hf
    rw [mul_comm 2 l,pow_mul,pow_mul,pow_mul]
    rw [show ((r+1)^l)^2-(r^l)^2 = ((r+1)^l-r^l)*((r+1)^l+r^l) by
      rw [Nat.sub_mul];rw [show (r+1)^l*((r+1)^l+r^l)=((r+1)^l)^2+r^l*(r+1)^l by ring,
        show r^l*((r+1)^l+r^l)=r^l*(r+1)^l+(r^l)^2 by ring];omega]
    exact dvd_mul_of_dvd_left hdv _
  have hv := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
    (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left ht' hl.ne'))).mp hq
  rw [padicValNat.pow_sub_pow ho ht' hd nd hl.ne',eq] at hv
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity)).mpr
  rw [padicValNat.mul hl.ne' (by positivity),add_comm]
  exact hv

private lemma weight_dvd (a l r : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hl : 4 ≤ l)
    (hf : a^l ∣ (r+1)^l-r^l) (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1) :
    a^l ∣ l*(2*r+1) := by
  apply (Nat.factorization_prime_le_iff_dvd (show a^l ≠ 0 by positivity) (show l*(2*r+1) ≠ 0 by positivity)).mp
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,mul_comm]
  by_cases hpa : p ∣ a
  · have hop : Odd p := by
      rcases Nat.even_or_odd p with he|he
      · obtain ⟨k,hk⟩ := hpa
        exact False.elim ((Nat.not_even_iff_odd.mpr ho) (hk.symm ▸ he.mul_right k))
      · exact he
    have hd := lift_pair l a r p (a.factorization p) (by omega) hp hop
      (Nat.ordProj_dvd a p) (h p hp hpa) hf
    exact (hp.pow_dvd_iff_le_factorization (by positivity)).mp hd
  · simp [Nat.factorization_eq_zero_of_not_dvd hpa]

private lemma prime_three_rank (l a r p : ℕ) (hl : 4 ≤ l) (hp : p.Prime)
    (ho : Odd p) (hpa : p ∣ a) (hn : ¬p ∣ 2*r+1)
    (ht : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    3 ≤ Nat.gcd l (p-1) := by
  obtain ⟨hd,he⟩ := ht p 1 hp ho (by decide) (by simpa using hpa)
  by_contra! h
  rw [show Nat.gcd l (p-1)=2 by omega, one_mul,show (r+1)^2-r^2=2*r+1 by
    rw [show (r+1)^2=r^2+(2*r+1) by ring]; omega] at he
  have hv : padicValNat p l < l := by
    have h1 : l < 2^l := Nat.lt_two_pow_self
    have h2 := Nat.pow_le_pow_left hp.two_le l
    have h3 : p^padicValNat p l ≤ l := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    by_contra! h
    have := Nat.pow_le_pow_right hp.pos h
    omega
  exact hn ((dvd_pow_self _ (by omega : l-padicValNat p l ≠ 0)).trans he)

private lemma prime_odd (a p : ℕ) (ho : Odd a) (hpa : p ∣ a) : Odd p := by
  rcases Nat.even_or_odd p with he|he
  · obtain ⟨k,hk⟩ := hpa
    exact False.elim ((Nat.not_even_iff_odd.mpr ho) (hk.symm ▸ he.mul_right k))
  · exact he

private lemma modulus_of_primes (a d : ℕ) (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → d ∣ p-1) :
    a ≡ 1 [MOD d] := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases e : a=1
    · rw [e]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
    have hdp : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hp.one_le).mpr (h p hp hd)).symm
    obtain ⟨j,rfl⟩ := hd
    have hj : 0 < j := Nat.pos_of_mul_pos_left ha
    have hlt : j < p*j := by nlinarith [hp.one_lt]
    have hw := ih j hlt hj (fun q hq hqj => h q hq (hqj.trans (dvd_mul_left j p)))
    simpa only [one_mul] using hdp.mul hw

private lemma missing (a d : ℕ) (ha : 5 ≤ a) (hd : 3 ≤ d) (he : d ∣ a+1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1 := by
  by_contra! h
  have ha1 := modulus_of_primes a d (by omega) h
  have hv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ a)).mp ha1.symm
  have hdv : d ∣ 2 := by
    rw [show a+1=a-1+2 by omega] at he
    exact (Nat.dvd_add_right hv).mp he
  have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hdv
  omega

private lemma special_div (a l m r : ℕ) (he : 2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1)) :
    a ∣ l*(2*r+1)+1 := by
  have de : 2*l*(a*m) = a*(4*l*r+l+1)+(l*(2*r+1)+1) := by rw [he]; ring
  have hd : a ∣ 2*l*(a*m) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [de] at hd
  exact (Nat.dvd_add_right (dvd_mul_right a _)).mp hd

private lemma special_power (a l r : ℕ) (hl : 4 ≤ l)
    (hd : a ∣ l*(2*r+1)+1) (hf : a^l ∣ (r+1)^l-r^l) :
    (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l := by
  have h₁ := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h₂ := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self _ (by omega : l ≠ 0)).trans hf)
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)] at h₂
  push_cast at h₁ h₂
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have ex : ((l:ZMod a)+1)=(-2*l)*r := by linear_combination h₁
  have ey : (1-l:ZMod a)=(-2*l)*(r+1) := by linear_combination h₁
  rw [ex,ey,mul_pow ((-2:ZMod a)*l) (r:ZMod a),mul_pow ((-2:ZMod a)*l) ((r:ZMod a)+1),sub_eq_zero]
  exact congrArg (fun x => ((-2:ZMod a)*l)^l*x) (sub_eq_zero.mp h₂).symm

private lemma poly_step (a l : ℕ) (ha : 5 ≤ a) (hl : 4 ≤ l) :
    (l+1)^4 ≤ a*l^4 := by
  apply le_trans _ (Nat.mul_le_mul_right _ ha)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  nlinarith [Nat.zero_le (t^4), Nat.zero_le (t^3), Nat.zero_le (t^2)]

private lemma poly_large (a n l : ℕ) (ha : 5 ≤ a) (hn : 4 ≤ n) (hl : n ≤ l)
    (hb : 16*n^4*(a+1)^2 ≤ a^n) : 16*l^4*(a+1)^2 ≤ a^l := by
  induction l,hl using Nat.le_induction with
  | base => exact hb
  | succ i hi ih =>
    rw [pow_succ a i]
    calc _ ≤ 16*(a*i^4)*(a+1)^2 :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (poly_step a i ha (by omega)))
      _ = 16*i^4*(a+1)^2*a := by ring
      _ ≤ _ := Nat.mul_le_mul_right a ih

private lemma finite_box (a l r : ℕ) (ha : 5 ≤ a) (hl : 4 ≤ l)
    (hs : r+1 ≤ 8*l^3*(a+1)^2) (hd : a^l ∣ l*(2*r+1)) :
    a < 100 ∧ l < 10 ∧ l*(2*r+1) < 16*l^4*(a+1)^2 := by
  have h : l*(2*r+1) < 16*l^4*(a+1)^2 := by nlinarith [Nat.mul_le_mul_left l hs]
  have k := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hd) h
  have hb : (a+1)^2 ≤ 2*a^2 := by nlinarith
  refine ⟨?_,?_,h⟩
  · by_contra! hg
    apply k.not_ge
    apply poly_large a 4 l ha (by decide) hl
    nlinarith [Nat.mul_le_mul_right (a^2) (Nat.pow_le_pow_left hg 2)]
  · by_contra! hg
    apply k.not_ge
    apply poly_large a 10 l ha (by decide) hg
    nlinarith [Nat.mul_le_mul_right (a^2) (Nat.pow_le_pow_left ha 8)]

private def block (l a r : ℕ) : ℕ :=
  r^l + a^l*(r.descFactorial 2 / (2:ℕ).factorial)^l

private def test (l a z : ℕ) : Bool :=
  let r := (a^l*z)/(2*l)
  (l*(2*r+1) == a^l*z) &&
    (block l a r % ((a^l)^2) == block l a (r+1) % ((a^l)^2))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ i : Fin 6, ∀ j : Fin 48,
    let l := i.val+4
    let a := 2*j.val+5
    ∀ k : Fin (16*l^4*(a+1)^2 / a^l), test l a (k.val+1)=false := by
  decide +kernel

theorem no_linear (a l r : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hl : 4 ≤ l)
    (hs : r+1 ≤ 8*l^3*(a+1)^2)
    (h₂ : (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
      (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l))) :
    ¬ a^l ∣ l*(2*r+1) := by
  intro hd
  obtain ⟨h1,h2,h3⟩ := finite_box a l r ha hl hs hd
  obtain ⟨j,hj⟩ := ho
  have cert := checked ⟨l-4,by omega⟩ ⟨j-2,by omega⟩
  dsimp only at cert
  rw [show l-4+4=l by omega,show 2*(j-2)+5=a by omega] at cert
  obtain ⟨z,hz⟩ := hd
  have hp : 0 < z := by
    by_contra! h
    rw [show z=0 by omega,mul_zero] at hz
    exact (show 0 < l*(2*r+1) by positivity).ne hz.symm
  have hu : z ≤ 16*l^4*(a+1)^2 / a^l := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,←hz]
    exact h3.le
  have hc := cert ⟨z-1,by omega⟩
  dsimp only at hc
  rw [show z-1+1=z by omega] at hc
  have hr : a^l*z/(2*l)=r := by
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  have he : block l a r ≡ block l a (r+1) [MOD (a^l)^2] := by
    unfold block
    rw [← Nat.choose_eq_descFactorial_div_factorial,← Nat.choose_eq_descFactorial_div_factorial,
      Nat.modEq_iff_dvd]
    push_cast
    convert h₂ using 1
    ring
  unfold test at hc
  dsimp only at hc
  rw [hr,hz,beq_self_eq_true,beq_iff_eq.mpr (show block l a r % ((a^l)^2) =
    block l a (r+1) % ((a^l)^2) from he)] at hc
  contradiction

theorem necessary (l a m r : ℕ) (hl : 4 ≤ l) (ha : 5 ≤ a) (ho : Odd a)
    (h : r+1 ≤ 8*l^3*(a+1)^2 ∨ 2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1))
    (hf : (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l)
    (hs : (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
      (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)))
    (ht : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    (∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
    (2*l*(a*m)=2*l*((2*a+1)*r)+(l+1)*(a+1) →
      (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ 2*r+1 ∧ 3 ≤ Nat.gcd l (p-1)) ∧
      (∀ d : ℕ, 3 ≤ d → d ∣ l → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ d ∣ p-1)) := by
  have hf' : a^l ∣ (r+1)^l-r^l := by
    have h : ((a^l:ℕ):ℤ) ∣ (((r+1)^l-r^l:ℕ):ℤ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) _)]
      push_cast
      exact hf
    exact_mod_cast h
  have g (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hn : ¬p ∣ 2*r+1) :=
    prime_three_rank l a r p hl hp (prime_odd a p ho hpa) hpa hn ht
  have h₃ (hd : a ∣ l*(2*r+1)+1) (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) : ¬p ∣ 2*r+1 := by
    intro hb
    have hm : p ∣ l*(2*r+1) := dvd_mul_of_dvd_right hb _
    exact hp.not_dvd_one ((Nat.dvd_add_right hm).mp (hpa.trans hd))
  constructor
  · rcases h with h | e
    · have ex : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬p ∣ 2*r+1 := by
        by_contra! hh
        exact no_linear a l r ha ho hl h hs (weight_dvd a l r ha ho hl hf' hh)
      obtain ⟨p,hp,hpa,hn⟩ := ex
      exact ⟨p,hp,hpa,hn,g p hp hpa hn⟩
    · obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      have hn := h₃ (special_div a l m r e) p hp hpa
      exact ⟨p,hp,hpa,hn,g p hp hpa hn⟩
  · intro e
    have hd := special_div a l m r e
    refine ⟨special_power a l r hl hd hf',?_,?_⟩
    · intro p hp hpa
      have hn := h₃ hd p hp hpa
      exact ⟨hn,g p hp hpa hn⟩
    · intro d hd hdl
      apply missing a d ha hd
      apply hdl.trans
      have hk : 2*l*(a*m)=l*(2*((2*a+1)*r)+(a+1))+(a+1) := by rw [e];ring
      have hm : l ∣ 2*l*(a*m) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      rw [hk] at hm
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hm

end RightPrime

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := RightPrime.necessary
