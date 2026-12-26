import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# A cyclotomic restriction for all weights on the right boundary

Seok Hyun Byun and Svetlana Poznanović, Conjecture 1.1(c),
https://arxiv.org/abs/2604.14639.

The adjacent comparison is from @i-kacba in R1.H3.R1. We use the
prime-power condition of @pRizz in R1.H3.R1.H2.R1 and the row,
center and exponent bounds of @JinhyeokYun in preceding reductions.

Write s=r+1. At each p dividing the weight, the earlier condition
involves g=gcd(ℓ,p−1). The factors F_d=r^φ(d) Φ_d(s/r) for d dividing
g are integers, positive and pairwise coprime at p. In fact only
d=ord_p(s/r) can contribute. The relevant weight primes with the
same order share a single F_d. Thus if D is the set of orders,
a^ℓ divides ℓ times the product over D. Comparing heights gives
ℓ<4∑_{d∈D}φ(d). The centered case uses a separate polynomial row
estimate. Its only two exceptions in the elementary size comparison
are excluded by the order at five.

For d≥3 the sum of the primitive d-th roots is the Möbius function.
Applying the arithmetic-geometric mean inequality to |s−rζ|² gives
F_d² ≤ (3s²)^φ(d). If a=p^e then ℓ divides p−1, and the preceding
row estimate gives 3s² < (pa)^4. This forces
eℓ < 2(e+1)φ(d) ≤ 2(e+1)φ(ℓ), including all proper divisor orders.
-/

namespace OrderRight
open Polynomial Finset

private noncomputable def raw (r d : ℕ) : ℤ :=
  eval ((r:ℤ)+1) ((cyclotomic d ℤ).scaleRoots (r:ℤ))

private noncomputable def cf (r d : ℕ) : ℕ := (raw r d).toNat

private lemma raw_cast (K : Type*) [Field K] (r d : ℕ) (hr : (r:K)≠0) :
    (raw r d : K) = (r:K)^d.totient * eval (((r:K)+1)/r) (cyclotomic d K) := by
  let f := Int.castRingHom K
  have h := scaleRoots_eval₂_mul (p:=cyclotomic d ℤ) f (((r:K)+1)/r) (r:ℤ)
  have e : f (r:ℤ)*(((r:K)+1)/r)=f ((r:ℤ)+1) := by
    simp only [map_natCast,map_add,map_one]
    field_simp
  rw [e,eval₂_at_apply,natDegree_cyclotomic,eval₂_eq_eval_map,map_cyclotomic,map_natCast] at h
  exact h

private lemma raw_pos (r d : ℕ) (hr : 0<r) : 0 < raw r d := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have h : 1 < ((r:ℝ)+1)/r := (lt_div_iff₀ hr').mpr (by linarith)
  have hh : 0 < (raw r d : ℝ) := by
    rw [raw_cast ℝ r d hr'.ne']
    exact mul_pos (by positivity) (lt_of_lt_of_le
      (pow_pos (sub_pos.mpr h) d.totient) (sub_one_pow_totient_le_cyclotomic_eval h d))
  exact_mod_cast hh

private lemma cf_cast (K : Type*) [Field K] (r d : ℕ) (hr : 0<r) (hr' : (r:K)≠0) :
    (cf r d : K) = (r:K)^d.totient * eval (((r:K)+1)/r) (cyclotomic d K) := by
  rw [←raw_cast K r d hr',show (cf r d:K)=((cf r d:ℤ):K) by simp]
  unfold cf
  rw [Int.toNat_of_nonneg (raw_pos r d hr).le]

private lemma cf_bounds (r d : ℕ) (hr : 0<r) :
    0 < cf r d ∧ cf r d ≤ (2*r+1)^d.totient := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have h : 1 < ((r:ℝ)+1)/r := (lt_div_iff₀ hr').mpr (by linarith)
  refine ⟨by unfold cf; have := raw_pos r d hr; omega,?_⟩
  have hi : (cf r d:ℝ) ≤ (2*(r:ℝ)+1)^d.totient := by
    rw [cf_cast ℝ r d hr hr'.ne']
    apply le_trans (mul_le_mul_of_nonneg_left (cyclotomic_eval_le_add_one_pow_totient h d)
      (show 0 ≤ (r:ℝ)^d.totient by positivity))
    rw [←mul_pow,show (r:ℝ)*(((r:ℝ)+1)/r+1)=2*r+1 by field_simp;ring]
  exact_mod_cast hi

private lemma cf_prod (r n : ℕ) (hr : 0<r) (hn : 0<n) :
    (∏ d ∈ n.divisors, cf r d)=(r+1)^n-r^n := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  let x := ((r:ℝ)+1)/r
  have h : (∏ d ∈ n.divisors, (cf r d:ℝ))=((r:ℝ)+1)^n-(r:ℝ)^n := by
    simp only [cf_cast ℝ r _ hr hr'.ne',Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    have hx := congrArg (evalRingHom x) (prod_cyclotomic_eq_X_pow_sub_one hn ℝ)
    rw [map_prod,map_sub,map_pow,map_one] at hx
    change (∏ d ∈ n.divisors, eval x (cyclotomic d ℝ))=(eval x X)^n-1 at hx
    rw [eval_X] at hx
    rw [hx,mul_sub,←mul_pow,mul_one,show (r:ℝ)*x=r+1 by unfold x;field_simp]
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) _),Nat.cast_prod,h]
  push_cast
  rfl

private lemma cf_root (r d p : ℕ) [Fact p.Prime] (hr : 0<r) (hr' : ¬p ∣ r)
    (hd : ¬p ∣ d) (hp : p ∣ cf r d) : IsPrimitiveRoot (((r:ZMod p)+1)/r) d := by
  let _ : NeZero (d : ZMod p) :=
    ⟨fun he => hd ((ZMod.natCast_eq_zero_iff _ _).mp he)⟩
  have hz : (r:ZMod p)≠0 := fun he => hr' ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  rw [cf_cast _ _ _ hr hz] at hv
  exact isRoot_cyclotomic_iff.mp ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hz))

noncomputable def ord (r p : ℕ) := orderOf (((r:ZMod p)+1)*(r:ZMod p)⁻¹)

private lemma cf_div (r d : ℕ) (hr : 0<r) (hd : 0<d) :
    cf r d ∣ (r+1)^d-r^d := by
  rw [← cf_prod r d hr hd]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl d,hd.ne'⟩)

private lemma strong_order (r p k : ℕ) (hr : 0<r) (h2 : 2 ≤ ord r p)
    (hk : 0<k) (hd : p^k ∣ cf r (ord r p)) (hno : ¬ p ∣ 2*r+1) :
    3 ≤ ord r p := by
  by_contra! h
  have he : ord r p=2 := by omega
  rw [he] at hd
  have h₀ : p ∣ (r+1)^2-r^2 :=
    ((dvd_pow_self p hk.ne').trans hd).trans (cf_div _ _ hr (by decide))
  rw [show (r+1)^2=r^2+(2*r+1) by ring,Nat.add_sub_cancel_left] at h₀
  exact hno h₀

theorem cyclo_local (r n p k : ℕ) (hr : 0<r) (hn : 0<n) (hp : p.Prime)
    (hk : 0<k) (hpn : ¬p ∣ n) (he : p^k ∣ (r+1)^n-r^n) :
    ord r p ∣ n ∧ 2 ≤ ord r p ∧ p^k ∣ cf r (ord r p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h0 : p ∣ (r+1)^n-r^n := (dvd_pow_self _ hk.ne').trans he
  have hpr : ¬p ∣ r := by
    intro hh
    have h1 := dvd_add (hh.trans (dvd_pow_self _ hn.ne')) h0
    rw [Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) _)] at h1
    exact hp.not_dvd_one ((Nat.dvd_add_right hh).mp (hp.dvd_of_dvd_pow h1))
  rw [←cf_prod r n hr hn] at he h0
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ n.divisors, p ∣ cf r d := by
    by_contra! h
    exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right
      (fun i hi => hp.coprime_iff_not_dvd.mpr (h i hi)))) h0
  have hn₀ (z : ℕ) (hz : z ∈ n.divisors) : ¬p ∣ z :=
    fun h => hpn (h.trans (Nat.dvd_of_mem_divisors hz))
  have root := cf_root r d p hr hpr (hn₀ d hd) hd'
  have hcp : p.Coprime (∏ i ∈ n.divisors.erase d, cf r i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    obtain ⟨hid,hi'⟩ := Finset.mem_erase.mp hi
    exact hp.coprime_iff_not_dvd.mpr
      (fun hh => hid ((cf_root _ _ _ hr hpr (hn₀ _ hi') hh).unique root))
  have hfd : p^k ∣ cf r d := by
    apply (hcp.pow_left k).dvd_of_dvd_mul_left
    rwa [Finset.prod_erase_mul _ _ hd]
  have hdv := Nat.dvd_of_mem_divisors hd
  have hd2 : 2 ≤ d := by
    have hd0 := Nat.pos_of_mem_divisors hd
    by_contra! h
    have hb := cf_prod r 1 hr (by decide)
    simp only [Nat.divisors_one,Finset.prod_singleton,pow_one,Nat.add_sub_cancel_left] at hb
    rw [show d=1 by omega,hb] at hd'
    exact hp.not_dvd_one hd'
  have ho : d = ord r p := by simpa only [ord,div_eq_mul_inv] using root.eq_orderOf
  rw [←ho];exact ⟨hdv,hd2,hfd⟩

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma unity_next (n : ℕ) (hn : 0<n) :
    (X^n-1 : ℂ[X]).nextCoeff = (if n=1 then -1 else 0) := by
  by_cases h : n=1
  · subst n;rw [pow_one,← map_one (C : ℂ →+* ℂ[X]),nextCoeff_X_sub_C];simp
  rw [if_neg h, nextCoeff, ← map_one (C : ℂ →+* ℂ[X]),natDegree_X_pow_sub_C,if_neg hn.ne']
  rw [coeff_sub,coeff_X_pow,coeff_C]
  simp [show n-1≠n by omega,show n-1≠0 by omega]

private lemma cyclo_next (d : ℕ) (hd : 0<d) :
    (cyclotomic d ℂ).nextCoeff = -(μ d:ℂ) := by
  let f := fun k : ℕ => (cyclotomic k ℂ).nextCoeff
  let g := fun k : ℕ => if k=1 then (-1:ℂ) else 0
  have hs (n : ℕ) (hn : 0<n) : ∑ i ∈ n.divisors, f i = g n := by
    unfold f g
    rw [← Monic.nextCoeff_prod n.divisors (fun i => cyclotomic i ℂ)
      (fun i _ => cyclotomic.monic i ℂ),prod_cyclotomic_eq_X_pow_sub_one hn,unity_next n hn]
  have hv := (sum_eq_iff_sum_mul_moebius_eq (f:=f) (g:=g)).mp hs d hd
  change f d = _
  rw [←hv,Finset.sum_eq_single_of_mem (d,1) (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,hd.ne'⟩)]
  · simp [g]
  · rintro ⟨i,j⟩ h hne
    have hij := (Nat.mem_divisorsAntidiagonal.mp h).1
    have hj : j≠1 := by
      intro he;subst j;simp at hij;exact hne (by ext <;> simp [hij])
    simp [g,hj]

private lemma sum_primitive (d : ℕ) (hd : 0<d) :
    ∑ z ∈ primitiveRoots d ℂ, z.re = (μ d:ℝ) := by
  have h := cyclo_next d hd
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'),
    Monic.nextCoeff_prod _ _ (fun z _ => monic_X_sub_C z)] at h
  simp only [nextCoeff_X_sub_C] at h
  have hj := congrArg Complex.re h
  simpa only [Complex.re_sum,Complex.neg_re,Complex.intCast_re,Finset.sum_neg_distrib,neg_inj] using hj

private lemma prod_le_mean_bound (I : Finset ℂ) (x : ℂ → ℝ) (B : ℝ) (hB : 0<B)
    (hx : ∀ z ∈ I, 0 ≤ x z) (hs : ∑ z ∈ I, x z ≤ I.card*B) :
    ∏ z ∈ I, x z ≤ B^I.card := by
  have hu (z : ℂ) : x z ≤ Real.exp (x z/B-1)*B :=
    (div_le_iff₀ hB).mp (by linarith only [Real.add_one_le_exp (x z/B-1)])
  have hb : ∑ z ∈ I, (x z/B-1) ≤ 0 := by
    rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ hB).mpr hs)
  apply le_trans (Finset.prod_le_prod hx (fun z _ => hu z))
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.prod_const]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr hb)

private lemma cf_complex (r d : ℕ) (hr : 0<r) (hd : 0<d) :
    (cf r d:ℂ) = ∏ z ∈ primitiveRoots d ℂ, ((r:ℂ)+1-r*z) := by
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  let x := ((r:ℂ)+1)/r
  have he := congrArg (evalRingHom x)
    (cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'))
  rw [map_prod] at he
  change eval x (cyclotomic d ℂ)=∏ z ∈ primitiveRoots d ℂ, eval x (X-C z) at he
  simp only [eval_sub,eval_X,eval_C] at he
  rw [cf_cast ℂ r d hr hr',he,← Complex.card_primitiveRoots d,← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun z _ => by unfold x;field_simp

private lemma norm_point (s r : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ‖(s:ℂ)-(r:ℂ)*z‖^2 = s^2+r^2-2*s*r*z.re := by
  have h : z.re*z.re+z.im*z.im=1 := by rw [←Complex.normSq_apply,← Complex.sq_norm,hz];ring
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im]
  linarith only [congrArg (fun x => r^2*x) h]

private lemma norm_sum (s r : ℝ) (d : ℕ) (hd : 3 ≤ d) (hr : 0 ≤ r) (hs : r ≤ s) :
    ∑ z ∈ primitiveRoots d ℂ, ‖(s:ℂ)-(r:ℂ)*z‖^2 ≤ d.totient*(3*s^2) := by
  have hd' : 0<d := by omega
  have h2 : 2 ≤ d.totient := by
    by_contra! h
    have := Nat.le_of_dvd (by decide : 0<2) (Nat.dvd_two_of_totient_le_one hd' (by omega))
    omega
  have hmu : (-1:ℝ) ≤ μ d := by
    rcases moebius_eq_or d with h|h|h <;> rw [h] <;> norm_num
  have hpt := Finset.sum_congr (s₁:=primitiveRoots d ℂ) (s₂:=primitiveRoots d ℂ)
    (f:=fun z => ‖(s:ℂ)-(r:ℂ)*z‖^2)
    (g:=fun z => s^2+r^2-2*s*r*z.re) rfl
    (fun z hz => norm_point s r z (((mem_primitiveRoots hd').mp hz).norm'_eq_one hd'.ne'))
  rw [hpt,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Complex.card_primitiveRoots,← Finset.mul_sum,sum_primitive d hd']
  have hs0 := hr.trans hs
  have h₁ : 2*s*r ≤ 2*s^2 := by nlinarith
  have h₂ : r^2 ≤ s^2 := by nlinarith
  have h₃ : (2:ℝ) ≤ d.totient := by exact_mod_cast h2
  linarith only [mul_le_mul_of_nonneg_left hmu (by positivity : (0:ℝ) ≤ 2*s*r),
    h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ d.totient),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg s)]

theorem cf_sqrt_three (r d : ℕ) (hr : 0<r) (hd : 3 ≤ d) :
    (cf r d)^2 ≤ (3*(r+1)^2)^d.totient := by
  have h := norm_sum ((r:ℝ)+1) r d hd (by positivity) (by linarith)
  rw [← Complex.card_primitiveRoots d] at h
  have hh := prod_le_mean_bound _ _ _ (by positivity)
    (fun z _ => sq_nonneg _) h
  push_cast at hh
  rw [Finset.prod_pow,←norm_prod,←cf_complex r d hr (by omega),
    Complex.norm_natCast,Complex.card_primitiveRoots] at hh
  exact_mod_cast hh

private lemma totient_mul_upper (a b : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc p a]
    by_cases h : p ∣ a*b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left p ih
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul (by omega) ih

private lemma totient_ratio (a b : ℕ) (h : a ∣ b) :
    a*b.totient ≤ b*a.totient := by
  obtain ⟨k,hk⟩ := h
  rw [hk,mul_assoc a k a.totient,mul_comm a k]
  exact Nat.mul_le_mul_left a (totient_mul_upper k a)

private lemma class_even (l e q : ℕ) (hl2 : 2 ∣ l)
    (hq : q.Prime) (hodd : Odd q) (hq' : q ∣ l) (hφ : e*l < 2*(e+1)*l.totient) :
    e+1<q := by
  have h2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by have := Nat.odd_iff.mp hodd; omega)
  have h := totient_ratio (2*q) l (h2.mul_dvd_of_dvd_of_dvd hl2 hq')
  rw [Nat.totient_mul h2,Nat.totient_prime hq,Nat.totient_prime Nat.prime_two] at h
  by_contra! hh
  have hs : (e+1)*(q-1) ≤ q*e := by
    have hp := hq.two_le
    linarith only [congrArg (fun x => (e+1)*x) (Nat.sub_add_cancel (by omega : 1 ≤ q)),hh]
  linarith only [Nat.mul_le_mul_left (e+1) h,Nat.mul_le_mul_left l hs,
    Nat.mul_lt_mul_of_pos_left hφ hq.pos]

private lemma class_two_ten (l e : ℕ) (he : 0<e)
    (hφ : e*l < 2*(e+1)*l.totient) : ¬210 ∣ l := by
  intro h
  have h1 := totient_ratio 210 l h
  rw [show Nat.totient 210=48 by decide +kernel] at h1
  have he' : 2*(e+1) ≤ 4*e := by omega
  have hc : 4*l.totient ≤ l := by omega
  linarith only [Nat.mul_le_mul_right l.totient he',Nat.mul_le_mul_left e hc,hφ]

private lemma order_cases (l e d : ℕ) (he : 0<e) (hl : 7 ≤ l)
    (hdv : d ∣ l) (hφ : e*l < 2*(e+1)*d.totient) :
    l=d ∨ (Odd d ∧ l=2*d) ∨ (Odd d ∧ e=1 ∧ l=3*d) := by
  have h0 := Nat.totient_le d
  obtain ⟨k,hk⟩ := hdv
  have hk1 : 0<k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at hk
    omega
  by_cases h : k=1
  · left;rw [hk,h,mul_one]
  have hk2 : 2 ≤ k := by omega
  have hod : Odd d := by
    rcases Nat.even_or_odd d with hh|hh
    · have hu := totient_ratio 2 d (even_iff_two_dvd.mp hh)
      rw [show Nat.totient 2=1 by decide +kernel,mul_one] at hu
      have h₂ : 2*(e+1)*d.totient ≤ e*l := calc
        _ = (e+1)*(2*d.totient) := by ring
        _ ≤ (e*2)*d := Nat.mul_le_mul (by omega) hu
        _ ≤ e*l := by rw [hk];linarith only [Nat.mul_le_mul_left (e*d) hk2]
      exact ((not_lt_of_ge h₂) hφ).elim
    exact hh
  by_cases h2 : k=2
  · right;left;exact ⟨hod,by rw [hk,h2,mul_comm]⟩
  have hk3 : 3 ≤ k := by omega
  have h' : e*k < 2*(e+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [hk] at hφ
    linarith only [hφ,Nat.mul_le_mul_left (2*(e+1)) h0]
  have he1 : e=1 := by nlinarith
  rw [he1,one_mul] at h'
  right;right
  exact ⟨hod,he1,by rw [hk,show k=3 by omega,mul_comm]⟩

private lemma base_cmp (l p a r : ℕ) (hp : l+1 ≤ p) (ha : p ≤ a)
    (hrow : 7*(r+1) ≤ 4*l^2*(a+1)^2) :
    3*(r+1)^2 < (p*a)^4 := by
  have h : l*(a+1) ≤ p*a := by nlinarith
  have hh : 7*(r+1) ≤ 4*(p*a)^2 :=
    hrow.trans (by linarith only [Nat.pow_le_pow_left h 2])
  linarith only [Nat.pow_le_pow_left hh 2,show 0<(r+1)^2 by positivity]

private lemma totient_height (l p a e r d : ℕ)
    (ha : a=p^e) (hr : 0<r) (hp : p.Prime) (hd : 3 ≤ d)
    (hpow : p^(e*l) ∣ cf r d) (hcmp : 3*(r+1)^2 < (p*a)^4) :
    e*l < 2*(e+1)*d.totient := by
  have hφ : 0<d.totient := Nat.totient_pos.mpr (by omega)
  have h0 := Nat.pow_le_pow_left (Nat.le_of_dvd (cf_bounds r d hr).1 hpow) 2
  have h₁ := (h0.trans (cf_sqrt_three r d hr hd)).trans_lt (Nat.pow_lt_pow_left hcmp hφ.ne')
  rw [ha,←pow_succ' p e,←pow_mul,←pow_mul,←pow_mul] at h₁
  by_contra! h
  apply not_lt_of_ge _ h₁
  exact Nat.pow_le_pow_right hp.pos (by linarith only [h])

theorem prime_power_exclusion (l p a e r : ℕ) (hl : 7 ≤ l) (ha : a=p^e)
    (hp : p.Prime) (he : 0<e) (hr : 0<r) (hdiv : l ∣ p-1)
    (hrow : 7*(r+1) ≤ 4*l^2*(a+1)^2)
    (hno : ¬p ∣ 2*r+1) (hpow : p^(e*l) ∣ (r+1)^l-r^l) :
    3 ≤ ord r p ∧ ord r p ∣ l ∧
    e*l < 2*(e+1)*(ord r p).totient ∧ e*l < 2*(e+1)*l.totient ∧
    (l=ord r p ∨ (Odd (ord r p) ∧ l=2*ord r p) ∨ (Odd (ord r p) ∧ e=1 ∧ l=3*ord r p)) ∧
    ¬210 ∣ l ∧ (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → e+1<q) := by
  have hlp := Nat.le_of_dvd (by have := hp.two_le;omega : 0<p-1) hdiv
  have hpn : ¬p ∣ l := fun h => by have := Nat.le_of_dvd (by omega : 0<l) h; omega
  have hpa : p ≤ a := by rw [ha]; exact Nat.le_self_pow he.ne' p
  obtain ⟨hdv,h2,hd⟩ := cyclo_local r l p (e*l) hr (by omega) hp (by positivity) hpn hpow
  have h3 := strong_order r p (e*l) hr h2 (by positivity) hd hno
  have h₁ := totient_height l p a e r _ ha hr hp h3 hd (base_cmp l p a r (by omega) hpa hrow)
  have h₂ := h₁.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.totient_pos.mpr (by omega : 0<l)) (Nat.totient_dvd_of_dvd hdv)))
  exact ⟨h3,hdv,h₁,h₂,order_cases l e _ he hl hdv h₁,class_two_ten l e he h₂,
    fun h q hq hq' hq'' => class_even l e q h hq hq' hq'' h₂⟩

noncomputable def degrees (a r : ℕ) :=
  (a.primeFactors.image (ord r)).sum Nat.totient

private lemma val_short (l p : ℕ) (hl : 0<l) (hp : p.Prime) :
    padicValNat p l < l := by
  by_contra! h
  have h₀ := Nat.pow_le_pow_left hp.two_le l
  have h₁ := Nat.pow_le_pow_right hp.pos h
  exact (not_le_of_gt (Nat.lt_two_pow_self : l<2^l))
    ((h₀.trans h₁).trans (Nat.le_of_dvd hl pow_padicValNat_dvd))

theorem weight_order (l p e r : ℕ) (hl : 0<l) (hr : 0<r) (hp : p.Prime) (he : 0<e)
    (hval : let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    2 ≤ ord r p ∧ ord r p ∣ Nat.gcd l (p-1) ∧
    p^(e*l-padicValNat p l) ∣ cf r (ord r p) := by
  obtain ⟨h2,hpow⟩ := hval
  have hv := val_short l p hl hp
  have hk : 0<e*l-padicValNat p l := Nat.sub_pos_of_lt (hv.trans_le (by nlinarith))
  have hp' : ¬p ∣ Nat.gcd l (p-1) := by
    intro h
    have h₀ := hp.two_le
    have := Nat.le_of_dvd (by omega : 0<p-1) (h.trans (Nat.gcd_dvd_right _ _))
    omega
  obtain ⟨hdv,h2',hc⟩ := cyclo_local r _ p _ hr (by omega) hp hk hp' hpow
  exact ⟨h2',hdv,hc⟩

theorem distinct_weight_bound (a l r : ℕ) (ha : 0<a) (ho : Odd a) (hl : 0<l) (hr : 0<r)
    (hval : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    a^l ≤ Nat.gcd l (a^l)*(2*r+1)^degrees a r := by
  let D := a.primeFactors.image (ord r)
  let B := ∏ d ∈ D, cf r d
  have hB : 0<B := Finset.prod_pos (fun i _ => (cf_bounds r i hr).1)
  have hdv : a^l ∣ l*B := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    by_cases h0 : k=0
    · simp [h0]
    let _ : Fact p.Prime := ⟨hp⟩
    have hpa := hp.dvd_of_dvd_pow ((dvd_pow_self _ h0).trans hk)
    let e := padicValNat p a
    have he : 0<e := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ha.ne').mp
      (by simpa only [pow_one] using hpa)
    have hke : k ≤ e*l := by
      have h := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (pow_ne_zero _ ha.ne')).mp hk
      rwa [padicValNat.pow,mul_comm] at h
    have hv := hval p e hp (ho.of_dvd_nat hpa) he pow_padicValNat_dvd
    have hlocal := (weight_order l p e r hl hr hp he hv).2.2
    have hmem : ord r p ∈ D := Finset.mem_image_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩)
    have hprod : p^(e*l-padicValNat p l) ∣ B :=
      hlocal.trans (Finset.dvd_prod_of_mem _ hmem)
    have hlt : k ≤ padicValNat p l+(e*l-padicValNat p l) := by omega
    apply dvd_trans (Nat.pow_dvd_pow p hlt)
    rw [pow_add]
    exact mul_dvd_mul pow_padicValNat_dvd hprod
  have hdiv : a^l ∣ Nat.gcd l (a^l)*B := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd hdv (dvd_mul_right _ _)
  have hg : 0<Nat.gcd l (a^l) := Nat.gcd_pos_of_pos_left _ hl
  apply (Nat.le_of_dvd (mul_pos hg hB) hdiv).trans
  apply Nat.mul_le_mul_left
  unfold degrees B D
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => (cf_bounds r i hr).2)

theorem degree_cap (a l r : ℕ) (ho : Odd a) (hl : 0<l) (hr : 0<r)
    (hval : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    degrees a r ≤ a.primeFactors.card*l.totient := by
  let D := a.primeFactors.image (ord r)
  have h (d : ℕ) (hd : d ∈ D) : d.totient ≤ l.totient := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hpp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    have hh := hval p 1 hpp (ho.of_dvd_nat hpa) (by decide) (by simpa only [pow_one] using hpa)
    have hdv := (weight_order l p 1 r hl hr hpp (by decide) hh).2.1
    exact Nat.le_of_dvd (Nat.totient_pos.mpr hl)
      (Nat.totient_dvd_of_dvd (hdv.trans (Nat.gcd_dvd_left _ _)))
  calc
    _ ≤ ∑ _ ∈ D, l.totient := Finset.sum_le_sum h
    _ = D.card*l.totient := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ Finset.card_image_le

private lemma propagate (A B k n : ℕ) (hA : 0<A) (hAB : A ≤ B)
    (hbase : 4*k*A^k < B^k) (hstep : (k+1)*A ≤ k*B) (hn : k ≤ n) :
    4*n*A^n < B^n := by
  induction n,hn using Nat.le_induction with
  | base => exact hbase
  | succ n nh ih =>
    have h : (n+1)*A ≤ n*B := by nlinarith
    rw [pow_succ A,pow_succ B]
    linarith only [Nat.mul_le_mul_right (A^n) h,
      Nat.mul_lt_mul_of_pos_right ih (show 0<B by omega)]

private lemma scaled (A B X a n : ℕ) (ha : 0<a)
    (h : B*X ≤ A*a^4) (hk : 4*n*A^n < B^n) : 4*n*X^n < a^(4*n) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=B^n)
  have h₁ := Nat.pow_le_pow_left h n
  rw [mul_pow,mul_pow,←pow_mul a] at h₁
  linarith only [Nat.mul_le_mul_left (4*n) h₁,
    Nat.mul_lt_mul_of_pos_right hk (show 0 < a^(4*n) by positivity)]

private lemma equality_gap (a n r : ℕ) (ha : 37 ≤ a) (hn : 2 ≤ n)
    (hl : 4*n < 4*(Nat.sqrt a+1)) (hs : 7*(r+1) ≤ 4*(4*n)^2*(a+1)^2) :
    4*n*(2*r+1)^n < a^(4*n) := by
  by_cases h : 6 ≤ n
  · have hratio : 3*(4*n)*(a+1) ≤ 2*a^2 := by
      have h' : 6*n+1 ≤ a := by
        by_cases h6 : n=6
        · omega
        nlinarith [Nat.sqrt_le a,show 7 ≤ n by omega,
          Nat.pow_le_pow_left (show n ≤ Nat.sqrt a by omega) 2]
      nlinarith [Nat.mul_le_mul_right (a+1) h']
    have hb := propagate 32 63 6 n (by decide) (by decide) (by decide) (by decide) h
    apply scaled 32 63 _ _ _ (by omega) _ hb
    linarith only [Nat.pow_le_pow_left hratio 2,hs]
  have hratio : 9*(4*n)*(a+1) ≤ 5*a^2 := by
    have h' : 36*n+5 ≤ 5*a := by omega
    nlinarith [Nat.mul_le_mul_right (a+1) h']
  have hb := propagate 200 567 2 n (by decide) (by decide) (by decide) (by decide) hn
  apply scaled 200 567 _ _ _ (by omega) _ hb
  linarith only [Nat.pow_le_pow_left hratio 2,hs]

private lemma ordinary_gap (a n l r : ℕ) (ha : 37 ≤ a) (hl : 7 ≤ l) (hla : l ≤ a-1)
    (hl' : l < 4*(Nat.sqrt a+1)) (hs : 7*(r+1) ≤ 4*l^2*(a+1)^2)
    (hdiv : a^l ≤ Nat.gcd l (a^l)*(2*r+1)^n) : l<4*n := by
  have hgl : Nat.gcd l (a^l) ≤ l := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hh := hdiv.trans (Nat.mul_le_mul_right _ hgl)
  by_contra! h
  rcases eq_or_lt_of_le h with he|he
  · subst l
    exact (not_lt_of_ge hh) (equality_gap a n r ha (by omega) hl' hs)
  have h0 : 5*(Nat.sqrt a+1) ≤ a-1 := by
    by_cases h6 : Nat.sqrt a ≤ 6
    · omega
    nlinarith [Nat.sqrt_le a,Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have hratio : 5*l*(a+1) ≤ 4*a^2 := by
    nlinarith [show 5*l+4 ≤ 4*a by omega]
  have hrow : 2*r+1 ≤ a^4 := by
    linarith only [Nat.pow_le_pow_left hratio 2,hs,Nat.zero_le (a^4)]
  have hu : l*(2*r+1)^n < a^l := by
    calc
      _ ≤ l*(a^4)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrow n)
      _ < a*(a^4)^n := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = a^(4*n+1) := by rw [←pow_mul,←pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) he
  exact (not_lt_of_ge hh) hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma center_test :
    ∀ n : Fin 400, 7 ≤ n.val → ∀ k : Fin 42, 0<k.val →
      let l := n.val
      let a := 2*l*k.val-1
      37 ≤ a → l^2 ≤ 24*(a+1) → a^4 < 2000000*l^2*(a+1) →
      (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l → a=1295 ∧ (l=72 ∨ l=108) := by
  decide +kernel

private lemma center_finite (a l : ℕ) (ha : 37 ≤ a) (hl : 7 ≤ l)
    (hlb : l<4*(Nat.sqrt a+1)) (hd : 2*l ∣ a+1)
    (hs : a^4 < 2000000*l^2*(a+1))
    (hdiv : (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l) :
    a=1295 ∧ (l=72 ∨ l=108) := by
  have hl2 : l^2 ≤ 24*(a+1) := by
    have hb : 2*(Nat.sqrt a+1)^2 ≤ 3*(a+1) := by
      nlinarith [Nat.sqrt_le a,sq_nonneg ((Nat.sqrt a : ℤ)-2)]
    linarith only [hb,Nat.pow_le_pow_left hlb.le 2]
  have h4 : (a+1)^4 ≤ 2*a^4 := by
    linarith only [Nat.pow_le_pow_left (show 8*(a+1) ≤ 9*a by omega) 4,Nat.zero_le (a^4)]
  have h3 : (a+1)^3 < 4000000*l^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a+1)
    linarith only [h4,hs]
  have h2 : (a+1)^2 < 96000000 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a+1)
    linarith only [h3,hl2]
  have ha' : a+1 < 10000 := by
    by_contra! h
    exact not_lt_of_ge (Nat.pow_le_pow_left h 2) (h2.trans_le (by decide))
  have hl' : l<400 := by
    by_contra! h
    have hh : 100 ≤ Nat.sqrt a := by omega
    nlinarith [Nat.sqrt_le a]
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0<w := by by_contra! h;rw [show w=0 by omega,mul_zero] at hw;omega
  have hw1 : w<42 := by
    by_contra! h
    have he : 500000 ≤ l*w^3 :=
      (by decide : 500000 ≤ 7*42^3).trans (Nat.mul_le_mul hl (Nat.pow_le_pow_left h 3))
    rw [hw] at h3
    linarith only [h3,Nat.mul_le_mul_left (8*l^2) he]
  have h := center_test ⟨l,hl'⟩ hl ⟨w,hw1⟩ hw0
  dsimp only at h
  rw [←hw,Nat.add_sub_cancel] at h
  exact h ha hl2 hs hdiv

private lemma center_range (a l r : ℕ) (ha : 37 ≤ a) (hl : 7 ≤ l) (hr : 0<r)
    (hlb : l<4*(Nat.sqrt a+1)) (hd : 2*l ∣ a+1)
    (hs : r+1<1000000*l^2*(a+1))
    (hdiv : (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l)
    (hval : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) :
    2*r+1 < a^4 := by
  by_cases h : 2000000*l^2*(a+1) ≤ a^4
  · linarith only [hs,h]
  obtain ⟨h1295,hcase⟩ := center_finite a l ha hl hlb hd (by omega) hdiv
  subst a
  have h5 : Nat.Prime 5 := by decide
  have hv := hval 5 1 h5 (by decide) (by decide) (by decide)
  obtain ⟨_,hdv,hpow⟩ := weight_order l 5 1 r (by omega) hr h5 (by decide) hv
  have hd4 := Nat.totient_dvd_of_dvd (hdv.trans (Nat.gcd_dvd_right _ _))
  have hφ : (ord r 5).totient ≤ 2 := by
    rw [show Nat.totient (5-1)=2 by decide +kernel] at hd4
    exact Nat.le_of_dvd (by decide) hd4
  have h₀ : padicValNat 5 l=0 := by
    by_contra! h
    have : 5 ∣ l := (dvd_pow_self 5 h).trans pow_padicValNat_dvd
    omega
  rw [one_mul,h₀,Nat.sub_zero] at hpow
  obtain ⟨hic,hic'⟩ := cf_bounds r (ord r 5) hr
  have hc : 5^72 ≤ (2*1000000*108^2*1296)^2 := calc
    _ ≤ 5^l := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ cf r (ord r 5) := Nat.le_of_dvd hic hpow
    _ ≤ (2*r+1)^(ord r 5).totient := hic'
    _ ≤ (2*r+1)^2 := Nat.pow_le_pow_right (by omega) hφ
    _ ≤ _ := Nat.pow_le_pow_left (by rcases hcase with hh|hh <;> rw [hh] at hs <;> omega) _
  exact ((by decide : ¬5^72 ≤ (2*1000000*108^2*1296)^2) hc).elim

private lemma center_gap (a l n r : ℕ) (ha : 37 ≤ a) (hl : 7 ≤ l) (hd : 2*l ∣ a+1)
    (hs : 2*r+1 < a^4)
    (hdiv : a^l ≤ Nat.gcd l (a^l)*(2*r+1)^n) : l<4*n := by
  have hg : Nat.Coprime l a := by
    have hla : l ∣ a+1 := (dvd_mul_left l 2).trans hd
    have h1 : Nat.gcd l a ∣ 1 := (Nat.dvd_add_right (Nat.gcd_dvd_right l a)).mp
      ((Nat.gcd_dvd_left l a).trans hla)
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one h1)
  rw [(hg.pow_right l).gcd_eq_one,one_mul] at hdiv
  by_contra! h
  by_cases h0 : n=0
  · rw [h0,pow_zero] at hdiv
    have h₀ := Nat.le_self_pow (by omega : l≠0) a
    omega
  have hu := Nat.pow_lt_pow_left hs h0
  rw [←pow_mul] at hu
  exact (not_lt_of_ge hdiv) (hu.trans_le (Nat.pow_le_pow_right (by omega) h))

private lemma prime_row (l a p e r : ℕ) (hl : 7 ≤ l) (ha : 37 ≤ a)
    (hp : p.Prime) (hpow : a=p^e) (hd : l ∣ p-1)
    (hrow : 7*(r+1) ≤ 4*l^2*(a+1)^2 ∨
      (2*l ∣ a+1 ∧ r+1 < 1000000*l^2*(a+1) ∧
        (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l)) :
    7*(r+1) ≤ 4*l^2*(a+1)^2 := by
  rcases hrow with h|⟨h,_,_⟩
  · exact h
  have hm : 1 ≡ p [MOD l] := (Nat.modEq_iff_dvd' hp.pos).mpr hd
  have hd' : l ∣ a-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ a)).mp
    (by simpa only [one_pow,hpow] using hm.pow e)
  have h₁ : l ∣ (a-1)+2 := by
    rw [show a-1+2=a+1 by omega]
    exact (dvd_mul_left _ _).trans h
  have := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right hd').mp h₁)
  omega

theorem cyclotomic_window (l a r : ℕ) (hl : 7 ≤ l) (ha : 37 ≤ a) (ho : Odd a) (hr : 0<r)
    (hla : l ≤ a-1) (hco : ¬a.Prime → l<4*(Nat.sqrt a+1))
    (hpp : ∀ p e : ℕ, p.Prime → 0 < e → a=p^e → l ∣ p-1)
    (hrow : 7*(r+1) ≤ 4*l^2*(a+1)^2 ∨
      (2*l ∣ a+1 ∧ r+1 < 1000000*l^2*(a+1) ∧
        (a:ℤ) ∣ ((l:ℤ)+1)^l-(1-l:ℤ)^l))
    (hval : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
      let d := Nat.gcd l (p-1)
      2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d)
    (hw : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ 2*r+1) :
    a^l ≤ Nat.gcd l (a^l)*(2*r+1)^degrees a r ∧
    l < 4*degrees a r ∧ degrees a r ≤ a.primeFactors.card*l.totient ∧
    (∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ a →
      let d := ord r p
      let k := e*l-padicValNat p l
      2 ≤ d ∧ d ∣ Nat.gcd l (p-1) ∧ p^k ∣ (r+1)^d-r^d ∧
      p^k ≤ (2*r+1)^d.totient ∧
      (¬ p ∣ 2*r+1 → 3 ≤ d ∧ (p^k)^2 ≤ (3*(r+1)^2)^d.totient)) ∧
    (∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
      let d := ord r p
      3 ≤ d ∧ d ∣ l ∧ e*l < 2*(e+1)*d.totient ∧ e*l < 2*(e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d) ∨ (Odd d ∧ e=1 ∧ l=3*d)) ∧
      ¬210 ∣ l ∧ (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → e+1<q)) := by
  have hmain := distinct_weight_bound a l r (by omega) ho (by omega) hr hval
  have hprime : (∀ p e : ℕ, p.Prime → 0 < e → a=p^e →
      let d := ord r p
      3 ≤ d ∧ d ∣ l ∧ e*l < 2*(e+1)*d.totient ∧ e*l < 2*(e+1)*l.totient ∧
      (l=d ∨ (Odd d ∧ l=2*d) ∨ (Odd d ∧ e=1 ∧ l=3*d)) ∧
      ¬210 ∣ l ∧ (2 ∣ l → ∀ q : ℕ, q.Prime → Odd q → q ∣ l → e+1<q)) := by
    intro p e hp he hpow
    have hd := hpp p e hp he hpow
    have hr' := prime_row l a p e r hl ha hp hpow hd hrow
    obtain ⟨q,hq,hqa,hno⟩ := hw
    rw [hpow] at hqa
    have hqp := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqa)).resolve_left hq.ne_one
    subst q
    have hpa : p ∣ a := by rw [hpow];exact dvd_pow_self p he.ne'
    have h₀ : padicValNat p l=0 := by
      by_contra! h
      have h₁ : p ∣ l := (dvd_pow_self p h).trans pow_padicValNat_dvd
      have hp2 := hp.two_le
      have := Nat.le_of_dvd (by omega : 0<p-1) (h₁.trans hd)
      omega
    have h := (hval p e hp (ho.of_dvd_nat hpa) he (dvd_of_eq hpow.symm)).2
    rw [Nat.gcd_eq_left hd,h₀,Nat.sub_zero] at h
    exact prime_power_exclusion l p a e r hl hpow hp he hr hd hr' hno h
  refine ⟨hmain,?_,degree_cap a l r ho (by omega) hr hval,?_,hprime⟩
  · by_cases hp : a.Prime
    · have h := (hprime a 1 hp (by decide) (pow_one _).symm).2.2.1
      have hs : a.primeFactors={a} := by
        simpa only [pow_one] using (Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) hp)
      simp only [degrees,hs,Finset.image_singleton,Finset.sum_singleton]
      omega
    rcases hrow with h|⟨hd,hs,hv⟩
    · exact ordinary_gap a _ l r ha hl hla (hco hp) h hmain
    exact center_gap a l _ r ha hl hd (center_range a l r ha hl hr (hco hp) hd hs hv hval) hmain
  · intro p e hp he hpa
    have hdp := (dvd_pow_self _ he.ne').trans hpa
    have hv := hval p e hp (ho.of_dvd_nat hdp) he hpa
    obtain ⟨h2,hdv,hd⟩ := weight_order l p e r (by omega) hr hp he hv
    obtain ⟨hpos,hsize⟩ := cf_bounds r (ord r p) hr
    have hle := Nat.le_of_dvd hpos hd
    refine ⟨h2,hdv,hd.trans (cf_div r _ hr (by omega)),hle.trans hsize,?_⟩
    intro hno
    have hk : 0<e*l-padicValNat p l :=
      Nat.sub_pos_of_lt ((val_short l p (by omega) hp).trans_le (by nlinarith))
    have h3 := strong_order r p _ hr h2 hk hd hno
    exact ⟨h3,(Nat.pow_le_pow_left hle 2).trans (cf_sqrt_three r _ hr h3)⟩

end OrderRight

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := OrderRight.cyclotomic_window
