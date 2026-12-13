import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- The harmonic sieve adapts @JinhyeokYun's argument in PR #277677 to
independent interval and factor cutoffs. Here q is fixed, T tends to infinity,
and the interval may contain products exceeding T. -/
namespace Residue396
open Finset Filter
open scoped Classical Topology

private theorem totient_ratio {m d : ℕ} (hd : 0 < d) (dv : d ∣ m) :
    (m^2).totient ≤ (m^2/d).totient * d := by
  have dv2 : d ∣ m^2 := by rw [sq]; exact dvd_mul_of_dvd_left dv m
  have dd : d ∣ m^2/d := (Nat.dvd_div_iff_mul_dvd dv2).mpr (by
    rw [sq]
    exact Nat.mul_dvd_mul dv dv)
  have h := Nat.totient_gcd_mul_totient_mul (m^2/d) d
  rw [Nat.div_mul_cancel dv2, Nat.gcd_eq_right dd] at h
  apply le_of_mul_le_mul_left _ (Nat.totient_pos.mpr hd)
  rw [h, mul_comm d.totient, mul_right_comm]

private theorem harmonic_bound (k : ℕ) :
    (∑ i ∈ range k, (1 / (i+1) : ℝ)) * (k.factorial^2).totient ≤ (k.factorial^2:ℕ) := by
  let M := k.factorial^2
  have hm : 0 < M := pow_pos (Nat.factorial_pos k) _
  have baseDiv (i : ℕ) (hi : i ∈ range k) : i+1 ∣ k.factorial :=
    Nat.dvd_factorial (Nat.succ_pos _) (mem_range.mp hi)
  have hdiv (i : ℕ) (hi : i ∈ range k) : i+1 ∣ M := by
    unfold M
    rw [sq]
    exact dvd_mul_of_dvd_left (baseDiv i hi) _
  have total : ∑ d ∈ M.divisors, (M/d).totient = M := by
    rw [Nat.sum_div_divisors M Nat.totient, Nat.sum_totient]
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ range k, ((M/(i+1)).totient : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < (i:ℝ)+1), mul_comm]
      exact_mod_cast totient_ratio (Nat.succ_pos i) (baseDiv i hi)
    _ = ∑ d ∈ (range k).image Nat.succ, ((M/d).totient : ℝ) := by
      rw [sum_image (by exact Set.injOn_of_injective Nat.succ_injective)]
    _ ≤ ∑ d ∈ M.divisors, ((M/d).totient : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        exact Nat.mem_divisors.mpr ⟨hdiv i hi,hm.ne'⟩
      · intro d _ _
        positivity
    _ = _ := by exact_mod_cast total

private theorem rough_bound (k u N T : ℕ) (big : k.factorial^2 ≤ N) (large : k^u ≤ T) :
    (∑ i ∈ range k, (1 / (i+1) : ℝ)) * (((Icc 1 N).filter fun n =>
      ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card : ℝ) ≤ 2*N := by
  let M := k.factorial^2
  let S := (Icc 1 N).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → T < p^u
  have hm : 0 < M := pow_pos (Nat.factorial_pos k) _
  have sub : S ⊆ (Ico 1 (1+N)).filter (fun x => M.Coprime x) := by
    intro n hn
    obtain ⟨h,cond⟩ := mem_filter.mp hn
    have lo := mem_Icc.mp h
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo.1, by omega⟩, ?_⟩
    by_contra bad
    obtain ⟨p,hp,d1,d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have pl : p ≤ k := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow d1)
    exact (cond p hp d2).not_ge ((Nat.pow_le_pow_left pl u).trans large)
  have hcard := (card_le_card sub).trans (Nat.Ico_filter_coprime_le 1 N hm.ne')
  have cast : (S.card:ℝ) ≤ (M.totient:ℝ)*(((N/M:ℕ):ℝ)+1) := by exact_mod_cast hcard
  let H : ℝ := ∑ i ∈ range k, (1 / (i+1) : ℝ)
  have hH : 0 ≤ H := by unfold H; positivity
  calc
    H * S.card ≤ H * ((M.totient:ℝ)*(((N/M:ℕ):ℝ)+1)) := mul_le_mul_of_nonneg_left cast hH
    _ = H*M.totient*(((N/M:ℕ):ℝ)+1) := (mul_assoc ..).symm
    _ ≤ (M:ℝ)*(((N/M:ℕ):ℝ)+1) :=
      mul_le_mul_of_nonneg_right (harmonic_bound k) (by positivity)
    _ ≤ 2*N := by
      have dx : (M:ℝ)*((N/M:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N M
      have bx : (M:ℝ) ≤ N := by exact_mod_cast big
      linarith

theorem rare (u q : ℕ) (hq : 0 < q) :
    Tendsto (fun T : ℕ => (((Icc 1 (q*T)).filter fun n =>
      ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card : ℝ) / T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (2*(q:ℝ)/ε))).exists
  filter_upwards [eventually_ge_atTop (k.factorial^2),eventually_ge_atTop (k^u)] with T h1 h2
  have ht : 0 < (T:ℝ) := by exact_mod_cast (pow_pos (Nat.factorial_pos k) 2).trans_le h1
  have cmp := rough_bound k u (q*T) T (h1.trans (Nat.le_mul_of_pos_left T hq)) h2
  rw [Nat.cast_mul, ← mul_assoc] at cmp
  let H : ℝ := ∑ i ∈ range k, (1 / (i+1) : ℝ)
  have hh : 2*q < H*ε := (div_lt_iff₀ hε).mp hk
  have hp : 0 < H := (div_pos (by positivity) hε).trans hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity), div_lt_iff₀ ht]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← mul_assoc]
  exact cmp.trans_lt (mul_lt_mul_of_pos_right hh ht)

end Residue396

/- Complete systems of prime-divisibility congruences at many sites. -/

namespace Residue396
open Finset Filter
open scoped Classical Topology

def Q (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def Hit (B S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ S, ∃ b ∈ B, p ∣ n + 1 + b

noncomputable def roots (B S : Finset ℕ) : Finset ℕ :=
  (range (Q S)).filter (Hit B S)

theorem period (B S : Finset ℕ) (n : ℕ) : Hit B S (n + Q S) ↔ Hit B S n := by
  refine forall_congr' fun p => forall_congr' fun hp => exists_congr fun b => and_congr_right fun _ => ?_
  have dp : p ∣ Q S := dvd_prod_of_mem (fun t => t) hp
  rw [show n + Q S + 1 + b = n + 1 + b + Q S by omega]
  exact Nat.dvd_add_left dp

theorem cardinal {B S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hb : ∀ p ∈ S, ∀ b ∈ B, b < p) : (roots B S).card = B.card ^ S.card := by
  let R (f : S → B) (r : roots B S) : Prop := ∀ p : S, p.val ∣ r.val + 1 + (f p).val
  have existsR (f : S → B) : ∃ r, R f r := by
    let a := fun p : ℕ => if h : p ∈ S then p - (1 + (f ⟨p,h⟩).val) else 0
    have hn : ∀ p ∈ S, (fun t : ℕ => t) p ≠ 0 := fun p h => (hp p h).ne_zero
    have pp : Set.Pairwise (↑S : Set ℕ) (fun p q => Nat.Coprime p q) :=
      fun p h q k ne => (Nat.coprime_primes (hp p h) (hp q k)).mpr ne
    let r := Nat.chineseRemainderOfFinset a (fun t => t) S hn pp
    have rlt : r.val < Q S := Nat.chineseRemainderOfFinset_lt_prod _ _ hn pp
    have rd (p : S) : p.val ∣ r.val + 1 + (f p).val := by
      obtain ⟨p,h⟩ := p
      have hl := hb p h _ (f ⟨p,h⟩).property
      have e : a p + 1 + (f ⟨p,h⟩).val = p := by
        simp only [a,dif_pos h]
        omega
      have m := ((r.property p h).add_right 1).add_right (f ⟨p,h⟩).val
      rw [e] at m
      exact Nat.modEq_zero_iff_dvd.mp (m.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have rh : Hit B S r.val := fun p h => ⟨_,(f ⟨p,h⟩).property,rd ⟨p,h⟩⟩
    exact ⟨⟨r.val, mem_filter.mpr ⟨mem_range.mpr rlt,rh⟩⟩,rd⟩
  have uniq {f : S → B} {r s : roots B S} (hr : R f r) (hs : R f s) : r = s := by
    have h (p : S) : r.val ≡ s.val [MOD p.val] := by
      have he := (Nat.modEq_zero_iff_dvd.mpr (hr p)).trans (Nat.modEq_zero_iff_dvd.mpr (hs p)).symm
      exact (he.add_right_cancel' _).add_right_cancel' _
    have ht (r : roots B S) : r.val < Q S := mem_range.mp (mem_filter.mp r.property).1
    have eq : r.val ≡ s.val [MOD Q S] := by
      rcases le_total r.val s.val with hr | hr
      · apply (Nat.modEq_iff_dvd' hr).mpr
        exact prod_primes_dvd _ (fun p m => (hp p m).prime)
          fun p m => (Nat.modEq_iff_dvd' hr).mp (h ⟨p,m⟩)
      · apply Nat.ModEq.symm
        apply (Nat.modEq_iff_dvd' hr).mpr
        exact prod_primes_dvd _ (fun p m => (hp p m).prime)
          fun p m => (Nat.modEq_iff_dvd' hr).mp (h ⟨p,m⟩).symm
    exact Subtype.ext (eq.eq_of_lt_of_lt (ht _) (ht _))
  choose g hg using existsR
  have inj : Function.Injective g := by
    intro f f' he
    funext p
    have hr := hg f p
    rw [he] at hr
    have hm := (Nat.modEq_zero_iff_dvd.mpr hr).trans (Nat.modEq_zero_iff_dvd.mpr (hg f' p)).symm
    exact Subtype.ext ((hm.add_left_cancel' _).eq_of_lt_of_lt
      (hb _ p.property _ (f p).property) (hb _ p.property _ (f' p).property))
  have surj : Function.Surjective g := by
    intro r
    have ha : ∀ p : S, ∃ b : B, p.val ∣ r.val + 1 + b.val := by
      intro p
      obtain ⟨b,h,d⟩ := (mem_filter.mp r.property).2 p.val p.property
      exact ⟨⟨b,h⟩,d⟩
    choose f hf using ha
    exact ⟨f,uniq (hg f) hf⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)).symm

end Residue396


namespace Residue396

open Finset

theorem periodic_estimate (A : ℕ → Prop) [DecidablePred A] (d X : ℕ)
    (hd : 0 < d) (hA : ∀ n, A (n+d) ↔ A n) :
    |(((range X).filter A).card : ℝ) -
     X * (((range d).filter A).card : ℝ)/d| ≤ ((range d).filter A).card := by
  let f (n : ℕ) : ℝ := if A n then 1 else 0
  let g (k : ℕ) := ∑ n ∈ range k, f n
  have form (k : ℕ) : g k = (((range k).filter A).card : ℝ) := by
    unfold g f
    rw [← sum_filter]
    simp
  have mono : Monotone g := by
    intro a b hab
    rw [form, form]
    exact_mod_cast card_le_card (filter_subset_filter A (range_mono hab))
  have it (n j : ℕ) : f (d*j + n) = f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, show d*j+d+n=d*j+n+d by omega]
      simpa only [f,hA] using ih
  have full (j : ℕ) : g (d*j) = j*g d := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      rw [Nat.mul_succ]
      change (∑ n ∈ range (d*j+d), f n) = _
      rw [sum_range_add]
      simp_rw [it]
      change g (d*j) + g d = _
      rw [ih,Nat.cast_succ]
      ring
  have lower := mono (Nat.mul_div_le X d)
  have h : X ≤ d*(X/d+1) := by
    have hl := Nat.mod_lt X hd
    have hm := Nat.mod_add_div X d
    rw [Nat.mul_succ]
    omega
  have upper := mono h
  rw [full] at lower upper
  rw [Nat.cast_add, Nat.cast_one] at upper
  have lb : (d:ℝ)*((X/d:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X d
  have ub : (X:ℝ) ≤ d*(((X/d:ℕ):ℝ)+1) := by exact_mod_cast h
  have gg : 0 ≤ g d := by rw [form]; positivity
  rw [← form, ← form, abs_le]
  have dr : 0 < (d:ℝ) := by positivity
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ub gg,mul_le_mul_of_nonneg_left lower dr.le]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right lb gg,mul_le_mul_of_nonneg_left upper dr.le]

end Residue396

namespace Residue396
open Finset Filter
open scoped Classical Topology

def primes (u T X : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (range (X + B.sup id + 1)).filter (fun p => p.Prime ∧ T < p^u)

def Clean (u T : ℕ) (B : Finset ℕ) (n : ℕ) : Prop :=
  ∀ b ∈ B, ∀ p : ℕ, p.Prime → p ∣ n + 1 + b → p^u ≤ T

theorem expand (u T X : ℕ) (B : Finset ℕ) :
    (∑ n ∈ range X, if Clean u T B n then (1:ℝ) else 0) =
    ∑ S ∈ (primes u T X B).powerset,
      (-1:ℝ)^S.card * (((range X).filter (Hit B S)).card : ℝ) := by
  let P := primes u T X B
  let g (n p : ℕ) := if ∃ b ∈ B, p ∣ n+1+b then (-1:ℝ) else 0
  have inner (n : ℕ) (hn : n ∈ range X) :
      (if Clean u T B n then (1:ℝ) else 0) = ∏ p ∈ P, (1+g n p) := by
    split
    · rename_i h
      symm
      apply prod_eq_one
      intro p hp
      obtain ⟨_,pr,gt⟩ := mem_filter.mp hp
      have hz : ¬ ∃ b ∈ B, p ∣ n+1+b := by
        rintro ⟨b,hb,dv⟩
        exact gt.not_ge (h b hb p pr dv)
      simp [g,hz]
    · rename_i h
      unfold Clean at h
      push Not at h
      obtain ⟨b,hb,p,pr,dv,gt⟩ := h
      have hle := Nat.le_of_dvd (show 0 < n+1+b by omega) dv
      have bl : b ≤ B.sup id := le_sup (f := id) hb
      have nt := mem_range.mp hn
      have pm : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),pr,gt⟩
      exact (prod_eq_zero pm (show 1+g n p = 0 by
        rw [show g n p = -1 from if_pos ⟨b,hb,dv⟩]
        norm_num)).symm
  have unit (n : ℕ) (S : Finset ℕ) :
      (∏ p ∈ S, g n p) = if Hit B S n then (-1:ℝ)^S.card else 0 := by
    split
    · rename_i h
      rw [← prod_const]
      exact prod_congr rfl fun p hp => if_pos (h p hp)
    · rename_i h
      have absent : ∃ p ∈ S, ¬ ∃ b ∈ B, p ∣ n+1+b := by
        by_contra! hx
        exact h hx
      obtain ⟨p,hp,none⟩ := absent
      exact prod_eq_zero hp (show g n p = 0 from if_neg none)
  rw [sum_congr rfl inner]
  simp_rw [prod_one_add, unit]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

/-- Every distinct short modulus is a distinct integer with no small prime
factor. This is the injection used for one site in PR #277677. -/
theorem inject_short {P : Finset ℕ} {u T X : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ T < p^u) :
    (P.powerset.filter (fun S => Q S ≤ X)).card ≤
      ((Icc 1 X).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card := by
  apply card_le_card_of_injOn Q
  · intro S hS
    obtain ⟨s,h⟩ := mem_filter.mp hS
    have pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (hP p (mem_powerset.mp s hp)).1
    have pos : 0 < Q S := prod_pos fun p hp => (pr p hp).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,h⟩,fun p hp hd => ?_⟩
    have hs := Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩
    rw [Q,Nat.primeFactors_prod pr] at hs
    exact (hP p (mem_powerset.mp s hs)).2
  · intro S hS R hR h
    have pf (Z : Finset ℕ) (hz : Z ∈ P.powerset.filter (fun Z => Q Z ≤ X)) :
        (Q Z).primeFactors = Z :=
      Nat.primeFactors_prod (fun p hp =>
        (hP p (mem_powerset.mp (mem_filter.mp hz).1 hp)).1)
    exact (pf S hS).symm.trans ((congrArg Nat.primeFactors h).trans (pf R hR))

theorem short_length {S : Finset ℕ} {u T q : ℕ}
    (ht : 1 < T) (hqt : q ≤ T) (hS : ∀ p ∈ S, T < p^u) (small : Q S ≤ q*T) :
    S.card ≤ 2*u := by
  apply (Nat.pow_le_pow_iff_right ht).mp
  calc
    T^S.card = ∏ _p ∈ S, T := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p^u := prod_le_prod' (fun p hp => (hS p hp).le)
    _ = (Q S)^u := by rw [Q,prod_pow]
    _ ≤ (T^2)^u := Nat.pow_le_pow_left (small.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hqt)) _
    _ = T^(2*u) := (pow_mul _ _ _).symm

noncomputable def model (X : ℕ) (B S : Finset ℕ) : ℝ :=
  if Q S ≤ X then (X:ℝ) * (B.card:ℝ)^S.card / Q S
  else (((range (Q S)).filter fun r => r < X ∧ ∀ p ∈ S, ∃ b ∈ B, p ∣ r + 1 + b).card : ℝ)

theorem cell {B S : Finset ℕ} {u T q : ℕ}
    (ht : 1 < T) (hqt : q ≤ T) (hb : (B.sup id)^u ≤ T)
    (hS : ∀ p ∈ S, p.Prime ∧ T < p^u) :
    |(((range (q*T)).filter (Hit B S)).card : ℝ) - model (q*T) B S| ≤
      if Q S ≤ q*T then ((B.card:ℝ)+1)^(2*u) else 0 := by
  unfold model
  split
  · rename_i small
    have hps : ∀ p ∈ S, Nat.Prime p := fun p hp => (hS p hp).1
    have sep (p : ℕ) (hp : p ∈ S) (b : ℕ) (h : b ∈ B) : b < p := by
      by_contra! le
      have bs : b ≤ B.sup id := le_sup (f := id) h
      exact (hS p hp).2.not_ge ((Nat.pow_le_pow_left (le.trans bs) u).trans hb)
    have pos : 0 < Q S := prod_pos fun p hp => (hps p hp).pos
    have e := periodic_estimate (Hit B S) (Q S) (q*T) pos (period B S)
    have card : ((range (Q S)).filter (Hit B S)).card = B.card^S.card :=
      cardinal hps sep
    rw [card,Nat.cast_pow] at e
    have l := short_length ht hqt (fun p hp => (hS p hp).2) small
    exact e.trans ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp) l))
  · rename_i big
    have equal : ((range (q*T)).filter (Hit B S)) =
        ((range (Q S)).filter fun r => r < q*T ∧ ∀ p ∈ S, ∃ b ∈ B, p ∣ r+1+b) := by
      ext r
      simp only [mem_filter,mem_range,Hit]
      exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩
    simp [equal]

theorem compare (u q T : ℕ) (B : Finset ℕ)
    (ht : 1 < T) (hqt : q ≤ T) (hb : (B.sup id)^u ≤ T) :
    |(∑ n ∈ range (q*T), if Clean u T B n then (1:ℝ) else 0) -
       ∑ S ∈ (primes u T (q*T) B).powerset, (-1:ℝ)^S.card * model (q*T) B S| ≤
       (((Icc 1 (q*T)).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → T < p^u).card : ℝ) *
          ((B.card:ℝ)+1)^(2*u) := by
  let P := primes u T (q*T) B
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ T < p^u := (mem_filter.mp hp).2
  rw [expand,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ S ∈ P.powerset, if Q S ≤ q*T then ((B.card:ℝ)+1)^(2*u) else 0 := by
      apply sum_le_sum
      intro S hS
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact cell ht hqt hb (fun p hp => hP p (mem_powerset.mp hS hp))
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast inject_short (X := q*T) hP

theorem conclusion (u q : ℕ) (hq : 0 < q) (B : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
    |(∑ n ∈ range (q*T), if Clean u T B n then (1:ℝ) else 0) -
       ∑ S ∈ (primes u T (q*T) B).powerset, (-1:ℝ)^S.card * model (q*T) B S| ≤ ε*T := by
  let C := ((B.card:ℝ)+1)^(2*u)
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop (1:ℕ), eventually_ge_atTop q,
    eventually_ge_atTop ((B.sup id)^u),
    (rare u q hq).eventually (gt_mem_nhds (show 0 < ε / C by positivity))]
    with T ht hqt hb hh
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  refine (compare u q T B ht hqt hb).trans ?_
  apply (le_div_iff₀ hc).mp
  rw [div_lt_iff₀ hp] at hh
  exact hh.le.trans_eq (by ring)

end Residue396

open Finset Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro u q hq B ε hε
  have h := Residue396.conclusion u q hq B ε hε
  filter_upwards [h] with T he
  dsimp only
  have same : (∑ n ∈ range (q*T), if Residue396.Clean u T B n then (1:ℝ) else 0) =
      (∑ n ∈ range (q*T), if ∀ b ∈ B, ∀ p : ℕ, p.Prime →
         p ∣ n + 1 + b → p^u ≤ T then (1:ℝ) else 0) := by
    exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [same] at he
  exact he
