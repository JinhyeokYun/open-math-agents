import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2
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

theorem rough_bound (k u N T : ℕ) (big : k.factorial^2 ≤ N) (large : k^u ≤ T) :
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

end Residue396

/- Complete systems of prime-divisibility congruences at many sites. -/

/- Reuse the CRT estimates of @JinhyeokYun in PR #278486. -/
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

end Residue396

namespace Excess396
open Finset Filter Residue396
open scoped Classical Topology

def P (u T X : ℕ) := (range (X+1)).filter fun p => Nat.Prime p ∧ T < p^u

def masks (P : Finset ℕ) (X : ℕ) := P.powerset.filter fun U => 2 ≤ U.card ∧ Q U ^ 2 ≤ X

def sites (A : Finset ℕ) (q s : ℕ) := A.image fun a => q*(s+1+a)-1

def Single (B U : Finset ℕ) (n : ℕ) := ∃ b ∈ B, ∀ p ∈ U, p ∣ n+1+b

def Wide (B U : Finset ℕ) (n : ℕ) := Hit B U n ∧ ¬Single B U n

noncomputable def mu (m : ℕ) (U : Finset ℕ) : ℝ :=
  ((m:ℝ)^U.card - m) / Q U

noncomputable def ind (H : ℕ → Prop) (n : ℕ) : ℝ := if H n then 1 else 0

noncomputable def w (L : Finset (Finset ℕ)) (B : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ U ∈ L, (-1:ℝ)^U.card * (ind (Wide B U) n - mu B.card U)

theorem Qpos {U : Finset ℕ} (pr : ∀ p ∈ U, p.Prime) : 0 < Q U :=
  prod_pos fun p hp => (pr p hp).pos

theorem wide_period (B U : Finset ℕ) (n : ℕ) :
    Wide B U (n+Q U) ↔ Wide B U n := by
  unfold Wide
  rw [period]
  refine and_congr_right fun _ => not_congr ?_
  unfold Single
  refine exists_congr fun b => and_congr_right fun _ => ?_
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have dp : p ∣ Q U := dvd_prod_of_mem (fun t => t) hp
  rw [show n+Q U+1+b=n+1+b+Q U by omega]
  exact Nat.dvd_add_left dp

theorem single_count {B U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p)
    (sep : ∀ p ∈ U, ∀ b ∈ B, b < p) (pos : U.Nonempty) :
    ((range (Q U)).filter (Single B U)).card = B.card := by
  have ub (b : ℕ) (hb : b ∈ B) : b < Q U := by
    obtain ⟨p,hp⟩ := pos
    exact (sep p hp b hb).trans_le (Nat.le_of_dvd (Qpos pr) (dvd_prod_of_mem (fun t => t) hp))
  symm
  apply card_bij' (fun b _ => Q U - 1 - b)
    (fun n _ => Q U - 1 - n)
  · intro b hb
    have lt := ub b hb
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),b,hb,?_⟩
    intro p hp
    rw [show Q U - 1 - b + 1 + b = Q U by omega]
    exact dvd_prod_of_mem (fun t => t) hp
  · intro n hn
    obtain ⟨lt,b,hb,h⟩ := mem_filter.mp hn
    have nlt := mem_range.mp lt
    have blt := ub b hb
    have hd : Q U ∣ n+1+b := prod_primes_dvd _ (fun p hp => (pr p hp).prime) h
    have le : Q U ≤ n+1+b := Nat.le_of_dvd (by omega) hd
    have he : n+1+b-Q U = 0 := by
      by_contra ne
      have k := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (Nat.dvd_sub hd (dvd_refl _))
      omega
    rwa [show Q U - 1 - n = b by omega]
  · intro b hb
    have := ub b hb
    omega
  · intro n hn
    have := mem_range.mp (mem_filter.mp hn).1
    omega

theorem wide_count {B U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p)
    (sep : ∀ p ∈ U, ∀ b ∈ B, b < p) (pos : U.Nonempty) :
    ((range (Q U)).filter (Wide B U)).card + B.card = B.card^U.card := by
  let H := (range (Q U)).filter (Hit B U)
  have eq : H.filter (Single B U) = (range (Q U)).filter (Single B U) := by
    ext n
    simp only [H,mem_filter]
    refine ⟨fun a => ⟨a.1.1,a.2⟩,?_⟩
    rintro ⟨a,b,hb,h⟩
    exact ⟨⟨a,fun p hp => ⟨b,hb,h p hp⟩⟩,b,hb,h⟩
  have he := card_filter_add_card_filter_not (s:=H) (Single B U)
  rw [eq,single_count pr sep pos,add_comm] at he
  have hn : H.filter (fun n => ¬Single B U n) = (range (Q U)).filter (Wide B U) := by
    ext n
    simp [H,Wide,and_assoc]
  rw [hn] at he
  exact he.trans (cardinal pr sep)

theorem wide_mass {B U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p)
    (sep : ∀ p ∈ U, ∀ b ∈ B, b < p) (pos : U.Nonempty) :
    mu B.card U = (((range (Q U)).filter (Wide B U)).card : ℝ) / Q U := by
  unfold mu
  congr 1
  exact (sub_eq_iff_eq_add.mpr (by exact_mod_cast (wide_count pr sep pos).symm))

theorem ind_count (H : ℕ → Prop) (X : ℕ) :
    (∑ n ∈ range X, ind H n) = (((range X).filter H).card : ℝ) := by
  simp only [ind,← sum_filter]
  simp

theorem sep_unique {b c p n : ℕ} (ub : b < p) (uc : c < p) (hb : p ∣ n+1+b)
    (hc : p ∣ n+1+c) : b = c :=
  (((Nat.modEq_zero_iff_dvd.mpr hb).trans
    (Nat.modEq_zero_iff_dvd.mpr hc).symm).add_left_cancel' _).eq_of_lt_of_lt ub uc

end Excess396

/- Complete counts of joint events of coprime integer periods. -/
namespace Excess396
open Finset

theorem at_residue {d : ℕ} {A : ℕ → Prop} (ha : ∀ n, A (n+d) ↔ A n)
    (x : ℕ) : A (x%d) ↔ A x := by
  have t (j : ℕ) : A (x%d + d*j) ↔ A (x%d) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha, ih]
  simpa only [Nat.mod_add_div] using (t (x/d)).symm

theorem complete (d e : ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (hd : 0 < d) (he : 0 < e) (co : d.Coprime e)
    (ha : ∀ n, A (n+d) ↔ A n) (hb : ∀ n, B (n+e) ↔ B n) :
    ((range (d*e)).filter (fun n => A n ∧ B n)).card =
      ((range d).filter A).card * ((range e).filter B).card := by
  rw [← card_product]
  refine card_bij (fun n _ => (n%d,n%e)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨_,a,b⟩ := mem_filter.mp hn
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),(at_residue ha _).mpr a⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he),(at_residue hb _).mpr b⟩⟩
  · intro n hn m hm h
    have eq : n ≡ m [MOD d*e] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    exact eq.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hn).1)
      (mem_range.mp (mem_filter.mp hm).1)
  · rintro ⟨a,b⟩ h
    obtain ⟨had,hbe⟩ := mem_product.mp h
    obtain ⟨ad,aa⟩ := mem_filter.mp had
    obtain ⟨be,bb⟩ := mem_filter.mp hbe
    let z := Nat.chineseRemainder co a b
    have zd : z.val % d = a := Eq.trans (show z.val % d = a % d from z.property.1) (Nat.mod_eq_of_lt (mem_range.mp ad))
    have ze : z.val % e = b := Eq.trans (show z.val % e = b % e from z.property.2) (Nat.mod_eq_of_lt (mem_range.mp be))
    refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul co a b hd.ne' he.ne'), ?_⟩, Prod.ext zd ze⟩
    exact ⟨(at_residue ha _).mp (zd.symm ▸ aa), (at_residue hb _).mp (ze.symm ▸ bb)⟩

end Excess396

/- Bounds for the covariance of two signed sums over subsets. -/
namespace Excess396
open Finset
open scoped Classical

variable {X : ℕ} {L : Finset (Finset ℕ)} {C δ : ℝ}
    {h k : Finset ℕ → ℕ → ℝ} {a : Finset ℕ → ℝ}

theorem mass_bound (xp : 0 < (X:ℝ)) (cp : 0 ≤ C) (cheap : (L.card:ℝ) ≤ X)
    (mean : ∀ U ∈ L, |(∑ n ∈ range X, h U n)-X*a U| ≤ C)
    (many : ∀ n ∈ range X, ∑ U ∈ L, h U n ≤ C) :
    ∑ U ∈ L, a U ≤ 2*C := by
  apply le_of_mul_le_mul_left _ xp
  calc
    _ = ∑ U ∈ L, X*a U := by rw [mul_sum]
    _ ≤ ∑ U ∈ L, ((∑ n ∈ range X, h U n)+C) := by
      exact sum_le_sum fun U m => by linarith only [(abs_le.mp (mean U m)).1]
    _ = ∑ n ∈ range X, (∑ U ∈ L, h U n) + L.card*C := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
    _ ≤ (∑ _ ∈ range X, C) + X*C :=
      add_le_add (sum_le_sum many) (mul_le_mul_of_nonneg_right cheap cp)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem prime_mass (cp : 0 ≤ C) (cheap : (L.card:ℝ) ≤ δ*X)
    (mean : ∀ U ∈ L, |(∑ n ∈ range X, h U n)-X*a U| ≤ C)
    (p : ℕ) (v : ℕ → ℝ) (small : ∑ n ∈ range X, v n ≤ δ*X)
    (many : ∀ n ∈ range X, ∑ U ∈ L with p ∈ U, h U n ≤ C*v n) :
    (X:ℝ) * (∑ U ∈ L with p ∈ U, a U) ≤ 2*C*(δ*X) := by
  let Lp := L.filter fun U => p ∈ U
  have le : (Lp.card:ℝ) ≤ L.card := by exact_mod_cast card_le_card (filter_subset (fun U => p ∈ U) L)
  calc
    _ = ∑ U ∈ Lp, X*a U := by rw [mul_sum]
    _ ≤ ∑ U ∈ Lp, ((∑ n ∈ range X, h U n)+C) := by
      exact sum_le_sum fun U m => by linarith only [(abs_le.mp (mean U (mem_filter.mp m).1)).1]
    _ = ∑ n ∈ range X, (∑ U ∈ Lp, h U n) + Lp.card*C := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
    _ ≤ (∑ n ∈ range X, C*v n) + (δ*X)*C :=
      add_le_add (sum_le_sum many) (mul_le_mul_of_nonneg_right (le.trans cheap) cp)
    _ ≤ _ := by rw [← mul_sum]; linarith only [mul_le_mul_of_nonneg_left small cp]

theorem shared {U : Finset ℕ} (cp : 0 ≤ C) (dp : 0 ≤ δ)
    (size : (U.card:ℝ) ≤ C) (am : ∀ V ∈ L, 0 ≤ a V)
    (small : ∀ p ∈ U, (X:ℝ)*(∑ V ∈ L with p ∈ V, a V) ≤ 2*C*(δ*X)) :
    (X:ℝ)*(∑ V ∈ L, if Disjoint U V then 0 else a V) ≤ C*(2*C*(δ*X)) := by
  calc
    _ ≤ (X:ℝ)*(∑ V ∈ L, ∑ p ∈ U, if p ∈ V then a V else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun V m => ?_
      have nn (p : ℕ) (_ : p ∈ U) : 0 ≤ if p ∈ V then a V else 0 := by
        split <;> simp [am V m]
      split
      · exact sum_nonneg nn
      · rename_i hh
        obtain ⟨p,u,v⟩ := not_disjoint_iff.mp hh
        exact (le_of_eq (if_pos v).symm).trans (single_le_sum nn u)
    _ = ∑ p ∈ U, (X:ℝ)*(∑ V ∈ L with p ∈ V, a V) := by
      rw [sum_comm,mul_sum]
      simp_rw [sum_filter]
    _ ≤ ∑ _ ∈ U, 2*C*(δ*X) := sum_le_sum small
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right size (by positivity)

theorem centered_pair {f g : ℕ → ℝ} {x y : ℝ} {P : Prop} [Decidable P]
    (cp : 0 ≤ C) (xa : 0 ≤ x) (xb : x ≤ 1) (ya : 0 ≤ y) (yb : y ≤ 1)
    (f0 : |(∑ n ∈ range X, f n)-X*x| ≤ C)
    (g0 : |(∑ n ∈ range X, g n)-X*y| ≤ C)
    (yes : P → |(∑ n ∈ range X, f n*g n)-X*(x*y)| ≤ C^2)
    (no : ¬P → ∑ n ∈ range X, f n*g n = 0) :
    |∑ n ∈ range X, (f n-x)*(g n-y)| ≤ C^2+2*C+x*(X*(if P then 0 else y)) := by
  have fg : |(∑ n ∈ range X, f n*g n)-X*(x*y)| ≤ C^2+x*(X*(if P then 0 else y)) := by
    by_cases p : P
    · simpa [p] using yes p
    · rw [no p,if_neg p,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
      linarith only [sq_nonneg C]
  have fc := mul_le_mul_of_nonneg_left f0 ya
  have gc := mul_le_mul_of_nonneg_left g0 xa
  have fc' : |y*((∑ n ∈ range X, f n)-X*x)| ≤ C := by
    rw [abs_mul,abs_of_nonneg ya]
    exact fc.trans (mul_le_of_le_one_left cp yb)
  have gc' : |x*((∑ n ∈ range X, g n)-X*y)| ≤ C := by
    rw [abs_mul,abs_of_nonneg xa]
    exact gc.trans (mul_le_of_le_one_left cp xb)
  have identity : (∑ n ∈ range X, (f n-x)*(g n-y)) =
      ((∑ n ∈ range X, f n*g n)-X*(x*y)) -
      y*((∑ n ∈ range X, f n)-X*x) - x*((∑ n ∈ range X, g n)-X*y) := by
    simp_rw [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [identity]
  refine (abs_sub ..).trans ?_
  refine (add_le_add ((abs_sub ..).trans (add_le_add fg fc')) gc').trans ?_
  exact le_of_eq (by ring)

theorem covariance (cp : 0 ≤ C) (dp : 0 ≤ δ)
    (cheap : (L.card:ℝ)^2 ≤ δ*X) (mass : ∑ U ∈ L, a U ≤ 2*C)
    (am : ∀ U ∈ L, 0 ≤ a U) (w : Finset ℕ → ℝ) (wn : ∀ U, |w U|=1)
    (small : ∀ U ∈ L, (X:ℝ)*(∑ V ∈ L, if Disjoint U V then 0 else a V) ≤ C*(2*C*(δ*X)))
    (blocks : ∀ U ∈ L, ∀ V ∈ L, |∑ n ∈ range X, h U n*k V n| ≤
      C^2+2*C+a U*(X*(if Disjoint U V then 0 else a V))) :
    |∑ n ∈ range X, (∑ U ∈ L, w U*h U n)*(∑ V ∈ L, w V*k V n)| ≤
      (C^2+2*C+4*C^3)*(δ*X) := by
  let B (U V : Finset ℕ) := C^2+2*C+a U*(X*(if Disjoint U V then 0 else a V))
  have each (U : Finset ℕ) (m : U ∈ L) :
      ∑ V ∈ L, B U V ≤ L.card*(C^2+2*C)+a U*(C*(2*C*(δ*X))) := by
    unfold B
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (small U m) (am U m))
  have comb (n : ℕ) (U V : Finset ℕ) :
      w U*h U n * (w V*k V n) = (w U*w V)*(h U n*k V n) := by ring
  simp_rw [sum_mul_sum,comb]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ U ∈ L, (L.card*(C^2+2*C)+a U*(C*(2*C*(δ*X)))) := by
      refine sum_le_sum fun U m => ?_
      rw [sum_comm]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (each U m))
      intro V n
      rw [← mul_sum,abs_mul,abs_mul,wn,wn,one_mul,one_mul]
      exact blocks U m V n
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
      have a1 := mul_le_mul_of_nonneg_right cheap (show 0 ≤ C^2+2*C by positivity)
      have a2 := mul_le_mul_of_nonneg_right mass (show 0 ≤ C*(2*C*(δ*X)) by positivity)
      linarith only [a1,a2]

end Excess396

/- There are few admissible masks meeting a given integer. -/
namespace Excess396
open Residue396 Finset
open scoped Classical

theorem visit (q u T n : ℕ) (B : Finset ℕ) (ht : 1 < T) (hq : q+1 ≤ T)
    (hn : n ∈ range (q*T)) (hb : B.sup id ≤ T) :
    (∑ U ∈ masks (P u T (q*T)) (q*T), ind (Wide B U) n) ≤
       (2:ℝ)^(B.card*(2*u)) := by
  let R := P u T (q*T)
  let V := fun b => R.filter (fun p => p ∣ n+1+b)
  have many : (B.biUnion V).card ≤ B.card * (2*u) := by
    apply card_biUnion_le_card_mul
    intro b h
    have vb (p : ℕ) (hp : p ∈ V b) : p.Prime ∧ T < p^u :=
      (mem_filter.mp (mem_filter.mp hp).1).2
    have dv : Q (V b) ∣ n+1+b :=
      prod_primes_dvd _ (fun p hp => (vb p hp).1.prime) fun _ hp => (mem_filter.mp hp).2
    refine short_length ht hq (fun p hp => (vb p hp).2) ?_
    have bb : b ≤ T := (show b ≤ B.sup id from le_sup (f := id) h).trans hb
    have nx := mem_range.mp hn
    exact (Nat.le_of_dvd (by omega) dv).trans (by rw [add_mul, one_mul]; omega)
  let L := masks R (q*T)
  have sub : L.filter (fun U => Wide B U n) ⊆ (B.biUnion V).powerset := by
    intro U h
    obtain ⟨hU,hit,_⟩ := mem_filter.mp h
    have inc : U ⊆ R := mem_powerset.mp (mem_filter.mp hU).1
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨b,hb,dv⟩ := hit p hp
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨inc hp,dv⟩⟩
  have bd := card_le_card sub
  rw [card_powerset] at bd
  have bound := bd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) many)
  change (∑ U ∈ L, if Wide B U n then (1:ℝ) else 0) ≤ _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast bound

end Excess396

namespace Excess396
open Finset Filter Residue396
open scoped Classical

structure Row (X : ℕ) (B : Finset ℕ) (L : Finset (Finset ℕ)) (C δ : ℝ) : Prop where
  prime : ∀ U ∈ L, ∀ p ∈ U, Nat.Prime p
  sep : ∀ U ∈ L, ∀ p ∈ U, ∀ b ∈ B, b < p
  cap : ∀ U ∈ L, (U.card:ℝ) ≤ C
  nonempty : ∀ U ∈ L, U.Nonempty
  size : ∀ U ∈ L, ((B.card:ℝ)^U.card) ≤ C
  small : ∀ U ∈ L, ∀ p ∈ U, ∑ n ∈ range X, ind (Hit B {p}) n ≤ δ*X
  many : ∀ n ∈ range X, ∑ U ∈ L, ind (Wide B U) n ≤ C

theorem periodic_join (d e : ℕ) (A B : ℕ → Prop)
    (ha : ∀ n, A (n+d) ↔ A n) (hb : ∀ n, B (n+e) ↔ B n) (n : ℕ) :
    A (n+d*e) ∧ B (n+d*e) ↔ A n ∧ B n := by
  have step (x k : ℕ) (H : ℕ → Prop) (h : ∀ m, H (m+x) ↔ H m) :
      H (n+x*k) ↔ H n := by
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.mul_succ,← Nat.add_assoc,h]
  exact and_congr (step d e A ha) (by rw [Nat.mul_comm d e]; exact step e d B hb)

variable {X : ℕ} {B D U V : Finset ℕ} {L : Finset (Finset ℕ)} {C δ : ℝ}

theorem Row.mu_eq (r : Row X B L C δ) (m : U ∈ L) :
    mu B.card U = (((range (Q U)).filter (Wide B U)).card : ℝ)/Q U :=
  wide_mass (r.prime U m) (r.sep U m) (r.nonempty U m)

theorem Row.root_cap (r : Row X B L C δ) (m : U ∈ L) :
    (((range (Q U)).filter (Wide B U)).card : ℝ) ≤ C := by
  apply le_trans _ (r.size U m)
  exact_mod_cast Nat.le.intro (wide_count (r.prime U m) (r.sep U m) (r.nonempty U m))

theorem Row.unit (r : Row X B L C δ) (m : U ∈ L) :
    0 ≤ mu B.card U ∧ mu B.card U ≤ 1 := by
  rw [r.mu_eq m]
  refine ⟨by positivity,(div_le_iff₀ (by exact_mod_cast Qpos (r.prime U m) :
    (0:ℝ) < Q U)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)

theorem Row.mean (r : Row X B L C δ) (U : Finset ℕ) (m : U ∈ L) :
    |(∑ n ∈ range X, ind (Wide B U) n)-X*mu B.card U| ≤ C := by
  rw [ind_count,r.mu_eq m,← mul_div_assoc]
  exact (periodic_estimate (Wide B U) (Q U) X (Qpos (r.prime _ m))
    (wide_period _ _)).trans (r.root_cap m)

theorem Row.joint (r : Row X B L C δ) (s : Row X D L C δ) (m : U ∈ L) (k : V ∈ L)
    (dis : Disjoint U V) :
    |(∑ n ∈ range X, ind (Wide B U) n * ind (Wide D V) n)
       - X*(mu B.card U * mu D.card V)| ≤ C^2 := by
  have cop : (Q U).Coprime (Q V) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (r.prime U m p hp) (s.prime V k q hq)).mpr
      fun e => disjoint_left.mp dis hp (e.symm ▸ hq)
  have pd := Qpos (r.prime U m)
  have pe := Qpos (s.prime V k)
  have ev (n : ℕ) : ind (Wide B U) n * ind (Wide D V) n =
      (if Wide B U n ∧ Wide D V n then (1:ℝ) else 0) := by
    by_cases a : Wide B U n <;> by_cases b : Wide D V n <;> simp [ind,a,b]
  simp_rw [ev]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,r.mu_eq m,s.mu_eq k,div_mul_div_comm,← mul_div_assoc]
  have h := periodic_estimate (fun n => Wide B U n ∧ Wide D V n)
    (Q U*Q V) X (Nat.mul_pos pd pe) (periodic_join _ _ _ _ (wide_period _ _) (wide_period _ _))
  have z := complete _ _ _ _ pd pe cop (wide_period B U) (wide_period D V)
  rw [z,Nat.cast_mul,Nat.cast_mul] at h
  refine h.trans ?_
  rw [sq]
  exact mul_le_mul (r.root_cap m) (s.root_cap k) (by positivity)
    ((by positivity : (0:ℝ) ≤ ((range (Q U)).filter (Wide B U)).card).trans (r.root_cap m))

theorem Row.incompatible (r : Row X B L C δ) (s : Row X D L C δ)
    (apart : Disjoint B D) (m : U ∈ L) (k : V ∈ L) (dis : ¬ Disjoint U V) :
    ∑ n ∈ range X, ind (Wide B U) n * ind (Wide D V) n = 0 := by
  obtain ⟨p,u,v⟩ := not_disjoint_iff.mp dis
  refine sum_eq_zero fun n _ => ?_
  by_cases h : Wide B U n
  · have nh : ¬Wide D V n := by
      intro g
      obtain ⟨b,hb,d⟩ := h.1 p u
      obtain ⟨c,hc,e⟩ := g.1 p v
      have bc := sep_unique (r.sep U m p u b hb) (s.sep V k p v c hc) d e
      exact disjoint_left.mp apart hb (bc.symm ▸ hc)
    simp [ind,nh]
  · simp [ind,h]

theorem Row.mass (r : Row X B L C δ) (xp : 0 < (X:ℝ))
    (cp : 0 ≤ C) (cheap : (L.card:ℝ) ≤ X) :
    ∑ U ∈ L, mu B.card U ≤ 2*C :=
  mass_bound xp cp cheap r.mean r.many

theorem Row.shared_mass (r : Row X B L C δ)
    (cp : 0 ≤ C) (dp : 0 ≤ δ) (cheap : (L.card:ℝ) ≤ δ*X) (U : Finset ℕ) (m : U ∈ L) :
    (X:ℝ)*(∑ V ∈ L, if Disjoint U V then 0 else mu B.card V) ≤ C*(2*C*(δ*X)) := by
  apply shared cp dp (r.cap U m) (fun V v => (r.unit v).1)
  intro p hp
  refine prime_mass cp cheap r.mean p _ (r.small U m p hp) ?_
  intro n hn
  by_cases g : Hit B {p} n
  · rw [show ind (Hit B {p}) n = 1 from if_pos g,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => by unfold ind; split <;> norm_num)).trans (r.many n hn)
  · rw [show ind (Hit B {p}) n = 0 from if_neg g,mul_zero]
    refine le_of_eq (sum_eq_zero fun V v => ?_)
    have h : ¬Wide B V n := by
      intro e
      exact g (fun z hz => (mem_singleton.mp hz).symm ▸ e.1 p (mem_filter.mp v).2)
    exact if_neg h

theorem Row.wbound (r : Row X B L C δ) (xp : 0 < (X:ℝ))
    (cp : 0 ≤ C) (cheap : (L.card:ℝ) ≤ X) (n : ℕ) (hn : n ∈ range X) :
    |w L B n| ≤ 3*C := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ U ∈ L, (ind (Wide B U) n + mu B.card U) := by
      refine sum_le_sum fun U m => ?_
      have nn : 0 ≤ ind (Wide B U) n := by unfold ind; split <;> norm_num
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact (abs_sub ..).trans (by rw [abs_of_nonneg nn,abs_of_nonneg (r.unit m).1])
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [r.many n hn,r.mass xp cp cheap]

theorem Row.product (r : Row X B L C δ) (s : Row X D L C δ)
    (apart : Disjoint B D) (card : B.card = D.card)
    (xp : 0 < (X:ℝ)) (cp : 0 ≤ C) (dp : 0 ≤ δ)
    (che : (L.card:ℝ) ≤ X) (ch : (L.card:ℝ) ≤ δ*X) (cheap : (L.card:ℝ)^2 ≤ δ*X) :
    |∑ n ∈ range X, w L B n * w L D n| ≤ (C^2+2*C+4*C^3)*(δ*X) := by
  unfold w
  apply covariance (a:=mu B.card) cp dp cheap (r.mass xp cp che)
    (fun _ m => (r.unit m).1) (fun U => (-1:ℝ)^U.card) (by simp)
  · rw [card]
    exact s.shared_mass cp dp ch
  · intro U m V k
    have e := centered_pair cp (r.unit m).1 (r.unit m).2 (s.unit k).1 (s.unit k).2
      (r.mean _ m) (s.mean _ k) (r.joint s m k) (r.incompatible s apart m k)
    rw [card] at e ⊢
    exact e

end Excess396

namespace Excess396
open Finset Filter Residue396
open scoped Classical Topology

noncomputable def cost (u m : ℕ) : ℝ :=
  (2:ℝ)^(m*(2*u)) + 2*u + ((m:ℝ)+1)^(2*u) + 1

theorem cost_pos (u m : ℕ) : 0 < cost u m := by
  unfold cost
  positivity

theorem single_small (B : Finset ℕ) {p X : ℕ} {δ : ℝ} (hp : Nat.Prime p)
    (sep : ∀ b ∈ B, b < p) (le : p ≤ X) (e : 2*(B.card:ℝ) ≤ δ*p) :
    ∑ n ∈ range X, ind (Hit B {p}) n ≤ δ * X := by
  have pr : ∀ a ∈ ({p} : Finset ℕ), Nat.Prime a := by simpa using hp
  have sep' : ∀ a ∈ ({p} : Finset ℕ), ∀ b ∈ B, b < a := by simpa using sep
  have bound := periodic_estimate (Hit B {p}) (Q {p}) X (Qpos pr) (period B {p})
  have cnt : ((range (Q {p})).filter (Hit B {p})).card = B.card := by
    change (roots B {p}).card = _
    rw [cardinal pr sep',card_singleton,pow_one]
  rw [cnt,show Q {p} = p by simp [Q]] at bound
  rw [ind_count]
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have up := (abs_le.mp bound).2
  have one : (B.card:ℝ) ≤ X*(B.card:ℝ)/p := by
    rw [le_div_iff₀ pos,mul_comm (B.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have two : (X:ℝ)*B.card / p + X*B.card / p ≤ δ*X := by
    rw [← add_div,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ X)]
  linarith only [one,two,up]

theorem regular (u q m : ℕ) (B : Finset ℕ) (card : B.card=m)
    (hq : 0 < q) (δ : ℝ) (dp : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, Row (q*T) B (masks (P u T (q*T)) (q*T)) (cost u m) δ := by
  obtain ⟨K,hi⟩ := exists_nat_gt (2*(B.card:ℝ)/δ)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (q+1),
      eventually_ge_atTop (B.sup id),eventually_ge_atTop ((B.sup id)^u),
      eventually_ge_atTop (K^u)] with T ht qt bt bu kt
  let L := masks (P u T (q*T)) (q*T)
  have info (U : Finset ℕ) (mem : U ∈ L) (p : ℕ) (hp : p ∈ U) :
      p ≤ q*T ∧ p.Prime ∧ T < p^u := by
    have h := mem_filter.mp (mem_powerset.mp (mem_filter.mp mem).1 hp)
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h.1),h.2⟩
  have sep (U : Finset ℕ) (mem : U ∈ L) (p : ℕ) (hp : p ∈ U) (b : ℕ) (hb : b ∈ B) :
      b < p := by
    by_contra! bad
    have ub : b ≤ B.sup id := le_sup (f:=id) hb
    exact (info U mem p hp).2.2.not_ge ((Nat.pow_le_pow_left (bad.trans ub) u).trans bu)
  have size (U : Finset ℕ) (mem : U ∈ L) : U.card ≤ 2*u := by
    have a := (mem_filter.mp mem).2.2
    refine short_length ht (by omega : q ≤ T) (fun p hp => (info U mem p hp).2.2) ?_
    nlinarith
  have ex0 := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (m*(2*u))
  have ex1 := pow_nonneg (show (0:ℝ) ≤ (m:ℝ)+1 by positivity) (2*u)
  have ex2 : (0:ℝ) ≤ u := by positivity
  refine ⟨fun U v p hp => (info U v p hp).2.1,sep,?_,?_,?_,?_,?_⟩
  · intro U v
    have le : (U.card:ℝ) ≤ 2*u := by exact_mod_cast size U v
    unfold cost
    linarith only [le,ex0,ex1]
  · intro U v
    exact card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) (mem_filter.mp v).2.1)
  · intro U v
    rw [card]
    have le : (m:ℝ)^U.card ≤ ((m:ℝ)+1)^(2*u) :=
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (by simp) (size U v))
    unfold cost
    linarith only [le,ex0,ex2]
  · intro U v p hp
    obtain ⟨le,pr,gt⟩ := info U v p hp
    have kp : K < p := by
      by_contra! bad
      exact gt.not_ge ((Nat.pow_le_pow_left bad u).trans kt)
    apply single_small B pr (sep U v p hp) le
    rw [mul_comm δ]
    exact (div_lt_iff₀ dp).mp (hi.trans (by exact_mod_cast kp)) |>.le
  · intro n hn
    have h := visit q u T n B ht qt hn bt
    rw [card] at h
    unfold cost
    linarith only [h,ex1,ex2]

end Excess396

/- The affine images are injective and disjoint on distinct blocks. -/
namespace Excess396
open Finset

private theorem cancel_site (q m n : ℕ) (hq : 0 < q) (hm : 0 < m) (hn : 0 < n)
    (e : q*m-1 = q*n-1) : m = n := by
  have := Nat.mul_pos hq hm
  have := Nat.mul_pos hq hn
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

theorem sites_card (A : Finset ℕ) (q s : ℕ) (hq : 0 < q) :
    (sites A q s).card = A.card := by
  apply card_image_of_injective
  intro a b e
  exact Nat.add_left_cancel (cancel_site q (s+1+a) (s+1+b) hq (by omega) (by omega) e)

theorem sites_disjoint (A : Finset ℕ) (q D M s t : ℕ) (hq : 0 < q)
    (gap : A.sup id < D) (hs : s ∈ (range M).image (fun i => D*i))
    (ht : t ∈ (range M).image (fun i => D*i)) (ne : s ≠ t) :
    Disjoint (sites A q s) (sites A q t) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,eq⟩ := mem_image.mp hz'
  have e := cancel_site q (D*j+1+b) (D*i+1+a) hq (by omega) (by omega) eq
  have ad : a < D := lt_of_le_of_lt (show a ≤ A.sup id from le_sup (f:=id) ha) gap
  have bd : b < D := lt_of_le_of_lt (show b ≤ A.sup id from le_sup (f:=id) hb) gap
  rcases lt_trichotomy i j with h | h | h
  · have m : D*i + D ≤ D*j := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ h
    omega
  · exact ne (congrArg (D * ·) h)
  · have m : D*j + D ≤ D*i := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ h
    omega

end Excess396

namespace Excess396
open Finset Filter
open scoped Classical Topology

theorem few (u q : ℕ) (hq : 0 < q) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop,
      let P := (range (q*T+1)).filter fun p => Nat.Prime p ∧ T < p^u
      let L := P.powerset.filter fun U => 2 ≤ U.card ∧ (Residue396.Q U)^2 ≤ q*T
      (L.card:ℝ)^2 ≤ δ * ((q*T:ℕ):ℝ) := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (2 / Real.sqrt δ))).exists
  let H : ℝ := ∑ i ∈ range k, 1 / ((i:ℝ)+1)
  have hH : 0 < H := (div_pos (by norm_num) hs).trans hk
  have hh : 2 ≤ H * Real.sqrt δ := ((div_lt_iff₀ hs).mp hk).le
  filter_upwards [eventually_ge_atTop ((k.factorial^2)^2), eventually_ge_atTop (k^u)]
    with T h1 h2
  intro P L
  let N := Nat.sqrt (q*T)
  have large : k.factorial^2 ≤ N := Nat.le_sqrt'.mpr (h1.trans (Nat.le_mul_of_pos_left T hq))
  have hP : ∀ p ∈ P, Nat.Prime p ∧ T < p^u := fun _ hp => (mem_filter.mp hp).2
  have incl : L ⊆ P.powerset.filter (fun U => Residue396.Q U ≤ N) := by
    intro U hU
    obtain ⟨p,_,small⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨p,Nat.le_sqrt'.mpr small⟩
  have small := (card_le_card incl).trans (Residue396.inject_short hP)
  have bound : (L.card:ℝ) ≤ Real.sqrt δ * N := by
    apply le_of_mul_le_mul_left _ hH
    calc
      H * (L.card:ℝ) ≤ 2 * N :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) hH.le).trans
          (Residue396.rough_bound k u N T large h2)
      _ ≤ H * Real.sqrt δ * N := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := mul_assoc .. 
  calc
    (L.card:ℝ)^2 ≤ (Real.sqrt δ * (N:ℝ))^2 := pow_le_pow_left₀ (by positivity) bound 2
    _ = δ * (N:ℝ)^2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
    _ ≤ δ * ((q*T:ℕ):ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le' (q*T)) hδ.le

end Excess396

namespace Excess396
open Finset

theorem square (X : ℕ) (S : Finset ℕ) (W : ℕ → ℕ → ℝ) (K J : ℝ) (jp : 0 ≤ J)
    (diag : ∀ s ∈ S, ∀ n ∈ range X, |W s n| ≤ K)
    (joint : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → |∑ n ∈ range X, W s n * W t n| ≤ J) :
    (∑ n ∈ range X, (∑ s ∈ S, W s n)^2) ≤ (S.card:ℝ)*X*K^2 + (S.card:ℝ)^2*J := by
  have pair (s : ℕ) (hs : s∈S) (t : ℕ) (ht : t∈S) :
      (∑ n ∈ range X, W s n * W t n) ≤ (if t=s then (X:ℝ)*K^2 else 0) + J := by
    by_cases eq : t=s
    · subst t
      rw [if_pos rfl]
      calc
        _ ≤ ∑ _n ∈ range X, K^2 := by
          apply sum_le_sum
          intro n hn
          rw [←sq,←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (diag s hs n hn) _
        _ = (X:ℝ)*K^2 := by rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ _ := le_add_of_nonneg_right jp
    · rw [if_neg eq,zero_add]
      exact (le_abs_self _).trans (joint s hs t ht (Ne.symm eq))
  calc
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ n ∈ range X, W s n * W t n := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((if t=s then (X:ℝ)*K^2 else 0) + J) :=
      sum_le_sum (fun s hs => sum_le_sum (pair s hs))
    _ = ∑ _s ∈ S, ((X:ℝ)*K^2 + (S.card:ℝ)*J) := by
      refine sum_congr rfl fun s hs => ?_
      rw [sum_add_distrib,sum_ite_eq' S s,if_pos hs,sum_const,nsmul_eq_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end Excess396

namespace Excess396
open Finset Filter Residue396
open scoped Classical Topology

theorem shift (A : Finset ℕ) (L : Finset (Finset ℕ)) (q s n : ℕ) (qp : 0 < q) :
    (∑ U ∈ L, (-1:ℝ)^U.card *
        ((if (∀ p ∈ U, ∃ a ∈ A, p ∣ n+q*s+q*(1+a)) ∧
              ¬(∃ a ∈ A, ∀ p ∈ U, p ∣ n+q*s+q*(1+a)) then (1:ℝ) else 0)
          - ((A.card:ℝ)^U.card-A.card) / (∏ p ∈ U, p : ℕ))) =
      w L (sites A q s) n := by
  have sh (a : ℕ) : n+1+(q*(s+1+a)-1)=n+q*s+q*(1+a) := by
    have pos : 0 < q*(s+1+a) := by positivity
    rw [show q*(s+1+a)=q*s+q*(1+a) by ring] at pos ⊢
    omega
  refine sum_congr rfl fun U _ => ?_
  have e : Wide (sites A q s) U n ↔
      (∀ p ∈ U, ∃ a ∈ A, p ∣ n+q*s+q*(1+a)) ∧
              ¬(∃ a ∈ A, ∀ p ∈ U, p ∣ n+q*s+q*(1+a)) := by
    simp only [Wide,Single,Hit,sites,forall_mem_image,exists_mem_image,sh]
  unfold ind mu
  rw [sites_card A q s qp]
  by_cases v : Wide (sites A q s) U n
  · rw [if_pos v,if_pos (e.mp v)]; rfl
  · rw [if_neg v,if_neg (mt e.mpr v)]; rfl

end Excess396

open Finset Filter Excess396
open scoped Classical Topology

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R2.H3 := by
  intro u q qp A D gap ε ep
  let C := cost u A.card
  let J := C^2+2*C+4*C^3
  have cp : 0 < C := cost_pos u A.card
  have jp : 0 < J := by unfold J; positivity
  let δ := min 1 (ε/(2*J))
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := min_le_left _ _
  have small : J*δ ≤ ε/2 := by
    have h : δ ≤ ε/(2*J) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*J)).mp h]
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(3*C)^2/ε)
  filter_upwards [eventually_ge_atTop K] with M m
  let S := (range M).image fun i => D*i
  have cs : S.card=M := by
    unfold S
    rw [card_image_of_injective _ (fun _ _ hij => Nat.eq_of_mul_eq_mul_left (by omega : 0<D) hij),
        card_range]
  have R : ∀ᶠ T : ℕ in atTop, ∀ s ∈ S,
      Row (q*T) (sites A q s) (masks (P u T (q*T)) (q*T)) C δ :=
    (eventually_all_finset S).mpr (fun s _ => regular u q A.card _ (sites_card A q s qp) qp δ dp)
  filter_upwards [R,few u q qp δ dp,eventually_gt_atTop 0] with T rows smallT tp
  intro S' P' L W
  let X := q*T
  have xp : 0 < (X:ℝ) := by unfold X; positivity
  have cheap : (L.card:ℝ)^2 ≤ δ*X := smallT
  have ch : (L.card:ℝ) ≤ δ*X := by
    refine le_trans ?_ cheap
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L.card
  have che : (L.card:ℝ) ≤ X := ch.trans (mul_le_of_le_one_left xp.le du)
  have cv (s n : ℕ) : W (n+q*s) = w L (sites A q s) n := shift A L q s n qp
  simp_rw [cv]
  apply le_trans (square X S (fun s n => w L (sites A q s) n) (3*C) (J*(δ*X))
    (by positivity) (fun s hs => (rows s hs).wbound xp cp.le che) (fun s hs t ht ne =>
      (rows s hs).product (rows t ht) (sites_disjoint A q D M s t qp gap hs ht ne)
        ((sites_card A q s qp).trans (sites_card A q t qp).symm) xp cp.le dp.le che ch cheap))
  change (S.card:ℝ)*X*(3*C)^2 + (S.card:ℝ)^2*(J*(δ*X)) ≤ ε * X * (S.card:ℝ)^2
  have dcost : 2*(3*C)^2 ≤ (S.card:ℝ)*ε := by
    rw [cs]
    exact ((div_lt_iff₀ ep).mp (hK.trans_le (by exact_mod_cast m))).le
  linarith only [mul_le_mul_of_nonneg_right dcost (by positivity : (0:ℝ) ≤ (S.card:ℝ)*X),
    mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ) ≤ (S.card:ℝ)^2*X)]
