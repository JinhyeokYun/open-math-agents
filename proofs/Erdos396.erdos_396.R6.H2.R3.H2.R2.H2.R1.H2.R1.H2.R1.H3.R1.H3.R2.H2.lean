import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @JinhyeokYun
/-! Recover a first moment from a one-sided two-slope bound. -/
/- Uniform control of the total allowance for common divisors. -/
namespace Upper396
open Finset

theorem square_gcd (K : Finset ℕ) (X : ℕ) (bound : ∀ k ∈ K, 0 < k ∧ k ≤ X) :
    (∑ k ∈ K, ∑ l ∈ K, (Nat.gcd k l : ℝ)^2) ≤ (X:ℝ)^3 := by
  let w (d k : ℕ) := if d ∣ k then d else 0
  have each (k : ℕ) (hk : k ∈ K) (l : ℕ) (_ : l ∈ K) :
      (Nat.gcd k l)^2 ≤ ∑ d ∈ Icc 1 X, w d k * w d l := by
    have mem : Nat.gcd k l ∈ Icc 1 X := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ (bound k hk).1,
       (Nat.le_of_dvd (bound k hk).1 (Nat.gcd_dvd_left k l)).trans (bound k hk).2⟩
    have h := single_le_sum (f:=fun d => w d k * w d l) (fun d _ => Nat.zero_le _) mem
    simpa only [w,if_pos (Nat.gcd_dvd_left k l),if_pos (Nat.gcd_dvd_right k l),sq] using h
  have one (d : ℕ) : ∑ k ∈ K, w d k ≤ X := by
    have sub : K.filter (fun k => d ∣ k) ⊆ (range X.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
      intro k hk
      obtain ⟨a,h⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound k a).2),
        (bound k a).1.ne',h⟩
    have c := card_le_card sub
    rw [Nat.card_multiples'] at c
    unfold w
    rw [←sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right d c).trans (Nat.div_mul_le_self _ _)
  have result : (∑ k ∈ K, ∑ l ∈ K, (Nat.gcd k l)^2) ≤ X^3 := by
    calc
      _ ≤ ∑ k ∈ K, ∑ l ∈ K, ∑ d ∈ Icc 1 X, w d k * w d l :=
        sum_le_sum fun k hk => sum_le_sum (each k hk)
      _ = ∑ d ∈ Icc 1 X, (∑ k ∈ K, w d k)^2 := by
        simp_rw [sum_comm (s:=K) (t:=Icc 1 X)]
        simp_rw [sq,sum_mul_sum]
      _ ≤ ∑ _d ∈ Icc 1 X, X^2 := sum_le_sum fun d _ => Nat.pow_le_pow_left (one d) _
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc]; simp; ring
  exact_mod_cast result

end Upper396

namespace Upper396
open Finset

theorem energy {Q T r : ℕ} {K : Finset ℕ} {C : ℝ} (F : ℕ → ℕ → ℝ)
    (qp : 0 < Q) (cp : 0 ≤ C) (kbound : ∀ k ∈ K, 0 < k ∧ k ≤ 2*Q)
    (size : (Q:ℝ) ≤ 2*r*K.card)
    (on : ∀ k ∈ K, ∑ n ∈ range (Q*T), F k n * F k n ≤ (T:ℝ))
    (off : ∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*T), F k n * F l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2) :
    (∑ n ∈ range (Q*T), (∑ k ∈ K, F k n)^2) ≤ (1+16*C*r)*K.card*T := by
  let a := C*T/(Q:ℝ)^2
  have ap : 0 ≤ a := by unfold a; positivity
  have pair (k : ℕ) (hk : k ∈ K) (l : ℕ) (hl : l ∈ K) :
      (∑ n ∈ range (Q*T), F k n * F l n) ≤
        (if l=k then (T:ℝ) else 0) + a*(Nat.gcd k l:ℝ)^2 := by
    by_cases e : l=k
    · subst l
      rw [if_pos rfl]
      exact (on k hk).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg e,zero_add]
      refine (off k hk l hl (Ne.symm e)).trans_eq ?_
      unfold a
      ring
  have budget : a*(↑(2*Q:ℕ) : ℝ)^3 ≤ 16*C*r*K.card*T := by
    calc
      _ = (8*C*T)*Q := by unfold a; rw [Nat.cast_mul,Nat.cast_ofNat]; field_simp; ring
      _ ≤ (8*C*T)*(2*r*K.card) := mul_le_mul_of_nonneg_left size (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ k ∈ K, ∑ l ∈ K, ∑ n ∈ range (Q*T), F k n * F l n := by
      simp_rw [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ k ∈ K, ∑ l ∈ K, ((if l=k then (T:ℝ) else 0) + a*(Nat.gcd k l:ℝ)^2) :=
      sum_le_sum fun k hk => sum_le_sum (pair k hk)
    _ = (K.card:ℝ)*T+a*(∑ k ∈ K, ∑ l ∈ K, (Nat.gcd k l:ℝ)^2) := by
      simp_rw [sum_add_distrib,←mul_sum]
      congr 1
      simp
    _ ≤ (K.card:ℝ)*T + 16*C*r*K.card*T :=
      add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left (square_gcd K (2*Q) kbound) ap).trans budget)
    _ = _ := by ring

end Upper396

/- A short multiplicative range preserves a first moment on the same scale. -/
namespace Upper396
open Finset

noncomputable def lifted (f : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if k ∣ n+1 then f ((n+1)/k-1) else 0

theorem lift_sum (f : ℕ → ℝ) (k X : ℕ) (kp : 0 < k) :
    (∑ n ∈ range X, lifted f k n) = ∑ t ∈ range (X/k), f t := by
  unfold lifted
  rw [←sum_filter]
  refine sum_bij' (fun n _ => (n+1)/k-1) (fun t _ => k*(t+1)-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨nt,dv⟩ := mem_filter.mp hn
    have le : (n+1)/k ≤ X/k := Nat.div_le_div_right (show n+1 ≤ X from mem_range.mp nt)
    have gt : 0 < (n+1)/k := Nat.div_pos (Nat.le_of_dvd (by omega) dv) kp
    exact mem_range.mpr (by omega)
  · intro t ht
    have le := (Nat.le_div_iff_mul_le kp).mp (show t+1 ≤ X/k from mem_range.mp ht)
    rw [Nat.mul_comm] at le
    have h : 0 < k*(t+1) := by positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.sub_add_cancel h]; exact dvd_mul_right _ _⟩
  · intro n hn
    have dv := (mem_filter.mp hn).2
    have gt : 0 < (n+1)/k := Nat.div_pos (Nat.le_of_dvd (by omega) dv) kp
    rw [Nat.sub_add_cancel gt,Nat.mul_div_cancel' dv,Nat.add_sub_cancel]
  · intro t _
    rw [Nat.sub_add_cancel (by positivity : 0 < k*(t+1)),Nat.mul_div_cancel_left _ kp,
        Nat.add_sub_cancel]

theorem diag (Q T k : ℕ) (f : ℕ → ℝ) (qp : 0 < Q) (qk : Q ≤ k)
    (fb : ∀ t, |f t| ≤ 1) :
    (∑ n ∈ range (Q*T), lifted f k n * lifted f k n) ≤ (T:ℝ) := by
  have kp := qp.trans_le qk
  have e : Q*T/k ≤ T := by
    have h : Q*T/k ≤ Q*T/Q := Nat.div_le_div_left qk qp
    rwa [Nat.mul_div_cancel_left _ qp] at h
  calc
    _ = ∑ n ∈ range (Q*T), lifted (fun t => f t * f t) k n := by
      apply sum_congr rfl
      intro n _
      unfold lifted
      split <;> simp
    _ = ∑ t ∈ range (Q*T/k), f t * f t := lift_sum _ k _ kp
    _ ≤ ∑ _t ∈ range (Q*T/k), (1:ℝ) := by
      refine sum_le_sum fun t _ => ?_
      nlinarith only [abs_le.mp (fb t)]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,card_range,mul_one]; exact_mod_cast e

theorem nearby (r Q T k : ℕ) (f : ℕ → ℝ) (qp : 0 < Q) (rt : r ≤ T)
    (qk : Q ≤ k) (up : r*k ≤ (r+1)*Q) (fb : ∀ t, |f t| ≤ 1) :
    (r:ℝ)*|(∑ n ∈ range (Q*T), lifted f k n) - ∑ t ∈ range T, f t| ≤ 2*T := by
  have kp := qp.trans_le qk
  let D := Q*T/k
  have low : D ≤ T := by
    have h : Q*T/k ≤ Q*T/Q := Nat.div_le_div_left qk qp
    rwa [Nat.mul_div_cancel_left _ qp] at h
  have up1 : r*T < (r+1)*(D+1) := by
    have a := Nat.mul_le_mul_right T up
    have b : Q*T < (D+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self D)
    suffices r*T*k < (r+1)*(D+1)*k from Nat.lt_of_mul_lt_mul_right this
    nlinarith only [a,Nat.mul_lt_mul_of_pos_left b (Nat.succ_pos r)]
  have cnt : r*(T-D) ≤ 2*T := by
    rw [Nat.mul_sub]
    rw [Nat.mul_add,Nat.succ_mul] at up1
    omega
  rw [lift_sum f k _ kp]
  change (r:ℝ)*|(∑ t ∈ range D, f t) - ∑ t ∈ range T, f t| ≤ _
  have shift : (∑ t ∈ range T, f t) = (∑ t ∈ range D, f t) +
      ∑ j ∈ range (T-D), f (D+j) := by
    simpa only [Nat.add_sub_of_le low] using sum_range_add f D (T-D)
  rw [shift,sub_add_cancel_left,abs_neg]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun j _ => fb (D+j)))) (by positivity)) ?_
  rw [sum_const,nsmul_eq_mul,card_range,mul_one]
  exact_mod_cast cnt

end Upper396

/- Cauchy on the union of the divisor rows. -/
namespace Upper396
open Finset
open scoped Classical

theorem small {Q T r : ℕ} {K : Finset ℕ} {A : ℝ} (F : ℕ → ℕ → ℝ)
    (qp : 0 < Q) (_ap : 0 ≤ A) (size : (Q:ℝ) ≤ 2*r*K.card)
    (supp : 2*(r:ℝ)^3*A*(((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
      ≤ ((Q*T:ℕ):ℝ))
    (zero : ∀ k n, ¬k ∣ n+1 → F k n=0)
    (energy : (∑ n ∈ range (Q*T), (∑ k ∈ K, F k n)^2) ≤ A*K.card*T) :
    (r:ℝ)*|∑ k ∈ K, ∑ n ∈ range (Q*T), F k n| ≤ (K.card:ℝ)*T := by
  let U := (range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1
  let Z := fun n => ∑ k ∈ K, F k n
  have edge : (r:ℝ)^2*A*U.card ≤ (K.card:ℝ)*T := by
    have rp : (0:ℝ) < r := by
      have pos : 0 < (Q:ℝ) := by positivity
      by_contra! h
      exact pos.not_ge (size.trans
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)
        (by positivity)))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(r:ℝ))
    change 2*(r:ℝ)^3*A*U.card ≤ ((Q*T:ℕ):ℝ) at supp
    rw [Nat.cast_mul] at supp
    linarith only [supp,mul_le_mul_of_nonneg_right size (by positivity : (0:ℝ) ≤ T)]
  have restrict : (∑ n ∈ U, Z n) = ∑ k ∈ K, ∑ n ∈ range (Q*T), F k n := by
    rw [sum_comm (s:=K) (t:=range (Q*T))]
    refine sum_subset (filter_subset _ _) ?_
    intro n nh ne
    refine sum_eq_zero fun k hk => zero k n ?_
    exact fun dv => ne (mem_filter.mpr ⟨nh,k,hk,dv⟩)
  rw [←restrict]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  have sc : (∑ n ∈ U, Z n)^2 ≤ (U.card:ℝ)*∑ n ∈ U, Z n^2 :=
    sq_sum_le_card_mul_sum_sq
  have sub : (∑ n ∈ U, Z n^2) ≤ A*K.card*T :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans energy
  calc
    _ ≤ (r:ℝ)^2*((U.card:ℝ)*(A*K.card*T)) :=
      mul_le_mul_of_nonneg_left (sc.trans (mul_le_mul_of_nonneg_left sub (by positivity)))
        (by positivity)
    _ = ((r:ℝ)^2*A*U.card)*((K.card:ℝ)*T) := by ring
    _ ≤ _ := by rw [sq ((K.card:ℝ)*T)]; exact mul_le_mul_of_nonneg_right edge (by positivity)

end Upper396

namespace Upper396
open Finset
open scoped Classical

theorem project : ∀ (r Q T : ℕ), 0 < r → 0 < Q → r ≤ T → ∀ (K : Finset ℕ),
    (∀ k ∈ K, Q ≤ k ∧ r*k ≤ (r+1)*Q) → (Q:ℝ) ≤ 2*r*K.card →
    ∀ C : ℝ, 0 ≤ C →
    2*(r:ℝ)^3*(1+16*C*r)*(((range (Q*T)).filter fun n => ∃ k ∈ K, k ∣ n+1).card:ℝ)
        ≤ ((Q*T:ℕ):ℝ) →
    ∀ f : ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    let F := fun (k n : ℕ) => if k ∣ n+1 then f ((n+1)/k-1) else 0
    (∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      ∑ n ∈ range (Q*T), F k n * F l n ≤ C*T*(Nat.gcd k l:ℝ)^2/(Q:ℝ)^2) →
    (r:ℝ)*|∑ t ∈ range T, f t| ≤ 3*T := by
  intro r Q T rp qp rt K band size C cp supp f fb F off
  have qr : (0:ℝ) < Q := by positivity
  have kp : (0:ℝ) < K.card := by
    have h := qr.trans_le size
    by_contra! ne
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) ne)
  have interval (k : ℕ) (hk : k ∈ K) : 0 < k ∧ k ≤ 2*Q := by
    obtain ⟨l,u⟩ := band k hk
    exact ⟨qp.trans_le l,by nlinarith⟩
  have on (k : ℕ) (hk : k ∈ K) : ∑ n ∈ range (Q*T), F k n * F k n ≤ (T:ℝ) :=
    diag Q T k f qp (band k hk).1 fb
  have sub := small F qp (by positivity : 0 ≤ 1+16*C*r) size supp
    (fun k n h => if_neg h) (energy F qp cp interval size on off)
  let D := ∑ t ∈ range T, f t
  have err : (r:ℝ)*|(∑ k ∈ K, ∑ n ∈ range (Q*T), F k n)-(K.card:ℝ)*D| ≤
      (K.card:ℝ)*(2*T) := by
    rw [show (K.card:ℝ)*D = ∑ _k ∈ K, D by rw [sum_const,nsmul_eq_mul],←sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity : (0:ℝ) ≤ r)).trans
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,lifted,F,D] using sum_le_sum (s:=K)
      (fun k hk => nearby r Q T k f qp rt (band k hk).1 (band k hk).2 fb)
  have split : |(K.card:ℝ)*D| ≤ |∑ k ∈ K, ∑ n ∈ range (Q*T), F k n| +
      |(∑ k ∈ K, ∑ n ∈ range (Q*T), F k n)-(K.card:ℝ)*D| := by
    simpa only [sub_sub_cancel] using abs_sub (∑ k ∈ K, ∑ n ∈ range (Q*T), F k n)
      ((∑ k ∈ K, ∑ n ∈ range (Q*T), F k n)-(K.card:ℝ)*D)
  rw [abs_mul,abs_of_pos kp] at split
  change (r:ℝ)*|D| ≤ 3*T
  apply le_of_mul_le_mul_left _ kp
  linarith only [sub,err,mul_le_mul_of_nonneg_left split (by positivity : (0:ℝ) ≤ r)]

end Upper396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H2 := Upper396.project
