import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib

/-!
# A ternary certificate for the fifth powers in the boundary-row tie

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), at a=1 and
m=3k+1. The reduction shows how to apply this congruence to all exponents
equal to five modulo six. Here we prove the congruence for unbounded k.

Pascal's identity three times gives a block rule for binomial coefficients
modulo nine. After taking fifth powers, summing a complete group of three
columns multiplies the smaller coefficient by H, independent of the column.
The same rule transports any prefix, using two entries at its boundary.

The state for k stores the last two ternary digits, the prefix strictly
before floor(k/3), two boundary values and two complete sums. Appending a
ternary digit t replaces k by 3k+t. Appending 1 gives the desired comparison.
When the boundary disappears we have a nonzero prefix and the difference of
the complete sums is a unit. The remaining states form a closed list up to
transitions into that first case. The list check is internal to the kernel.
-/

open Finset

namespace GPBoundaryNine

abbrev R := ZMod 9

def C (n i : ℕ) : R := n.choose i
lemma pas (n i : ℕ) : C (n+1) (i+1) = C n i + C n (i+1) := by
  simp only [C,Nat.choose_succ_succ',Nat.cast_add]
lemma cz (n : ℕ) : C n 0 = 1 := by simp [C]
lemma cedge (n i : ℕ) : C n i * ((n:R)-i) = C n (i+1) * (i+1:R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.add_one_mul_choose_eq n i)
  simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  unfold C
  linear_combination h
lemma triple (n i : ℕ) :
    C (n+3) (i+3) = C n i + 3*C n (i+1) + 3*C n (i+2) + C n (i+3) := by
  change C (n+1+1+1) (i+1+1+1) = _
  simp only [pas]
  ring
lemma nine : (9:R) = 0 := by decide
lemma block0 (n i : ℕ) :
    C (3*n) (3*i) = C n i ∧
    C (3*n) (3*i+1) = 3*((n:R)-i)*C n i ∧
    C (3*n) (3*i+2) = 3*((n:R)-i)*C n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [C]
    | succ i =>
      have h : ∀ j : ℕ, 0 < j → C 0 j = 0 := fun j hj => by
        simp [C,Nat.choose_eq_zero_of_lt hj]
      rw [mul_zero,h _ (by omega),h (i+1) (by omega),h _ (by omega),h _ (by omega)]
      simp
  | succ n ih =>
    rw [Nat.mul_succ]
    cases i with
    | zero =>
      obtain ⟨_,h1,h2⟩ := ih 0
      rw [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_succ, cz, cz]
      simp only [mul_zero,Nat.cast_zero,sub_zero,cz] at h1 h2
      have hl (m : ℕ) : C (m+3) 1 = 3 + C m 1 := by
        change C (m+1+1+1) (0+1) = _
        simp only [pas,cz]
        ring
      have hr (m : ℕ) : C (m+3) 2 = 3 + 3 * C m 1 + C m 2 := by
        change C (m+1+1+1) (0+1+1) = _
        simp only [pas,cz]
        ring
      rw [hl,hr,h1,h2]
      exact ⟨rfl, by ring, by linear_combination (n:R)*nine⟩
    | succ i =>
      obtain ⟨ha,hb,hc⟩ := ih i
      obtain ⟨hd,he,hf⟩ := ih (i+1)
      rw [Nat.mul_succ] at hd he hf ⊢
      have tt (j : ℕ) : C (3*n+3) (3*i+3+j) =
          C (3*n) (3*i+j) + 3*C (3*n) (3*i+j+1) +
          3*C (3*n) (3*i+j+2) + C (3*n) (3*i+3+j) := by
        rw [show 3*i+3+j = 3*i+j+3 from by omega, triple]
      rw [tt 0,tt 1,tt 2]
      simp only [Nat.add_zero, show 3*i+1+1 = 3*i+2 by omega,
        show 3*i+2+1 = 3*i+3 by omega,
        show 3*i+2+2 = 3*i+3+1 by omega]
      rw [ha,hb,hc,hd,he,hf,pas,Nat.cast_succ,Nat.cast_succ]
      refine ⟨?_,?_,?_⟩
      · linear_combination (2*((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-(i+1))*C n (i+1))*nine

lemma block1 (n i : ℕ) :
    C (3*n+1) (3*i) = (1+3*(i:R))*C n i ∧
    C (3*n+1) (3*i+1) = (1+3*((n:R)-i))*C n i ∧
    C (3*n+1) (3*i+2) = 6*((n:R)-i)*C n i := by
  obtain ⟨a,b,c⟩ := block0 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1) (3*j+2+1) = _
      rw [pas, (block0 n j).2.2, a, Nat.cast_succ]
      linear_combination 3 * cedge n j
  · rw [pas,a,b]; ring
  · change C (3*n+1) (3*i+1+1) = _
    rw [pas,b,c]; ring
lemma block2 (n i : ℕ) :
    C (3*n+2) (3*i) = C n i ∧
    C (3*n+2) (3*i+1) = (2+3*(n:R))*C n i ∧
    C (3*n+2) (3*i+2) = C n i := by
  obtain ⟨a,b,c⟩ := block1 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1+1) (3*j+2+1) = _
      rw [pas, (block1 n j).2.2, a, Nat.cast_succ]
      linear_combination 6 * cedge n j + ((j+1:R)*C n (j+1))*nine
  · change C (3*n+1+1) (3*i+1) = _
    rw [pas,a,b]; ring
  · change C (3*n+1+1) (3*i+1+1) = _
    rw [pas,b,c]
    linear_combination (((n:R)-i)*C n i)*nine

def W (n i : ℕ) := C n i ^ 5
def P (n i : ℕ) := ∑ j ∈ range i, W n j
def F (n : ℕ) := P n (n+1)
def a (m i t s : ℕ) : R :=
  if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 0 then 1+6*(i:R) else if s = 1 then 1+6*((m:R)-i) else 0)
  else if s = 1 then 5+6*(m:R) else 1
def H (m t : ℕ) : R := if t = 0 then 1 else if t = 1 then 2+6*(m:R) else 7+6*(m:R)
def L (m i t r : ℕ) : R :=
  if r = 0 then 0 else if r = 1 then a m i t 0 else a m i t 0 + a m i t 1

lemma six_mod (n : ℕ) : 6*(n:R) = 6*((n%3:ℕ):R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  linear_combination (-6)*h + (2*((n/3:ℕ):R))*nine

lemma a_mod (m i t s : ℕ) : a m i t s = a (m%3) (i%3) t s := by
  simp only [a,mul_sub,six_mod m,six_mod i]

lemma H_mod (m t : ℕ) : H m t = H (m%3) t := by
  simp only [H,six_mod m]

lemma L_mod (m i t s : ℕ) : L m i t s = L (m%3) (i%3) t s := by
  simp only [L, a_mod m i]

lemma weights (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    W (3*n+t) (3*i+s) = a n i t s * W n i := by
  have aux : ∀ x : R, (3*x)^5 = 0 ∧ (6*x)^5 = 0 ∧
      (1+3*x)^5 = 1+6*x ∧ (2+3*x)^5 = 5+6*x := by decide
  obtain ⟨ha,hb,hc⟩ := block0 n i
  obtain ⟨hd,he,hf⟩ := block1 n i
  obtain ⟨hg,hh,hi⟩ := block2 n i
  interval_cases t <;> interval_cases s <;>
    simp only [W, Nat.add_zero, ha, hb, hc, hd, he, hf, hg, hh, hi, mul_pow, a,
      (aux ((n:R)-i)).1,(aux ((n:R)-i)).2.1,(aux (i:R)).2.2.1,
      (aux ((n:R)-i)).2.2.1,(aux (n:R)).2.2.2] <;> simp

lemma rowsum (n m t : ℕ) (ht : t < 3) :
    P (3*n+t) (3*m) = H n t * P n m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3 = 3*m+1+1+1 from rfl]
    have h : a n m t 0 + a n m t 1 + a n m t 2 = H n t := by
      interval_cases t <;> simp [a,H] <;> ring
    unfold P at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show W (3*n+t) (3*m) = _ from weights n m t 0 ht (by decide),
        weights n m t 1 ht (by decide),show W (3*n+t) (3*m+1+1) = _ from
          weights n m t 2 ht (by decide)]
    linear_combination W n m * h

lemma partialSum (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    P (3*n+t) (3*i+r) = H n t * P n i + L n i t r * W n i := by
  have e (m j : ℕ) : P m (j+1) = P m j + W m j := sum_range_succ _ _
  have w : W (3*n+t) (3*i) = a n i t 0 * W n i := weights n i t 0 ht (by decide)
  interval_cases r
  · simp [rowsum n i t ht,L]
  · rw [e,rowsum n i t ht,w]; simp [L]
  · change P _ (3*i+1+1) = _
    rw [e,e,rowsum n i t ht,w,weights n i t 1 ht (by decide)]
    simp [L]; ring

lemma fullSum (n t : ℕ) (ht : t < 3) : F (3*n+t) = H n t * F n := by
  have h : P (3*n+t) (3*n+t+1) = P (3*n+t) (3*(n+1)) := by
    let m := 3*n+t
    have hh (j : ℕ) (hj : m < j) : P m (j+1) = P m j := by
      simp [P,sum_range_succ,W,C,Nat.choose_eq_zero_of_lt hj]
    have tail (j : ℕ) (hj : m+1 ≤ j) : P m (m+1) = P m j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact ih.trans (hh j hj).symm
    exact tail _ (by unfold m; omega)
  exact h.trans (rowsum n (n+1) t ht)

structure St where
  i : ℕ
  r : ℕ
  p : R
  b : R
  z : R
  d : R
  e : R
  deriving DecidableEq

def st (k : ℕ) : St :=
  ⟨k/3%3,k%3,P k (k/3),W k (k/3),W k (k/3+1),F (k/3),F (k/3+1)⟩

def go (s : St) (t : ℕ) : St :=
  ⟨s.r,t,H s.r t*s.p + L s.r s.i t s.r*s.b,
   a s.r s.i t s.r*s.b,
   if s.r = 2 then a s.r ((s.i+1)%3) t 0*s.z else a s.r s.i t (s.r+1)*s.b,
   H s.i s.r*s.d, if s.r = 2 then s.e else H s.i (s.r+1)*s.d⟩

lemma st_go (k t : ℕ) (ht : t < 3) : st (3*k+t) = go (st k) t := by
  let i := k/3
  let r := k%3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hk : 3*i+r = k := by unfold i r; omega
  have h1 : P (3*k+t) k = H r t * P k i + L r (i%3) t r * W k i := by
    have h := partialSum k i t r ht hr
    rw [hk, H_mod, L_mod] at h
    exact h
  have h2 : W (3*k+t) k = a r (i%3) t r * W k i := by
    have h := weights k i t r ht hr
    rw [hk,a_mod] at h
    exact h
  have h3 : W (3*k+t) (k+1) =
      if r = 2 then a r ((i%3+1)%3) t 0*W k (i+1) else a r (i%3) t (r+1)*W k i := by
    split
    · have h := weights k (i+1) t 0 ht (by decide)
      rw [show 3*(i+1)+0=k+1 by omega,a_mod,show (i+1)%3=(i%3+1)%3 by omega] at h
      exact h
    · have h := weights k i t (r+1) ht (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,a_mod] at h
      exact h
  have h4 : F k = H (i%3) r * F i := by
    have h := fullSum i r hr
    rw [hk,H_mod] at h
    exact h
  have h5 : F (k+1) = if r = 2 then F (i+1) else H (i%3) (r+1)*F i := by
    split
    · have h := fullSum (i+1) 0 (by decide)
      rw [show 3*(i+1)+0=k+1 by omega] at h
      simpa [H] using h
    · have h := fullSum i (r+1) (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,H_mod] at h
      exact h
  unfold st go
  simp only [show (3*k+t)/3=k by omega,show (3*k+t)%3=t by omega]
  rw [h1,h2,h3,h5,h4]

def delta (s : St) : R :=
  (s.p+s.b)*(s.e-s.d) - s.z*s.d
def test (s : St) : R := delta (go s 1)
lemma expand_test (k : ℕ) : test (st k) =
    P (3*k+1) (k+1)*F (k+1) - P (3*k+1) (k+2)*F k := by
  rw [test, ← st_go k 1 (by decide)]
  unfold delta st
  simp only [show (3*k+1)/3 = k by omega]
  have h (n j : ℕ) : P n (j+1) = P n j + W n j := sum_range_succ _ _
  rw [h _ (k+1),h _ k]
  ring

def Clear (s : St) : Prop :=
  s.p ≠ 0 ∧ s.b = 0 ∧ (s.r = 2 → s.z = 0)

instance (s : St) : Decidable (Clear s) := by unfold Clear; infer_instance

lemma times_nonzero (x y : R) (hx : x^6 = 1) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hy
  calc y = 1*y := (one_mul y).symm
       _ = x^5*(x*y) := by rw [←hx,pow_succ,mul_assoc]
       _ = 0 := by rw [h,mul_zero]

lemma H_unit (n t : ℕ) : (H n t)^6 = 1 := by
  have h : ∀ x : R, (2+6*x)^6 = 1 ∧ (7+6*x)^6 = 1 := by decide
  unfold H
  split
  · exact one_pow _
  · split
    · exact (h n).1
    · exact (h n).2

lemma clear_go (s : St) (hs : Clear s) (t : ℕ) :
    Clear (go s t) ∧ (go s t).z = 0 := by
  have hz : (go s t).z = 0 := by
    by_cases h : s.r = 2
    · simp [go,h,hs.2.2 h]
    · simp [go,h,hs.2.1]
  refine ⟨⟨?_,?_,fun _ => hz⟩,hz⟩
  · simpa [go,hs.2.1] using times_nonzero _ _ (H_unit s.r t) hs.1
  · simp [go,hs.2.1]

lemma full_three (k : ℕ) : (3:R)*F k = 3*2^k := by
  have h : ∀ x : R, 3*x^5 = 3*x := by decide
  change 3*(∑ i ∈ range (k+1), C k i ^ 5) = _
  rw [mul_sum]
  simp only [h,←mul_sum,C,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

lemma diff_unit (k : ℕ) : (F (k+1)-F k)^6 = 1 := by
  have h : (3:R)*(F (k+1)-F k) = 3*2^k := by
    rw [mul_sub,full_three,full_three,pow_succ]; ring
  have hh : (3:R)*2^k ≠ 0 := by
    clear h
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,←mul_assoc,mul_comm]
      exact times_nonzero _ _ (by decide) ih
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ (h ▸ hh)

lemma clear_test (k : ℕ) (hs : Clear (st k)) : test (st k) ≠ 0 := by
  obtain ⟨⟨hp,hb,_⟩,hz⟩ := clear_go _ hs 1
  have h : (go (st k) 1).e - (go (st k) 1).d = F (k+1) - F k := by
    rw [←st_go _ _ (by decide)]
    simp only [st,show (3*k+1)/3=k by omega]
  unfold test delta
  rw [hb,hz,add_zero,zero_mul,sub_zero,h,mul_comm]
  exact times_nonzero _ _ (diff_unit k) hp

def active : List St :=
  [⟨1,1,1,7,0,2,7⟩, ⟨1,2,1,2,1,2,7⟩, ⟨2,2,0,1,5,7,2⟩,
   ⟨1,1,3,7,0,7,8⟩, ⟨1,2,2,5,7,7,8⟩, ⟨2,2,1,2,1,8,7⟩,
   ⟨1,1,1,7,0,2,1⟩, ⟨1,2,1,5,7,2,1⟩, ⟨2,2,2,5,7,1,8⟩,
   ⟨2,2,1,5,7,8,1⟩]

lemma base_go (s : St) (hs : s = st 1 ∨ s = st 2) (t : ℕ) (ht : t < 3) :
    Clear (go s t) ∨ go s t ∈ active := by
  rcases hs with rfl | rfl <;> interval_cases t <;> decide

lemma active_go (s : St) (hs : s ∈ active) (t : ℕ) (ht : t < 3) :
    Clear (go s t) ∨ go s t ∈ active := by
  interval_cases t <;> revert s <;> decide +kernel

lemma active_test (s : St) (hs : s ∈ active) : test s ≠ 0 := by
  revert s
  decide +kernel

lemma reach (k : ℕ) (hk : 3 ≤ k) : Clear (st k) ∨ st k ∈ active := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let n := k / 3
    let t := k % 3
    have ht : t < 3 := Nat.mod_lt _ (by decide)
    have h : st k = go (st n) t := by
      rw [← st_go _ _ ht, show 3*n+t=k by unfold n t; omega]
    rw [h]
    by_cases hn : n < 3
    · apply base_go _ _ _ ht
      rcases (show n=1 ∨ n=2 by unfold n at *; omega) with hn | hn
      · exact Or.inl (congrArg st hn)
      · exact Or.inr (congrArg st hn)
    rcases ih n (by unfold n; omega) (by omega) with hs | hs
    · exact Or.inl (clear_go _ hs t).1
    · exact active_go _ hs _ ht

lemma test_ne (k : ℕ) (hk : 1 ≤ k) (hne : k ≠ 2) : test (st k) ≠ 0 := by
  by_cases h : k=1
  · subst k; decide
  rcases reach k (by omega) with hc | hc
  · exact clear_test k hc
  · exact active_test _ hc

end GPBoundaryNine

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro k hk hne
  have h := GPBoundaryNine.test_ne k hk hne
  rw [GPBoundaryNine.expand_test, Ne, sub_eq_zero] at h
  exact h
