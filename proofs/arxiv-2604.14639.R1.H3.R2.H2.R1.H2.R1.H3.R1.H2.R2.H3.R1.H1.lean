import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1
import Mathlib

/-!
# Ternary prefix constraints on all remaining odd exponents

The Pascal block calculation and the prefix-state construction generalize
our mod-nine proof of the fifth-power branch H1 in PR #363007.
Here both the seventh power and the cube are needed. The new feature
is lifting an exact signed zero to every odd exponent, even when the
initial congruence gives no information modulo nine.
-/

open Finset

namespace OddTernary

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

def expn (q : Bool) : ℕ := if q then 7 else 3
def alpha (q : Bool) : R := if q then 3 else 0
def beta (q : Bool) : R := if q then 2 else 8

variable (q : Bool)

def W (n i : ℕ) := C n i ^ expn q
def P (n i : ℕ) := ∑ j ∈ range i, W q n j
def F (n : ℕ) := P q n (n+1)
def a (m i t s : ℕ) : R :=
  if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 0 then 1+alpha q*(i:R) else if s = 1 then 1+alpha q*((m:R)-i) else 0)
  else if s = 1 then beta q+alpha q*(m:R) else 1
def H (m t : ℕ) : R := if t = 0 then 1 else if t = 1 then 2+alpha q*(m:R) else 2+beta q+alpha q*(m:R)
def L (m i t r : ℕ) : R :=
  if r = 0 then 0 else if r = 1 then a q m i t 0 else a q m i t 0 + a q m i t 1

lemma six_mod (n : ℕ) : alpha q*(n:R) = alpha q*((n%3:ℕ):R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  cases q
  · simp [alpha]
  · change 3*(n:R) = 3*((n%3:ℕ):R)
    linear_combination (-3)*h + ((n/3:ℕ):R)*nine

lemma a_mod (m i t s : ℕ) : a q m i t s = a q (m%3) (i%3) t s := by
  simp only [a,mul_sub,six_mod q m,six_mod q i]

lemma H_mod (m t : ℕ) : H q m t = H q (m%3) t := by
  simp only [H,six_mod q m]

lemma L_mod (m i t s : ℕ) : L q m i t s = L q (m%3) (i%3) t s := by
  simp only [L, a_mod q m i]

lemma weights (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    W q (3*n+t) (3*i+s) = a q n i t s * W q n i := by
  have aux : ∀ x : R, (3*x)^(expn q) = 0 ∧ (6*x)^(expn q) = 0 ∧
      (1+3*x)^(expn q) = 1+alpha q*x ∧ (2+3*x)^(expn q) = beta q+alpha q*x := by cases q <;> decide
  obtain ⟨ha,hb,hc⟩ := block0 n i
  obtain ⟨hd,he,hf⟩ := block1 n i
  obtain ⟨hg,hh,hi⟩ := block2 n i
  interval_cases t <;> interval_cases s <;>
    simp only [W, Nat.add_zero, ha, hb, hc, hd, he, hf, hg, hh, hi, mul_pow, a,
      (aux ((n:R)-i)).1,(aux ((n:R)-i)).2.1,(aux (i:R)).2.2.1,
      (aux ((n:R)-i)).2.2.1,(aux (n:R)).2.2.2] <;> simp

lemma rowsum (n m t : ℕ) (ht : t < 3) :
    P q (3*n+t) (3*m) = H q n t * P q n m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3 = 3*m+1+1+1 from rfl]
    have h : a q n m t 0 + a q n m t 1 + a q n m t 2 = H q n t := by
      interval_cases t <;> simp [a,H] <;> ring
    unfold P at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show W q (3*n+t) (3*m) = _ from weights q n m t 0 ht (by decide),
        weights q n m t 1 ht (by decide),show W q (3*n+t) (3*m+1+1) = _ from
          weights q n m t 2 ht (by decide)]
    linear_combination W q n m * h

lemma partialSum (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    P q (3*n+t) (3*i+r) = H q n t * P q n i + L q n i t r * W q n i := by
  have e (m j : ℕ) : P q m (j+1) = P q m j + W q m j := sum_range_succ _ _
  have w : W q (3*n+t) (3*i) = a q n i t 0 * W q n i := weights q n i t 0 ht (by decide)
  interval_cases r
  · simp [rowsum q n i t ht,L]
  · rw [e,rowsum q n i t ht,w]; simp [L]
  · change P q _ (3*i+1+1) = _
    rw [e,e,rowsum q n i t ht,w,weights q n i t 1 ht (by decide)]
    simp [L]; ring

lemma fullSum (n t : ℕ) (ht : t < 3) : F q (3*n+t) = H q n t * F q n := by
  have h : P q (3*n+t) (3*n+t+1) = P q (3*n+t) (3*(n+1)) := by
    let m := 3*n+t
    have hh (j : ℕ) (hj : m < j) : P q m (j+1) = P q m j := by
      cases q <;> simp [P,sum_range_succ,W,C,Nat.choose_eq_zero_of_lt hj,expn]
    have tail (j : ℕ) (hj : m+1 ≤ j) : P q m (m+1) = P q m j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact ih.trans (hh j hj).symm
    exact tail _ (by unfold m; omega)
  exact h.trans (rowsum q n (n+1) t ht)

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
  ⟨k/3%3,k%3,P q k (k/3),W q k (k/3),W q k (k/3+1),F q (k/3),F q (k/3+1)⟩

def go (s : St) (t : ℕ) : St :=
  ⟨s.r,t,H q s.r t*s.p + L q s.r s.i t s.r*s.b,
   a q s.r s.i t s.r*s.b,
   if s.r = 2 then a q s.r ((s.i+1)%3) t 0*s.z else a q s.r s.i t (s.r+1)*s.b,
   H q s.i s.r*s.d, if s.r = 2 then s.e else H q s.i (s.r+1)*s.d⟩

lemma st_go (k t : ℕ) (ht : t < 3) : st q (3*k+t) = go q (st q k) t := by
  let i := k/3
  let r := k%3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hk : 3*i+r = k := by unfold i r; omega
  have h1 : P q (3*k+t) k = H q r t * P q k i + L q r (i%3) t r * W q k i := by
    have h := partialSum q k i t r ht hr
    rw [hk, H_mod, L_mod] at h
    exact h
  have h2 : W q (3*k+t) k = a q r (i%3) t r * W q k i := by
    have h := weights q k i t r ht hr
    rw [hk,a_mod] at h
    exact h
  have h3 : W q (3*k+t) (k+1) =
      if r = 2 then a q r ((i%3+1)%3) t 0*W q k (i+1) else a q r (i%3) t (r+1)*W q k i := by
    split
    · have h := weights q k (i+1) t 0 ht (by decide)
      rw [show 3*(i+1)+0=k+1 by omega,a_mod,show (i+1)%3=(i%3+1)%3 by omega] at h
      exact h
    · have h := weights q k i t (r+1) ht (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,a_mod] at h
      exact h
  have h4 : F q k = H q (i%3) r * F q i := by
    have h := fullSum q i r hr
    rw [hk,H_mod] at h
    exact h
  have h5 : F q (k+1) = if r = 2 then F q (i+1) else H q (i%3) (r+1)*F q i := by
    split
    · have h := fullSum q (i+1) 0 (by decide)
      rw [show 3*(i+1)+0=k+1 by omega] at h
      simpa [H] using h
    · have h := fullSum q i (r+1) (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,H_mod] at h
      exact h
  unfold st go
  simp only [show (3*k+t)/3=k by omega,show (3*k+t)%3=t by omega]
  rw [h1,h2,h3,h5,h4]

def delta (s : St) : R :=
  (s.p+s.b)*(s.e-s.d) - s.z*s.d
def test (s : St) : R := delta (go q s 1)
lemma expand_test (k : ℕ) : test q (st q k) =
    P q (3*k+1) (k+1)*F q (k+1) - P q (3*k+1) (k+2)*F q k := by
  rw [test, ← st_go q k 1 (by decide)]
  unfold delta st
  simp only [show (3*k+1)/3 = k by omega]
  have h (n j : ℕ) : P q n (j+1) = P q n j + W q n j := sum_range_succ _ _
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

lemma H_unit (n t : ℕ) : (H q n t)^6 = 1 := by
  have h : ∀ x : R, (2+alpha q*x)^6 = 1 ∧ (2+beta q+alpha q*x)^6 = 1 := by cases q <;> decide
  unfold H
  split
  · exact one_pow _
  · split
    · exact (h n).1
    · exact (h n).2

lemma clear_go (s : St) (hs : Clear s) (t : ℕ) :
    Clear (go q s t) ∧ (go q s t).z = 0 := by
  have hz : (go q s t).z = 0 := by
    by_cases h : s.r = 2
    · simp [go,h,hs.2.2 h]
    · simp [go,h,hs.2.1]
  refine ⟨⟨?_,?_,fun _ => hz⟩,hz⟩
  · simpa [go,hs.2.1] using times_nonzero _ _ (H_unit q s.r t) hs.1
  · simp [go,hs.2.1]

lemma full_three (k : ℕ) : (3:R)*F q k = 3*2^k := by
  have h : ∀ x : R, 3*x^(expn q) = 3*x := by cases q <;> decide
  change 3*(∑ i ∈ range (k+1), C k i ^ (expn q)) = _
  rw [mul_sum]
  simp only [h,←mul_sum,C,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

lemma diff_unit (k : ℕ) : (F q (k+1)-F q k)^6 = 1 := by
  have h : (3:R)*(F q (k+1)-F q k) = 3*2^k := by
    rw [mul_sub,full_three,full_three,pow_succ]; ring
  have hh : (3:R)*2^k ≠ 0 := by
    clear h
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,←mul_assoc,mul_comm]
      exact times_nonzero _ _ (by decide) ih
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ (h ▸ hh)

lemma clear_test (k : ℕ) (hs : Clear (st q k)) : test q (st q k) ≠ 0 := by
  obtain ⟨⟨hp,hb,_⟩,hz⟩ := clear_go q _ hs 1
  have h : (go q (st q k) 1).e - (go q (st q k) 1).d = F q (k+1) - F q k := by
    rw [←st_go q _ _ (by decide)]
    simp only [st,show (3*k+1)/3=k by omega]
  unfold test delta
  rw [hb,hz,add_zero,zero_mul,sub_zero,h,mul_comm]
  exact times_nonzero _ _ (diff_unit q k) hp

end OddTernary

open Finset
namespace OddTernary

def heads (q : Bool) : List (ℕ × St) :=
  if q then
    [⟨1,⟨0,1,0,1,1,1,2⟩⟩,
     ⟨2,⟨1,1,1,4,0,2,4⟩⟩,
     ⟨3,⟨1,1,3,4,0,1,5⟩⟩,
     ⟨4,⟨1,1,4,4,0,5,7⟩⟩,
     ⟨5,⟨1,1,0,4,0,7,8⟩⟩,
     ⟨0,⟨1,1,7,4,0,8,4⟩⟩,
     ⟨1,⟨1,1,6,4,0,4,2⟩⟩,
     ⟨2,⟨1,1,1,4,0,2,1⟩⟩]
  else
    [⟨1,⟨0,1,0,1,1,1,2⟩⟩,
     ⟨2,⟨1,1,1,1,0,2,1⟩⟩,
     ⟨3,⟨1,1,3,1,0,4,2⟩⟩,
     ⟨4,⟨1,1,7,1,0,8,4⟩⟩,
     ⟨5,⟨1,1,6,1,0,7,8⟩⟩,
     ⟨0,⟨1,1,4,1,0,5,7⟩⟩,
     ⟨1,⟨1,1,0,1,0,1,5⟩⟩]

def active (q : Bool) : List St :=
  if q then
    [⟨0,2,0,1,2,1,2⟩,
     ⟨1,2,1,5,1,2,4⟩,
     ⟨1,2,2,2,4,1,5⟩,
     ⟨1,2,5,2,4,7,8⟩,
     ⟨1,2,4,2,4,8,4⟩,
     ⟨1,2,8,2,4,4,2⟩,
     ⟨1,2,1,2,4,2,1⟩,
     ⟨2,2,0,1,2,4,2⟩,
     ⟨2,2,1,5,1,5,4⟩,
     ⟨2,2,2,2,4,7,5⟩,
     ⟨2,2,5,2,4,4,8⟩,
     ⟨2,2,4,2,4,2,4⟩,
     ⟨2,2,8,2,4,1,2⟩,
     ⟨2,2,1,2,4,5,1⟩]
  else
    [⟨0,2,0,1,8,1,2⟩,
     ⟨1,2,2,8,1,4,2⟩,
     ⟨1,2,4,8,1,8,4⟩,
     ⟨1,2,8,8,1,7,8⟩,
     ⟨1,2,7,8,1,5,7⟩,
     ⟨1,2,5,8,1,1,5⟩,
     ⟨2,2,0,1,8,1,2⟩,
     ⟨2,2,2,8,1,4,2⟩,
     ⟨2,2,4,8,1,8,4⟩,
     ⟨2,2,8,8,1,7,8⟩,
     ⟨2,2,7,8,1,5,7⟩,
     ⟨2,2,5,8,1,1,5⟩]

def target (q : Bool) : ℕ := if q then 3 else 1

lemma head_go (q : Bool) (x : ℕ × St) (hx : x ∈ heads q) :
    Clear (go q x.2 0) ∧ (((x.1+1)%6,go q x.2 1) ∈ heads q) ∧
    (go q x.2 2 ∈ active q ∨ x.1 = target q) ∧ test q x.2 ≠ 0 := by
  cases q <;> revert x <;> decide +kernel

lemma active_go (q : Bool) (s : St) (hs : s ∈ active q) (t : ℕ) (ht : t < 3) :
    Clear (go q s t) ∨ go q s t ∈ active q := by
  cases q <;> interval_cases t <;> revert s <;> decide +kernel

lemma active_test (q : Bool) (s : St) (hs : s ∈ active q) : test q s ≠ 0 := by
  cases q <;> revert s <;> decide +kernel

/-- The ternary expansion of k starts with s ones followed by a two. -/
def front (s k : ℕ) : Prop :=
  ∃ u d : ℕ, 2*u+1=3^s ∧ (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

lemma front_step {s k t : ℕ} (h : front s k) (ht : t < 3) : front s (3*k+t) := by
  obtain ⟨u,d,hu,hl,hr⟩ := h
  refine ⟨u,d+1,hu,?_,?_⟩ <;> rw [pow_succ, ← mul_assoc] <;> omega

def reaches (q : Bool) (k : ℕ) : Prop :=
  Clear (st q k) ∨ st q k ∈ active q ∨
    (∃ s : ℕ, 2*k+1=3^s ∧ (s%6, st q k) ∈ heads q) ∨
    (∃ s : ℕ, s%6=target q ∧ front s k)

lemma reaches_step (q : Bool) {k t : ℕ} (hk : reaches q k) (ht : t < 3) :
    reaches q (3*k+t) := by
  unfold reaches
  rw [st_go q k t ht]
  rcases hk with hc|ha|⟨s,hs,hp⟩|⟨s,hs,hp⟩
  · exact Or.inl (clear_go q _ hc t).1
  · exact (active_go q _ ha _ ht).imp_right Or.inl
  · obtain ⟨h₀,h₁,h₂,_⟩ := head_go q (s%6, st q k) hp
    interval_cases t
    · exact Or.inl h₀
    · refine Or.inr (Or.inr (Or.inl ⟨s+1,?_,?_⟩))
      · rw [pow_succ, ← hs]
        omega
      · rw [show (s+1)%6 = (s%6+1)%6 by omega]
        exact h₁
    · rcases h₂ with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨s,h,k,0,hs,by simp,by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s,hs,front_step hp ht⟩))

lemma reach (q : Bool) (k : ℕ) (hk : 1 ≤ k) : reaches q k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 3
    · interval_cases k
      · exact Or.inr (Or.inr (Or.inl ⟨1,by decide,by cases q <;> decide⟩))
      · exact Or.inr (Or.inl (by cases q <;> decide))
    have h' := reaches_step q (ih (k/3) (by omega) (by omega))
      (show k%3 < 3 by omega)
    rwa [show 3*(k/3)+k%3=k by omega] at h'

lemma test_zero (q : Bool) (k : ℕ) (hk : 1 ≤ k) (h : test q (st q k) = 0) :
    ∃ s : ℕ, s%6=target q ∧ front s k := by
  rcases reach q k hk with hc|ha|⟨s,hs,hp⟩|h'
  · exact False.elim (clear_test q k hc h)
  · exact False.elim (active_test q _ ha h)
  · exact False.elim ((head_go q (s%6, st q k) hp).2.2.2 h)
  · exact h'

/-- Signed projection of a binomial coefficient, retaining its exact integer
sum, as well as a mod-nine representative for derivative information. -/
def chi (x : R) : ℤ := if x^3 = 1 then 1 else if x^3 = -1 then -1 else 0
lemma chi_mul (x y : R) : chi (x*y) = chi x * chi y := by
  revert x y
  decide
lemma chi_pow (x : R) : chi (x^7) = chi x := by revert x; decide

def V (n i : ℕ) : ℤ := chi (C n i)
def T (n i : ℕ) : ℤ := ∑ j ∈ range i, V n j
def digit (t s : ℕ) : ℤ := if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 2 then 0 else 1)
  else if s = 1 then -1 else 1
def fullDigit (t : ℕ) : ℤ := if t = 1 then 2 else 1
def before (t r : ℕ) : ℤ :=
  if r = 0 then 0 else if r = 1 then digit t 0 else digit t 0 + digit t 1
lemma weight_sign (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    V (3*n+t) (3*i+s) = digit t s * V n i := by
  have hw := weights true n i t s ht hs
  have hh := congrArg chi hw
  rw [chi_mul] at hh
  simp only [W, expn, if_true, chi_pow] at hh
  have ha : chi (a true n i t s) = digit t s := by
    rw [a_mod]
    generalize hn : n%3 = u
    generalize hi : i%3 = v
    have hu : u < 3 := by omega
    have hv : v < 3 := by omega
    interval_cases u <;> interval_cases v <;> interval_cases t <;> interval_cases s <;> decide
  rw [ha] at hh
  exact hh

lemma sign_group (n m t : ℕ) (ht : t < 3) :
    T (3*n+t) (3*m) = fullDigit t * T n m := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [Nat.mul_succ, show 3*m+3 = 3*m+1+1+1 by omega]
    have h : digit t 0 + digit t 1 + digit t 2 = fullDigit t := by
      interval_cases t <;> decide
    unfold T at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show V (3*n+t) (3*m) = _ from weight_sign n m t 0 ht (by decide),
        weight_sign n m t 1 ht (by decide),show V (3*n+t) (3*m+1+1) = _ from
          weight_sign n m t 2 ht (by decide)]
    linear_combination V n m * h

lemma sign_partial (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    T (3*n+t) (3*i+r) = fullDigit t * T n i + before t r * V n i := by
  have e (m j : ℕ) : T m (j+1) = T m j + V m j := sum_range_succ _ _
  have w : V (3*n+t) (3*i) = digit t 0 * V n i := weight_sign n i t 0 ht (by decide)
  interval_cases r
  · simp [sign_group n i t ht,before]
  · rw [e,sign_group n i t ht,w]; simp [before]
  · change T _ (3*i+1+1) = _
    rw [e,e,sign_group n i t ht,w,weight_sign n i t 1 ht (by decide)]
    simp [before]; ring

lemma sign_go (k t : ℕ) (ht : t < 3) :
    T (3*k+t) ((3*k+t)/3) = fullDigit t * T k (k/3) + before t (k%3) * V k (k/3) ∧
    V (3*k+t) ((3*k+t)/3) = digit t (k%3) * V k (k/3) := by
  rw [show (3*k+t)/3=k by omega]
  have h := sign_partial k (k/3) t (k%3) ht (by omega)
  have h' := weight_sign k (k/3) t (k%3) ht (by omega)
  rw [show 3*(k/3)+k%3=k by omega] at h h'
  exact ⟨h,h'⟩

end OddTernary

open Finset
namespace OddTernary

/-- States beginning with a single ternary one followed only by twos. -/
def Strip (k : ℕ) : Prop := Odd k ∧ k%3=2 ∧ (st true k).p=1 ∧
  (st true k).b=5 ∧ T k (k/3)=1 ∧ V k (k/3) = -1

/-- After the first incompatible digit, the signed sum vanishes exactly
but the seventh power prefix is nonzero modulo nine. -/
def Vanish (k : ℕ) : Prop := Clear (st true k) ∧ T k (k/3)=0 ∧ V k (k/3)=0

lemma strip_mod (s : St) (hi : s.i < 3) (hr : s.r=2) (hp : s.p=1) (hb : s.b=5) :
    Clear (go true s 0) ∧ Clear (go true s 1) ∧
    (go true s 2).p=1 ∧ (go true s 2).b=5 := by
  simp only [Clear, go, hr, hp, hb]
  generalize s.i = i at hi ⊢
  generalize s.z = z
  interval_cases i <;> revert z <;> decide

lemma strip_step {k t : ℕ} (h : Strip k) (ht : t < 3) :
    Strip (3*k+t) ∨ Vanish (3*k+t) := by
  obtain ⟨ho,hr,hp,hb,hT,hV⟩ := h
  have hv := sign_go k t ht
  rw [hr,hT,hV] at hv
  obtain ⟨h₀,h₁,h₂,h₃⟩ := strip_mod (st true k) (Nat.mod_lt _ (by decide)) hr hp hb
  interval_cases t
  · right
    refine ⟨?_,?_,?_⟩
    · rw [st_go _ _ _ (by decide)]
      exact h₀
    · exact hv.1.trans (by decide)
    · exact hv.2.trans (by decide)
  · right
    refine ⟨?_,?_,?_⟩
    · rw [st_go _ _ _ (by decide)]
      exact h₁
    · exact hv.1.trans (by decide)
    · exact hv.2.trans (by decide)
  · left
    unfold Strip
    rw [st_go _ _ _ (by decide)]
    obtain ⟨j,hj⟩ := ho
    exact ⟨⟨3*j+2,by omega⟩,by omega,h₂,h₃,hv.1.trans (by decide),hv.2.trans (by decide)⟩

lemma vanish_step {k t : ℕ} (h : Vanish k) (ht : t < 3) : Vanish (3*k+t) := by
  obtain ⟨hc,hT,hV⟩ := h
  have hv := sign_go k t ht
  simp only [hT,hV,mul_zero,add_zero] at hv
  exact ⟨by rw [st_go _ _ _ ht]; exact (clear_go true _ hc t).1, hv⟩

lemma strip_range (d k : ℕ) (hl : 5*3^d ≤ k) (hr : k < 6*3^d) : Strip k ∨ Vanish k := by
  induction d generalizing k with
  | zero =>
    have : k=5 := by norm_num at hl hr; omega
    subst k
    left
    exact ⟨⟨2,by decide⟩,by decide,by decide,by decide,by decide,by decide⟩
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at hl hr
    have h := ih (k/3) (by omega) (by omega)
    rw [show k = 3*(k/3)+k%3 by omega]
    rcases h with h|h
    · exact strip_step h (by omega)
    · exact Or.inr (vanish_step h (by omega))

lemma vanish_of_prefix {k : ℕ} (he : Even k) (hf : front 1 k) : Vanish k := by
  obtain ⟨u,d,hu,hl,hr⟩ := hf
  have : u=1 := by norm_num at hu; omega
  subst u
  exact (strip_range d k hl hr).resolve_left (fun hs => (Nat.not_even_iff_odd.mpr hs.1) he)

lemma vanish_data {k : ℕ} (hv : Vanish k) :
    T (3*k+1) (k+1) = 0 ∧ P true (3*k+1) (k+1) ≠ 0 ∧
      W true (3*k+1) (k+1)=0 := by
  obtain ⟨hc,hT,hV⟩ := hv
  have ht := (vanish_step (k:=k) (t:=1) ⟨hc,hT,hV⟩ (by decide)).2
  rw [show (3*k+1)/3=k by omega] at ht
  have ha := clear_go true _ hc 1
  rw [← st_go _ _ _ (by decide)] at ha
  simp only [Clear,st,show (3*k+1)/3=k by omega] at ha
  rw [show T (3*k+1) (k+1) = T (3*k+1) k + V (3*k+1) k from sum_range_succ _ _,
    ht.1, ht.2, add_zero, show P true (3*k+1) (k+1) =
      P true (3*k+1) k + W true (3*k+1) k from sum_range_succ _ _, ha.1.2.1, add_zero]
  exact ⟨rfl,ha.1.1,ha.2⟩

lemma chi_fact (x : R) :
    (chi x = 0 ∧ 3*x = 0) ∨
    ((chi x)^2 = 1 ∧ x^7 = x ∧ 3*(x^7-(chi x:R)) = 0 ∧
       (x^7-(chi x:R))*(x^2-1) = 0 ∧
       (chi x:R)*(x^2-1) = 2*(x^7-(chi x:R))) := by
  revert x
  decide

lemma unit_base {x : R} (hs : (chi x)^2=1) {u : ℕ} (hu : Odd u) :
    x^u = (chi x:R) + u*(x^7-(chi x:R)) := by
  obtain ⟨j,rfl⟩ := hu
  rcases chi_fact x with hz|⟨_,hx,_,hm,ha⟩
  · simp [hz.1] at hs
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, ih, Nat.cast_add (2*j+1) 2, Nat.cast_ofNat]
    linear_combination ha + (↑(2*j+1):R)*hm

lemma unit_lift (x : ℤ) {u : ℕ} (hu : Odd u) (v : ℕ) (hs : (chi (x:R))^2 = 1) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  have hd : (3:ℤ) ∣ x^7-chi (x:R) := by
    have hz : (9:ℤ) ∣ 3*(x^7-chi (x:R)) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rcases chi_fact (x:R) with ht|ht
      · simp [ht.1] at hs
      exact ht.2.2.1
    omega
  induction v with
  | zero =>
    have hz : (9:ℤ) ∣ x^u - (chi (x:R) + (u:ℤ)*(x^7-chi (x:R))) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (unit_base hs hu)
    obtain ⟨b,hb⟩ := hz
    refine ⟨b,?_⟩
    simp only [pow_zero, one_mul]
    linarith only [hb]
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := hd
    let w := (u:ℤ)*d+3*b
    refine ⟨b + chi (x:R)*(3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, hd, pow_succ (3:ℤ)]
    unfold w
    linear_combination (chi (x:R)+9*(3:ℤ)^v*((u:ℤ)*d+3*b))*hs

lemma lift_size {l : ℕ} (hl : 4 ≤ l) (v : ℕ) (hv : 3^v ∣ l) :
    v+2 ≤ l := by
  by_cases hz : v = 0
  · omega
  have hv' : 1 ≤ v := by omega
  have hp : ∀ n : ℕ, 1 ≤ n → n+2 ≤ 3^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  exact le_trans (hp v hv') (Nat.le_of_dvd (by omega) hv)

/-- With l=3^v u, only the signed coefficient and its mod-nine first-order
term survive modulo 3^(v+2). The witness records the exact discarded multiple. -/
lemma full_lift (x : ℤ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  rcases chi_fact (x:R) with ⟨hz,hx⟩|hs
  · have hd : (3:ℤ) ∣ x := by
      have h9 : (9:ℤ) ∣ 3*x := by
        rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hx
      omega
    have hv := lift_size hl v (dvd_mul_right _ _)
    obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^(3^v*u) :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^7 :=
      (pow_dvd_pow _ (by decide : 2 ≤ (7:ℕ))).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a-(u:ℤ)*b,?_⟩
    rw [hz,ha,hb,pow_add]
    ring
  · exact unit_lift x hu v hs.1

def J (n j l : ℕ) : ℤ := ∑ i ∈ range j, (n.choose i : ℤ)^l
def Tie (l k : ℕ) : Prop :=
  J (3*k+1) (k+1) l * J (k+1) (k+2) l = J (3*k+1) (k+2) l * J k (k+1) l

lemma liftJ (n j : ℕ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, J n j (3^v*u) = T n j + (3:ℤ)^v *
      ((u:ℤ)*(J n j 7 - T n j)+9*b) := by
  induction j with
  | zero => exact ⟨0,by simp [J,T]⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := full_lift (n.choose j : ℤ) hu hl
    unfold J T at hb ⊢
    simp only [V,C,Int.cast_natCast] at hb hd ⊢
    refine ⟨b+d,?_⟩
    simp only [sum_range_succ,hb,hd]
    ring

lemma exp_mod (q : Bool) (l : ℕ) (hl : 4 ≤ l) (hm : l%6=(expn q)%6) (x : R) :
    x^l = x^(expn q) := by
  have he : ∃ d : ℕ, l = expn q + 6*d := by
    cases q
    · simp [expn] at hm ⊢; exact ⟨l/6,by omega⟩
    · simp [expn] at hm ⊢; exact ⟨l/6-1,by omega⟩
  obtain ⟨d,rfl⟩ := he
  clear hl hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show expn q + 6*(d+1) = expn q + 6*d+6 by omega,pow_add,ih,←pow_add]
    exact (show ∀ q : Bool, ∀ y : R, y^(expn q+6)=y^(expn q) by decide) q x

lemma J_mod (q : Bool) {l : ℕ} (hl : 4 ≤ l) (hm : l%6=(expn q)%6) (n j : ℕ) :
    (J n j l : R) = P q n j := by
  simp only [J,P,W,C,Int.cast_sum,Int.cast_pow,Int.cast_natCast,exp_mod q l hl hm]

lemma J7_mod (n j : ℕ) : (J n j 7 : R) = P true n j := J_mod true (by decide) (by decide) n j

lemma tie_front (q : Bool) {l k : ℕ} (hl : 4 ≤ l) (hk : 1 ≤ k)
    (hm : l%6=(expn q)%6) (h : Tie l k) :
    ∃ s : ℕ, s%6=target q ∧ front s k := by
  apply test_zero q k hk
  rw [expand_test, sub_eq_zero]
  unfold Tie at h
  have h' := congrArg (fun a : ℤ => (a:R)) h
  simp only [Int.cast_mul,J_mod q hl hm] at h'
  exact h'

lemma unit_mod {u : ℕ} (hu : ¬3 ∣ u) : (u:R)^6 = 1 := by
  have ht : (3:R)*(u:R) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3) (R:=R), ← Nat.cast_mul,
      Ne, ZMod.natCast_eq_zero_iff]
    change ¬ (9:ℕ) ∣ 3*u
    rintro ⟨j,hj⟩
    exact hu ⟨j,by omega⟩
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ ht

lemma no_front_one {l k : ℕ} (hl : 4 ≤ l) (hm : l%6=3) (he : Even k)
    (hf : front 1 k) (h : Tie l k) : False := by
  obtain ⟨hT,hP,hW⟩ := vanish_data (vanish_of_prefix he hf)
  obtain ⟨v,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=l) (by omega) 3 (by decide)
  have ho : Odd u := by
    by_contra h'
    have he' := Nat.not_odd_iff_even.mp h'
    have he'' := he'.mul_left (3^v)
    obtain ⟨j,hj⟩ := he''
    omega
  obtain ⟨a,ha⟩ := liftJ (3*k+1) (k+1) ho hl
  have hT' : T (3*k+1) (k+2) = 0 := by
    have hw : V (3*k+1) (k+1) = 0 := by
      have hz := congrArg chi hW
      simp only [W,expn,if_true,chi_pow] at hz
      exact hz.trans (by decide)
    rw [show T (3*k+1) (k+2) = T (3*k+1) (k+1) + V (3*k+1) (k+1)
      from sum_range_succ _ _,hT,hw,add_zero]
  obtain ⟨b,hb⟩ := liftJ (3*k+1) (k+2) ho hl
  rw [hT,zero_add,sub_zero] at ha
  rw [hT',zero_add,sub_zero] at hb
  unfold Tie at h
  rw [ha,hb,mul_assoc,mul_assoc] at h
  have hc := mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) h
  have hd := congrArg (fun x : ℤ => (x:R)) hc
  have hm' : (3^v*u)%6=(expn false)%6 := hm
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,nine,
    zero_mul,add_zero,J7_mod,J_mod false hl hm'] at hd
  have hp : P true (3*k+1) (k+2) = P true (3*k+1) (k+1) := by
    rw [show P true (3*k+1) (k+2)=P true (3*k+1) (k+1)+W true (3*k+1) (k+1)
      from sum_range_succ _ _,hW,add_zero]
  rw [hp] at hd
  have hi := times_nonzero _ _ (unit_mod hu) hP
  apply times_nonzero _ _ (diff_unit false k) hi
  unfold F
  rw [sub_mul, mul_comm _ ((u:R)*_), mul_comm (P false k (k+1)), sub_eq_zero]
  exact hd

/-- A tie in either residual odd-power class requires the indicated initial
ternary run of ones and a two. In binary notation no restriction is imposed. -/
theorem necessary (l k : ℕ) (hl : 4 ≤ l) (hk : 2 ≤ k) (he : Even k)
    (ho : Odd l) (h5 : l%6 ≠ 5)
    (ht : (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)) :
    ∃ s u d : ℕ, 3 ≤ s ∧ s%6 + l%6 = 4 ∧ 2*u+1 = 3^s ∧
      (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d := by
  have h : Tie l k := by
    unfold Tie J
    exact_mod_cast ht
  obtain ⟨j,hj⟩ := ho
  rcases (show l%6=1 ∨ l%6=3 by omega) with h1|h3
  · obtain ⟨s,hs,u,d,hu,hl',hr⟩ :=
      tie_front true hl (by omega : 1 ≤ k) (by simpa [expn] using h1) h
    change s%6=3 at hs
    exact ⟨s,u,d,by omega,by omega,hu,hl',hr⟩
  · obtain ⟨s,hs,hf⟩ :=
      tie_front false hl (by omega : 1 ≤ k) (by simpa [expn] using h3) h
    change s%6=1 at hs
    have hs' : s ≠ 1 := by
      rintro rfl
      exact no_front_one hl h3 he hf h
    obtain ⟨u,d,hu,hl',hr⟩ := hf
    exact ⟨s,u,d,by omega,by omega,hu,hl',hr⟩

end OddTernary

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1.H1 := OddTernary.necessary
