import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Prime-power blocks for the unit-weight boundary

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), unit weight.
Write D(n) for the complete sum of l-th powers in binomial row n.
Lucas separates arbitrary-length digit blocks and therefore gives
a product of a truncated high sum with a full low sum whenever all
nonzero columns in the final low block occur before the cutoff.
If the next binomial coefficient vanishes modulo p and both factors
are units, the tie forces D(k+1) = D(k) modulo p^l.

For bases 7 and 19 the one-digit tests make all D(n) nonzero and
all D(n+1)-D(n) nonzero in the specified residue classes. This
eliminates whole intervals at every length. For 11 we track the precise
low digit that could allow equality. The possible carry at k+1 is
treated separately using the complete sums of the two last digit rows.
-/

open Finset

/-! ## Digit blocks and full sums -/

namespace RowBlocks
variable {p j : ℕ} [Fact (Nat.Prime p)]

def col (p j n i : ℕ) := (n.choose i : ZMod p)^j
def pref (p j n k : ℕ) := ∑ i ∈ range (k+1), col p j n i
def row (p j n : ℕ) := pref p j n n

lemma lucas (p : ℕ) [Fact p.Prime] (j n i : ℕ) : col p j n i =
    col p j (n/p) (i/p) * col p j (n%p) (i%p) := by
  have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=i) (p:=p)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] at he
  unfold col
  rw [he, mul_pow, mul_comm]

lemma split (p : ℕ) [Fact p.Prime] {d t v : ℕ}
    (ht : t < p^d) (hv : v < p^d) (j a b : ℕ) :
    col p j (a*p^d+t) (b*p^d+v) = col p j a b * col p j t v := by
  have hp := (Fact.out : p.Prime).pos
  induction d generalizing t v with
  | zero =>
    rw [pow_zero] at ht hv
    simp [show t=0 by omega,show v=0 by omega,col]
  | succ d ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc,add_comm _ t,add_comm _ v,
      lucas p j,Nat.add_mul_div_right _ _ hp,Nat.add_mul_div_right _ _ hp,
      Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
      add_comm (t/p),add_comm (v/p)]
    rw [pow_succ] at ht hv
    rw [ih ((Nat.div_lt_iff_lt_mul hp).mpr ht) ((Nat.div_lt_iff_lt_mul hp).mpr hv),
      mul_assoc,←lucas]

lemma pad {t v : ℕ} (p : ℕ) (hj : 0 < j) (htv : t ≤ v) :
    pref p j t v = row p j t := by
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right htv 1)) ?_
  intro i hi hi'
  simp only [mem_range] at hi hi'
  simp only [col,Nat.choose_eq_zero_of_lt (show t < i by omega),Nat.cast_zero,zero_pow hj.ne']

lemma chunks (p : ℕ) (x : ℕ → ZMod p) (b d : ℕ) :
    (∑ i ∈ range (b*d), x i) = ∑ i ∈ range b, ∑ v ∈ range d, x (i*d+v) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ _ b,ih]

lemma pref_block {a b d t v : ℕ} (p : ℕ) [Fact p.Prime] (hj : 0 < j)
    (htv : t ≤ v) (hv : v < p^d) :
    pref p j (a*p^d+t) (b*p^d+v) = pref p j a b * row p j t := by
  have ht := htv.trans_lt hv
  have hsum (i e : ℕ) (h : t ≤ e) (he : e < p^d) :
      (∑ u ∈ range (e+1), col p j (a*p^d+t) (i*p^d+u)) =
        col p j a i * row p j t := by
    rw [←pad p hj h]
    unfold pref
    rw [mul_sum]
    exact sum_congr rfl fun u hu => split p ht ((mem_range.mp hu).trans_le he) j a i
  unfold pref
  rw [Nat.add_assoc,sum_range_add,chunks,sum_range_succ _ b,add_mul,sum_mul,hsum b v htv hv]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he := hsum i (p^d-1) (by omega) (by omega)
  rwa [show p^d-1+1=p^d by omega] at he

lemma row_block {d t : ℕ} (p : ℕ) [Fact p.Prime] (hj : 0 < j)
    (ht : t < p^d) (a : ℕ) :
    row p j (a*p^d+t) = row p j a * row p j t :=
  pref_block p hj (le_refl _) ht

lemma row_digit {t : ℕ} (p : ℕ) [Fact p.Prime] (hj : 0 < j)
    (ht : t < p) (a : ℕ) :
    row p j (a*p+t)=row p j a * row p j t := by
  simpa only [pow_one] using row_block (d:=1) p hj (by rwa [pow_one] : t < p^1) a

end RowBlocks

/-! ## Finite digit tests -/

namespace RowBlocks
def table (p j : ℕ) : Prop :=
  row p j (p-1)=1 ∧
  ∀ a : Fin p, let n := a.val; let b := n/3
    row p j n ≠ 0 ∧
    (n+1 < p → row p j (n+1) ≠ row p j n) ∧
    (n%3 ≠ 0 → pref p j n b ≠ 0) ∧
    (n%3 = 2 → b%2 = 0 →
      pref p j n b * row p j (p-2) * row p j (b+1) ≠
        (pref p j n b * row p j (p-2) + col p j n (b+1)) * row p j b)

set_option maxHeartbeats 1400000 in
lemma t7 : table 7 1 := by
  unfold table row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma t19a : table 19 3 := by
  unfold table row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma t19b : table 19 15 := by
  unfold table row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

variable {p j : ℕ} [Fact (Nat.Prime p)]

def weak (p j : ℕ) : Prop :=
  row p j (p-1)=1 ∧ ∀ a : Fin p, row p j a.val ≠ 0

end RowBlocks

/-! ## Propagation along full rows -/

namespace RowBlocks
variable {p j : ℕ} [Fact (Nat.Prime p)]

lemma row_zero (p j : ℕ) : row p j 0 = 1 := by
  simp [row,pref,col]

lemma good {n : ℕ} (hj : 0 < j) (h : table p j) :
    row p j n ≠ 0 ∧ row p j (n+1) ≠ row p j n := by
  have hp := (Fact.out : p.Prime).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨(h.2 ⟨0,by omega⟩).1,(h.2 ⟨0,by omega⟩).2.1 (by simp;omega)⟩
    obtain ⟨a,t,ht,ha,rfl⟩ : ∃ a t, t < p ∧ a < n ∧ n = a*p+t := by
      exact ⟨n/p,n%p,Nat.mod_lt _ (by omega),Nat.div_lt_self (by omega) hp,
        by rw [mul_comm];exact (Nat.div_add_mod n p).symm⟩
    obtain ⟨h₀,h₁⟩ := ih a ha
    have ht' := h.2 ⟨t,ht⟩
    rw [row_digit p hj ht a]
    refine ⟨mul_ne_zero h₀ ht'.1,?_⟩
    by_cases he : t+1 < p
    · rw [Nat.add_assoc,row_digit p hj he a]
      exact fun hh => ht'.2.1 he (mul_left_cancel₀ h₀ hh)
    have ht₁ : t=p-1 := by omega
    rw [show a*p+t+1=(a+1)*p+0 by rw [Nat.succ_mul]; omega,
      row_digit p hj (by omega : 0 < p),row_zero,ht₁,h.1,mul_one,mul_one]
    exact h₁

lemma tail_one (hj : 0 < j) (h : weak p j) (d : ℕ) : row p j (p^d-1)=1 := by
  have hp := (Fact.out : p.Prime).one_lt
  induction d with
  | zero => simpa using row_zero p j
  | succ d ih =>
    have hd : 1 ≤ p^d := Nat.one_le_pow _ _ (by omega)
    rw [show p^(d+1)-1=(p^d-1)*p+(p-1) by
      have h₀ : p ≤ p^d*p := Nat.le_mul_of_pos_left p (by positivity)
      rw [pow_succ,Nat.sub_mul,one_mul];omega,
      row_digit p hj (show p-1 < p by omega),ih,h.1,mul_one]

lemma tail_two (hj : 0 < j) (h : weak p j) {d : ℕ} (hd : 1 ≤ d) :
    row p j (p^d-2) = row p j (p-2) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨d,rfl⟩ : ∃ a,d=a+1 := ⟨d-1,by omega⟩
  have hh : 1 ≤ p^d := Nat.one_le_pow _ _ (by omega)
  rw [show p^(d+1)-2=(p^d-1)*p+(p-2) by
      have h₀ : p ≤ p^d*p := Nat.le_mul_of_pos_left p (by positivity)
      rw [pow_succ,Nat.sub_mul,one_mul];omega,
    row_digit p hj (show p-2 < p by omega),tail_one hj h,one_mul]

def tie (p j n k : ℕ) :=
  pref p j n k * row p j (k+1) = (pref p j n k + col p j n (k+1)) * row p j k

lemma col_pow {l : ℕ} (hj : 0 < j) (hr : l % (p-1) = j) (n i : ℕ) :
    col p l n i = col p j n i := by
  have h := Nat.mod_add_div l (p-1)
  rw [hr] at h
  unfold col
  by_cases hx : (n.choose i:ZMod p)=0
  · rw [hx,zero_pow (show l ≠ 0 by omega),zero_pow hj.ne']
  conv_lhs => rw [← h,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,mul_one]

lemma from_nat {l k m : ℕ} (hj : 0 < j) (hr : l % (p-1) = j)
    (ht : (∑ i ∈ range (k+1), m.choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l) =
      (∑ i ∈ range (k+2), m.choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l)) :
    tie p j m k := by
  rw [sum_range_succ (fun i => m.choose i ^ l) (k+1)] at ht
  have ht' := congrArg (fun i : ℕ => (i:ZMod p)) ht
  have hc (n i : ℕ) : (n.choose i:ZMod p)^l=col p j n i := col_pow hj hr n i
  unfold tie row pref
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_pow,hc] using ht'

end RowBlocks

/-! ## The cutoff and the carry -/

namespace RowBlocks
variable {p j : ℕ} [Fact (Nat.Prime p)]

lemma vanish {d t v a b : ℕ} (hj : 0 < j) (h : table p j)
    (ht : t ≤ v) (hv : v+1 < p^d)
    (he : tie p j (a*p^d+t) (b*p^d+v)) : pref p j a b = 0 := by
  have hm := (good (n:=b*p^d+v) hj h).2
  have hz : col p j (a*p^d+t) (b*p^d+v+1)=0 := by
    rw [Nat.add_assoc,split p (show t < p^d by omega) hv]
    simp only [col,Nat.choose_eq_zero_of_lt (show t < v+1 by omega),
      Nat.cast_zero,zero_pow hj.ne',mul_zero]
  unfold tie at he
  rw [hz,add_zero,pref_block p hj ht (show v < p^d by omega)] at he
  by_contra hn
  exact hm (mul_left_cancel₀ (mul_ne_zero hn (good hj h).1) he)

lemma end_eq {a b d : ℕ} (hj : 0 < j) (h : weak p j)
    (hd : 1 ≤ d) (he : tie p j (a*p^d+(p^d-2)) (b*p^d+(p^d-1))) :
    pref p j a b * row p j (p-2) * row p j (b+1) =
      (pref p j a b * row p j (p-2) + col p j a (b+1)) * row p j b := by
  have hp := (Fact.out : p.Prime).one_lt
  have hh : 0 < p^d := by positivity
  have hm : row p j (b*p^d+(p^d-1)) = row p j b := by
    rw [row_block p hj (show p^d-1 < p^d by omega),tail_one hj h,mul_one]
  have hc : col p j (a*p^d+(p^d-2)) ((b+1)*p^d+0)=col p j a (b+1) := by
    rw [split p (show p^d-2 < p^d by omega) hh]
    simp [col]
  have hn : row p j ((b+1)*p^d+0) = row p j (b+1) := by
    rw [row_block p hj hh,row_zero,mul_one]
  unfold tie at he
  rwa [pref_block p hj (show p^d-2 ≤ p^d-1 by omega) (show p^d-1 < p^d by omega),
    tail_two hj h hd,hm,show b*p^d+(p^d-1)+1=(b+1)*p^d+0 by rw [Nat.succ_mul]; omega,hc,hn] at he

lemma geometry {p a t k : ℕ} (hp : 3 ≤ p)
    (ht : t < p) (he : 3*k+1=a*p+t)
    (hc : a%3=2 ∨ a%3=1 ∧ 2*t < p) :
    ∃ v, k=a/3*p+v ∧ t ≤ v ∧ v < p ∧
      (v+1=p → a%3=2 ∧ t=p-2) := by
  rcases hc with h|⟨h,h'⟩
  · have ha : a*p = 3*(a/3*p)+2*p := by
      conv_lhs => rw [show a=3*(a/3)+2 by omega]
      ring
    exact ⟨k-a/3*p,by omega,by omega,by omega,by omega⟩
  · have ha : a*p = 3*(a/3*p)+p := by
      conv_lhs => rw [show a=3*(a/3)+1 by omega]
      ring
    exact ⟨k-a/3*p,by omega,by omega,by omega,by omega⟩

lemma no_block {d t a k : ℕ} (hp : 3 ≤ p) (hj : 0 < j) (h : table p j)
    (hd : 1 ≤ d) (ht : t < p^d) (ha : a < p)
    (he : 3*k+1=a*p^d+t) (hk : Even k)
    (hc : a%3=2 ∨ a%3=1 ∧ 2*t < p^d) : ¬ tie p j (3*k+1) k := by
  intro hh
  have hp' : 3 ≤ p^d := hp.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨v,hvk,htv,hv,hu⟩ := geometry hp' ht he hc
  rw [he,hvk] at hh
  have hc' := h.2 ⟨a,ha⟩
  by_cases hv' : v+1 < p^d
  · exact hc'.2.2.1 (show a%3 ≠ 0 by omega) (vanish hj h htv hv' hh)
  obtain ⟨h₂,h₃⟩ := hu (by omega)
  have hb : (a/3)%2=0 := by
    obtain ⟨u,hu⟩ := hk
    have hm : k+1=(a/3+1)*p^d := by rw [Nat.succ_mul];omega
    have hm' := congrArg (fun x : ℕ => x%2) hm
    rw [Nat.mul_mod] at hm'
    by_contra hn
    rw [show (a/3+1)%2=0 by omega,zero_mul] at hm'
    omega
  rw [h₃,show v=p^d-1 by omega] at hh
  exact hc'.2.2.2 h₂ hb (end_eq hj ⟨h.1, fun a => (h.2 a).1⟩ hd hh)

end RowBlocks

/-! ## Exceptional low digits in base eleven -/

namespace RowBlocks
variable {p j : ℕ} [Fact (Nat.Prime p)]

def singular (j x : ℕ) := (j=7 ∧ (x=2 ∨ x=3)) ∨ (j=9 ∧ (x=3 ∨ x=6))

def bad (j n : ℕ) := n=10 ∨ (n=8 ∧ j=7)

def check11 (j : ℕ) : Prop :=
  (row 11 j (11-1)=1 ∧ ∀ a : Fin 11, row 11 j a.val ≠ 0) ∧
  (∀ x : Fin 10, row 11 j (x.val+1)=row 11 j x.val →
    ((j=7 ∧ (x.val=2 ∨ x.val=3)) ∨ (j=9 ∧ (x.val=3 ∨ x.val=6)))) ∧
  ∀ a : Fin 11, let n := a.val; let b := n/3
    (n%3 ≠ 0 → pref 11 j n b = 0 → n=10 ∨ (n=8 ∧ j=7)) ∧
    (n%3 = 2 → b%2 = 0 →
      pref 11 j n b * row 11 j (11-2) * row 11 j (b+1) =
        (pref 11 j n b * row 11 j (11-2) + col 11 j n (b+1)) * row 11 j b →
      n=2 ∧ j=3)

set_option maxHeartbeats 1400000 in
lemma u111 : check11 1 := by
  unfold check11 row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma u113 : check11 3 := by
  unfold check11 row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma u115 : check11 5 := by
  unfold check11 row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma u117 : check11 7 := by
  unfold check11 row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 1400000 in
lemma u119 : check11 9 := by
  unfold check11 row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

lemma unit {n : ℕ} (hj : 0 < j) (h : weak p j) : row p j n ≠ 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; rw [row_zero];exact one_ne_zero
    obtain ⟨a,t,ht,ha,rfl⟩ : ∃ a t, t < p ∧ a < n ∧ n = a*p+t :=
      ⟨n/p,n%p,Nat.mod_lt _ (by omega),Nat.div_lt_self (by omega) hp,
        by rw [mul_comm];exact (Nat.div_add_mod n p).symm⟩
    rw [row_digit p hj ht a]
    exact mul_ne_zero (ih a ha) (h.2 ⟨t,ht⟩)

lemma suffix {k : ℕ} [Fact (Nat.Prime 11)] (hj : 0 < j) (h : check11 j)
    (he : row 11 j (k+1) = row 11 j k) :
    ∃ e q x : ℕ, k+1=(11*q+x+1)*11^e ∧ singular j x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨a,t,ht,rfl⟩ : ∃ a t, t < 11 ∧ k=a*11+t := ⟨k/11,k%11,by omega,by omega⟩
    by_cases ht' : t+1 < 11
    · rw [row_digit 11 hj ht a,Nat.add_assoc,row_digit 11 hj ht' a] at he
      have hc := mul_left_cancel₀ (unit (p:=11) (n:=a) hj h.1) he
      exact ⟨0,a,t,by simp;omega,h.2.1 ⟨t,by omega⟩ hc⟩
    rw [show t=10 by omega,show a*11+10+1=(a+1)*11+0 by omega,
      row_digit 11 hj (by decide : 0 < 11),row_zero,mul_one,
      row_digit 11 hj (by decide : 10 < 11),show row 11 j 10=1 from h.1.1,mul_one] at he
    obtain ⟨e,q,x,hr,hs⟩ := ih a (by omega) he
    refine ⟨e+1,q,x,?_,hs⟩
    rw [pow_succ,←mul_assoc,←hr];omega
set_option maxHeartbeats 1400000 in
lemma t19z : table 19 1 := by
  unfold table row pref col
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

end RowBlocks

/-! ## The precise exponent of the modulus -/

namespace RowBlocks
lemma eleven {j d a t k : ℕ} [Fact (Nat.Prime 11)] (hj : 0 < j) (h : check11 j)
    (hd : 1 ≤ d) (ht : t < 11^d) (ha : a < 11)
    (he : 3*k+1=a*11^d+t) (hk : Even k)
    (hc : a%3=2 ∨ a%3=1 ∧ 2*t < 11^d) (hh : tie 11 j (3*k+1) k) :
    bad j a ∨ (a=2 ∧ j=3 ∧ k+1=11^d) ∨
    (pref 11 j (3*k+1) k ≠ 0 ∧ col 11 j (3*k+1) (k+1) = 0 ∧
    ∃ e q x, k+1=(11*q+x+1)*11^e ∧ singular j x) := by
  have hp' : 3 ≤ 11^d := le_trans (by decide : 3 ≤ 11) (Nat.le_self_pow (by omega) _)
  obtain ⟨v,hvk,htv,hv,hu⟩ := geometry hp' ht he hc
  have hc' := h.2.2 ⟨a,ha⟩
  by_cases hv' : v+1 < 11^d
  · by_cases hz : pref 11 j a (a/3) = 0
    · exact Or.inl (hc'.1 (show a%3 ≠ 0 by omega) hz)
    have hn : pref 11 j (3*k+1) k ≠ 0 := by
      rw [he,hvk,pref_block 11 hj htv hv]
      exact mul_ne_zero hz (unit (p:=11) hj h.1)
    have hb : col 11 j (3*k+1) (k+1)=0 := by
      rw [he,hvk,Nat.add_assoc,split 11 ht hv']
      simp only [col,Nat.choose_eq_zero_of_lt (show t < v+1 by omega),
        Nat.cast_zero,zero_pow hj.ne',mul_zero]
    unfold tie at hh
    rw [hb,add_zero] at hh
    exact Or.inr (Or.inr ⟨hn,hb,suffix hj h (mul_left_cancel₀ hn hh)⟩)
  obtain ⟨h₂,h₃⟩ := hu (by omega)
  have hm : k+1=(a/3+1)*11^d := by rw [Nat.succ_mul];omega
  have hb : (a/3)%2=0 := by
    obtain ⟨u,hu⟩ := hk
    have hm' := congrArg (fun x : ℕ => x%2) hm
    rw [Nat.mul_mod] at hm'
    by_contra hn
    rw [show (a/3+1)%2=0 by omega,zero_mul] at hm'
    omega
  rw [he,hvk,h₃,show v=11^d-1 by omega] at hh
  obtain ⟨ha₂,hj₃⟩ := hc'.2 h₂ hb (end_eq (p:=11) hj h.1 hd hh)
  change a=2 at ha₂
  exact Or.inr (Or.inl ⟨ha₂,hj₃,by simpa only [ha₂,show 2/3+1=1 by decide,one_mul] using hm⟩)

lemma high_difference {p l j k m : ℕ} [Fact p.Prime]
    (hpow : ∀ i, col p l m i = col p j m i)
    (hn : pref p j m k ≠ 0) (hb : col p j m (k+1) = 0)
    (ht : (∑ i ∈ range (k+1), m.choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l) =
      (∑ i ∈ range (k+2), m.choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l)) :
    (∑ i ∈ range (k+2), (k+1).choose i ^ l) ≡
      (∑ i ∈ range (k+1), k.choose i ^ l) [MOD p^l] := by
  have he : p ∣ m.choose (k+1) := by
    rw [←ZMod.natCast_eq_zero_iff]
    by_contra hz
    exact (pow_ne_zero j hz) hb
  have hc : Nat.Coprime p (∑ i ∈ range (k+1), m.choose i ^ l) := by
    rw [(Fact.out : p.Prime).coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
    have hcol (i : ℕ) : (m.choose i:ZMod p)^l=col p j m i := hpow i
    simpa only [pref,Nat.cast_sum,Nat.cast_pow,hcol] using hn
  rw [sum_range_succ (fun i => m.choose i ^ l) (k+1)] at ht
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left l)
  rw [ht]
  exact ((Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd he l))).mul_right _

end RowBlocks

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro l k hk hl ht
  have hl' : 0 < l := by obtain ⟨u,hu⟩ := hl; omega
  refine ⟨?_,?_,?_⟩
  · intro p d a t b v hp htv hv he hkv
    let : Fact p.Prime := ⟨hp⟩
    by_cases ha : p ∣ ∑ i ∈ range (b+1), a.choose i ^ l
    · exact Or.inl ha
    by_cases hd : p ∣ ∑ i ∈ range (t+1), t.choose i ^ l
    · exact Or.inr (Or.inl hd)
    rw [← ZMod.natCast_eq_zero_iff] at ha hd
    have hn : RowBlocks.pref p l (3*k+1) k ≠ 0 := by
      rw [he,hkv,RowBlocks.pref_block p hl' htv (show v < p^d by omega)]
      apply mul_ne_zero
      · simpa only [RowBlocks.pref,RowBlocks.col,Nat.cast_sum,Nat.cast_pow] using ha
      · simpa only [RowBlocks.row,RowBlocks.pref,RowBlocks.col,Nat.cast_sum,Nat.cast_pow] using hd
    have hb : RowBlocks.col p l (3*k+1) (k+1) = 0 := by
      rw [he,hkv,Nat.add_assoc,RowBlocks.split p (show t < p^d by omega) hv]
      simp only [RowBlocks.col,Nat.choose_eq_zero_of_lt (show t < v+1 by omega),
        Nat.cast_zero,zero_pow hl'.ne',mul_zero]
    exact Or.inr (Or.inr (RowBlocks.high_difference (fun _ => rfl) hn hb ht))
  · intro p d a t hp hd ha htv he
    by_contra h
    have hc : a%3=2 ∨ a%3=1 ∧ 2*t < p^d := by omega
    have hp' : p.Prime := by rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    let : Fact p.Prime := ⟨hp'⟩
    obtain ⟨j,hj,hp₃,hr,hh⟩ :
        ∃ j, 0 < j ∧ 3 ≤ p ∧ l%(p-1)=j ∧ RowBlocks.table p j := by
      rcases hp with ⟨rfl,hr⟩|⟨rfl,hr|hr|hr⟩
      · exact ⟨1,by decide,by decide,hr,RowBlocks.t7⟩
      · exact ⟨1,by decide,by decide,hr,RowBlocks.t19z⟩
      · exact ⟨3,by decide,by decide,hr,RowBlocks.t19a⟩
      · exact ⟨15,by decide,by decide,hr,RowBlocks.t19b⟩
    exact RowBlocks.no_block hp₃ hj hh hd htv ha he hk hc (RowBlocks.from_nat hj hr ht)
  · intro d a t hd ha htv he
    by_cases hc : a%3=2 ∨ a%3=1 ∧ 2*t < 11^d
    · let : Fact (Nat.Prime 11) := ⟨by decide⟩
      have hj : 0 < l%10 := by obtain ⟨u,hu⟩ := hl;omega
      have hh : RowBlocks.check11 (l%10) := by
        have h : l%10=1 ∨ l%10=3 ∨ l%10=5 ∨ l%10=7 ∨ l%10=9 := by
          obtain ⟨u,hu⟩ := hl;omega
        rcases h with h|h|h|h|h <;> rw [h]
        · exact RowBlocks.u111
        · exact RowBlocks.u113
        · exact RowBlocks.u115
        · exact RowBlocks.u117
        · exact RowBlocks.u119
      have hr : l%(11-1)=l%10 := rfl
      have he' := RowBlocks.from_nat (p:=11) hj hr ht
      refine Or.inr (Or.inr ?_)
      rcases RowBlocks.eleven hj hh hd htv ha he hk hc he' with (h|h)|h|⟨hn,hb,hs⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · have hg := RowBlocks.high_difference (RowBlocks.col_pow (p:=11) hj hr (3*k+1)) hn hb ht
        exact Or.inr (Or.inr (Or.inr ⟨hg,hs⟩))
    rcases (show a%3=0 ∨ a%3=1 ∧ 11^d ≤ 2*t by omega) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

