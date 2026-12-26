import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exponent six on the remaining right boundary

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Schubr's eighth edition (doi:10.5281/zenodo.25612362), Lemma 5.1,
gives the successive congruences. See also Theorems 1.2 and 1.3.
We use the window and first digit in i-kacba's R1.H3.R1. We extend
the two-digit approach in pRizz's R1.H3.R1.H2.R1 as in the preceding
quintic proof. The argument below works uniformly over all remaining
odd weights, including multiples of three, without using an asymptotic
uniqueness theorem.

Set z=a^6, b=a+1, s=r+1, u=am−(2a+1)r and J=12u−7b.
The denominator-difference congruence through three digits forces z^3
to divide 3F(r,z), where F has row degrees 8,5,2 at z-degrees 0,1,2.
The third multiplier has denominator 54. We verify that its numerator
is always divisible by 18, and prove F positive by translating r by 3.
If a≥99 and 15r≤a² then 0 < 3F < z^3, a contradiction.

For s≥5b the normalized denominator growth differs from 1−5/(2s)
by at most 14b/s². Comparing both growth rates gives |J|s≤34b².
This also holds for smaller rows directly from the window. Thus
|J|≤522, and since J is even and nonzero, y=2r+1 ≤ 34b² < a^4.

Let w=|J+1|, H(Y)=Y(Y²+3)(3Y²+1), P(X)=X(X²+12)(X²+108).
Then a^6 divides H(y), and 6y ≡ ±w modulo a, so a divides P(w).
When 3 divides w we prove the stronger a ∣ P(w)/27 by an integral
polynomial identity. We enumerate divisors of the three factors.
Each admissible offset fixes y modulo a, and two Newton lifts determine
y modulo a^4, even when 3 divides a. The final kernel calculation
checks the entire finite set implied by these bounds.
-/

namespace ModeAuxiliary
open Finset

def coeffSum (n k l z : ℕ) : ℕ :=
  ∑ i ∈ range k, n.choose i ^ l * z^i

def tail (n M l z : ℕ) : ℕ :=
  ∑ i ∈ range M, n.choose (i+1) ^ l * z^i

def gap (l M r z : ℕ) : ℤ :=
  (tail (r+1) M l z : ℤ) - tail r M l z

private lemma prefix_expand (n M l z : ℕ) :
    coeffSum n (M+1) l z = 1 + z * tail n M l z := by
  unfold coeffSum tail
  rw [sum_range_succ',mul_sum]
  simp only [Nat.choose_zero_right,one_pow,pow_zero,one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private lemma prefix_mod (n k M l z : ℕ) (h : M < k) :
    coeffSum n k l z ≡ 1 + z * tail n M l z [MOD z^(M+1)] := by
  rw [← prefix_expand]
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show M+1 ≤ k by omega)
  rw [hb]
  unfold coeffSum
  rw [sum_range_add]
  have he : z^(M+1) ∣ ∑ i ∈ range b, n.choose (M+1+i)^l * z^(M+1+i) := by
    apply dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr he).add_left
    (∑ i ∈ range (M+1), n.choose i^l * z^i)

theorem all_digits (m l z r M : ℕ) (hz : 0 < z) (hm : M ≤ r)
    (ht : coeffSum m (r+1) l z * coeffSum (r+1) (r+2) l z =
          coeffSum m (r+2) l z * coeffSum r (r+1) l z) :
    (z:ℤ)^M ∣ gap l M r z := by
  have hc : (coeffSum m (r+1) l z).Coprime (z^(M+1)) := by
    rw [prefix_expand]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_add_mul_left_left _ _ _).mpr
      (Nat.coprime_one_left z))
  have hn : coeffSum m (r+2) l z ≡ coeffSum m (r+1) l z [MOD z^(M+1)] :=
    (prefix_mod m _ _ l z (by omega)).trans (prefix_mod m _ _ l z (by omega)).symm
  have he : coeffSum r (r+1) l z ≡ coeffSum (r+1) (r+2) l z [MOD z^(M+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc.symm
    rw [ht]
    exact hn.symm.mul_right _
  have h := ((prefix_mod r (r+1) M l z (by omega)).symm.trans he).trans
    (prefix_mod (r+1) (r+2) M l z (by omega))
  have h' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) h
  rw [pow_succ'] at h'
  have h'' := Nat.ModEq.mul_left_cancel' hz.ne' h'
  rw [Nat.modEq_iff_dvd,Nat.cast_pow] at h''
  exact h''

def realPrefix (a : ℝ) (n k l : ℕ) : ℝ :=
  ∑ i ∈ range k, ((n.choose i : ℝ) * a^i)^l

private lemma prefix_cast (a n k l : ℕ) :
    (coeffSum n k l (a^l) : ℝ) = realPrefix a n k l := by
  unfold coeffSum realPrefix
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,mul_pow,←pow_mul,←pow_mul,
    Nat.mul_comm l i]

private lemma realPrefix_pos (a n k l : ℕ) (hk : 0 < k) :
    0 < realPrefix a n k l := by
  apply sum_pos'
  · intro i _
    positivity
  exact ⟨0,mem_range.mpr hk,by simp⟩

theorem tie_digits (m l a r : ℕ) (ha : 0 < a)
    (ht : realPrefix a m (r+1) l / realPrefix a r (r+1) l =
          realPrefix a m (r+2) l / realPrefix a (r+1) (r+2) l) :
    ∀ M : ℕ, M ≤ r → ((a^l:ℕ):ℤ)^M ∣ gap l M r (a^l) := by
  intro M hM
  apply all_digits m l (a^l) r M (by positivity) hM
  have h := (div_eq_div_iff (realPrefix_pos a r _ l (by omega : 0 < r+1)).ne'
    (realPrefix_pos a (r+1) _ l (by omega : 0 < r+2)).ne').mp ht
  simp only [← prefix_cast] at h
  exact_mod_cast h

theorem first_height (m l a r : ℕ) (hl : 0 < l) (ha : 0 < a) (hr : 0 < r)
    (ht : realPrefix a m (r+1) l / realPrefix a r (r+1) l =
          realPrefix a m (r+2) l / realPrefix a (r+1) (r+2) l) : a ≤ r := by
  have hd := tie_digits m l a r ha ht 1 hr
  simp only [gap,tail,Finset.sum_range_one,zero_add,Nat.choose_one_right,pow_zero,mul_one,pow_one] at hd
  have hh : r^l < (r+1)^l := Nat.pow_lt_pow_left (by omega) hl.ne'
  have h' : 0 < (((r+1)^l:ℕ):ℤ) - ((r^l:ℕ):ℤ) := by omega
  have h := Int.le_of_dvd h' hd
  by_contra! hv
  have h₀ : (r+1)^l ≤ a^l := Nat.pow_le_pow_left hv l
  have h₁ : 0 < r^l := by positivity
  omega

end ModeAuxiliary

namespace RightWindow

noncomputable def row (a : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * a^i

noncomputable def prev (a : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => row a r i

private lemma pascal (a : ℝ) (r i : ℕ) :
    row a (r+1) i = row a r i + a*prev a r i := by
  cases i with
  | zero => simp [row, prev]
  | succ i =>
    simp only [row, prev, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

noncomputable def pref (a : ℝ) (m l r : ℕ) :=
  ∑ i ∈ Finset.range (r+1), (row a m i)^l

private lemma pref_pos (a : ℝ) (m l r : ℕ) (ha : 0 < a) : 0 < pref a m l r := by
  apply Finset.sum_pos'
  · intro i _
    unfold row
    positivity
  exact ⟨0,Finset.mem_range.mpr (by omega),by simp [row]⟩

private lemma row_link (a : ℝ) (m i : ℕ) (hi : i ≤ m+1) :
    a*((m:ℝ)+1-i)*prev a m i = (i:ℝ)*row a m i := by
  cases i with
  | zero => simp [prev]
  | succ n =>
    have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq m n)
    simp only [Nat.cast_mul,Nat.cast_sub (show n ≤ m by omega),Nat.cast_add,Nat.cast_one] at h
    simp only [prev,row,Nat.cast_succ,pow_succ]
    linear_combination -(a*a^n)*h

private lemma row_step (a R : ℝ) (m r i l : ℕ) (hr : r < m) (hi : i ≤ r)
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r) (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) (hl : 1 ≤ l) :
    R ^ l * (prev a m i)^l ≤ (row a m i)^l ∧
    (1-(2*l/((r:ℝ)+1))*((r:ℝ)+1-i))*(row a m i)^l ≤ R ^ l*(prev a m i)^l ∧
    R ^ l*(prev a m i)^l ≤ (1-1/((r:ℝ)+1))*(row a m i)^l := by
  let s := (r:ℝ)+1
  let y := (m:ℝ)-r
  let j := s-i
  have hs : 0 < s := by unfold s; positivity
  have hj : 0 ≤ j := by unfold j s; linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]
  have hy : s ≤ y := hm
  have hh : R*s=a*y := he
  have hlink : a*(y+j)*prev a m i = i*row a m i := by
    rw [show y+j=(m:ℝ)+1-i by unfold y j s; ring]
    exact row_link a m i (by omega)
  have yp : 0 < y := by linarith
  have den : 0 < s*(y+j) := by positivity
  let u := (i:ℝ)*y/(s*(y+j))
  have ei : s = (i:ℝ)+j := by unfold j; ring
  have u0 : 0 ≤ u := by unfold u; positivity
  have u1 : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ den]
    nlinarith
  have u2 : 1-2*j/s ≤ u := by
    unfold u
    rw [le_div_iff₀ den]
    have E : (1-2*j/s)*(s*(y+j)) = (s-2*j)*(y+j) := by field_simp
    rw [E]
    nlinarith [mul_le_mul_of_nonneg_right hy hj]
  have eq : R * prev a m i = u * row a m i := by
    unfold u
    rw [div_mul_eq_mul_div,eq_div_iff den.ne']
    linear_combination ((y+j)*prev a m i)*hh + y*hlink
  rw [← mul_pow,eq,mul_pow]
  have pos : 0 ≤ (row a m i)^l := by unfold row; positivity
  refine ⟨mul_le_of_le_one_left pos (pow_le_one₀ u0 u1), ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_right _ pos
    have hb := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) l
    rw [show 1+(u-1)=u by ring] at hb
    apply le_trans _ hb
    change 1 - 2*l/s*j ≤ 1+(l:ℝ)*(u-1)
    have em : 2*(l:ℝ)/s*j=l*(2*j/s) := by ring
    rw [em]
    linarith [mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α:=ℝ) l)]
  · have h3 : u ≤ 1-1/s := by
      unfold u
      rw [div_le_iff₀ den,show (1-1/s)*(s*(y+j))=(s-1)*(y+j) by field_simp]
      have hi' : (i:ℝ) ≤ s-1 := by unfold s; linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]
      nlinarith [mul_le_mul_of_nonneg_right hi' yp.le,
        mul_nonneg (show 0 ≤ s-1 by linarith [Nat.cast_nonneg (α:=ℝ) i]) hj]
    exact mul_le_mul_of_nonneg_right ((show u^l ≤ u by
      simpa using pow_le_pow_of_le_one u0 u1 hl).trans h3) pos

private lemma edge (a R : ℝ) (m r : ℕ) (hr : r ≤ m) (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) :
    row a m (r+1) = R*row a m r := by
  have h := row_link a m (r+1) (by omega)
  simp only [prev,Nat.cast_succ,add_sub_add_right_eq_sub] at h
  apply mul_left_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
  linear_combination -h - (row a m r)*he

private lemma combine (B X M Y c : ℝ) (hc : 0 ≤ c) (hB : 5 ≤ B)
    (hM : B*(M-X) ≤ M) (hT : X-c*M ≤ B*(X-Y)) (hX : 0 ≤ X) :
    X+B*Y ≤ (B+5/4*c)*X := by
  have hmx : M ≤ 5/4*X := by
    rcases le_total M X with h|h
    · linarith
    · linarith [mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr h)]
  linarith [mul_le_mul_of_nonneg_left hmx hc]

private lemma prev_sum (a : ℝ) (m r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ Finset.range (r+1), (prev a m i)^l) = pref a m l r - (row a m r)^l := by
  unfold pref
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => (row a m i)^l) r]
  simp [prev, zero_pow hl.ne']

noncomputable def moment (a : ℝ) (m l r : ℕ) :=
  ∑ i ∈ Finset.range (r+1), ((r:ℝ)+1-i)*(row a m i)^l

private lemma prev_moment (a : ℝ) (m r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ Finset.range (r+1), ((r:ℝ)+1-i)*(prev a m i)^l) =
      moment a m l r - pref a m l r := by
  unfold moment pref
  rw [Finset.sum_range_succ',← Finset.sum_sub_distrib,Finset.sum_range_succ _ r]
  simp only [prev,Nat.cast_succ,zero_pow hl.ne',mul_zero,add_zero]
  rw [show ((r:ℝ)+1-r)*(row a m r)^l - (row a m r)^l=0 by ring,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem numerator_growth (a R : ℝ) (m r l : ℕ) (hl : 2 ≤ l) (hr : r < m)
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r)
    (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) (hg : 3 ≤ R) :
    (R^l + 1/((r:ℝ)+1))*pref a m l r ≤ pref a m l (r+1) ∧
    pref a m l (r+1) ≤ (R^l + 5*l/(2*((r:ℝ)+1))) * pref a m l r := by
  let B := R ^ l
  let c := 2*(l:ℝ)/((r:ℝ)+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hB : 5 ≤ B := by
    calc (5:ℝ) ≤ 3^2 := by norm_num
      _ ≤ 3^l := pow_le_pow_right₀ (by norm_num) hl
      _ ≤ B := pow_le_pow_left₀ (by norm_num) hg l
  have hx : 0 < pref a m l r := by
    unfold pref
    apply Finset.sum_pos
    · intro i hi
      have h := Nat.choose_pos ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hr.le)
      unfold row
      positivity
    · exact Finset.nonempty_range_add_one
  have hu : B*(moment a m l r - pref a m l r) ≤ moment a m l r := by
    rw [← prev_moment a m r l (by omega),Finset.mul_sum]
    unfold moment
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h : (i:ℝ) ≤ r := by exact_mod_cast hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (row_step a R m r i l hr hj ha hm he (by omega)).1 (by linarith)
  have hw : pref a m l r - c*moment a m l r ≤ B*(pref a m l r - (row a m r)^l) := by
    rw [← prev_sum a m r l (by omega)]
    unfold pref moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [←mul_assoc, ← one_sub_mul]
    exact (row_step a R m r i l hr hj ha hm he (by omega)).2.1
  have hh := combine B (pref a m l r) (moment a m l r) ((row a m r)^l) c hc hB hu hw hx.le
  have hsum : pref a m l (r+1) = pref a m l r + B*(row a m r)^l := by
    unfold pref B
    rw [Finset.sum_range_succ,edge a R m r hr.le he,mul_pow]
  have hlo : B*(pref a m l r - (row a m r)^l) ≤ (1-1/((r:ℝ)+1))*pref a m l r := by
    rw [← prev_sum a m r l (by omega)]
    unfold pref
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (row_step a R m r i l hr hj ha hm he (by omega)).2.2
  rw [hsum]
  constructor
  · change (B+1/((r:ℝ)+1))*pref a m l r ≤ _
    linarith only [hlo]
  rw [show 5/4*c=5*(l:ℝ)/(2*((r:ℝ)+1)) by unfold c; field_simp; ring] at hh
  exact hh

end RightWindow

namespace Sixth
open RightWindow ModeAuxiliary

private def u0 (x : ℤ) : ℤ :=
  -38184140928 - 23528845824*x - 922599936*x^2 + 22877650944*x^3

private def u1 (x : ℤ) : ℤ :=
  3717712640 - 5337236544*x + 4863522528*x^2 - 3948854808*x^3
    + 4398709872*x^4 - 5744758680*x^5 + 6535581504*x^6 - 3805092888*x^7
    + 1816147728*x^8 - 714926592*x^9

private def u2 (x : ℤ) : ℤ :=
  1301417334 - 5557221432*x + 13841912826*x^2 - 25721502156*x^3
    + 38323489176*x^4 - 45406841760*x^5 + 34949131966*x^6 - 6192285068*x^7
    - 34022498890*x^8 + 67112380652*x^9 - 76734148029*x^10 + 62395042764*x^11
    - 38254239790*x^12 + 16572506252*x^13 - 5203843211*x^14 + 1127002336*x^15

private def f0 (x : ℤ) : ℤ :=
  -38184140928 - 252633691392*x - 714857788800*x^2 - 1099273454592*x^3
    - 919912123776*x^4 - 257324767488*x^5 + 302540944896*x^6 + 337629164544*x^7
    + 137265905664*x^8

private def f1 (x : ℤ) : ℤ :=
  3717712640 + 16969039296*x + 28605792864*x^2 + 19527985000*x^3
    + 2679377664*x^4 + 932856672*x^5

private def f2 (x : ℤ) : ℤ :=
  24100321 + 41690418*x + 367486*x^2

private def q0 (x : ℤ) := 46656*((x+1)^6-x^6)
private def q1 (x : ℤ) := 729*(((x+1)*x)^6-(x*(x-1))^6)
private def q2 (x : ℤ) := ((x+1)*x*(x-1))^6-(x*(x-1)*(x-2))^6

private def g0 (r : ℕ) : ℤ := ((r:ℤ)+1)^6-(r:ℤ)^6
private def g1 (r : ℕ) : ℤ := ((r+1).choose 2:ℤ)^6-(r.choose 2:ℤ)^6
private def g2 (r : ℕ) : ℤ := ((r+1).choose 3:ℤ)^6-(r.choose 3:ℤ)^6

private lemma gap_eq (r z : ℕ) :
    gap 6 3 r z = g0 r + z*g1 r+(z:ℤ)^2*g2 r := by
  simp only [g0,g1,g2,gap,tail,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.choose_one_right]
  push_cast
  ring

private lemma cleared (r : ℕ) :
    q0 r = 46656*g0 r ∧ q1 r = 46656*g1 r ∧ q2 r = 46656*g2 r := by
  have e := congrArg (fun n : ℕ => (n:ℤ)) (Nat.add_one_mul_choose_eq r 1)
  simp only [Nat.choose_one_right,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  have e' : 2*((r+1).choose 2:ℤ)=((r:ℤ)+1)*r := by linarith
  have f : 2*(r.choose 2:ℤ)=(r:ℤ)*((r:ℤ)-1) := by
    rw [Nat.choose_succ_succ' r 1,Nat.cast_add,Nat.choose_one_right] at e'
    linarith
  have g := congrArg (fun n : ℕ => (n:ℤ)) (Nat.add_one_mul_choose_eq r 2)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at g
  have g' : 6*((r+1).choose 3:ℤ)=((r:ℤ)+1)*r*((r:ℤ)-1) := by
    linear_combination -2*g + ((r:ℤ)+1)*f
  have k : 6*(r.choose 3:ℤ)=(r:ℤ)*((r:ℤ)-1)*((r:ℤ)-2) := by
    rw [Nat.choose_succ_succ' r 2,Nat.cast_add] at g'
    linarith
  unfold q0 q1 q2 g0 g1 g2
  rw [←g',←k,←e',←f]
  constructor
  · rfl
  constructor <;> ring

private lemma id0 (x : ℤ) : 46656*f0 x = u0 x*q0 x := by
  unfold f0 u0 q0
  ring

private lemma id1 (x : ℤ) : 46656*f1 x = u0 x*q1 x + u1 x*q0 x := by
  unfold f1 u0 u1 q0 q1
  ring

private lemma id2 (x : ℤ) : 54*46656*f2 x = 54*u0 x*q2 x + 54*u1 x*q1 x + u2 x*q0 x := by
  unfold f2 u0 u1 u2 q0 q1 q2
  ring

private lemma div18 (x : ℤ) : (18:ℤ) ∣ u2 x := by
  have h : ∀ x : ZMod 18,
    1301417334 - 5557221432*x + 13841912826*x^2 - 25721502156*x^3
    + 38323489176*x^4 - 45406841760*x^5 + 34949131966*x^6 - 6192285068*x^7
    - 34022498890*x^8 + 67112380652*x^9 - 76734148029*x^10 + 62395042764*x^11
    - 38254239790*x^12 + 16572506252*x^13 - 5203843211*x^14 + 1127002336*x^15 = 0 := by decide +kernel
  have h' : (u2 x:ZMod 18) = 0 := by
    unfold u2
    push_cast
    exact h x
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'

private def aux (r z : ℕ) : ℤ := f0 r + z*f1 r+(z:ℤ)^2*f2 r

private lemma aux_identity (r z : ℕ) :
    ∃ u v : ℤ, 3*aux r z = u*gap 6 3 r z+(z:ℤ)^3*v := by
  obtain ⟨hq0,hq1,hq2⟩ := cleared r
  obtain ⟨t,ht⟩ := div18 r
  have e0 := id0 r
  have e1 := id1 r
  have e2 := id2 r
  rw [hq0] at e0
  rw [hq0,hq1] at e1
  rw [hq0,hq1,hq2,ht] at e2
  refine ⟨3*u0 r+3*z*u1 r+(z:ℤ)^2*t,
    -(3*u1 r*g2 r+t*g1 r+z*t*g2 r),?_⟩
  rw [aux,gap_eq]
  apply mul_left_cancel₀ (show (18*46656:ℤ) ≠ 0 by decide)
  linear_combination 54*e0 + 54*(z:ℤ)*e1 + (z:ℤ)^2*e2

theorem aux_dvd (r z : ℕ) (hd : (z:ℤ)^3 ∣ gap 6 3 r z) : (z:ℤ)^3 ∣ 3*aux r z := by
  obtain ⟨u,v,h⟩ := aux_identity r z
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_right _ v)

private lemma monomial (a r j k : ℕ) (ha : 99 ≤ a) (hr : 15*r ≤ a^2)
    (hj : j ≤ 8) (hg : 2*j+k ≤ 18) :
    15^8*99^18*((r:ℤ)^j*(a:ℤ)^k) ≤ 15^(8-j)*99^(2*j+k)*(a:ℤ)^18 := by
  suffices h : 15^8*99^18*(r^j*a^k) ≤ 15^(8-j)*99^(2*j+k)*a^18 by exact_mod_cast h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hj
  rw [hu,hv,Nat.add_sub_cancel_left]
  calc
    _ = 15^v*99^(2*j+k)*((15*r)^j*a^k*99^u) := by
      rw [mul_pow]
      simp only [pow_add,two_mul]
      ring
    _ ≤ 15^v*99^(2*j+k)*((a^2)^j*a^k*a^u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)) (Nat.pow_le_pow_left ha _))
    _ = _ := by rw [←pow_mul,pow_add a,pow_add a]

private lemma aux_pos (r z : ℕ) (hr : 3 ≤ r) : 0 < aux r z := by
  have hp : 0 < f0 r := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hr
    rw [hu]
    have h : f0 (↑(3+u:ℕ)) =
        1685595949634688 + 4327841405925120*(u:ℤ) + 4762619280344448*(u:ℤ)^2 + 2953167787987968*(u:ℤ)^3
          + 1133420489533824*(u:ℤ)^4 + 276546373703424*(u:ℤ)^5 + 41983761627648*(u:ℤ)^6 + 3632010900480*(u:ℤ)^7
          + 137265905664*(u:ℤ)^8 := by
      unfold f0
      push_cast
      ring
    rw [h]
    positivity
  unfold aux f1 f2
  positivity

private lemma positive_height (a r : ℕ) (ha : 99 ≤ a) (hr : 3 ≤ r)
    (hd : ((↑(a^6:ℕ)):ℤ)^3 ∣ 3*aux r (a^6)) :
    a^2 < 15*r := by
  have hp := aux_pos r (a^6) hr
  have hv := Int.le_of_dvd (show 0 < 3*aux r (a^6) by positivity) hd
  by_contra! hr'
  have h (j k : ℕ) (hj : j ≤ 8) (hjk : 2*j+k ≤ 18) := monomial a r j k ha hr' hj hjk
  unfold aux f0 f1 f2 at hv
  push_cast at hv
  have h0_6 := h 6 0 (by decide) (by decide)
  have h0_7 := h 7 0 (by decide) (by decide)
  have h0_8 := h 8 0 (by decide) (by decide)
  have h6_0 := h 0 6 (by decide) (by decide)
  have h6_1 := h 1 6 (by decide) (by decide)
  have h6_2 := h 2 6 (by decide) (by decide)
  have h6_3 := h 3 6 (by decide) (by decide)
  have h6_4 := h 4 6 (by decide) (by decide)
  have h6_5 := h 5 6 (by decide) (by decide)
  have h12_0 := h 0 12 (by decide) (by decide)
  have h12_1 := h 1 12 (by decide) (by decide)
  have h12_2 := h 2 12 (by decide) (by decide)
  norm_num at h0_6 h0_7 h0_8 h6_0 h6_1 h6_2 h6_3 h6_4 h6_5 h12_0 h12_1 h12_2
  linarith only [hv, show 0 < (a:ℤ)^18 by positivity,
    show 0 ≤ (r:ℤ)^1 by positivity,
    show 0 ≤ (r:ℤ)^2 by positivity,
    show 0 ≤ (r:ℤ)^3 by positivity,
    show 0 ≤ (r:ℤ)^4 by positivity,
    show 0 ≤ (r:ℤ)^5 by positivity,
    h0_6, h0_7, h0_8, h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h12_0, h12_1, h12_2]

theorem row_height (a m r : ℕ) (ha : 99 ≤ a) (hr : 3 ≤ r)
    (ht : realPrefix a m (r+1) 6 / realPrefix a r (r+1) 6 =
          realPrefix a m (r+2) 6 / realPrefix a (r+1) (r+2) 6) :
    a^2 < 15*r :=
  positive_height a r ha hr (aux_dvd r (a^6) (tie_digits m 6 a r (by omega) ht 3 hr))

noncomputable def coeff (p : ℝ)  := 35/12*(1-p)

private lemma sextic_coeff (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1/7) (ht : -1 ≤ t) :
    let X := 1+t
    let Y := 1-p*t
    let B := X^5+X^4*Y+X^3*Y^2+X^2*Y^3+X*Y^4+Y^5
    let F := 105-630*p+105*p^2 + (322-1022*p+1022*p^2-322*p^3)*t +
      (357-882*p+882*p^2-882*p^3+357*p^4)*t^2 +
      (180-390*p+390*p^2-390*p^3+390*p^4-180*p^5)*t^3 +
      (35-70*p+70*p^2-70*p^3+70*p^4-70*p^5+35*p^6)*t^4
    (-(32)*B ≤ F ∧ F ≤ 32*B) := by
  intro x y B F
  have hx : 0 ≤ x := by unfold x; linarith
  have h₂ := mul_le_mul_of_nonneg_right hp' hp.le
  have h₃ := mul_le_mul_of_nonneg_right hp' (sq_nonneg p)
  have h₄ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ p^3 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ p^4 by positivity)
  have v₂ := sq_nonneg p
  have v₃ : 0 ≤ p^3 := by positivity
  have v₄ : 0 ≤ p^4 := by positivity
  have v₅ : 0 ≤ p^5 := by positivity
  have x₂ := sq_nonneg x
  have x₃ : 0 ≤ x^3 := by positivity
  have x₄ : 0 ≤ x^4 := by positivity
  have h₆ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ p^5 by positivity)
  have v₆ : 0 ≤ p^6 := by positivity
  have x₅ : 0 ≤ x^5 := by positivity
  have a5 : 23 ≤ 32-32*p+32*p^2-32*p^3+32*p^4-32*p^5 := by linarith
  have z5 := mul_le_mul_of_nonneg_right a5 x₅
  constructor
  · have a0 : 0 ≤ 27-10*p-35*p^2+80*p^3+197*p^4+142*p^5+35*p^6 := by linarith
    have a1 : 0 ≤ 40-180*p-300*p^2-280*p^3-432*p^4-420*p^5-140*p^6 := by linarith
    have a2 : 0 ≤ 59-164*p+164*p^2+476*p^3+439*p^4+440*p^5+210*p^6 := by linarith
    have a3 : 0 ≤ 72-142*p+142*p^2-142*p^3-338*p^4-220*p^5-140*p^6 := by linarith
    have a4 : 0 ≤ 67-102*p+102*p^2-102*p^3+102*p^4+90*p^5+35*p^6 := by linarith
    have z1 := mul_nonneg a1 hx
    have z2 := mul_nonneg a2 x₂
    have z3 := mul_nonneg a3 x₃
    have z4 := mul_nonneg a4 x₄
    unfold F B x y
    unfold x at z1 z2 z3 z4 z5 x₅
    linarith only [a0,z1,z2,z3,z4,z5,x₅]
  · have a0 : 23 ≤ 37+330*p+675*p^2+560*p^3+123*p^4-78*p^5-35*p^6 := by linarith
    have a1 : 0 ≤ 24+116*p-596*p^2-1384*p^3-784*p^4+100*p^5+140*p^6 := by linarith
    have a2 : 0 ≤ 5+100*p-100*p^2+740*p^3+1225*p^4+200*p^5-210*p^6 := by linarith
    have a3 : -8 ≤ -8+78*p-78*p^2+78*p^3-558*p^4-420*p^5+140*p^6 := by linarith
    have a4 : -3 ≤ -3+38*p-38*p^2+38*p^3-38*p^4+230*p^5-35*p^6 := by linarith
    have z1 := mul_nonneg a1 hx
    have z2 := mul_nonneg a2 x₂
    have z3 := mul_le_mul_of_nonneg_right a3 x₃
    have z4 := mul_le_mul_of_nonneg_right a4 x₄
    have bs : 0 ≤ 23-8*x^3-3*x^4+23*x^5 := by
      rcases le_total x 1 with hh|hh
      · have e3 := pow_le_pow_left₀ hx hh 3
        have e4 := pow_le_pow_left₀ hx hh 4
        rw [one_pow] at e3 e4
        linarith only [e3,e4,x₅]
      · linarith only [pow_le_pow_right₀ hh (by decide : 3 ≤ 5),
          pow_le_pow_right₀ hh (by decide : 4 ≤ 5),x₅]
    unfold F B x y
    unfold x at z1 z2 z3 z4 z5 bs
    linarith only [a0,z1,z2,z3,z4,z5,bs]

theorem sextic_local (p t z x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1/7) (ht : -1 ≤ t)
    (ht' : 0 ≤ 1-p*t) (_hz : 0 ≤ z) (hx : x=(1+t)*z) (hy : y=(1-p*t)*z) :
    let W := x^6-y^6
    let E := p*x^6+y^6-(1+p)*z^6-(5/2*p)*(t*W) + (p*coeff p)*(t^2*W)
    W ≤ 6*(1+p)*(t*x^6) ∧ 6*(1+p)*(t*y^6) ≤ W ∧
    t^2*x^6 ≤ t*W+t^2*W ∧
    -(8/3*p)*(t^3*W) ≤ E ∧ E ≤ (8/3*p)*(t^3*W) := by
  intro W E
  let X := 1+t
  let Y := 1-p*t
  let B := X^5+X^4*Y+X^3*Y^2+X^2*Y^3+X*Y^4+Y^5
  have hX : 0 ≤ X := by unfold X; linarith
  have hY : 0 ≤ Y := ht'
  have hW : W=(1+p)*t*B*z^6 := by unfold W B X Y; rw [hx,hy]; ring
  refine ⟨?_,?_,?_,?_⟩
  · have e : 6*(1+p)*(t*x^6)-W = (1+p)*t^2*z^6*(6*X^5+(1+p)*(5*X^4+4*X^3*Y+3*X^2*Y^2+2*X*Y^3+Y^4)) := by
      rw [hW,hx]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have e : W-6*(1+p)*(t*y^6) = (1+p)*t^2*z^6*(6*p*Y^5+(1+p)*(X^4+2*X^3*Y+3*X^2*Y^2+4*X*Y^3+5*Y^4)) := by
      rw [hW,hy]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have he : X^5 ≤ (1+p)*B := by
      unfold B
      nlinarith [show 0 ≤ X^4*Y+X^3*Y^2+X^2*Y^3+X*Y^4+Y^5 by positivity,mul_nonneg hp.le (show 0 ≤ X^5+X^4*Y+X^3*Y^2+X^2*Y^3+X*Y^4+Y^5 by positivity)]
    have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ X*t^2*z^6 by positivity)
    rw [hW,hx]
    unfold X at hw
    linarith only [hw]
  · let F := 105-630*p+105*p^2 + (322-1022*p+1022*p^2-322*p^3)*t +
      (357-882*p+882*p^2-882*p^3+357*p^4)*t^2 +
      (180-390*p+390*p^2-390*p^3+390*p^4-180*p^5)*t^3 +
      (35-70*p+70*p^2-70*p^3+70*p^4-70*p^5+35*p^6)*t^4
    let K := p*(1+p)*t^4*z^6/12
    have hb : -(32)*B ≤ F ∧ F ≤ 32*B := sextic_coeff p t hp hp' ht
    have he : E = K*F := by
      unfold E K F W
      rw [hx,hy]
      unfold coeff
      ring
    have he' : 8/3*p*(t^3*W)=32*(K*B) := by rw [hW];unfold K;ring
    have hk : 0 ≤ K := by unfold K; positivity
    rw [he,neg_mul,he']
    constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hk,mul_le_mul_of_nonneg_left hb.2 hk]

private lemma scalar (p h D M M₂ S₁ S₂ S₃ Z : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/7) (hh : 0 < h) (hh' : h ≤ 1/5)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hm' : M ≤ h*D)
    (hv : M₂ ≤ S₁+S₂)
    (e₁ : S₁=h*D) (e₂ : S₂=h*(2*M-h*D)) (e₃ : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hlo : -(8/3*p)*S₃ ≤ p*D+D-(1+p)*Z-(5/2*p)*S₁+(p*coeff p)*S₂)
    (hhi : p*D+D-(1+p)*Z-(5/2*p)*S₁+(p*coeff p)*S₂ ≤ (8/3*p)*S₃) :
    -(14)*p*h^2*D ≤ (1+p)*(D-Z)-(5/2*p)*h*D ∧
    (1+p)*(D-Z)-(5/2*p)*h*D ≤ 14*p*h^2*D := by
  have h2 : -(h^2*D) ≤ S₂ ∧ S₂ ≤ h^2*D := by
    constructor <;> nlinarith [mul_nonneg hh.le hm,mul_le_mul_of_nonneg_left hm' hh.le]
  have h3 : S₃ ≤ 4*h^2*D := by
    have hm₂ : M₂ ≤ h*D+h^2*D := by linarith [h2.2]
    nlinarith [mul_nonneg (sq_nonneg h) hm, mul_le_mul_of_nonneg_left hm₂ hh.le,
      mul_le_mul_of_nonneg_right hh' (show 0 ≤ h^2*D by positivity)]
  have hc : 0 ≤ coeff p ∧ coeff p ≤ 35/12 := by unfold coeff; constructor <;> linarith
  have hu : -(35/12)*(h^2*D) ≤ coeff p*S₂ ∧ coeff p*S₂ ≤ 35/12*(h^2*D) := by
    have := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ h^2*D by positivity)
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 hc.1,mul_le_mul_of_nonneg_left h2.2 hc.1]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hp.le,
    mul_le_mul_of_nonneg_left hu.2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le,
    congrArg (fun u : ℝ => (5/2*p)*u) e₁, hlo,hhi,show 0 ≤ p*h^2*D by positivity]

private lemma sum_shift (I : Finset ℕ) (x y t : ℕ → ℝ) (h : ℝ)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i) :
    (∑ i ∈ I, y i) = (∑ i ∈ I, x i) ∧
    (∑ i ∈ I, t i * y i) = (∑ i ∈ I, t i*x i) - h*(∑ i ∈ I, x i) ∧
    (∑ i ∈ I, t i*(x i-y i)) = h*(∑ i ∈ I, x i) ∧
    (∑ i ∈ I, (t i)^2*(x i-y i)) =
      h*(2*(∑ i ∈ I, t i*x i)-h*(∑ i ∈ I, x i)) ∧
    (∑ i ∈ I, (t i)^3*(x i-y i)) =
      h*(3*(∑ i ∈ I, (t i)^2*x i)-3*h*(∑ i ∈ I, t i*x i)+h^2*(∑ i ∈ I, x i)) := by
  have t0 := ht (fun _ => 1)
  simp only [one_mul,sub_self,zero_mul,Finset.sum_sub_distrib,Finset.sum_const_zero] at t0
  have t1 := ht (fun x => x)
  simp only [sub_sub_cancel,← Finset.mul_sum] at t1
  refine ⟨(sub_eq_zero.mp t0).symm,?_,t1,?_,?_⟩
  · simp only [mul_sub,Finset.sum_sub_distrib] at t1
    linarith
  · rw [ht (fun t => t^2)]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [ht (fun t => t^3)]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma aggregate (I : Finset ℕ) (x y z t : ℕ → ℝ) (p h : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/7) (hh : 0 < h) (hh' : h ≤ 1/5)
    (hd : 0 ≤ ∑ i ∈ I, x i)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i)
    (hk : ∀ i ∈ I,
      let W := x i - y i
      let E := p*x i+y i-(1+p)*z i-(5/2*p)*(t i*W)+(p*coeff p)*((t i)^2*W)
      W ≤ 6*(1+p)*(t i*x i) ∧ 6*(1+p)*(t i*y i) ≤ W ∧
      (t i)^2*x i ≤ t i*W+(t i)^2*W ∧
      -(8/3*p)*((t i)^3*W) ≤ E ∧ E ≤ (8/3*p)*((t i)^3*W)) :
    let D := ∑ i ∈ I, x i
    let Z := ∑ i ∈ I, z i
    (-(14)*p*h^2*D ≤ (1+p)*(D-Z)-(5/2*p)*h*D ∧
    (1+p)*(D-Z)-(5/2*p)*h*D ≤ 14*p*h^2*D) := by
  intro D Z
  obtain ⟨hy,hy',e₁,e₂,e₃⟩ := sum_shift I x y t h ht
  have h₁ := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).1)
  have h₂ := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.1)
  have h₃ := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.1)
  have hlo := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.2.1)
  have hhi := Finset.sum_le_sum (s:=I) (fun i hi => (hk i hi).2.2.2.2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hy,hy',
    sub_self] at h₁ h₂ h₃ hlo hhi
  apply scalar _ _ _ _ _ _ _ _ _ hp hp' hh hh' hd _ _ h₃ e₁ e₂ e₃ hlo hhi
  · exact nonneg_of_mul_nonneg_right h₁ (by positivity)
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₂ (by positivity))

noncomputable def angle (a : ℝ) (r i : ℕ) : ℝ :=
  (a+1)*i/((r : ℝ)+1)-a

private lemma row_x (a : ℝ) (r i : ℕ) (ha : 0 < a) (hi : i ≤ r+1) :
    (1-angle a r i) * (row a (r+1) i/(a+1)) = row a r i := by
  have hb : 0 < a+1 := by linarith
  have hs : (0:ℝ) < r+1 := by positivity
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq r i)
  simp only [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one] at h
  have ht : 1-angle a r i = (a+1)*((r:ℝ)+1-i)/(r+1) := by
    unfold angle
    field_simp
    ring
  rw [ht]
  unfold row
  field_simp
  first | linear_combination -(a^i)*h | linear_combination -h

private lemma row_y (a : ℝ) (r i : ℕ) (ha : 0 < a) (hi : i ≤ r+1) :
    (1+angle a r i/a) * (row a (r+1) i/(a+1)) = prev a r i := by
  have hx := row_x a r i ha hi
  have hy := pascal a r i
  have hb : 0 < a+1 := by linarith
  have hx' : (1-angle a r i)*row a (r+1) i = (a+1)*row a r i := by
    rw [← mul_div_assoc, div_eq_iff hb.ne'] at hx
    simpa [mul_comm] using hx
  field_simp
  linear_combination (a+1)*hy - hx'

private lemma weighted_shift (a : ℝ) (r : ℕ) (t : ℕ → ℝ) (h : ℝ)
    (he : ∀ i : ℕ, t (i+1)=t i-h) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.range (r+2), f (t i)*((row a r i)^6-(prev a r i)^6) =
      ∑ i ∈ Finset.range (r+2), (f (t i)-f (t i-h))*(row a r i)^6 := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ' (fun i => f (t i)*(prev a r i)^6),
    Finset.sum_range_succ (fun i => f (t i-h)*(row a r i)^6)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [he,prev,hz,zero_pow (by decide : (6:ℕ) ≠ 0),mul_zero,add_zero]

private lemma clear_scale (a s D Z : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h :
      let p := 1/a
      let h := (a+1)/s
      (-(14)*p*h^2*D ≤ (1+p)*(D-Z)-(5/2*p)*h*D ∧
      (1+p)*(D-Z)-(5/2*p)*h*D ≤ 14*p*h^2*D)) :
    -(14)*(a+1)*D ≤ s^2*(D-Z)-5/2*s*D ∧
    s^2*(D-Z)-5/2*s*D ≤ 14*(a+1)*D := by
  dsimp only at h
  have hb : 0 < a+1 := by linarith
  have hp : 0 < a*s^2/(a+1) := by positivity
  have e : a*s^2/(a+1)*((1+1/a)*(D-Z)-(5/2*(1/a))*((a+1)/s)*D)=s^2*(D-Z)-5/2*s*D := by
    field_simp
  have e' (c : ℝ) : a*s^2/(a+1)*(c*(1/a)*((a+1)/s)^2*D)=c*(a+1)*D := by
    field_simp
  have hi := mul_le_mul_of_nonneg_left h.1 hp.le
  have hj := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [e,e'] at hi hj
  exact ⟨hi,hj⟩

/-- The normalized sextic growth differs from 1−5/(2s) by at most
14(a+1)/s², uniformly in the row. -/
theorem sextic_growth (a : ℝ) (r : ℕ) (ha : 7 ≤ a) (hs : 5*(a+1) ≤ (r:ℝ)+1) :
    let s := (r:ℝ)+1
    let D := pref a r 6 r
    let Z := pref a (r+1) 6 (r+1)/(a+1)^6
    (-(14)*(a+1)*D ≤ s^2*(D-Z)-5/2*s*D ∧
    s^2*(D-Z)-5/2*s*D ≤ 14*(a+1)*D) := by
  intro s D Z
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by unfold s; positivity
  let p := 1/a
  let h := (a+1)/s
  let t := fun i : ℕ => -angle a r i
  let I := Finset.range (r+2)
  let X := fun i : ℕ => (row a r i)^6
  let Y := fun i : ℕ => (prev a r i)^6
  let W := fun i : ℕ => (row a (r+1) i/(a+1))^6
  have eD : D=∑ i ∈ I, X i := by
    unfold I X D pref
    rw [Finset.sum_range_succ _ (r+1)]
    simp [row]
  have eZ : Z=∑ i ∈ I, W i := by
    unfold Z I W pref
    simp only [div_pow, ← Finset.sum_div]
  have et (i : ℕ) : t (i+1)=t i-h := by
    unfold t h s angle
    push_cast
    ring
  have pp : 0 < p := by unfold p; positivity
  have pu : p ≤ 1/7 := by unfold p; field_simp; linarith
  have hh : 0 < h := by unfold h; positivity
  have hu : h ≤ 1/5 := by
    unfold h s
    field_simp
    linarith
  apply clear_scale a s D Z ha0 hs0
  rw [eD,eZ]
  apply aggregate I X Y W t p h pp pu hh hu _ (weighted_shift a r t h et)
  · intro i hi
    have hir : i ≤ r+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h₁ : -1 ≤ t i := by
      unfold t angle
      have hx : (a+1)*(i:ℝ)/(r+1) ≤ a+1 := by
        rw [div_le_iff₀ (by positivity : 0 < (r:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hir) (by positivity)
      linarith
    have h₂ : 0 ≤ 1-p*t i := by
      have hj : t i ≤ a := by
        unfold t angle
        linarith [show 0 ≤ (a+1)*(i:ℝ)/(r+1) by positivity]
      unfold p
      field_simp
      linarith
    have hx : row a r i=(1+t i)*(row a (r+1) i/(a+1)) := by
      rw [← row_x a r i ha0 hir]
      rfl
    have hy : prev a r i=(1-p*t i)*(row a (r+1) i/(a+1)) := by
      rw [← row_y a r i ha0 hir]
      unfold p t
      ring
    exact sextic_local p (t i) _ _ _ pp pu h₁ h₂ (by unfold row; positivity) hx hy
  · apply Finset.sum_nonneg
    intro i _
    unfold X row
    positivity

private lemma neg_taylor (l : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-x)^l ≤ 1-l*x+(l:ℝ)*(l-1)/2*x^2 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)).trans
    push_cast
    have w : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
      cases l with
      | zero => norm_num
      | succ l => push_cast; nlinarith
    linarith only [mul_nonneg w (show 0≤x^3 by positivity)]

private lemma taylor_row (l : ℕ) (b s d R : ℝ) (hl : 4 ≤ l)
    (hb : 0 < b) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ b)
    (he : d=s*(b-R)) :
    (b*s^2-l*d*s)*b^l ≤ b*s^2*R^l ∧
      b*s^2*R^l ≤ (b*s^2-l*d*s+(l:ℝ)^2*b/2)*b^l := by
  have sp : 0 < s := by linarith
  have hl' : (4:ℝ) ≤ l := by exact_mod_cast hl
  let t := d/(s*b)
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < s*b)]
    nlinarith
  have te : t*(s*b)=d := div_mul_cancel₀ _ (by positivity)
  have r : R=(1-t)*b := by
    apply mul_left_cancel₀ sp.ne'
    linarith only [he,te]
  have low : 1-(l:ℝ)*t ≤ (1-t)^l := by
    have h := one_add_mul_le_pow (show -2 ≤ -t by linarith) l
    simpa [sub_eq_add_neg] using h
  have high := neg_taylor l t t0 t1
  rw [r,mul_pow,← mul_assoc]
  have ets : (l:ℝ)*(s*b*t)*s=l*d*s := by rw [mul_comm (s*b) t,te]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [ets,mul_le_mul_of_nonneg_left low (show 0 ≤ b*s^2 by positivity)]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht : s*t ≤ 1 := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [te,hd']
    have ht' : (s*t)^2 ≤ 1 := by nlinarith [mul_nonneg sp.le t0]
    have h := mul_le_mul (show (l:ℝ)*(l-1) ≤ (l:ℝ)^2 by linarith) ht'
      (sq_nonneg _) (sq_nonneg (l:ℝ))
    linarith only [ets,mul_le_mul_of_nonneg_left high (show 0 ≤ b*s^2 by positivity),
      mul_le_mul_of_nonneg_left h hb.le]

private lemma scaled_growth (l : ℕ) (b s G D E : ℝ)
    (hb : 0 < b) (hd : 0 < D) (hg : G*D=E)
    (hw : -(14)*b*D ≤ s^2*(D-E/b^l)-5/2*s*D ∧
      s^2*(D-E/b^l)-5/2*s*D ≤ (14)*b*D) :
    (s^2-5/2*s-(14)*b)*b^l ≤ s^2*G ∧
    s^2*G ≤ (s^2-5/2*s+(14)*b)*b^l := by
  have hc : s^2*(D-E/b^l)-5/2*s*D =
      ((s^2-5/2*s)*b^l*D-s^2*E)/b^l := by
    field_simp
    ring
  rw [hc,le_div_iff₀ (by positivity : 0 < b^l),div_le_iff₀ (by positivity : 0 < b^l)] at hw
  rw [← hg] at hw
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [hw.1,hw.2]

private lemma logic_gap (b s d G R U : ℝ) (hb : 8 ≤ b) (hs : 1 ≤ s)
    (ht : (b*s^2-6*d*s)*b^6 ≤ b*s^2*R^6 ∧
      b*s^2*R^6 ≤ (b*s^2-6*d*s+36/2*b)*b^6)
    (hn : R^6+1/s ≤ G ∧ G ≤ R^6+30/(2*s))
    (hd : (s^2-5/2*s-14*b)*b^6 ≤ s^2*G ∧
      s^2*G ≤ (s^2-5/2*s+14*b)*b^6)
    (he : d=b-U) (hj : 12*U+1 ≤ 7*b ∨ 7*b ≤ 12*U) :
    12*U*s ≤ 7*b*s+34*b^2 ∧ 7*b*s ≤ 12*U*s+34*b^2 := by
  subst d
  have sp : 0 < s := by linarith
  have bp : 0 < b := by linarith
  have tp : 0 < b^6 := by positivity
  have u₁ : b*s^2*R^6 + b*s ≤ b*s^2*G := by
    have h := mul_le_mul_of_nonneg_left hn.1 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(1/s)=b*s by field_simp] at h
  have u₂ : b*s^2*G ≤ b*s^2*R^6 + 30/2*b*s := by
    have h := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ b*s^2 by positivity)
    rw [mul_add,show b*s^2*(30/(2*s))=30/2*b*s by field_simp] at h
    exact h
  have v₁ := mul_le_mul_of_nonneg_left hd.1 bp.le
  have v₂ := mul_le_mul_of_nonneg_left hd.2 bp.le
  constructor
  · apply le_of_mul_le_mul_right _ tp
    linarith only [ht.1,u₁,v₂,show 0 ≤ b*s by positivity,show 0 ≤ b^8 by positivity]
  · rcases hj with hj|hj
    · have h : 5000 ≤ b^5 := by
        have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hb 5
        norm_num at w
        linarith
      apply le_of_mul_le_mul_right _ tp
      linarith only [ht.2,u₂,v₁,mul_le_mul_of_nonneg_right hj (show 0 ≤ s*b^6 by positivity),
        mul_le_mul_of_nonneg_right h (show 0 ≤ b*s by positivity),
        mul_le_mul_of_nonneg_right hb (show 0 ≤ b^7 by positivity),
        show 0 ≤ b^8 by positivity]
    · nlinarith [mul_le_mul_of_nonneg_right hj sp.le]

theorem analytic_height (a m r u : ℕ) (ha : 7 ≤ a) (hm : 2*r+2 ≤ m)
    (hu : a*m=(2*a+1)*r+u) (hu' : u+2 ≤ a) (h6 : 5*(a+1) ≤ r+1)
    (ht : pref a m 6 r / pref a r 6 r = pref a m 6 (r+1) / pref a (r+1) 6 (r+1)) :
    12*u*(r+1) ≤ 7*(a+1)*(r+1)+34*(a+1)^2 ∧
    7*(a+1)*(r+1) ≤ 12*u*(r+1)+34*(a+1)^2 := by
  let A := (a:ℝ)
  let b := A+1
  let s := (r:ℝ)+1
  let d := b-u
  let R := A*((m:ℝ)-r)/s
  have hA : 7 ≤ A := by unfold A; exact_mod_cast ha
  have hAp : 0 < A := by linarith
  have hb : 8 ≤ b := by unfold b; linarith
  have hbp : 0 < b := by linarith
  have hsp : 0 < s := by unfold s; positivity
  have h6' : 5*b ≤ s := by unfold b A s; exact_mod_cast h6
  have hs : 1 ≤ s := by linarith
  have hM : s < (m:ℝ)-r := by
    unfold s
    linarith [show (2:ℝ)*r+2 ≤ m by exact_mod_cast hm]
  have he : R*s=A*((m:ℝ)-r) := div_mul_cancel₀ _ hsp.ne'
  have hr : 3 ≤ R := by
    apply le_of_mul_le_mul_right _ hsp
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hsp.le)
      (mul_le_mul_of_nonneg_left hM.le hAp.le)
  have hd : 0 ≤ d := by
    unfold d b
    linarith [show (u:ℝ)+2 ≤ A by unfold A; exact_mod_cast hu']
  have hd' : d ≤ b := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) u]
  have he' : d=s*(b-R) := by
    have hu : A*m=(2*A+1)*r+u := by unfold A; exact_mod_cast hu
    unfold d b s
    unfold s at he
    linarith only [hu,he]
  have hj : 12*(u:ℝ)+1 ≤ 7*b ∨ 7*b ≤ 12*u := by
    unfold b A
    rcases lt_or_ge (12*u) (7*(a+1)) with h|h
    · left;exact_mod_cast Nat.succ_le_of_lt h
    · right;exact_mod_cast h
  let G := pref A m 6 (r+1) / pref A m 6 r
  have np := pref_pos A m 6 r hAp
  have dp := pref_pos A r 6 r hAp
  have ep := pref_pos A (r+1) 6 (r+1) hAp
  have hG : G*pref A r 6 r = pref A (r+1) 6 (r+1) := by
    unfold G
    rw [div_mul_eq_mul_div,div_eq_iff np.ne',mul_comm (pref A (r+1) 6 (r+1))]
    exact ((div_eq_div_iff dp.ne' ep.ne').mp ht).symm
  have hN := numerator_growth A R m r 6 (by omega) (by omega) hAp hM.le he hr
  have hg : R^6+1/s ≤ G ∧ G ≤ R^6+5*6/(2*s) :=
    ⟨(le_div_iff₀ np).mpr hN.1,(div_le_iff₀ np).mpr hN.2⟩
  have hD := sextic_growth A r hA h6'
  have hlow := scaled_growth 6 b s G _ _ hbp dp hG hD
  have hpow := taylor_row 6 b s d R (by decide) hbp hs hd hd' he'
  have ht₀ : (b*s^2-6*d*s)*b^6 ≤ b*s^2*R^6 ∧
      b*s^2*R^6 ≤ (b*s^2-6*d*s+36/2*b)*b^6 := by
    push_cast at hpow
    constructor <;> linarith only [hpow.1,hpow.2]
  have h := logic_gap b s d G R u hb hs ht₀ (by rw [show (5:ℝ)*6=30 by norm_num] at hg; exact hg) hlow rfl hj
  unfold b A s at h
  exact_mod_cast h

private def H (x : ℕ) := x*(x^2+3)*(3*x^2+1)
private def Q (x : ℕ) := 64+335*x^2+105*x^4

private def third (n x : ℕ) :=
  if n%3 = 0 then H x / 3 else H x * ((2*n+1)/3)

private def opp (n k : ℕ) := (n-k%n)%n

private def advance (n x : ℕ) :=
  (x + opp n (third n x * Q x * (n/2+1)^6))%n

private def lift (a x : ℕ) :=
  advance (a^4) (advance (a^2) x)

private def pairs (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 =>
    let d := 2*i+1
    if n%d = 0 then d::(n/d)::pairs n i else pairs n i

private def testOffset (a v : ℕ) : Bool :=
  let u := v/12
  let x := (2*a+1-2*u)%a
  let y := lift a x
  !(v%12 == 0 && decide (a < 6*u) && decide (u+2 ≤ a) && (H x % a == 0) &&
    y%2 == 1 && decide (y ≤ 34*(a+1)^2) && H y % a^6 == 0)

private def testWeight (w a : ℕ) : Bool :=
  if a < 7 then true else testOffset a (7*a+6+w) && testOffset a (7*a+6-w)

private def B (w : ℕ) := if w%3=0 then 3*(w/3)^2+4 else w^2+12

private def C (w : ℕ) := if w%3=0 then (w/3)^2+12 else w^2+108

private def testRow (w : ℕ) : Bool :=
  let n := (w+11)/2+1
  (pairs w 12).all fun d => (pairs (B w) n).all fun e =>
    (pairs (C w) n).all fun f => testWeight w (d*(e*f))

private def rows (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => testRow (2*(s+i)+1) && rows s i

private def R (x : ℕ) := 5*x^4+10*x^2+1

private lemma H_mod (x y n : ℕ) (hx : y ≡ x [MOD n]) (hy : n ∣ H y) : n ∣ H x := by
  have h : H y ≡ H x [MOD n] :=
    (hx.mul ((hx.pow 2).add_right 3)).mul (((hx.pow 2).mul_left 3).add_right 1)
  exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hy))

private lemma increment (n y x : ℕ) (hx : y ≡ x [MOD n]) (hy : n^3 ∣ H y) :
    (n:ℤ)^2 ∣ (third (n^2) x:ℤ)+(R x:ℤ)*((y:ℤ)-x) := by
  let d := (y:ℤ)-x
  let A := 10*(x:ℤ)^3+10*(x:ℤ)^2*d+5*(x:ℤ)*d^2+d^3+10*(x:ℤ)
  have h : (H y:ℤ)= (H x:ℤ)+3*(R x:ℤ)*d + d^2*(3*A+10*d) := by
    unfold A d H R
    push_cast
    ring
  have hd : (n:ℤ) ∣ d := Nat.modEq_iff_dvd.mp hx.symm
  have hv := pow_dvd_pow_of_dvd hd 2
  have hy' : (n:ℤ)^3 ∣ (H y:ℤ) := by exact_mod_cast hy
  obtain ⟨j,hj⟩ := hd
  obtain ⟨q,hq⟩ := hy'
  obtain ⟨k,hk⟩ := hv
  have hx' : n ∣ H x := H_mod _ _ _ hx ((dvd_pow_self n (by decide : (3:ℕ) ≠ 0)).trans hy)
  change (n:ℤ)^2 ∣ (third (n^2) x:ℤ)+(R x:ℤ)*d
  unfold third
  split_ifs with h₃
  · have hn := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h₃)
    have hu : (H x:ℤ)=3*((H x/3:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (hn.trans hx')).symm
    obtain ⟨b,hb⟩ := hn
    have hb' : (n:ℤ)=3*b := by exact_mod_cast hb
    refine ⟨(b:ℤ)*q-k*(A+10*b*j), ?_⟩
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -h + hq - hu - (3*A+10*d)*hk - 10*(n:ℤ)^2*k*hj +
      (n:ℤ)^2*(q-10*k*j)*hb'
  · have hm : n^2%3=1 := by
      rw [Nat.pow_mod] at h₃ ⊢
      rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h'|h'|h'
      · rw [h'] at h₃
        contradiction
      · rw [h']
      · rw [h']
    let c := (2*n^2+1)/3
    have hc : 3*(c:ℤ)=2*(n:ℤ)^2+1 := by
      exact_mod_cast (show 3*c=2*n^2+1 by unfold c;omega)
    rw [Nat.cast_mul]
    refine ⟨(c:ℤ)*(n*q-k*(3*A+10*d))-2*(R x:ℤ)*d,?_⟩
    change (H x:ℤ)*c+_ = _
    linear_combination -(c:ℤ)*h+(c:ℤ)*hq-(c:ℤ)*(3*A+10*d)*hk-(R x:ℤ)*d*hc

private lemma neg_cast (n z : ℕ) (hn : 0 < n) :
    (opp n z : ZMod n) = -(z : ZMod n) := by
  rw [opp,ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hn).le,ZMod.natCast_self,
    ZMod.natCast_mod,zero_sub]

private lemma advance_correct (n y x : ℕ) (ho : Odd n)
    (hx : y ≡ x [MOD n]) (hy : n^3 ∣ H y) :
    y ≡ advance (n^2) x [MOD n^2] := by
  let S := ZMod (n^2)
  have hm : (third (n^2) x:S)+(R x:S)*((y:S)-x)=0 := by
    have hv : ((n^2:ℕ):ℤ) ∣ (third (n^2) x:ℤ)+(R x:ℤ)*((y:ℤ)-x) := by
      rw [Nat.cast_pow]
      exact increment _ _ _ hx hy
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    push_cast at h
    exact h
  have he : (H x:S)*((y:S)-x)=0 := by
    have hd := H_mod _ _ _ hx ((dvd_pow_self n (by decide : (3:ℕ) ≠ 0)).trans hy)
    have hv : ((n^2:ℕ):ℤ) ∣ (H x:ℤ)*((y:ℤ)-x) := by
      rw [Nat.cast_pow,pow_two]
      exact mul_dvd_mul (by exact_mod_cast hd) (Nat.modEq_iff_dvd.mp hx.symm)
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    push_cast at h
    exact h
  have hi : (R x:S)*Q x=64+(H x:S)*(325*x+175*(x:S)^3) := by
    unfold R Q H S
    push_cast
    ring
  have hh : (third (n^2) x:S)*Q x + 64*((y:S)-x)=0 := by
    linear_combination (Q x:S)*hm-((y:S)-x)*hi-(325*(x:S)+175*(x:S)^3)*he
  have hpos : 0 < n := by obtain ⟨k,hk⟩ := ho;omega
  let u := n^2/2+1
  have hu : (64:S)*(u:S)^6=1 := by
    have h0 : 2*u=n^2+1 := by
      obtain ⟨k,hk⟩ := (ho.pow : Odd (n^2))
      unfold u
      omega
    have h := congrArg (fun k : ℕ => (k:ZMod (n^2))) h0
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,zero_add] at h
    have h' : (2:S)*u=1 := h
    rw [show (64:S)=(2:S)^6 by norm_num,←mul_pow,h',one_pow]
  rw [← ZMod.natCast_eq_natCast_iff,advance,ZMod.natCast_mod,Nat.cast_add,
    neg_cast _ _ (by positivity),Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  change (y:S)=x + -((third (n^2) x:S)*Q x*(u:S)^6)
  linear_combination (u:S)^6*hh-((y:S)-x)*hu

theorem lift_exact (a y x : ℕ) (ho : Odd a) (hu : y<a^4)
    (hy : a^6 ∣ H y) (hx : y ≡ x [MOD a]) : lift a x = y := by
  have hl := advance_correct _ _ _ ho hx ((Nat.pow_dvd_pow a (by decide : 3 ≤ 6)).trans hy)
  have hll := advance_correct _ _ _ (ho.pow : Odd (a^2)) hl (by rw [←pow_mul];exact hy)
  rw [←pow_mul,show 2*2=4 by rfl] at hll
  have hh : lift a x < a^4 := Nat.mod_lt _ (by omega)
  change y%(a^4)=lift a x%(a^4) at hll
  rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hh] at hll
  exact hll.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block_0 : rows 0 66 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block_66 : rows 66 66 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block_132 : rows 132 66 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem block_198 : rows 198 64 = true := by decide +kernel

private lemma paired (n i k : ℕ) (hi : i<k) (hd : 2*i+1 ∣ n) :
    2*i+1 ∈ pairs n k ∧ n/(2*i+1) ∈ pairs n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pairs]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · subst i
      rw [if_pos (Nat.mod_eq_zero_of_dvd hd)]
      simp
    · have ⟨h1,h2⟩ := ih h
      split_ifs <;> simp [h1,h2]

private lemma pair_mem (n d k : ℕ) (ho : Odd n) (hb : n ≤ (2*k)^2) (hd : d ∣ n) :
    d ∈ pairs n k := by
  have test (q : ℕ) (hq : q ∣ n) (hu : q < 2*k) :
      q ∈ pairs n k ∧ n/q ∈ pairs n k := by
    obtain ⟨j,rfl⟩ := ho.of_dvd_nat hq
    exact paired n j k (by omega) hq
  by_cases hu : d < 2*k
  · exact (test d hd hu).1
  obtain ⟨u,he⟩ := hd
  have hd' : u ∣ n := ⟨d,by rw [he,mul_comm]⟩
  have hv : u < 2*k := by
    by_contra! hv
    have ho1 := Nat.odd_iff.mp (ho.of_dvd_nat hd')
    have ho2 := Nat.odd_iff.mp (ho.of_dvd_nat (show d ∣ n from ⟨u,he⟩))
    have h := Nat.mul_lt_mul_of_lt_of_lt (by omega : 2*k < d) (by omega : 2*k < u)
    rw [he,pow_two] at hb
    exact (not_lt_of_ge hb) h
  have h := (test u hd' hv).2
  have ho1 := Nat.odd_iff.mp (ho.of_dvd_nat hd')
  rw [he,Nat.mul_div_cancel _ (show 0 < u by omega)] at h
  rwa [he]

private lemma row_sound (s n i : ℕ) (hi : i<n) (h : rows s n = true) :
    testRow (2*(s+i)+1)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · subst i; exact h.1
    · exact ih he h.2

private lemma full_row (i : ℕ) (hi : i<262) : testRow (2*i+1)=true := by
  by_cases h₀ : i < 66
  · simpa only [zero_add] using row_sound 0 66 i h₀ block_0
  by_cases h₁ : i < 132
  · have h := row_sound 66 66 (i-66) (by omega) block_66
    rwa [show 66+(i-66)=i by omega] at h
  by_cases h₂ : i < 198
  · have h := row_sound 132 66 (i-132) (by omega) block_132
    rwa [show 132+(i-132)=i by omega] at h
  · have h := row_sound 198 64 (i-198) (by omega) block_198
    rwa [show 198+(i-198)=i by omega] at h

private lemma divisor_size (w : ℕ) (ho : Odd w) :
    Odd (B w) ∧ Odd (C w) ∧ B w ≤ (2*((w+11)/2+1))^2 ∧
    C w ≤ (2*((w+11)/2+1))^2 := by
  have hb := Nat.pow_le_pow_left (by omega : w+11 ≤ 2*((w+11)/2+1)) 2
  have hw := Nat.odd_iff.mp ho
  unfold B C
  split_ifs with h
  · have hu : w/3%2=1 := by omega
    have h' : w=3*(w/3) := by omega
    have ht := Nat.pow_le_pow_left h'.le 2
    have hv := Nat.pow_le_pow_left h'.ge 2
    refine ⟨?_,?_,?_,?_⟩
    · rw [Nat.odd_iff,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,hu]
    · rw [Nat.odd_iff,Nat.add_mod,Nat.pow_mod,hu]
    · nlinarith [Nat.zero_le w]
    · nlinarith [Nat.zero_le w]
  · refine ⟨?_,?_,?_,?_⟩
    · rw [Nat.odd_iff,Nat.add_mod,Nat.pow_mod,hw]
    · rw [Nat.odd_iff,Nat.add_mod,Nat.pow_mod,hw]
    · nlinarith [Nat.zero_le w]
    · nlinarith [Nat.zero_le w]

private lemma divisor_sound (a w : ℕ) (ho : Odd w) (hw : w ≤ 523)
    (hd : a ∣ w*(B w*C w)) : testWeight w a = true := by
  obtain ⟨d,h,hD,hh,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨e,f,he,hf,rfl⟩ := Nat.dvd_mul.mp hh
  obtain ⟨hB,hC,bB,bC⟩ := divisor_size w ho
  have hr : testRow w = true := by
    obtain ⟨i,rfl⟩ := ho
    exact full_row i (by omega)
  unfold testRow at hr
  dsimp only at hr
  have h₁ := List.all_eq_true.mp hr d (pair_mem w d 12 ho (by omega) hD)
  have h₂ := List.all_eq_true.mp h₁ e (pair_mem _ _ _ hB bB he)
  exact List.all_eq_true.mp h₂ f (pair_mem _ _ _ hC bC hf)

private lemma integer_root (a r : ℕ) (hf : (a:ℤ)^6 ∣ ((r:ℤ)+1)^6-(r:ℤ)^6) :
    a^6 ∣ H (2*r+1) := by
  have h : (H (2*r+1):ℤ) = 16*(((r:ℤ)+1)^6-(r:ℤ)^6) := by
    unfold H
    push_cast
    ring
  have hv : (a:ℤ)^6 ∣ (H (2*r+1):ℤ) := by rw [h]; exact dvd_mul_of_dvd_right hf _
  exact_mod_cast hv

private lemma strip_factor (a w : ℕ) (v : ZMod a) (hv : v*(v^2+3)*(3*v^2+1)=0)
    (hw : (w:ZMod a)=6*v) : a ∣ w*(B w*C w) := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold B C
  split_ifs with h
  · let z : ZMod a := ↑(w/3)
    have he : (w:ZMod a)=3*z := by
      unfold z
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n:ZMod a)) (show w=3*(w/3) by omega)
    have hu : 3*z=6*v := he.symm.trans hw
    push_cast
    rw [he]
    change 3*z*((3*z^2+4)*(z^2+12))=0
    linear_combination 96*hv+
      (3*(z^4+2*z^3*v+4*z^2*v^2+8*z*v^3+16*v^4)+40*(z^2+2*z*v+4*v^2)+48)*hu
  · push_cast
    rw [hw]
    linear_combination 2592*hv

private lemma reject (a u y : ℕ) (ha : 7 ≤ a) (ho : Odd a) (hu : u+2 ≤ a)
    (hc : a < 6*u) (hy : a^6 ∣ H y) (he : y%2=1) (hb : y ≤ 34*(a+1)^2)
    (hx : y ≡ (2*a+1-2*u)%a [MOD a]) : testOffset a (12*u) = false := by
  have hu' : y < a^4 := by
    have hh : 6*(a+1) ≤ a^2 := by nlinarith
    linarith only [hb,Nat.pow_le_pow_left hh 2,show 0 < (a+1)^2 by positivity]
  have hl := lift_exact _ _ _ ho hu' hy hx
  have hx' := H_mod _ _ _ hx ((dvd_pow_self a (by decide : (6:ℕ) ≠ 0)).trans hy)
  unfold testOffset
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 12),hl]
  simp [Nat.mod_eq_zero_of_dvd hx',Nat.mod_eq_zero_of_dvd hy,hc,hu,he,hb]

theorem discharge (a m r u : ℕ) (ha : 7 ≤ a) (ho : Odd a)
    (hu : a*m=(2*a+1)*r+u) (hu' : u+2 ≤ a) (hc : a < 6*u)
    (hu₁ : 12*u ≤ 7*(a+1)+522) (hu₂ : 7*(a+1) ≤ 12*u+522)
    (hb : 2*r+1 ≤ 34*(a+1)^2) (hf : (a:ℤ)^6 ∣ ((r:ℤ)+1)^6-(r:ℤ)^6) : False := by
  have hy := integer_root a r hf
  have hv : ((2*r+1:ℕ):ZMod a)*(((2*r+1:ℕ):ZMod a)^2+3)*
      (3*((2*r+1:ℕ):ZMod a)^2+1)=0 := by
    have hd := (dvd_pow_self a (by decide : (6:ℕ) ≠ 0)).trans hy
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    unfold H at h
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h ⊢
    exact h
  have he : (r:ZMod a)+u=0 := by
    have hh := congrArg (fun n : ℕ => (n:ZMod a)) hu
    push_cast at hh
    simpa only [ZMod.natCast_self,zero_mul,mul_zero,zero_add,one_mul] using hh.symm
  have hx : 2*r+1 ≡ (2*a+1-2*u)%a [MOD a] := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_mod,Nat.cast_sub (by omega : 2*u ≤ 2*a+1)]
    push_cast
    rw [ZMod.natCast_self]
    linear_combination 2*he
  have hre := reject a u _ ha ho hu' hc hy (by omega) hb hx
  have ha1 := Nat.odd_iff.mp ho
  rcases le_total (12*u) (7*a+6) with h|h
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h
    have hw' : (w:ZMod a)=6*((2*r+1:ℕ):ZMod a) := by
      have h' := congrArg (fun n : ℕ => (n:ZMod a)) hw
      push_cast at h' ⊢
      rw [ZMod.natCast_self] at h'
      linear_combination -12*he - h'
    have hd := strip_factor a w _ hv hw'
    have hp := divisor_sound a w (Nat.odd_iff.mpr (by omega)) (by omega) hd
    rw [testWeight,if_neg (by omega : ¬a<7),Bool.and_eq_true,
      show 7*a+6-w=12*u by omega,hre] at hp
    exact Bool.false_ne_true hp.2
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h
    have hw' : (w:ZMod a)=6*(-((2*r+1:ℕ):ZMod a)) := by
      have h' := congrArg (fun n : ℕ => (n:ZMod a)) hw
      push_cast at h' ⊢
      rw [ZMod.natCast_self] at h'
      linear_combination 12*he - h'
    have hd := strip_factor a w _ (by linear_combination -hv) hw'
    have hp := divisor_sound a w (Nat.odd_iff.mpr (by omega)) (by omega) hd
    rw [testWeight,if_neg (by omega : ¬a<7),Bool.and_eq_true,←hw,hre] at hp
    exact Bool.false_ne_true hp.1

private lemma final_window (a r u : ℕ) (ha : 7 ≤ a) (ho : Odd a)
    (hu : u+2 ≤ a) (hc : a < 6*u) (hne : 12*u ≠ 7*(a+1))
    (hs : 99 ≤ a → a^2 < 15*r)
    (hg : 5*(a+1) ≤ r+1 →
      12*u*(r+1) ≤ 7*(a+1)*(r+1)+34*(a+1)^2 ∧
      7*(a+1)*(r+1) ≤ 12*u*(r+1)+34*(a+1)^2) :
    12*u ≤ 7*(a+1)+522 ∧ 7*(a+1) ≤ 12*u+522 ∧ 2*r+1 ≤ 34*(a+1)^2 := by
  have hw : 12*u*(r+1) ≤ 7*(a+1)*(r+1)+34*(a+1)^2 ∧
      7*(a+1)*(r+1) ≤ 12*u*(r+1)+34*(a+1)^2 := by
    by_cases h : 5*(a+1) ≤ r+1
    · exact hg h
    have h1 : 12*u ≤ 7*(a+1)+5*(a+1) := by omega
    have h2 : 7*(a+1) ≤ 12*u+5*(a+1) := by omega
    have h3 := Nat.mul_le_mul_left (5*(a+1)) (le_of_not_ge h)
    constructor
    · linarith only [Nat.mul_le_mul_right (r+1) h1,h3,show 0 ≤ (a+1)^2 by positivity]
    · linarith only [Nat.mul_le_mul_right (r+1) h2,h3,show 0 ≤ (a+1)^2 by positivity]
  have ha1 := Nat.odd_iff.mp ho
  have hrow : 2*r+1 ≤ 34*(a+1)^2 := by
    rcases (show 12*u+2 ≤ 7*(a+1) ∨ 7*(a+1)+2 ≤ 12*u by omega) with h|h
    · linarith only [Nat.mul_le_mul_right (r+1) h,hw.2]
    · linarith only [Nat.mul_le_mul_right (r+1) h,hw.1]
  by_cases h99 : 99 ≤ a
  · have hf : 34*(a+1)^2 < 522*(r+1) := by
      have h : 99*(a+1) ≤ 100*a := by omega
      linarith only [hs h99,Nat.pow_le_pow_left h 2,show 0 ≤ r by omega]
    refine ⟨?_,?_,hrow⟩
    · by_contra! h
      have h' := Nat.mul_le_mul_right (r+1) h.le
      linarith only [h',hf,hw.1]
    · by_contra! h
      have h' := Nat.mul_le_mul_right (r+1) h.le
      linarith only [h',hf,hw.2]
  · exact ⟨by omega,by omega,hrow⟩

theorem right_six (a m r : ℕ) (ha : 7 ≤ a) (ho : Odd a) (hr : 2 ≤ r) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r) (hc : 6*((2*a+1)*r)+a < 6*(a*m))
    (hf : (a : ℤ)^6 ∣ ((r:ℤ)+1)^6-(r:ℤ)^6)
    (hne : 12*(a*m) ≠ 12*((2*a+1)*r)+7*(a+1))
    (ht : pref a m 6 r / pref a r 6 r = pref a m 6 (r+1) / pref a (r+1) 6 (r+1)) : False := by
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  have hu : (2*a+1)*r ≤ a*m := by omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hu' : u+2 ≤ a := by omega
  have hua : a < 6*u := by omega
  have hne' : 12*u ≠ 7*(a+1) := by omega
  have h₀ := first_height m 6 a r (by decide) (by omega) (by omega) ht
  have hs := fun (h99 : 99 ≤ a) => row_height a m r h99 (by omega) ht
  obtain ⟨h₁,h₂,h₃⟩ := final_window a r u ha ho hu' hua hne' hs
    (fun h5 => analytic_height a m r u ha hm hu hu' h5 ht)
  exact discharge a m r u ha ho hu hu' hua h₁ h₂ h₃ hf

end Sixth

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := Sixth.right_six
