import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exponent five, uniformly in the remaining odd weights

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Scott Schubr's eighth edition (doi:10.5281/zenodo.25612362) of *Location and uniqueness of the
maximum in generalized Glasby–Paseman sequences* treats each fixed
odd weight for sufficiently large m, and weight one at exponent five.
Here we rule out the quintic right-boundary tie under the indicated
digit, prime and window conditions for every odd weight at least five.
Schubr, Lemma 5.1, gives the underlying successive congruence.
i-kacba's R1.H3.R1 supplies the first digit. We use pRizz's prime test in
R1.H3.R1.H2.R1 and extend its two-digit argument. We build on the
Pascal moment estimates from the preceding proofs on this branch.
No asymptotic result is assumed.

Write z=a^5, b=a+1, s=r+1, u=am−(2a+1)r, and J=10u−6b.
The prime test implies a ≡ 1 mod 10, so a≥11. Every tie gives the
denominator-difference congruence at every precision M≤r. At M=3
we exhibit a positive integer polynomial F in r,z of row degrees
7,4,2 at z-powers 0,1,2. The displayed identities for its multiplier
show z^3 divides F. If 11r≤a² then 0<F<z^3. This proves a²<11r.

For s≥5b the normalized denominator growth differs from 1−2/s by
at most 8b/s². Comparison with the prefix gives |J|s≤20b², which
also holds for the smaller rows by the window. Therefore |J|≤262
and y=10r+5 ≤ 100b² < a^4. Set P(X)=X^4+50X²+125 and w=|J+1|.
Then y ≡ ±w mod a and a^4 divides P(y), so a divides P(w)/16.
An explicit Newton step lifts each residue twice and determines y.
The final kernel calculation checks both orientations, pairing the
divisors of P(w)/16. The search bounds are consequences of the proof.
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

namespace Fifth
open RightWindow ModeAuxiliary

private def u0 (x : ℤ) : ℤ :=
  5184000 + 6739200*x + 17625600*x^2 + 28512000*x^3

private def u1 (x : ℤ) : ℤ :=
  1836560 - 2455920*x + 2766960*x^2 - 745200*x^3 - 2656800*x^4 + 5022000*x^5
    - 5346000*x^6 + 2462400*x^7 - 1782000*x^8

private def u2 (x : ℤ) : ℤ :=
  66128 - 229952*x + 490064*x^2 - 812080*x^3 + 1128640*x^4 - 1366065*x^5
    + 1236500*x^6 - 671835*x^7 - 180850*x^8 + 840700*x^9
    - 966800*x^10 + 684025*x^11 - 284450*x^12 + 100375*x^13

private def f0 (x : ℤ) : ℤ :=
  324000 + 2041200*x + 6447600*x^2 + 14742000*x^3 + 25758000*x^4 + 30942000*x^5
    + 23328000*x^6 + 8910000*x^7

private def f1 (x : ℤ) : ℤ :=
  114785 + 420430*x + 553310*x^2 + 431000*x^3 + 369400*x^4

private def f2 (x : ℤ) : ℤ :=
  4133 + 6293*x + 99*x^2

private def g0 (x : ℕ) : ℕ :=
  324000 + 2041200*x + 6447600*x^2 + 14742000*x^3 + 25758000*x^4 + 30942000*x^5
    + 23328000*x^6 + 8910000*x^7

private def g1 (x : ℕ) : ℕ :=
  114785 + 420430*x + 553310*x^2 + 431000*x^3 + 369400*x^4

private def g2 (x : ℕ) : ℕ :=
  4133 + 6293*x + 99*x^2

private def q0 (x : ℤ) := 7776*((x+1)^5-x^5)
private def q1 (x : ℤ) := 243*(((x+1)*x)^5-(x*(x-1))^5)
private def q2 (x : ℤ) := ((x+1)*x*(x-1))^5-(x*(x-1)*(x-2))^5

private lemma gap_eq (r z : ℕ) :
    7776*gap 5 3 r z = q0 r + z*q1 r+(z:ℤ)^2*q2 r := by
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
  unfold q0 q1 q2
  rw [←g',←k,←e',←f]
  simp only [gap,tail,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.choose_one_right]
  push_cast
  ring

private lemma id0 (x : ℤ) : 124416*f0 x = u0 x*q0 x := by
  unfold f0 u0 q0
  ring

private lemma id1 (x : ℤ) : 124416*f1 x = u0 x*q1 x + u1 x*q0 x := by
  unfold f1 u0 u1 q0 q1
  ring

private lemma id2 (x : ℤ) : 124416*f2 x = u0 x*q2 x + u1 x*q1 x + u2 x*q0 x := by
  unfold f2 u0 u1 u2 q0 q1 q2
  ring

private def aux (r z : ℕ) : ℕ := g0 r + z*g1 r+z^2*g2 r

private lemma aux_eq (r z : ℕ) :
    (aux r z : ℤ) = f0 r + z*f1 r+(z:ℤ)^2*f2 r := by
  unfold aux g0 g1 g2 f0 f1 f2
  push_cast
  ring

private lemma aux_identity (r z : ℕ) :
    ∃ u v : ℤ, 124416*(aux r z:ℤ) = u*gap 5 3 r z+(z:ℤ)^3*v := by
  refine ⟨(u0 r + z*u1 r+(z:ℤ)^2*u2 r)*7776,
    -(u1 r*q2 r + u2 r*q1 r + z*u2 r*q2 r),?_⟩
  rw [aux_eq,mul_assoc _ (7776:ℤ),gap_eq]
  linear_combination id0 r + (z:ℤ)*(id1 r) + (z:ℤ)^2*(id2 r)

theorem aux_dvd (r z : ℕ) (hc : z.Coprime 124416)
    (hd : (z:ℤ)^3 ∣ gap 5 3 r z) : z^3 ∣ aux r z := by
  obtain ⟨u,v,h⟩ := aux_identity r z
  have h' : (z:ℤ)^3 ∣ 124416*(aux r z:ℤ) :=
    h.symm ▸ dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_right _ v)
  have hn : z^3 ∣ 124416*aux r z := by exact_mod_cast h'
  exact (hc.pow_left 3).dvd_of_dvd_mul_left hn

private lemma monomial (a r j k : ℕ) (ha : 11 ≤ a) (hr : 11*r ≤ a^2) (hg : 2*j+k ≤ 15) :
    11^15*(r^j*a^k) ≤ 11^(j+k)*a^15 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hg
  rw [hu]
  calc
    _ = 11^(j+k)*((11*r)^j*a^k*11^u) := by
      rw [mul_pow]
      simp only [pow_add,two_mul]
      ring
    _ ≤ 11^(j+k)*((a^2)^j*a^k*a^u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)) (Nat.pow_le_pow_left ha _))
    _ = _ := by rw [←pow_mul,pow_add a,pow_add a]

private lemma positive_height (a r : ℕ) (ha : 11 ≤ a) (hd : (a^5)^3 ∣ aux r (a^5)) :
    a^2 < 11*r := by
  have hp : 0 < aux r (a^5) := by unfold aux g0 g1 g2;positivity
  have hv := Nat.le_of_dvd hp hd
  by_contra! hr
  have h (j k : ℕ) (hjk : 2*j+k ≤ 15) := monomial a r j k ha hr hjk
  unfold aux g0 g1 g2 at hv
  have h0_0 := h 0 0 (by decide)
  have h0_1 := h 1 0 (by decide)
  have h0_2 := h 2 0 (by decide)
  have h0_3 := h 3 0 (by decide)
  have h0_4 := h 4 0 (by decide)
  have h0_5 := h 5 0 (by decide)
  have h0_6 := h 6 0 (by decide)
  have h0_7 := h 7 0 (by decide)
  have h5_0 := h 0 5 (by decide)
  have h5_1 := h 1 5 (by decide)
  have h5_2 := h 2 5 (by decide)
  have h5_3 := h 3 5 (by decide)
  have h5_4 := h 4 5 (by decide)
  have h10_0 := h 0 10 (by decide)
  have h10_1 := h 1 10 (by decide)
  have h10_2 := h 2 10 (by decide)
  norm_num at h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 h5_0 h5_1 h5_2 h5_3 h5_4 h10_0 h10_1 h10_2
  linarith only [hv, show 0 < a^15 by positivity, h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h5_0, h5_1, h5_2, h5_3, h5_4, h10_0, h10_1, h10_2]

theorem row_height (a m r : ℕ) (ha : 11 ≤ a) (hr : 3 ≤ r) (hc : a.Coprime 124416)
    (ht : realPrefix a m (r+1) 5 / realPrefix a r (r+1) 5 =
          realPrefix a m (r+2) 5 / realPrefix a (r+1) (r+2) 5) :
    a^2 < 11*r :=
  positive_height a r ha (aux_dvd r (a^5) (hc.pow_left 5)
    (tie_digits m 5 a r (by omega) ht 3 hr))

noncomputable def coeff (p : ℝ) := 2*(1-p)

private lemma quintic_coeff (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1/11) (ht : -1 ≤ t) :
    let X := 1+t
    let Y := 1-p*t
    let B := X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4
    let F := 5-25*p+5*p^2 + (11-31*p+31*p^2-11*p^3)*t +
      (8-18*p+18*p^2-18*p^3+8*p^4)*t^2 + (2-4*p+4*p^2-4*p^3+4*p^4-2*p^5)*t^3
    (-(4/3)*B ≤ F ∧ F ≤ 4/3*B) := by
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
  have a4 : 3 ≤ 4-4*p+4*p^2-4*p^3+4*p^4 := by linarith
  have z4 := mul_le_mul_of_nonneg_right a4 x₄
  constructor
  · have a0 : 0 ≤ 4-8*p-12*p^2+7*p^3+16*p^4+6*p^5 := by linarith
    have a1 : 0 ≤ 7-25*p-15*p^2-5*p^3-28*p^4-18*p^5 := by linarith
    have a2 : 0 ≤ 10-22*p+22*p^2+18*p^3+12*p^4+18*p^5 := by linarith
    have a3 : 0 ≤ 10-16*p+16*p^2-16*p^3-4*p^4-6*p^5 := by linarith
    have z1 := mul_nonneg a1 hx
    have z2 := mul_nonneg a2 x₂
    have z3 := mul_nonneg a3 x₃
    unfold F B x y
    unfold x at z1 z2 z3 z4 x₄
    linarith only [a0,z1,z2,z3,z4,x₄]
  · have a0 : 4 ≤ 4+40*p+60*p^2+25*p^3-8*p^4-6*p^5 := by linarith
    have a1 : 0 ≤ 1+17*p-57*p^2-83*p^3-4*p^4+18*p^5 := by linarith
    have a2 : -2 ≤ -2+14*p-14*p^2+54*p^3+36*p^4-18*p^5 := by linarith
    have a3 : -2 ≤ -2+8*p-8*p^2+8*p^3-28*p^4+6*p^5 := by linarith
    have z1 := mul_nonneg a1 hx
    have z2 := mul_le_mul_of_nonneg_right a2 x₂
    have z3 := mul_le_mul_of_nonneg_right a3 x₃
    have bs : 0 ≤ 4-2*x^2-2*x^3+3*x^4 := by
      linarith only [sq_nonneg (x^2-1),sq_nonneg (x^2-x),sq_nonneg (x^2-1/2)]
    unfold F B x y
    unfold x at z1 z2 z3 z4 bs
    linarith only [a0,z1,z2,z3,z4,bs]

theorem quintic_local (p t z x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1/11) (ht : -1 ≤ t)
    (ht' : 0 ≤ 1-p*t) (_hz : 0 ≤ z) (hx : x=(1+t)*z) (hy : y=(1-p*t)*z) :
    let W := x^5-y^5
    let E := p*x^5+y^5-(1+p)*z^5-(2*p)*(t*W) + (p*coeff p)*(t^2*W)
    W ≤ 5*(1+p)*(t*x^5) ∧ 5*(1+p)*(t*y^5) ≤ W ∧
    t^2*x^5 ≤ t*W+t^2*W ∧
    -(4/3*p)*(t^3*W) ≤ E ∧ E ≤ (4/3*p)*(t^3*W) := by
  intro W E
  let X := 1+t
  let Y := 1-p*t
  let B := X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4
  have hX : 0 ≤ X := by unfold X; linarith
  have hY : 0 ≤ Y := ht'
  have hW : W=(1+p)*t*B*z^5 := by unfold W B X Y; rw [hx,hy]; ring
  refine ⟨?_,?_,?_,?_⟩
  · have e : 5*(1+p)*(t*x^5)-W = (1+p)*t^2*z^5*(5*X^4+(1+p)*(4*X^3+3*X^2*Y+2*X*Y^2+Y^3)) := by
      rw [hW,hx]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have e : W-5*(1+p)*(t*y^5) = (1+p)*t^2*z^5*(5*p*Y^4+(1+p)*(X^3+2*X^2*Y+3*X*Y^2+4*Y^3)) := by
      rw [hW,hy]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have he : X^4 ≤ (1+p)*B := by
      unfold B
      nlinarith [show 0 ≤ X^3*Y+X^2*Y^2+X*Y^3+Y^4 by positivity,mul_nonneg hp.le (show 0 ≤ X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4 by positivity)]
    have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ X*t^2*z^5 by positivity)
    rw [hW,hx]
    unfold X at hw
    linarith only [hw]
  · let F := 5-25*p+5*p^2 + (11-31*p+31*p^2-11*p^3)*t +
      (8-18*p+18*p^2-18*p^3+8*p^4)*t^2 + (2-4*p+4*p^2-4*p^3+4*p^4-2*p^5)*t^3
    let K := p*(1+p)*t^4*z^5
    have hb : -(4/3)*B ≤ F ∧ F ≤ 4/3*B := quintic_coeff p t hp hp' ht
    have he : E = K*F := by
      unfold E K F W
      rw [hx,hy]
      unfold coeff
      ring
    have he' : 4/3*p*(t^3*W)=4/3*(K*B) := by rw [hW];unfold K;ring
    have hk : 0 ≤ K := by unfold K; positivity
    rw [he,neg_mul,he']
    constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hk,mul_le_mul_of_nonneg_left hb.2 hk]

private lemma scalar (p h D M M₂ S₁ S₂ S₃ Z : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/11) (hh : 0 < h) (hh' : h ≤ 1/5)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hm' : M ≤ h*D)
    (hv : M₂ ≤ S₁+S₂)
    (e₁ : S₁=h*D) (e₂ : S₂=h*(2*M-h*D)) (e₃ : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hlo : -(4/3*p)*S₃ ≤ p*D+D-(1+p)*Z-(2*p)*S₁+(p*coeff p)*S₂)
    (hhi : p*D+D-(1+p)*Z-(2*p)*S₁+(p*coeff p)*S₂ ≤ (4/3*p)*S₃) :
    -(8)*p*h^2*D ≤ (1+p)*(D-Z)-(2*p)*h*D ∧
    (1+p)*(D-Z)-(2*p)*h*D ≤ 8*p*h^2*D := by
  have h2 : -(h^2*D) ≤ S₂ ∧ S₂ ≤ h^2*D := by
    constructor <;> nlinarith [mul_nonneg hh.le hm,mul_le_mul_of_nonneg_left hm' hh.le]
  have h3 : S₃ ≤ 4*h^2*D := by
    have hm₂ : M₂ ≤ h*D+h^2*D := by linarith [h2.2]
    nlinarith [mul_nonneg (sq_nonneg h) hm, mul_le_mul_of_nonneg_left hm₂ hh.le,
      mul_le_mul_of_nonneg_right hh' (show 0 ≤ h^2*D by positivity)]
  have hc : 0 ≤ coeff p ∧ coeff p ≤ 2 := by unfold coeff; constructor <;> linarith
  have hu : -(2)*(h^2*D) ≤ coeff p*S₂ ∧ coeff p*S₂ ≤ 2*(h^2*D) := by
    have := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ h^2*D by positivity)
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 hc.1,mul_le_mul_of_nonneg_left h2.2 hc.1]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hp.le,
    mul_le_mul_of_nonneg_left hu.2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le,
    congrArg (fun u : ℝ => (2*p)*u) e₁, hlo,hhi,show 0 ≤ p*h^2*D by positivity]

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
    (hp : 0 < p) (hp' : p ≤ 1/11) (hh : 0 < h) (hh' : h ≤ 1/5)
    (hd : 0 ≤ ∑ i ∈ I, x i)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i)
    (hk : ∀ i ∈ I,
      let W := x i - y i
      let E := p*x i+y i-(1+p)*z i-(2*p)*(t i*W)+(p*coeff p)*((t i)^2*W)
      W ≤ 5*(1+p)*(t i*x i) ∧ 5*(1+p)*(t i*y i) ≤ W ∧
      (t i)^2*x i ≤ t i*W+(t i)^2*W ∧
      -(4/3*p)*((t i)^3*W) ≤ E ∧ E ≤ (4/3*p)*((t i)^3*W)) :
    let D := ∑ i ∈ I, x i
    let Z := ∑ i ∈ I, z i
    (-(8)*p*h^2*D ≤ (1+p)*(D-Z)-(2*p)*h*D ∧
    (1+p)*(D-Z)-(2*p)*h*D ≤ 8*p*h^2*D) := by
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
    ∑ i ∈ Finset.range (r+2), f (t i)*((row a r i)^5-(prev a r i)^5) =
      ∑ i ∈ Finset.range (r+2), (f (t i)-f (t i-h))*(row a r i)^5 := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ' (fun i => f (t i)*(prev a r i)^5),
    Finset.sum_range_succ (fun i => f (t i-h)*(row a r i)^5)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [he,prev,hz,zero_pow (by decide : (5:ℕ) ≠ 0),mul_zero,add_zero]

private lemma clear_scale (a s D Z : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h :
      let p := 1/a
      let h := (a+1)/s
      (-(8)*p*h^2*D ≤ (1+p)*(D-Z)-(2*p)*h*D ∧
      (1+p)*(D-Z)-(2*p)*h*D ≤ 8*p*h^2*D)) :
    -(8)*(a+1)*D ≤ s^2*(D-Z)-2*s*D ∧
    s^2*(D-Z)-2*s*D ≤ 8*(a+1)*D := by
  dsimp only at h
  have hb : 0 < a+1 := by linarith
  have hp : 0 < a*s^2/(a+1) := by positivity
  have e : a*s^2/(a+1)*((1+1/a)*(D-Z)-(2*(1/a))*((a+1)/s)*D)=s^2*(D-Z)-2*s*D := by
    field_simp
  have e' (c : ℝ) : a*s^2/(a+1)*(c*(1/a)*((a+1)/s)^2*D)=c*(a+1)*D := by
    field_simp
  have hi := mul_le_mul_of_nonneg_left h.1 hp.le
  have hj := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [e,e'] at hi hj
  exact ⟨hi,hj⟩

/-- The normalized quintic growth differs from 1−2/s by at most
8(a+1)/s², uniformly in the row. -/
theorem quintic_growth (a : ℝ) (r : ℕ) (ha : 11 ≤ a) (hs : 5*(a+1) ≤ (r:ℝ)+1) :
    let s := (r:ℝ)+1
    let D := pref a r 5 r
    let Z := pref a (r+1) 5 (r+1)/(a+1)^5
    (-(8)*(a+1)*D ≤ s^2*(D-Z)-2*s*D ∧
    s^2*(D-Z)-2*s*D ≤ 8*(a+1)*D) := by
  intro s D Z
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by unfold s; positivity
  let p := 1/a
  let h := (a+1)/s
  let t := fun i : ℕ => -angle a r i
  let I := Finset.range (r+2)
  let X := fun i : ℕ => (row a r i)^5
  let Y := fun i : ℕ => (prev a r i)^5
  let W := fun i : ℕ => (row a (r+1) i/(a+1))^5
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
  have pu : p ≤ 1/11 := by unfold p; field_simp; linarith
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
    exact quintic_local p (t i) _ _ _ pp pu h₁ h₂ (by unfold row; positivity) hx hy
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
    (hw : -(8)*b*D ≤ s^2*(D-E/b^l)-2*s*D ∧
      s^2*(D-E/b^l)-2*s*D ≤ (8)*b*D) :
    (s^2-2*s-(8)*b)*b^l ≤ s^2*G ∧
    s^2*G ≤ (s^2-2*s+(8)*b)*b^l := by
  have hc : s^2*(D-E/b^l)-2*s*D =
      ((s^2-2*s)*b^l*D-s^2*E)/b^l := by
    field_simp
    ring
  rw [hc,le_div_iff₀ (by positivity : 0 < b^l),div_le_iff₀ (by positivity : 0 < b^l)] at hw
  rw [← hg] at hw
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [hw.1,hw.2]

private lemma logic_gap (b s d G R U : ℝ) (hb : 12 ≤ b) (hs : 1 ≤ s)
    (ht : (b*s^2-5*d*s)*b^5 ≤ b*s^2*R^5 ∧
      b*s^2*R^5 ≤ (b*s^2-5*d*s+25/2*b)*b^5)
    (hn : R^5+1/s ≤ G ∧ G ≤ R^5+25/(2*s))
    (hd : (s^2-2*s-8*b)*b^5 ≤ s^2*G ∧
      s^2*G ≤ (s^2-2*s+8*b)*b^5)
    (he : d=b-U) (hj : 10*U+1 ≤ 6*b ∨ 6*b ≤ 10*U) :
    10*U*s ≤ 6*b*s+20*b^2 ∧ 6*b*s ≤ 10*U*s+20*b^2 := by
  subst d
  have sp : 0 < s := by linarith
  have bp : 0 < b := by linarith
  have tp : 0 < b^5 := by positivity
  have u₁ : b*s^2*R^5 + b*s ≤ b*s^2*G := by
    have h := mul_le_mul_of_nonneg_left hn.1 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(1/s)=b*s by field_simp] at h
  have u₂ : b*s^2*G ≤ b*s^2*R^5 + 25/2*b*s := by
    have h := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ b*s^2 by positivity)
    rw [mul_add,show b*s^2*(25/(2*s))=25/2*b*s by field_simp] at h
    exact h
  have v₁ := mul_le_mul_of_nonneg_left hd.1 bp.le
  have v₂ := mul_le_mul_of_nonneg_left hd.2 bp.le
  constructor
  · apply le_of_mul_le_mul_right _ tp
    linarith only [ht.1,u₁,v₂,show 0 ≤ b*s by positivity,show 0 ≤ b^7 by positivity]
  · rcases hj with hj|hj
    · have h : 500 ≤ b^4 := by
        have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) hb 4
        norm_num at w
        linarith
      apply le_of_mul_le_mul_right _ tp
      linarith only [ht.2,u₂,v₁,mul_le_mul_of_nonneg_right hj (show 0 ≤ s*b^5 by positivity),
        mul_le_mul_of_nonneg_right h (show 0 ≤ b*s by positivity),
        mul_le_mul_of_nonneg_right hb (show 0 ≤ b^6 by positivity),
        show 0 ≤ b^7 by positivity]
    · nlinarith [mul_le_mul_of_nonneg_right hj sp.le]

theorem analytic_height (a m r u : ℕ) (ha : 11 ≤ a) (hm : 2*r+2 ≤ m)
    (hu : a*m=(2*a+1)*r+u) (hu' : u+2 ≤ a) (h6 : 5*(a+1) ≤ r+1)
    (ht : pref a m 5 r / pref a r 5 r = pref a m 5 (r+1) / pref a (r+1) 5 (r+1)) :
    10*u*(r+1) ≤ 6*(a+1)*(r+1)+20*(a+1)^2 ∧
    6*(a+1)*(r+1) ≤ 10*u*(r+1)+20*(a+1)^2 := by
  let A := (a:ℝ)
  let b := A+1
  let s := (r:ℝ)+1
  let d := b-u
  let R := A*((m:ℝ)-r)/s
  have hA : 11 ≤ A := by unfold A; exact_mod_cast ha
  have hAp : 0 < A := by linarith
  have hb : 12 ≤ b := by unfold b; linarith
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
  have hj : 10*(u:ℝ)+1 ≤ 6*b ∨ 6*b ≤ 10*u := by
    unfold b A
    rcases lt_or_ge (10*u) (6*(a+1)) with h|h
    · left;exact_mod_cast Nat.succ_le_of_lt h
    · right;exact_mod_cast h
  let G := pref A m 5 (r+1) / pref A m 5 r
  have np := pref_pos A m 5 r hAp
  have dp := pref_pos A r 5 r hAp
  have ep := pref_pos A (r+1) 5 (r+1) hAp
  have hG : G*pref A r 5 r = pref A (r+1) 5 (r+1) := by
    unfold G
    rw [div_mul_eq_mul_div,div_eq_iff np.ne',mul_comm (pref A (r+1) 5 (r+1))]
    exact ((div_eq_div_iff dp.ne' ep.ne').mp ht).symm
  have hN := numerator_growth A R m r 5 (by omega) (by omega) hAp hM.le he hr
  have hg : R^5+1/s ≤ G ∧ G ≤ R^5+5*5/(2*s) :=
    ⟨(le_div_iff₀ np).mpr hN.1,(div_le_iff₀ np).mpr hN.2⟩
  have hD := quintic_growth A r hA h6'
  have hlow := scaled_growth 5 b s G _ _ hbp dp hG hD
  have hpow := taylor_row 5 b s d R (by decide) hbp hs hd hd' he'
  have ht₀ : (b*s^2-5*d*s)*b^5 ≤ b*s^2*R^5 ∧
      b*s^2*R^5 ≤ (b*s^2-5*d*s+25/2*b)*b^5 := by
    push_cast at hpow
    constructor <;> linarith only [hpow.1,hpow.2]
  have h := logic_gap b s d G R u hb hs ht₀ (by rw [show (5:ℝ)*5=25 by norm_num] at hg; exact hg) hlow rfl hj
  unfold b A s at h
  exact_mod_cast h

private def P (x : ℕ) : ℕ := x^4 + 50*x^2 + 125

private def newton (n x : ℕ) : ℕ :=
  (x + x*(45+x^2)*P x * ((9*n+1)/10)^4) % n

private def lift (a x : ℕ) : ℕ :=
  newton (a^4) (newton (a^2) (x%a))

private def V (w : ℕ) := P w / 16
private def opp (n k : ℕ) : ℕ := (n-k%n)%n

private def checkWeight (w a : ℕ) (neg : Bool) : Bool :=
  if a < 11 then true
  else
    let t := lift a (if neg then opp a w else w)
    decide (t % 10 ≠ 5 ∨ 100*(a+1)^2 < t)

private def paired (w k : ℕ) (neg : Bool) : Bool :=
  let d := 10*k+1
  if V w % d = 0 then checkWeight w d neg && checkWeight w (V w / d) neg else true

private def scan (w : ℕ) (neg : Bool) : ℕ → Bool
  | 0 => true
  | k+1 => paired w k neg && scan w neg k

private def checkRow (w : ℕ) (neg : Bool) : Bool :=
  scan w neg ((w^2+25)/40+1)

private def rows : ℕ → Bool
  | 0 => true
  | i+1 => (checkRow (10*i+1) false && checkRow (10*i+9) true) && rows i

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem all_pairs : rows 27 = true := by
  decide +kernel

private lemma newton_step (n y x : ℕ) (hn : n%10=1) (hy : n^2 ∣ P y)
    (hx : y ≡ x [MOD n]) : y ≡ newton (n^2) x [MOD n^2] := by
  let R := ZMod (n^2)
  have he : (y:R)^4+50*(y:R)^2+125=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hy
    unfold P at h
    push_cast at h
    exact h
  have hq : ((x:R)-y)^2=0 := by
    have dv : ((n^2:ℕ):ℤ) ∣ ((x:ℤ)-y)^2 := by
      rw [Nat.cast_pow]
      exact pow_dvd_pow_of_dvd (Nat.modEq_iff_dvd.mp hx) _
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    push_cast at h
    exact h
  have hv : (P x:R) = ((x:R)-y)*(4*(y:R)^3+100*y) := by
    unfold P R
    push_cast
    linear_combination he + ((x:R)^2+2*x*y+3*(y:R)^2+50)*hq
  have hv' : ((x:R)-y)*(P x:R)=0 := by rw [hv,←mul_assoc,←sq,hq,zero_mul]
  have hw : (x:R)*(45+(x:R)^2)*(P x:R)= (y:R)*(45+(y:R)^2)*(P x:R) := by
    linear_combination (45+(x:R)^2+x*y+(y:R)^2)*hv'
  have h₀ : (y:R)*(45+(y:R)^2)*(4*(y:R)^3+100*y) = -10000 := by
    linear_combination (4*(y:R)^2+80)*he
  have ht : (x:R)*(45+(x:R)^2)*(P x:R) = -10000*((x:R)-y) := by
    rw [hw,hv]
    linear_combination ((x:R)-y)*h₀
  have hn' : n^2%10=1 := by rw [Nat.pow_mod,hn]
  let u := (9*n^2+1)/10
  have e : 10*u=9*(n^2)+1 := by unfold u;omega
  have h := congrArg (fun k : ℕ => (k:R)) e
  unfold R at h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,
    mul_zero,zero_add] at h
  have hu : (10000:R)*(u:R)^4=1 := by
    rw [show (10000:R)=(10:R)^4 by norm_num,← mul_pow]
    have hi : (10:R)*u=1 := h
    rw [hi,one_pow]
  rw [← ZMod.natCast_eq_natCast_iff,newton,ZMod.natCast_mod]
  change (y:R)=((x+x*(45+x^2)*P x*u^4:ℕ):R)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow,ht]
  linear_combination ((x:R)-y)*hu

theorem lift_exact (a y x : ℕ) (ha : a%10=1) (hu : y < a^4)
    (hy : a^4 ∣ P y) (hx : y ≡ x [MOD a]) : lift a x = y := by
  have hx' : y ≡ x%a [MOD a] := by
    change y%a=x%a%a
    rw [Nat.mod_mod]
    exact hx
  have h₁ := newton_step a y (x%a) ha ((Nat.pow_dvd_pow _ (show 2 ≤ 4 by decide)).trans hy) hx'
  have h₂ := newton_step (a^2) y _ (by rw [Nat.pow_mod,ha]) (by rw [←pow_mul];exact hy) h₁
  rw [←pow_mul,show 2*2=4 by rfl] at h₂
  have hh : lift a x < a^4 := Nat.mod_lt _ (by omega)
  change y%(a^4)=lift a x%(a^4) at h₂
  rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hh] at h₂
  exact h₂.symm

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

theorem weight_data (a : ℕ) (ha : 5 ≤ a) (ho : Odd a)
    (hp : ∀ p : ℕ, p.Prime → Odd p → p ∣ a → 2 ≤ Nat.gcd 5 (p-1)) :
    a % 10 = 1 ∧ 11 ≤ a ∧ a.Coprime 124416 ∧ a.Coprime 16 := by
  have h : ∀ p : ℕ, p.Prime → p ∣ a → 5 ∣ p-1 := by
    intro p h hp'
    have hf := hp p h (prime_odd a p ho hp') hp'
    have hd := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (Nat.gcd_dvd_left 5 (p-1))).resolve_left (by omega)
    rw [← hd]
    exact Nat.gcd_dvd_right _ _
  have hm := modulus_of_primes a 5 (by omega) h
  have h5 : a%5=1 := hm
  have h3 : ¬3 ∣ a := fun h' => (by decide : ¬ 5 ∣ 3-1) (h _ Nat.prime_three h')
  obtain ⟨k,hk⟩ := ho
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣a)).symm
  have c3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  refine ⟨by omega,by omega,?_,?_⟩
  · exact (c2.pow_right 9).mul_right (c3.pow_right 5)
  · exact c2.pow_right 4

private lemma integer_root (a r : ℕ)
    (hf : (a:ℤ)^5 ∣ ((r:ℤ)+1)^5-(r:ℤ)^5) :
    a^4 ∣ P (10*r+5) := by
  apply (Nat.pow_dvd_pow a (show 4 ≤ 5 by decide)).trans
  rw [←Int.natCast_dvd_natCast]
  unfold P
  push_cast
  rw [show (10*(r:ℤ)+5)^4+50*(10*(r:ℤ)+5)^2+125 =
    2000*(((r:ℤ)+1)^5-(r:ℤ)^5) by ring]
  exact dvd_mul_of_dvd_right hf _

private lemma V_data (w : ℕ) (hw : w%10=1 ∨ w%10=9) :
    P w = 16*V w ∧ V w % 10 = 1 := by
  have test : ∀ i : Fin 160, i.val%10=1 ∨ i.val%10=9 → P i.val % 160 = 16 := by
    decide +kernel
  have hm := test ⟨w%160, Nat.mod_lt _ (by decide)⟩ (by dsimp;omega)
  dsimp only at hm
  have hv : P w ≡ P (w%160) [MOD 160] := by
    have h : w ≡ w%160 [MOD 160] := by
      change w%160=w%160%160
      rw [Nat.mod_mod]
    exact ((h.pow 4).add ((h.pow 2).mul_left 50)).add_right 125
  have h' : P w %160 = 16 := Eq.trans hv hm
  unfold V
  omega

private lemma sieve_value (a w y : ℕ) (hc : a.Coprime 16) (hw : w%10=1 ∨ w%10=9)
    (hy : a^4 ∣ P y) (hz : (y:ZMod a)=w ∨ (y:ZMod a)=-(w:ZMod a)) :
    a ∣ V w := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr
    ((dvd_pow_self a (show (4:ℕ) ≠ 0 by decide)).trans hy)
  have hp : a ∣ P w := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold P at h ⊢
    push_cast at h ⊢
    rcases hz with hz|hz
    · rw [←hz];exact h
    · rw [hz] at h
      simpa only [Even.neg_pow (by decide : Even 4),Even.neg_pow (by decide : Even 2)] using h
  rw [(V_data w hw).1] at hp
  exact hc.dvd_of_dvd_mul_left hp

private lemma rows_sound (n i : ℕ) (hi : i < n) (h : rows n = true) :
    checkRow (10*i+1) false = true ∧ checkRow (10*i+9) true = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | he
    · subst i;exact h.1
    · exact ih he h.2

private lemma scan_sound (w n k : ℕ) (neg : Bool) (hk : k < n) (h : scan w neg n = true) :
    paired w k neg = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he | he
    · subst k;exact h.1
    · exact ih he h.2

private lemma divisor_sound (w a : ℕ) (neg : Bool) (ha : a%10=1)
    (hw : w%10=1 ∨ w%10=9) (hd : a ∣ V w) (h : checkRow w neg = true) :
    checkWeight w a neg = true := by
  obtain ⟨hv,hv'⟩ := V_data w hw
  have bound : 16*V w ≤ (w^2+25)^2 := by rw [←hv];unfold P;linarith
  have test (d : ℕ) (hd : d%10=1) (he : 4*d ≤ w^2+25) (hv : d ∣ V w) :
      checkWeight w d neg = true ∧ checkWeight w (V w/d) neg = true := by
    have h' := scan_sound w ((w^2+25)/40+1) (d/10) neg (by omega) h
    unfold paired at h'
    dsimp only at h'
    rw [show 10*(d/10)+1=d by omega,if_pos (Nat.mod_eq_zero_of_dvd hv),Bool.and_eq_true] at h'
    exact h'
  by_cases hu : 4*a ≤ w^2+25
  · exact (test a ha hu hd).1
  obtain ⟨d,hd⟩ := hd
  have h0 : d%10=1 := by
    rw [hd,Nat.mul_mod,ha,one_mul,Nat.mod_mod] at hv'
    exact hv'
  have h1 : 4*d ≤ w^2+25 := by
    by_contra! h1
    have lt := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge hu) h1
    rw [hd] at bound
    linarith only [lt,bound]
  have htr := (test d h0 h1 ⟨a,by rw [hd,mul_comm]⟩).2
  rw [hd,Nat.mul_div_cancel _ (by omega : 0 < d)] at htr
  exact htr

private lemma neg_cast (n z : ℕ) (hn : 0 < n) :
    (opp n z : ZMod n) = -(z : ZMod n) := by
  rw [opp,ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hn).le,ZMod.natCast_self,
    ZMod.natCast_mod,zero_sub]

private lemma apply_row (w a y : ℕ) (neg : Bool) (ha : 11 ≤ a) (ha1 : a%10=1)
    (h : checkRow w neg = true) (hd : a ∣ V w)
    (hw : w%10=1 ∨ w%10=9) (hy : a^4 ∣ P y) (hY : y%10=5)
    (hb : y ≤ 100*(a+1)^2) (hz : y ≡ (if neg then opp a w else w) [MOD a]) : False := by
  have hs : 100*(a+1)^2 < a^4 := by
    have h' : 10*(a+1) < a^2 := by nlinarith
    have h'' := Nat.pow_lt_pow_left h' (show 2 ≠ 0 by decide)
    linarith only [h'']
  have h' := divisor_sound w a neg ha1 hw hd h
  have hx := lift_exact a y _ ha1 (hb.trans_lt hs) hy hz
  unfold checkWeight at h'
  rw [if_neg (by omega : ¬ a < 11)] at h'
  dsimp only at h'
  rw [hx,decide_eq_true_eq] at h'
  exact h'.elim (fun h => h hY) (fun h => h.not_ge hb)

theorem discharge (a m r u : ℕ) (ha : 11 ≤ a) (ha1 : a%10=1) (hc : a.Coprime 16)
    (hu : a*m=(2*a+1)*r+u) (hu₁ : 10*u ≤ 6*(a+1)+262) (hu₂ : 6*(a+1) ≤ 10*u+262)
    (hb : 10*r+5 ≤ 100*(a+1)^2) (hf : (a:ℤ)^5 ∣ ((r:ℤ)+1)^5-(r:ℤ)^5)
    (h : rows 27 = true) : False := by
  have hy := integer_root a r hf
  have he : (r:ZMod a)+u=0 := by
    have hh := congrArg (fun n : ℕ => (n:ZMod a)) hu
    push_cast at hh
    simpa only [ZMod.natCast_self,zero_mul,mul_zero,zero_add,one_mul] using hh.symm
  rcases le_total (10*u+1) (6*(a+1)) with hl|hl
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hl
    have hz : ((10*r+5:ℕ):ZMod a)=w := by
      have h' := congrArg (fun n : ℕ => (n:ZMod a)) hw
      push_cast at h' ⊢
      rw [ZMod.natCast_self] at h'
      linear_combination 10*he + h'
    have hm : w%10=1 := by omega
    have hd := sieve_value a w _ hc (Or.inl hm) hy (Or.inl hz)
    have hr := (rows_sound 27 (w/10) (by omega) h).1
    rw [show 10*(w/10)+1=w by omega] at hr
    apply apply_row w a (10*r+5) false ha ha1 hr hd (Or.inl hm) hy (by omega) hb
    rw [← ZMod.natCast_eq_natCast_iff]
    exact hz
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hl
    have hz : ((10*r+5:ℕ):ZMod a)=-(w:ZMod a) := by
      have h' := congrArg (fun n : ℕ => (n:ZMod a)) hw
      push_cast at h' ⊢
      rw [ZMod.natCast_self] at h'
      linear_combination 10*he - h'
    have hm : w%10=9 := by omega
    have hd := sieve_value a w _ hc (Or.inr hm) hy (Or.inr hz)
    have hr := (rows_sound 27 (w/10) (by omega) h).2
    rw [show 10*(w/10)+9=w by omega] at hr
    apply apply_row w a (10*r+5) true ha ha1 hr hd (Or.inr hm) hy (by omega) hb
    rw [← ZMod.natCast_eq_natCast_iff]
    change ((10*r+5:ℕ):ZMod a)=(opp a w:ZMod a)
    rw [neg_cast _ _ (by omega)]
    exact hz

private lemma final_window (a r u : ℕ) (ha : 11 ≤ a) (ha1 : a%10=1)
    (hu : u+2 ≤ a) (hc : a < 5*u) (hs : a^2 < 11*r)
    (hg : 5*(a+1) ≤ r+1 →
      10*u*(r+1) ≤ 6*(a+1)*(r+1)+20*(a+1)^2 ∧
      6*(a+1)*(r+1) ≤ 10*u*(r+1)+20*(a+1)^2) :
    10*u ≤ 6*(a+1)+262 ∧ 6*(a+1) ≤ 10*u+262 ∧ 10*r+5 ≤ 100*(a+1)^2 := by
  have hw : 10*u*(r+1) ≤ 6*(a+1)*(r+1)+20*(a+1)^2 ∧
      6*(a+1)*(r+1) ≤ 10*u*(r+1)+20*(a+1)^2 := by
    by_cases h : 5*(a+1) ≤ r+1
    · exact hg h
    have h1 : 10*u ≤ 6*(a+1)+4*(a+1) := by omega
    have h2 : 6*(a+1) ≤ 10*u+4*(a+1) := by omega
    have h3 := Nat.mul_le_mul_left (4*(a+1)) (le_of_not_ge h)
    constructor
    · linarith only [Nat.mul_le_mul_right (r+1) h1,h3]
    · linarith only [Nat.mul_le_mul_right (r+1) h2,h3]
  have hf : 20*(a+1)^2 < 262*(r+1) := by
    have h : 11*(a+1) ≤ 12*a := by omega
    linarith only [hs,Nat.pow_le_pow_left h 2,show 0 ≤ r by omega]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have h' := Nat.mul_le_mul_right (r+1) h.le
    linarith only [h',hf,hw.1]
  · by_contra! h
    have h' := Nat.mul_le_mul_right (r+1) h.le
    linarith only [h',hf,hw.2]
  · rcases (show 10*u+2 ≤ 6*(a+1) ∨ 6*(a+1)+2 ≤ 10*u by omega) with h|h
    · linarith only [Nat.mul_le_mul_right (r+1) h,hw.2]
    · linarith only [Nat.mul_le_mul_right (r+1) h,hw.1]

theorem right_five (a m r : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hr : 2 ≤ r) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r) (hc : 5*((2*a+1)*r)+a < 5*(a*m))
    (hf : (a : ℤ)^5 ∣ ((r:ℤ)+1)^5-(r:ℤ)^5)
    (hp : ∀ p : ℕ, p.Prime → Odd p → p ∣ a → 2 ≤ Nat.gcd 5 (p-1))
    (ht : pref a m 5 r / pref a r 5 r = pref a m 5 (r+1) / pref a (r+1) 5 (r+1)) : False := by
  obtain ⟨ha1,ha11,hcop,h16⟩ := weight_data a ha ho hp
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  have hu : (2*a+1)*r ≤ a*m := by omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hu' : u+2 ≤ a := by omega
  have hua : a < 5*u := by omega
  have h₀ := first_height m 5 a r (by decide) (by omega) (by omega) ht
  have hs := row_height a m r ha11 (by omega) hcop ht
  obtain ⟨h₁,h₂,h₃⟩ := final_window a r u ha11 ha1 hu' hua hs
    (fun h5 => analytic_height a m r u ha11 hm hu hu' h5 ht)
  exact discharge a m r u ha11 ha1 h16 hu h₁ h₂ h₃ hf all_pairs

end Fifth

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := Fifth.right_five
