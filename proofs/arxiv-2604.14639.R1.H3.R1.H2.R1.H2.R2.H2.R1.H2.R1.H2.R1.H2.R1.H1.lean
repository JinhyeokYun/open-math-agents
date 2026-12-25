import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exponent four for all remaining odd weights

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
We use the first two digit conditions of pRizz (R1.H3.R1.H2.R1)
and the prefix estimates and Pascal moment method developed in the
earlier H1 proofs on this branch. Scott Schubr's seventh edition
addresses eventual uniqueness for each fixed odd weight.

Put b=a+1, s=r+1, u=am−(2a+1)r, J=8u−5b, y=2r+1. Reducing
the second digit polynomial modulo the first shows a²<6s.
The quartic moment estimate gives an error at most 5b/s² in the
approximation of the normalized growth by 1−3/(2s) for s≥6b.
Comparison with the prefix growth then gives |J|s≤16b².
The equality J=0 would imply both a∣17 and 8∣b. Consequently
|J|≤111 and y<a⁴, also allowing for the smaller rows.

Let w=|J+1|. Then 4y is congruent to ±w modulo a, and a⁴∣y³+y.
In particular a∣w(w²+16). Two explicit lifts determine y from
each residue. The final certificate checks both signs for every
divisor by pairing small divisors with their complements. All
calculations, including the finite certificate, use kernel reduction.
-/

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

namespace FourthRight
open RightWindow

noncomputable def coeff (p : ℝ) := 5*(1-p)/4

private lemma quartic_coeff (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1/5) (ht : -1 ≤ t) :
    let c := 1-p
    let d := 1-p+p^2
    let e := 1-p+p^2-p^3
    let B := (1+t)^3+(1+t)^2*(1-p*t)+(1+t)*(1-p*t)^2+(1-p*t)^3
    let F := -5*d+15/2*c^2+(-3/2*e+5*c*d)*t+5/4*c*e*t^2
    (-B ≤ F ∧ F ≤ B) := by
  intro c d e B F
  let x := 1+t
  have hx : 0 ≤ x := by unfold x; linarith
  have h₂ := mul_le_mul_of_nonneg_right hp' hp.le
  have h₃ := mul_le_mul_of_nonneg_right hp' (sq_nonneg p)
  have h₄ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ p^3 by positivity)
  have v₂ := sq_nonneg p
  have v₃ : 0 ≤ p^3 := by positivity
  have v₄ := sq_nonneg (p^2)
  have he : 1/2 ≤ e := by unfold e; linarith
  have hxx : 0 ≤ x^3 := by positivity
  constructor
  · have a0 : 0 ≤ 5/4-p-p^2/2+2*p^3+5/4*p^4 := by linarith
    have a1 : 0 ≤ 2-9/2*p-3/2*p^2-3/2*p^3-5/2*p^4 := by linarith
    have a2 : 0 ≤ 9/4-7/2*p+7/2*p^2+p^3/2+5/4*p^4 := by linarith
    have a3 : 0 ≤ 1-p+p^2-p^3 := by linarith
    unfold F B c d e
    have z1 := mul_nonneg a1 hx
    have z2 := mul_nonneg a2 (sq_nonneg x)
    have z3 := mul_nonneg a3 hxx
    unfold x at z1 z2 z3
    linarith only [a0,z1,z2,z3]
  · have a0 : 1/2 ≤ 3/4+7*p+13/2*p^2-5/4*p^4 := by linarith
    have a1 : 0 ≤ 5/2*p-17/2*p^2-9/2*p^3+5/2*p^4 := by linarith
    have a2 : -1/4 ≤ -1/4+3/2*p-3/2*p^2+11/2*p^3-5/4*p^4 := by linarith
    have a3 : 1/2 ≤ 1-p+p^2-p^3 := he
    have bs : 0 ≤ 1/2-x^2/4+x^3/2 := by
      rcases le_total x 1 with h|h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
    have z1 := mul_nonneg a1 hx
    have z2 := mul_le_mul_of_nonneg_right a2 (sq_nonneg x)
    have z3 := mul_le_mul_of_nonneg_right a3 hxx
    unfold x at z1 z2 z3 bs
    unfold F B c d e
    linarith only [a0,z1,z2,z3,bs]

theorem quartic_local (p t z x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1/5) (ht : -1 ≤ t)
    (ht' : 0 ≤ 1-p*t) (_hz : 0 ≤ z) (hx : x=(1+t)*z) (hy : y=(1-p*t)*z) :
    let W := x^4-y^4
    let E := p*x^4+y^4-(1+p)*z^4-(3/2*p)*(t*W) + (p*coeff p)*(t^2*W)
    W ≤ 4*(1+p)*(t*x^4) ∧ 4*(1+p)*(t*y^4) ≤ W ∧
    t^2*x^4 ≤ t*W+t^2*W ∧
    -(p)*(t^3*W) ≤ E ∧ E ≤ p*(t^3*W) := by
  intro W E
  let X := 1+t
  let Y := 1-p*t
  let B := X^3+X^2*Y+X*Y^2+Y^3
  have hX : 0 ≤ X := by unfold X; linarith
  have hY : 0 ≤ Y := ht'
  have hW : W=(1+p)*t*B*z^4 := by unfold W B X Y; rw [hx,hy]; ring
  refine ⟨?_,?_,?_,?_⟩
  · have e : 4*(1+p)*(t*x^4)-W = (1+p)*t^2*z^4*(4*X^3+(1+p)*(3*X^2+2*X*Y+Y^2)) := by
      rw [hW,hx]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have e : W-4*(1+p)*(t*y^4) = (1+p)*t^2*z^4*(4*p*Y^3+(1+p)*(X^2+2*X*Y+3*Y^2)) := by
      rw [hW,hy]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have he : X^3 ≤ (1+p)*B := by
      unfold B
      nlinarith [show 0 ≤ X^2*Y+X*Y^2+Y^3 by positivity,mul_nonneg hp.le (show 0 ≤ X^3+X^2*Y+X*Y^2+Y^3 by positivity)]
    have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ X*t^2*z^4 by positivity)
    rw [hW,hx]
    unfold X at hw
    linarith only [hw]
  · let c := 1-p
    let d := 1-p+p^2
    let e := 1-p+p^2-p^3
    let F := -5*d+15/2*c^2+(-3/2*e+5*c*d)*t+5/4*c*e*t^2
    let K := p*(1+p)*t^4*z^4
    have hb : -B ≤ F ∧ F ≤ B := quartic_coeff p t hp hp' ht
    have he : E = K*F := by
      unfold E K F c d e W
      rw [hx,hy]
      unfold coeff
      ring
    have he' : p*(t^3*W)=K*B := by rw [hW];unfold K;ring
    have hk : 0 ≤ K := by unfold K; positivity
    rw [he,neg_mul,he']
    constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hk,mul_le_mul_of_nonneg_left hb.2 hk]

private lemma scalar (p h D M M₂ S₁ S₂ S₃ Z : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/5) (hh : 0 < h) (hh' : h ≤ 1/6)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hm' : M ≤ h*D)
    (hv : M₂ ≤ S₁+S₂)
    (e₁ : S₁=h*D) (e₂ : S₂=h*(2*M-h*D)) (e₃ : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hlo : -(p)*S₃ ≤ p*D+D-(1+p)*Z-(3/2*p)*S₁+(p*coeff p)*S₂)
    (hhi : p*D+D-(1+p)*Z-(3/2*p)*S₁+(p*coeff p)*S₂ ≤ p*S₃) :
    -(5)*p*h^2*D ≤ (1+p)*(D-Z)-(3/2*p)*h*D ∧
    (1+p)*(D-Z)-(3/2*p)*h*D ≤ 5*p*h^2*D := by
  have h2 : -(h^2*D) ≤ S₂ ∧ S₂ ≤ h^2*D := by
    constructor <;> nlinarith [mul_nonneg hh.le hm,mul_le_mul_of_nonneg_left hm' hh.le]
  have h3 : S₃ ≤ 11/3*h^2*D := by
    have hm₂ : M₂ ≤ h*D+h^2*D := by linarith [h2.2]
    nlinarith [mul_nonneg (sq_nonneg h) hm, mul_le_mul_of_nonneg_left hm₂ hh.le,
      mul_le_mul_of_nonneg_right hh' (show 0 ≤ h^2*D by positivity)]
  have hc : 0 ≤ coeff p ∧ coeff p ≤ 5/4 := by unfold coeff; constructor <;> linarith
  have hu : -(5/4)*(h^2*D) ≤ coeff p*S₂ ∧ coeff p*S₂ ≤ 5/4*(h^2*D) := by
    have := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ h^2*D by positivity)
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 hc.1,mul_le_mul_of_nonneg_left h2.2 hc.1]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hp.le,
    mul_le_mul_of_nonneg_left hu.2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le,
    congrArg (fun u : ℝ => (3/2*p)*u) e₁, hlo,hhi,show 0 ≤ p*h^2*D by positivity]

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
    (hp : 0 < p) (hp' : p ≤ 1/5) (hh : 0 < h) (hh' : h ≤ 1/6)
    (hd : 0 ≤ ∑ i ∈ I, x i)
    (ht : ∀ f : ℝ → ℝ, ∑ i ∈ I, f (t i)*(x i-y i) =
      ∑ i ∈ I, (f (t i)-f (t i-h))*x i)
    (hk : ∀ i ∈ I,
      let W := x i - y i
      let E := p*x i+y i-(1+p)*z i-(3/2*p)*(t i*W)+(p*coeff p)*((t i)^2*W)
      W ≤ 4*(1+p)*(t i*x i) ∧ 4*(1+p)*(t i*y i) ≤ W ∧
      (t i)^2*x i ≤ t i*W+(t i)^2*W ∧
      -(p)*((t i)^3*W) ≤ E ∧ E ≤ p*((t i)^3*W)) :
    let D := ∑ i ∈ I, x i
    let Z := ∑ i ∈ I, z i
    (-(5)*p*h^2*D ≤ (1+p)*(D-Z)-(3/2*p)*h*D ∧
    (1+p)*(D-Z)-(3/2*p)*h*D ≤ 5*p*h^2*D) := by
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
    ∑ i ∈ Finset.range (r+2), f (t i)*((row a r i)^4-(prev a r i)^4) =
      ∑ i ∈ Finset.range (r+2), (f (t i)-f (t i-h))*(row a r i)^4 := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ' (fun i => f (t i)*(prev a r i)^4),
    Finset.sum_range_succ (fun i => f (t i-h)*(row a r i)^4)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [he,prev,hz,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero,add_zero]

private lemma clear_scale (a s D Z : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h :
      let p := 1/a
      let h := (a+1)/s
      (-(5)*p*h^2*D ≤ (1+p)*(D-Z)-(3/2*p)*h*D ∧
      (1+p)*(D-Z)-(3/2*p)*h*D ≤ 5*p*h^2*D)) :
    -(5)*(a+1)*D ≤ s^2*(D-Z)-3/2*s*D ∧
    s^2*(D-Z)-3/2*s*D ≤ 5*(a+1)*D := by
  dsimp only at h
  have hb : 0 < a+1 := by linarith
  have hp : 0 < a*s^2/(a+1) := by positivity
  have e : a*s^2/(a+1)*((1+1/a)*(D-Z)-(3/2*(1/a))*((a+1)/s)*D)=s^2*(D-Z)-3/2*s*D := by
    field_simp
  have e' (c : ℝ) : a*s^2/(a+1)*(c*(1/a)*((a+1)/s)^2*D)=c*(a+1)*D := by
    field_simp
  have hi := mul_le_mul_of_nonneg_left h.1 hp.le
  have hj := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [e,e'] at hi hj
  exact ⟨hi,hj⟩

/-- The normalized quartic growth differs from 1−3/(2s) by at most
5(a+1)/s², uniformly in the row. -/
theorem quartic_growth (a : ℝ) (r : ℕ) (ha : 5 ≤ a) (hs : 6*(a+1) ≤ (r:ℝ)+1) :
    let s := (r:ℝ)+1
    let D := pref a r 4 r
    let Z := pref a (r+1) 4 (r+1)/(a+1)^4
    (-(5)*(a+1)*D ≤ s^2*(D-Z)-3/2*s*D ∧
    s^2*(D-Z)-3/2*s*D ≤ 5*(a+1)*D) := by
  intro s D Z
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by unfold s; positivity
  let p := 1/a
  let h := (a+1)/s
  let t := fun i : ℕ => -angle a r i
  let I := Finset.range (r+2)
  let X := fun i : ℕ => (row a r i)^4
  let Y := fun i : ℕ => (prev a r i)^4
  let W := fun i : ℕ => (row a (r+1) i/(a+1))^4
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
  have pu : p ≤ 1/5 := by unfold p; field_simp; linarith
  have hh : 0 < h := by unfold h; positivity
  have hu : h ≤ 1/6 := by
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
    exact quartic_local p (t i) _ _ _ pp pu h₁ h₂ (by unfold row; positivity) hx hy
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
    (hw : -((5))*b*D ≤ s^2*(D-E/b^l)-(3/2)*s*D ∧
      s^2*(D-E/b^l)-(3/2)*s*D ≤ (5)*b*D) :
    (s^2-(3/2)*s-(5)*b)*b^l ≤ s^2*G ∧
    s^2*G ≤ (s^2-(3/2)*s+(5)*b)*b^l := by
  have hc : s^2*(D-E/b^l)-(3/2)*s*D =
      ((s^2-(3/2)*s)*b^l*D-s^2*E)/b^l := by
    field_simp
    ring
  rw [hc,le_div_iff₀ (by positivity : 0 < b^l),div_le_iff₀ (by positivity : 0 < b^l)] at hw
  rw [← hg] at hw
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [hw.1,hw.2]

private lemma logic_gap (b s d G R U : ℝ) (hb : 6 ≤ b) (hs : 1 ≤ s)
    (ht : (b*s^2-4*d*s)*b^4 ≤ b*s^2*R^4 ∧
      b*s^2*R^4 ≤ (b*s^2-4*d*s+8*b)*b^4)
    (hn : R^4+1/s ≤ G ∧ G ≤ R^4+10/s)
    (hd : (s^2-3/2*s-5*b)*b^4 ≤ s^2*G ∧
      s^2*G ≤ (s^2-3/2*s+5*b)*b^4)
    (he : d=b-U) (hj : 8*U+1 ≤ 5*b ∨ 5*b ≤ 8*U) :
    8*U*s ≤ 5*b*s+16*b^2 ∧ 5*b*s ≤ 8*U*s+16*b^2 := by
  subst d
  have sp : 0 < s := by linarith
  have bp : 0 < b := by linarith
  have tp : 0 < b^4 := by positivity
  have u₁ : b*s^2*R^4 + b*s ≤ b*s^2*G := by
    have h := mul_le_mul_of_nonneg_left hn.1 (show 0 ≤ b*s^2 by positivity)
    rwa [mul_add,show b*s^2*(1/s)=b*s by field_simp] at h
  have u₂ : b*s^2*G ≤ b*s^2*R^4 + 10*b*s := by
    have h := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ b*s^2 by positivity)
    rw [mul_add,show b*s^2*(10/s)=10*b*s by field_simp] at h
    exact h
  have v₁ := mul_le_mul_of_nonneg_left hd.1 bp.le
  have v₂ := mul_le_mul_of_nonneg_left hd.2 bp.le
  constructor
  · apply le_of_mul_le_mul_right _ tp
    linarith only [ht.1,u₁,v₂,show 0 ≤ b*s by positivity,show 0 ≤ b^6 by positivity]
  · rcases hj with hj|hj
    · have h : 200 ≤ b^3 := by
        have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hb 3
        norm_num at w
        linarith
      apply le_of_mul_le_mul_right _ tp
      linarith only [ht.2,u₂,v₁,mul_le_mul_of_nonneg_right hj (show 0 ≤ s*b^4 by positivity),
        mul_le_mul_of_nonneg_right h (show 0 ≤ b*s by positivity),
        mul_le_mul_of_nonneg_right hb (show 0 ≤ b^5 by positivity),
        show 0 ≤ b^6 by positivity]
    · nlinarith [mul_le_mul_of_nonneg_right hj sp.le]

theorem analytic_height (a m r u : ℕ) (ha : 5 ≤ a) (hm : 2*r+2 ≤ m)
    (hu : a*m=(2*a+1)*r+u) (hu' : u+2 ≤ a) (h6 : 6*(a+1) ≤ r+1)
    (ht : pref a m 4 r / pref a r 4 r = pref a m 4 (r+1) / pref a (r+1) 4 (r+1)) :
    8*u*(r+1) ≤ 5*(a+1)*(r+1)+16*(a+1)^2 ∧
    5*(a+1)*(r+1) ≤ 8*u*(r+1)+16*(a+1)^2 := by
  let A := (a:ℝ)
  let b := A+1
  let s := (r:ℝ)+1
  let d := b-u
  let R := A*((m:ℝ)-r)/s
  have hA : 5 ≤ A := by unfold A; exact_mod_cast ha
  have hAp : 0 < A := by linarith
  have hb : 6 ≤ b := by unfold b; linarith
  have hbp : 0 < b := by linarith
  have hsp : 0 < s := by unfold s; positivity
  have h6' : 6*b ≤ s := by unfold b A s; exact_mod_cast h6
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
  have hj : 8*(u:ℝ)+1 ≤ 5*b ∨ 5*b ≤ 8*u := by
    unfold b A
    rcases lt_or_ge (8*u) (5*(a+1)) with h|h
    · left;exact_mod_cast Nat.succ_le_of_lt h
    · right;exact_mod_cast h
  let G := pref A m 4 (r+1) / pref A m 4 r
  have np := pref_pos A m 4 r hAp
  have dp := pref_pos A r 4 r hAp
  have ep := pref_pos A (r+1) 4 (r+1) hAp
  have hG : G*pref A r 4 r = pref A (r+1) 4 (r+1) := by
    unfold G
    rw [div_mul_eq_mul_div,div_eq_iff np.ne',mul_comm (pref A (r+1) 4 (r+1))]
    exact ((div_eq_div_iff dp.ne' ep.ne').mp ht).symm
  have hN := numerator_growth A R m r 4 (by omega) (by omega) hAp hM.le he hr
  have hg : R^4+1/s ≤ G ∧ G ≤ R^4+5*4/(2*s) :=
    ⟨(le_div_iff₀ np).mpr hN.1,(div_le_iff₀ np).mpr hN.2⟩
  have hD := quartic_growth A r hA h6'
  have hlow := scaled_growth 4 b s G _ _ hbp dp hG hD
  have hpow := taylor_row 4 b s d R (by decide) hbp hs hd hd' he'
  have ht₀ : (b*s^2-4*d*s)*b^4 ≤ b*s^2*R^4 ∧
      b*s^2*R^4 ≤ (b*s^2-4*d*s+8*b)*b^4 := by
    push_cast at hpow
    constructor <;> linarith only [hpow.1,hpow.2]
  have hn : R^4+1/s ≤ G ∧ G ≤ R^4+10/s := by
    convert hg using 3
    field_simp
    ring
  have h := logic_gap b s d G R u hb hs ht₀ hn hlow rfl hj
  unfold b A s at h
  exact_mod_cast h

private lemma second_quartic (r : ℕ) :
    128*((((r+1).choose 2:ℕ):ℤ)^4-((r.choose 2:ℕ):ℤ)^4) =
      (((r:ℤ)+1)^4-(r:ℤ)^4)*(21-34*(r:ℤ)+36*(r:ℤ)^2-24*(r:ℤ)^3+16*(r:ℤ)^4) -
        (26*(r:ℤ)^2+50*r+21) := by
  have e := congrArg (fun n : ℕ => (n:ℤ)) (Nat.add_one_mul_choose_eq r 1)
  simp only [Nat.choose_one_right,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  have e' : 2*((r+1).choose 2:ℤ)=((r:ℤ)+1)*r := by linarith
  have f : 2*(r.choose 2:ℤ)=(r:ℤ)*((r:ℤ)-1) := by
    rw [Nat.choose_succ_succ' r 1,Nat.cast_add,Nat.choose_one_right] at e'
    linarith
  apply mul_left_cancel₀ (show (16:ℤ) ≠ 0 by decide)
  rw [show ∀ x y : ℤ, 16*(128*(x^4-y^4))=128*((2*x)^4-(2*y)^4) by intros; ring,
    e',f]
  ring

theorem quartic_height (a r : ℕ) (ha : 5 ≤ a)
    (hf : (a : ℤ)^4 ∣ ((r:ℤ)+1)^4-(r:ℤ)^4)
    (hs : (((a:ℤ)^4)^2 ∣ ((r:ℤ)+1)^4-(r:ℤ)^4 +
      (a:ℤ)^4*(((r+1).choose 2:ℤ)^4-(r.choose 2:ℤ)^4))) :
    a^2 < 6*(r+1) := by
  let H := ((r:ℤ)+1)^4-(r:ℤ)^4
  let Q := 26*(r:ℤ)^2+50*r+21
  let A := (a:ℤ)^4
  let s := (r:ℤ)+1
  have hd : A^2 ∣ 128*H-A*Q := by
    obtain ⟨q,hq⟩ := hf
    obtain ⟨z,hz⟩ := hs
    let T := 21-34*(r:ℤ)+36*(r:ℤ)^2-24*(r:ℤ)^3+16*(r:ℤ)^4
    refine ⟨128*z-q*T,?_⟩
    unfold H A Q T
    linear_combination 128*hz - (a:ℤ)^4*(second_quartic r) -
      (a:ℤ)^4*(21-34*(r:ℤ)+36*(r:ℤ)^2-24*(r:ℤ)^3+16*(r:ℤ)^4)*hq
  by_contra! h
  have h' : 6*s ≤ (a:ℤ)^2 := by unfold s;exact_mod_cast h
  have hA : 0 < A := by unfold A;positivity
  have h0 : 0 < H := by unfold H; nlinarith [show (0:ℤ) ≤ r by positivity,show (0:ℤ) ≤ (r:ℤ)^3 by positivity]
  have hH : H < 4*s^3 := by unfold H s; nlinarith [show (0:ℤ) ≤ r by positivity]
  have hQ : 21*s^2 ≤ Q := by unfold Q s; nlinarith [show (0:ℤ) ≤ r by positivity]
  have ha' : 5 ≤ (a:ℤ) := by exact_mod_cast ha
  have hQ' : Q < A := by
    have hq : Q < 36*s^2 := by unfold Q s; nlinarith [show (0:ℤ) ≤ r by positivity]
    have hh := pow_le_pow_left₀ (by unfold s; positivity : (0:ℤ) ≤ 6*s) h' 2
    unfold A
    linarith only [hh,hq]
  have hl : 512*s ≤ A*21 := by
    unfold A
    have z : 25 ≤ (a:ℤ)^2 := by nlinarith
    linarith only [h',z,mul_le_mul_of_nonneg_left z (sq_nonneg (a:ℤ))]
  have hh : 0 < -(128*H-A*Q) := by
    linarith only [hH,mul_le_mul_of_nonneg_left hQ hA.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg s)]
  linarith only [Int.le_of_dvd hh hd.neg_right,h0,mul_lt_mul_of_pos_left hQ' hA]

private def inv2 (n : ℕ) : ℕ := n/2+1
private def opp (n k : ℕ) : ℕ := (n-k%n)%n
private def step (n z : ℕ) : ℕ := opp n (z^3*(5+3*z^2)*inv2 n)
private def lift (a z : ℕ) : ℕ := step (a^4) (step (a^2) ((z*(inv2 a)^2)%a))
private def block (a r : ℕ) : ℕ := r^4 + a^4*(r.descFactorial 2 / (2:ℕ).factorial)^4
private def bad (a y : ℕ) : Bool :=
  y%2 == 1 && block a (y/2) % ((a^4)^2) == block a (y/2+1) % ((a^4)^2)
private def firstTest (w a : ℕ) : Bool :=
  if a < 5 ∨ a%2=0 then true
  else !bad a (lift a w) && !bad a (lift a (opp a w))
private def paired (w d : ℕ) : Bool :=
  let v := w*(w^2+16)
  if v%d=0 then firstTest w d && firstTest w (v/d) else true

private def scan (w : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => paired w (k+1) && scan w k

private def rows : ℕ → Bool
  | 0 => true
  | i+1 => scan (2*i+1) (11*(2*i+1)) && rows i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem all_pairs : rows 56 = true := by
  decide +kernel

private lemma neg_cast (n z : ℕ) (hn : 0 < n) :
    (opp n z : ZMod n) = -(z : ZMod n) := by
  rw [opp,ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hn).le,ZMod.natCast_self,
    ZMod.natCast_mod,zero_sub]

private lemma inv_cast (n : ℕ) (hn : Odd n) :
    (2:ZMod n)*inv2 n=1 := by
  have e : 2*inv2 n=n+1 := by unfold inv2;obtain ⟨j,hj⟩ := hn;omega
  have h := congrArg (fun k : ℕ => (k:ZMod n)) e
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,zero_add] at h
  exact h

private lemma lift_step (n y z : ℕ) (hn : Odd n)
    (hy : n^2 ∣ y^3+y) (hz : y ≡ z [MOD n]) :
    y ≡ step (n^2) z [MOD n^2] := by
  let R := ZMod (n^2)
  have he : (y:R)^3+y=0 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hy
    push_cast at e
    exact e
  have hq : ((z:R)-y)^2=0 := by
    have dv : ((n^2:ℕ):ℤ) ∣ ((z:ℤ)-y)^2 := by
      rw [Nat.cast_pow]
      exact pow_dvd_pow_of_dvd (Nat.modEq_iff_dvd.mp hz) _
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    push_cast at h
    exact h
  have ht : (2:R)*y+(z:R)^3*(5+3*(z:R)^2)=0 := by
    linear_combination (3*(y:R)^2+2+15*y*((z:R)-y))*he +
      (30*(y:R)^3+15*y+(30*(y:R)^2+5)*((z:R)-y)+15*y*((z:R)-y)^2+3*((z:R)-y)^3)*hq
  have hpos : 0 < n := by obtain ⟨j,hj⟩ := hn;omega
  rw [← ZMod.natCast_eq_natCast_iff,step,neg_cast _ _ (by positivity)]
  push_cast
  have hi := inv_cast _ (hn.pow : Odd (n^2))
  linear_combination ((inv2 (n^2):ℕ):R)*ht - (y:R)*hi

private lemma lift_exact (a y z : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hu : y < a^4)
    (hy : a^4 ∣ y^3+y) (hz : 4*y ≡ z [MOD a]) :
    lift a z=y := by
  have h₀ : y ≡ (z*(inv2 a)^2)%a [MOD a] := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow]
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_ofNat] at hz
    rw [← hz,show (4:ZMod a)*y*(inv2 a:ZMod a)^2 =
      (y:ZMod a)*(2*(inv2 a:ZMod a))^2 by ring,inv_cast a ho]
    ring
  have h₁ := lift_step _ _ _ ho ((pow_dvd_pow a (show 2 ≤ 4 by decide)).trans hy) h₀
  have h₂ := lift_step _ _ _ (ho.pow : Odd (a^2)) (by rw [←pow_mul];exact hy) h₁
  rw [←pow_mul,show 2*2=4 by rfl] at h₂
  have hh : lift a z < a^4 := Nat.mod_lt _ (by positivity)
  change y%(a^4)=lift a z%(a^4) at h₂
  rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hh] at h₂
  exact h₂.symm

private lemma rows_sound (n i : ℕ) (hi : i < n) (h : rows n = true) :
    scan (2*i+1) (11*(2*i+1)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | he
    · subst i;exact h.1
    · exact ih he h.2

private lemma scan_sound (w n d : ℕ) (hd : 0 < d) (hd' : d ≤ n) (h : scan w n = true) :
    paired w d = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hd' with he | he
    · subst d;exact h.1
    · exact ih (by omega) h.2

private lemma divisor_sound (w a : ℕ) (ha : 5 ≤ a) (hw : Odd w) (hu : w ≤ 112)
    (hd : a ∣ w*(w^2+16)) (h : rows 56 = true) :
    firstTest w a = true := by
  have hp : 0 < w := by obtain ⟨i,hi⟩ := hw;omega
  let V := w*(w^2+16)
  have hv : 0 < V := by unfold V;positivity
  have hb : V ≤ (11*w)^2 := by
    have he : w^2+16 ≤ 121*w := by nlinarith only [hp,hu]
    unfold V
    linarith only [Nat.mul_le_mul_left w he]
  have hh : scan w (11*w) = true := by
    obtain ⟨i,hi⟩ := hw
    rw [hi]
    exact rows_sound 56 i (by omega) h
  have test (d : ℕ) (hd : 0 < d) (he : d ≤ 11*w) (hv : d ∣ V) :
      firstTest w d = true ∧ firstTest w (V/d) = true := by
    have h' := scan_sound w (11*w) d hd he hh
    unfold paired at h'
    dsimp only at h'
    rw [if_pos (Nat.mod_eq_zero_of_dvd hv),Bool.and_eq_true] at h'
    exact h'
  by_cases hu : a ≤ 11*w
  · exact (test a (by omega) hu hd).1
  obtain ⟨d,hd⟩ := hd
  have hd' : V=a*d := hd
  have h0 : 0 < d := by
    by_contra! hh
    rw [hd',show d=0 by omega,mul_zero] at hv
    omega
  have h1 : d ≤ 11*w := by
    by_contra! h1
    have lt : (11*w)^2 < V := by
      rw [hd',pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) h1
    omega
  have htr := (test d h0 h1 ⟨a,by rw [hd',mul_comm]⟩).2
  rw [hd',Nat.mul_div_cancel _ h0] at htr
  exact htr

private lemma weight_dvd (w a y : ℕ) (hy : a^4 ∣ y^3+y)
    (hz : (4:ZMod a)*y=w ∨ (4:ZMod a)*y=-(w:ZMod a)) :
    a ∣ w*(w^2+16) := by
  have he : (y:ZMod a)^3+y=0 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self a (show (4:ℕ) ≠ 0 by decide)).trans hy)
    push_cast at e
    exact e
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rcases hz with hz|hz
  · rw [← hz]
    linear_combination 64*he
  · rw [show (w:ZMod a) = -(4*y) by linear_combination hz]
    linear_combination -64*he

theorem discharge (a r w : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hw : Odd w) (hu : w ≤ 112)
    (hy : a^4 ∣ (2*r+1)^3+(2*r+1)) (ht : 2*r+1 < a^4)
    (hz : (4:ZMod a)*((2*r+1:ℕ):ZMod a)=w ∨ (4:ZMod a)*((2*r+1:ℕ):ZMod a)=-(w:ZMod a))
    (h₂ : (((a:ℤ)^4)^2 ∣ ((r:ℤ)+1)^4-(r:ℤ)^4 +
      (a:ℤ)^4*(((r+1).choose 2:ℤ)^4-(r.choose 2:ℤ)^4))) (h : rows 56 = true) : False := by
  have hv := weight_dvd w a _ hy hz
  have hc := divisor_sound w a ha hw hu hv h
  unfold firstTest at hc
  rw [if_neg (by obtain ⟨k,hk⟩ := ho;omega),Bool.and_eq_true] at hc
  have he : block a r ≡ block a (r+1) [MOD (a^4)^2] := by
    unfold block
    rw [← Nat.choose_eq_descFactorial_div_factorial,← Nat.choose_eq_descFactorial_div_factorial,
      Nat.modEq_iff_dvd]
    push_cast
    convert h₂ using 1
    ring
  have hb : bad a (2*r+1) = true := by
    unfold bad
    rw [show (2*r+1)%2=1 by omega,show (2*r+1)/2=r by omega,beq_self_eq_true,
      beq_iff_eq.mpr (show block a r % ((a^4)^2) = block a (r+1) % ((a^4)^2) from he)]
    rfl
  rcases hz with hz|hz
  · have l := lift_exact a (2*r+1) w ha ho ht hy (by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_ofNat]; exact hz)
    rw [l,hb] at hc
    exact Bool.false_ne_true hc.1
  · have l := lift_exact a (2*r+1) (opp a w) ha ho ht hy (by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_ofNat,neg_cast _ _ (by omega)]; exact hz)
    rw [l,hb] at hc
    exact Bool.false_ne_true hc.2

private lemma gap_bound (a u s : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hc : a < 4*u)
    (hp : u+2 ≤ a) (hn : 8*u ≠ 5*(a+1)) (hs : a^2 < 6*s)
    (hg : 6*(a+1) ≤ s → 8*u*s ≤ 5*(a+1)*s+16*(a+1)^2 ∧
      5*(a+1)*s ≤ 8*u*s+16*(a+1)^2) :
    2*s ≤ a^4 ∧ 8*u ≤ 5*(a+1)+111 ∧ 5*(a+1) ≤ 8*u+111 := by
  have hb : 16*(a+1)^2 ≤ a^4 := by
    calc
      _ = (4*(a+1))^2 := by ring
      _ ≤ (a^2)^2 := Nat.pow_le_pow_left (by nlinarith) _
      _ = _ := by ring
  have hl : 37 ≤ a → 6*(a+1) ≤ s := by
    intro h
    nlinarith [Nat.mul_le_mul_right a h]
  constructor
  · by_cases h : 6*(a+1) ≤ s
    · obtain ⟨h₁,h₂⟩ := hg h
      obtain ⟨j,hj⟩ := ho
      rcases lt_or_gt_of_ne hn with ht|ht
      · have hq := Nat.mul_le_mul_right s (show 8*u+2 ≤ 5*(a+1) by omega)
        linarith only [h₂,hb,hq]
      · have hq := Nat.mul_le_mul_right s (show 5*(a+1)+2 ≤ 8*u by omega)
        linarith only [h₁,hb,hq]
    · nlinarith
  · by_cases h : 37 ≤ a
    · obtain ⟨h₁,h₂⟩ := hg (hl h)
      have hf : 16*(a+1)^2 < 112*s := by nlinarith [Nat.mul_le_mul_right a h]
      constructor
      · by_contra! h
        have ht := Nat.mul_le_mul_right s (show 5*(a+1)+112 ≤ 8*u by omega)
        linarith only [hf,h₁,ht]
      · by_contra! h
        have ht := Nat.mul_le_mul_right s (show 8*u+112 ≤ 5*(a+1) by omega)
        linarith only [hf,h₂,ht]
    · omega

private lemma integer_root (a r : ℕ)
    (hf : (a:ℤ)^4 ∣ ((r:ℤ)+1)^4-(r:ℤ)^4) :
    a^4 ∣ (2*r+1)^3+(2*r+1) := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [show (2*(r:ℤ)+1)^3+(2*r+1)=2*(((r:ℤ)+1)^4-(r:ℤ)^4) by ring]
  exact dvd_mul_of_dvd_right hf 2

private lemma choice (a m r u : ℕ) (ho : Odd a) (hu : a*m=(2*a+1)*r+u)
    (hu₁ : 8*u ≤ 5*(a+1)+111) (hu₂ : 5*(a+1) ≤ 8*u+111) :
    ∃ w : ℕ, Odd w ∧ w ≤ 112 ∧ (8*u=5*(a+1) → w=1) ∧
      ((4:ZMod a)*((2*r+1:ℕ):ZMod a)=w ∨ (4:ZMod a)*((2*r+1:ℕ):ZMod a)=-(w:ZMod a)) := by
  have he : (r:ZMod a)+u=0 := by
    have h := congrArg (fun n : ℕ => (n:ZMod a)) hu
    push_cast at h
    simpa only [ZMod.natCast_self,zero_mul,mul_zero,zero_add,one_mul] using h.symm
  obtain ⟨k,hk⟩ := ho
  rcases le_total (8*u+1) (5*(a+1)) with hl|hl
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hl
    refine ⟨w,⟨w/2,by omega⟩,by omega,by omega, Or.inl ?_⟩
    have h := congrArg (fun n : ℕ => (n:ZMod a)) hw
    push_cast at h ⊢
    rw [ZMod.natCast_self] at h
    linear_combination 8*he + h
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hl
    refine ⟨w,⟨w/2,by omega⟩,by omega,by omega, Or.inr ?_⟩
    have h := congrArg (fun n : ℕ => (n:ZMod a)) hw
    push_cast at h ⊢
    rw [ZMod.natCast_self] at h
    linear_combination 8*he - h

private lemma non_resonance (a m r u : ℕ) (ha : 5 ≤ a) (ho : Odd a)
    (hu : a*m=(2*a+1)*r+u) (hy : a^4 ∣ (2*r+1)^3+(2*r+1)) :
    8*u ≠ 5*(a+1) := by
  intro he
  obtain ⟨w,_,_,hw,hz⟩ := choice a m r u ho hu (by omega) (by omega)
  have hv := weight_dvd w a _ hy hz
  rw [hw he] at hv
  change a ∣ 17 at hv
  have h := Nat.le_of_dvd (show 0 < 17 by decide) hv
  rcases (show a=7 ∨ a=15 by omega) with he|he <;> rw [he] at hv <;> revert hv <;> decide

theorem right_four (a m r : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r) (hc : 4*((2*a+1)*r)+a < 4*(a*m))
    (hf : (a : ℤ)^4 ∣ ((r:ℤ)+1)^4-(r:ℤ)^4)
    (hs : (((a:ℤ)^4)^2 ∣ ((r:ℤ)+1)^4-(r:ℤ)^4 +
      (a:ℤ)^4*(((r+1).choose 2:ℤ)^4-(r.choose 2:ℤ)^4)))
    (ht : pref a m 4 r / pref a r 4 r = pref a m 4 (r+1) / pref a (r+1) 4 (r+1)) : False := by
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  have hu : (2*a+1)*r ≤ a*m := by omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hu' : u+2 ≤ a := by omega
  have hy := integer_root a r hf
  have hn := non_resonance a m r u ha ho hu hy
  have hh := quartic_height a r ha hf hs
  obtain ⟨h₀,h₁,h₂⟩ := gap_bound a u (r+1) ha ho (by omega) hu' hn hh
    (fun h6 => analytic_height a m r u ha hm hu hu' h6 ht)
  obtain ⟨w,hwo,hwu,_,hz⟩ := choice a m r u ho hu h₁ h₂
  exact discharge a r w ha ho hwo hwu hy (by omega) hz hs all_pairs

end FourthRight

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := FourthRight.right_four
