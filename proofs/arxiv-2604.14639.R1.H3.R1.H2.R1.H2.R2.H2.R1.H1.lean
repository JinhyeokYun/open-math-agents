import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# A two-digit height bound and a cubic moment comparison

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Start with the two necessary digit conditions in pRizz's R1.H3.R1.H2.R1.
For the prefix we use the first-moment comparison from the preceding
sibling H1 proof, together with a matching simple lower bound.

For the denominator let b=a+1, s=r+1, h=b/s and t=a−hi.
The adjacent entries X,Y of weighted row r satisfy
X=(1+t)Z and Y=(1−t/a)Z for Z equal to entry i of row s divided by b.
The sum of t^j*(X³−Y³) telescopes for each j. The cases j=1,2,3
control the discrepancy from 1−1/s of the normalized denominator growth
by 5b/(2s²). All estimates are finite and uniform for s≥6b.

Write u=am−(2a+1)r and j=3u−2b. The first digit gives a ∣ j²+j+1.
A polynomial remainder using the second digit gives 8s>a³. In the
remaining range a≥13, |j|≥3 and s>b², so the discrepancy cannot
close the gap between the two growth rates.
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
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r) (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) :
    R ^ l * (prev a m i)^l ≤ (row a m i)^l ∧
    (1-(2*l/((r:ℝ)+1))*((r:ℝ)+1-i))*(row a m i)^l ≤ R ^ l*(prev a m i)^l := by
  let s := (r:ℝ)+1
  let y := (m:ℝ)-r
  let j := s-i
  have hs : 0 < s := by unfold s; positivity
  have hj : 0 ≤ j := by unfold j s; linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]
  have hy : s ≤ y := hm
  have hh : R*s=a*y := he
  have hl : a*(y+j)*prev a m i = i*row a m i := by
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
    linear_combination ((y+j)*prev a m i)*hh + y*hl
  rw [← mul_pow,eq,mul_pow]
  have pos : 0 ≤ (row a m i)^l := by unfold row; positivity
  refine ⟨mul_le_of_le_one_left pos (pow_le_one₀ u0 u1), ?_⟩
  apply mul_le_mul_of_nonneg_right _ pos
  have hb := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) l
  rw [show 1+(u-1)=u by ring] at hb
  apply le_trans _ hb
  change 1 - 2*l/s*j ≤ 1+(l:ℝ)*(u-1)
  have em : 2*(l:ℝ)/s*j=l*(2*j/s) := by ring
  rw [em]
  linarith [mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α:=ℝ) l)]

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
    exact mul_le_mul_of_nonneg_left (row_step a R m r i l hr hj ha hm he).1 (by linarith)
  have hw : pref a m l r - c*moment a m l r ≤ B*(pref a m l r - (row a m r)^l) := by
    rw [← prev_sum a m r l (by omega)]
    unfold pref moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [←mul_assoc, ← one_sub_mul]
    exact (row_step a R m r i l hr hj ha hm he).2
  have hh := combine B (pref a m l r) (moment a m l r) ((row a m r)^l) c hc hB hu hw hx.le
  have hsum : pref a m l (r+1) = pref a m l r + B*(row a m r)^l := by
    unfold pref B
    rw [Finset.sum_range_succ,edge a R m r hr.le he,mul_pow]
  rw [hsum]
  rw [show 5/4*c=5*(l:ℝ)/(2*((r:ℝ)+1)) by unfold c; field_simp; ring] at hh
  exact hh

theorem numerator_lower (a R : ℝ) (m r : ℕ) (hr : r < m)
    (ha : 0 < a) (hm : (r:ℝ)+1 ≤ (m:ℝ)-r)
    (he : R*((r:ℝ)+1)=a*((m:ℝ)-r)) :
    R^3 * pref a m 3 r ≤ pref a m 3 (r+1) := by
  have he' : pref a m 3 r = ∑ i ∈ Finset.range (r+2), (prev a m i)^3 := by
    rw [Finset.sum_range_succ']
    simp [prev,pref]
  rw [he',pref,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hir := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rcases eq_or_lt_of_le hir with hj|hj
  · rw [hj,prev,edge a R m r hr.le he,mul_pow]
  · exact (row_step a R m r i 3 hr (by omega) ha hm he).1

end RightWindow

namespace CubicRight
open RightWindow

private lemma second_cubic (r : ℕ) :
    12*((((r+1).choose 2:ℕ):ℤ)^3-((r.choose 2:ℕ):ℤ)^3) =
      (((r:ℤ)+1)^3-(r:ℤ)^3)*(3*(r:ℤ)^3-3*(r:ℤ)^2+3*r-2) + (3*r+2) := by
  have e := congrArg (fun n : ℕ => (n:ℤ)) (Nat.add_one_mul_choose_eq r 1)
  simp only [Nat.choose_one_right,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  have e' : 2*((r+1).choose 2:ℤ)=((r:ℤ)+1)*r := by linarith
  have f : 2*(r.choose 2:ℤ)=(r:ℤ)*((r:ℤ)-1) := by
    rw [Nat.choose_succ_succ' r 1,Nat.cast_add,Nat.choose_one_right] at e'
    linarith
  apply mul_left_cancel₀ (show (8:ℤ) ≠ 0 by decide)
  rw [show ∀ x y : ℤ, 8*(12*(x^3-y^3))=12*((2*x)^3-(2*y)^3) by intros; ring,
    e',f]
  ring

theorem cubic_height (a r : ℕ) (ha : 5 ≤ a)
    (hf : (a : ℤ)^3 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3)
    (hs : (((a:ℤ)^3)^2 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3 +
      (a:ℤ)^3*(((r+1).choose 2:ℤ)^3-(r.choose 2:ℤ)^3))) :
    a^3 < 8*(r+1) := by
  have hd : ((a:ℤ)^3)^2 ∣ 12*(((r:ℤ)+1)^3-(r:ℤ)^3)+(a:ℤ)^3*(3*r+2) := by
    obtain ⟨q,hq⟩ := hf
    obtain ⟨z,hz⟩ := hs
    refine ⟨12*z-q*(3*(r:ℤ)^3-3*(r:ℤ)^2+3*r-2),?_⟩
    linear_combination 12*hz - (a:ℤ)^3*(second_cubic r) -
      (a:ℤ)^3*(3*(r:ℤ)^3-3*(r:ℤ)^2+3*r-2)*hq
  have ha0 : 0 < (a:ℤ)^3 := by positivity
  have h0 : (0:ℤ) < ((r:ℤ)+1)^3-(r:ℤ)^3 := by nlinarith [sq_nonneg (r:ℤ),show (0:ℤ) ≤ r by positivity]
  have hh := Int.le_of_dvd (by positivity) hd
  by_contra! h
  have h' : 8*((r:ℤ)+1) ≤ (a:ℤ)^3 := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right h' ha0.le,
    mul_le_mul_of_nonneg_left h' (show (0:ℤ) ≤ r by positivity)]

private lemma small_weights : ∀ a u : Fin 13,
    5 ≤ a.val → a.val%2=1 → u.val+2 ≤ a.val → a.val < 3*u.val →
    ¬ (a.val:ℤ) ∣ 3*(u.val:ℤ)^2-3*u.val+1 := by
  decide +kernel

theorem cubic_gap (a m r : ℕ) (ha : 5 ≤ a) (ho : Odd a)
    (hw : (a*m+a+2)/(2*a+1)=r) (hc : 3*((2*a+1)*r)+a < 3*(a*m))
    (hf : (a : ℤ)^3 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3) :
    13 ≤ a ∧ ∃ u : ℕ, a*m=(2*a+1)*r+u ∧ u+2 ≤ a ∧
      (3*u+3 ≤ 2*(a+1) ∨ 2*(a+1)+3 ≤ 3*u) := by
  have h := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
  rw [hw,Nat.mul_succ] at h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show (2*a+1)*r ≤ a*m by omega)
  have hun : u+2 ≤ a := by omega
  have hu' : (a:ℤ)*m=(2*(a:ℤ)+1)*r+u := by exact_mod_cast hu
  have hd : (a:ℤ) ∣ 3*(u:ℤ)^2-3*u+1 := by
    obtain ⟨q,hq⟩ := hf
    refine ⟨(a:ℤ)^2*q+3*((m:ℤ)-2*r)*((u:ℤ)-r-1),?_⟩
    linear_combination hq - 3*((u:ℤ)-r-1)*hu'
  have ha' : 13 ≤ a := by
    by_contra! he
    exact small_weights ⟨a,he⟩ ⟨u,by omega⟩ ha (Nat.odd_iff.mp ho) hun (by dsimp;omega) hd
  refine ⟨ha',u,hu,hun,?_⟩
  let j := 3*(u:ℤ)-2*((a:ℤ)+1)
  have hj : (a:ℤ) ∣ j^2+j+1 := by
    obtain ⟨q,hq⟩ := hd
    refine ⟨3*q+4*(a:ℤ)-12*u+6,?_⟩
    unfold j
    linear_combination 3*hq
  have he : 0 < j^2+j+1 := by nlinarith [sq_nonneg (2*j+1)]
  have hz := Int.le_of_dvd he hj
  by_contra! hb
  have h₁ : -2 ≤ j := by unfold j; omega
  have h₂ : j ≤ 2 := by unfold j; omega
  have h₃ : j^2+j+1 ≤ 7 := by nlinarith
  omega

noncomputable def coeff (p : ℝ) := 2*(1-p)/3

private lemma coeff_bound (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1/5) (ht : -1 ≤ t) :
    let c := 1-p
    let d := 1-p+p^2
    let B := (1+t)^2+(1+t)*(1-p*t)+(1-p*t)^2
    let F := d-2*c^2-coeff p*d*t
    (-B/2 ≤ F ∧ F ≤ B/2) := by
  intro c d B F
  let x := 1+t
  have hx : 0 ≤ x := by unfold x; linarith
  have hd : 2/3 ≤ d := by unfold d; nlinarith
  have hd' : 2/3 ≤ 1-p-2*p^2 := by nlinarith
  have hb : 1+2/3*x+2/3*x^2 ≤ B := by
    have hB : B=(1+p)^2+(1-p-2*p^2)*x+d*x^2 := by unfold B d x; ring
    rw [hB]
    nlinarith [mul_le_mul_of_nonneg_right hd' hx,mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have ht' : 1/3+2/3*x ≤ B/2 := by nlinarith [sq_nonneg (x-1/2)]
  have he : F=(-1/3+5*p/3+p^2/3-2*p^3/3)-coeff p*d*x := by
    unfold F coeff d c x
    ring
  have hm : -1/3 ≤ -1/3+5*p/3+p^2/3-2*p^3/3 ∧
      -1/3+5*p/3+p^2/3-2*p^3/3 ≤ 1/3 := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hp' (sq_nonneg p),
      show 0 ≤ p^3 by positivity]
  have hu : 0 ≤ coeff p*d ∧ coeff p*d ≤ 2/3 := by
    unfold coeff
    have h : d ≤ 1 := by unfold d; nlinarith
    constructor <;> nlinarith
  rw [he]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hu.2 hx,mul_nonneg hu.1 hx]

lemma cube_local (p t z x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1/5) (ht : -1 ≤ t)
    (ht' : 0 ≤ 1-p*t) (hz : 0 ≤ z) (hx : x=(1+t)*z) (hy : y=(1-p*t)*z) :
    let W := x^3-y^3
    let E := p*x^3+y^3-(1+p)*z^3-p*(t*W) + (p*coeff p)*(t^2*W)
    W ≤ 3*(1+p)*(t*x^3) ∧ 3*(1+p)*(t*y^3) ≤ W ∧
    t^2*x^3 ≤ t*W+t^2*W ∧
    -(p/2)*(t^3*W) ≤ E ∧ E ≤ p/2*(t^3*W) := by
  intro W E
  let X := 1+t
  let Y := 1-p*t
  let B := X^2+X*Y+Y^2
  have hX : 0 ≤ X := by unfold X; linarith
  have hY : 0 ≤ Y := ht'
  have hW : W=(1+p)*t*B*z^3 := by unfold W B X Y; rw [hx,hy]; ring
  refine ⟨?_,?_,?_,?_⟩
  · have e : 3*(1+p)*(t*x^3)-W = (1+p)*t^2*z^3*(3*X^2+(1+p)*(2*X+Y)) := by
      rw [hW,hx]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have e : W-3*(1+p)*(t*y^3) = (1+p)*t^2*z^3*(3*p*Y^2+(1+p)*(X+2*Y)) := by
      rw [hW,hy]; unfold B X Y; ring
    rw [← sub_nonneg,e]
    positivity
  · have he : X^2 ≤ (1+p)*B := by
      unfold B
      nlinarith [mul_nonneg hX hY,mul_nonneg hp.le (show 0 ≤ X^2+X*Y+Y^2 by positivity)]
    have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ X*t^2*z^3 by positivity)
    rw [hW,hx]
    unfold X at hw
    linarith only [hw]
  · let d := 1-p+p^2
    let F := d-2*(1-p)^2-coeff p*d*t
    let K := p*(1+p)*t^4*z^3
    have hb : -B/2 ≤ F ∧ F ≤ B/2 := coeff_bound p t hp hp' ht
    have he : E = -K*F := by
      unfold E K F d W
      rw [hx,hy]
      unfold coeff
      ring
    have he' : p/2*(t^3*W)=K*(B/2) := by rw [hW];unfold K;ring
    have hk : 0 ≤ K := by unfold K; positivity
    rw [he,neg_mul,he']
    constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hk,mul_le_mul_of_nonneg_left hb.2 hk]

private lemma scalar (p h D M M₂ S₁ S₂ S₃ Z : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/5) (hh : 0 < h) (hh' : h ≤ 1/6)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hm' : M ≤ h*D)
    (hv : M₂ ≤ S₁+S₂)
    (e₁ : S₁=h*D) (e₂ : S₂=h*(2*M-h*D)) (e₃ : S₃=h*(3*M₂-3*h*M+h^2*D))
    (hlo : -(p/2)*S₃ ≤ p*D+D-(1+p)*Z-p*S₁+(p*coeff p)*S₂)
    (hhi : p*D+D-(1+p)*Z-p*S₁+(p*coeff p)*S₂ ≤ p/2*S₃) :
    -(5/2)*p*h^2*D ≤ (1+p)*(D-Z)-p*h*D ∧
    (1+p)*(D-Z)-p*h*D ≤ 5/2*p*h^2*D := by
  have h2 : -(h^2*D) ≤ S₂ ∧ S₂ ≤ h^2*D := by
    constructor <;> nlinarith [mul_nonneg hh.le hm,mul_le_mul_of_nonneg_left hm' hh.le]
  have h3 : S₃ ≤ 11/3*h^2*D := by
    have hm₂ : M₂ ≤ h*D+h^2*D := by linarith [h2.2]
    nlinarith [mul_nonneg (sq_nonneg h) hm, mul_le_mul_of_nonneg_left hm₂ hh.le,
      mul_le_mul_of_nonneg_right hh' (show 0 ≤ h^2*D by positivity)]
  have hc : 0 ≤ coeff p ∧ coeff p ≤ 2/3 := by unfold coeff; constructor <;> linarith
  have hu : -(2/3)*(h^2*D) ≤ coeff p*S₂ ∧ coeff p*S₂ ≤ 2/3*(h^2*D) := by
    have := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ h^2*D by positivity)
    constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 hc.1,mul_le_mul_of_nonneg_left h2.2 hc.1]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu.1 hp.le,
    mul_le_mul_of_nonneg_left hu.2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le,
    congrArg (fun u : ℝ => p*u) e₁, hlo,hhi,show 0 ≤ p*h^2*D by positivity]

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
      let E := p*x i+y i-(1+p)*z i-p*(t i*W)+(p*coeff p)*((t i)^2*W)
      W ≤ 3*(1+p)*(t i*x i) ∧ 3*(1+p)*(t i*y i) ≤ W ∧
      (t i)^2*x i ≤ t i*W+(t i)^2*W ∧
      -(p/2)*((t i)^3*W) ≤ E ∧ E ≤ p/2*((t i)^3*W)) :
    let D := ∑ i ∈ I, x i
    let Z := ∑ i ∈ I, z i
    (-(5/2)*p*h^2*D ≤ (1+p)*(D-Z)-p*h*D ∧
    (1+p)*(D-Z)-p*h*D ≤ 5/2*p*h^2*D) := by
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
    ∑ i ∈ Finset.range (r+2), f (t i)*((row a r i)^3-(prev a r i)^3) =
      ∑ i ∈ Finset.range (r+2), (f (t i)-f (t i-h))*(row a r i)^3 := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ' (fun i => f (t i)*(prev a r i)^3),
    Finset.sum_range_succ (fun i => f (t i-h)*(row a r i)^3)]
  have hz : row a r (r+1)=0 := by simp [row]
  simp only [he,prev,hz,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero]

private lemma clear_scale (a s D Z : ℝ) (ha : 0 < a) (hs : 0 < s)
    (h :
      let p := 1/a
      let h := (a+1)/s
      (-(5/2)*p*h^2*D ≤ (1+p)*(D-Z)-p*h*D ∧
      (1+p)*(D-Z)-p*h*D ≤ 5/2*p*h^2*D)) :
    -(5/2)*(a+1)*D ≤ s^2*(D-Z)-s*D ∧
    s^2*(D-Z)-s*D ≤ 5/2*(a+1)*D := by
  dsimp only at h
  have hb : 0 < a+1 := by linarith
  have hp : 0 < a*s^2/(a+1) := by positivity
  have e : a*s^2/(a+1)*((1+1/a)*(D-Z)-1/a*((a+1)/s)*D)=s^2*(D-Z)-s*D := by
    field_simp
  have e' (c : ℝ) : a*s^2/(a+1)*(c*(1/a)*((a+1)/s)^2*D)=c*(a+1)*D := by
    field_simp
  have hi := mul_le_mul_of_nonneg_left h.1 hp.le
  have hj := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [e,e'] at hi hj
  exact ⟨hi,hj⟩

/-- The normalized cubic growth differs from 1−1/s by at most
5(a+1)/(2s²), uniformly in the row. -/
theorem cube_growth (a : ℝ) (r : ℕ) (ha : 5 ≤ a) (hs : 6*(a+1) ≤ (r:ℝ)+1) :
    let s := (r:ℝ)+1
    let D := pref a r 3 r
    let Z := pref a (r+1) 3 (r+1)/(a+1)^3
    (-(5/2)*(a+1)*D ≤ s^2*(D-Z)-s*D ∧
    s^2*(D-Z)-s*D ≤ 5/2*(a+1)*D) := by
  intro s D Z
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := by unfold s; positivity
  let p := 1/a
  let h := (a+1)/s
  let t := fun i : ℕ => -angle a r i
  let I := Finset.range (r+2)
  let X := fun i : ℕ => (row a r i)^3
  let Y := fun i : ℕ => (prev a r i)^3
  let W := fun i : ℕ => (row a (r+1) i/(a+1))^3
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
    exact cube_local p (t i) _ _ _ pp pu h₁ h₂ (by unfold row; positivity) hx hy
  · apply Finset.sum_nonneg
    intro i _
    unfold X row
    positivity

private lemma cubic_compare (b R s d : ℝ) (hb : 14 ≤ b) (hr : 0 < R)
    (hs : b^2 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ b) (he : d=s*(b-R))
    (hg : b+3 ≤ 3*d ∨ 3*d+3 ≤ b) :
    s^2*(R^3+15/(2*s)) < (s^2-s-5/2*b)*b^3 ∨
      (s^2-s+5/2*b)*b^3 < s^2*R^3 := by
  have bp : 0 < b := by linarith
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have rb : R ≤ b := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg sp (sub_neg.mpr h)
    linarith
  have id : s^2*R^3 = s^2*b^3-3*s*b^2*d+(R+2*b)*d^2 := by rw [he];ring
  have h₁ : 5/2*b^4 ≤ 5/2*s*b^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg b)]
  rcases hg with h|h
  · left
    have h₂ : (R+2*b)*d^2 ≤ 3*b^3 := by
      have h₂ := mul_le_mul (show R+2*b ≤ 3*b by linarith)
        (pow_le_pow_left₀ hd hd' 2) (sq_nonneg d) (by positivity)
      linarith only [h₂]
    have h₃ : 15/2*s + 3*b^3 < 1/2*s*b^2 := by
      have hm : 15/2 + 3*b < 1/2*b^2 := by nlinarith
      linarith only [mul_lt_mul_of_pos_right hm sp, mul_le_mul_of_nonneg_left hs bp.le]
    rw [mul_add,show s^2*(15/(2*s))=15/2*s by field_simp]
    linarith only [h₁,h₂,h₃,id,mul_le_mul_of_nonneg_left h (show 0 ≤ s*b^2 by positivity)]
  · right
    linarith only [id,h₁,mul_le_mul_of_nonneg_left h (show 0 ≤ s*b^2 by positivity),
      show 0 < s*b^2 by positivity,show 0 ≤ (R+2*b)*d^2 by positivity]

private lemma split_ratios (b R s d N M D E : ℝ) (hb : 14 ≤ b) (hr : 0 < R)
    (hs : b^2 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ b) (he : d=s*(b-R))
    (hg : b+3 ≤ 3*d ∨ 3*d+3 ≤ b)
    (np : 0 < N) (dp : 0 < D) (ep : 0 < E)
    (hl : R^3*N ≤ M) (hu : M ≤ (R^3+15/(2*s))*N)
    (hw : -(5/2)*b*D ≤ s^2*(D-E/b^3)-s*D ∧
      s^2*(D-E/b^3)-s*D ≤ 5/2*b*D) :
    N/D ≠ M/E := by
  have bp : 0 < b := by linarith
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hc : s^2*(D-E/b^3)-s*D = ((s^2-s)*b^3*D - s^2*E)/b^3 := by
    field_simp
    ring
  rw [hc,le_div_iff₀ (by positivity : 0 < b^3),div_le_iff₀ (by positivity : 0 < b^3)] at hw
  have hlow : (s^2-s-5/2*b)*b^3*D ≤ s^2*E := by linarith only [hw.2]
  have hhigh : s^2*E ≤ (s^2-s+5/2*b)*b^3*D := by linarith only [hw.1]
  intro hx
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ s^2*D by positivity)
  have hl' := mul_le_mul_of_nonneg_right hl (show 0 ≤ s^2*D by positivity)
  have ht := congrArg (fun v : ℝ => s^2*v) ((div_eq_div_iff dp.ne' ep.ne').mp hx)
  rcases cubic_compare b R s d hb hr hs hd hd' he hg with h|h
  · linarith only [ht,hu',mul_le_mul_of_nonneg_right hlow np.le,
      mul_lt_mul_of_pos_right h (mul_pos np dp)]
  · linarith only [ht,hl',mul_le_mul_of_nonneg_right hhigh np.le,
      mul_lt_mul_of_pos_right h (mul_pos np dp)]

theorem right_cube (a m r : ℕ) (ha : 5 ≤ a) (ho : Odd a) (hm : 2*r+2 ≤ m)
    (hw : (a*m+a+2)/(2*a+1)=r) (hc : 3*((2*a+1)*r)+a < 3*(a*m))
    (hf : (a : ℤ)^3 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3)
    (hs : (((a:ℤ)^3)^2 ∣ ((r:ℤ)+1)^3-(r:ℤ)^3 +
      (a:ℤ)^3*(((r+1).choose 2:ℤ)^3-(r.choose 2:ℤ)^3))) :
    pref a m 3 r / pref a r 3 r ≠ pref a m 3 (r+1) / pref a (r+1) 3 (r+1) := by
  obtain ⟨ha',u,hu,hu',hu''⟩ := cubic_gap a m r ha ho hw hc hf
  have h := cubic_height a r ha hf hs
  have hbound : (a+1)^2 ≤ r+1 := by
    have hz : 8*(a+1)^2 ≤ a^3 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha'
      rw [hj]
      nlinarith [Nat.zero_le (j^3),Nat.zero_le (j^2)]
    omega
  let A := (a:ℝ)
  let b := A+1
  let s := (r:ℝ)+1
  let d := b-u
  let R := A*((m:ℝ)-r)/s
  have hA : 13 ≤ A := by unfold A; exact_mod_cast ha'
  have hAp : 0 < A := by linarith
  have hb : 14 ≤ b := by unfold b; linarith
  have hsp : 0 < s := by unfold s; positivity
  have hsb : b^2 ≤ s := by unfold b A s; exact_mod_cast hbound
  have hM : s < (m:ℝ)-r := by
    unfold s
    linarith [show (2:ℝ)*r+2 ≤ m by exact_mod_cast hm]
  have he : R*s=A*((m:ℝ)-r) := div_mul_cancel₀ _ hsp.ne'
  have hr : 5 < R := by
    apply lt_of_mul_lt_mul_right _ hsp.le
    rw [he]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hsp.le)
      (mul_lt_mul_of_pos_left hM hAp)
  have hd : 0 ≤ d := by
    unfold d b
    linarith [show (u:ℝ)+2 ≤ A by unfold A; exact_mod_cast hu']
  have hd' : d ≤ b := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) u]
  have he' : d=s*(b-R) := by
    have hu : A*m=(2*A+1)*r+u := by unfold A; exact_mod_cast hu
    unfold d b s
    unfold s at he
    linarith only [hu,he]
  have hg : b+3 ≤ 3*d ∨ 3*d+3 ≤ b := by
    unfold d
    rcases hu'' with h|h
    · left
      linarith only [show 3*(u:ℝ)+3 ≤ 2*b by unfold b A; exact_mod_cast h]
    · right
      linarith only [show 2*b+3 ≤ 3*(u:ℝ) by unfold b A; exact_mod_cast h]
  have hn₁ := numerator_lower A R m r (by omega) hAp hM.le he
  have hn₂ := numerator_growth A R m r 3 (by decide) (by omega) hAp hM.le he (by linarith)
  norm_num only [Nat.cast_ofNat] at hn₂
  have h6 : 6*b ≤ s := by nlinarith
  have hD := cube_growth A r (by linarith) h6
  exact split_ratios b R s d _ _ _ _ hb (by linarith) hsb hd hd' he' hg
    (RightWindow.pref_pos _ _ _ _ hAp) (RightWindow.pref_pos _ _ _ _ hAp)
    (RightWindow.pref_pos _ _ _ _ hAp) hn₁ hn₂ hD

end CubicRight

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R2_H2_R1.H1 := CubicRight.right_cube
