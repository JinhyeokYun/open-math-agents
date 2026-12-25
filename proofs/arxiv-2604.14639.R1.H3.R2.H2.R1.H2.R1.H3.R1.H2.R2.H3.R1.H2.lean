import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1
import Mathlib

/-!
# All even powers at even indices for the unit-weight boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), m=3k+1.
The proof treats every even k ≥ 2 and every even exponent l ≥ 4.

Part I. A binary prefix theorem. Motivated by the binary-row discussion in
Scott Schubr, edition 8, section 7 (https://doi.org/10.5281/zenodo.25612362).
The basic comparison here is a four-position determinant. Splitting a
dyadic block in two then controls both its exact order and the change
induced by a shift of a high bit. The argument applies to arbitrary
nonempty prefixes of length less than 2^l, even for consecutive ones.
For a complete row of length k+1 the order is its binary digit sum.
An additional mod-four comparison for the next prefix uses Pascal's
identity. This rules out equality when k+1 < 2^l.

Part II. On the complementary range the complete row ratio is strictly
larger than the prefix ratio. The prior result and its authorship are
described at the beginning of that part. Only standard axioms are used.
-/

open Finset
namespace BinaryPeak

lemma cancelOdd {x y c n : ℕ} (hc : Odd c)
    (h : c*x ≡ c*y [MOD 2^n]) : x ≡ y [MOD 2^n] :=
  Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr hc).pow_left n) h

lemma strip_dvd {x i v d : ℕ} (hi : 0 < i) (hlt : i < 2^(v+1))
    (h : 2^(v+d) ∣ i*x) : 2^d ∣ x := by
  induction v generalizing i with
  | zero =>
    have h1 : i=1 := by norm_num at hlt; omega
    simpa [h1] using h
  | succ v ih =>
    rcases Nat.even_or_odd i with he | ho
    · obtain ⟨j,rfl⟩ := he
      apply ih (i:=j) (by omega)
      · rw [pow_succ] at hlt; omega
      · rw [show v+1+d=v+d+1 by omega,pow_succ',←two_mul,mul_assoc] at h
        exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2:ℕ)) h)
    · have hd : 2^d ∣ i*x := (pow_dvd_pow _ (show d ≤ v+1+d by omega)).trans h
      exact ((Nat.coprime_two_left.mpr ho).pow_left d).dvd_of_dvd_mul_left hd

lemma half_dvd (u i : ℕ) (hi : 0 < i) : 2^u ∣ i * (2^u).choose i := by
  cases i with
  | zero => omega
  | succ i =>
    have hu : 2^u-1+1 = 2^u := Nat.sub_add_cancel (Nat.two_pow_pos u)
    have h := Nat.add_one_mul_choose_eq (2^u-1) i
    rw [hu] at h
    rw [mul_comm,← h]
    exact dvd_mul_right _ _

lemma edge_dvd {u v : ℕ} (hv : v≤u) : 2^(u-v) ∣ (2^u).choose (2^v) := by
  apply strip_dvd (i:=2^v) (v:=v) (by positivity)
  · rw [pow_succ]
    have := Nat.two_pow_pos v
    omega
  · rw [Nat.add_sub_of_le hv]
    exact half_dvd _ _ (by positivity)

lemma middle_dvd {u v i : ℕ} (hv : v < u) (hi : 0 < i) (ht : i < 2^v) :
    2^(u-v+1) ∣ (2^u).choose i := by
  cases v with
  | zero => norm_num at ht; omega
  | succ v =>
    apply strip_dvd (v:=v) hi ht
    rw [show v+(u-(v+1)+1)=u by omega]
    exact half_dvd _ _ hi

lemma vand {u v : ℕ} (hv : v < u) (a : ℕ) :
    (a+2^u).choose (2^v) ≡ a.choose (2^v)+(2^u).choose (2^v) [MOD 2^(u-v+1)] := by
  rw [add_comm a, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j : ℕ => Nat.choose (2^u) i * Nat.choose a j) (2^v)]
  have hh : 0 < (2:ℕ)^v := by positivity
  let f : ℕ → ℕ := fun i => (2^u).choose i * a.choose (2^v-i)
  change (∑ i ∈ range (2^v+1), f i) ≡ _ [MOD _]
  rw [sum_range_succ,show (∑ i ∈ range (2^v), f i) =
    (∑ i ∈ range (2^v-1),f (i+1))+f 0 by simpa [Nat.sub_add_cancel hh] using sum_range_succ' f (2^v-1)]
  have hd : 2^(u-v+1) ∣ ∑ i ∈ range (2^v-1), f (i+1) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (middle_dvd hv (by omega) (by rw [mem_range] at hi; omega)) _
  have e : f 0 = a.choose (2^v) := by simp [f]
  have g : f (2^v) = (2^u).choose (2^v) := by simp [f]
  rw [e,g,add_assoc]
  exact Nat.add_modEq_right_iff.mpr hd


end BinaryPeak

open Finset
namespace BinaryPeak

lemma shift_lemma {u v p q : ℕ} (hv : v < u) (hp : Odd p) (hq : Odd q) :
    (p + (2^u).choose (2^v)) * (q + (2^u).choose (2^v)) ≡ p*q [MOD 2^(u-v+1)] := by
  let T := (2^u).choose (2^v)
  have ht : 2^(u-v) ∣ T := edge_dvd hv.le
  have ht' : 2 ∣ T := dvd_trans (dvd_pow_self _ (by omega : u-v ≠ 0)) ht
  have he : 2 ∣ p+q+T := dvd_add (even_iff_two_dvd.mp (hp.add_odd hq)) ht'
  change (p+T)*(q+T) ≡ p*q [MOD _]
  rw [show (p+T)*(q+T)=T*(p+q+T)+p*q by ring]
  exact Nat.add_modEq_right_iff.mpr (by rw [pow_succ]; exact mul_dvd_mul ht he)

lemma gain {x y n l : ℕ} (hx : Odd x) (hy : Odd y) (hl : Even l)
    (h : x ≡ y [MOD 2^n]) : x^l ≡ y^l [MOD 2^(n+1)] := by
  obtain ⟨i,rfl⟩ := hl
  rw [← two_mul,pow_mul,pow_mul]
  apply Nat.ModEq.pow
  have he : 2 ∣ x+y := even_iff_two_dvd.mp (hx.add_odd hy)
  rw [Nat.modEq_iff_dvd,pow_succ]
  push_cast
  rw [sq_sub_sq,add_comm (y:ℤ),mul_comm ((x:ℤ)+y)]
  exact mul_dvd_mul (by simpa using Nat.ModEq.dvd h) (by exact_mod_cast he)

lemma pair (m J V : ℕ) :
    m.choose (J+V) * (J+V).choose V = m.choose J * (m-J).choose V := by
  have h := Nat.choose_mul (n:=m) (k:=J+V) (s:=J) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  rwa [← Nat.choose_symm (show V ≤ J+V by omega),Nat.add_sub_cancel] 

lemma det {m J u v : ℕ} (hv : v<u)
    (hm : J+2^u ≤ m) (hp : Odd ((J+2^v).choose (2^v)))
    (hq : Odd ((m-(J+2^u)).choose (2^v))) :
    m.choose (J+2^u+2^v) * m.choose J ≡
      m.choose (J+2^v) * m.choose (J+2^u) [MOD 2^(u-v+1)] := by
  let p := (J+2^v).choose (2^v)
  let q := (m-(J+2^u)).choose (2^v)
  let P := (J+2^u+2^v).choose (2^v)
  let Q := (m-J).choose (2^v)
  have hPQ : P*Q ≡ p*q [MOD 2^(u-v+1)] := by
    have hh := (vand hv (J+2^v)).mul (vand hv (m-(J+2^u)))
    rw [show J+2^v+2^u = J+2^u+2^v by omega,show m-(J+2^u)+2^u=m-J by rw [← Nat.sub_sub]; exact Nat.sub_add_cancel (by omega)] at hh
    exact hh.trans (shift_lemma hv hp hq)
  apply cancelOdd (hp.mul hq)
  change p*q * _ ≡ p*q * _ [MOD _]
  refine ((hPQ.mul_right _).symm).trans ?_
  have eb : m.choose (J+2^u+2^v)*P=m.choose (J+2^u)*q := pair m (J+2^u) (2^v)
  have ea : m.choose (J+2^v)*p=m.choose J*Q := pair m J (2^v)
  apply congrArg (fun x => x % (2^(u-v+1)))
  calc
    _ = m.choose (J+2^u+2^v)*P*(m.choose J*Q) := by ring
    _ = _ := by rw [eb,←ea]; ring

end BinaryPeak

open Finset
namespace BinaryPeak

abbrev good (m i : ℕ) := m.choose i % 2 = 1

lemma okZero (m : ℕ) : good m 0 := by simp [good]
lemma goodOdd {m i : ℕ} : good m i ↔ Odd (m.choose i) := Nat.odd_iff.symm
lemma goodLe {m i : ℕ} (h : good m i) : i ≤ m := by
  by_contra! e
  simp [good,Nat.choose_eq_zero_of_lt e] at h

lemma lowBit (m i : ℕ) : good m i ↔ i%2 ≤ m%2 ∧ good (m/2) (i/2) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=m) (k:=i) (p:=2)
  unfold good
  rw [show m.choose i%2 = _ from h]
  rcases Nat.mod_two_eq_zero_or_one m with hm|hm <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi|hi <;> simp [hm,hi]

lemma lowAdd {m J j t : ℕ} (hj : j < 2^t) (ha : 2^t ∣ J) :
    good m (J+j) ↔ good m J ∧ good m j := by
  induction t generalizing m J j with
  | zero =>
    have : j=0 := by norm_num at hj; omega
    rw [this,add_zero,and_iff_left (okZero m)]
  | succ t ih =>
    rw [pow_succ'] at ha hj
    obtain ⟨a,rfl⟩ := ha
    rw [mul_assoc]
    have h1 := ih (m:=m/2) (J:=2^t*a) (j:=j/2) (by omega) (dvd_mul_right _ _)
    rw [lowBit,lowBit m (2*(2^t*a)),lowBit m j,
        show (2 * (2^t * a) + j) / 2 = 2^t*a+j/2 by omega,h1,
        show 2*(2^t*a)/2=2^t*a by omega,
        show (2 * (2^t * a) + j) % 2=j%2 by omega,
        show 2*(2^t*a)%2=0 by omega]
    simp [and_assoc,and_comm,and_left_comm]

lemma goodBit (m v : ℕ) : good m (2^v) ↔ m/2^v%2 = 1 := by
  induction v generalizing m with
  | zero => simp [good]
  | succ v ih =>
    rw [lowBit,pow_succ',show 2*2^v/2=2^v by omega,ih, Nat.div_div_eq_div_mul]
    simp

lemma selfBit {J v : ℕ} (ha : 2^(v+1) ∣ J) : good (J+2^v) (2^v) := by
  rw [goodBit]
  obtain ⟨a,rfl⟩ := ha
  rw [pow_succ,mul_assoc, show 2^v*(2*a)+2^v=2^v*(2*a+1) by ring,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
  omega

lemma powerSum {v : ℕ} : 2^v < 2^(v+1) := by
  rw [pow_succ]; have := Nat.two_pow_pos v;omega

lemma four {m J u v l : ℕ} (hv : v<u) (ha : 2^(v+1) ∣ J)
    (hj : good m J) (hs : good m (J+2^u)) (hb : good m (2^v)) (hl : Even l) :
    m.choose (J+2^u+2^v)^l * m.choose J^l ≡
      m.choose (J+2^v)^l * m.choose (J+2^u)^l [MOD 2^(u-v+2)] := by
  have hu : 2^(v+1) ∣ J+2^u := dvd_add ha (pow_dvd_pow _ hv)
  have hx := goodOdd.mp ((lowAdd powerSum hu).mpr ⟨hs,hb⟩)
  have hy := goodOdd.mp ((lowAdd powerSum ha).mpr ⟨hj,hb⟩)
  have hw := hx.mul (goodOdd.mp (selfBit hu))
  rw [pair,Nat.odd_mul] at hw
  rw [←mul_pow,←mul_pow]
  exact gain (hx.mul (goodOdd.mp hj)) (hy.mul (goodOdd.mp hs)) hl
    (det hv (goodLe hs) (goodOdd.mp (selfBit ha)) hw.2)

end BinaryPeak

open Finset
namespace BinaryPeak

def term (m l i : ℕ) : ℕ := if good m i then m.choose i^l else 0
def spanS (m l J n : ℕ) : ℕ := ∑ i ∈ range n, term m l (J+i)
def ones (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => if good m (2^v) then ones m v+1 else ones m v

lemma termEq {m J : ℕ} (l : ℕ) (hj : good m J) : term m l J=m.choose J ^ l :=
  if_pos hj

lemma termOdd {m J : ℕ} (l : ℕ) (hj : good m J) : Odd (term m l J) := by
  rw [termEq l hj]
  exact (goodOdd.mp hj).pow

lemma oddMod {x : ℕ} (hx : Odd x) : x ≡ 1 [MOD 2] := Nat.odd_iff.mp hx

lemma termOne {m J l : ℕ} (hl : Even l) (hj : good m J) : term m l J ≡ 1 [MOD 2^2] := by
  rw [termEq l hj]
  have h := goodOdd.mp hj
  simpa using gain (n:=1) h odd_one hl (by simpa using oddMod h)

lemma spanAdd (m l J a b : ℕ) :
    spanS m l J (a+b) = spanS m l J a + spanS m l (J+a) b := by
  simp [spanS,sum_range_add,add_assoc]

lemma fullSplit (m l J v : ℕ) :
    spanS m l J (2^(v+1)) = spanS m l J (2^v) + spanS m l (J+2^v) (2^v) := by
  rw [pow_succ,mul_two,spanAdd]

lemma spanEmpty {m J v n : ℕ} (l : ℕ) (ha : 2^v ∣ J) (hn : n ≤ 2^v)
    (hj : ¬ good m J) : spanS m l J n = 0 := by
  apply sum_eq_zero
  intro i hi
  have h := (lowAdd (m:=m) ((mem_range.mp hi).trans_le hn) ha)
  exact if_neg (fun a => hj (h.mp a).1)

lemma shiftMul {x y c a b : ℕ} (hc : 2^a ∣ c)
    (h : x ≡ y [MOD 2^b]) : c*x ≡ c*y [MOD 2^(a+b)] := by
  rw [pow_add]
  exact Nat.ModEq.of_dvd (mul_dvd_mul hc (dvd_refl _)) (h.mul_left' c)

lemma dropMod {x y a b : ℕ} (hab : a≤b)
    (h : x ≡ y [MOD 2^b]) : x ≡ y [MOD 2^a] :=
  Nat.ModEq.of_dvd (pow_dvd_pow _ hab) h

lemma modPowDvd {x a : ℕ} (h : x ≡ 2^a [MOD 2^(a+1)]) : 2^a ∣ x :=
  Nat.modEq_zero_iff_dvd.mp ((dropMod (Nat.le_succ _) h).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

lemma shiftBase {m J u v l a : ℕ}
    (hv : v<u) (ha : 2^(v+1) ∣ J) (hj : good m J)
    (hs : good m (J+2^u)) (hb : good m (2^v)) (hl : Even l)
    (hx : 2^a ∣ spanS m l (J+2^v) (2^v))
    (hy : spanS m l (J+2^v+2^u) (2^v) * term m l (J+2^v) ≡
      spanS m l (J+2^v) (2^v) * term m l (J+2^v+2^u) [MOD 2^(a+(u-v+2))]) :
    spanS m l (J+2^u+2^v) (2^v) * term m l J ≡
      spanS m l (J+2^v) (2^v) * term m l (J+2^u) [MOD 2^(a+(u-v+2))] := by
  have hu : 2^(v+1) ∣ J+2^u := dvd_add ha (pow_dvd_pow _ hv)
  have h1 := (lowAdd powerSum ha).mpr ⟨hj,hb⟩
  have h2 := (lowAdd powerSum hu).mpr ⟨hs,hb⟩
  have detf : term m l (J+2^u+2^v)*term m l J ≡
      term m l (J+2^v)*term m l (J+2^u) [MOD 2^(u-v+2)] := by
    rw [termEq l h2,termEq l hj,termEq l h1,termEq l hs]
    exact four hv ha hj hs hb hl
  rw [add_right_comm J (2^v) (2^u)] at hy
  have hr := hy.mul_right (term m l J)
  rw [mul_assoc,mul_assoc] at hr
  have hf := hr.trans (shiftMul hx detf)
  apply cancelOdd (termOdd l h1)
  simp only [mul_left_comm, mul_assoc, mul_comm] at hf ⊢
  exact hf

end BinaryPeak

open Finset

namespace BinaryPeak

lemma splitVal {x y f g a : ℕ} (hf : f ≡ 1 [MOD 2^2]) (hg : g ≡ 1 [MOD 2^2])
    (hx : x ≡ 2^a [MOD 2^(a+1)]) (hs : y*f ≡ x*g [MOD 2^(a+2)]) :
    x+y ≡ 2^(a+1) [MOD 2^(a+1+1)] := by
  have hf' : Odd f := Nat.odd_iff.mpr (dropMod (show 1≤2 by decide) hf)
  have hh : y ≡ x [MOD 2^(a+2)] := by
    apply cancelOdd hf'
    rw [mul_comm f,mul_comm f]
    exact hs.trans (shiftMul (modPowDvd hx) (hg.trans hf.symm))
  have h2 := hx.mul_left' 2
  rw [← pow_succ',← pow_succ',two_mul] at h2
  exact ((Nat.ModEq.refl x).add hh).trans h2

/-- Full blocks have exact order. At the same time the ratios for a shift by
a higher bit agree to a precision which increases with the separation. -/
theorem blocks (m l t : ℕ) (hl : Even l) :
    ∀ J : ℕ, 2^t ∣ J → good m J →
    (spanS m l J (2^t) ≡ 2^(ones m t) [MOD 2^(ones m t+1)]) ∧
    ∀ u : ℕ, t ≤ u → good m (J+2^u) →
      (spanS m l (J+2^u) (2^t) * term m l J ≡
       spanS m l J (2^t) * term m l (J+2^u) [MOD 2^(ones m t+(u-t+2))]) := by
  induction t with
  | zero =>
    intro J ha hj
    constructor
    · simpa [ones, spanS] using oddMod (termOdd l hj)
    · intro u hu hs
      simp only [pow_zero, spanS, sum_range_one,add_zero]
      rw [mul_comm]
  | succ v ih =>
    intro J ha hj
    have hv : 2^v ∣ J := (pow_dvd_pow 2 (Nat.le_succ v)).trans ha
    have hv' : 2^v ∣ J+2^v := dvd_add hv (dvd_refl _)
    obtain ⟨h0,h1⟩ := ih J hv hj
    by_cases hb : good m (2^v)
    · have ho := (lowAdd powerSum ha).mpr ⟨hj,hb⟩
      have on : ones m (v+1)=ones m v+1 := if_pos hb
      rw [on,fullSplit]
      constructor
      · have w := h1 v (le_refl _) ho
        rw [Nat.sub_self,zero_add] at w
        exact splitVal (termOne hl hj) (termOne hl ho) h0 w
      · intro u hu hs
        have ha' : 2^(v+1) ∣ J+2^u := dvd_add ha (pow_dvd_pow _ hu)
        have e := (lowAdd powerSum ha').mpr ⟨hs,hb⟩
        rw [add_right_comm J (2^u) (2^v)] at e
        obtain ⟨h2,h3⟩ := ih (J+2^v) hv' ho
        have h4 := shiftBase hu ha hj hs hb hl (modPowDvd h2) (h3 u (by omega) e)
        rw [fullSplit,add_mul,add_mul,
          show ones m v+1+(u-(v+1)+2)=ones m v+(u-v+2) by omega]
        exact (h1 u (by omega) hs).add h4
    · have on : ones m (v+1)=ones m v := if_neg hb
      have hzero : ∀ N : ℕ, 2^(v+1) ∣ N → spanS m l N (2^(v+1))=spanS m l N (2^v) := by
        intro N hN
        have hm : ¬ good m (N+2^v) := fun h => hb ((lowAdd powerSum hN).mp h).2
        have hvn := (pow_dvd_pow 2 (Nat.le_succ v)).trans hN
        rw [fullSplit,spanEmpty l (dvd_add hvn (dvd_refl _)) (le_refl _) hm,add_zero]
      rw [hzero J ha,on]
      refine ⟨h0,?_⟩
      intro u hu hs
      rw [hzero _ (dvd_add ha (pow_dvd_pow _ hu))]
      exact dropMod (by omega) (h1 u (by omega) hs)

end BinaryPeak

open Finset
namespace BinaryPeak

lemma onesLe (m t : ℕ) : ones m t ≤ t := by
  induction t with
  | zero => simp [ones]
  | succ t ih => rw [ones]; split <;> omega

lemma onesHalf (m t : ℕ) : ones m (t+1) = ones (m/2) t + m%2 := by
  induction t with
  | zero =>
    simp only [ones.eq_2 m 0,goodBit,pow_zero,Nat.div_one,ones.eq_1,good,Nat.choose_one_right]
    split <;> omega
  | succ t ih =>
    rw [ones.eq_2 m (t+1),ones.eq_2 (m/2) t,ih]
    simp only [goodBit]
    simp only [Nat.div_div_eq_div_mul,pow_succ' 2 t]
    split <;> omega

lemma onesSize (m t : ℕ) : 2^(ones m t) ≤ m+1 := by
  induction t generalizing m with
  | zero => simp [ones]
  | succ t ih =>
    rw [onesHalf]
    have h := ih (m/2)
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0,add_zero];omega
    · rw [h1,pow_succ];omega

lemma zerosAbove {m J a b : ℕ} (l : ℕ) (hab : a ≤ b)
    (hn : ∀ i, a ≤ i → i < b → ¬good m (J+i)) :
    spanS m l J a = spanS m l J b := by
  conv => rhs; rw [← Nat.add_sub_of_le hab,spanAdd]
  have h : spanS m l (J+a) (b-a) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [add_assoc]
    exact if_neg (hn (a+j) (by omega) (by rw [mem_range] at hj;omega))
  rw [h,add_zero]

lemma fullRow {m t l : ℕ} (hl : Even l) (hm : m<2^t) :
    spanS m l 0 (m+1) ≡ 2^ones m t [MOD 2^(ones m t+1)] := by
  have hz : spanS m l 0 (m+1)=spanS m l 0 (2^t) := by
    apply zerosAbove l hm
    exact fun i hi _ h => by have := goodLe h;omega
  rw [hz]
  exact (blocks m l t hl 0 (dvd_zero _) (okZero m)).1

lemma prefixOrder (m l t : ℕ) (hl : Even l) :
    ∀ J n : ℕ, 2^t ∣ J → good m J → 0 < n → n ≤ 2^t →
    (spanS m l J n = spanS m l J (2^t) ∧ 2^ones m t ≤ n) ∨
    (∃ b, b < ones m t ∧ 2^b ≤ n ∧ (spanS m l J n ≡ 2^b [MOD 2^(b+1)])) := by
  induction t with
  | zero =>
    intro J n ha hj hn ht
    have : n=1 := by norm_num at ht;omega
    left
    simp [ones,this]
  | succ v ih =>
    intro J n ha hj hn ht
    have hv : 2^v ∣ J := (pow_dvd_pow 2 (Nat.le_succ v)).trans ha
    have hv' : 2^v ∣ J+2^v := dvd_add hv (dvd_refl _)
    have h0 := (blocks m l v hl J hv hj).1
    have hp := Nat.two_pow_pos v
    rw [fullSplit,ones.eq_2 m v]
    rw [pow_succ] at ht
    by_cases hb : good m (2^v)
    · rw [if_pos hb]
      by_cases h : n≤2^v
      · right
        rcases ih J n hv hj hn h with ⟨he,hz⟩ | ⟨b,hb,hz,he⟩
        · exact ⟨ones m v,by omega,hz,he.symm ▸ h0⟩
        · exact ⟨b,by omega,hz,he⟩
      · have hu := (lowAdd powerSum ha).mpr ⟨hj,hb⟩
        have HE : spanS m l J n =
            spanS m l J (2^v)+spanS m l (J+2^v) (n-2^v) := by
          simpa [Nat.add_sub_of_le (show 2^v ≤ n by omega)] using spanAdd m l J (2^v) (n-2^v)
        rw [HE]
        rcases ih _ (n-2^v) hv' hu (by omega) (by omega) with ⟨he,hz⟩ | ⟨b,hb,hz,he⟩
        · left
          rw [he,pow_succ]
          have hs := Nat.pow_le_pow_right (by decide : 0<2) (onesLe m v)
          exact ⟨rfl,by omega⟩
        · right
          have hzero : spanS m l J (2^v) ≡ 0 [MOD 2^(b+1)] :=
            Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hb).trans (modPowDvd h0))
          exact ⟨b,by omega,by omega,by simpa using hzero.add he⟩
    · rw [if_neg hb]
      have hm : ¬ good m (J+2^v) := fun h => hb ((lowAdd powerSum ha).mp h).2
      rw [spanEmpty l hv' (le_refl _) hm,add_zero]
      by_cases h : n≤2^v
      · exact ih J n hv hj hn h
      · left
        have hs := Nat.pow_le_pow_right (by decide : 0<2) (onesLe m v)
        refine ⟨?_,by omega⟩
        have HE := spanAdd m l J (2^v) (n-2^v)
        rw [Nat.add_sub_of_le (by omega : 2^v ≤ n),spanEmpty l hv' (by omega) hm,add_zero] at HE
        exact HE

end BinaryPeak

open Finset
namespace BinaryPeak

def partialRow (m l n : ℕ) : ℕ := ∑ i ∈ range n, m.choose i ^ l
abbrev exactAt (b x : ℕ) := x ≡ 2^b [MOD 2^(b+1)]

lemma exactProd {x y a b : ℕ} (hx : exactAt a x) (hy : exactAt b y) :
    exactAt (a+b) (x*y) := by
  have h₁ := shiftMul (modPowDvd hx) hy
  have h₂ := shiftMul (dvd_refl (2^b)) hx
  rw [mul_comm (2^b) x, mul_comm (2^b) (2^a),show b+(a+1)=a+(b+1) by omega] at h₂
  unfold exactAt
  rw [pow_add (2:ℕ) a b,add_assoc]
  exact h₁.trans h₂

lemma exactNonzero {x a : ℕ} (h : exactAt a x) (hd : 2^(a+1) ∣ x) : False := by
  have H := Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact not_le_of_gt powerSum (Nat.le_of_dvd (Nat.two_pow_pos _) H)

lemma trim {m l : ℕ} (n : ℕ) :
    partialRow m l n ≡ spanS m l 0 n [MOD 2^l] := by
  unfold partialRow spanS
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,zero_add]
    apply ih.add
    by_cases h : good m n
    · rw [termEq l h]
    · have h2 : 2 ∣ m.choose n := by unfold good at h; omega
      rw [term,if_neg h]
      exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd h2 _)

lemma partialOrder {m n l : ℕ} (hl : Even l) (hn : 0<n) (ha : n<2^l) :
    ∃ b < l, exactAt b (partialRow m l n) := by
  have lift : ∀ b : ℕ, 2^b ≤ n → exactAt b (spanS m l 0 n) →
      ∃ b < l, exactAt b (partialRow m l n) := by
    intro b hb hh
    have hbl : b<l := by
      by_contra! h
      exact (not_le_of_gt ha) ((Nat.pow_le_pow_right (by decide : 0<2) h).trans hb)
    exact ⟨b,hbl,(dropMod hbl (trim n)).trans hh⟩
  rcases prefixOrder m l l hl 0 n (dvd_zero _) (okZero m) hn ha.le with h | ⟨b,_,hb,hh⟩
  · exact lift _ h.2 (h.1.symm ▸ (blocks m l l hl 0 (dvd_zero _) (okZero m)).1)
  · exact lift _ hb hh

lemma totalOrder {m t l : ℕ} (hl : Even l) (hm : m < 2^t) (hs : ones m t < l) :
    exactAt (ones m t) (partialRow m l (m+1)) :=
  (dropMod hs (trim (m+1))).trans (fullRow hl hm)

lemma totalLower {m t l : ℕ} (hl : Even l) (hm : m < 2^t) (hs : ones m t ≤ l) :
    2^(ones m t) ∣ partialRow m l (m+1) := by
  have h := Nat.modEq_zero_iff_dvd.mpr (modPowDvd (fullRow hl hm))
  exact Nat.modEq_zero_iff_dvd.mp ((dropMod hs (trim (m+1))).trans h)

lemma rawFour {m i l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) :
    m.choose i ^ l ≡ (if good m i then 1 else 0) [MOD 2^2] := by
  by_cases h : good m i
  · rw [if_pos h,←termEq l h]
    exact termOne hl h
  · rw [if_neg h]
    have he : 2 ∣ m.choose i := by unfold good at h;omega
    exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hl2).trans (pow_dvd_pow_of_dvd he _))

end BinaryPeak

open Finset
namespace BinaryPeak

lemma trimPair {l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) (m i : ℕ) :
    (2*m+1).choose (2*i)^l+(2*m+1).choose (2*i+1)^l ≡
      2*m.choose i [MOD 2^2] := by
  have hb : good (2*m+1) (2*i) ↔ good m i := by
    rw [lowBit,show (2*m+1)%2=1 by omega,show 2*i/2=i by omega,
        show (2*m+1)/2=m by omega]
    exact and_iff_right (by omega)
  have hc : good (2*m+1) (2*i+1) ↔ good m i := by
    rw [lowBit,show (2*m+1)%2=1 by omega,show (2*i+1)/2=i by omega,
        show (2*m+1)/2=m by omega]
    exact and_iff_right (by omega)
  refine ((rawFour (m:=2*m+1) (i:=2*i) hl hl2).add
    (rawFour (m:=2*m+1) (i:=2*i+1) hl hl2)).trans ?_
  simp only [hb,hc,← two_mul]
  have hu : (if good m i then 1 else 0) ≡ m.choose i [MOD 2] := by
    unfold good Nat.ModEq
    split <;> omega
  exact hu.mul_left' 2

lemma pairSum {l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) (m n : ℕ) :
    partialRow (2*m+1) l (2*n) ≡
      2*(∑ i ∈ range n, m.choose i) [MOD 2^2] := by
  unfold partialRow
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [mul_add,mul_one,sum_range_succ,sum_range_succ,sum_range_succ,mul_add,add_assoc]
    exact ih.add (trimPair hl hl2 m n)

lemma pascalPartial (m n : ℕ) :
    (∑ i ∈ range (n+1), (m+1).choose i) ≡ m.choose n [MOD 2] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sum_range_succ,Nat.choose_succ_succ']
    exact (ih.add (Nat.ModEq.refl _)).trans (by unfold Nat.ModEq;omega)

lemma edgeEven (h : ℕ) (hh : 0<h) : (3*h-1).choose h ≡ 0 [MOD 2] := by
  have he : 3*h-1+1=3*h := by omega
  have heq := Nat.choose_mul_succ_eq (3*h-1) h
  rw [he,show 3*h-h = 2*h by omega,← mul_assoc,← mul_assoc] at heq
  have hr := Nat.eq_of_mul_eq_mul_right hh heq
  unfold Nat.ModEq
  omega

lemma inclusiveFour {k l : ℕ} (hk : Even k) (hk2 : 2≤k) (hl : Even l) (hl2 : 2≤l) :
    2^2 ∣ partialRow (3*k+1) l (k+2) := by
  obtain ⟨h,he⟩ := hk
  rw [show 3*k+1=2*(3*h)+1 by omega,show k+2=2*(h+1) by omega]
  have hp := pascalPartial (3*h-1) h
  rw [show 3*h-1+1 = 3*h by omega] at hp
  have hu := (hp.trans (edgeEven h (by omega))).mul_left' 2
  rw [mul_zero] at hu
  exact Nat.modEq_zero_iff_dvd.mp ((pairSum hl hl2 (3*h) (h+1)).trans hu)

end BinaryPeak

open Finset
namespace BinaryPeak

lemma nextCount {t k : ℕ} (ht : 1≤t) (hk : Even k) :
    ones (k+1) t = ones k t+1 ∧ 2^(ones k t+1) ≤ k+2 := by
  obtain ⟨h,hh⟩ := hk
  cases t with
  | zero => omega
  | succ t =>
    rw [onesHalf,onesHalf k,show (k+1)%2=1 by omega,show k%2=0 by omega,
      show (k+1)/2=h by omega,show k/2=h by omega,add_zero,pow_succ]
    exact ⟨rfl,by have := onesSize h t;omega⟩

lemma avoidLast {k l : ℕ} (hl : 4 ≤ l) (ha : good (3*k+1) (k+1)) :
    k+2 ≠ 2^l := by
  intro h
  have ht : 8 ∣ k+2 := by rw [h]; exact pow_dvd_pow (2:ℕ) (show 3≤l by omega)
  have h0 := ((lowBit _ _).mp ha).2
  have h1 := ((lowBit _ _).mp h0).2
  have h2 := ((lowBit _ _).mp h1).1
  omega

lemma noInner {k l : ℕ} (hl : 4 ≤ l) (hk2 : 2≤k) (hk : Even k)
    (he : Even l) (hw : k+1 < 2^l) :
    partialRow (3*k+1) l (k+1) * partialRow (k+1) l (k+2) ≠
    partialRow (3*k+1) l (k+2) * partialRow k l (k+1) := by
  have hs : ones k l<l := by
    by_contra! h
    exact (not_le_of_gt hw) ((Nat.pow_le_pow_right (by decide : 0<2) h).trans (onesSize k l))
  have hn := nextCount (by omega : 1≤l) hk
  have hd := totalOrder he (by omega : k<2^l) hs
  have heq : partialRow (3*k+1) l (k+2) =
      partialRow (3*k+1) l (k+1) + (3*k+1).choose (k+1)^l := by
    simp only [partialRow,sum_range_succ]
  intro h
  by_cases ha : good (3*k+1) (k+1)
  · have hs' : ones (k+1) l < l := by
      by_contra! e
      have ht : 2^l ≤ 2^(ones (k+1) l) := Nat.pow_le_pow_right (by decide) e
      rw [hn.1] at ht
      exact avoidLast hl ha (by omega)
    have hd' := totalOrder he hw hs'
    have h4 := inclusiveFour hk hk2 he (by omega)
    have ho := (goodOdd.mp ha).pow (n:=l)
    have hp : exactAt 0 (partialRow (3*k+1) l (k+1)) := by
      apply oddMod
      rw [heq] at h4
      rw [Nat.odd_iff] at ho ⊢
      norm_num at h4
      omega
    have ht := exactProd hp hd'
    apply exactNonzero ht
    rw [h,zero_add,hn.1,show ones k l+1+1=2+ones k l by omega,pow_add]
    exact mul_dvd_mul h4 (modPowDvd hd)
  · have hj : 2 ∣ (3*k+1).choose (k+1) := by unfold good at ha;omega
    obtain ⟨b,hb,hp⟩ := partialOrder (m:=3*k+1) he (by omega) hw
    have hp' : exactAt b (partialRow (3*k+1) l (k+2)) := by
      rw [heq]
      have hzero : (3*k+1).choose (k+1)^l ≡ 0 [MOD 2^(b+1)] :=
        Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hb).trans (pow_dvd_pow_of_dvd hj l))
      simpa only [add_zero] using hp.add hzero
    have hd' := totalLower he hw (show ones (k+1) l ≤ l by omega)
    apply exactNonzero (exactProd hp' hd)
    rw [←h,add_assoc,pow_add,←hn.1]
    exact mul_dvd_mul (modPowDvd hp) hd'

end BinaryPeak

/-!
# Strict descent above an explicit quadratic bound

For the a=1, m=3k+1 boundary of Byun and Poznanović (arXiv:2604.14639).
The split of each powered Pascal entry between its two neighbors and the
quadratic inverse-power comparison were inspired by josephabickel,
https://github.com/lefttosolve2/open-math-agents/pull/332275,
head 94a2f7b012fbbca14f140aff1688f93570939d94. That work also proves
the large-row sign. We give independent proofs here with a simpler
variance lower bound (k+1-l)/l, a two-variable recurrence, and the
weighted finite-prefix estimate from the odd-index branch of PR #363007.
The running Pascal coefficient check adapts the fast sum used in #332275.
No result from either proof file is assumed.
-/

open Finset

namespace GPOuter
noncomputable section
def C (n k : ℕ) : ℝ := n.choose k

lemma Cpos {n k : ℕ} (hk : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos hk

lemma Cnonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

lemma Crec {n k : ℕ} (hk : k ≤ n) :
    ((k:ℝ) + 1) * C n (k+1) = ((n:ℝ) - k) * C n k := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  unfold C
  rw [mul_comm, h, mul_comm]

lemma pair_power {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hv : 0 ≤ v)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a * (x^l - y^l) ≤ (l:ℝ)*v*(x^l + y^l) := by
  have hxy : y ≤ x := sub_nonneg.mp (by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_zero, h]
    positivity)
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (x+y)*(x^l+y^l) ≤ 2*(x^(l+1)+y^(l+1)) := by
      have h' := mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy l))
      rw [pow_succ, pow_succ]
      linarith only [h']
    have hi := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have he := congrArg (fun t : ℝ => t*(x^l+y^l)) h
    have hj := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    push_cast
    rw [pow_succ, pow_succ] at hj ⊢
    linarith only [hi,he,hj]


lemma both {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a*v*(x^l - y^l) ≤ (l:ℝ)*v^2*(x^l + y^l) := by
  rcases le_total 0 v with hp|hp
  · linarith only [mul_le_mul_of_nonneg_left (pair_power hx hy ha hp h l) hp]
  · have hn := neg_nonneg.mpr hp
    have he : a*(y-x) = -v*(y+x) := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left (pair_power hy hx ha hn he l) hn]

def D (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), C k i ^ l
def V (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), (2*(i:ℝ)-k)^2 * C k i ^ l

lemma Dpos (k l : ℕ) : 0 < D k l :=
  Finset.sum_pos' (fun i _ => pow_nonneg (Cnonneg k i) l)
    ⟨0,by simp,by simp [C]⟩

lemma variance (k l : ℕ) (hl : 0 < l) :
    ((k:ℝ)+1-l)*D k l ≤ (l:ℝ)*V k l := by
  let g (i : ℕ) := (((k:ℝ)+1)*(2*(i:ℝ)-k-1) +
    (l:ℝ)*(2*(i:ℝ)-k-1)^2) * C k i ^ l
  have e (i : ℕ) (hi : i ∈ range (k+1)) :
      2*((k:ℝ)+1-l)*C k i^l - 2*(l:ℝ)*((2*(i:ℝ)-k)^2*C k i^l) ≤ g (i+1)-g i := by
    have eh := Crec (n:=k) (k:=i) (by simpa using hi)
    have hb : ((k:ℝ)+1)*(C k i-C k (i+1)) = (2*(i:ℝ)-k+1)*(C k i+C k (i+1)) := by
      linarith only [eh]
    have hz := both (Cnonneg _ _) (Cnonneg _ _) (by positivity) hb l
    unfold g
    push_cast
    linarith only [hz]
  have hs := Finset.sum_le_sum e
  rw [sum_range_sub, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have h0 : 0 ≤ g 0 := by
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    simp only [g, C, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Nat.cast_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg ((k:ℝ)+1))]
  have he : g (k+1) = 0 := by simp [g, C, zero_pow hl.ne']
  rw [he] at hs
  unfold D V
  linarith only [hs,h0]

lemma reciprocal {z : ℝ} (hz : z^2 < 1) (p : ℕ) :
    2 + (p:ℝ)*(p+1)*z^2 ≤ (1/(1-z))^p + (1/(1+z))^p ∧
    2*(p:ℝ)*z^2 ≤ z*((1/(1-z))^p - (1/(1+z))^p) := by
  have h₁ : 0 < 1-z := by nlinarith
  have h₂ : 0 < 1+z := by nlinarith
  have hd : 0 < 1-z^2 := by linarith
  induction p with
  | zero => norm_num
  | succ p ih =>
    let a := (1/(1-z))^p
    let b := (1/(1+z))^p
    have hs : (1-z^2) * (a*(1/(1-z)) + b*(1/(1+z))) =
        (a+b)+z*(a-b) := by field_simp; ring
    have ht : (1-z^2) * (z*(a*(1/(1-z)) - b*(1/(1+z)))) =
        z*(a-b)+z^2*(a+b) := by field_simp; ring
    have hA : 2+(p:ℝ)*(p+1)*z^2 ≤ a+b := ih.1
    have hB : 2*(p:ℝ)*z^2 ≤ z*(a-b) := ih.2
    have hA' : 2 ≤ a+b := by linarith only [hA,show 0 ≤ (p:ℝ)*(p+1)*z^2 by positivity]
    simp only [pow_succ _ p, Nat.cast_add, Nat.cast_one]
    constructor
    · apply le_of_mul_le_mul_left _ hd
      rw [hs]
      linarith only [hA,hB, show 0 ≤ ((p:ℝ)+1)*(p+1+1)*z^4 by positivity]
    · apply le_of_mul_le_mul_left _ hd
      rw [ht]
      linarith only [hB,mul_le_mul_of_nonneg_left hA' (sq_nonneg z),
        show 0 ≤ 2*((p:ℝ)+1)*z^4 by positivity]
def ratio (r : ℕ) : ℝ := (2*(r:ℝ)+1)/((r:ℝ)+1)

lemma ratio_ge (r : ℕ) : 1 ≤ ratio r := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α:=ℝ) r)]

lemma ratio_pos (r : ℕ) : 0 < ratio r := lt_of_lt_of_le zero_lt_one (ratio_ge _)

def back (r i : ℕ) : ℝ := (i:ℝ)/(3*(r:ℝ)+2-i)
def weight (r l i : ℕ) : ℝ := C (3*r+1) i ^ l
def prev (r l i : ℕ) : ℝ := back r i ^ l * weight r l i
def gap (r i : ℕ) : ℝ := (r:ℝ)+1-i

lemma weight_nonneg (r l i : ℕ) : 0 ≤ weight r l i := pow_nonneg (Cnonneg _ _) _

lemma gap_nonneg {r i : ℕ} (hi : i ≤ r) : 0 ≤ gap r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold gap
  linarith

lemma back_bounds {r i : ℕ} (hi : i ≤ r) : 0 ≤ back r i ∧ back r i ≤ 1/2 := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  unfold back
  exact ⟨by positivity, (div_le_iff₀ hd).2 (by linarith)⟩

lemma prev_succ {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    prev r l (i+1) = weight r l i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-(i+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hc := Crec (n:=3*r+1) (k:=i) (by omega)
  push_cast at hc
  unfold prev weight back
  rw [← mul_pow]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  linarith only [hc]

lemma next_weight (r l : ℕ) : weight r l (r+1) = ratio r ^ l * weight r l r := by
  have hc := Crec (n:=3*r+1) (k:=r) (by omega)
  push_cast at hc
  unfold weight ratio
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [hc]

lemma loss {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    2*((r:ℝ)+1)*(1 - (ratio r * back r i)^l) ≤ 3*(l:ℝ)*gap r i := by
  have hx : 0 ≤ ratio r * back r i := mul_nonneg (ratio_pos _).le (back_bounds hi).1
  have hp := one_add_mul_le_pow (show -2 ≤ ratio r * back r i - 1 by linarith) l
  rw [show 1 + (ratio r * back r i - 1) = ratio r * back r i by ring] at hp
  have hy : 2*((r:ℝ)+1)*(1-ratio r * back r i) ≤ 3*gap r i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hd' : 0 < (r:ℝ)*3+2-i := by linarith
    unfold ratio back gap
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1-i by linarith)
      (show 0 ≤ 3*((r:ℝ)-i)+2 by linarith)]
  have hi₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  have hi₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [hi₁,hi₂]

def total (r l : ℕ) := ∑ i ∈ range (r+1), weight r l i
def spread (r l : ℕ) := ∑ i ∈ range (r+1), gap r i * weight r l i

lemma total_pos (r l : ℕ) : 0 < total r l := by
  refine Finset.sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨0, mem_range.mpr (by omega), ?_⟩
  simp [weight, C]

lemma shift_prev (r l : ℕ) (hl : 0 < l) (f : ℕ → ℝ) :
    (∑ i ∈ range (r+1), f i * prev r l i) =
    ∑ i ∈ range r, f (i+1) * weight r l i := by
  rw [sum_range_succ']
  have hz : prev r l 0 = 0 := by simp [prev, back, zero_pow hl.ne']
  rw [hz, mul_zero, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [prev_succ (Finset.mem_range.mp hi).le]

lemma total_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), prev r l i) = total r l - weight r l r := by
  have ha := shift_prev r l hl (fun _ => 1)
  simp only [one_mul] at ha
  unfold total
  rw [ha, sum_range_succ, add_sub_cancel_right]

lemma spread_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), gap r i * prev r l i) = spread r l - total r l := by
  unfold total spread
  rw [shift_prev r l hl, ← sum_sub_distrib, sum_range_succ]
  have hz : gap r r = 1 := by unfold gap; ring
  rw [hz, one_mul, sub_self, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  unfold gap
  push_cast
  ring

lemma spread_le (r l : ℕ) (hl : 0 < l) :
    (1-(1/2:ℝ)^l) * spread r l ≤ total r l := by
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      gap r i * prev r l i ≤ (1/2:ℝ)^l * (gap r i * weight r l i) := by
    have hi' : i ≤ r := by simpa using hi
    have hp := pow_le_pow_left₀ (back_bounds hi').1 (back_bounds hi').2 l
    unfold prev
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (gap_nonneg hi') (weight_nonneg _ _ _))
  have hs := Finset.sum_le_sum he
  rw [spread_prev r l hl, ← Finset.mul_sum] at hs
  change spread r l - total r l ≤ (1/2:ℝ)^l * spread r l at hs
  linarith

lemma loss_sum (r l : ℕ) (hl : 0 < l) :
    2*((r:ℝ)+1)*(total r l + weight r l (r+1) - ratio r ^ l * total r l) ≤
      3*(l:ℝ)*spread r l := by
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) :
      2*((r:ℝ)+1)*(weight r l i - ratio r ^ l * prev r l i) ≤
        3*(l:ℝ)*(gap r i * weight r l i) := by
    have hx := mul_le_mul_of_nonneg_right (loss (show i ≤ r by simpa using hi) l)
      (weight_nonneg r l i)
    rw [mul_pow] at hx
    unfold prev
    linarith only [hx]
  have hs := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, total_prev r l hl,
    ← Finset.mul_sum] at hs
  rw [next_weight]
  change 2*((r:ℝ)+1)*(total r l - ratio r ^ l * (total r l - weight r l r)) ≤
    3*(l:ℝ)*spread r l at hs
  linarith only [hs]


lemma split_power (k p : ℕ) :
    D (k+1) (p+1) = ∑ i ∈ range (k+1),
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let g (i : ℕ) := C k i * C (k+1) i ^ p
  let h (i : ℕ) := C k i * C (k+1) (i+1) ^ p
  have hf (i : ℕ) : C (k+1) (i+1) ^ (p+1) = g (i+1)+h i := by
    have hp : C (k+1) (i+1) = C k i + C k (i+1) := by
      simp [C, Nat.choose_succ_succ']
    unfold g h
    rw [pow_succ, ← add_mul, add_comm (C k (i+1)), ← hp, mul_comm]
  have hg : (∑ i ∈ range (k+1), g (i+1)) + 1 = ∑ i ∈ range (k+1), g i := by
    have he := sum_range_succ' g (k+1)
    rw [sum_range_succ g (k+1)] at he
    rw [show g 0 = 1 by simp [g,C], show g (k+1)=0 by simp [g,C], add_zero] at he
    exact he.symm
  unfold D
  rw [sum_range_succ']
  simp only [hf, sum_add_distrib, show C (k+1) 0 = 1 by simp [C], one_pow, mul_add]
  change _ = (∑ i ∈ range (k+1), g i) + ∑ i ∈ range (k+1), h i
  linarith only [hg]

def base (n : ℝ) := 2*n/(n+1)

lemma scaled {k i : ℕ} (hi : i ≤ k) (p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2*C k i^(p+1) + (p:ℝ)*(p+1)/(n+1)^2 *
      ((2*(i:ℝ)-k)^2*C k i^(p+1))) ≤
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let n := (k:ℝ)+1
  let z := (2*(i:ℝ)-k)/(n+1)
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < n-i := by unfold n; linarith
  have h₁ : 0 < 1-z := by
    unfold z
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    unfold n
    linarith
  have h₂ : 0 < 1+z := by
    have hh : -1 < z := by
      unfold z
      rw [lt_div_iff₀ (by positivity)]
      unfold n
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith
  have hz : z^2 < 1 := by nlinarith [mul_pos h₁ h₂]
  have he : C (k+1) i = C k i * (base n * (1/(1-z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq k i)
    simp only [Nat.cast_mul,Nat.cast_sub (show i≤k+1 by omega),Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1-z)) = n/(n-i) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc,eq_div_iff ha.ne']
    exact h.symm
  have hf : C (k+1) (i+1) = C k i * (base n * (1/(1+z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq k i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1+z)) = n/((i:ℝ)+1) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc, eq_div_iff (by positivity),mul_comm (C k i)]
    exact h.symm
  have hb : 0 ≤ base n := by unfold base; positivity
  have hm := mul_le_mul_of_nonneg_left (reciprocal hz p).1
    (mul_nonneg (pow_nonneg hb p) (pow_nonneg (Cnonneg k i) (p+1)))
  rw [he,hf]
  simp only [mul_pow,pow_succ _ p] at hm ⊢
  rw [show z^2=(2*(i:ℝ)-k)^2/(n+1)^2 by unfold z; rw [div_pow]] at hm
  unfold n at hm ⊢
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

lemma Dlower (k p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2 + (p:ℝ)*(n-(p+1))/(n+1)^2) * D k (p+1) ≤ D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hw : 0 ≤ base n ^ p := pow_nonneg (by unfold base; positivity) _
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    scaled (k:=k) (i:=i) (by simpa using hi) p)
  dsimp only at hs ⊢
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [split_power]
  refine le_trans ?_ hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have hv := variance k (p+1) (by omega)
  push_cast at hv
  have hu := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (p:ℝ)/(n+1)^2 by positivity)
  unfold n D V at hu
  unfold D
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

def errTerm (n l : ℝ) := 1-3*(l^2-1)/(2*n)

lemma alg (n p : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    (2*n-1)/n + errTerm n (p+1)/n ≤
      (1-p/(2*n))*(2+p*(n-(p+1))/(n+1)^2) := by
  unfold errTerm
  field_simp
  linarith only [show 0 ≤ p*((p^2+7*p+10)*n+3*p+6) by positivity]

lemma base_lower (n : ℝ) (hn : 1 ≤ n) (p : ℕ) :
    ((2*n-1)/n) ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
  have hp : 0 < n := by linarith
  have ht : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hp.le
  have h₀ : -1 ≤ -(1/(2*n)) := by field_simp; linarith
  have ha : ((2*n-1)/n)*(1+ -(1/(2*n))) ≤ base n := by
    unfold base
    field_simp
    linarith
  have hh := one_add_mul_le_pow (show -2 ≤ -(1/(2*n)) by linarith) p
  have hm := pow_le_pow_left₀ (mul_nonneg ht (show 0 ≤ 1+ -(1/(2*n)) by linarith)) ha p
  rw [mul_pow] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  exact le_trans (le_of_eq (by ring)) hh


lemma Dfac (k p : ℕ) (hk : p ≤ k) :
    let n := (k:ℝ)+1
    (ratio k ^ (p+1) + ratio k ^ p * errTerm n (p+1)/n) * D k (p+1) ≤
      D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 1 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hp : 0 < n := by linarith
  have hr : ratio k = (2*n-1)/n := by unfold ratio n; ring
  have he : (p:ℝ)+1 ≤ n := by
    unfold n
    exact add_le_add_left (by exact_mod_cast hk) _
  have hc : 0 ≤ 2+(p:ℝ)*(n-(p+1))/(n+1)^2 :=
    add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr he)) (sq_nonneg _))
  refine le_trans ?_ (Dlower k p)
  apply mul_le_mul_of_nonneg_right _ (Dpos _ _).le
  rw [pow_succ, show ratio k ^ p * errTerm n (p+1)/n =
    ratio k ^ p * (errTerm n (p+1)/n) by ring, ← mul_add]
  have hbase : ratio k ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
    rw [hr]; exact base_lower n hn p
  have hm := mul_le_mul_of_nonneg_right hbase hc
  rw [mul_assoc] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ratio_pos _).le _)
  rw [hr]
  exact alg n p hp (by positivity)

lemma Nfac (k l : ℕ) (hl : 4 ≤ l) :
    total k l + weight k l (k+1) ≤
      (ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l := by
  have hp : (1/2:ℝ)^l ≤ 1/16 := by
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl).trans
      (by norm_num)
  have hw : 0 ≤ spread k l := by
    exact sum_nonneg (fun i hi =>
      mul_nonneg (gap_nonneg (show i ≤ k by simpa using hi)) (weight_nonneg _ _ _))
  have hb : (15/16:ℝ)*spread k l ≤ total k l := le_trans
    (mul_le_mul_of_nonneg_right (by linarith : (15/16:ℝ) ≤ 1-(1/2:ℝ)^l) hw)
    (spread_le k l (by omega))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 5*((k:ℝ)+1))
  rw [show 5*((k:ℝ)+1)*((ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l) =
      5*((k:ℝ)+1)*ratio k ^ l*total k l + 8*l*total k l by field_simp]
  linarith only [loss_sum k l (by omega),mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg (α:=ℝ) l)]

def Outer (k l : ℕ) : Prop :=
  (l=4 ∧ 127 ≤ k) ∨ (l=6 ∧ 79 ≤ k) ∨ (8 ≤ l ∧ 3*l^2 ≤ k+1)

lemma power_bound {t : ℝ} (ht : 15/8 ≤ t) {p : ℕ} (hp : 7 ≤ p) :
    4*((p:ℝ)+1) ≤ t^p := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hb := pow_le_pow_left₀ (by norm_num) ht 7
    norm_num at hb ⊢
    exact le_trans (by norm_num) hb
  | succ p hp ih =>
    have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
    rw [pow_succ, Nat.cast_succ]
    have ht' : 0 ≤ t := by linarith
    exact le_trans (by linarith)
      (mul_le_mul ih ht (by norm_num : (0:ℝ) ≤ 15/8) (pow_nonneg ht' _))

lemma outer_coeff {k p : ℕ} (h : Outer k (p+1)) :
    8*((p:ℝ)+1)/5 < ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) := by
  have hr := ratio_pos k
  rcases h with ⟨he,h⟩ | ⟨he,h⟩ | ⟨hp,h⟩
  · have hp : p = 3 := by omega
    subst p
    have hh : (127:ℝ) ≤ k := by exact_mod_cast h
    have ha : (255:ℝ)/128 ≤ ratio k := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : (211:ℝ)/256 ≤ errTerm ((k:ℝ)+1) ((↑(3:ℕ):ℝ)+1) := by
      unfold errTerm
      norm_num
      field_simp
      linarith
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 3)
      hb (by norm_num) (by positivity))
  · have hp : p = 5 := by omega
    subst p
    have hh : (79:ℝ) ≤ k := by exact_mod_cast h
    have ha : (159:ℝ)/80 ≤ ratio k := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : (11:ℝ)/32 ≤ errTerm ((k:ℝ)+1) ((↑(5:ℕ):ℝ)+1) := by
      unfold errTerm
      norm_num
      field_simp
      linarith
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 5)
      hb (by norm_num) (by positivity))
  · have hp' : (7:ℝ) ≤ p := by exact_mod_cast (show 7 ≤ p by omega)
    have hh : (3:ℝ)*((p:ℝ)+1)^2 ≤ (k:ℝ)+1 := by exact_mod_cast h
    have ha : (15:ℝ)/8 ≤ ratio k := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb : (1:ℝ)/2 ≤ errTerm ((k:ℝ)+1) ((p:ℝ)+1) := by
      unfold errTerm
      field_simp
      linarith
    have h₁ := power_bound ha (show 7≤p by omega)
    exact lt_of_lt_of_le (by linarith) (mul_le_mul h₁ hb (by norm_num) (by positivity))

def Descent (k l : ℕ) : Prop :=
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l)

/-- Running Pascal coefficient and prefix. The finite certificate follows
the fast-sum idea of josephabickel in PR #332275 for arbitrary powers. -/
def fast (m l : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | i+1 => let p := fast m l i
           let c := p.1 * (m-i) / (i+1)
           (c,p.2+c^l)

lemma fast_spec (m l k : ℕ) :
    (fast m l k).1 = m.choose k ∧
    (fast m l k).2 = ∑ i ∈ range (k+1), m.choose i ^ l := by
  induction k with
  | zero => simp [fast]
  | succ k ih =>
    simp only [fast,ih.1,ih.2,← Nat.choose_succ_right_eq,
      Nat.mul_div_cancel _ (Nat.succ_pos k)]
    exact ⟨True.intro, (sum_range_succ _ _).symm⟩

def checkRow (k l : ℕ) :=
  (fast (3*k+1) l (k+1)).2 * (fast k l k).2 <
  (fast (3*k+1) l k).2 * (fast (k+1) l (k+1)).2

lemma checked {k l : ℕ} (h : checkRow k l) : Descent k l := by
  unfold checkRow at h
  rw [(fast_spec _ _ _).2,(fast_spec _ _ _).2,
      (fast_spec _ _ _).2,(fast_spec _ _ _).2] at h
  exact h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma check4 (i : Fin 56) : checkRow (16+2*i.val) 4 := by
  revert i
  unfold checkRow
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 600000 in
lemma check6 (i : Fin 8) : checkRow (64+2*i.val) 6 := by
  revert i
  unfold checkRow
  decide +kernel

lemma outer_descent {k l : ℕ} (h : Outer k l) : Descent k l := by
  have hl : 4 ≤ l := by unfold Outer at h; omega
  have hkl : l ≤ k+1 := by
    rcases h with h₁|h₂|h₃
    · omega
    · omega
    · nlinarith [h₃.2]
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, l=p+1 := ⟨l-1,by omega⟩
  have hu := Nfac k (p+1) hl
  have hv := Dfac k p (by omega)
  have hx : 8*(↑(p+1):ℝ)/(5*((k:ℝ)+1)) <
      ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) / ((k:ℝ)+1) := by
    rw [div_mul_eq_div_div, Nat.cast_succ]
    exact div_lt_div_of_pos_right (outer_coeff h) (by positivity)
  have hn := mul_lt_mul_of_pos_right
    (show ratio k ^ (p+1)+_ < ratio k ^ (p+1)+_ from add_lt_add_right hx _)
    (total_pos k (p+1))
  have he := mul_lt_mul_of_pos_right (lt_of_le_of_lt hu hn) (Dpos k (p+1))
  have ht : (total k (p+1) + weight k (p+1) (k+1))*D k (p+1) <
      total k (p+1)*D (k+1) (p+1) := by
    linarith only [he, mul_le_mul_of_nonneg_left hv (total_pos k (p+1)).le]
  unfold total weight D C at ht
  unfold Descent
  rw [sum_range_succ (fun i => (3*k+1).choose i ^ (p+1)) (k+1)]
  exact_mod_cast ht

lemma grow (l : ℕ) (hl : 8 ≤ l) : 3*l^2 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2:ℕ) l]
    nlinarith

theorem even_outer (l k : ℕ) (hl : 4 ≤ l) (he : Even l) (hk : Even k)
    (hw : 2^l ≤ k+1) :
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l) := by
  change Descent k l
  obtain ⟨j,hj⟩ := he
  obtain ⟨i,hi⟩ := hk
  rcases (show l=4 ∨ l=6 ∨ 8≤l by omega) with rfl | rfl | h
  · by_cases hs : 127 ≤ k
    · exact outer_descent (Or.inl ⟨rfl,hs⟩)
    norm_num at hw
    let a : Fin 56 := ⟨i-8,by omega⟩
    rw [show k=16+2*a.val by unfold a; simp; omega]
    exact checked (check4 a)
  · by_cases hs : 79 ≤ k
    · exact outer_descent (Or.inr (Or.inl ⟨rfl,hs⟩))
    norm_num at hw
    let a : Fin 8 := ⟨i-32,by omega⟩
    rw [show k=64+2*a.val by unfold a; simp; omega]
    exact checked (check6 a)
  · exact outer_descent (Or.inr (Or.inr ⟨h,(grow _ h).trans hw⟩))

end
end GPOuter

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1.H2 := by
  intro l k hl hk2 hk he
  by_cases hw : k+1 < 2^l
  · exact BinaryPeak.noInner hl hk2 hk he hw
  · exact (GPOuter.even_outer l k hl he hk (by omega)).ne.symm
