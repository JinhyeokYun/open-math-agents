import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
A linear single-edge threshold for Brendan McKay's fourth-moment problem.
Source https://mathoverflow.net/questions/506044
The sparse-regime argument of @Falcury in PR 300916 gives context for
the single-edge optimizer. Here the proof uses a different construction.

The Gram indices are pairs of edges. Restrict each pair to every subset
of its support and group by a local type with occasionally a marked vertex
or a marked edge. Eight small positive semidefinite matrices control these
groups. The outer sum over subsets remains positive semidefinite. Summing
over the three pairings of four edges evaluates the resulting quartic
exactly. Relabeling and permutations reduce this identity to 23 cases.
The two delicate matrix inequalities use weighted diagonal dominance and
a factored determinant. Every coefficient is checked over the reals.
-/
open Finset

noncomputable section
namespace MOnine

structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def prob (p : Params) (r : ℕ) : ℝ :=
  match r with
  | 2 => 1
  | 3 => p.a
  | 4 => p.b
  | 5 => p.c
  | 6 => p.d
  | 7 => p.e
  | 8 => p.f
  | _ => 0

def law (n k : ℕ) : Params :=
  let a := ((k : ℝ)-2)/((n : ℝ)-2)
  let b := a*((k : ℝ)-3)/((n : ℝ)-3)
  let c := b*((k : ℝ)-4)/((n : ℝ)-4)
  let d := c*((k : ℝ)-5)/((n : ℝ)-5)
  let e := d*((k : ℝ)-6)/((n : ℝ)-6)
  let f := e*((k : ℝ)-7)/((n : ℝ)-7)
  ⟨a,b,c,d,e,f⟩

def obj {ι : Type} [DecidableEq ι] (p : Params)
    (s : Finset (Finset ι)) (w : Finset ι → ℝ) : ℝ :=
  (∑ A ∈ s, ∑ B ∈ s, prob p (A ∪ B).card * w A * w B)^2 -
    ∑ A ∈ s, ∑ B ∈ s, ∑ C ∈ s, ∑ D ∈ s,
      prob p (A ∪ B ∪ C ∪ D).card * w A * w B * w C * w D

end MOnine
end

open Finset
noncomputable section
namespace MOnine

abbrev Block (n : ℕ) := Fin n → Fin n → ℝ

def Positive {n : ℕ} (M : Block n) : Prop :=
  ∀ z : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, M i j * z i * z j

def b0 (p : Params) : Block 2 :=
  let a := p.a
  let b := p.b
  let f := p.f
  ![![12*(a*a-b),0], ![0,12*(b*b-f)]]

def b1 (p : Params) : Block 3 :=
  let a := p.a
  let b := p.b
  let c := p.c
  let d := p.d
  let e := p.e
  let f := p.f
  ![![12*(b-c),6*(b-c),12*(a*b-d)],
    ![6*(b-c),6*(b-c),6*(a*b-d)],
    ![12*(a*b-d),6*(a*b-d),6*(a*b-3*e+2*f)]]

def b2 (p : Params) : Block 4 :=
  let a := p.a
  let b := p.b
  let c := p.c
  let d := p.d
  let e := p.e
  let f := p.f
  let h := b-2*a*b-3*d+6*e-2*f
  let q := -4*d+6*e-2*f
  let z := b-3*c+3*d-a*b
  let w := b-5*c+6*d-2*a*b
  ![![3*(a-6*b+5*c),0,6*z,3*w],
    ![0,6*(b-c),-12*(c-d),0],
    ![6*z,-12*(c-d),6*h,6*q],
    ![3*w,0,6*q,6*h]]

def a2 (p : Params) : ℝ := 3*(p.a-2*p.b+p.c)

def b3 (p : Params) : Block 2 :=
  let a := p.a
  let b := p.b
  let c := p.c
  let d := p.d
  let e := p.e
  let f := p.f
  let z := 4*(a-8*b+11*c-4*d)
  ![![2*(1-9*a+7*b+c),z],
    ![z,2*(a*b+a-3*b-13*c+35*d-27*e+6*f)]]

def a3 (p : Params) : Block 2 :=
  let a := p.a
  let b := p.b
  let c := p.c
  let d := p.d
  let z := -(2*a+5*b-11*c+4*d)
  ![![2*(1-3*a+4*b-2*c),z],
    ![z,2*(4*a*b+a-3*b+2*c-4*d)]]

def b4 (p : Params) : ℝ :=
  2*(1+4*p.a*p.b-4*p.a-17*p.b+64*p.c-78*p.d+36*p.e-6*p.f)

def a4 (p : Params) : ℝ := 2*(1-8*p.a*p.b-4*p.a+13*p.b-14*p.c+12*p.d)

structure Valid (p : Params) : Prop where
  h0 : Positive (b0 p)
  h1 : Positive (b1 p)
  h2 : Positive (b2 p)
  t2 : 0 ≤ a2 p
  h3 : Positive (b3 p)
  t3 : Positive (a3 p)
  h4 : 0 ≤ b4 p
  t4 : 0 ≤ a4 p

end MOnine
end

open Finset

noncomputable section
namespace MOnine

variable {ι : Type} [DecidableEq ι]

def t0 (A B : Finset ι) : Fin 2 :=
  if (A ∩ B).card = 0 then 1 else 0

def t1 (A B R : Finset ι) : Fin 3 :=
  if (A ∩ B).card = 0 then 2 else if R ⊆ A ∧ R ⊆ B then 0 else 1

def t2 (A B R : Finset ι) : Fin 4 :=
  if (A ∩ B).card = 0 then (if A ⊆ R ∨ B ⊆ R then 2 else 3)
  else if A ⊆ R ∨ B ⊆ R then 0 else 1

def v2 (A B R : Finset ι) (i : ι) : ℝ :=
  if t2 A B R = 0 then (if i ∈ A ∧ i ∈ B then 1 else -1) else 0

def v3 (A B R : Finset ι) (i : ι) : ℝ :=
  if (A ∩ B).card = 0 then
    (if (i ∈ A ∧ ¬ A ⊆ R) ∨ (i ∈ B ∧ ¬ B ⊆ R) then 2 else -1)
  else if i ∈ A ∧ i ∈ B then 2 else -1

def v4 (A B : Finset ι) (i j : ι) : ℝ :=
  if i = j then 0 else if (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) then 2 else -1

def atSet (p : Params) (A B C D R : Finset ι) : ℝ :=
  match R.card with
  | 0 => b0 p (t0 A B) (t0 C D)
  | 1 => b1 p (t1 A B R) (t1 C D R)
  | 2 => b2 p (t2 A B R) (t2 C D R) +
      (a2 p / 2) * (∑ i ∈ R, v2 A B R i * v2 C D R i)
  | 3 => b3 p (t0 A B) (t0 C D) +
      (a3 p (t0 A B) (t0 C D) / 3) * (∑ i ∈ R, v3 A B R i * v3 C D R i)
  | 4 => b4 p + (a4 p / 12) * (∑ i ∈ R, ∑ j ∈ R, v4 A B i j * v4 C D i j)
  | _ => 0

def gram (p : Params) (A B C D : Finset ι) : ℝ :=
  if (A ∩ B).card = 2 ∨ (C ∩ D).card = 2 then 0 else
    ∑ R ∈ ((A ∪ B) ∩ (C ∪ D)).powerset, atSet p A B C D R

def relation (p : Params) (A B C D : Finset ι) : Prop :=
  gram p A B C D + gram p A C B D + gram p A D B C =
    12 * (prob p (A ∪ B).card * prob p (C ∪ D).card +
      prob p (A ∪ C).card * prob p (B ∪ D).card +
      prob p (A ∪ D).card * prob p (B ∪ C).card -
      3 * prob p (A ∪ B ∪ C ∪ D).card)

end MOnine
end

open Finset

noncomputable section
namespace MOnine

variable {ι : Type} [DecidableEq ι]

lemma b0_symm (p : Params) (i j : Fin 2) : b0 p i j = b0 p j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma b1_symm (p : Params) (i j : Fin 3) : b1 p i j = b1 p j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma b2_symm (p : Params) (i j : Fin 4) : b2 p i j = b2 p j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma b3_symm (p : Params) (i j : Fin 2) : b3 p i j = b3 p j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma a3_symm (p : Params) (i j : Fin 2) : a3 p i j = a3 p j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma gram_ab (p : Params) (A B C D : Finset ι) :
    gram p B A C D = gram p A B C D := by
  unfold gram
  rw [inter_comm B A, union_comm B A]
  have et : t0 B A = t0 A B := by simp [t0, inter_comm B A]
  have e1 (R : Finset ι) : t1 B A R = t1 A B R := by
    unfold t1; rw [inter_comm B A]; split_ifs <;> grind
  have e2 (R : Finset ι) : t2 B A R = t2 A B R := by
    unfold t2; rw [inter_comm B A]; split_ifs <;> grind
  have f2 (R : Finset ι) (i : ι) : v2 B A R i = v2 A B R i := by
    unfold v2; rw [e2]; split_ifs <;> grind
  have f3 (R : Finset ι) (i : ι) : v3 B A R i = v3 A B R i := by
    unfold v3; rw [inter_comm B A]; split_ifs <;> grind
  have f4 (i j : ι) : v4 B A i j = v4 A B i j := by
    unfold v4; split_ifs <;> grind
  simp only [atSet, et, e1, e2, f2, f3, f4]

lemma gram_flip (p : Params) (A B C D : Finset ι) :
    gram p C D A B = gram p A B C D := by
  unfold gram
  rw [inter_comm (C ∪ D) (A ∪ B)]
  split_ifs with h h' h' <;> try grind
  apply sum_congr rfl
  intro R _
  unfold atSet
  split
  · apply b0_symm
  · apply b1_symm
  · simp only [b2_symm p (t2 C D R) (t2 A B R), mul_comm]
  · simp only [b3_symm p (t0 C D) (t0 A B), a3_symm p (t0 C D) (t0 A B), mul_comm]
  · simp only [mul_comm]
  · rfl

lemma gram_cd (p : Params) (A B C D : Finset ι) :
    gram p A B D C = gram p A B C D := by
  rw [gram_flip p D C A B, gram_ab p C D A B, gram_flip p A B C D]

lemma rel_ab (p : Params) (A B C D : Finset ι) (h : relation p A B C D) :
    relation p B A C D := by
  unfold relation at *
  rw [gram_ab, gram_flip p A D B C, gram_flip p A C B D, union_comm B A]
  simpa only [mul_comm, add_assoc, add_left_comm, add_comm] using h

lemma rel_bc (p : Params) (A B C D : Finset ι) (h : relation p A B C D) :
    relation p A C B D := by
  unfold relation at *
  rw [gram_cd p A D B C, union_comm C B]
  simpa only [union_assoc, union_left_comm, union_comm, add_comm, add_assoc,
    add_left_comm] using h

lemma rel_cd (p : Params) (A B C D : Finset ι) (h : relation p A B C D) :
    relation p A B D C := by
  unfold relation at *
  rw [gram_cd p A B C D]
  simpa only [union_assoc, union_left_comm, union_comm, add_comm, add_assoc,
    add_left_comm] using h

end MOnine
end

open Finset
noncomputable section
namespace MOnine

variable {X Y : Type}

lemma sum_swap2 (s : Finset X) (t : Finset Y) (g : X → X → Y → Y → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ i ∈ t, ∑ j ∈ t, g a b i j) =
       ∑ i ∈ t, ∑ j ∈ t, ∑ a ∈ s, ∑ b ∈ s, g a b i j := by
  simpa only [sum_product] using (Finset.sum_comm (s:=s ×ˢ s) (t:=t ×ˢ t)
    (f:=fun x y => g x.1 x.2 y.1 y.2))

def PSD (K : X → X → ℝ) : Prop :=
  ∀ (s : Finset X) (w : X → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, K x y * w x * w y

lemma PSD.plus {K L : X → X → ℝ} (hk : PSD K) (hl : PSD L) :
    PSD fun x y => K x y + L x y := by
  intro s w
  simp only [add_mul, sum_add_distrib]
  exact add_nonneg (hk s w) (hl s w)

lemma PSD.scale {K : X → X → ℝ} (hk : PSD K) {c : ℝ} (hc : 0 ≤ c) :
    PSD fun x y => c * K x y := by
  intro s w
  simpa only [mul_sum, mul_assoc] using mul_nonneg hc (hk s w)

lemma PSD.modulate {K : X → X → ℝ} (hk : PSD K) (f : X → ℝ) :
    PSD fun x y => K x y * (f x * f y) := by
  intro s w
  have h := hk s (fun x => f x * w x)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

lemma PSD.const {c : ℝ} (hc : 0 ≤ c) : PSD (fun (_ _ : X) => c) := by
  intro s w
  rw [sum_comm]
  simpa only [sq, mul_sum, sum_mul, mul_assoc] using
    mul_nonneg hc (sq_nonneg (∑ x ∈ s, w x))

lemma PSD.rank (f : X → ℝ) : PSD fun x y => f x * f y := by
  simpa only [one_mul] using (PSD.const (X:=X) (le_rfl.trans zero_le_one)).modulate f

lemma PSD.total (s : Finset Y) (g : Y → X → X → ℝ) (hg : ∀ i ∈ s, PSD (g i)) :
    PSD fun x y => ∑ i ∈ s, g i x y := by
  intro t w
  simp only [sum_mul]
  simpa only [sum_product] using (show 0 ≤ ∑ p ∈ t ×ˢ t, ∑ i ∈ s,
      g i p.1 p.2 * w p.1 * w p.2 from by
    rw [sum_comm]
    apply sum_nonneg
    intro i hi
    simpa only [sum_product] using hg i hi t w)

lemma PSD.block {m : ℕ} {B : Block m} (h : Positive B) (t : X → Fin m) :
    PSD fun x y => B (t x) (t y) := by
  intro s w
  have z := h (fun i => ∑ x ∈ s, if t x = i then w x else 0)
  simp only [mul_sum, sum_mul] at z
  rw [sum_swap2 univ s, sum_comm] at z
  simpa only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    using z

lemma PSD.weightSum {K : X → X → ℝ} (h : PSD K) {c : ℝ} (hc : 0 ≤ c)
    (s : Finset Y) (f : Y → X → ℝ) :
    PSD fun x y => K x y / c * ∑ i ∈ s, f i x * f i y := by
  have H := PSD.total s (fun i x y => K x y * (f i x * f i y))
    (fun i _ => h.modulate (f i))
  simpa only [div_eq_mul_inv, mul_sum, mul_assoc, mul_left_comm, mul_comm] using
    H.scale (inv_nonneg.mpr hc)

lemma PSD.gate {K : X → X → ℝ} (h : PSD K) (f : X → Prop) [DecidablePred f] :
    PSD fun x y => if f x ∧ f y then K x y else 0 := by
  intro s w
  have H := h.modulate (fun x => if f x then 1 else 0) s w
  apply le_trans H
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  by_cases hx : f x <;> by_cases hy : f y <;> simp [hx,hy]

end MOnine
end

open Finset
noncomputable section
namespace MOnine
variable {ι : Type} [DecidableEq ι]

abbrev Pair (ι : Type) := Finset ι × Finset ι

set_option maxHeartbeats 800000 in
lemma goodAt {p : Params} (hp : Valid p) (R : Finset ι) :
    PSD fun (x y : Pair ι) => atSet p x.1 x.2 y.1 y.2 R := by
  unfold atSet
  generalize R.card = j
  rcases j with _|_|_|_|_|j
  · exact PSD.block hp.h0 (fun x : Pair ι => t0 x.1 x.2)
  · exact PSD.block hp.h1 (fun x : Pair ι => t1 x.1 x.2 R)
  · apply PSD.plus (PSD.block hp.h2 (fun x : Pair ι => t2 x.1 x.2 R))
    exact (PSD.total R (fun i (x y : Pair ι) => v2 x.1 x.2 R i * v2 y.1 y.2 R i)
      (fun i _ => PSD.rank (fun x : Pair ι => v2 x.1 x.2 R i))).scale (div_nonneg hp.t2 (by norm_num : (0:ℝ) ≤ 2))
  · apply PSD.plus (PSD.block hp.h3 (fun x : Pair ι => t0 x.1 x.2))
    exact (PSD.block hp.t3 (fun x : Pair ι => t0 x.1 x.2)).weightSum
      (by norm_num : (0:ℝ) ≤ 3) R (fun i x => v3 x.1 x.2 R i)
  · apply PSD.plus (PSD.const (X:=Pair ι) hp.h4)
    exact (PSD.total R (fun i (x y : Pair ι) => ∑ j ∈ R, v4 x.1 x.2 i j * v4 y.1 y.2 i j)
      (fun i _ => PSD.total R (fun j (x y : Pair ι) => v4 x.1 x.2 i j * v4 y.1 y.2 i j)
        (fun j _ => PSD.rank (fun x : Pair ι => v4 x.1 x.2 i j)))).scale (div_nonneg hp.t4 (by norm_num : (0:ℝ) ≤ 12))
  · exact PSD.const le_rfl

def covered (R : Finset ι) (x : Pair ι) : Prop :=
  (x.1 ∩ x.2).card ≠ 2 ∧ R ⊆ x.1 ∪ x.2

instance coveredDec (R : Finset ι) : DecidablePred (covered R) :=
  fun x => by unfold covered; infer_instance

lemma gram_positive {p : Params} (hp : Valid p) :
    PSD fun (x y : Pair ι) => gram p x.1 x.2 y.1 y.2 := by
  intro s w
  let T := s.biUnion fun x => (x.1 ∪ x.2).powerset
  have H := PSD.total T (fun (R : Finset ι) (x y : Pair ι) =>
      if covered R x ∧ covered R y then atSet p x.1 x.2 y.1 y.2 R else 0)
    (fun R _ => (goodAt hp R).gate (covered R)) s w
  apply le_trans H
  refine le_of_eq (sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_)
  congr 2
  unfold gram
  dsimp only
  split
  next he =>
    apply sum_eq_zero
    intro R _
    rcases he with h|h <;> simp [covered,h]
  next he =>
    rw [← sum_filter]
    have h : (T.filter fun R => covered R x ∧ covered R y) =
        ((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)).powerset := by
      ext R
      rw [mem_filter, mem_powerset, subset_inter_iff]
      constructor
      · exact fun h => ⟨h.2.1.2,h.2.2.2⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨mem_biUnion.mpr ⟨x,hx,mem_powerset.mpr h₁⟩,
          ⟨fun h => he (Or.inl h),h₁⟩,⟨fun h => he (Or.inr h),h₂⟩⟩
    rw [h]

end MOnine
end

/-! An exhaustive classification of multisets of four two-element sets.
The only equivalences used are relabeling, permuting the four sets, and
reversing the order in which a two-element set is written. -/

namespace MOnine
open Finset
variable {ι : Type} [DecidableEq ι]

lemma addEdge2 (x0 x1 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → F {x1,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1
    exact fresh v w g0 e0 g1 e1 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    exact p0 z b0 b1
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    exact p1 z b0 b1
  exact one y a0 a1 z hyz

lemma addEdge3 (x0 x1 x2 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p12 : F {x1,x2})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x2,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2
    exact fresh v w g0 e0 g1 e1 g2 e2 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    exact p0 z b0 b1 b2
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    exact p1 z b0 b1 b2
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    exact p2 z b0 b1 b2
  exact one y a0 a1 a2 z hyz

lemma addEdge4 (x0 x1 x2 x3 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p23 : F {x2,x3})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x3,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    exact p0 z b0 b1 b2 b3
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    exact p1 z b0 b1 b2 b3
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    exact p2 z b0 b1 b2 b3
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    exact p3 z b0 b1 b2 b3
  exact one y a0 a1 a2 a3 z hyz

lemma addEdge5 (x0 x1 x2 x3 x4 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p04 : F {x0,x4})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p14 : F {x1,x4})
    (p23 : F {x2,x3})
    (p24 : F {x2,x4})
    (p34 : F {x3,x4})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x3,y})
    (p4 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x4,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (g4 : x4 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4
    by_cases e4 : x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    by_cases b4 : x4 = z
    · rw [← b4]; exact p04
    exact p0 z b0 b1 b2 b3 b4
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    by_cases b4 : x4 = z
    · rw [← b4]; exact p14
    exact p1 z b0 b1 b2 b3 b4
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    by_cases b4 : x4 = z
    · rw [← b4]; exact p24
    exact p2 z b0 b1 b2 b3 b4
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    by_cases b4 : x4 = z
    · rw [← b4]; exact p34
    exact p3 z b0 b1 b2 b3 b4
  by_cases a4 : x4 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4 := hyz
    exact p4 z b0 b1 b2 b3 b4
  exact one y a0 a1 a2 a3 a4 z hyz

lemma addEdge6 (x0 x1 x2 x3 x4 x5 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p04 : F {x0,x4})
    (p05 : F {x0,x5})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p14 : F {x1,x4})
    (p15 : F {x1,x5})
    (p23 : F {x2,x3})
    (p24 : F {x2,x4})
    (p25 : F {x2,x5})
    (p34 : F {x3,x4})
    (p35 : F {x3,x5})
    (p45 : F {x4,x5})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x3,y})
    (p4 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x4,y})
    (p5 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x5,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → x5 ≠ y → x5 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (g4 : x4 ≠ v) (g5 : x5 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4 g5
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4 g5
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4 g5
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4 g5
    by_cases e4 : x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4 g5
    by_cases e5 : x5 = w
    · rw [← e5,pair_comm]
      exact p5 v g0 g1 g2 g3 g4 g5
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 g5 e5 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    by_cases b4 : x4 = z
    · rw [← b4]; exact p04
    by_cases b5 : x5 = z
    · rw [← b5]; exact p05
    exact p0 z b0 b1 b2 b3 b4 b5
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    by_cases b4 : x4 = z
    · rw [← b4]; exact p14
    by_cases b5 : x5 = z
    · rw [← b5]; exact p15
    exact p1 z b0 b1 b2 b3 b4 b5
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    by_cases b4 : x4 = z
    · rw [← b4]; exact p24
    by_cases b5 : x5 = z
    · rw [← b5]; exact p25
    exact p2 z b0 b1 b2 b3 b4 b5
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    by_cases b4 : x4 = z
    · rw [← b4]; exact p34
    by_cases b5 : x5 = z
    · rw [← b5]; exact p35
    exact p3 z b0 b1 b2 b3 b4 b5
  by_cases a4 : x4 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4 := hyz
    by_cases b5 : x5 = z
    · rw [← b5]; exact p45
    exact p4 z b0 b1 b2 b3 b4 b5
  by_cases a5 : x5 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p05
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p15
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p25
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p35
    by_cases b4 : x4 = z
    · rw [← b4,pair_comm]; exact p45
    have b5 := hyz
    exact p5 z b0 b1 b2 b3 b4 b5
  exact one y a0 a1 a2 a3 a4 a5 z hyz

set_option maxHeartbeats 2000000 in
theorem classify (P : Finset ι → Finset ι → Finset ι → Finset ι → Prop)
    (ab : ∀ A B C D, P A B C D → P B A C D)
    (bc : ∀ A B C D, P A B C D → P A C B D)
    (cd : ∀ A B C D, P A B C D → P A B D C)
    (case1 : ∀ (x0 x1 : ι), x0 ≠ x1 → P {x0,x1} {x0,x1} {x0,x1} {x0,x1})
    (case2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x1} {x0,x2})
    (case3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x1} {x2,x3})
    (case4 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x0,x2})
    (case5 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x0,x3})
    (case6 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x1,x2})
    (case7 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x1,x3})
    (case8 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x2,x3})
    (case9 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x0,x2} {x3,x4})
    (case10 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x2,x3} {x2,x3})
    (case11 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x2,x3} {x2,x4})
    (case12 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x1} {x2,x3} {x4,x5})
    (case13 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x0,x4})
    (case14 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x0,x3} {x1,x2})
    (case15 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x1,x4})
    (case16 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x0,x3} {x4,x5})
    (case17 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x2} {x3,x4})
    (case18 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x1,x3} {x2,x3})
    (case19 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x3} {x2,x4})
    (case20 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x1,x3} {x4,x5})
    (case21 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x3,x4} {x3,x5})
    (case22 : ∀ (x0 x1 x2 x3 x4 x5 x6 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x4 ≠ x5 → x4 ≠ x6 → x5 ≠ x6 → P {x0,x1} {x0,x2} {x3,x4} {x5,x6})
    (case23 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x0 ≠ x7 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x1 ≠ x7 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x7 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x3 ≠ x7 → x4 ≠ x5 → x4 ≠ x6 → x4 ≠ x7 → x5 ≠ x6 → x5 ≠ x7 → x6 ≠ x7 → P {x0,x1} {x2,x3} {x4,x5} {x6,x7})
    (A B C D : Finset ι) (ha : A.card = 2) (hb : B.card = 2)
    (hc : C.card = 2) (hd : D.card = 2) : P A B C D := by
  have flip0 (i j : ι) (B C D : Finset ι) : P {i,j} B C D → P {j,i} B C D := by
    rw [pair_comm i j]; exact id
  have flip1 (i j : ι) (A C D : Finset ι) : P A {i,j} C D → P A {j,i} C D := by
    rw [pair_comm i j]; exact id
  have flip2 (i j : ι) (A B D : Finset ι) : P A B {i,j} D → P A B {j,i} D := by
    rw [pair_comm i j]; exact id
  have flip3 (i j : ι) (A B C : Finset ι) : P A B C {i,j} → P A B C {j,i} := by
    rw [pair_comm i j]; exact id
  have s3_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x1} D := by
    intro x0 x1 h01 D hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} {x0,x1} E) ?_ ?_ ?_ ?_ D hd
    · exact case1 x0 x1 h01
    · intro x2 h02 h12
      exact case2 x0 x1 x2 h01 h02 h12
    · intro x2 h02 h12
      exact flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case2 x1 x0 x2 (Ne.symm h01) h12 h02)))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  have s3_2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x2} D := by
    intro x0 x1 x2 h01 h02 h12 D hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x1} {x0,x2} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (case2 x0 x1 x2 h01 h02 h12)
    · exact case4 x0 x1 x2 h01 h02 h12
    · exact case6 x0 x1 x2 h01 h02 h12
    · intro x3 h03 h13 h23
      exact case5 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 h03 h13 h23
      exact case7 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 h03 h13 h23
      exact case8 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact case9 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have s3_3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x2,x3} D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x1} {x2,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · exact cd _ _ _ _ (case8 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · exact cd _ _ _ _ (flip3 _ _ _ _ _ (case8 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23)))
    · exact cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case8 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23)))
    · exact cd _ _ _ _ (flip3 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case8 x1 x0 x3 x2 (Ne.symm h01) h13 h12 h03 h02 (Ne.symm h23)))))
    · exact case10 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (case9 x0 x1 x4 x2 x3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23)
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case9 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23)))
    · intro x4 h04 h14 h24 h34
      exact case11 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact flip2 _ _ _ _ _ (case11 x0 x1 x3 x2 x4 h01 h03 h02 h04 h13 h12 h14 (Ne.symm h23) h34 h24)
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case12 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_4 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x0,x3} D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x2} {x0,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case5 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case5 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13)))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case5 x0 x3 x1 x2 h03 h01 h02 (Ne.symm h13) (Ne.symm h23) h12))))
    · exact case14 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · exact bc _ _ _ _ (case14 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23))
    · exact ab _ _ _ _ (bc _ _ _ _ (case14 x0 x2 x3 x1 h02 h03 h01 h23 (Ne.symm h12) (Ne.symm h13)))
    · intro x4 h04 h14 h24 h34
      exact case13 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact case15 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (case15 x0 x2 x1 x3 x4 h02 h01 h03 h04 (Ne.symm h12) h23 h24 h13 h14 h34)
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (ab _ _ _ _ (case15 x0 x3 x1 x2 x4 h03 h01 h02 h04 (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case16 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_5 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x2} D := by
    intro x0 x1 x2 h01 h02 h12 D hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x2} {x1,x2} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case6 x0 x1 x2 h01 h02 h12))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (case6 x0 x2 x1 h02 h01 (Ne.symm h12)))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip2 _ _ _ _ _ (case6 x1 x2 x0 h12 (Ne.symm h01) (Ne.symm h02)))))))
    · intro x3 h03 h13 h23
      exact cd _ _ _ _ (case14 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · intro x3 h03 h13 h23
      exact bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case14 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23)))
    · intro x3 h03 h13 h23
      exact ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case14 x2 x0 x1 x3 (Ne.symm h02) (Ne.symm h12) h23 h01 h03 h13)))))
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact case17 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have s3_6 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x3} D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x2} {x1,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case7 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case8 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13)))
    · exact cd _ _ _ _ (bc _ _ _ _ (case14 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23)))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case14 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip2 _ _ _ _ _ (case8 x1 x3 x0 x2 h13 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23) h02)))))
    · exact case18 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (case15 x0 x1 x2 x4 x3 h01 h02 h04 h03 h12 h14 h13 h24 h23 (Ne.symm h34))
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case15 x1 x0 x3 x4 x2 (Ne.symm h01) h13 h14 h12 h03 h04 h02 h34 (Ne.symm h23) (Ne.symm h24))))
    · intro x4 h04 h14 h24 h34
      exact case19 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x3 x2 x4 (Ne.symm h01) h13 h12 h14 h03 h02 h04 (Ne.symm h23) h34 h24))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case20 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_7 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x3,x4} D := by
    intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 D hd
    refine addEdge5 x0 x1 x2 x3 x4 (fun E => P {x0,x1} {x0,x2} {x3,x4} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case9 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case9 x0 x2 x1 x3 x4 h02 h01 h03 h04 (Ne.symm h12) h23 h24 h13 h14 h34)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (case15 x0 x3 x1 x2 x4 h03 h01 h02 h04 (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip3 _ _ _ _ _ (case15 x0 x4 x1 x2 x3 h04 h01 h02 h03 (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h12 h13 h23))))
    · exact cd _ _ _ _ (case17 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34)
    · exact cd _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x3 x2 x4 (Ne.symm h01) h13 h12 h14 h03 h02 h04 (Ne.symm h23) h34 h24)))
    · exact cd _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x2 x0 x3 x1 x4 (Ne.symm h02) h23 (Ne.symm h12) h24 h03 h01 h04 (Ne.symm h13) h34 h14))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip0 _ _ _ _ _ (case19 x2 x0 x4 x1 x3 (Ne.symm h02) h24 (Ne.symm h12) h23 h04 h01 h03 (Ne.symm h14) (Ne.symm h34) h13)))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case11 x3 x4 x0 x1 x2 h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) h01 h02 h12))))
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (case16 x0 x1 x2 x5 x3 x4 h01 h02 h05 h03 h04 h12 h15 h13 h14 h25 h23 h24 (Ne.symm h35) (Ne.symm h45) h34)
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (case20 x0 x1 x2 x5 x3 x4 h01 h02 h05 h03 h04 h12 h15 h13 h14 h25 h23 h24 (Ne.symm h35) (Ne.symm h45) h34)
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (ab _ _ _ _ (case20 x0 x2 x1 x5 x3 x4 h02 h01 h05 h03 h04 (Ne.symm h12) h25 h23 h24 h15 h13 h14 (Ne.symm h35) (Ne.symm h45) h34))
    · intro x5 h05 h15 h25 h35 h45
      exact case21 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    · intro x5 h05 h15 h25 h35 h45
      exact flip2 _ _ _ _ _ (case21 x0 x1 x2 x4 x3 x5 h01 h02 h04 h03 h05 h12 h14 h13 h15 h24 h23 h25 (Ne.symm h34) h45 h35)
    · intro x5 x6 h05 h06 h15 h16 h25 h26 h35 h36 h45 h46 h56
      exact case22 x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  have s3_8 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x2,x3} {x4,x5} D := by
    intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 D hd
    refine addEdge6 x0 x1 x2 x3 x4 x5 (fun E => P {x0,x1} {x2,x3} {x4,x5} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case12 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (case20 x0 x2 x1 x3 x4 x5 h02 h01 h03 h04 h05 (Ne.symm h12) h23 h24 h25 h13 h14 h15 h34 h35 h45)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (case20 x0 x3 x1 x2 x4 x5 h03 h01 h02 h04 h05 (Ne.symm h13) (Ne.symm h23) h34 h35 h12 h14 h15 h24 h25 h45))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (case20 x0 x4 x1 x5 x2 x3 h04 h01 h05 h02 h03 (Ne.symm h14) h45 (Ne.symm h24) (Ne.symm h34) h15 h12 h13 (Ne.symm h25) (Ne.symm h35) h23))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (case20 x0 x5 x1 x4 x2 x3 h05 h01 h04 h02 h03 (Ne.symm h15) (Ne.symm h45) (Ne.symm h25) (Ne.symm h35) h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x2 x0 x3 x4 x5 h12 (Ne.symm h01) h13 h14 h15 (Ne.symm h02) h23 h24 h25 h03 h04 h05 h34 h35 h45))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x3 x0 x2 x4 x5 h13 (Ne.symm h01) h12 h14 h15 (Ne.symm h03) (Ne.symm h23) h34 h35 h02 h04 h05 h24 h25 h45)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x4 x0 x5 x2 x3 h14 (Ne.symm h01) h15 h12 h13 (Ne.symm h04) h45 (Ne.symm h24) (Ne.symm h34) h05 h02 h03 (Ne.symm h25) (Ne.symm h35) h23)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x5 x0 x4 x2 x3 h15 (Ne.symm h01) h14 h12 h13 (Ne.symm h05) (Ne.symm h45) (Ne.symm h25) (Ne.symm h35) h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23))))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case12 x2 x3 x0 x1 x4 x5 h23 (Ne.symm h02) (Ne.symm h12) h24 h25 (Ne.symm h03) (Ne.symm h13) h34 h35 h01 h04 h05 h14 h15 h45)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (case20 x2 x4 x3 x5 x0 x1 h24 h23 h25 (Ne.symm h02) (Ne.symm h12) (Ne.symm h34) h45 (Ne.symm h04) (Ne.symm h14) h35 (Ne.symm h03) (Ne.symm h13) (Ne.symm h05) (Ne.symm h15) h01)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip2 _ _ _ _ _ (case20 x2 x5 x3 x4 x0 x1 h25 h23 h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h35) (Ne.symm h45) (Ne.symm h05) (Ne.symm h15) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h04) (Ne.symm h14) h01))))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip1 _ _ _ _ _ (case20 x3 x4 x2 x5 x0 x1 h34 (Ne.symm h23) h35 (Ne.symm h03) (Ne.symm h13) (Ne.symm h24) h45 (Ne.symm h04) (Ne.symm h14) h25 (Ne.symm h02) (Ne.symm h12) (Ne.symm h05) (Ne.symm h15) h01))))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x3 x5 x2 x4 x0 x1 h35 (Ne.symm h23) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h25) (Ne.symm h45) (Ne.symm h05) (Ne.symm h15) h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h04) (Ne.symm h14) h01)))))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case12 x4 x5 x0 x1 x2 x3 h45 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) h01 h02 h03 h12 h13 h23))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (bc _ _ _ _ (case22 x0 x1 x6 x2 x3 x4 x5 h01 h06 h02 h03 h04 h05 h16 h12 h13 h14 h15 (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h23 h24 h25 h34 h35 h45))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x1 x0 x6 x2 x3 x4 x5 (Ne.symm h01) h16 h12 h13 h14 h15 h06 h02 h03 h04 h05 (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h23 h24 h25 h34 h35 h45)))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case22 x2 x3 x6 x0 x1 x4 x5 h23 h26 (Ne.symm h02) (Ne.symm h12) h24 h25 h36 (Ne.symm h03) (Ne.symm h13) h34 h35 (Ne.symm h06) (Ne.symm h16) (Ne.symm h46) (Ne.symm h56) h01 h04 h05 h14 h15 h45)))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x3 x2 x6 x0 x1 x4 x5 (Ne.symm h23) h36 (Ne.symm h03) (Ne.symm h13) h34 h35 h26 (Ne.symm h02) (Ne.symm h12) h24 h25 (Ne.symm h06) (Ne.symm h16) (Ne.symm h46) (Ne.symm h56) h01 h04 h05 h14 h15 h45))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case22 x4 x5 x6 x0 x1 x2 x3 h45 h46 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h56 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) h01 h02 h03 h12 h13 h23))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x5 x4 x6 x0 x1 x2 x3 (Ne.symm h45) h56 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) h46 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) h01 h02 h03 h12 h13 h23)))))
    · intro x6 x7 h06 h07 h16 h17 h26 h27 h36 h37 h46 h47 h56 h57 h67
      exact case23 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have s2_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x1} C D := by
    intro x0 x1 h01 C D hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} E D) ?_ ?_ ?_ ?_ C hc
    · exact s3_1 x0 x1 h01 D hd
    · intro x2 h02 h12
      exact s3_2 x0 x1 x2 h01 h02 h12 D hd
    · intro x2 h02 h12
      exact flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (s3_2 x1 x0 x2 (Ne.symm h01) h12 h02 D hd))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
  have s2_2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x2} C D := by
    intro x0 x1 x2 h01 h02 h12 C D hc hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x2} E D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ C hc
    · exact bc _ _ _ _ (s3_2 x0 x1 x2 h01 h02 h12 D hd)
    · exact ab _ _ _ _ (bc _ _ _ _ (s3_2 x0 x2 x1 h02 h01 (Ne.symm h12) D hd))
    · exact s3_5 x0 x1 x2 h01 h02 h12 D hd
    · intro x3 h03 h13 h23
      exact s3_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    · intro x3 h03 h13 h23
      exact s3_6 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    · intro x3 h03 h13 h23
      exact ab _ _ _ _ (s3_6 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13 D hd)
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact s3_7 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 D hd
  have s2_3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x2,x3} C D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 C D hc hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x2,x3} E D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ C hc
    · exact bc _ _ _ _ (s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd)
    · exact bc _ _ _ _ (ab _ _ _ _ (s3_6 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13 D hd))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (s3_6 x0 x3 x1 x2 h03 h01 h02 (Ne.symm h13) (Ne.symm h23) h12 D hd)))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (s3_6 x1 x2 x0 x3 h12 (Ne.symm h01) h13 (Ne.symm h02) h23 h03 D hd)))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (s3_6 x1 x3 x0 x2 h13 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23) h02 D hd))))
    · exact ab _ _ _ _ (bc _ _ _ _ (s3_3 x2 x3 x0 x1 h23 (Ne.symm h02) (Ne.symm h12) (Ne.symm h03) (Ne.symm h13) h01 D hd))
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (s3_7 x0 x1 x4 x2 x3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23 D hd)
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (flip0 _ _ _ _ _ (s3_7 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23 D hd))
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (bc _ _ _ _ (s3_7 x2 x3 x4 x0 x1 h23 h24 (Ne.symm h02) (Ne.symm h12) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h04) (Ne.symm h14) h01 D hd))
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (s3_7 x3 x2 x4 x0 x1 (Ne.symm h23) h34 (Ne.symm h03) (Ne.symm h13) h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h04) (Ne.symm h14) h01 D hd)))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact s3_8 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 D hd
  have s1_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (B C D : Finset ι), B.card = 2 → C.card = 2 → D.card = 2 → P {x0,x1} B C D := by
    intro x0 x1 h01 B C D hb hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} E C D) ?_ ?_ ?_ ?_ B hb
    · exact s2_1 x0 x1 h01 C D hc hd
    · intro x2 h02 h12
      exact s2_2 x0 x1 x2 h01 h02 h12 C D hc hd
    · intro x2 h02 h12
      exact flip0 _ _ _ _ _ (s2_2 x1 x0 x2 (Ne.symm h01) h12 h02 C D hc hd)
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s2_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 C D hc hd
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ha
  exact s1_1 i j ij B C D hb hc hd

end MOnine

open Finset
noncomputable section
namespace MOnine
variable {ι : Type} [DecidableEq ι]

lemma pSingle (i : ι) (g : Finset ι → ℝ) :
    ∑ s ∈ ({i}:Finset ι).powerset, g s = g ∅ + g {i} := by
  simpa using (sum_powerset_insert (s:=∅) (a:=i) (by simp) g)

@[local simp] lemma b0_0_0 (p : Params) : b0 p 0 0 = 12*(p.a*p.a-p.b) := rfl
@[local simp] lemma b0_0_1 (p : Params) : b0 p 0 1 = 0 := rfl
@[local simp] lemma b0_1_0 (p : Params) : b0 p 1 0 = 0 := rfl
@[local simp] lemma b0_1_1 (p : Params) : b0 p 1 1 = 12*(p.b*p.b-p.f) := rfl
@[local simp] lemma b1_0_0 (p : Params) : b1 p 0 0 = 12*(p.b-p.c) := rfl
@[local simp] lemma b1_0_1 (p : Params) : b1 p 0 1 = 6*(p.b-p.c) := rfl
@[local simp] lemma b1_0_2 (p : Params) : b1 p 0 2 = 12*(p.a*p.b-p.d) := rfl
@[local simp] lemma b1_1_0 (p : Params) : b1 p 1 0 = 6*(p.b-p.c) := rfl
@[local simp] lemma b1_1_1 (p : Params) : b1 p 1 1 = 6*(p.b-p.c) := rfl
@[local simp] lemma b1_1_2 (p : Params) : b1 p 1 2 = 6*(p.a*p.b-p.d) := rfl
@[local simp] lemma b1_2_0 (p : Params) : b1 p 2 0 = 12*(p.a*p.b-p.d) := rfl
@[local simp] lemma b1_2_1 (p : Params) : b1 p 2 1 = 6*(p.a*p.b-p.d) := rfl
@[local simp] lemma b1_2_2 (p : Params) : b1 p 2 2 = 6*(p.a*p.b-3*p.e+2*p.f) := rfl
@[local simp] lemma b2_0_0 (p : Params) : b2 p 0 0 = 3*(p.a-6*p.b+5*p.c) := rfl
@[local simp] lemma b2_0_1 (p : Params) : b2 p 0 1 = 0 := rfl
@[local simp] lemma b2_0_2 (p : Params) : b2 p 0 2 = 6*(p.b-3*p.c+3*p.d-p.a*p.b) := rfl
@[local simp] lemma b2_0_3 (p : Params) : b2 p 0 3 = 3*(p.b-5*p.c+6*p.d-2*p.a*p.b) := rfl
@[local simp] lemma b2_1_0 (p : Params) : b2 p 1 0 = 0 := rfl
@[local simp] lemma b2_1_1 (p : Params) : b2 p 1 1 = 6*(p.b-p.c) := rfl
@[local simp] lemma b2_1_2 (p : Params) : b2 p 1 2 = -12*(p.c-p.d) := rfl
@[local simp] lemma b2_1_3 (p : Params) : b2 p 1 3 = 0 := rfl
@[local simp] lemma b2_2_0 (p : Params) : b2 p 2 0 = 6*(p.b-3*p.c+3*p.d-p.a*p.b) := rfl
@[local simp] lemma b2_2_1 (p : Params) : b2 p 2 1 = -12*(p.c-p.d) := rfl
@[local simp] lemma b2_2_2 (p : Params) : b2 p 2 2 = 6*(p.b-2*p.a*p.b-3*p.d+6*p.e-2*p.f) := rfl
@[local simp] lemma b2_2_3 (p : Params) : b2 p 2 3 = 6*(-4*p.d+6*p.e-2*p.f) := rfl
@[local simp] lemma b2_3_0 (p : Params) : b2 p 3 0 = 3*(p.b-5*p.c+6*p.d-2*p.a*p.b) := rfl
@[local simp] lemma b2_3_1 (p : Params) : b2 p 3 1 = 0 := rfl
@[local simp] lemma b2_3_2 (p : Params) : b2 p 3 2 = 6*(-4*p.d+6*p.e-2*p.f) := rfl
@[local simp] lemma b2_3_3 (p : Params) : b2 p 3 3 = 6*(p.b-2*p.a*p.b-3*p.d+6*p.e-2*p.f) := rfl
@[local simp] lemma b3_0_0 (p : Params) : b3 p 0 0 = 2*(1-9*p.a+7*p.b+p.c) := rfl
@[local simp] lemma b3_0_1 (p : Params) : b3 p 0 1 = 4*(p.a-8*p.b+11*p.c-4*p.d) := rfl
@[local simp] lemma b3_1_0 (p : Params) : b3 p 1 0 = 4*(p.a-8*p.b+11*p.c-4*p.d) := rfl
@[local simp] lemma b3_1_1 (p : Params) : b3 p 1 1 = 2*(p.a*p.b+p.a-3*p.b-13*p.c+35*p.d-27*p.e+6*p.f) := rfl
@[local simp] lemma a3_0_0 (p : Params) : a3 p 0 0 = 2*(1-3*p.a+4*p.b-2*p.c) := rfl
@[local simp] lemma a3_0_1 (p : Params) : a3 p 0 1 = -(2*p.a+5*p.b-11*p.c+4*p.d) := rfl
@[local simp] lemma a3_1_0 (p : Params) : a3 p 1 0 = -(2*p.a+5*p.b-11*p.c+4*p.d) := rfl
@[local simp] lemma a3_1_1 (p : Params) : a3 p 1 1 = 2*(4*p.a*p.b+p.a-3*p.b+2*p.c-4*p.d) := rfl

set_option maxHeartbeats 1600000 in
lemma id1 (p : Params) : ∀ (x0 x1 : ι), x0 ≠ x1 → relation p {x0,x1} {x0,x1} {x0,x1} {x0,x1} := by
  intro x0 x1 h01
  simp [relation, gram, prob,
    card_insert_of_notMem,
    *]
  ring

set_option maxHeartbeats 1600000 in
lemma id2 (p : Params) : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → relation p {x0,x1} {x0,x1} {x0,x1} {x0,x2} := by
  intro x0 x1 x2 h01 h02 h12
  simp [relation, gram, prob,
    insert_union, insert_eq_of_mem,
    card_insert_of_notMem,
    *, h02.symm, h12.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id3 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x1} {x2,x3} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, prob,
    insert_union,
    card_insert_of_notMem,
    *, h02.symm, h03.symm, h12.symm, h13.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id4 (p : Params) : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → relation p {x0,x1} {x0,x1} {x0,x2} {x0,x2} := by
  intro x0 x1 x2 h01 h02 h12
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h12.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id5 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x2} {x0,x3} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id6 (p : Params) : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → relation p {x0,x1} {x0,x1} {x0,x2} {x1,x2} := by
  intro x0 x1 x2 h01 h02 h12
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h12.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id7 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x2} {x1,x3} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id8 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x0,x2} {x2,x3} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id9 (p : Params) : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x1} {x0,x2} {x3,x4} := by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id10 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x1} {x2,x3} {x2,x3} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id11 (p : Params) : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x1} {x2,x3} {x2,x4} := by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id12 (p : Params) : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x1} {x2,x3} {x4,x5} := by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h24.symm, h25.symm, h34.symm, h35.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id13 (p : Params) : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x0,x3} {x0,x4} := by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, pSingle,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id14 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x2} {x0,x3} {x1,x2} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id15 (p : Params) : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x0,x3} {x1,x4} := by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id16 (p : Params) : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x2} {x0,x3} {x4,x5} := by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, pSingle,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id17 (p : Params) : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x1,x2} {x3,x4} := by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id18 (p : Params) : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → relation p {x0,x1} {x0,x2} {x1,x3} {x2,x3} := by
  intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id19 (p : Params) : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → relation p {x0,x1} {x0,x2} {x1,x3} {x2,x4} := by
  intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    sum_insert, insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id20 (p : Params) : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x2} {x1,x3} {x4,x5} := by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id21 (p : Params) : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → relation p {x0,x1} {x0,x2} {x3,x4} {x3,x5} := by
  intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, sum_powerset_insert, pSingle,
    insert_subset_iff, *, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm, h45.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id22 (p : Params) : ∀ (x0 x1 x2 x3 x4 x5 x6 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x4 ≠ x5 → x4 ≠ x6 → x5 ≠ x6 → relation p {x0,x1} {x0,x2} {x3,x4} {x5,x6} := by
  intro x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union, insert_eq_of_mem,
    card_insert_of_notMem, pSingle,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h23.symm, h24.symm, h25.symm, h26.symm, h35.symm, h36.symm, h45.symm, h46.symm]
  ring

set_option maxHeartbeats 1600000 in
lemma id23 (p : Params) : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x0 ≠ x7 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x1 ≠ x7 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x7 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x3 ≠ x7 → x4 ≠ x5 → x4 ≠ x6 → x4 ≠ x7 → x5 ≠ x6 → x5 ≠ x7 → x6 ≠ x7 → relation p {x0,x1} {x2,x3} {x4,x5} {x6,x7} := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  simp [relation, gram, atSet, prob, t0, t1, t2, v2, v3, v4,
    a2, b4, a4, insert_union,
    card_insert_of_notMem,
    insert_subset_iff, *, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h17.symm, h24.symm, h25.symm, h26.symm, h27.symm, h34.symm, h35.symm, h36.symm, h37.symm, h46.symm, h47.symm, h56.symm, h57.symm]
  ring

end MOnine
end

open Finset
noncomputable section
namespace MOnine

variable {ι : Type}

lemma universal [DecidableEq ι] (p : Params) (A B C D : Finset ι)
    (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2) (hd : D.card = 2) :
    relation p A B C D :=
  classify (relation p) (rel_ab p) (rel_bc p) (rel_cd p)
    (id1 p) (id2 p) (id3 p) (id4 p) (id5 p) (id6 p) (id7 p) (id8 p)
    (id9 p) (id10 p) (id11 p) (id12 p) (id13 p) (id14 p) (id15 p) (id16 p)
    (id17 p) (id18 p) (id19 p) (id20 p) (id21 p) (id22 p) (id23 p)
    A B C D ha hb hc hd

abbrev Four (ι : Type) := Finset ι → Finset ι → Finset ι → Finset ι → ℝ

variable (s : Finset (Finset ι)) (w : Finset ι → ℝ)

def contract (F : Four ι) : ℝ :=
  ∑ A ∈ s, ∑ B ∈ s, ∑ C ∈ s, ∑ D ∈ s, F A B C D * w A * w B * w C * w D

lemma contract_bc (F : Four ι) :
    contract s w (fun A B C D => F A C B D) = contract s w F := by
  unfold contract
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring

lemma contract_cd (F : Four ι) :
    contract s w (fun A B C D => F A B D C) = contract s w F := by
  unfold contract
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring

lemma contract_db (F : Four ι) :
    contract s w (fun A B C D => F A D B C) = contract s w F :=
  (contract_cd s w (fun A B C D => F A C B D)).trans (contract_bc s w F)

lemma contract_gram [DecidableEq ι] {p : Params} (hp : Valid p) : 0 ≤ contract s w (gram p) := by
  have H := gram_positive hp (s ×ˢ s) (fun x => w x.1 * w x.2)
  simpa only [sum_product,contract,mul_assoc] using H

def secondPair [DecidableEq ι] (p : Params) (A B C D : Finset ι) : ℝ :=
  prob p (A ∪ B).card * prob p (C ∪ D).card

def fourthProb [DecidableEq ι] (p : Params) (A B C D : Finset ι) : ℝ :=
  prob p (A ∪ B ∪ C ∪ D).card

lemma contract_obj [DecidableEq ι] (p : Params) :
    obj p s w = contract s w (secondPair p) - contract s w (fourthProb p) := by
  unfold obj contract secondPair fourthProb
  congr 1
  rw [sq]
  simp only [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ =>
    sum_congr rfl fun D _ => by ring

lemma contract_plus (F G : Four ι) :
    contract s w (fun A B C D => F A B C D + G A B C D) =
      contract s w F + contract s w G := by
  simp only [contract, add_mul, sum_add_distrib]

lemma contract_minus (F G : Four ι) :
    contract s w (fun A B C D => F A B C D - G A B C D) =
      contract s w F - contract s w G := by
  simp only [contract, sub_mul, sum_sub_distrib]

lemma contract_factor (c : ℝ) (F : Four ι) :
    contract s w (fun A B C D => c * F A B C D) = c * contract s w F := by
  simp only [contract, mul_sum, mul_assoc]

def tri (F : Four ι) (A B C D : Finset ι) : ℝ :=
  F A B C D + F A C B D + F A D B C

lemma contract_tri (F : Four ι) : contract s w (tri F) = 3 * contract s w F := by
  unfold tri
  rw [contract_plus, contract_plus, contract_bc s w F, contract_db s w F]
  ring

lemma valid_obj [DecidableEq ι] (hs : ∀ e ∈ s, e.card = 2) {p : Params} (hp : Valid p) :
    0 ≤ obj p s w := by
  have h : contract s w (tri (gram p)) = contract s w
      (fun A B C D => 12 * (tri (secondPair p) A B C D - 3 * fourthProb p A B C D)) := by
    unfold contract
    refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => sum_congr rfl fun C hc =>
      sum_congr rfl fun D hd => ?_
    have eq := universal p A B C D (hs A ha) (hs B hb) (hs C hc) (hs D hd)
    unfold tri secondPair fourthProb
    unfold relation at eq
    rw [eq]
  rw [contract_tri, contract_factor, contract_minus, contract_tri, contract_factor] at h
  rw [contract_obj]
  linarith only [h, contract_gram s w hp]

end MOnine
end

open Finset
noncomputable section
namespace MOnine

structure Small (p : Params) : Prop where
  ha : 0 ≤ p.a
  ha9 : 9*p.a ≤ 1
  hb : 0 ≤ p.b
  hba : p.b ≤ p.a^2
  hb9 : 9*p.b ≤ p.a
  hab9 : 9*(p.a*p.b) ≤ p.b
  hc : 0 ≤ p.c
  hca : p.c ≤ p.a*p.b
  hc9 : 9*p.c ≤ p.b
  hd : 0 ≤ p.d
  hd9 : 9*p.d ≤ p.c
  he : 0 ≤ p.e
  he9 : 9*p.e ≤ p.d
  hf : 0 ≤ p.f
  hf9 : 9*p.f ≤ p.e
  hfb : p.f ≤ p.b*p.b

set_option maxHeartbeats 700000 in
lemma law_small {n k : ℕ} (hk : 4 ≤ k) (hn : 9*k ≤ n+13) : Small (law n k) := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 9*(k:ℝ) ≤ n+13 := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ)-2 := by linarith
  let p := law n k
  have ha : 0 ≤ p.a := div_nonneg (by linarith : 0 ≤ (k:ℝ)-2) h0.le
  have ha9 : 9*p.a ≤ 1 := by
    change 9 * (((k:ℝ)-2) / ((n:ℝ)-2)) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ h0]
    linarith only [hn']
  have step (i x : ℝ) (hi : 2 ≤ i) (hj : i ≤ 7) (hx : 0 ≤ x)
      (hz : (k:ℝ) < i → x = 0) :
      0 ≤ x*((k:ℝ)-i)/((n:ℝ)-i) ∧ x*((k:ℝ)-i)/((n:ℝ)-i) ≤ p.a*x := by
    have h0' : 0 < (n:ℝ)-i := by linarith
    rcases lt_or_ge (k:ℝ) i with h|h
    · simp [hz h]
    constructor
    · exact div_nonneg (mul_nonneg hx (sub_nonneg.mpr h)) h0'.le
    rw [mul_div_assoc, mul_comm p.a]
    apply mul_le_mul_of_nonneg_left _ hx
    change ((k:ℝ)-i)/((n:ℝ)-i) ≤ ((k:ℝ)-2)/((n:ℝ)-2)
    rw [div_le_div_iff₀ h0' h0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ (n:ℝ)-k by linarith)]
  have mul9 (x y : ℝ) (hy : 0 ≤ y) (hxy : x ≤ p.a*y) : 9*x ≤ y := by
    linarith only [hxy,mul_le_mul_of_nonneg_right ha9 hy]
  have hb : 0 ≤ p.b ∧ p.b ≤ p.a*p.a :=
    step 3 p.a (by norm_num) (by norm_num) ha (by intro h; linarith)
  have hc : 0 ≤ p.c ∧ p.c ≤ p.a*p.b :=
    step 4 p.b (by norm_num) (by norm_num) hb.1 (by intro h; linarith)
  have hd : 0 ≤ p.d ∧ p.d ≤ p.a*p.c := by
    refine step 5 p.c (by norm_num) (by norm_num) hc.1 ?_
    intro h
    have h' : k < 5 := by exact_mod_cast h
    have hk4 : k = 4 := by omega
    simp [p,law,hk4]
  have he : 0 ≤ p.e ∧ p.e ≤ p.a*p.d := by
    refine step 6 p.d (by norm_num) (by norm_num) hd.1 ?_
    intro h
    have h' : k < 6 := by exact_mod_cast h
    unfold p
    interval_cases k <;> norm_num [law]
  have hf : 0 ≤ p.f ∧ p.f ≤ p.a*p.e := by
    refine step 7 p.e (by norm_num) (by norm_num) he.1 ?_
    intro h
    have h' : k < 7 := by exact_mod_cast h
    unfold p
    interval_cases k <;> norm_num [law]
  have he9 := mul9 _ _ hd.1 he.2
  have hf9 := mul9 _ _ he.1 hf.2
  have hab : p.a*p.a ≤ 2*p.b := by
    have h3 : 0 < (n:ℝ)-3 := by linarith
    have t : p.a ≤ 2*((k:ℝ)-3)/((n:ℝ)-3) := by
      change ((k:ℝ)-2)/((n:ℝ)-2) ≤ _
      rw [div_le_div_iff₀ h0 h3]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk') h0.le, hk']
    have t' := mul_le_mul_of_nonneg_left t ha
    change p.a*p.a ≤ 2*(p.a*((k:ℝ)-3)/((n:ℝ)-3))
    exact t'.trans_eq (by ring)
  refine ⟨ha,ha9,hb.1,by rw [sq]; exact hb.2,mul9 _ _ ha hb.2,mul9 _ _ hb.1 le_rfl,
    hc.1,hc.2,mul9 _ _ hb.1 hc.2,hd.1,mul9 _ _ hc.1 hd.2,he.1,he9,hf.1,hf9,?_⟩
  change p.f ≤ p.b*p.b
  nlinarith only [hf9,he9,hf.1,hd.2,mul_le_mul_of_nonneg_left hc.2 ha,
    mul_le_mul_of_nonneg_right hab hb.1]

end MOnine
end

noncomputable section
namespace MOnine

/-- The weights (13/18, 1/4, 1, 1/2) give four diagonal remainders. -/
lemma weighted_four (A B C Z W D Q x y z w : ℝ)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (ha : 0 ≤ 13/18*A-Z-W/2) (hb : 0 ≤ B/4-D)
    (hc : 0 ≤ C-13/18*Z-D/4-Q/2) (hd : 0 ≤ C/2-13/18*W-Q) :
    0 ≤ A*x*x+B*y*y+C*z*z+C*w*w+2*Z*x*z+2*W*x*w-2*D*y*z-2*Q*z*w := by
  linarith only [
    mul_nonneg ha (sq_nonneg x), mul_nonneg hb (sq_nonneg y),
    mul_nonneg hc (sq_nonneg z), mul_nonneg hd (sq_nonneg w),
    mul_nonneg hZ (sq_nonneg (x+13/18*z)), mul_nonneg hW (sq_nonneg (x/2+13/18*w)),
    mul_nonneg hD (sq_nonneg (y-z/4)), mul_nonneg hQ (sq_nonneg (z/2-w))]

lemma valid_b2 {p : Params}
    (ha : 0 ≤ p.a) (ha9 : 9*p.a ≤ 1) (hb : 0 ≤ p.b) (hba : p.b ≤ p.a^2)
    (hc : 0 ≤ p.c) (hca : p.c ≤ p.a*p.b) (hd : 0 ≤ p.d) (hdc : 9*p.d ≤ p.c)
    (he : 0 ≤ p.e) (hed : 9*p.e ≤ p.d) (hf : 0 ≤ p.f) (hfe : 9*p.f ≤ p.e) :
    Positive (b2 p) := by
  have hab : 9*p.a*p.b ≤ p.b := by
    simpa using mul_le_mul_of_nonneg_right ha9 hb
  have hc9 : 9*p.c ≤ p.b := by linarith only [hab,hca]
  have hb9 : 9*p.b ≤ p.a := by linarith only [hba,mul_le_mul_of_nonneg_right ha9 ha]
  have base : 0 ≤ 13*p.a-123*p.b+54*p.a*p.b := by
    linarith only [mul_nonneg (sub_nonneg.mpr hb9) (sub_nonneg.mpr ha9),hba,hb9]
  let C := 6*(p.b-2*p.a*p.b-3*p.d+6*p.e-2*p.f)
  let Z := 6*(p.b-3*p.c+3*p.d-p.a*p.b)
  let W := 3*(p.b-5*p.c+6*p.d-2*p.a*p.b)
  let D := 12*(p.c-p.d)
  let Q := -(6*(-4*p.d+6*p.e-2*p.f))
  have hZ : 0 ≤ Z := by unfold Z; linarith only [hb,hc9,hd,hab]
  have hW : 0 ≤ W := by unfold W; linarith only [hb,hc9,hd,hab]
  have hD : 0 ≤ D := by unfold D; linarith only [hd,hdc]
  have hQ : 0 ≤ Q := by unfold Q; linarith only [hd,hed,hf]
  intro s
  have h := weighted_four (3*(p.a-6*p.b+5*p.c)) (6*(p.b-p.c)) C Z W D Q
    (s 0) (s 1) (s 2) (s 3) hZ hW hD hQ
    (by unfold Z W; linarith only [base,hc,hdc])
    (by unfold D; linarith only [hc9,hd])
    (by unfold C Z D Q; linarith only [hb,hab,hc,hdc,he,hfe])
    (by unfold C W Q; linarith only [hb,hab,hc,hdc,he,hfe])
  simp [b2,Fin.sum_univ_succ]
  unfold C Z W D Q at h
  linarith only [h]

end MOnine
end

noncomputable section
namespace MOnine.Bridge3

def bA (x y : ℝ) : ℝ :=
  -x^2 - 8*x*y + 17*x + y^2 - 3*y + 2

def bB (x y : ℝ) : ℝ :=
  -6*x^4*y + 21*x^3*y^2 - 45*x^3*y - 14*x^2*y^3 + 140*x^2*y - 2*x*y^4 + 68*x*y^3 - 265*x*y^2 + 199*x*y - 120*x + y^5 - 12*y^4 + 17*y^3 + 90*y^2 - 168*y + 120

def bZ (x y : ℝ) : ℝ :=
  4*x^2 - 7*x*y + 9*x + y^2 + 2*y - 7

def bP (x y : ℝ) : ℝ :=
  6*x^6*y^2 - 18*x^6*y - 37*x^5*y^3 + 438*x^5*y^2 - 1109*x^5*y + 64*x^4*y^4 - 1089*x^4*y^3 + 3950*x^4*y^2 - 3009*x^4*y - 93*x^3*y^5 + 1673*x^3*y^4 - 8056*x^3*y^3 + 13825*x^3*y^2 - 8153*x^3*y - 360*x^3 + 57*x^2*y^6 - 991*x^2*y^5 + 5167*x^2*y^4 - 10592*x^2*y^3 + 9356*x^2*y^2 - 6453*x^2*y + 6480*x^2 - 14*x*y^7 + 237*x*y^6 - 1270*x*y^5 + 2570*x*y^4 - 874*x*y^3 - 3935*x*y^2 + 7054*x*y - 5400*x + y^8 - 18*y^7 + 100*y^6 - 150*y^5 - 449*y^4 + 2016*y^3 - 3108*y^2 + 2328*y - 720


set_option maxHeartbeats 900000 in
lemma bA_pos (x y : ℝ) (hx : 2 ≤ x) (hy : 9*x+3 ≤ y) :
    0 < bA x y := by
  let t := x-2
  let u := y-(9*x+3)
  have ht : 0 ≤ t := by unfold t; linarith
  have hu : 0 ≤ u := by unfold u; linarith
  have e : bA (t+2) (9*t+21+u) = t*(8*t + 10*u + 52) + u*(u + 23) + 74 := by
    unfold bA
    ring
  have ex : t+2=x := by unfold t; ring
  have ey : 9*t+21+u=y := by unfold t u; ring
  rw [ex,ey] at e
  rw [e]
  positivity

set_option maxHeartbeats 900000 in
lemma bP_pos (x y : ℝ) (hx : 2 ≤ x) (hy : 9*x+3 ≤ y) :
    0 < bP x y := by
  let t := x-2
  let u := y-(9*x+3)
  have ht : 0 ≤ t := by unfold t; linarith
  have hu : 0 ≤ u := by unfold u; linarith
  have e : bP (t+2) (9*t+21+u) = t*(t*(t*(t*(t*(t*(t*(1279152*t + 3504168*u + 22537440) + u*(2481738*u + 53066844) + 168438672) + u*(u*(849851*u + 31993071) + 339725734) + 697411992) + u*(u*(u*(167194*u + 9083297) + 170141837) + 1191619240) + 1744558356) + u*(u*(u*(u*(19995*u + 1423240) + 38508298) + 477668453) + 2471580566) + 2681308680) + u*(u*(u*(u*(u*(1443*u + 127133) + 4508941) + 80919602) + 746274779) + 3027381392) + 2439056148) + u*(u*(u*(u*(u*(u*(58*u + 6093) + 267538) + 6298577) + 84240808) + 614657134) + 2023285944) + 1166733288) + u*(u*(u*(u*(u*(u*(u*(u + 122) + 6388) + 186264) + 3271667) + 34731778) + 208240772) + 567262296) + 209215872 := by
    unfold bP
    ring
  have ex : t+2=x := by unfold t; ring
  have ey : 9*t+21+u=y := by unfold t u; ring
  rw [ex,ey] at e
  rw [e]
  positivity

set_option maxHeartbeats 700000 in
lemma entry_link (x y a b c d e f : ℝ)
    (hy : 5 < y) (ha : a = x/y) (hb : b=a*(x-1)/(y-1))
    (hc : c=b*(x-2)/(y-2)) (hd : d=c*(x-3)/(y-3))
    (he : e=d*(x-4)/(y-4)) (hf : f=e*(x-5)/(y-5)) :
    (1-9*a+7*b+c)*(y*(y-1)*(y-2)) = (y-x)*bA x y ∧
    (a*b+a-3*b-13*c+35*d-27*e+6*f)*(y*(y-1)*(y-2)*y*(y-3)*(y-4)*(y-5)) =
      x*(y-x)*bB x y ∧
    (2*(a-8*b+11*c-4*d))*(y*(y-1)*(y-2)*(y-3)) = 2*x*(y-x)*bZ x y := by
  have h0 : 0 < y := by linarith
  have h1 : 0 < y-1 := by linarith
  have h2 : 0 < y-2 := by linarith
  have h3 : 0 < y-3 := by linarith
  have h4 : 0 < y-4 := by linarith
  have h5 : 0 < y-5 := by linarith
  subst f e d c b a
  refine ⟨?_,?_,?_⟩
  · unfold bA
    field_simp
    ring
  · unfold bB
    field_simp
    ring
  · unfold bZ
    field_simp
    ring

set_option maxHeartbeats 1000000 in
lemma determinant_link (x y A B Z : ℝ) (hx : 2 ≤ x) (hy : 9*x+3 ≤ y)
    (hA : A*(y*(y-1)*(y-2)) = (y-x)*bA x y)
    (hB : B*(y*(y-1)*(y-2)*y*(y-3)*(y-4)*(y-5)) = x*(y-x)*bB x y)
    (hZ : Z*(y*(y-1)*(y-2)*(y-3)) = 2*x*(y-x)*bZ x y) :
    0 < A ∧ 0 < A*B-Z^2 := by
  let DA := y*(y-1)*(y-2)
  let DB := DA*y*(y-3)*(y-4)*(y-5)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hy2 : 0 < y-2 := by linarith
  have hy3 : 0 < y-3 := by linarith
  have hy4 : 0 < y-4 := by linarith
  have hy5 : 0 < y-5 := by linarith
  have hx0 : 0 < x := by linarith
  have hxy : 0 < y-x := by linarith
  have da : 0 < DA := by unfold DA; positivity
  have db : 0 < DB := by unfold DB; positivity
  have hp : A*DA > 0 := by
    rw [show A*DA = _ from hA]
    exact mul_pos hxy (bA_pos x y hx hy)
  refine ⟨pos_of_mul_pos_left hp da.le,?_⟩
  have hi : (A*B-Z^2)*(DA*DB*(y-3)) = x*(y-x)^2*bP x y := by
    calc
      _ = (A*DA)*(B*DB)*(y-3) - (Z*(DA*(y-3)))^2*y*(y-4)*(y-5) := by
        unfold DB
        ring
      _ = _ := by
        unfold DB DA
        rw [hA,hB,hZ]
        unfold bA bB bZ bP
        ring
  apply pos_of_mul_pos_left _ (show 0 ≤ DA*DB*(y-3) by positivity)
  rw [hi]
  exact mul_pos (by positivity) (bP_pos x y hx hy)

lemma form_pos (A B Z u v : ℝ) (ha : 0 < A) (hd : 0 < A*B-Z^2) :
    0 ≤ 2*A*u*u + 2*Z*u*v + (2*Z*v*u+2*B*v*v) := by
  apply nonneg_of_mul_nonneg_left _ ha
  nlinarith only [sq_nonneg (A*u+Z*v), mul_nonneg hd.le (sq_nonneg v)]

end MOnine.Bridge3

open MOnine.Bridge3 in
lemma MOnine.valid_b3 {n k : ℕ} (hk : 4 ≤ k) (hn : 9*k ≤ n+13) :
    Positive (b3 (law n k)) := by
  let x := (k:ℝ)-2
  let y := (n:ℝ)-2
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 9*(k:ℝ) ≤ n+13 := by exact_mod_cast hn
  have hx : 2 ≤ x := by unfold x; linarith
  have hy : 9*x+3 ≤ y := by unfold x y; linarith
  let p := law n k
  have hl := entry_link x y p.a p.b p.c p.d p.e p.f (by linarith) rfl
    (by unfold x y p law; dsimp; ring) (by unfold x y p law; dsimp; ring)
    (by unfold x y p law; dsimp; ring) (by unfold x y p law; dsimp; ring)
    (by unfold x y p law; dsimp; ring)
  obtain ⟨ha,hd⟩ := determinant_link x y _ _ _ hx hy hl.1 hl.2.1 hl.2.2
  intro z
  have h := form_pos _ _ _ (z 0) (z 1) ha hd
  change 0 ≤ ∑ i, ∑ j, b3 p i j * z i * z j
  simp [b3, Fin.sum_univ_succ]
  linarith only [h]

end

open Finset
noncomputable section
namespace MOnine
variable {p : Params}

lemma Small.valid_b0 (h : Small p) : Positive (b0 p) := by
  intro z
  have a : 0 ≤ p.a*p.a-p.b := by linarith only [h.hba]
  have b : 0 ≤ p.b*p.b-p.f := sub_nonneg.mpr h.hfb
  simp [b0,Fin.sum_univ_succ]
  linarith only [mul_nonneg a (sq_nonneg (z 0)),mul_nonneg b (sq_nonneg (z 1))]

lemma Small.valid_b1 (h : Small p) : Positive (b1 p) := by
  intro z
  have h1 : 0 ≤ p.b-p.c := by linarith only [h.hc9,h.hc]
  have h2 : 0 ≤ p.a*p.b-p.d := by linarith only [h.hca,h.hd9,h.hd]
  have h3 : 0 ≤ (p.b-p.c)-2*(p.a*p.b-p.d) := by
    linarith only [h.hb,h.hc9,h.hab9,h.hd]
  have h4 : 0 ≤ p.d-3*p.e+2*p.f := by linarith only [h.he9,h.he,h.hf]
  simp [b1,Fin.sum_univ_succ]
  linarith only [mul_nonneg h1 (sq_nonneg (z 1)),
    mul_nonneg h2 (sq_nonneg (2*z 0+z 1+z 2)),
    mul_nonneg h3 (sq_nonneg (2*z 0+z 1)),
    mul_nonneg h4 (sq_nonneg (z 2))]

lemma Small.valid_a3 (h : Small p) : Positive (a3 p) := by
  intro z
  let Q := 2*p.a + 5*p.b - 11*p.c + 4*p.d
  have h1 : 0 ≤ Q := by
    unfold Q
    linarith only [h.ha,h.hb,h.hc9,h.hd]
  have h2 : 0 ≤ 2*(1-3*p.a+4*p.b-2*p.c)-3*Q := by
    unfold Q
    linarith only [h.ha9,h.hb9,h.hb,h.hc,h.hd9]
  have h3 : 0 ≤ 6*(4*p.a*p.b+p.a-3*p.b+2*p.c-4*p.d)-Q := by
    unfold Q
    linarith only [h.hb9,h.hb,h.hca,h.hc,h.hd9]
  simp [a3,Fin.sum_univ_succ]
  unfold Q at h1 h2 h3
  linarith only [mul_nonneg h1 (sq_nonneg (3*z 0-z 1)),
    mul_nonneg h2 (sq_nonneg (z 0)),mul_nonneg h3 (sq_nonneg (z 1))]

lemma law_valid {n k : ℕ} (hk : 4 ≤ k) (hn : 9*k ≤ n+13) : Valid (law n k) := by
  have h := law_small hk hn
  refine ⟨h.valid_b0, h.valid_b1, valid_b2 h.ha h.ha9 h.hb h.hba h.hc h.hca
    h.hd h.hd9 h.he h.he9 h.hf h.hf9, ?_, valid_b3 hk hn, h.valid_a3, ?_, ?_⟩
  · unfold a2
    linarith only [h.hb,h.hb9,h.hc]
  · unfold b4
    linarith only [h.ha9,h.hb9,h.hc9,h.hd9,h.he9,h.hf9,h.hca,h.hc,h.he]
  · unfold a4
    linarith only [h.ha9,h.hab9,h.hc9,h.hb,h.hd]

theorem bound (n k : ℕ) (hk : 4 ≤ k) (hn : 9*k ≤ n+13)
    {ι : Type} [DecidableEq ι] (s : Finset (Finset ι))
    (hs : ∀ e ∈ s, e.card = 2) (w : Finset ι → ℝ) :
    0 ≤ obj (law n k) s w :=
  valid_obj s w hs (law_valid hk hn)


end MOnine
end

open Finset OMA.S_mo_506044
noncomputable section
namespace MOnine
variable {n k : ℕ}

/-- Number of blocks containing a fixed r-set, including the case k < r. -/
def extCount (n k r : ℕ) : ℝ :=
  if r ≤ k then ((n-r).choose (k-r) : ℝ) else 0

lemma count_succ (r : ℕ) (hr : r < n) :
    extCount n k (r+1) = extCount n k r * ((k:ℝ)-r) / ((n:ℝ)-r) := by
  unfold extCount
  rcases lt_trichotomy r k with h|h|h
  · rw [if_pos (show r + 1 ≤ k by omega), if_pos h.le]
    have hn : ((n:ℝ) - r) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
    apply (eq_div_iff hn).mpr
    have key := Nat.add_one_mul_choose_eq (n-(r+1)) (k-(r+1))
    rw [show n-(r+1)+1=n-r by omega,show k-(r+1)+1=k-r by omega] at key
    rw [← Nat.cast_sub hr.le, ← Nat.cast_sub h.le, mul_comm _ ((n-r:ℕ):ℝ)]
    exact_mod_cast key
  · subst k
    simp
  · rw [if_neg (by omega), if_neg (by omega),zero_mul,zero_div]

lemma count_law (hn : 8 ≤ n) (hk : 2 ≤ k) (r : ℕ) (hr : 2 ≤ r) (ht : r ≤ 8) :
    extCount n k r = ((n-2).choose (k-2) : ℝ) * prob (law n k) r := by
  have h2 : extCount n k 2 = ((n-2).choose (k-2) : ℝ) := if_pos hk
  have h3 := count_succ (k:=k) 2 (show 2 < n by omega)
  have h4 := count_succ (k:=k) 3 (show 3 < n by omega)
  have h5 := count_succ (k:=k) 4 (show 4 < n by omega)
  have h6 := count_succ (k:=k) 5 (show 5 < n by omega)
  have h7 := count_succ (k:=k) 6 (show 6 < n by omega)
  have h8 := count_succ (k:=k) 7 (show 7 < n by omega)
  norm_num at h3 h4 h5 h6 h7 h8
  interval_cases r <;> simp only [h8,h7,h6,h5,h4,h3,h2,prob,law] <;> ring

lemma extend_score (hn : 8 ≤ n) (hk : 2 ≤ k) (D : Finset (Fin n))
    (h : 2 ≤ D.card) (h' : D.card ≤ 8) (c : ℝ) :
    (∑ W ∈ (univ : Finset (Fin n)).powersetCard k, if D ⊆ W then c else 0) =
      ((n-2).choose (k-2):ℝ) * (prob (law n k) D.card * c) := by
  rw [← mul_assoc, ← count_law hn hk _ h h', ← sum_filter, sum_const, nsmul_eq_mul]
  unfold extCount
  split
  · next ht =>
      rw [card_filter_powersetCard_subset D _ k (subset_univ _) ht, card_univ, Fintype.card_fin]
  · next ht =>
      have he : (((univ : Finset (Fin n)).powersetCard k).filter (D ⊆ ·)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro W hW
        obtain ⟨hW,hd⟩ := mem_filter.mp hW
        exact ht ((card_le_card hd).trans_eq (mem_powersetCard.mp hW).2)
      simp [he]

lemma block_sum (W : Finset (Fin n)) (w : Finset (Fin n) → ℝ) :
    ∑ e ∈ W.powersetCard 2, w e =
      ∑ e ∈ (univ : Finset (Fin n)).powersetCard 2, if e ⊆ W then w e else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext e; simp [and_comm]) (fun _ _ => rfl)

lemma sq_block (W : Finset (Fin n)) (w : Finset (Fin n) → ℝ) :
    (∑ e ∈ W.powersetCard 2, w e)^2 =
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard 2,
        ∑ B ∈ (univ : Finset (Fin n)).powersetCard 2, if A ∪ B ⊆ W then w A*w B else 0 := by
  rw [block_sum, sq, sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  by_cases ha : A ⊆ W <;> by_cases hb : B ⊆ W <;> simp [ha,hb,union_subset_iff]

lemma fourth_block (W : Finset (Fin n)) (w : Finset (Fin n) → ℝ) :
    (∑ e ∈ W.powersetCard 2, w e)^4 =
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ C ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ D ∈ (univ : Finset (Fin n)).powersetCard 2,
        if A ∪ B ∪ C ∪ D ⊆ W then w A*w B*w C*w D else 0 := by
  rw [show (4:ℕ)=2+2 by rfl, pow_add, sq_block,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [union_assoc (A ∪ B) C D]
  have h : A ∪ B ∪ (C ∪ D) ⊆ W ↔ A ∪ B ⊆ W ∧ C ∪ D ⊆ W := union_subset_iff
  simp only [h]
  by_cases ha : A ∪ B ⊆ W <;> by_cases hb : C ∪ D ⊆ W <;> simp [ha,hb,mul_assoc]

end MOnine
end

open Finset OMA.S_mo_506044
noncomputable section
namespace MOnine
variable {n k : ℕ}

theorem sum_two (hn : 8 ≤ n) (hk : 2 ≤ k) (w : Finset (Fin n) → ℝ) :
    moment k 2 w = ((n-2).choose (k-2) : ℝ) *
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard 2, prob (law n k) (A ∪ B).card * w A * w B := by
  unfold moment
  simp_rw [sq_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have h1 : 2 ≤ (A ∪ B).card := (mem_powersetCard.mp ha).2.symm.le.trans (card_le_card subset_union_left)
  have h2 := card_union_le A B
  rw [(mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2] at h2
  rw [extend_score hn hk _ h1 (by omega), mul_assoc (prob _ _)]

theorem sum_four (hn : 8 ≤ n) (hk : 2 ≤ k) (w : Finset (Fin n) → ℝ) :
    moment k 4 w = ((n-2).choose (k-2) : ℝ) *
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ C ∈ (univ : Finset (Fin n)).powersetCard 2,
      ∑ D ∈ (univ : Finset (Fin n)).powersetCard 2,
        prob (law n k) (A ∪ B ∪ C ∪ D).card * w A * w B * w C * w D := by
  unfold moment
  simp_rw [fourth_block]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun D hd => ?_
  have h1 : 2 ≤ (A ∪ B ∪ C ∪ D).card :=
    (mem_powersetCard.mp hd).2.symm.le.trans (card_le_card subset_union_right)
  have h2 := card_union_le A B
  have h3 := card_union_le (A ∪ B) C
  have h4 := card_union_le (A ∪ B ∪ C) D
  rw [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] at h2
  rw [(mem_powersetCard.mp hc).2] at h3
  rw [(mem_powersetCard.mp hd).2] at h4
  rw [extend_score hn hk _ h1 (by omega)]
  simp only [mul_assoc]

theorem connect (hn : 8 ≤ n) (hk : 2 ≤ k) (w : Finset (Fin n) → ℝ)
    (h : 0 ≤ obj (law n k) ((univ : Finset (Fin n)).powersetCard 2) w) :
    ((n-2).choose (k-2) : ℝ) * moment k 4 w ≤ (moment k 2 w)^2 := by
  rw [sum_two hn hk,sum_four hn hk,mul_pow,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (sq_nonneg _)

end MOnine
end

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1.H1 := by
  intro n k hk hn w
  refine MOnine.connect (by omega) (by omega) w ?_
  exact MOnine.bound n k hk hn _ (fun _ he => (mem_powersetCard.mp he).2) w
