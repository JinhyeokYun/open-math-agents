import OMAReductions.R_mo_506044_R1_H3_R1_H3_R1
import Mathlib

/-!
# Orthogonal deletion for arbitrary pair weights

Source https://mathoverflow.net/questions/506044
Brendan McKay's question, formalized by @SantaDemolisher.
Work at @snowmanonice's step of @holoiii's stationary formulation.

Write T_i for the sum of identity minus exchange over the star at i.
On constants, centered rows, and centered pairs, the two modes of T_i
are respectively among {0,n}, {1,n}, {2,n-1}. The same polynomial
therefore selects the high mode in all three pieces. The trace formula
below gives the constants 0, n/(n-1), and 2(n-2)/(n-3) on their energies.
These directions come from an explicit change of the original pair
weights simultaneously at all sample sizes.
-/
namespace SliceGap
open Finset
noncomputable section

def energy {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : Ω → ℝ) := E fun i => F i ^ 2
def cross {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (G D : Ω → ℝ) := E fun i => G i * D i
def score {V : Type*} (weight : Finset V → ℝ) (W : Finset V) :=
  ∑ e ∈ W.powersetCard 2, weight e

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ}

def samples (V : Type*) [Fintype V] (k : ℕ) := (univ : Finset V).powersetCard k

def avg (V : Type*) [Fintype V] (k : ℕ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ W ∈ samples V k, f W) / (samples V k).card
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum,mul_div_assoc]

omit [DecidableEq V] in
theorem energy_nonneg (k : ℕ) (f : Finset V → ℝ) : 0 ≤ energy (avg V k) f := by
  change 0 ≤ (∑ W ∈ samples V k, (f W)^2) / (samples V k).card
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem avg_permute (g : V ≃ V) (f : Finset V → ℝ) :
    avg V k (fun W => f (W.map g.toEmbedding)) = avg V k f := by
  suffices hh : (∑ W ∈ samples V k, f (W.map g.toEmbedding)) =
      ∑ W ∈ samples V k, f W by exact congrArg (· / ((samples V k).card : ℝ)) hh
  have h := congrArg (fun T : Finset (Finset V) => ∑ W ∈ T, f W)
      (powersetCard_map g.toEmbedding k (univ : Finset V))
  simpa only [samples,map_univ_equiv,sum_map] using! h.symm

def flip (i j : V) (W : Finset V) := W.map (Equiv.swap i j).toEmbedding

omit [Fintype V] in
theorem flip_flip (i j : V) (W : Finset V) : flip i j (flip i j W) = W := by
  ext a
  simp [flip,mem_map_equiv]

omit [Fintype V] in
theorem flip_score (i j : V) (w : Finset V → ℝ) (W : Finset V) :
    score (fun e => w (flip i j e)) W = score w (flip i j W) := by
  unfold score flip
  rw [powersetCard_map,sum_map]
  rfl

variable {n k : ℕ}
abbrev Weight (n : ℕ) := Finset (Fin n) → ℝ
def impact (k : ℕ) (δ : Fin n → Weight n) (i : Fin n) : ℝ :=
  energy (avg (Fin n) k) (score (δ i))
def residual (w d : Weight n) (W : Finset (Fin n)) := score w W - score d W

end
end SliceGap

/-! Local orthogonal deletion for a pair score, using only exchanges.
No slice cardinalities or extra restrictions on the weights enter the operator. -/
namespace SliceGap.Trans
open Finset
noncomputable section
variable {n : ℕ}

def exchange (i j : Fin n) : Weight n →ₗ[ℝ] Weight n where
  toFun f := fun W => f (flip i j W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def star (i : Fin n) : Weight n →ₗ[ℝ] Weight n :=
  ∑ j : Fin n, (LinearMap.id - exchange i j)

theorem star_apply (i : Fin n) (f : Weight n) :
    star i f = ∑ j : Fin n, (f - exchange i j f) := by
  simp only [star,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.id_apply]

/-- The filter is 0 at 0,1,2 and 1 at n−1,n. -/
def component (i : Fin n) (f : Weight n) : Weight n :=
  let t := star i
  let a := (n:ℝ)
  let u := t f
  let v := t u - u
  let w := t v - (2:ℝ) • v
  (a*(a-1)*(a-2)*(a-3))⁻¹ • ((4*a-3) • w - (3:ℝ) • t w)

def pairLift (n : ℕ) : Weight n →ₗ[ℝ] Weight n where
  toFun w := score w
  map_add' f g := by ext; simp [score,sum_add_distrib]
  map_smul' a f := by ext; simp [score,mul_sum]

theorem star_lift (i : Fin n) (w : Weight n) :
    pairLift n (star i w) = star i (pairLift n w) := by
  have ht (j : Fin n) : pairLift n (exchange i j w) = exchange i j (pairLift n w) := by
    ext W
    exact flip_score i j w W
  rw [star_apply, star_apply, map_sum]
  simp only [map_sub, ht]

theorem component_lift (i : Fin n) (w : Weight n) :
    score (component i w) = component i (score w) := by
  change pairLift n (component i w) = component i (pairLift n w)
  simp only [component,map_smul,map_sub,star_lift]

theorem component_add (i : Fin n) (f g : Weight n) :
    component i (f+g) = component i f + component i g := by
  simp only [component,map_add,map_sub,map_smul]
  module

theorem component_on {i : Fin n} {f : Weight n} {a : ℝ} (ha : star i f = a • f) :
    component i f =
    ((n*(n-1:ℝ)*(n-2)*(n-3))⁻¹ * ((4*(n:ℝ)-3-3*a)*a*(a-1)*(a-2))) • f := by
  simp only [component,map_sub,map_smul,ha]
  module

theorem component_lo {i : Fin n} {f : Weight n} {a : ℝ}
    (ha : star i f = a • f) (q : a=0 ∨ a=1 ∨ a=2) : component i f = 0 := by
  rw [component_on ha]
  rcases q with h|h|h <;> simp [h]

theorem component_hi (hn : 5 ≤ n) {i : Fin n} {f : Weight n} {a : ℝ}
    (ha : star i f = a • f) (q : a=n ∨ a=(n:ℝ)-1) : component i f = f := by
  have nh : (5:ℝ) ≤ n := by exact_mod_cast hn
  have nz : (n:ℝ)*(n-1)*(n-2)*(n-3) ≠ 0 := by
    have h : (n:ℝ)-3 > 0 := by linarith
    have h' : (n:ℝ)-2 > 0 := by linarith
    have h'' : (n:ℝ)-1 > 0 := by linarith
    positivity
  have he : (4*(n:ℝ)-3-3*a)*a*(a-1)*(a-2)=(n:ℝ)*(n-1)*(n-2)*(n-3) := by
    rcases q with h|h <;> rw [h] <;> ring
  rw [component_on ha,he,inv_mul_cancel₀ nz,one_smul]

end
end SliceGap.Trans

namespace SliceGap.Trans
open Finset
noncomputable section
variable {n : ℕ}

def grade (n : ℕ) (c d : ℝ) : Submodule ℝ (Weight n) where
  carrier := {f | (∑ i, star i f) = (2*c*d) • f ∧
    ∀ i, ∃ u v : Weight n, f = u+v ∧ star i u = c • u ∧ star i v = d • v}
  add_mem' := by
    rintro f g ⟨hf,if'⟩ ⟨hg,ig⟩
    refine ⟨by simp only [map_add,sum_add_distrib,hf,hg,smul_add],?_⟩
    intro i
    obtain ⟨u,v,rfl,hu,hv⟩ := if' i
    obtain ⟨a,b,rfl,ha,hb⟩ := ig i
    exact ⟨u+a,v+b,by abel,by rw [map_add,hu,ha,smul_add],by rw [map_add,hv,hb,smul_add]⟩
  zero_mem' :=
    ⟨by simp,fun _ => ⟨0,0,by simp,by simp,by simp⟩⟩
  smul_mem' := by
    rintro s f ⟨hf,h⟩
    refine ⟨?_,?_⟩
    · simp only [map_smul,← Finset.smul_sum,hf,smul_comm s]
    · intro i
      obtain ⟨u,v,rfl,hu,hv⟩ := h i
      exact ⟨s • u,s • v,smul_add ..,by rw [map_smul,hu,smul_comm],
        by rw [map_smul,hv,smul_comm]⟩

def degreeTwo (n : ℕ) : Submodule ℝ (Weight n) :=
  grade n 0 n ⊔ grade n 1 n ⊔ grade n 2 ((n:ℝ)-1)

theorem fixed_grade {f : Weight n} (hf : ∀ i j, exchange i j f = f) :
    f ∈ grade n 0 n := by
  have h (i) : star i f = 0 := by simp [star_apply,hf]
  exact ⟨by simp [h], fun i => ⟨f,0,by simp,by simp [h],by simp⟩⟩

theorem splits {f : Weight n} (hf : f ∈ degreeTwo n) :
    ∃ x y z, x ∈ grade n 0 n ∧ y ∈ grade n 1 n ∧ z ∈ grade n 2 ((n:ℝ)-1) ∧
      f = x+y+z := by
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨x,y,z,hx,hy,hz,rfl⟩

theorem modes (hn : 5 ≤ n) {f : Weight n} {c d : ℝ}
    (hf : f ∈ grade n c d) (i : Fin n) (hc : c=0 ∨ c=1 ∨ c=2)
    (hd : d=n ∨ d=(n:ℝ)-1) :
    star i (f - component i f) = c • (f - component i f) ∧
    star i (component i f) = d • component i f := by
  obtain ⟨u,v,rfl,hu,hv⟩ := hf.2 i
  rw [component_add,component_lo hu hc,component_hi hn hv hd,zero_add,
    add_sub_cancel_right]
  exact ⟨hu,hv⟩

theorem total_component (hn : 5 ≤ n) {f : Weight n} {c d : ℝ}
    (hf : f ∈ grade n c d) (hc : c=0 ∨ c=1 ∨ c=2)
    (hd : d=n ∨ d=(n:ℝ)-1) :
    (d-c) • (∑ i, component i f) = (c*(2*d-n)) • f := by
  have h (i) : (d-c) • component i f = star i f - c • f := by
    obtain ⟨h1,h2⟩ := modes hn hf i hc hd
    rw [map_sub,h2,smul_sub] at h1
    rw [sub_smul]
    exact (sub_eq_sub_iff_sub_eq_sub.mp h1).symm
  rw [Finset.smul_sum]
  simp only [h,sum_sub_distrib,hf.1,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

end
end SliceGap.Trans

namespace SliceGap.Trans
open Finset
noncomputable section
variable {n : ℕ}

theorem split_at {c d : ℝ} {i : Fin n} {f v : Weight n}
    (hd : c < d) (hv : star i f = c • f + v) (hs : star i v = d • v) :
    ∃ u w : Weight n, f = u+w ∧ star i u = c • u ∧ star i w = d • w := by
  let w := (d-c)⁻¹ • v
  have tw : star i w = d • w := by dsimp [w]; rw [map_smul,hs,smul_comm]
  have vd : v = (d-c) • w := by
    dsimp [w]
    rw [smul_smul,mul_inv_cancel₀ (sub_pos.mpr hd).ne',one_smul]
  refine ⟨f-w,w,(sub_add_cancel ..).symm,?_,tw⟩
  rw [map_sub,hv,tw,vd]
  module

theorem index_star (u : Fin n → Weight n)
    (symm : ∀ i j a, exchange i j (u a) = u (Equiv.swap i j a))
    (zero : ∑ a, u a = 0) (a i : Fin n) :
    star i (u a) = (u a - u i) + if i = a then (n:ℝ) • u a else 0 := by
  rw [star_apply]
  simp only [symm]
  by_cases h : i = a
  · subst i
    simp [sum_sub_distrib,zero,Nat.cast_smul_eq_nsmul]
  rw [if_neg h,add_zero,Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm hba),sub_self]
  · simp

theorem index_grade (hn : 5 ≤ n) (u : Fin n → Weight n)
    (symm : ∀ i j a, exchange i j (u a) = u (Equiv.swap i j a))
    (zero : ∑ a, u a = 0) (a : Fin n) : u a ∈ grade n 1 n := by
  have hs := index_star u symm zero
  refine ⟨?_,fun i => ?_⟩
  · simp only [hs,sum_add_distrib,sum_sub_distrib,zero,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,Finset.sum_ite_eq',mem_univ,if_true]
    module
  have h : star i (u i) = (n:ℝ) • u i := by simp [hs]
  refine split_at (by exact_mod_cast (show 1 < n by omega)) (v:=star i (u a)-u a)
    (by rw [one_smul,add_sub_cancel]) ?_
  rw [hs a i]
  split_ifs with hi
  · subst a
    rw [sub_self,zero_add,map_sub,map_smul,h]
    module
  · rw [add_zero,sub_right_comm,sub_self,zero_sub,map_neg,h,smul_neg]

section Quadratic
variable (Y : Fin n → Fin n → Weight n)
  (sy : ∀ a b, Y a b = Y b a)
  (diag : ∀ a, Y a a = 0)
  (eqv : ∀ i j a b, exchange i j (Y a b) = Y (Equiv.swap i j a) (Equiv.swap i j b))
  (zs : ∀ a, ∑ b, Y a b = 0)
include sy diag eqv zs

theorem quad_here (a b : Fin n) : star a (Y a b) = ((n:ℝ)-1) • Y a b := by
  by_cases hab : a = b
  · subst b; simp [diag]
  have h (j : Fin n) : exchange a j (Y a b) =
      Y b j + if j = b then Y a b else 0 := by
    rw [eqv,Equiv.swap_apply_left]
    by_cases hj : j = b
    · subst j; simp [diag,sy b a]
    rw [if_neg hj,Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hj),add_zero,sy]
  rw [star_apply,sum_sub_distrib]
  simp only [h,sum_add_distrib,zs,Finset.sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
  module

omit sy diag zs in
theorem quad_away {a b i : Fin n} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) :
    star i (Y a b) = (2:ℝ) • Y a b - Y i b - Y a i := by
  rw [star_apply]
  have h (j : Fin n) : Y a b - exchange i j (Y a b) =
      (if j = a then Y a b - Y i b else 0) + if j = b then Y a b - Y a i else 0 := by
    rw [eqv]
    by_cases ha : j = a
    · subst j
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (Ne.symm hib) (Ne.symm hab),
        if_pos rfl,if_neg hab,add_zero]
    by_cases hb : j = b
    · subst j
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hia) hab,Equiv.swap_apply_right,
        if_neg (Ne.symm hab),if_pos rfl,zero_add]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hia) (Ne.symm ha),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hib) (Ne.symm hb), if_neg ha, if_neg hb]
    simp
  simp only [h,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  module

theorem quad_grade (hn : 5 ≤ n) (a b : Fin n) :
    Y a b ∈ grade n 2 ((n:ℝ)-1) := by
  by_cases hab : a = b
  · subst a; rw [diag]; exact Submodule.zero_mem _
  have here := quad_here Y sy diag eqv zs
  have away := @quad_away n Y eqv
  have right (x i : Fin n) : star i (Y x i) = ((n:ℝ)-1) • Y x i := by
    rw [sy x i,here]
  refine ⟨?_,fun i => ?_⟩
  · have total (i : Fin n) : star i (Y a b) =
        (2:ℝ) • Y a b - Y b i - Y a i +
          (if i = a then ((n:ℝ)-2) • Y a b else 0) +
          if i = b then ((n:ℝ)-2) • Y a b else 0 := by
      by_cases ha : i = a
      · subst i
        rw [here,sy b a,diag,if_pos rfl,if_neg hab]
        module
      by_cases hb : i = b
      · subst i
        rw [right,diag,if_neg ha,if_pos rfl]
        module
      rw [away hab ha hb,sy i b,if_neg ha,if_neg hb,add_zero,add_zero]
    simp only [total,sum_add_distrib,sum_sub_distrib,zs,Finset.sum_ite_eq',mem_univ,if_true,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
    module
  by_cases ha : i = a
  · subst i; exact ⟨0,Y a b, by simp,by simp,here a b⟩
  by_cases hb : i = b
  · subst i; exact ⟨0,Y a b, by simp,by simp,right a b⟩
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  apply split_at (by linarith) (v:=-(Y i b + Y a i))
  · rw [away hab ha hb]
    module
  rw [map_neg,map_add,here,right,smul_neg,smul_add]

end Quadratic

end
end SliceGap.Trans

namespace SliceGap.Trans
open Finset
noncomputable section
variable {n : ℕ}

/-- The score of an unordered pair, extended by zero on the diagonal. -/
def edge (a b : Fin n) : Weight n :=
  fun W => if a ≠ b ∧ a ∈ W ∧ b ∈ W then 1 else 0

def row (a : Fin n) : Weight n := ∑ b, edge a b
def total (n : ℕ) : Weight n := ∑ a, row a
def mean (n : ℕ) : Weight n := (n:ℝ)⁻¹ • total n
def lin (a : Fin n) : Weight n := row a - mean n
def part (a b : Fin n) : Weight n :=
  ((n:ℝ)-2)⁻¹ • (lin a + lin b) + ((n:ℝ)-1)⁻¹ • mean n
def pureEdge (a b : Fin n) : Weight n := edge a b - part a b +
  if b=a then part a a else 0

theorem exchange_edge (i j a b : Fin n) :
    exchange i j (edge a b) = edge (Equiv.swap i j a) (Equiv.swap i j b) := by
  ext W
  change edge a b (flip i j W) = _
  simp [edge,flip,mem_map_equiv]

theorem exchange_row (i j a : Fin n) :
    exchange i j (row a) = row (Equiv.swap i j a) := by
  simp only [row,map_sum,exchange_edge]
  exact Equiv.sum_comp (Equiv.swap i j) (edge (Equiv.swap i j a))

theorem exchange_mean (i j : Fin n) : exchange i j (mean n) = mean n := by
  simp only [mean,total,map_smul,map_sum,exchange_row]
  rw [Equiv.sum_comp (Equiv.swap i j) row]

theorem exchange_lin (i j a : Fin n) :
    exchange i j (lin a) = lin (Equiv.swap i j a) := by
  rw [lin,map_sub,exchange_mean,exchange_row,lin]

theorem sum_lin (hn : 5 ≤ n) : ∑ a : Fin n, lin a = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [lin,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    mean,smul_smul,mul_inv_cancel₀ hn',one_smul,total,sub_self]

theorem pureEdge_symm (a b : Fin n) : pureEdge a b = pureEdge b a := by
  by_cases h : a=b
  · subst b; rfl
  have he : edge a b = edge b a := by
    ext W
    simp [edge,h,Ne.symm h,and_comm]
  simp only [pureEdge,he,if_neg h,if_neg (Ne.symm h),part,add_comm (lin a)]

theorem pureEdge_diag (a : Fin n) : pureEdge a a = 0 := by
  have h : edge a a = 0 := by ext; simp [edge]
  simp [pureEdge,h]

theorem exchange_pureEdge (i j a b : Fin n) :
    exchange i j (pureEdge a b) = pureEdge (Equiv.swap i j a) (Equiv.swap i j b) := by
  by_cases h : b = a <;> simp [pureEdge,part,exchange_edge,exchange_mean,exchange_lin,h]

theorem pureEdge_sum (hn : 5 ≤ n) (a : Fin n) : ∑ b, pureEdge a b = 0 := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((n:ℝ)-1) ≠ 0 := by linarith
  have h2 : ((n:ℝ)-2) ≠ 0 := by linarith
  have ha : (n:ℝ) • lin a - (lin a + lin a) = ((n:ℝ)-2) • lin a := by module
  have hb : ((n:ℝ)-1)⁻¹ • ((n:ℝ) • mean n) - ((n:ℝ)-1)⁻¹ • mean n =
      mean n := by
    rw [← smul_sub,show (n:ℝ) • mean n - mean n = ((n:ℝ)-1) • mean n by module,
      smul_smul,inv_mul_cancel₀ h1,one_smul]
  have hh : (∑ b, part a b) - part a a = row a := by
    simp only [part,sum_add_distrib,← Finset.smul_sum,sum_lin hn,add_zero,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
    rw [add_sub_add_comm,← smul_sub,ha,smul_smul,inv_mul_cancel₀ h2,one_smul,hb]
    exact sub_add_cancel ..
  simp only [pureEdge,sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  change row a - _ + _ = 0
  rw [← hh]; abel

theorem edge_mem (hn : 5 ≤ n) (a b : Fin n) (h : a ≠ b) : edge a b ∈ degreeTwo n := by
  have h0 : mean n ∈ grade n 0 n := fixed_grade exchange_mean
  have h1 := index_grade hn lin exchange_lin (sum_lin hn)
  have h2 := quad_grade pureEdge pureEdge_symm pureEdge_diag exchange_pureEdge
    (pureEdge_sum hn) hn a b
  have hp : part a b ∈ grade n 0 n ⊔ grade n 1 n := by
    rw [part,add_comm]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ _ h0,_,
      Submodule.smul_mem _ _ (Submodule.add_mem _ (h1 a) (h1 b)),rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,hp,_,h2,?_⟩
  rw [pureEdge,if_neg (Ne.symm h),add_zero,add_sub_cancel]

theorem score_mem (hn : 5 ≤ n) (w : Weight n) : score w ∈ degreeTwo n := by
  let P := (univ : Finset (Fin n)).powersetCard 2
  let indic (e : Finset (Fin n)) : Weight n := fun W => if e ⊆ W then 1 else 0
  have rep : score w = ∑ e ∈ P, w e • indic e := by
    ext W
    have h : W.powersetCard 2 = P.filter (· ⊆ W) := by
      ext e
      simp [P,mem_powersetCard,and_comm]
    rw [score,h,sum_filter]
    simp [Finset.sum_apply,indic]
  rw [rep]
  apply Submodule.sum_mem
  intro e he
  apply Submodule.smul_mem
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp he).2
  have hi : indic {a,b} = edge a b := by
    ext W; simp [indic,edge,insert_subset_iff,hab]
  rw [hi]
  exact edge_mem hn a b hab


end
end SliceGap.Trans

namespace SliceGap.Trans
open Finset
noncomputable section
variable {n : ℕ} (k : ℕ)

def br (f g : Weight n) : ℝ := cross (avg (Fin n) k) f g

theorem br_symm (f g : Weight n) : br k f g = br k g f := by
  simp only [br,cross,mul_comm]

theorem br_self (f : Weight n) : br k f f = energy (avg (Fin n) k) f := by
  simp only [br,cross,energy,pow_two]

theorem br_add (f g h : Weight n) : br k (f+g) h = br k f h + br k g h := by
  unfold br cross
  rw [← map_add]
  congr 1
  ext; simp [add_mul]

theorem br_sub (f g h : Weight n) : br k (f-g) h = br k f h - br k g h := by
  unfold br cross
  rw [← map_sub]
  congr 1
  ext; simp [sub_mul]

theorem br_mul (c : ℝ) (f g : Weight n) : br k (c • f) g = c * br k f g := by
  unfold br cross
  rw [← smul_eq_mul,← map_smul]
  congr 1
  ext; simp [mul_assoc]

theorem br_sum (f : Fin n → Weight n) (h : Weight n) :
    br k (∑ i, f i) h = ∑ i, br k (f i) h := by
  unfold br cross
  rw [← map_sum]
  congr 1
  ext; simp [Finset.sum_apply,sum_mul]

theorem br_add_r (f g h : Weight n) : br k f (g+h) = br k f g + br k f h := by
  rw [br_symm,br_add,br_symm k g,br_symm k h]

theorem br_exchange (i j : Fin n) (f g : Weight n) :
    br k (exchange i j f) g = br k (exchange i j g) f := by
  have h := avg_permute (k:=k) (Equiv.swap i j) (fun W => f (flip i j W) * g W)
  change avg (Fin n) k _ = avg (Fin n) k (fun W => f (flip i j W) * g W) at h
  change avg (Fin n) k (fun W => f (flip i j W) * g W) =
    avg (Fin n) k (fun W => g (flip i j W) * f W)
  rw [← h]
  change avg (Fin n) k (fun W => f (flip i j (flip i j W)) * g (flip i j W)) = _
  simp only [flip_flip,mul_comm]

theorem br_star (i : Fin n) (f g : Weight n) :
    br k (star i f) g = br k (star i g) f := by
  rw [star_apply,star_apply,br_sum,br_sum]
  apply sum_congr rfl
  intro j _
  rw [br_sub,br_sub,br_symm k f,br_exchange]

theorem orth_smul {c d : ℝ} {f g : Weight n}
    (h : br k (c • f) g = br k (d • g) f) (hc : c < d) : br k f g = 0 := by
  rw [br_mul,br_mul,br_symm k g] at h
  exact (mul_eq_zero.mp (show (d-c)*br k f g = 0 by rw [sub_mul,h,sub_self])).resolve_left
    (sub_pos.mpr hc).ne'

theorem orth_grade {c d e t : ℝ} {f g : Weight n} (hf : f ∈ grade n c d)
    (hg : g ∈ grade n e t) (hle : 2*c*d < 2*e*t) : br k f g = 0 := by
  apply orth_smul k _ hle
  rw [← hf.1,← hg.1,br_sum,br_sum]
  exact sum_congr rfl (fun i _ => br_star k i f g)

theorem orth_lowhigh (hn : 5 ≤ n) (i : Fin n)
    {c d e t : ℝ} {f g : Weight n} (hf : f ∈ grade n c d)
    (hg : g ∈ grade n e t)
    (hc : c=0 ∨ c=1 ∨ c=2) (hd : d=n ∨ d=(n:ℝ)-1)
    (he : e=0 ∨ e=1 ∨ e=2) (ht : t=n ∨ t=(n:ℝ)-1) :
    br k (f - component i f) (component i g) = 0 := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h := br_star k i (f - component i f) (component i g)
  rw [(modes hn hf i hc hd).1,(modes hn hg i he ht).2] at h
  apply orth_smul k h
  rcases hc with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> linarith

theorem orthogonal (hn : 5 ≤ n) (i : Fin n)
    {f g : Weight n} (hf : f ∈ degreeTwo n) (hg : g ∈ degreeTwo n) :
    br k (f - component i f) (component i g) = 0 := by
  have aux {c d : ℝ} {v : Weight n} (hv : v ∈ grade n c d)
      (hc : c=0 ∨ c=1 ∨ c=2) (hd : d=n ∨ d=(n:ℝ)-1) :
      br k (v - component i v) (component i g) = 0 := by
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := splits hg
    rw [component_add,component_add,br_add_r,br_add_r]
    rw [orth_lowhigh k hn i hv hx hc hd (by simp) (by simp),
      orth_lowhigh k hn i hv hy hc hd (by simp) (by simp),
      orth_lowhigh k hn i hv hz hc hd (by simp) (by simp),zero_add,zero_add]
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := splits hf
  rw [component_add,component_add,add_sub_add_comm,add_sub_add_comm x y,
    br_add,br_add,aux hx (by simp) (by simp),aux hy (by simp) (by simp),
    aux hz (by simp) (by simp),zero_add,zero_add]

end
end SliceGap.Trans

namespace SliceGap.Trans
open Finset
noncomputable section
variable {n : ℕ} (k : ℕ)

theorem aggregate (hn : 5 ≤ n) {c d : ℝ} {v : Weight n}
    (hv : v ∈ grade n c d) (hc : c=0 ∨ c=1 ∨ c=2) (hd : d=n ∨ d=(n:ℝ)-1)
    (f : Weight n) :
    (∑ i, br k (component i v) f) = (c*(2*d-n)/(d-c)) * br k v f := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < d-c := by
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> linarith
  rw [← br_sum]
  apply mul_left_cancel₀ h.ne'
  rw [← br_mul,total_component hn hv hc hd,br_mul,← mul_assoc,mul_div_cancel₀ _ h.ne']

theorem traceIdentity (hn : 5 ≤ n) {x y z : Weight n}
    (hx : x ∈ grade n 0 n) (hy : y ∈ grade n 1 n) (hz : z ∈ grade n 2 ((n:ℝ)-1)) :
    let f := x+y+z
    let E := avg (Fin n) k
    energy E f = energy E x + energy E y + energy E z ∧
    (∑ i, energy E (component i f)) =
      (n:ℝ)/(n-1) * energy E y + 2*((n:ℝ)-2)/(n-3) * energy E z := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have a := orth_grade k hx hy (by linarith)
  have b := orth_grade k hx hz (by linarith)
  have c := orth_grade k hy hz (by linarith)
  have a' := (br_symm k y x).trans a
  have b' := (br_symm k z x).trans b
  have c' := (br_symm k z y).trans c
  let f := x+y+z
  have hf : f ∈ degreeTwo n := Submodule.mem_sup.mpr
    ⟨_,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩,_,hz,rfl⟩
  have total (i : Fin n) : energy (avg (Fin n) k) (component i f) =
      br k (component i f) f := by
    have ho := orthogonal k hn i hf hf
    rw [br_sub,sub_eq_zero,br_self] at ho
    exact ho.symm.trans (br_symm ..)
  refine ⟨?_,?_⟩
  · simp only [← br_self,br_add,br_add_r,a,b,c,a',b',c',add_zero,zero_add]
  change (∑ i, energy (avg (Fin n) k) (component i f)) = _
  simp only [total]
  dsimp [f]
  simp only [component_add,br_add,sum_add_distrib]
  rw [aggregate k hn hx (by simp) (by simp),aggregate k hn hy (by simp) (by simp),
    aggregate k hn hz (by simp) (by simp)]
  simp only [br_add_r,a,b,c,a',b',c',add_zero,zero_add,br_self]
  ring

theorem exact_budget (hn : 5 ≤ n) {f : Weight n} (hf : f ∈ degreeTwo n) :
    (∑ i, energy (avg (Fin n) k) (component i f)) ≤
      2*((n:ℝ)-2)/((n:ℝ)-3) * energy (avg (Fin n) k) f := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h3 : 0 < (n:ℝ)-3 := by linarith
  have p : 0 ≤ (n:ℝ)/(n-1) := by positivity
  have q : (n:ℝ)/(n-1) ≤ 2*((n:ℝ)-2)/((n:ℝ)-3) := by
    rw [div_le_div_iff₀ h1 h3]
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := splits hf
  obtain ⟨h0,h⟩ := traceIdentity k hn hx hy hz
  rw [h,h0,mul_add,mul_add]
  exact add_le_add (le_add_of_nonneg_of_le (mul_nonneg (p.trans q) (energy_nonneg k x))
    (mul_le_mul_of_nonneg_right q (energy_nonneg k y))) le_rfl

/-- A single explicit transformation of the edge weights works on every slice. -/
theorem projection (hn : 5 ≤ n) (w : Weight n) :
    (∑ i, impact k (fun j => component j w) i) ≤
      2*((n:ℝ)-2)/((n:ℝ)-3) * energy (avg (Fin n) k) (score w) ∧
    ∀ (z : Weight n) i, cross (avg (Fin n) k)
      (residual w (component i w)) (score (component i z)) = 0 := by
  constructor
  · simp only [impact,component_lift]
    exact exact_budget k hn (score_mem hn w)
  intro z i
  change br k (score w - score (component i w)) (score (component i z)) = 0
  rw [component_lift,component_lift]
  exact orthogonal k hn i (score_mem hn w) (score_mem hn z)


end
end SliceGap.Trans

open SliceGap SliceGap.Trans

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_506044_R1_H3_R1_H3_R1.H1 := by
  intro n k hn
  intro Wt S E F M flip T D A w
  have eq (j : Fin n) (f : Wt) : T j f = star j f := (star_apply j f).symm
  have de (i : Fin n) (f : Wt) : D f i = component i f := by
    dsimp only [D,component]
    simp only [eq]
  dsimp only [A]
  simp only [de]
  exact projection k hn w
