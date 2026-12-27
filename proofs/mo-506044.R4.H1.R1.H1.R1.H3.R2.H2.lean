import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R2
import Mathlib

/-!
# A three-term moment test for simultaneous two-class attainment

Brendan McKay, https://mathoverflow.net/questions/506044
We use @SantaDemolisher's definitions and @samuelmichelich's profile_score
from R4. Complementation uses the edge avoidance idea of @Jianxiang21.
For the binomial functions of the intersection size, multiplication by
a quadratic involves only three consecutive functions. Iteration gives
both moments. The two positive evaluations normalize the original
and the complementary witness independently.
-/

noncomputable section
namespace SliceGap
open Finset OMA.S_mo_506044

def raw (a b c x : ℝ) := a + b*x + c*x*(x-1)

def Conclusion (n k : ℕ) :=
  ∃ (A : Finset (Fin n)) (α β : ℝ),
    0 < moment k 2 (twoClass A α β) ∧
    IsLeast (admissible n k)
      (moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2)

end SliceGap
end
open Finset

namespace SliceGap
open Finset OMA.S_mo_506044
noncomputable section
variable {n k l : ℕ}

abbrev Weight (n : ℕ) := Finset (Fin n) → ℝ
def score (w : Weight n) (X : Finset (Fin n)) : ℝ :=
  ∑ e ∈ X.powersetCard 2, w e

variable {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)

def energy (F : Ω → ℝ) := E fun i => F i ^ 2
def quartic (F : Ω → ℝ) := E fun i => F i ^ 4

def samples (V : Type*) [Fintype V] (k : ℕ) := (univ : Finset V).powersetCard k

def avg (V : Type*) [Fintype V] (k : ℕ) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ W ∈ samples V k, f W) / (samples V k).card
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum,mul_div_assoc]

theorem sample_pos {v k : ℕ} (hv : k ≤ v) : 0 < ((samples (Fin v) k).card : ℝ) := by
  simp only [samples,card_powersetCard,card_univ,Fintype.card_fin]
  exact_mod_cast Nat.choose_pos hv

theorem represent {k a b c : ℝ} (hk : 1 < k) (hp : 0 < raw a b c k) :
    ∃ U α β : ℝ, 0 < U ∧ ∀ x : ℝ, raw a b c x =
      U * (β*k*(k-1)/2 + (α-β)*(k-1)*x + (1-2*α+β)*x*(x-1)/2) := by
  let z := 2*a/(k*(k-1))
  let t := z + b/(k-1)
  let u := 2*c + 2*t - z
  have k0 : 0 < k := by linarith
  have k1 : 0 < k-1 := by linarith
  have val : ∀ x : ℝ, raw a b c x =
      z*k*(k-1)/2 + (t-z)*(k-1)*x + (u-2*t+z)*x*(x-1)/2 := by
    intro x
    dsimp [raw,u,t,z]
    field_simp
    ring
  have ku : raw a b c k = u*k*(k-1)/2 := by rw [val]; ring
  have up : 0 < u := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h k0.le) k1.le
    linarith
  refine ⟨u,t/u,z/u,up,?_⟩
  intro x
  rw [val]
  field_simp

theorem inter_split (A W : Finset (Fin n)) :
    (W ∩ A).card + (W ∩ Aᶜ).card = W.card := by
  rw [← card_union_of_disjoint]
  · simp [← inter_union_distrib_left]
  · exact disjoint_left.mpr (fun _ h h' =>
      (mem_compl.mp (mem_inter.mp h').2) (mem_inter.mp h).2)

theorem overlap (A W : Finset (Fin n)) (h : (Wᶜ).card = l) :
    ((W ∩ A).card : ℝ) = A.card - (l : ℝ) + (Wᶜ ∩ Aᶜ).card := by
  have e := inter_split W A
  rw [inter_comm A W,inter_comm A Wᶜ] at e
  have f := inter_split A Wᶜ
  rw [h] at f
  have e' : ((W ∩ A).card:ℝ) + (Wᶜ ∩ A).card = A.card := by exact_mod_cast e
  have f' : ((Wᶜ ∩ A).card:ℝ) + (Wᶜ ∩ Aᶜ).card = l := by exact_mod_cast f
  linarith

/-- A quadratic in the size of the intersection that always vanishes at
one hit or two hits. The three weights work simultaneously for every edge. -/
theorem avoiding (n : ℕ) (hk : 2 ≤ k) :
    ∃ U α β : ℝ, ∀ (e W : Finset (Fin n)), e.card = 2 → W.card = k →
      U * score (twoClass eᶜ α β) W = if e ⊆ Wᶜ then 1 else 0 := by
  let z : ℝ := k
  have hk' : 1 < z := by unfold z; exact_mod_cast (show 1 < k by omega)
  let a := (z-1)*(z-2)/2
  let b := 2-z
  have poly (x : ℝ) : raw a b (1/2) x = (1-(z-x))*(2-(z-x))/2 := by
    dsimp [raw,a,b]
    ring
  have hp : 0 < raw a b (1/2) z := by rw [poly]; norm_num
  obtain ⟨U,α,β,_,r⟩ := represent hk' hp
  refine ⟨U,α,β,?_⟩
  intro e W he hw
  unfold score twoClass
  rw [McKayReflection.profile_score,hw,← r,poly]
  have hd : e ⊆ Wᶜ ↔ (W ∩ e).card = 0 := by
    rw [subset_compl_iff_disjoint_left,disjoint_iff_inter_eq_empty,card_eq_zero]
  have hs := inter_split e W
  rw [hw,add_comm] at hs
  have ht : z - ((W ∩ eᶜ).card : ℝ) = (W ∩ e).card := by
    apply sub_eq_iff_eq_add.mpr
    dsimp [z]
    rw [add_comm]
    exact_mod_cast hs.symm
  simp only [ht,hd]
  have ge := (card_le_card (inter_subset_right : W ∩ e ⊆ e)).trans he.le
  interval_cases h : (W ∩ e).card <;> norm_num

theorem reflect_weights (hk : 2 ≤ k) (w : Weight n) :
    ∃ z : Weight n, ∀ W : Finset (Fin n), W.card = k → score z W = score w Wᶜ := by
  obtain ⟨U,α,β,h⟩ := avoiding n hk
  let E := (univ : Finset (Fin n)).powersetCard 2
  let z (f : Finset (Fin n)) := ∑ e ∈ E, w e * (U * twoClass eᶜ α β f)
  refine ⟨z,?_⟩
  intro W hw
  have hs : (Wᶜ).powersetCard 2 = E.filter (· ⊆ Wᶜ) := by
    ext e; simp [E,and_comm]
  unfold score at h ⊢
  dsimp [z]
  rw [sum_comm,hs,sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [← mul_sum,← mul_sum,h e W (mem_powersetCard.mp he).2 hw]
  split <;> simp

theorem reflect_avg (e : n = k + l) (f : Weight n) :
    avg (Fin n) k (fun W => f Wᶜ) = avg (Fin n) l f := by
  have hc : (samples (Fin n) k).card = (samples (Fin n) l).card := by
    simp only [samples,card_powersetCard,card_univ,Fintype.card_fin]
    calc
      _ = n.choose (n-k) := (Nat.choose_symm (by omega : k ≤ n)).symm
      _ = _ := by rw [show n-k=l by omega]
  change (∑ W ∈ samples (Fin n) k, f Wᶜ) / _ = (∑ W ∈ samples (Fin n) l, f W) / _
  rw [hc]
  congr 1
  refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp)
    (fun _ _ => rfl)
  · intro t ht
    simp [samples,card_compl,(mem_powersetCard.mp ht).2,show n-k=l by omega]
  · intro t ht
    simp [samples,card_compl,(mem_powersetCard.mp ht).2,show n-l=k by omega]

theorem same_avg (f g : Weight n)
    (h : ∀ W : Finset (Fin n), W.card = k → f W = g W) :
    avg (Fin n) k f = avg (Fin n) k g := by
  change (∑ W ∈ samples (Fin n) k, f W) / _ = (∑ W ∈ samples (Fin n) k, g W) / _
  exact congrArg (· / ((samples (Fin n) k).card:ℝ))
    (sum_congr rfl fun W hw => h W (mem_powersetCard.mp hw).2)

def testShape (A : Finset (Fin n)) (a b d : ℝ) (W : Finset (Fin n)) :=
  raw a b d (W ∩ A).card

theorem shape_direct (A : Finset (Fin n)) {a b d : ℝ}
    (hk : 2 ≤ k) (h : 0 < raw a b d k) :
    ∃ U α β : ℝ, 0 < U ∧ ∀ W : Finset (Fin n), W.card = k →
      testShape A a b d W = U * score (twoClass A α β) W := by
  have hh : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  obtain ⟨U,α,β,hU,q⟩ := represent hh h
  refine ⟨U,α,β,hU,?_⟩
  intro W hW
  unfold testShape score twoClass
  rw [McKayReflection.profile_score,hW,← q]

theorem shape_flip (A : Finset (Fin n)) {a b d : ℝ}
    (hl : 2 ≤ l) (h : 0 < raw a b d A.card) :
    ∃ U α β : ℝ, 0 < U ∧ ∀ W : Finset (Fin n), (Wᶜ).card = l →
      testShape A a b d W = U * score (twoClass Aᶜ α β) Wᶜ := by
  let z := (A.card:ℝ)-l
  let u := raw a b d z
  let t := b+2*d*z
  have eq (x : ℝ) : raw a b d (z+x) = raw u t d x := by
    dsimp [raw,u,t]
    ring
  have pos : 0 < raw u t d l := by
    rw [← eq,show z+l=(A.card:ℝ) by dsimp [z]; ring]
    exact h
  have hl' : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  obtain ⟨U,α,β,hU,q⟩ := represent hl' pos
  refine ⟨U,α,β,hU,?_⟩
  intro W hw
  unfold testShape score twoClass
  rw [McKayReflection.profile_score,hw,← q,overlap A W hw]
  exact eq _

theorem shape_eq {A : Finset (Fin n)} {a b d U α β : ℝ}
    (hz : ∀ W : Finset (Fin n), W.card = k →
      testShape A a b d W = U * score (twoClass A α β) W) (r : ℕ) :
    avg (Fin n) k (fun W => testShape A a b d W ^ r) =
      U^r * moment k r (twoClass A α β) / (samples (Fin n) k).card := by
  change (∑ W ∈ samples (Fin n) k, testShape A a b d W ^ r) / _ = _
  unfold moment
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro W hW
  rw [hz W (mem_powersetCard.mp hW).2, mul_pow]
  rfl

theorem reflected_shape_eq {A : Finset (Fin n)} {a b d U α β : ℝ}
    (e : n = k+l)
    (hz : ∀ W : Finset (Fin n), (Wᶜ).card = l →
      testShape A a b d W = U * score (twoClass Aᶜ α β) Wᶜ) (r : ℕ) :
    avg (Fin n) k (fun W => testShape A a b d W ^ r) =
      U^r * moment l r (twoClass Aᶜ α β) / (samples (Fin n) l).card := by
  let f : Weight n := fun W => (U * score (twoClass Aᶜ α β) W)^r
  rw [same_avg _ (fun W => f Wᶜ) (k:=k),reflect_avg e f]
  · change (∑ W ∈ samples (Fin n) l, (U * score (twoClass Aᶜ α β) W)^r) / _ = _
    simp only [mul_pow]
    unfold moment
    rw [Finset.mul_sum]
    rfl
  · intro W hW
    rw [hz W (by simp [card_compl,hW,show n-k=l by omega])]

namespace Chambers

def Witness (n k : ℕ) (L : ℝ) : Prop :=
  ∃ (A : Finset (Fin n)) (a b d : ℝ),
    0 < raw a b d k ∧ 0 < raw a b d A.card ∧
    0 < energy (avg (Fin n) k) (testShape A a b d) ∧
    L * (energy (avg (Fin n) k) (testShape A a b d))^2 ≤
      quartic (avg (Fin n) k) (testShape A a b d)

end Chambers
end
end SliceGap
noncomputable section
namespace MarkTrace
namespace Plain


def moment (N k s : ℕ) (a b c : ℝ) : ℕ → ℕ → ℝ
  | 0, j => (s.choose j : ℝ)*k.choose j / (N.choose j : ℝ)
  | r+1, j =>
    (a+b*j+c*j*(j-1))*moment N k s a b c r j +
    (j+1:ℝ)*(b+2*c*j)*moment N k s a b c r (j+1) +
    (j+1:ℝ)*(j+2:ℝ)*c*moment N k s a b c r (j+2)

open SliceGap

def Attains (N k s : ℕ) (L : ℝ) : Prop :=
  s ≤ N ∧ ∃ a b c : ℝ, 0 < raw a b c k ∧ 0 < raw a b c s ∧
    0 < moment N k s a b c 2 0 ∧
    L*(moment N k s a b c 2 0)^2 ≤ moment N k s a b c 4 0

end Plain

end MarkTrace
end
noncomputable section
namespace MarkTrace
open Finset

namespace Plain
variable {N : ℕ} (A : Finset (Fin N))

def basis (j m : ℕ) : ℝ := m.choose j

lemma triple (j m : ℕ) :
    basis j m * ((m:ℝ)-j) = basis (j+1) m * (j+1:ℝ) := by
  rcases le_or_gt j m with h|h
  · unfold basis
    rw [← Nat.cast_sub h, ← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.choose_succ_right_eq]
  · simp [basis,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show m < j+1 by omega)]

lemma step (a b c : ℝ) (j m : ℕ) :
    basis j m * (a+b*m+c*m*(m-1)) =
      (a+b*j+c*j*(j-1))*basis j m +
      (j+1:ℝ)*(b+2*c*j)*basis (j+1) m +
      (j+1:ℝ)*(j+2:ℝ)*c*basis (j+2) m := by
  have h := triple (j+1) m
  rw [Nat.cast_add_one] at h
  linear_combination (b+c*((m:ℝ)+j-1)) * triple j m + c*(j+1)*h

lemma count_basis (k j : ℕ) (h : j ≤ k) :
    (∑ W ∈ univ.powersetCard k, basis j (W ∩ A).card) =
      (A.card.choose j : ℝ) * (N-j).choose (k-j) := by
  have e (W : Finset (Fin N)) :
      basis j (W ∩ A).card =
      ∑ S ∈ A.powersetCard j, (if S ⊆ W then (1:ℝ) else 0) := by
    have e : (A.powersetCard j).filter (fun S => S ⊆ W) = (W ∩ A).powersetCard j := by
      ext S
      simp only [mem_filter,mem_powersetCard,subset_inter_iff]
      tauto
    rw [← sum_filter,e,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
    rfl
  simp only [e]
  rw [sum_comm]
  have t (S : Finset (Fin N)) (hS : S ∈ A.powersetCard j) :
      (∑ W ∈ univ.powersetCard k, if S ⊆ W then (1:ℝ) else 0) =
      ((N-j).choose (k-j) : ℝ) := by
    have hs := (mem_powersetCard.mp hS).2
    rw [← sum_filter,sum_const,card_filter_powersetCard_subset S univ k (subset_univ _) (by omega),
      hs,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl t,sum_const,card_powersetCard,nsmul_eq_mul]

lemma average_basis (k j : ℕ) (hk : k ≤ N) :
    (∑ W ∈ univ.powersetCard k, basis j (W ∩ A).card) / (N.choose k : ℝ) =
      (A.card.choose j : ℝ) * k.choose j / (N.choose j : ℝ) := by
  rcases le_or_gt j k with h|h
  · rw [count_basis A k j h]
    have d : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have d' : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (h.trans hk)).ne'
    apply (div_eq_div_iff d d').mpr
    have z : (N.choose k:ℝ) * k.choose j = (N.choose j : ℝ)*(N-j).choose (k-j) := by
      exact_mod_cast Nat.choose_mul h
    linear_combination -(A.card.choose j:ℝ)*z
  · have t (W : Finset (Fin N)) (hW : W ∈ univ.powersetCard k) :
        basis j (W ∩ A).card = 0 := by
      have e : (W ∩ A).card ≤ W.card := card_le_card inter_subset_left
      have e' := (mem_powersetCard.mp hW).2
      simp [basis,Nat.choose_eq_zero_of_lt (show (W ∩ A).card < j by omega)]
    simp only [sum_eq_zero t,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,zero_div]

lemma raw_moment (a b c : ℝ) (k r j : ℕ) (hk : k ≤ N) :
    let m := fun W : Finset (Fin N) => (W ∩ A).card
    (∑ W ∈ univ.powersetCard k, basis j (m W) *
      (a+b*(m W)+c*(m W)*((m W:ℝ)-1))^r) / (N.choose k : ℝ) =
      moment N k A.card a b c r j := by
  intro m
  induction r generalizing j with
  | zero =>
    simp only [pow_zero,mul_one,moment]
    exact average_basis A k j hk
  | succ r ih =>
    rw [moment,← ih,← ih,← ih,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
      ← add_div,← add_div,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro W _
    rw [pow_succ']
    linear_combination (a+b*(m W)+c*(m W)*((m W:ℝ)-1))^r * step a b c j (m W)

end Plain
end MarkTrace
end
noncomputable section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers
variable {N k s : ℕ} {L : ℝ}

namespace Plain
lemma shape_moment (A : Finset (Fin N)) (a b c : ℝ) (r : ℕ) (hk : k ≤ N) :
    avg (Fin N) k (fun W => testShape A a b c W ^ r) =
      moment N k A.card a b c r 0 := by
  change (∑ W ∈ samples (Fin N) k, testShape A a b c W ^ r) /
    ((samples (Fin N) k).card : ℝ) = _
  unfold samples
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  simpa only [testShape,raw,basis,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    raw_moment A a b c k r 0 hk

lemma Attains.witness (h : Attains N k s L) (hk : k ≤ N) : Witness N k L := by
  obtain ⟨hs,a,b,c,h₁,h₂,he,hq⟩ := h
  obtain ⟨A,_,e⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin N))) (n:=s) (by simpa using hs)
  refine ⟨A,a,b,c,h₁,by rw [e];exact h₂,?_,?_⟩
  · unfold energy
    rw [shape_moment A a b c 2 hk,e]
    exact he
  · unfold energy quartic
    rw [shape_moment A a b c 2 hk,shape_moment A a b c 4 hk,e]
    exact hq

end Plain

end MarkTrace
end
noncomputable section
namespace MarkTrace
open Finset SliceGap SliceGap.Chambers OMA.S_mo_506044
variable {N k j l : ℕ} {L : ℝ}

def Guarantee (N k : ℕ) (L : ℝ) : Prop :=
  ∀ w : Weight N, quartic (avg (Fin N) k) (SliceGap.score w) ≤
    L * energy (avg (Fin N) k) (SliceGap.score w)^2

theorem Guarantee.reflect (h : Guarantee N k L) (hk : 2 ≤ k) (e : N = k+l) :
    Guarantee N l L := by
  intro w
  obtain ⟨z,hz⟩ := reflect_weights hk w
  have q (d : ℕ) : avg (Fin N) k (fun W => SliceGap.score z W ^ d) =
      avg (Fin N) l (fun W => SliceGap.score w W ^ d) := by
    rw [← reflect_avg e]
    apply same_avg
    intro W hW
    rw [hz W hW]
  have r := h z
  unfold quartic energy at r
  rw [q 2,q 4] at r
  exact r

theorem Guarantee.achieve (h : Guarantee N k L) (hk : k ≤ N)
    {A : Finset (Fin N)} {α β U : ℝ} (hu : 0 < U)
    (he : 0 < U^2 * moment k 2 (twoClass A α β) / (samples (Fin N) k).card)
    (ht : L * (U^2 * moment k 2 (twoClass A α β) / (samples (Fin N) k).card) ^ 2 ≤
      U^4 * moment k 4 (twoClass A α β) / (samples (Fin N) k).card) :
    Conclusion N k := by
  let a : ℝ := (samples (Fin N) k).card
  have hp : 0 < a := sample_pos hk
  let z := twoClass A α β
  have m : 0 < moment k 2 z := by
    change 0 < U^2 * moment k 2 z / a at he
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hp).mp he) (sq_nonneg _)
  refine ⟨A,α,β,m,?_,?_⟩
  · have lower : L / a ≤ moment k 4 z / (moment k 2 z)^2 := by
      change L * (U^2 * moment k 2 z / a)^2 ≤ U^4 * moment k 4 z / a at ht
      field_simp at ht ⊢
      nlinarith
    intro x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (sq_nonneg _))
    have hy : moment k 4 x / a ≤ L * (moment k 2 x / a)^2 := h x
    field_simp at hy ⊢
    exact hy
  · intro d hd
    exact (div_le_iff₀ (sq_pos_of_pos m)).mpr (hd z)

theorem Guarantee.both (h : Guarantee N k L) (hk : 2 ≤ k) (hl : k+2 ≤ N)
    (w : Witness N k L) : Conclusion N k ∧ Conclusion N (N-k) := by
  obtain ⟨A,a,b,d,h₁,h₂,e,t⟩ := w
  have en : N = k + (N-k) := by omega
  constructor
  · obtain ⟨U,α,β,hu,eq⟩ := shape_direct A hk h₁
    apply h.achieve (by omega) hu (A:=A) (α:=α) (β:=β)
    · rw [← shape_eq eq]; exact e
    · rw [← shape_eq eq,← shape_eq eq]; exact t
  · obtain ⟨U,α,β,hu,eq⟩ := shape_flip A (show 2 ≤ N-k by omega) h₂
    have q := reflected_shape_eq en eq
    apply (h.reflect hk en).achieve (by omega) hu (A:=Aᶜ) (α:=α) (β:=β)
    · rw [← q 2]; exact e
    · rw [← q 2,← q 4]; exact t

end MarkTrace
end

open OMA.S_mo_506044 MarkTrace SliceGap Finset

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R2.H2 := by
  unfold OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R2.H2
  dsimp only
  intro n k hk hn L r a b c h up l side
  obtain ⟨hr,endK,endR,he,hv⟩ := h
  have trial : Plain.Attains n k r L := by
    refine ⟨hr,a,b,c,endK,endR,?_,?_⟩
    · simpa only [Plain.moment] using he
    · simpa only [Plain.moment] using hv
  have bound : Guarantee n k L := by
    intro w
    simpa only [quartic,energy,avg,samples,LinearMap.coe_mk,AddHom.coe_mk,
      SliceGap.score,moment,card_powersetCard,card_univ,Fintype.card_fin] using up w
  have both := bound.both hk hn (trial.witness (by omega))
  rcases side with rfl | rfl
  · exact both.1
  · exact both.2
