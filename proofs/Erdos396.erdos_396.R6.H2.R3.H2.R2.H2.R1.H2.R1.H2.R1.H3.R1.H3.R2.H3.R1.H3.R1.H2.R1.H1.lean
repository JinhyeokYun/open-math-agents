import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Sum products on two rows first. Each ordered tuple then contributes a square. Bound the repeated-coordinate contribution and embed the injective tuples by unions of disjoint blocks. -/
namespace Energy396
open Finset
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem tangent (r : ℕ) (hr : 2 ≤ r) (he : Even r)
    (K C z : ℝ) (kp : 0 < K) (cc : 0 ≤ C) (h : 2*C ≤ K^2) :
    K^(r-1) * (z-2*K) ≤ z^r - C*z^(r-2) := by
  have ce : Even (r-2) := by
    obtain ⟨a,ha⟩ := he
    exact ⟨a-1,by omega⟩
  have aux : ∀ x : ℝ, x^(r-2) * x^2 = x^r := by
    intro x
    rw [← pow_add,Nat.sub_add_cancel hr]
  have kk : K^(r-1) * K = K^r := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  by_cases small : |z| ≤ K
  · have le : z^(r-2) ≤ K^(r-2) := by
      rw [← ce.pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) small _
    have cv : C*z^(r-2) ≤ K^(r-2)*K^2 := by
      rw [mul_comm]
      exact mul_le_mul le (by linarith) cc (by positivity)
    have neg := mul_le_mul_of_nonneg_left
      (show z-2*K ≤ -K by linarith [(le_abs_self z).trans small])
      (show 0 ≤ K^(r-1) by positivity)
    rw [aux] at cv
    rw [mul_neg, kk] at neg
    linarith [he.pow_nonneg z]
  have ls : K^2 ≤ z^2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ kp.le (le_of_not_ge small) _
  have non := mul_le_mul_of_nonneg_left (show 2*C ≤ z^2 by linarith)
    (ce.pow_nonneg z)
  rw [aux] at non
  by_cases neg : z ≤ 2*K
  · have up := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ K^(r-1) by positivity) (sub_nonpos.mpr neg)
    linarith [he.pow_nonneg z]
  have pp : 0 ≤ z := by linarith
  have comp := pow_le_pow_left₀ kp.le (show K ≤ z by linarith) (r-2)
  have tt := mul_le_mul comp (show 2*K ≤ z by linarith) (by positivity) (by positivity)
  have lt := mul_le_mul_of_nonneg_right tt pp
  rw [show r-1 = r-2 + 1 by omega,pow_succ]
  linarith [aux z,show 0 ≤ K^(r-2)*K^2 by positivity]

end Energy396

namespace Energy396
open Finset
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem row_lower (X L r : ℕ) (x : ℕ → ℕ → ℝ) (η K : ℝ)
    (ep : 0 < η) (kp : 0 < K) (ke : K = η^2*(L:ℝ)/3)
    (high : ∀ i < L, η*X ≤ ∑ n ∈ range X, x n i)
    (hr : 2 ≤ r) (he : Even r) (lc : 2*(r:ℝ)^2*(L:ℝ) ≤ K^2) :
    K^r * (X:ℝ)^2 ≤
      ∑ n ∈ range X, ∑ m ∈ range X,
        let z := ∑ a : Fin L, x n a.val * x m a.val
        z^r - (r:ℝ)^2*L*z^(r-2) := by
  let z (n m : ℕ) := ∑ a : Fin L, x n a.val * x m a.val
  have big : 3*K*(X:ℝ)^2 ≤ ∑ n ∈ range X, ∑ m ∈ range X, z n m := by
    calc
      _ = ∑ _j : Fin L, (η*X)^2 := by simp; rw [ke]; ring
      _ ≤ ∑ j : Fin L, (∑ n ∈ range X, x n j.val)^2 := by
        exact sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) (high j.val j.isLt) 2
      _ = _ := by
        simp only [z,pow_two,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => mul_comm _ _
  trans ∑ n ∈ range X, ∑ m ∈ range X, K^(r-1)*(z n m-2*K)
  · simp only [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hk : K^r = K^(r-1)*K := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
    rw [hk]
    nlinarith only [mul_le_mul_of_nonneg_left big (show 0 ≤ K^(r-1) by positivity)]
  exact sum_le_sum fun n _ => sum_le_sum fun m _ => tangent r hr he K _ (z n m) kp
      (by positivity) (by rwa [← mul_assoc])

end Energy396

namespace Energy396
open Finset
open scoped Classical

noncomputable def power (X : ℕ) {L r : ℕ} (x : ℕ → ℕ → ℝ) (v : Fin r → Fin L) : ℝ :=
  (∑ n ∈ range X, ∏ i, x n (v i).val)^2

set_option maxHeartbeats 1500000 in
theorem bilinear (X L r : ℕ) (x : ℕ → ℕ → ℝ) (W : Fin r → Fin L → ℝ) :
    (∑ v : Fin r → Fin L, power X x v * ∏ i, W i (v i)) =
      ∑ n ∈ range X, ∑ m ∈ range X,
        ∏ i, ∑ j : Fin L, x n j.val * x m j.val * W i j := by
  simp only [power, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [prod_univ_sum]
  simp only [Fintype.piFinset_univ, prod_mul_distrib]
  exact sum_congr rfl fun v _ => by rw [mul_comm (∏ i, x m (v i).val)]

set_option maxHeartbeats 1500000 in
theorem free (X L r : ℕ) (x : ℕ → ℕ → ℝ) :
    (∑ v : Fin r → Fin L, power X x v) =
      ∑ n ∈ range X, ∑ m ∈ range X,
        (∑ j : Fin L, x n j.val * x m j.val)^r := by
  simpa using bilinear X L r x (fun _ _ => 1)

set_option maxHeartbeats 1500000 in
theorem fixed (X L r : ℕ) (x : ℕ → ℕ → ℝ) (i j : Fin r) (ij : i ≠ j) (l : Fin L) :
    (∑ v : Fin r → Fin L, if v i = l ∧ v j = l then power X x v else 0) =
      ∑ n ∈ range X, ∑ m ∈ range X,
        (x n l.val * x m l.val)^2 * (∑ a : Fin L, x n a.val * x m a.val)^(r-2) := by
  let S : Finset (Fin r) := {i,j}
  have sc : S.card = 2 := by simp [S,ij]
  let W (a : Fin r) (b : Fin L) : ℝ := if a ∈ S then if b = l then 1 else 0 else 1
  trans ∑ v : Fin r → Fin L, power X x v * ∏ i, W i (v i)
  · refine sum_congr rfl fun v _ => ?_
    unfold W
    rw [prod_ite, filter_mem_eq_inter, univ_inter]
    by_cases hi : v i = l <;> by_cases hj : v j = l <;> simp [S,ij,hi,hj]
  rw [bilinear]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  let f (a : Fin L) := x n a.val * x m a.val
  have e (a : Fin r) : (∑ b : Fin L, x n b.val * x m b.val * W a b) =
      if a ∈ S then f l else ∑ b, f b := by
    by_cases ha : a ∈ S <;> simp [W,f,ha]
  simp_rw [e]
  rw [prod_ite]
  have hc : (univ.filter (fun a : Fin r => a ∉ S)).card = r-2 := by
    rw [filter_not,filter_mem_eq_inter,univ_inter,card_sdiff_of_subset (subset_univ S)]
    simp [sc]
  rw [prod_const, prod_const, hc, filter_mem_eq_inter, univ_inter, sc]

end Energy396

namespace Energy396
open Finset
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem remove_repeats (X L r : ℕ) (x : ℕ → ℕ → ℝ)
    (hb : ∀ n i, |x n i| ≤ 1) (he : Even (r-2)) :
    (∑ n ∈ range X, ∑ m ∈ range X,
        let z := ∑ a : Fin L, x n a.val * x m a.val
        z^r - (r:ℝ)^2*L*z^(r-2)) ≤
      ∑ v : Fin r → Fin L, if Function.Injective v then power X x v else 0 := by
  let z (n m : ℕ) := ∑ a : Fin L, x n a.val * x m a.val
  let A := ∑ n ∈ range X, ∑ m ∈ range X, (z n m)^(r-2)
  have ap : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => he.pow_nonneg _
  let D (i j : Fin r) (v : Fin r → Fin L) : ℝ :=
    if i ≠ j ∧ v i = v j then power X x v else 0
  have dn (i j : Fin r) (v : Fin r → Fin L) : 0 ≤ D i j v := by
    unfold D power
    split <;> positivity
  have bound (i j : Fin r) : ∑ v, D i j v ≤ (L:ℝ)*A := by
    by_cases eq : i = j
    · simp only [D,eq,ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
      positivity
    have exact_sum (v : Fin r → Fin L) : D i j v =
        ∑ l : Fin L, if v i = l ∧ v j = l then power X x v else 0 := by
      rw [sum_eq_single (v i)]
      · simp [D,eq,eq_comm]
      · intro l _ hn
        simp [Ne.symm hn]
      · simp
    simp_rw [exact_sum]
    rw [sum_comm]
    trans ∑ _l : Fin L, A
    · refine sum_le_sum fun l _ => ?_
      rw [fixed X L r x i j eq l]
      refine sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
      have b : |x n l.val * x m l.val| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (hb n l.val) (hb m l.val) (abs_nonneg _) zero_le_one
      exact mul_le_of_le_one_left (he.pow_nonneg _) (by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) b)
    simp
  have all : (∑ v : Fin r → Fin L, power X x v) ≤
      (∑ v : Fin r → Fin L, if Function.Injective v then power X x v else 0) +
      ∑ v, ∑ i, ∑ j, D i j v := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => dn _ _ _)
    next hn =>
      unfold Function.Injective at hn
      push Not at hn
      obtain ⟨i,j,hv,ij⟩ := hn
      rw [zero_add]
      calc
        _ = D i j v := by simp [D,ij,hv]
        _ ≤ ∑ a, D i a v := single_le_sum (fun a _ => dn i a v) (mem_univ j)
        _ ≤ _ := single_le_sum (fun a _ => sum_nonneg fun b _ => dn a b v) (mem_univ i)
  have loss : (∑ v, ∑ i, ∑ j, D i j v) ≤ (r:ℝ)^2 * L * A := by
    rw [sum_comm]
    trans ∑ _i : Fin r, ∑ _j : Fin r, (L:ℝ)*A
    · refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => bound i j
    simp
    ring_nf
    exact le_rfl
  rw [free] at all
  change (∑ n ∈ range X, ∑ m ∈ range X,
      ((z n m)^r - (r:ℝ)^2*L*(z n m)^(r-2))) ≤ _
  simp only [sum_sub_distrib, ← mul_sum]
  apply sub_le_iff_le_add.mpr
  exact all.trans (add_le_add le_rfl loss)

end Energy396

namespace Energy396
open Finset
open scoped Classical

theorem embed (X B L H r : ℕ) (S : Finset ℕ) (hs : S ⊆ range B)
    (hne : S.Nonempty) (hh : B*L ≤ H) (f : ℕ → ℕ → ℝ) :
    (∑ U ∈ (range L).powersetCard r, (∑ n ∈ range X, ∏ i ∈ U, ∏ a ∈ S, f n (B*i+a))^2) ≤
    ∑ V ∈ (range H).powersetCard (S.card*r), (∑ n ∈ range X, ∏ b ∈ V, f n b)^2 := by
  let enc := fun p : ℕ × ℕ => B*p.1+p.2
  let blocks := fun U : Finset ℕ => (U ×ˢ S).image enc
  have sep (i j a b : ℕ) (h : i < j) (ha : a ∈ S) : B*i+a < B*j+b := by
    have aux := Nat.mul_le_mul_left B (show i+1 ≤ j from h)
    rw [Nat.mul_succ] at aux
    have := mem_range.mp (hs ha)
    omega
  have one (i j a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
      (e : B*i+a=B*j+b) : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (ne_of_lt (sep i j a b lt ha) e).elim
    · exact eq
    · exact (ne_of_lt (sep j i b a gt hb) e.symm).elim
  have inj (U : Finset ℕ) : Set.InjOn enc ↑(U ×ˢ S) := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
    change B*i+a=B*j+b at eq
    have := one i j a b (mem_product.mp hi).2 (mem_product.mp hj).2 eq
    subst j
    exact Prod.ext rfl (Nat.add_left_cancel eq)
  have recov (U : Finset ℕ) (i : ℕ) (a : ℕ) (ha : a ∈ S) :
      B*i+a ∈ blocks U ↔ i ∈ U := by
    constructor
    · intro h
      obtain ⟨⟨j,b⟩,hjb,eq⟩ := mem_image.mp h
      obtain ⟨hj,hb⟩ := mem_product.mp hjb
      exact (one j i b a hb ha eq) ▸ (show j ∈ U from hj)
    · intro h
      exact mem_image.mpr ⟨(i,a),mem_product.mpr ⟨h,ha⟩,rfl⟩
  let A := (range L).powersetCard r
  have back : Set.InjOn blocks ↑A := by
    intro U _ V _ h
    obtain ⟨a,ha⟩ := hne
    ext i
    rw [← recov U i a ha, ← recov V i a ha, h]
  have incl : A.image blocks ⊆ (range H).powersetCard (S.card*r) := by
    intro V hV
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hV
    obtain ⟨hu,hr⟩ := mem_powersetCard.mp hU
    apply mem_powersetCard.mpr
    constructor
    · intro y hy
      obtain ⟨⟨i,a⟩,hia,rfl⟩ := mem_image.mp hy
      obtain ⟨hi,ha⟩ := mem_product.mp hia
      apply mem_range.mpr
      change B*i+a < H
      exact lt_of_lt_of_le (by simpa using sep i L a 0 (mem_range.mp (hu hi)) ha) hh
    · unfold blocks
      rw [card_image_of_injOn (inj U),card_product,hr,Nat.mul_comm]
  let g := fun V : Finset ℕ => (∑ n ∈ range X, ∏ b ∈ V, f n b)^2
  refine le_trans (b := ∑ V ∈ A.image blocks, g V) ?_ ?_
  · rw [sum_image back]
    refine le_of_eq (sum_congr rfl (fun U _ => ?_))
    dsimp [g,blocks]
    congr 1
    refine sum_congr rfl (fun n _ => ?_)
    rw [prod_image (inj U),prod_product]
  · exact sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)

end Energy396

namespace Energy396
open Finset
open scoped Classical

theorem ordered (X L r : ℕ) (x : ℕ → ℕ → ℝ) :
    (∑ v : Fin r → Fin L, if Function.Injective v then
      (∑ n ∈ range X, ∏ i, x n (v i).val)^2 else 0) ≤
    (r.factorial:ℝ) * ∑ U ∈ (range L).powersetCard r,
      (∑ n ∈ range X, ∏ i ∈ U, x n i)^2 := by
  let I : Finset (Fin r → Fin L) := univ.filter Function.Injective
  let H (v:Fin r → Fin L) : Finset ℕ := univ.image (fun i => (v i).val)
  let f (U : Finset ℕ) : ℝ := (∑ n ∈ range X, ∏ i ∈ U, x n i)^2
  have inj (v:Fin r → Fin L) (hv:v∈I) : Function.Injective (fun i => (v i).val) :=
    fun _ _ e => (mem_filter.mp hv).2 (Fin.ext e)
  have maps (v) (hv:v∈I) : H v ∈ (range L).powersetCard r := by
    apply mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (v i).isLt
    · unfold H
      rw [card_image_of_injective _ (inj v hv),card_univ,Fintype.card_fin]
  have cap (U:Finset ℕ) (hu:U.card=r) :
      (I.filter (fun v => H v=U)).card ≤ r.factorial := by
    let A := I.filter (fun v => H v=U)
    let embed (v:↥A) : Fin r ↪ ↥U :=
      ⟨fun i => ⟨(v.val i).val,by
        rw [←(mem_filter.mp v.property).2]
        exact mem_image_of_mem _ (mem_univ i)⟩,
       fun _ _ e => inj _ (mem_filter.mp v.property).1 (congrArg Subtype.val e)⟩
    have one : Function.Injective embed := by
      intro v w eq
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact congrArg (fun h:Fin r ↪ ↥U => (h i).val) eq
    have h := Fintype.card_le_of_injective embed one
    rw [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin,
      hu,Nat.descFactorial_self] at h
    exact h
  rw [←sum_filter]
  calc
    _ = ∑ v∈I,f (H v) := by
      refine sum_congr rfl ?_
      intro v hv
      unfold f H
      congr 1
      exact sum_congr rfl (fun n _ => (prod_image (inj v hv).injOn).symm)
    _ = ∑ U ∈ (range L).powersetCard r, ∑ v∈I with H v=U,f U :=
      (sum_fiberwise_of_maps_to' maps f).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro U hu
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast cap U (mem_powersetCard.mp hu).2

end Energy396

namespace Energy396

theorem numeric (X m s k t : ℕ) (xp : 0  <  X) (hs : 2  ≤  s) (ek : s = k*t)
    (kp : 1  ≤  k) (km : k  ≤  m) (η : ℝ) (ep : 0  <  η) (esu : 100  ≤  (s:ℝ)*η^4) :
    let r := 2*t
    let L := s^3
    let K := η^2*(L:ℝ)/3
    2*(r:ℝ)^2*(L:ℝ)  ≤  K^2 ∧
    (r.factorial:ℝ) * ((s:ℝ)^(s/m) * (X:ℝ)^2)  <  K^r * (X:ℝ)^2 := by
  intro r L K
  have sr : (2:ℝ) ≤ s := by exact_mod_cast hs
  have sp : 1 < (s:ℝ) := by linarith only [sr]
  have tp : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at ek
    omega
  have ts : t ≤ s := by rw [ek]; exact Nat.le_mul_of_pos_left t kp
  have ub : (r:ℝ) ≤ 2*s := by
    exact_mod_cast (show r ≤ 2*s from Nat.mul_le_mul_left 2 ts)
  have lc : (L:ℝ)=(s:ℝ)^3 := by unfold L;norm_cast
  have kc : K=η^2*(s:ℝ)^3/3 := by unfold K;rw [lc]
  constructor
  · rw [lc,kc]
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)) ub 2)
      (by positivity : 0 ≤ (s:ℝ)^3)
    nlinarith only [h,mul_le_mul_of_nonneg_right esu (by positivity : 0 ≤ (s:ℝ)^5),
      show 0 ≤ (s:ℝ)^5 by positivity]
  have v : 6 ≤ η^2*(s:ℝ) := by
    by_contra! h
    have q := mul_self_lt_mul_self (by positivity : 0 ≤ η^2*(s:ℝ)) h
    nlinarith only [q,mul_le_mul_of_nonneg_right esu (show 0 ≤ (s:ℝ) by positivity),sr]
  have low : (r:ℝ)*s ≤ K := by
    rw [kc]
    nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (s:ℝ)),
      mul_le_mul_of_nonneg_right ub (show 0 ≤ (s:ℝ) by positivity)]
  have st : s/m ≤ t := by
    have h := Nat.mul_le_mul_right t km
    have h' := Nat.mul_div_le s m
    by_contra! bad
    have gt := Nat.mul_lt_mul_of_pos_left bad (by omega : 0 < m)
    nlinarith only [h,h',gt,ek]
  have sm : s/m < r := by unfold r;omega
  have rf : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have rp : 0 < r := by unfold r;omega
  rw [←mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity : 0 < (X:ℝ)^2)
  calc
    _  ≤  (r:ℝ)^r*(s:ℝ)^(s/m) := mul_le_mul_of_nonneg_right rf (by positivity)
    _  <  (r:ℝ)^r*(s:ℝ)^r :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ sp sm) (by positivity)
    _ = ((r:ℝ)*s)^r := (mul_pow _ _ _).symm
    _  ≤  K^r := pow_le_pow_left₀ (by positivity) low _

end Energy396

namespace Energy396
open Finset
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem amplify : ∀ (X B m s : ℕ) (S : Finset ℕ) (η : ℝ) (f : ℕ → ℕ → ℝ),
  0 < X → 2 ≤ s → B ≤ s → m.factorial ∣ s →
  S ⊆ range B → S.Nonempty → S.card ≤ m →
  0 < η → 100 ≤ (s:ℝ)*η^4 →
  (∀ n a, |f n a| ≤ 1) →
  (∀ i < s^3, η*X ≤ ∑ n ∈ range X, ∏ a ∈ S, f n (B*i+a)) →
    (s:ℝ)^(s/m) * (X:ℝ)^2 <
      ∑ U ∈ (range (s^4)).powersetCard (2*s), (∑ n ∈ range X, ∏ a ∈ U, f n a)^2 := by
  intro X B m s S η f xp hs bs fs sub ne km ep esu hb hi
  have kp : 1 ≤ S.card := card_pos.mpr ne
  obtain ⟨t,ek⟩ := dvd_trans (Nat.dvd_factorial kp km) fs
  have tp : 0 < t := by
    by_contra! ht
    rw [show t = 0 by omega, mul_zero] at ek
    omega
  let r := 2*t
  let L := s^3
  let K := η^2*(L:ℝ)/3
  have kr : S.card * r = 2*s := by unfold r; rw [ek]; ring
  have hr : 2 ≤ r := by unfold r; omega
  have he : Even r := ⟨t, two_mul t⟩
  have he' : Even (r-2) := ⟨t-1, by unfold r; omega⟩
  have lp : 0 < L := pow_pos (by omega) _
  have pos : 0 < K := by unfold K; positivity
  obtain ⟨lc,lt⟩ := numeric X m s S.card t xp hs ek kp km η ep esu
  let x (n i : ℕ) := ∏ a ∈ S, f n (B*i+a)
  have xb (n i : ℕ) : |x n i| ≤ 1 := by
    unfold x
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)
  have low := row_lower X L r x η K ep pos rfl hi hr he lc
  have good := low.trans (remove_repeats X L r x xb he')
  have high := good.trans (ordered X L r x)
  have fit : B*L ≤ s^4 := by
    rw [show s^4 = s*L by unfold L; ring]
    exact Nat.mul_le_mul_right L bs
  have ins := embed X B L (s^4) r S sub ne fit f
  rw [kr] at ins
  by_contra! bad
  exact (not_le_of_gt lt) (high.trans (mul_le_mul_of_nonneg_left (ins.trans bad) (by positivity)))

end Energy396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.H1 := Energy396.amplify
