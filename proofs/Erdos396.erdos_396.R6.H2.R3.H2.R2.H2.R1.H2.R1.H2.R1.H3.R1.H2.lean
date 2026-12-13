import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/- The finite spacing argument from our earlier PR 277906 is used here
   as an internal lemma for a bounded-order sampling result. -/
namespace Spacing396
open Finset

private theorem translate (F : ℕ → ℝ) (hF : ∀ n, |F n| ≤ 1) (T d : ℕ) :
    |(∑ t ∈ range T, F (t+d)) - ∑ t ∈ range T, F t| ≤ 2 * (d:ℝ) := by
  have aux (b : ℕ) : |∑ t ∈ range d, F (b+t)| ≤ (d:ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s := range d) (fun t _ => hF (b+t))
  have e := sum_range_add F T d
  rw [add_comm T d, sum_range_add] at e
  have he : (∑ t ∈ range T, F (t+d)) - ∑ t ∈ range T, F t =
      (∑ t ∈ range d, F (T+t)) - ∑ t ∈ range d, F t := by
    simp_rw [add_comm _ d]
    linarith
  rw [he]
  apply (abs_sub ..).trans
  have h := aux 0
  simp only [zero_add] at h
  linarith [aux T]

private theorem energy (g : ℕ → ℝ) (q T K : ℕ) (S : Finset ℕ)
    (hg : ∀ n, |g n| ≤ 1) (hk : 0 < K) (hs : S.card = K)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ n ∈ range (2*q*T), g (n+q*i) * g (n+q*j)) ≤ (T:ℝ) / K) :
    ∑ n ∈ range (2*q*T), (∑ i ∈ S, g (n+q*i))^2 ≤ ((2:ℝ)*q+1)*K*T := by
  let u (n i : ℕ) := g (n+q*i)
  have cost (i : ℕ) (hi : i ∈ S) :
      (∑ j ∈ S, ∑ n ∈ range (2*q*T), u n i * u n j) ≤ 2*(q:ℝ)*T + T := by
    calc
      _ ≤ ∑ j ∈ S, ((if i = j then 2*(q:ℝ)*T else 0) + (T:ℝ)/K) := by
        refine sum_le_sum fun j hj => ?_
        by_cases he : i = j
        · subst j
          rw [if_pos rfl]
          refine le_add_of_le_of_nonneg ?_ (by positivity)
          calc
            _ ≤ ∑ _n ∈ range (2*q*T), (1:ℝ) := by
              refine sum_le_sum fun n _ => ?_
              have h : |u n i| ≤ 1 := hg _
              nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
            _ = _ := by simp
        · rw [if_neg he, zero_add]
          exact pairs i hi j hj he
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ hi, sum_const, nsmul_eq_mul, hs]
        have hk' : (K:ℝ) ≠ 0 := by positivity
        field_simp
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ n ∈ range (2*q*T), u n i * u n j := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _i ∈ S, (2*(q:ℝ)*T+T) := sum_le_sum cost
    _ = _ := by rw [sum_const,nsmul_eq_mul,hs]; ring

theorem spacing (g : ℕ → ℝ) (q a T R K : ℕ) (S : Finset ℕ)
    (hg : ∀ n, |g n| ≤ 1) (hq : 0 < q) (ha : a + 1 ≤ T) (hk : 0 < K)
    (hs : S.card = K) (hr : S ⊆ range R)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ n ∈ range (2*q*T), g (n+q*i) * g (n+q*j)) ≤ (T:ℝ) / K) :
    let D := ∑ t ∈ range T, g (q*(t+1)-1-a)
    ((K:ℝ) * D)^2 ≤ 2 * ((2:ℝ)*q+1) * K * T^2 + 8 * (K * ((a:ℝ)+R))^2 := by
  intro D
  let G := fun n => ∑ i ∈ S, g (n+q*i)
  let f := fun t : ℕ => q*t+(q-1)*(a+1)
  let B := ∑ t ∈ range T, G (f t)
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
  have sub : (range T).image f ⊆ range (2*q*T) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    have h := mem_range.mp ht
    apply mem_range.mpr
    unfold f
    have u := Nat.mul_le_mul (show q-1≤q by omega) ha
    nlinarith [Nat.mul_lt_mul_of_pos_left h hq]
  have bnd : B^2 ≤ ((2:ℝ)*q+1)*K*T^2 := by
    have cs : B^2 ≤ T * ∑ t ∈ range T, G (f t)^2 := by
      simpa [B] using sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ)) (fun t => G (f t))
    have sq : (∑ t ∈ range T, G (f t)^2) ≤ ((2:ℝ)*q+1)*K*T := by
      rw [← sum_image (f := fun n => G n ^ 2) (g := f) inj.injOn]
      exact le_trans (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
        (energy g q T K S hg hk hs pairs)
    exact cs.trans ((mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ T)).trans_eq (by ring))
  have diff : |B - K*D| ≤ 2 * K * ((a:ℝ)+R) := by
    have key (i : ℕ) (hi : i ∈ S) : |(∑ t ∈ range T, g (f t+q*i)) - D| ≤ 2*((a:ℝ)+R) := by
      let F := fun t : ℕ => g (q*(t+1)-1-a)
      have same (t : ℕ) : g (f t+q*i) = F (t+(a+i)) := by
        unfold f F
        congr 1
        have : q*(t+(a+i)+1) = q*t+(q-1)*(a+1)+q*i+1+a := by
          have e := Nat.sub_add_cancel hq
          nlinarith [congrArg (fun z => z*(a+1)) e]
        omega
      simp_rw [same]
      have hi' := mem_range.mp (hr hi)
      exact (translate F (fun _ => hg _) T (a+i)).trans (by
        push_cast
        gcongr)
    unfold B G
    rw [sum_comm, ← hs, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum key).trans_eq (by
      rw [sum_const,nsmul_eq_mul]
      ring))
  have e := sq_le_sq.mpr (diff.trans (le_abs_self _))
  nlinarith [sq_nonneg (2*B-K*D)]

end Spacing396


namespace Joint396
open Finset Filter
open scoped Classical Topology
noncomputable section

lemma dilate {q : ℕ} (hq : 0 < q) : Tendsto (fun T => q*T) atTop atTop := by
  apply tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hq) tendsto_id

def smooth (u B n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ i ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+i → p^u ≤ B

def mark (u B n : ℕ) (A : Finset ℕ) : ℝ :=
  if smooth u B n A then 1 else 0

lemma mark_union (u B n : ℕ) (A C : Finset ℕ) :
    mark u B n A * mark u B n C = mark u B n (A ∪ C) := by
  have iff : smooth u B n (A ∪ C) ↔ smooth u B n A ∧ smooth u B n C := by
    simp only [smooth,mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨hA,hC⟩ i (h | h)
      · exact hA i h
      · exact hC i h
  by_cases hA : smooth u B n A <;> by_cases hC : smooth u B n C <;> simp [mark,iff,hA,hC]

end
end Joint396

namespace Joint396
open Finset Filter
open scoped Classical Topology

private lemma small_of_square {D K T b c ε : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hε : 0 < ε) (hb : 2*b < K*ε^2) (hc : 2*c < T^2*ε^2)
    (h : (K*D)^2 ≤ b*K*T^2 + K^2*c) : |D/T| < ε := by
  have e : (D/T)^2 < ε^2 := by
    rw [div_pow,div_lt_iff₀ (show 0 < T^2 by positivity)]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ K^2)
    have b' := mul_lt_mul_of_pos_right hb (show 0 < K*T^2 by positivity)
    have c' := mul_lt_mul_of_pos_right hc (show 0 < K^2 by positivity)
    linarith only [b',c',h]
  by_contra! hh
  exact e.not_ge (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le hh 2)

lemma submean (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (g : ℕ → ℕ → ℝ)
    (bounded : ∀ T n, |g T n| ≤ 1)
    (cross : ∀ i j : ℕ, i ≠ j → Tendsto (fun T : ℕ =>
      (∑ n ∈ range (2*q*T), g T (n+q*(d*i)) * g T (n+q*(d*j))) / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (∑ t ∈ range T,g T (q*t)) / T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := 2 * ((2:ℝ)*q+1)
  obtain ⟨K, hk⟩ := exists_nat_gt (2*b/ε^2)
  have kp : 0 < (K:ℝ) := lt_trans (by unfold b; positivity) hk
  have kpos : 0 < K := by exact_mod_cast kp
  have hb := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hk
  let a := q-1
  let R := d*K
  let S := (range K).image fun i => d*i
  have card : S.card = K := by
    unfold S
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),card_range]
  have sub : S ⊆ range R := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd)
  have pairs : ∀ᶠ T : ℕ in atTop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ n ∈ range (2*q*T), g T (n+q*i) * g T (n+q*j)) ≤ (T:ℝ) / K := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    by_cases ne : i ≠ j
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      have h := cross a b (by rintro rfl; exact ne rfl)
      filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/K by positivity)),
        eventually_gt_atTop (0:ℕ)] with T hT ht
      intro _
      have t : (0:ℝ) < T := by exact_mod_cast ht
      have e := ((div_lt_iff₀ t).mp hT).le
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using e
    · exact Eventually.of_forall fun _ h => (ne h).elim
  let c := 8 * ((a:ℝ)+R)^2
  have grow : Tendsto (fun T : ℕ => (T:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pairs, eventually_ge_atTop (a+1),
    grow.eventually (eventually_gt_atTop (2*c/ε^2))] with T hS ha ht
  have hs := Spacing396.spacing (g T) q a T R K S (bounded T) hq ha kpos card sub hS
  have tp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : 2*c < (T:ℝ)^2*ε^2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp ht
  have eq (t : ℕ) : q*(t+1)-1-a = q*t := by
    rw [Nat.mul_succ]
    unfold a
    omega
  dsimp only at hs
  simp_rw [eq] at hs
  rw [Real.dist_eq,sub_zero]
  refine small_of_square kp tp hε hb hc ?_
  unfold b c
  convert hs using 1
  ring

def offsets (A : Finset ℕ) (s : ℕ) := A.image fun a => s+a

lemma mark_offset (u T n s : ℕ) (A : Finset ℕ) :
    mark u T (n+s) A = mark u T n (offsets A s) := by
  have iff : smooth u T (n+s) A ↔ smooth u T n (offsets A s) := by
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [show n+1+(s+j)=n+s+1+j by omega]
      exact h j hj
    · intro h i hi
      rw [show n+s+1+i=n+1+(s+i) by omega]
      exact h _ (mem_image_of_mem _ hi)
  simp only [mark,iff]

def PatternLaw (u K : ℕ) (d : ℝ) : Prop := ∀ A : Finset ℕ, A.card ≤ K → Tendsto (fun T : ℕ =>
    (∑ n ∈ range T, mark u T n A) / T) atTop (𝓝 (d^A.card))

lemma pattern_ap {u : ℕ} {d : ℝ} {K : ℕ} (law : PatternLaw u K d) (A : Finset ℕ) (bound : 2*A.card ≤ K)
    (q : ℕ) (hq : 0 < q) :
    Tendsto (fun T : ℕ => (∑ n ∈ range T, mark u (2*q*T) (q*n) A) / T)
      atTop (𝓝 (d^A.card)) := by
  let L := A.sup id + 1
  let m := d^A.card
  let g (T n : ℕ) := mark u (2*q*T) n A - m
  have bd (T n : ℕ) : 0 ≤ mark u T n A ∧ mark u T n A ≤ 1 := by
    unfold mark
    split <;> norm_num
  have lo : 0 ≤ m := ge_of_tendsto (law A (by omega)) (Eventually.of_forall fun T =>
    div_nonneg (sum_nonneg fun n _ => (bd T n).1) (by positivity))
  have hi : m ≤ 1 := le_of_tendsto (law A (by omega)) (Eventually.of_forall fun T =>
    div_le_one_of_le₀ ((sum_le_sum (s:=range T) fun n _ => (bd T n).2).trans_eq (by simp))
      (by positivity))
  have bg (T n : ℕ) : |g T n| ≤ 1 := by
    rw [abs_le]
    unfold g
    constructor <;> linarith [(bd (2*q*T) n).1,(bd (2*q*T) n).2]
  have mean (B : Finset ℕ) (bK : B.card ≤ K) : Tendsto
      (fun T : ℕ => (∑ n ∈ range (2*q*T), mark u (2*q*T) n B)/T)
      atTop (𝓝 (((2*q:ℕ):ℝ)*d^B.card)) := by
    refine (((law B bK).comp (dilate (by positivity : 0 < 2*q))).const_mul ((2*q:ℕ):ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    simp only [Function.comp_apply,Nat.cast_mul]
    field_simp
  have sep (i j : ℕ) (ij : i < j) :
      Disjoint (offsets A (q*(L*i))) (offsets A (q*(L*j))) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨a,ha,h⟩ := mem_image.mp hn
    obtain ⟨b,hb,h'⟩ := mem_image.mp hn'
    have inc := Nat.mul_le_mul_left (q*L) ij
    rw [Nat.mul_succ,mul_assoc,mul_assoc] at inc
    have big : a < L := Nat.lt_succ_of_le (show a ≤ A.sup id from le_sup (f:=id) ha)
    have qb := Nat.le_mul_of_pos_left L hq
    omega
  have cross (i j : ℕ) (ne : i ≠ j) : Tendsto (fun T : ℕ =>
      (∑ n ∈ range (2*q*T), g T (n+q*(L*i)) * g T (n+q*(L*j))) / T) atTop (𝓝 0) := by
    let B := offsets A (q*(L*i))
    let C := offsets A (q*(L*j))
    have b : B.card = A.card := card_image_of_injective _ (fun a a' (h : q*(L*i)+a=q*(L*i)+a') => by omega)
    have c : C.card = A.card := card_image_of_injective _ (fun a a' (h : q*(L*j)+a=q*(L*j)+a') => by omega)
    have dis : Disjoint B C := (lt_or_gt_of_ne ne).elim (sep i j) (fun h => (sep j i h).symm)
    have z := (((mean (B ∪ C) (by rw [card_union_of_disjoint dis]; omega)).sub ((mean B (by omega)).mul_const m)).sub ((mean C (by omega)).mul_const m)).add
      (tendsto_const_nhds (x := ((2*q:ℕ):ℝ)*m*m))
    rw [card_union_of_disjoint dis,b,c,pow_add] at z
    have zm : (((2*q:ℕ):ℝ)*(d^A.card*d^A.card)-((2*q:ℕ):ℝ)*d^A.card*m-
        ((2*q:ℕ):ℝ)*d^A.card*m+((2*q:ℕ):ℝ)*m*m) = 0 := by unfold m; ring
    rw [zm] at z
    refine z.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    have e (n : ℕ) : g T (n+q*(L*i)) * g T (n+q*(L*j)) =
        mark u (2*q*T) n (B ∪ C) - mark u (2*q*T) n B * m -
          mark u (2*q*T) n C * m + m*m := by
      unfold g B C
      rw [mark_offset,mark_offset,←mark_union]
      ring
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,
      sum_const,card_range,nsmul_eq_mul]
    simp only [Nat.cast_mul]
    field_simp
  have h := submean q L hq (Nat.succ_pos _) g bg cross
  have z := h.add (tendsto_const_nhds (x:=m))
  rw [zero_add] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  unfold g
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  field_simp
  ring


end Joint396

namespace Joint396
open Finset Filter
open scoped Classical Topology

private lemma floor_pair (T Q : ℕ) (hq : 0 < Q) (ht : Q ≤ T) :
    T ≤ 2*Q*(T/Q) := by
  have hp : 1 ≤ T/Q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using ht)
  have e := Nat.lt_mul_div_succ T hq
  rw [Nat.mul_succ] at e
  rw [mul_assoc]
  have f : Q ≤ Q*(T/Q) := Nat.le_mul_of_pos_right _ hp
  omega

theorem sides (k u M : ℕ) (d : ℝ) (hm : k+2 ≤ M) (hd : 0 < d)
    (law : PatternLaw u (2*(k+1)) d) :
    (∀ᶠ T : ℕ in atTop, d^(k+1)*T ≤ 8*(M:ℝ)*((range T).filter fun t =>
      ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T).card) ∧
    (∀ b : ℕ, 0 < b → ∀ᶠ T : ℕ in atTop, let Y := M*T/b
      ((range Y).filter fun x => ∀ p : ℕ, p.Prime → p ∣ x+1 → p^u ≤ T).card ≤ 2*d*(Y:ℝ)) := by
  have mp : 0 < M := by omega
  constructor
  · let A := (range (k+1)).image fun j => M-2-j
    have size : A.card = k+1 := by
      have inj : Set.InjOn (fun j => M-2-j) ↑(range (k+1)) := by
        intro i hi j hj eq
        have a := mem_range.mp hi
        have b := mem_range.mp hj
        change M-2-i=M-2-j at eq
        omega
      unfold A
      rw [card_image_of_injOn inj,card_range]
    have h := pattern_ap law A (by rw [size]) M mp
    rw [size] at h
    have pos : 0 < d^(k+1) := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (h.eventually (Ioi_mem_nhds (show d^(k+1)/2 < d^(k+1) by linarith)))
    filter_upwards [eventually_ge_atTop (N*(2*M)),eventually_ge_atTop (2*M)] with T ht ht'
    let X := T/(2*M)
    have hq : 0 < 2*M := by omega
    have xp : 0 < X := Nat.div_pos ht' hq
    have tx : (T:ℝ) ≤ 2*(2*(M:ℝ))*X := by exact_mod_cast floor_pair T (2*M) hq ht'
    have bound : 2*M*X ≤ T := Nat.mul_div_le T (2*M)
    have small := hN X ((Nat.le_div_iff_mul_le hq).mpr ht)
    change d^(k+1)/2 < (∑ n ∈ range X, mark u (2*M*X) (M*n) A) / X at small
    simp_rw [mark,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at small
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < X)] at small
    let good := (range T).filter fun t =>
      ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T
    have sub : ((range X).filter fun x => smooth u (2*M*X) (M*x) A) ⊆ good := by
      intro x hx
      obtain ⟨hx,g⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hx).trans_le (Nat.div_le_self ..)),?_⟩
      intro j hj p hp dv
      have a := g _ (mem_image_of_mem (fun j => M-2-j) (mem_range.mpr (Nat.lt_succ_of_le hj)))
      rw [show M*(x+1)-1-j = M*x+1+(M-2-j) by rw [Nat.mul_succ]; omega] at dv
      exact (a p hp dv).trans bound
    have cnt : d^(k+1)/2*X ≤ good.card :=
      small.le.trans (Nat.cast_le.mpr (card_le_card sub))
    calc
      _ ≤ d^(k+1)*(2*(2*(M:ℝ))*X) := mul_le_mul_of_nonneg_left tx pos.le
      _ = 8*M*(d^(k+1)/2*X) := by ring
      _ ≤ 8*(M:ℝ)*good.card := mul_le_mul_of_nonneg_left cnt (by positivity)
  · intro b hb
    have h := pattern_ap law {b-1} (by simp) b hb
    rw [card_singleton,pow_one] at h
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (h.eventually (Iio_mem_nhds (show d < 2*d by linarith)))
    filter_upwards [eventually_ge_atTop (N*b),eventually_ge_atTop b,eventually_ge_atTop (b^u)]
      with T ht ht' hu
    let Y := M*T/b
    have xle : T ≤ M*T := Nat.le_mul_of_pos_left _ mp
    have yp : 0 < Y := Nat.div_pos (ht'.trans xle) hb
    have bound := xle.trans (floor_pair (M*T) b hb (ht'.trans xle))
    have big := hN Y ((Nat.le_div_iff_mul_le hb).mpr (ht.trans xle))
    change (∑ n ∈ range Y, mark u (2*b*Y) (b*n) {b-1}) / Y < 2*d at big
    simp_rw [mark,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at big
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < Y)] at big
    refine le_trans ?_ big.le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨a,g⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨a,?_⟩
    intro j hj p pp dd
    rw [mem_singleton.mp hj,show b*x+1+(b-1)=b*(x+1) by rw [Nat.mul_succ]; omega] at dd
    rcases pp.dvd_mul.mp dd with h1|h2
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd hb h1) _).trans (hu.trans bound)
    · exact (g p pp h2).trans bound

end Joint396

namespace Joint396
open Finset Filter
open scoped Classical Topology

theorem one_sided : ∀ (k u M : ℕ) (d : ℝ), k+2 ≤ M → 0 < d →
  (∀ A : Finset ℕ, A.card ≤ 2*(k+1) → Tendsto (fun T : ℕ =>
    (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T) atTop (𝓝 (d^A.card))) →
  (∀ᶠ T : ℕ in atTop, d^(k+1)*T ≤ 8*(M:ℝ)*((range T).filter fun t =>
    ∀ j ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-j → p^u ≤ T).card) ∧
  (∀ b : ℕ, 0 < b → ∀ᶠ T : ℕ in atTop, let Y := M*T/b;
     ((range Y).filter fun x => ∀ p : ℕ, p.Prime → p ∣ x+1 → p^u ≤ T).card ≤ 2*d*(Y:ℝ)) := by
  intro k u M d hm hd law
  refine sides k u M d hm hd ?_
  intro A hA
  refine (law A hA).congr' (Eventually.of_forall fun T => ?_)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold mark smooth
  by_cases e : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
  · simp only [if_pos e]
  · simp only [if_neg e]

end Joint396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1.H2 := Joint396.one_sided
