import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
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

/- Transfer bounded-order univariate patterns to fixed collections
of neighboring smoothness flags. Only an upper bound is needed, so
the common denominator may enlarge the cutoff. -/
namespace Joint396
open Finset Filter
open scoped Classical Topology
noncomputable section

def idx (q i r j : ℕ) := q/r*(r+i-j)-1

lemma idx_succ {r j q : ℕ} (i : ℕ) (jr : j < r) (hq : 0 < q) (dv : r ∣ q) :
    idx q i r j + 1 = q/r*(r+i-j) := by
  have u := Nat.div_pos (Nat.le_of_dvd hq dv) (show 0 < r by omega)
  exact Nat.sub_add_cancel (Nat.mul_pos u (by omega))

lemma idx_eq {r j q : ℕ} (i : ℕ) (jr : j < r) (hq : 0 < q) (dv : r ∣ q) :
    (r:ℤ)*((idx q i r j:ℤ)+1) = (q:ℤ)*((r:ℤ)+i-j) := by
  have e : r*(idx q i r j+1) = q*(r+i-j) := by
    rw [idx_succ i jr hq dv,←mul_assoc,Nat.mul_div_cancel' dv]
  have a := congrArg (fun n : ℕ => (n:ℤ)) e
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show j ≤ r+i by omega)] at a
  exact a

lemma idx_inj {r s j l q k i : ℕ} (hi : i ≤ k) (hr : r.Prime) (hs : s.Prime)
    (kr : k < r) (ks : k < s) (hj : j ≤ k) (hl : l ≤ k) (ji : j ≠ i)
    (hq : 0 < q) (dv : r ∣ q) (dw : s ∣ q) (eq : idx q i r j = idx q i s l) :
    r = s ∧ j = l := by
  have ez := idx_eq i (hj.trans_lt kr) hq dv
  have ew := idx_eq i (hl.trans_lt ks) hq dw
  rw [eq] at ez
  have e : ((i:ℤ)-j)*(s:ℤ) = ((i:ℤ)-l)*(r:ℤ) := by
    apply mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
    linarith only [congrArg (fun t : ℤ => t*(s:ℤ)) ez,congrArg (fun t : ℤ => t*(r:ℤ)) ew]
  have a := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at a
  have d : r ∣ ((i:ℤ)-j).natAbs*s := by rw [a]; exact dvd_mul_left ..
  have small : ((i:ℤ)-j).natAbs < r := by omega
  have ds := (hr.dvd_mul.mp d).resolve_left fun hh => small.not_ge
    (Nat.le_of_dvd (by omega) hh)
  have same := (Nat.prime_dvd_prime_iff_eq hr hs).mp ds
  subst s
  have t : (r:ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have eq' := mul_right_cancel₀ t e
  exact ⟨rfl,by omega⟩

lemma idx_linear {r j q : ℕ} (x i : ℕ) (jr : j < r) (hq : 0 < q) (dv : r ∣ q) :
    q*x+1+idx q i r j = q/r*(r*(x+1)+i-j) := by
  have e : r*(x+1)+i-j = r*x+(r+i-j) := by rw [Nat.mul_succ]; omega
  rw [e,mul_add,←mul_assoc,Nat.div_mul_cancel dv,←idx_succ i jr hq dv]
  omega

def neighbor (k u i T x r : ℕ) : Prop :=
  ∀ j ≤ k, j ≠ i → ∀ p : ℕ, p.Prime → p ∣ r*(x+1)+i-j → p^u ≤ T

lemma fwd {k u i M H m : ℕ} {d : ℝ} (law : PatternLaw u (2*k*m) d) (hd : 0 < d)
    (hi : i ≤ k) (hM : 0 < M) (hH : 0 < H)
    (B : Finset ℕ) (pr : ∀ r ∈ B, r.Prime ∧ k < r) (bm : B.card ≤ m) :
    ∀ᶠ T : ℕ in atTop, let Y := M*T/H;
      (((range Y).filter fun x => ∀ r ∈ B, neighbor k u i T x r).card:ℝ) ≤
        (3/2:ℝ)*Y*(d^k)^B.card := by
  let Y := fun T : ℕ => M*T/H
  let q := H * ∏ r ∈ B,r
  let J := (range (k+1)).erase i
  let I := fun z : ℕ × ℕ => idx q i z.1 z.2
  let A := (B ×ˢ J).image I
  have Jcard : J.card = k := by
    unfold J
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)),card_range]
    omega
  have pos : H ≤ q := Nat.le_mul_of_pos_right _ (prod_pos fun r hr => (pr r hr).1.pos)
  have hq := hH.trans_le pos
  have dv (r : ℕ) (hr : r ∈ B) : r ∣ q := dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun r : ℕ => r) hr) H
  have idxs (j : ℕ) (hj : j ∈ J) : j ≤ k ∧ j ≠ i := by
    obtain ⟨n,h⟩ := mem_erase.mp hj
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h),n⟩
  have inj : Set.InjOn I ↑(B ×ˢ J) := by
    rintro ⟨r,j⟩ h ⟨s,l⟩ g e
    obtain ⟨hr,hj⟩ := mem_product.mp h
    obtain ⟨hs,hl⟩ := mem_product.mp g
    obtain ⟨x,z⟩ := idx_inj hi (pr r hr).1 (pr s hs).1 (pr r hr).2 (pr s hs).2
      (idxs j hj).1 (idxs l hl).1 (idxs j hj).2 hq (dv r hr) (dv s hs) e
    rw [x,z]
  have size : A.card = k*B.card := by
    rw [show A=(B ×ˢ J).image I from rfl,card_image_of_injOn inj,card_product,Jcard,mul_comm]
  have ord : 2*A.card ≤ 2*k*m := by rw [size,←mul_assoc]; exact Nat.mul_le_mul_left _ bm
  have yg : Tendsto Y atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*H)] with T hT
    exact (Nat.le_div_iff_mul_le hH).mpr (hT.trans (Nat.le_mul_of_pos_left _ hM))
  have pass := (pattern_ap law A ord q hq).comp yg
  rw [size,pow_mul] at pass
  have l : (d^k)^B.card < (3/2:ℝ)*(d^k)^B.card := by
    linarith [show 0 < (d^k)^B.card by positivity]
  filter_upwards [pass.eventually_lt_const l,yg.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (q^u)] with T ht hn hT
  have Tle : T ≤ 2*q*Y T := by
    have eq := Nat.mod_add_div (M*T) H
    have lt := Nat.mod_lt (M*T) hH
    have a : H*(Y T) ≤ q*(Y T) := Nat.mul_le_mul_right _ pos
    have b : H ≤ H*(Y T) := Nat.le_mul_of_pos_right _ hn
    have c : T ≤ M*T := Nat.le_mul_of_pos_left _ hM
    change (M*T)%H+H*Y T=M*T at eq
    rw [Nat.mul_assoc]
    omega
  have sub : ((range (Y T)).filter fun x => ∀ r ∈ B, neighbor k u i T x r) ⊆
      ((range (Y T)).filter fun x => smooth u (2*q*Y T) (q*x) A) := by
    intro x hx
    obtain ⟨xY,row⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xY,?_⟩
    intro a ha p hp pd
    obtain ⟨⟨r,j⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hr,hj⟩ := mem_product.mp h
    obtain ⟨jk,ji⟩ := idxs j hj
    unfold I at pd
    change p ∣ q*x+1+idx q i r j at pd
    rw [idx_linear x i (jk.trans_lt (pr r hr).2) hq (dv r hr)] at pd
    apply le_trans _ Tle
    rcases hp.dvd_mul.mp pd with a|a
    · have pd := Nat.div_pos (Nat.le_of_dvd hq (dv r hr)) (pr r hr).1.pos
      exact (Nat.pow_le_pow_left ((Nat.le_of_dvd pd a).trans (Nat.div_le_self _ _)) _).trans hT
    · exact row r hr j jk ji p hp a
  change (∑ n ∈ range (Y T), mark u (2*q*Y T) (q*n) A) / (Y T) < _ at ht
  simp_rw [mark,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  have o := (div_lt_iff₀ (by positivity : 0 < (Y T:ℝ))).mp ht
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  change _ ≤ (3/2:ℝ)*(Y T)*(d^k)^B.card
  linarith only [o]

end
end Joint396

namespace Last396
open Finset
open scoped Classical

lemma trunc_expand (B : Finset ℕ) (t : ℝ) :
    (1+t)^B.card = ∑ L ∈ B.powerset, t^L.card := by
  simpa only [prod_const] using prod_one_add (f:=fun _ : ℕ => t) B

theorem truncated (X B : Finset ℕ) (D : ℕ → ℕ → Prop) (m : ℕ) (μ ε : ℝ)
    (hm : 0 ≤ μ) (he : 0 < ε) (tail : 2*(1+ε)^B.card ≤ (2:ℝ)^(m+1))
    (all : ∀ L ⊆ B, L.card ≤ m →
      (((X.filter fun x => ∀ r ∈ L, D x r).card):ℝ) ≤ (3/2:ℝ)*X.card*μ^L.card) :
    (∑ x ∈ X,(1+ε/2)^(B.filter (D x)).card) ≤ 2*X.card*(1+ε/2*μ)^B.card := by
  have eq (x : ℕ) : (B.filter (D x)).powerset =
      B.powerset.filter fun L => ∀ r ∈ L, D x r := by
    ext L
    simp only [mem_powerset,mem_filter,subset_iff]
    exact ⟨fun h => ⟨fun r hr => (h hr).1,fun r hr => (h hr).2⟩,
      fun h r hr => ⟨h.1 hr,h.2 r hr⟩⟩
  have expand (x : ℕ) : (1+ε/2)^(B.filter (D x)).card =
      ∑ L ∈ B.powerset, if ∀ r ∈ L, D x r then (ε/2)^L.card else 0 := by
    rw [trunc_expand,eq,sum_filter]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ L ∈ B.powerset, ((3/2:ℝ)*X.card*(ε/2*μ)^L.card +
        (X.card:ℝ)/(2:ℝ)^(m+1)*ε^L.card) := by
      apply sum_le_sum
      intro L hL
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases low : L.card ≤ m
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [mul_pow, mul_comm ((ε/2)^L.card), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (all L (mem_powerset.mp hL) low) (by positivity)
      · apply le_add_of_nonneg_of_le (by positivity)
        have cap : (((X.filter fun x => ∀ r ∈ L,D x r).card):ℝ) ≤ X.card :=
          Nat.cast_le.mpr (card_filter_le ..)
        rw [div_pow, div_mul_eq_mul_div, ← mul_div_assoc]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right cap (show 0 ≤ ε^L.card by positivity))
          (by positivity : (0:ℝ) ≤ 2^L.card)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show m+1 ≤ L.card by omega)))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← trunc_expand, ← trunc_expand]
      have small : (X.card:ℝ)/(2:ℝ)^(m+1)*(1+ε)^B.card ≤ X.card/2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
        nlinarith only [mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (α:=ℝ) X.card)]
      have z := one_le_pow₀ (show (1:ℝ) ≤ 1+ε/2*μ by
        exact le_add_of_nonneg_right (by positivity)) (n:=B.card)
      nlinarith only [small, mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) X.card)]


end Last396

namespace Joint396
open Finset Filter
open scoped Classical Topology

theorem all_blocks : ∀ (k u i M H m : ℕ) (P : Finset ℕ) (d ε : ℝ),
  i ≤ k → 0 < M → 0 < H → 0 < d → 0 < ε →
  (∀ r ∈ P, r.Prime ∧ k < r) → 2*(1+ε)^P.card ≤ (2:ℝ)^(m+1) →
  (∀ A : Finset ℕ, A.card ≤ 2*k*m → Tendsto (fun T : ℕ =>
    (∑ n ∈ range T, if ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
       then (1:ℝ) else 0) / T) atTop (𝓝 (d^A.card))) →
  ∀ᶠ T : ℕ in atTop, let Y := M*T/H;
    let D := fun x r : ℕ => ∀ j ≤ k, j ≠ i → ∀ p : ℕ, p.Prime → p ∣ r*(x+1)+i-j → p^u ≤ T
    ∀ B ⊆ P, (∑ x ∈ range Y, (1+ε/2)^(@Finset.filter ℕ (D x) (fun _ => Classical.propDecidable _) B).card) ≤
      2*Y*(1+ε/2*d^k)^B.card := by
  intro k u i M H m P d ε hi mp hp hd he pr cap law
  have patterns : PatternLaw u (2*k*m) d := by
    intro A hA
    refine (law A hA).congr' (Eventually.of_forall fun T => ?_)
    congr 1
    refine sum_congr rfl fun n _ => ?_
    unfold mark smooth
    by_cases e : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ n+1+a → p^u ≤ T
    · simp only [if_pos e]
    · simp only [if_neg e]
  let n := fun T : ℕ => M*T/H
  have uniform : ∀ᶠ T : ℕ in atTop, ∀ L ∈ P.powerset, L.card ≤ m →
      (((range (n T)).filter fun x => ∀ r ∈ L, neighbor k u i T x r).card:ℝ) ≤
        (3/2:ℝ)*(n T)*(d^k)^L.card := by
    apply (eventually_all_finset _).mpr
    intro L hL
    by_cases small : L.card ≤ m
    · have e := fwd patterns hd hi mp hp L (fun r hr => pr r ((mem_powerset.mp hL) hr)) small
      exact e.mono fun T h _ => h
    · exact Eventually.of_forall fun _ h => (small h).elim
  filter_upwards [uniform] with T ht
  intro Y D B sub
  have bound : 2*(1+ε)^B.card ≤ (2:ℝ)^(m+1) := by
    refine le_trans ?_ cap
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε)
      (card_le_card sub)) (by norm_num)
  have c := Last396.truncated (range Y) B (neighbor k u i T) m (d^k) ε (by positivity) he bound (by
    intro L hl h
    rw [card_range]
    exact ht L (mem_powerset.mpr (hl.trans sub)) h)
  rw [card_range] at c
  exact c

end Joint396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := Joint396.all_blocks
