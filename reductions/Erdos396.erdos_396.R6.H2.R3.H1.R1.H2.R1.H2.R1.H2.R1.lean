import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
For a nondecreasing count A bounded by the sample size, it suffices to
check the normalized discrepancy at dilations 2 and 3. The multiplicative
group they generate is dense in the positive reals. We use this to pool
all residue classes without assuming any limiting density.
-/

namespace Two396
open Real

private theorem irrational_log_ratio : Irrational (log 2 / log 3) := by
  rintro ⟨r, he⟩
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  rw [Rat.cast_def] at he
  have h := (div_eq_div_iff hd.ne' h3.ne').mp he
  have hp : 0 < (r.num : ℝ) := pos_of_mul_pos_left (h.symm ▸ mul_pos h2 hd) h3.le
  have hn : 0 < r.num := by exact_mod_cast hp
  have hn' : (r.num.toNat : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have eq : (2:ℝ) ^ r.den = (3:ℝ) ^ r.num.toNat := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_pow, log_pow, hn', h, mul_comm]
  have eqn : (2:ℕ) ^ r.den = (3:ℕ) ^ r.num.toNat := by exact_mod_cast eq
  have dv : 2 ∣ (3:ℕ) ^ r.num.toNat := eqn ▸ dvd_pow_self 2 r.den_pos.ne'
  exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow dv)

theorem ratio (P : ℕ → Prop) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (hm : ∀ x y, P x → P y → P (x*y)) (x ε : ℝ) (hx : 0 < x) (hε : 0 < ε) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ P a ∧ P b ∧ x < (a:ℝ)/b ∧ (a:ℝ)/b < x+ε := by
  let H : AddSubgroup ℝ := {
    carrier := {t | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ P a ∧ P b ∧ t = log a - log b}
    zero_mem' := ⟨1,1,by decide,by decide,h1,h1,by simp⟩
    add_mem' := by
      rintro _ _ ⟨a,b,ha,hb,pa,pb,rfl⟩ ⟨c,d,hc,hd,pc,pd,rfl⟩
      refine ⟨a*c,b*d,mul_pos ha hc,mul_pos hb hd,hm _ _ pa pc,hm _ _ pb pd,?_⟩
      rw [Nat.cast_mul,Nat.cast_mul, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)]
      ring
    neg_mem' := by
      rintro _ ⟨a,b,ha,hb,pa,pb,rfl⟩
      exact ⟨b,a,hb,ha,pb,pa,neg_sub _ _⟩ }
  have incl : AddSubgroup.closure {log 2,log 3} ≤ H := by
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    exact ⟨⟨2,1,by decide,by decide,h2,h1,by simp⟩,
      ⟨3,1,by decide,by decide,h3,h1,by simp⟩⟩
  have dense := dense_addSubgroupClosure_pair_iff.mpr irrational_log_ratio
  obtain ⟨t,ht,lo,hi⟩ := dense.exists_between (log_lt_log hx (show x < x+ε by linarith))
  obtain ⟨a,b,ha,hb,pa,pb,rfl⟩ := incl ht
  rw [← log_div (by positivity) (by positivity)] at lo hi
  exact ⟨a,b,ha,hb,pa,pb,(log_lt_log_iff hx (by positivity)).mp lo,
    (log_lt_log_iff (by positivity) (by positivity)).mp hi⟩
end Two396

/- A two-scale criterion for the normalized counts of any increasing
family. It does not assume the existence of their limiting density. -/
namespace Two396
open Filter
open scoped Topology
noncomputable section

lemma dilate {q : ℕ} (hq : 0 < q) : Tendsto (fun T => q*T) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hq) tendsto_id

private lemma stable_mul (D : ℕ → ℝ) (x y : ℕ)
    (hx : Tendsto (fun T => D (x*T) - D T) atTop (𝓝 0)) (hy : Tendsto (fun T => D (y*T) - D T) atTop (𝓝 0)) : Tendsto (fun T => D ((x*y)*T) - D T) atTop (𝓝 0) := by
  by_cases e : y = 0
  · simpa only [e,mul_zero] using hy
  have z := (hx.comp (dilate (Nat.pos_of_ne_zero e))).add hy
  simpa only [Function.comp_apply,zero_add,sub_add_sub_cancel,mul_assoc] using z

lemma compare_mean (A : ℕ → ℕ) (mon : Monotone A) (hA : ∀ n, A n ≤ n)
    (r s T : ℕ) (hr : 0 < r) (h : r ≤ s) (hT : 0 < T) :
    ((A (r*T):ℝ)/((r*T:ℕ):ℝ)) - ((A (s*T):ℝ)/((s*T:ℕ):ℝ)) ≤ (s:ℝ)/r - 1 := by
  have hs := hr.trans_le h
  have m : (A (r*T) : ℝ) ≤ A (s*T) := by exact_mod_cast mon (Nat.mul_le_mul_right T h)
  have b : ((A (s*T):ℝ)/((s*T:ℕ):ℝ)) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hA (s*T)) (by positivity)
  have c : 1 ≤ (s:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast h)
  have upper : ((A (r*T):ℝ)/((r*T:ℕ):ℝ)) ≤ (s:ℝ)/r * ((A (s*T):ℝ)/((s*T:ℕ):ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    refine (div_le_div_of_nonneg_right m (by positivity : 0 ≤ (r:ℝ)*T)).trans_eq ?_
    field_simp
  nlinarith only [upper, mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr b)]

private lemma one_side
    (D : ℕ → ℝ)
    (cmp : ∀ r s T : ℕ, 0 < r → r ≤ s → 0 < T → D (r*T) - D (s*T) ≤ (s:ℝ)/r - 1)
    (h2 : Tendsto (fun T => D (2*T) - D T) atTop (𝓝 0)) (h3 : Tendsto (fun T => D (3*T) - D T) atTop (𝓝 0))
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, D (r*T) - D (s*T) < ε := by
  have h1 : Tendsto (fun T => D (1*T) - D T) atTop (𝓝 0) := by
    simp
  let x := (r:ℝ)/s
  let δ := ε/3
  have xd : 0 < x := by unfold x; positivity
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,b,ha,hb,sa,sb,l,h⟩ := ratio (fun v => Tendsto (fun T => D (v*T) - D T) atTop (𝓝 0)) h1 h2 h3 (stable_mul D)
    x (x*δ) xd (mul_pos xd pd)
  have br : b*r ≤ a*s := by
    have lh := (div_lt_div_iff₀ (by positivity : 0 < (s:ℝ)) (by positivity : 0 < (b:ℝ))).mp l
    rw [mul_comm] at lh
    exact_mod_cast lh.le
  have about : ((a*s:ℕ):ℝ)/((b*r:ℕ):ℝ)-1 < δ := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity : 0 < ((b*r:ℕ):ℝ)),Nat.cast_mul,Nat.cast_mul]
    have h' : (a:ℝ)/b < ((r:ℝ)*(δ+1))/s := by
      convert h using 1
      unfold x
      ring
    have l' := (div_lt_div_iff₀ (by positivity : 0 < (b:ℝ)) (by positivity : 0 < (s:ℝ))).mp h'
    linarith only [l']

  have small1 := sb.comp (dilate hr)
  have small2 := sa.comp (dilate hs)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    small1.eventually (lt_mem_nhds (neg_neg_of_pos pd)),
    small2.eventually (gt_mem_nhds pd)] with T hT e1 e2
  have e := (cmp (b*r) (a*s) T (Nat.mul_pos hb hr) br hT).trans_lt about
  change -δ < D (b*(r*T)) - D (r*T) at e1
  change D (a*(s*T)) - D (s*T) < δ at e2
  rw [mul_assoc,mul_assoc] at e
  unfold δ at *
  linarith only [e,e1,e2]

theorem all_scales
    (D : ℕ → ℝ)
    (cmp : ∀ r s T : ℕ, 0 < r → r ≤ s → 0 < T → D (r*T) - D (s*T) ≤ (s:ℝ)/r - 1)
    (h2 : Tendsto (fun T => D (2*T) - D T) atTop (𝓝 0)) (h3 : Tendsto (fun T => D (3*T) - D T) atTop (𝓝 0)) (q : ℕ) (hq : 0 < q) : Tendsto (fun T => D (q*T) - D T) atTop (𝓝 0) := by

  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [one_side D cmp h2 h3 q 1 hq (by decide) ε hε,
    one_side D cmp h2 h3 1 q (by decide) hq ε hε] with T h k
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [one_mul] at h k
  exact ⟨by linarith only [k],h⟩

end
end Two396

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
open Two396 Finset Filter
open scoped Classical Topology

/-- It suffices to test the ordinary smooth-run counts at two scales.
No limiting density or independence of different positions is required. -/
def H1 : Prop := ∀ m u : ℕ, 0 < u →
    let D := fun T : ℕ =>
      (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
        p ∣ t+1+i → p^u ≤ T).card : ℝ) / T
    Tendsto (fun T => D (2*T) - D T) atTop (𝓝 0) ∧
    Tendsto (fun T => D (3*T) - D T) atTop (𝓝 0)

/-- The power cutoff may be raised to the full interval length on
each individual arithmetic progression. -/
def H2 : Prop := ∀ q a m u : ℕ, 0 < q → 0 < u →
    Tendsto (fun T : ℕ =>
      (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
        p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T -
      (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
        p ∣ q*(t+1)-1-a-i → p^u ≤ q*T).card : ℝ) / T) atTop (𝓝 0)

theorem translate (F : ℕ → ℝ) (hF : ∀ n, |F n| ≤ 1) (T d : ℕ) :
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


private theorem sum_pool (q T : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range q, ∑ t ∈ range T, f (q*(t+1)-1-a)) = ∑ n ∈ range (q*T), f n := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [sum_range_succ (n:=T)]
    rw [sum_add_distrib,ih,Nat.mul_succ,sum_range_add]
    congr 1
    rw [←sum_range_reflect (fun i => f (q*T+i)) q]
    apply sum_congr rfl
    intro i hi
    have l := mem_range.mp hi
    congr 1
    omega


private lemma flag_forward (m u T n : ℕ) :
    (if ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n+m-i → p^u ≤ T then (1:ℝ) else 0) =
    if ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n+1+i → p^u ≤ T then (1:ℝ) else 0 := by
  have iff : (∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n+m-i → p^u ≤ T) ↔
      (∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n+1+i → p^u ≤ T) := by
    constructor
    · intro h i hi p hp dv
      apply h (m-1-i) (by omega) p hp
      rwa [show n+m-(m-1-i) = n+1+i by omega]
    · intro h i hi p hp dv
      apply h (m-1-i) (by omega) p hp
      rwa [show n+1+(m-1-i) = n+m-i by omega]
  simp only [iff]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro scales step q m u hq hu
  let P (a T B : ℕ) : ℝ :=
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ q*(t+1)-1-a-i → p^u ≤ B).card : ℝ) / T
  let A (T : ℕ) :=
    ((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ t+1+i → p^u ≤ T).card
  let D (T : ℕ) := (A T:ℝ) / T
  let flag (m u T n : ℕ) : ℝ :=
    if ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ n-i → p^u ≤ T then 1 else 0
  have mon : Monotone A := by
    intro T U h
    apply card_le_card
    intro t ht
    obtain ⟨r,c⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨range_mono h r, fun i hi p hp dv => (c i hi p hp dv).trans h⟩
  have size (T : ℕ) : A T ≤ T := by
    unfold A
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range T)
  obtain ⟨h2,h3⟩ := scales m u hu
  have dil : Tendsto (fun T => D (q*T) - D T) atTop (𝓝 0) :=
    all_scales D (compare_mean A mon size) h2 h3 q hq
  have edge : Tendsto (fun T : ℕ =>
      D T - (∑ n ∈ range T, flag m u T n) / T) atTop (𝓝 0) := by
    have e : Tendsto (fun T : ℕ => 2*(m:ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun T => ?_)
    have same : D T = (∑ n ∈ range T, flag m u T (n+m)) / T := by
      simp_rw [flag,flag_forward]
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [Real.dist_eq,sub_zero,same,←sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (T:ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply translate
    intro n
    unfold flag
    split <;> simp
  have scale (T : ℕ) : (∑ n ∈ range (q*T), flag m u (q*T) n) / (↑(q*T) : ℝ) =
      (∑ a ∈ range q, P a T (q*T)) / q := by
    rw [←sum_pool q T]
    have same (a : ℕ) : P a T (q*T) =
        (∑ t ∈ range T, flag m u (q*T) (q*(t+1)-1-a)) / T := by
      unfold P flag
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [same]
    rw [←sum_div, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have shift : Tendsto (fun T : ℕ =>
      (∑ a ∈ range q, (P a T T - P a T (q*T))) / q) atTop (𝓝 0) := by
    have L (a : ℕ) : Tendsto (fun T => P a T T - P a T (q*T)) atTop (𝓝 0) :=
      step q a m u hq hu
    simpa using (tendsto_finsetSum (range q) (fun a _ => L a)).div_const (q:ℝ)
  change Tendsto (fun T => (∑ a ∈ range q,P a T T)/q - D T) atTop (𝓝 0)
  have h := (shift.add dil).sub (edge.comp (dilate hq))
  rw [zero_add,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun T => ?_)
  simp only [Function.comp_apply,scale,sum_sub_distrib,sub_div]
  ring

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
