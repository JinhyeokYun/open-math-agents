import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @JinhyeokYun
/- Uniform positive density of integers with small prime divisors. The threshold is p^u ≤ T for prime divisors p, throughout the count up to qT with q ≤ T. -/
/- Count smooth integers by weighting divisibility incidences with von Mangoldt. -/
namespace SmoothMass396
open Finset ArithmeticFunction
open scoped Classical

def good (y n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y

noncomputable def ints (y x : ℕ) := (Icc 1 x).filter (good y)
noncomputable def S (y x : ℕ) : ℝ := (ints y x).card
noncomputable def W (b y x : ℕ) : ℝ := ∑ d ∈ Icc 1 b, Λ d * S y (x/d)

theorem full {x y : ℕ} (xy : x≤y) : ints y x = Icc 1 x := by
  apply filter_true_of_mem
  intro n hn p _ dv
  obtain ⟨pos,hi⟩ := mem_Icc.mp hn
  exact (Nat.le_of_dvd pos dv).trans (hi.trans xy)

theorem small {x y : ℕ} (xy : x≤y) : S y x = x := by simp [S,full xy]

private theorem same {x y d : ℕ} (dp : 0<d) (dy : d≤y) :
    (ints y x).filter (fun n => d∣n) = (ints y (x/d)).image (fun i => d*i) := by
  ext n
  simp only [ints,mem_filter,mem_image,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hn,nx⟩,g⟩,i,rfl⟩
    exact ⟨i,⟨⟨Nat.pos_of_mul_pos_left hn,
      (Nat.le_div_iff_mul_le dp).mpr (by rwa [mul_comm])⟩,
      fun p pp dv => g p pp (dv.trans (dvd_mul_left i d))⟩,rfl⟩
  · rintro ⟨i,⟨⟨hi,ix⟩,g⟩,rfl⟩
    exact ⟨⟨⟨Nat.mul_pos dp hi,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le dp).mp ix⟩,
      fun p pp dv => (pp.dvd_mul.mp dv).elim
        (fun dv => (Nat.le_of_dvd dp dv).trans dy) (g p pp)⟩,dvd_mul_right d i⟩

theorem incidence {b y x : ℕ} (by' : b≤y) : W b y x =
    ∑ n ∈ ints y x, ∑ d ∈ n.divisors.filter (fun d => d≤b), Λ d := by
  have inner (n : ℕ) (hn : n ∈ ints y x) :
      n.divisors.filter (fun d => d≤b) = (Icc 1 b).filter (fun d => d∣n) := by
    obtain ⟨lo,_⟩ := mem_Icc.mp (mem_filter.mp hn).1
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 lo,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩⟩
  unfold W
  rw [sum_congr (s₂:=ints y x) (g:=fun n => ∑ d ∈ (Icc 1 b).filter (fun d => d∣n), Λ d)
    rfl (fun n hn => by rw [inner n hn])]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨dp,dy⟩ := mem_Icc.mp hd
  rw [←sum_filter,same dp (dy.trans by'),sum_const, nsmul_eq_mul,
    card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left dp h),mul_comm]
  rfl

theorem upper {y x : ℕ} (_hx : 0<x) : W y y x ≤ S y x * Real.log x := by
  rw [incidence le_rfl]
  calc
    _ ≤ ∑ n ∈ ints y x, Real.log x := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hn).1
      refine le_trans ?_ (Real.log_le_log (by exact_mod_cast (show 0<n from lo))
        (by exact_mod_cast hi) : Real.log n ≤ Real.log x)
      rw [←vonMangoldt_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset (fun d => d≤y) n.divisors) fun _ _ _ => vonMangoldt_nonneg
    _ = _ := by rw [sum_const,nsmul_eq_mul];rfl

theorem diagonal (x : ℕ) : W x x x = ∑ n∈Icc 1 x, Real.log n := by
  rw [incidence le_rfl,full le_rfl]
  refine sum_congr rfl fun n hn => ?_
  rw [filter_true_of_mem (fun d hd => (Nat.le_of_dvd (mem_Icc.mp hn).1
    (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2),vonMangoldt_sum]

end SmoothMass396

/- A proof that divisors between R and R^16 contribute a fixed
fraction of the logarithm. Each positive integer contributes at most log X. -/
namespace SmoothMass396
open Finset ArithmeticFunction
open scoped Classical

theorem quot {d x y : ℕ} (dp : 0<d) (dx : d≤x) :
    (x:ℝ)*(↑(y/d):ℝ) ≤ 2*y*(↑(x/d):ℝ) := by
  have a : x < (x/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have b : 1 ≤ x/d := (Nat.le_div_iff_mul_le dp).mpr (by simpa)
  have c : x ≤ 2*(x/d)*d := a.le.trans (Nat.mul_le_mul_right _ (by omega))
  have z : x*(y/d) ≤ 2*y*(x/d) := calc
    _ ≤ 2*(x/d)*d*(y/d) := Nat.mul_le_mul_right _ c
    _ = 2*(x/d)*(d*(y/d)) := by ring
    _ ≤ 2*(x/d)*y := Nat.mul_le_mul_left _ (Nat.mul_div_le y d)
    _ = _ := by ring
  exact_mod_cast z

theorem diag_low {r : ℕ} (hr : 2≤r) :
    4*(r^16:ℕ)*Real.log r ≤ W (r^16) (r^16) (r^16) := by
  let y := r^16
  have le : r^8 ≤ y := Nat.pow_le_pow_right (by omega : 0<r) (by decide : 8≤16)
  have two : 2*r^8 ≤ y := by
    have h : 2≤r^8 := hr.trans (Nat.le_self_pow (by decide) _)
    dsimp [y]
    rw [show 16=8+8 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ h
  have big : (y:ℝ) ≤ 2 * ((Ioc (r^8) y).card:ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast (show y ≤ 2*(y-r^8) by omega)
  rw [diagonal]
  calc
    _ ≤ ((Ioc (r^8) y).card:ℝ) * Real.log ((r:ℝ)^8) := by
      rw [Real.log_pow]
      have l := mul_le_mul_of_nonneg_right big (Real.log_natCast_nonneg r)
      change 4*(y:ℝ)*Real.log r ≤ _
      rw [show (↑(8:ℕ):ℝ)=8 by norm_num]
      linarith
    _ = ∑ _ ∈ Ioc (r^8) y, Real.log ((r:ℝ)^8) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ Ioc (r^8) y, Real.log n := by
      apply sum_le_sum
      intro n hn
      have le := (mem_Ioc.mp hn).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast le.le)
    _ ≤ ∑ n ∈ Icc 1 y, Real.log n := by
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun i _ _ => Real.log_natCast_nonneg i)
      obtain ⟨h,l⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega,l⟩

theorem tiny {r y : ℕ} (hr : 2≤r) : W r y y ≤ 2*y*Real.log r := by
  have b : (r:ℝ)*W r y y ≤ 2*y*W r r r := by
    unfold W
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨p,l⟩ := mem_Icc.mp hd
    rw [small (Nat.div_le_self y d),small (Nat.div_le_self r d)]
    convert mul_le_mul_of_nonneg_left (quot (y:=y) p l) (vonMangoldt_nonneg (n:=d)) using 1 <;> ring
  have up := upper (y:=r) (show 0<r by omega)
  rw [small le_rfl] at up
  apply le_of_mul_le_mul_left _ (by positivity : 0<(r:ℝ))
  exact b.trans ((mul_le_mul_of_nonneg_left up (by positivity : 0≤2*(y:ℝ))).trans (le_of_eq (by ring)))

theorem gain {r : ℕ} (hr : 2≤r) :
    2*(r^16:ℕ)*Real.log r ≤ ∑ d ∈ Ioc r (r^16), Λ d * S (r^16) (r^16/d) := by
  have le : r ≤ r^16 := Nat.le_self_pow (by decide) r
  have split : W (r^16) (r^16) (r^16) = W r (r^16) (r^16) +
      ∑ d ∈ Ioc r (r^16), Λ d * S (r^16) (r^16/d) := by
    have union : Icc 1 (r^16) = Icc 1 r ∪ Ioc r (r^16) := by
      ext i; simp only [mem_Icc,mem_union,mem_Ioc];omega
    have apart : Disjoint (Icc 1 r) (Ioc r (r^16)) := by
      rw [disjoint_left]
      intro i hi hj
      exact (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
    unfold W
    rw [union,sum_union apart]
  linarith [diag_low hr,tiny (y:=r^16) hr]


theorem extend {r x : ℕ} {c : ℝ} (hr : 2≤r) (hx : r^16≤x) (hc : 0<c)
    (ih : ∀ d ∈ Ioc r (r^16), c*(↑(x/d):ℝ) ≤ S (r^16) (x/d)) :
    c*x*Real.log r ≤ S (r^16) x * Real.log x := by
  let y := r^16
  have pos : 0<y := by dsimp [y];positivity
  have le : c*x * (∑ d ∈ Ioc r y, Λ d * S y (y/d)) ≤ 2*y * W y y x := by
    unfold W
    rw [mul_sum,mul_sum]
    refine le_trans (b := ∑ d ∈ Ioc r y, (2*(y:ℝ)) * (Λ d * S y (x/d))) ?_ ?_
    swap
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1;omega,(mem_Ioc.mp hd).2⟩
      · intro d _ _
        have : 0 ≤ Λ d := vonMangoldt_nonneg
        unfold S
        positivity
    · apply sum_le_sum
      intro d hd
      obtain ⟨rd,dy⟩ := mem_Ioc.mp hd
      have l := quot (y:=y) (by omega : 0<d) (dy.trans hx)
      have v := ih d hd
      have t : 0 ≤ Λ d := vonMangoldt_nonneg
      rw [small (Nat.div_le_self y d)]
      calc
        _ = c * Λ d * (x * (↑(y/d):ℝ)) := by ring
        _ ≤ c * Λ d * (2*y*(↑(x/d):ℝ)) := by gcongr
        _ = 2*y * (Λ d * (c*(↑(x/d):ℝ))) := by ring
        _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ)<2*y)
  calc
    _ = c*x*(2*(y:ℝ)*Real.log r) := by ring
    _ ≤ c*x*(∑ d ∈ Ioc r y, Λ d * S y (y/d)) :=
      mul_le_mul_of_nonneg_left (gain hr) (by positivity)
    _ ≤ _ := le.trans (mul_le_mul_of_nonneg_left (upper (pos.trans_le hx)) (by positivity))

end SmoothMass396

/- Uniform positive frequency up to the square of the threshold parameter. -/
namespace SmoothMass396
open Finset Filter
open scoped Classical

theorem stretch (b : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ r x : ℕ, 2 ≤ r → x ≤ r^b → c*x ≤ S (r^16) x := by
  induction b with
  | zero =>
    refine ⟨1,by norm_num,le_rfl,?_⟩
    intro r x hr hx
    rw [small (hx.trans (Nat.pow_le_pow_right (by omega : 0<r) (by decide : 0≤16))),one_mul]
  | succ b ih =>
    obtain ⟨c,hc,cu,ih⟩ := ih
    let B : ℝ := (b:ℝ)+1
    have B1 : 1≤B := by unfold B; simp
    have Bp : 0<B := by linarith
    have cu' : c/B≤1 := (div_le_iff₀ Bp).mpr (by linarith)
    refine ⟨c/B,div_pos hc Bp,cu',?_⟩
    intro r x hr hx
    by_cases sm : x≤r^16
    · rw [small sm]
      exact mul_le_of_le_one_left (by positivity) cu'
    have hp : 0<r := by omega
    have xp : 0<x := by omega
    have logp : 0<Real.log r := Real.log_pos (by exact_mod_cast (show 1<r by omega))
    have logb : Real.log x ≤ B*Real.log r := by
      have ll : Real.log x ≤ Real.log ((r:ℝ)^(b+1)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hx)
      rw [Real.log_pow,Nat.cast_succ] at ll
      exact ll
    have grow := extend (r:=r) (x:=x) hr (by omega) hc (by
      intro d hd
      have rd := (mem_Ioc.mp hd).1
      apply ih r _ hr
      calc
        _ ≤ x/r := Nat.div_le_div_left rd.le hp
        _ ≤ r^(b+1)/r := Nat.div_le_div_right hx
        _ = r^b := by rw [pow_succ,Nat.mul_div_cancel _ hp])
    apply le_of_mul_le_mul_right _ (mul_pos Bp logp)
    calc
      _ = c*x*Real.log r := by field_simp
      _ ≤ _ := grow.trans (mul_le_mul_of_nonneg_left logb (by unfold S; positivity))

theorem cover (u : ℕ) (hu : 1≤u) : ∃ c : ℝ, 0<c ∧
    ∀ᶠ T : ℕ in atTop, ∀ q : ℕ, 0<q → q≤T →
      c*(q*T:ℕ) ≤ (((range (q*T)).filter (fun n => ∀ p : ℕ,
        p.Prime → p ∣ n+1 → p^u ≤ T)).card:ℝ) := by
  obtain ⟨c,hc,_,hf⟩ := stretch (64*u)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2^(16*u))] with T ht
  intro q _ hq
  let P := fun r : ℕ => r^(16*u)≤T
  let r := Nat.findGreatest P T
  have tn : 2≤T := (Nat.le_self_pow (by omega : 16*u≠0) 2).trans ht
  have hr : 2≤r := Nat.le_findGreatest (P:=P) tn ht
  have low : r^(16*u)≤T := Nat.findGreatest_spec (P:=P) tn ht
  have high : T<(r+1)^(16*u) := by
    by_contra! h
    have hb := (Nat.le_self_pow (by omega : 16*u≠0) (r+1)).trans h
    exact Nat.findGreatest_is_greatest (P:=P) (show r<r+1 by omega) hb h
  have lim : q*T ≤ r^(64*u) := by
    have l : r+1≤r^2 := by nlinarith
    calc
      q*T ≤ T^2 := by rw [sq];exact Nat.mul_le_mul_right _ hq
      _ ≤ ((r^2)^(16*u))^2 := Nat.pow_le_pow_left
        (high.le.trans (Nat.pow_le_pow_left l _)) _
      _ = _ := by rw [←pow_mul,←pow_mul];congr 1; ring
  refine (hf r _ hr lim).trans ?_
  unfold S
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun n : ℕ => n-1) ?_ ?_
  · intro n hn
    obtain ⟨hi,g⟩ := mem_filter.mp hn
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (show n-1 < q*T by omega),?_⟩
    intro p pp dv
    rw [Nat.sub_add_cancel a] at dv
    exact (Nat.pow_le_pow_left (g p pp dv) u).trans (by rwa [←pow_mul])
  · intro x hx y hy eq
    have a := (mem_Icc.mp (mem_filter.mp hx).1).1
    have b := (mem_Icc.mp (mem_filter.mp hy).1).1
    dsimp at eq
    omega

end SmoothMass396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H3_R1_H3_R1.H1 := SmoothMass396.cover
