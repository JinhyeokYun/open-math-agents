import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @JinhyeokYun
/-!
Changing the cutoff from T to q*T at fixed offsets costs o(T) samples.
A moving Mertens interval bounds the union of all exceptional rows.
-/

namespace MertensWeighted396
open Finset Real ArithmeticFunction

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, vonMangoldt d/(d:ℝ)

private theorem log_sum (n : ℕ) :
    (∑ i ∈ range n, Real.log (i+1:ℕ))= Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul]
    · exact add_comm ..
    · positivity
    · positivity

theorem sum_floor_mangoldt (n : ℕ) :
    (∑ d ∈ Ioc 0 n, vonMangoldt d * (n/d:ℕ))=Real.log n.factorial := by
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ i ∈ range n, if d∣i+1 then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [Nat.card_multiples,nsmul_eq_mul,mul_comm]
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 n, if d∣i+1 then vonMangoldt d else 0 := sum_comm
    _ = ∑ i ∈ range n, Real.log (i+1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter,←vonMangoldt_sum]
      congr 1
      apply Finset.ext
      intro d
      constructor
      · intro hit
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hit).2,by omega⟩
      · intro hit
        have div := (Nat.mem_divisors.mp hit).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos div (by omega),
          (Nat.le_of_dvd (by omega) div).trans (mem_range.mp hi)⟩,div⟩
    _ = _ := log_sum n

private theorem floor_bounds (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  · apply (div_le_iff₀ pos).mpr
    have bound : n≤(n/d+1)*d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]
      omega
    exact_mod_cast bound

private theorem scaled_between (n : ℕ) :
    Real.log n.factorial ≤ n*mangoldtHarmonic n ∧
      n*mangoldtHarmonic n ≤ Real.log n.factorial + Chebyshev.psi n := by
  have rewrite_sum : (n:ℝ)*mangoldtHarmonic n =
      ∑ d ∈ Ioc 0 n, vonMangoldt d*((n:ℝ)/d) := by
    rw [mangoldtHarmonic,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [rewrite_sum,←sum_floor_mangoldt,Chebyshev.psi,Nat.floor_natCast,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).1 vonMangoldt_nonneg
  · apply sum_le_sum
    intro d hd
    have b := mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).2
      (vonMangoldt_nonneg (n:=d))
    simpa [mul_add] using b

/-- The harmonic von Mangoldt sum differs from log n by an absolute constant.
This is the weighted form needed for moving-window Mertens estimates. -/
theorem harmonic_log_bounds (n : ℕ) (hn : 0<n) :
    Real.log n-1 ≤ mangoldtHarmonic n ∧
      mangoldtHarmonic n ≤ Real.log n+(Real.log 4+4) := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have lp : 0≤Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have stir := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have lower : (n:ℝ)*Real.log n-n≤Real.log n.factorial := by linarith
  have upper : Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
    rw [←log_sum]
    calc
      _ ≤ ∑ _i ∈ range n, Real.log n := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hi))
      _ = _ := by simp
  obtain ⟨lo,hi⟩ := scaled_between n
  have psi := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤n by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      (n:ℝ)*(Real.log n-1) = n*Real.log n-n := by ring
      _ ≤ _ := lower.trans lo
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      _ ≤ _ := hi
      _ ≤ (n:ℝ)*Real.log n + (Real.log 4+4)*n := add_le_add upper psi
      _ = (n:ℝ)*(Real.log n+(Real.log 4+4)) := by ring

noncomputable def primeLogWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)

private theorem weighted_split (a b : ℕ) (hab : a≤b) :
    mangoldtHarmonic b - mangoldtHarmonic a =
      primeLogWindow a b + ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime), vonMangoldt n/(n:ℝ) := by
  have split : mangoldtHarmonic a + (∑ d ∈ Ioc a b, vonMangoldt d/(d:ℝ)) =
      mangoldtHarmonic b := by
    rw [mangoldtHarmonic,mangoldtHarmonic,←sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]
  rw [←split,add_sub_cancel_left]
  unfold primeLogWindow
  have prime : (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, vonMangoldt p/(p:ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [prime,sum_filter_add_sum_filter_not]

/-- Weighted Mertens interval estimate using only Chebyshev's elementary
square-root bound for the prime-power remainder. The constant is uniform in
both endpoints while the upper endpoint stays below the square of the lower. -/
theorem prime_log_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 0<a → a≤b → b≤a^2 →
      |primeLogWindow a b-(Real.log b-Real.log a)|≤C := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max 0 c
  have Kpos : 0≤K := le_max_left _ _
  have logpos : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K+Real.log 4+5,by linarith,?_⟩
  intro a b ha hab hsq
  let F := (Ioc a b).filter (fun n => ¬n.Prime)
  let G := (Ioc 0 b).filter (fun n => ¬n.Prime)
  have pos : 0<(a:ℝ) := by exact_mod_cast ha
  have sub : F⊆G := by
    intro n hn
    have h := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioc_subset_Ioc_left (Nat.zero_le _) h.1,h.2⟩
  have hb : Real.sqrt (b:ℝ) ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨pos.le,by exact_mod_cast hsq⟩
  have bound : ∑ n ∈ F, vonMangoldt n/(n:ℝ) ≤ K := by
    calc
      _ ≤ ∑ n ∈ F, vonMangoldt n/(a:ℝ) := by
        apply sum_le_sum
        intro n hn
        have more := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg pos (by exact_mod_cast more.le)
      _ ≤ ∑ n ∈ G, vonMangoldt n/(a:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg vonMangoldt_nonneg pos.le)
      _ = (Chebyshev.psi b-Chebyshev.theta b)/(a:ℝ) := by
        rw [←Finset.sum_div,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ (K*a)/(a:ℝ) := by
        apply (div_le_div_iff_of_pos_right pos).mpr
        calc
          _ ≤ c*Real.sqrt b := hc b
          _ ≤ K*Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hb Kpos
      _ = _ := mul_div_cancel_right₀ _ pos.ne'
  have nonneg : 0≤∑ n ∈ F, vonMangoldt n/(n:ℝ) :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have eq := weighted_split a b hab
  change mangoldtHarmonic b - mangoldtHarmonic a =
    primeLogWindow a b + ∑ n ∈ F, vonMangoldt n/(n:ℝ) at eq
  obtain ⟨loa,hia⟩ := harmonic_log_bounds a ha
  obtain ⟨lob,hib⟩ := harmonic_log_bounds b (ha.trans_le hab)
  rw [abs_le]
  constructor <;> linarith

end MertensWeighted396

namespace MertensWeighted396
open Finset Real

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem abel_identity (E w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (E (i+1)-E i)*w (i+1)) =
      E n*w n-E 0*w 0+∑ i ∈ range n, E i*(w i-w (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring

private theorem abel_bound (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (e0 : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (positive : ∀ i, 0≤w i)
    (decreases : ∀ i, w (i+1)≤w i) :
    |∑ i ∈ range n, (E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  rw [abel_identity,e0,zero_mul,sub_zero]
  have second : |∑ i ∈ range n, E i*(w i-w (i+1))|≤C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (decreases i))]
        exact mul_le_mul_of_nonneg_right (bounded i (mem_range.mp hi).le) (sub_nonneg.mpr (decreases i))
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n| + |∑ i ∈ range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n + C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg (positive n)]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded n le_rfl) (positive n)) second
    _ = _ := by ring

noncomputable def primeRecipWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, (p:ℝ)⁻¹

private theorem window_step {a x : ℕ} (h : a≤x) (f : ℕ → ℝ) :
    (∑ p ∈ (Ioc a (x+1)).filter Nat.Prime, f p) =
      (∑ p ∈ (Ioc a x).filter Nat.Prime, f p) + if (x+1).Prime then f (x+1) else 0 := by
  have split := Ioc_union_Ioc_eq_Ioc h (Nat.le_succ x)
  rw [←split,filter_union,sum_union, Nat.Ioc_succ_singleton]
  · by_cases prime : (x+1).Prime <;> simp [sum_filter,prime]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem log_step {y z : ℝ} (hy : 0<y) (hz : 0<z) :
    (z-y)*z⁻¹ ≤ Real.log z-Real.log y ∧
      Real.log z-Real.log y ≤ (z-y)*y⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hy)
  have l := Real.one_sub_inv_le_log_of_pos (div_pos hz hy)
  rw [Real.log_div hz.ne' hy.ne'] at h l
  constructor
  · calc
      _ = 1-(z/y)⁻¹ := by field_simp
      _ ≤ _ := l
  · calc
      _ ≤ _ := h
      _ = _ := by field_simp

/-- A discrete Abel estimate on the integer log grid. It converts the
uniformly bounded weighted Mertens error into a reciprocal-prime estimate
with an explicit vanishing factor 1/log a. -/
theorem reciprocal_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
      |primeRecipWindow a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨C,hC,uniform⟩ := prime_log_window_bound
  refine ⟨C+Real.log 2,by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)],?_⟩
  intro a b ha hab hsq
  let n := b-a
  let y (i : ℕ) := Real.log (a+i:ℕ)
  let w (i : ℕ) := (y i)⁻¹
  let E (i : ℕ) := primeLogWindow a (a+i)-(y i-y 0)
  let A (i : ℕ) := primeRecipWindow a (a+i)
  let L (i : ℕ) := Real.log (y i)
  have endpt : a+n=b := by dsimp [n]; omega
  have ypos (i : ℕ) : 0<y i := Real.log_pos (by exact_mod_cast (show 1<a+i by omega))
  have increasing (i : ℕ) : y i≤y (i+1) :=
    Real.log_le_log (by exact_mod_cast (show 0<a+i by omega)) (by exact_mod_cast (show a+i≤a+(i+1) by omega))
  have decreasing (i : ℕ) : w (i+1)≤w i := inv_anti₀ (ypos i) (increasing i)
  have ydiff (i : ℕ) : y (i+1)-y i≤Real.log 2 := by
    have lower : (0:ℝ)<(a+i:ℕ) := by exact_mod_cast (show 0<a+i by omega)
    have cmp : (a+(i+1):ℕ)≤2*(a+i) := by omega
    have bound : ((a+(i+1):ℕ):ℝ)≤2*(a+i:ℕ) := by exact_mod_cast cmp
    have logbound := Real.log_le_log (by positivity) bound
    rw [Real.log_mul (by norm_num) lower.ne'] at logbound
    change Real.log (a+(i+1):ℕ)-Real.log (a+i:ℕ)≤Real.log 2
    linarith
  have Ezero : E 0 = 0 := by simp [E,primeLogWindow]
  have Ebound (i : ℕ) (hi : i≤n) : |E i|≤C := by
    simpa [E,y] using uniform a (a+i) (by omega) (by omega) (by omega)
  have abel := abel_bound E w n C Ezero Ebound (fun i => (inv_pos.mpr (ypos i)).le) decreasing
  have relation (i : ℕ) : A (i+1)-A i =
      (E (i+1)-E i)*w (i+1)+(y (i+1)-y i)*w (i+1) := by
    have w1 := window_step (a:=a) (x:=a+i) (by omega) (fun d => Real.log d/(d:ℝ))
    have w2 := window_step (a:=a) (x:=a+i) (by omega) (fun d => (d:ℝ)⁻¹)
    change primeLogWindow a (a+i+1) = primeLogWindow a (a+i) + _ at w1
    change primeRecipWindow a (a+i+1) = primeRecipWindow a (a+i) + _ at w2
    change primeRecipWindow a (a+i+1)-primeRecipWindow a (a+i) = _
    rw [w2]
    dsimp only [E]
    rw [show a+(i+1)=a+i+1 by omega,w1]
    by_cases prime : (a+i+1).Prime
    · rw [if_pos prime,if_pos prime]
      have nz := (ypos (i+1)).ne'
      change _ = (_+y (i+1)/(_ : ℝ)-_-_)* (y (i+1))⁻¹+_* (y (i+1))⁻¹
      field_simp
      ring
    · rw [if_neg prime,if_neg prime]
      ring
  let W := ∑ i ∈ range n, (y (i+1)-y i)*w (i+1)
  have actual : A n-A 0 = (∑ i ∈ range n, (E (i+1)-E i)*w (i+1))+W := by
    rw [←telescope A n,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => relation i)
  have gap (i : ℕ) : 0≤L (i+1)-L i-(y (i+1)-y i)*w (i+1) ∧
      L (i+1)-L i-(y (i+1)-y i)*w (i+1) ≤ Real.log 2*(w i-w (i+1)) := by
    obtain ⟨lo,hi⟩ := log_step (ypos i) (ypos (i+1))
    change (y (i+1)-y i)*w (i+1) ≤ L (i+1)-L i at lo
    change L (i+1)-L i≤(y (i+1)-y i)*w i at hi
    refine ⟨sub_nonneg.mpr lo,?_⟩
    calc
      _ ≤ (y (i+1)-y i)*(w i-w (i+1)) := by linarith only [hi]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ydiff i) (sub_nonneg.mpr (decreasing i))
  have err0 : 0≤L n-L 0-W := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    exact sum_nonneg (fun i _ => (gap i).1)
  have err1 : L n-L 0-W≤Real.log 2*w 0 := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range n, Real.log 2*(w i-w (i+1)) :=
        sum_le_sum (fun i _ => (gap i).2)
      _ = Real.log 2*(w 0-w n) := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(inv_pos.mpr (ypos n)).le] :
        w 0-w n≤w 0) (Real.log_nonneg (by norm_num))
  have A0 : A 0=0 := by simp [A,primeRecipWindow]
  have wanted : |A n-(L n-L 0)| ≤ (C+Real.log 2)*w 0 := by
    rw [abs_le] at abel ⊢
    rw [A0,sub_zero] at actual
    constructor <;> linarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (inv_pos.mpr (ypos 0)).le]
  simpa only [A,L,w,y,endpt,Nat.add_zero,div_eq_mul_inv] using wanted

end MertensWeighted396

namespace RoughLimit396
open Finset Real MertensWeighted396

private lemma join_windows {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    primeRecipWindow a c + primeRecipWindow c b = primeRecipWindow a b := by
  unfold primeRecipWindow
  rw [← Ioc_union_Ioc_eq_Ioc hac hcb, filter_union, sum_union]
  apply Disjoint.mono (filter_subset ..) (filter_subset ..)
  exact Ioc_disjoint_Ioc_of_le le_rfl

/-- Uniform reciprocal-prime estimate with no upper restriction on b. -/
theorem reciprocal_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, 1 < a → a ≤ b →
    |primeRecipWindow a b - (log (log b) - log (log a))| ≤ C / log a := by
  obtain ⟨C,hC,h⟩ := reciprocal_window_bound
  refine ⟨2*C, by positivity, ?_⟩
  intro a b ha hab
  have main (n : ℕ) : ∀ a : ℕ, 1 < a → a ≤ b → b - a = n →
      |primeRecipWindow a b - (log (log b) - log (log a))| ≤ 2*C / log a := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha hab hn
      have pos : 0 < log a := log_pos (by exact_mod_cast ha)
      by_cases small : b ≤ a^2
      · exact (h a b ha hab small).trans (div_le_div_of_nonneg_right (by linarith) pos.le)
      have strict : a < a^2 := by nlinarith
      have big : a^2 ≤ b := by omega
      have l := h a (a^2) ha strict.le le_rfl
      have r := ih (b-a^2) (by omega) (a^2) (by omega) big rfl
      rw [←join_windows strict.le big]
      calc
        _ = |(primeRecipWindow a (a^2) - (log (log (a^2:ℕ)) - log (log a))) +
            (primeRecipWindow (a^2) b - (log (log b) - log (log (a^2:ℕ))))| := by
              congr 1
              ring
        _ ≤ _ := by
          refine (abs_add_le ..).trans ((add_le_add l r).trans ?_)
          rw [Nat.cast_pow, log_pow]
          norm_num
          apply le_of_eq
          field_simp
          ring
  exact main _ a ha hab rfl

end RoughLimit396

namespace RoughLimit396
open Finset Real MertensWeighted396

private lemma log_log_floor {x : ℝ} {a : ℕ} (ha : 1 < a) (h : a ≤ ⌊x⌋₊) :
    |log (log x) - log (log ⌊x⌋₊)| ≤ log 2 / log a := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hf : (a : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
  have xp : 0 ≤ x := by
    by_contra! hneg
    rw [Nat.floor_of_nonpos hneg.le] at h
    omega
  have m := Nat.floor_le xp
  have pa := log_pos ha'
  have pm := log_pos (ha'.trans_le hf)
  have ma := log_le_log (by linarith : 0 < (a : ℝ)) hf
  have ym := log_le_log (by linarith : 0 < (⌊x⌋₊:ℝ)) m
  have px := pm.trans_le ym
  have bound : log x ≤ log 2 + log ⌊x⌋₊ := by
    rw [←log_mul (by norm_num) (by linarith : (⌊x⌋₊:ℝ) ≠ 0)]
    apply log_le_log (by linarith : 0 < x)
    linarith [Nat.lt_floor_add_one x]
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log pm ym)), ←log_div px.ne' pm.ne']
  calc
    _ ≤ log x / log ⌊x⌋₊ - 1 := log_le_sub_one_of_pos (div_pos px pm)
    _ ≤ log 2 / log ⌊x⌋₊ := by
      rw [sub_le_iff_le_add, div_le_iff₀ pm, add_mul, div_mul_cancel₀ _ pm.ne', one_mul]
      exact bound
    _ ≤ _ := div_le_div_of_nonneg_left (log_nonneg (by norm_num)) pa ma

/-- Uniform reciprocal-prime estimate for real endpoints. -/
theorem reciprocal_real_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 1 < ⌊x⌋₊ → x ≤ y →
    |primeRecipWindow ⌊x⌋₊ ⌊y⌋₊ - (log (log y) - log (log x))| ≤ C / log ⌊x⌋₊ := by
  obtain ⟨C,hC,h⟩ := reciprocal_bound
  refine ⟨C + log 2 + log 2, by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)], ?_⟩
  intro x y ha hxy
  have hab := Nat.floor_mono hxy
  have mid := h _ _ ha hab
  have l := log_log_floor (x:=x) ha le_rfl
  have r := log_log_floor (x:=y) ha hab
  rw [abs_le] at mid l r ⊢
  rw [add_div, add_div]
  constructor <;> linarith

end RoughLimit396

/- An unconditional reciprocal-prime estimate at moving power thresholds. -/
namespace RoughThreshold396
open Finset Filter Real MertensWeighted396 RoughLimit396
open scoped Topology
noncomputable section

def root (u T : ℕ) := exp (log T / u)

def band (u q T : ℕ) := (Ioc ⌊root u T⌋₊ ⌊root u (q*T)⌋₊).filter Nat.Prime

private lemma cut_iff {u T p : ℕ} (hu : 0 < u) (hT : 0 < T) (hp : p.Prime) :
    p ≤ ⌊root u T⌋₊ ↔ p^u ≤ T := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have up : 0 < (u:ℝ) := by positivity
  have tp : 0 < (T:ℝ) := by positivity
  rw [root,Nat.le_floor_iff (exp_pos _).le,←log_le_iff_le_exp pp,
    le_div_iff₀ up,mul_comm,←log_pow,log_le_log_iff (by positivity) tp]
  exact_mod_cast Iff.rfl

lemma band_iff {u q T p : ℕ} (hu : 0 < u) (hq : 0 < q) (hT : 0 < T) (hp : p.Prime) :
    p ∈ band u q T ↔ T < p^u ∧ p^u ≤ q*T := by
  rw [band,mem_filter,mem_Ioc,←not_le,cut_iff hu hT hp,cut_iff hu (Nat.mul_pos hq hT) hp]
  simp [hp]

private lemma log_ratio {u q T : ℕ} (hu : 0 < u) (hq : 0 < q) (hT : 1 < T) :
    log (log (root u (q*T))) - log (log (root u T)) =
      log (1 + log q / log T) := by
  have up : 0 < (u:ℝ) := by positivity
  have qp : 0 < (q:ℝ) := by positivity
  have tp : 0 < (T:ℝ) := by positivity
  have lt : 0 < log T := log_pos (by exact_mod_cast hT)
  have lq : 0 ≤ log q := log_nonneg (by exact_mod_cast hq)
  rw [root,root,log_exp,log_exp,Nat.cast_mul,log_mul qp.ne' tp.ne',
    ←log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

lemma window_zero (u q : ℕ) (hu : 0 < u) (hq : 0 < q) :
    Tendsto (fun T : ℕ => ∑ p ∈ band u q T, (p:ℝ)⁻¹) atTop (𝓝 0) := by
  have up : 0 < (u:ℝ) := by positivity
  have lg : Tendsto (fun T : ℕ => log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rg : Tendsto (fun T : ℕ => ⌊root u T⌋₊) atTop atTop := by
    exact tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (lg.atTop_div_const up))
  have lim : Tendsto (fun T : ℕ => log (1 + log q / log T)) atTop (𝓝 0) := by
    have s : Tendsto (fun T : ℕ => log q / log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop lg
    have one := (tendsto_const_nhds (x := (1:ℝ))).add s
    rw [add_zero] at one
    simpa only [log_one] using one.log one_ne_zero
  obtain ⟨C,_,h⟩ := reciprocal_real_bound
  have err : Tendsto (fun T : ℕ => C / log ⌊root u T⌋₊) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp rg))
  have mid (T : ℕ) (hT : 1 < T) (ha : 1 < ⌊root u T⌋₊) :
      |(∑ p ∈ band u q T, (p:ℝ)⁻¹) - log (1 + log q / log T)| ≤ C / log ⌊root u T⌋₊ := by
    rw [←log_ratio hu hq hT]
    apply h _ _ ha
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (by exact_mod_cast Nat.le_mul_of_pos_left T hq)) up.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using lim.sub err) (by simpa only [add_zero] using lim.add err)
  all_goals
    filter_upwards [eventually_gt_atTop (1:ℕ),rg.eventually (eventually_gt_atTop 1)] with T hT ha
    obtain ⟨l,r⟩ := abs_le.mp (mid T hT ha)
    linarith

end
end RoughThreshold396

/- Changing a prime power threshold from T to q*T affects o(T)
parameters on any fixed finite list of positive-injective linear-size maps. -/
namespace RoughThreshold396
open Filter Finset
open scoped Classical Topology
noncomputable section

def exceptional (u q T N : ℕ) : Finset ℕ :=
  (range N).filter fun t => ∃ p ∈ band u q T, p ∣ t+1

lemma exceptional_bound (u q T N : ℕ) :
    ((exceptional u q T N).card : ℝ) ≤ N * ∑ p ∈ band u q T, (p:ℝ)⁻¹ := by
  let P := band u q T
  let E (p : ℕ) := (range N).filter fun t => p ∣ t+1
  have sub : exceptional u q T N ⊆ P.biUnion E := by
    intro t ht
    obtain ⟨r,p,hp,d⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨r,d⟩⟩
  have c : (exceptional u q T N).card ≤ ∑ p ∈ P, (E p).card :=
    (card_le_card sub).trans card_biUnion_le
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, ((E p).card : ℝ) := by exact_mod_cast c
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      dsimp only [E]
      rw [Nat.card_multiples,←div_eq_mul_inv]
      exact Nat.cast_div_le

def rows (F : ℕ → ℕ → ℕ) (m u T B : ℕ) :=
  (range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ F t i → p^u ≤ B

private lemma valid_pos {n u B : ℕ} (hu : 0 < u)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p^u ≤ B) : 0 < n := by
  by_contra! le
  obtain ⟨p,l,hp⟩ := Nat.exists_infinite_primes (B+1)
  have h' := h p hp (by rw [Nat.eq_zero_of_le_zero le]; exact dvd_zero _)
  have pp : p ≤ p^u := by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ u from hu))
  omega

lemma rows_bound (q m u A T : ℕ) (F : ℕ → ℕ → ℕ)
    (hq : 0 < q) (hu : 0 < u) (hT : 0 < T)
    (upper : ∀ t i : ℕ, i < m → F t i ≤ A * (t+1))
    (inj : ∀ t t' i : ℕ, i < m → 0 < F t i → F t i = F t' i → t = t') :
    |((rows F m u T T).card : ℝ) / T - ((rows F m u T (q*T)).card : ℝ) / T| ≤
      (m:ℝ) * A * ∑ p ∈ band u q T, (p:ℝ)⁻¹ := by
  let U := rows F m u T (q*T)
  let V := rows F m u T T
  let Z := exceptional u q T (A*T)
  let D (i : ℕ) := U.filter fun t => F t i - 1 ∈ Z
  have sub : V ⊆ U := by
    intro t ht
    obtain ⟨r,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨r,fun i hi p hp d => (h i hi p hp d).trans (Nat.le_mul_of_pos_left _ hq)⟩
  have cover : U \ V ⊆ (range m).biUnion D := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    obtain ⟨r,h⟩ := mem_filter.mp ht
    have bad : ¬ ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ F t i → p^u ≤ T :=
      fun good => hn (mem_filter.mpr ⟨r,good⟩)
    push Not at bad
    obtain ⟨i,hi,p,hp,d,hpT⟩ := bad
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨ht,?_⟩⟩
    have pos := valid_pos hu (h i hi)
    have up := (upper t i hi).trans (Nat.mul_le_mul_left A (Nat.succ_le_of_lt (mem_range.mp r)))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),p,
      (band_iff hu hq hT hp).mpr ⟨hpT,h i hi p hp d⟩, by rwa [Nat.sub_add_cancel pos]⟩
  have each (i : ℕ) (hi : i ∈ range m) : (D i).card ≤ Z.card := by
    refine card_le_card_of_injOn (fun t => F t i - 1) (fun t ht => (mem_filter.mp ht).2) ?_
    intro t ht t' ht' heq
    have pos := valid_pos hu ((mem_filter.mp (mem_filter.mp ht).1).2 i (mem_range.mp hi))
    have pos' := valid_pos hu ((mem_filter.mp (mem_filter.mp ht').1).2 i (mem_range.mp hi))
    apply inj t t' i (mem_range.mp hi) pos
    change F t i - 1 = F t' i - 1 at heq
    omega
  have count : (U \ V).card ≤ m * Z.card := by
    refine ((card_le_card cover).trans card_biUnion_le).trans ?_
    simpa using sum_le_sum each
  have cnt : ((U \ V).card:ℝ) ≤ m * (Z.card:ℝ) := by exact_mod_cast count
  have tp : 0 < (T:ℝ) := by positivity
  rw [abs_sub_comm,←sub_div,←Nat.cast_sub (card_le_card sub), ←card_sdiff_of_subset sub,
    abs_of_nonneg (by positivity),div_le_iff₀ tp]
  refine (cnt.trans (mul_le_mul_of_nonneg_left (exceptional_bound u q T (A*T))
    (by positivity : 0 ≤ (m:ℝ)))).trans_eq ?_
  rw [Nat.cast_mul]
  ring

theorem threshold (q m u A : ℕ) (F : ℕ → ℕ → ℕ)
    (hq : 0 < q) (hu : 0 < u)
    (upper : ∀ t i : ℕ, i < m → F t i ≤ A * (t+1))
    (inj : ∀ t t' i : ℕ, i < m → 0 < F t i → F t i = F t' i → t = t') :
    Tendsto (fun T : ℕ => ((rows F m u T T).card : ℝ) / T -
      ((rows F m u T (q*T)).card : ℝ) / T) atTop (𝓝 0) := by
  have lim := (window_zero u q hu hq).const_mul ((m:ℝ)*A)
  rw [mul_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  rw [Real.dist_eq,sub_zero]
  exact rows_bound q m u A T F hq hu hT upper inj

theorem ap_threshold (q a m u : ℕ) (hq : 0 < q) (hu : 0 < u) :
    Tendsto (fun T : ℕ =>
      (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
        p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T -
      (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
        p ∣ q*(t+1)-1-a-i → p^u ≤ q*T).card : ℝ) / T) atTop (𝓝 0) := by
  refine threshold q m u q (fun t i => q*(t+1)-1-a-i) hq hu ?_ ?_
  · intro t i hi
    omega
  · intro t t' i hi pos same
    have e : q*(t+1) = q*(t'+1) := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hq e)

end
end RoughThreshold396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H2 := RoughThreshold396.ap_threshold
