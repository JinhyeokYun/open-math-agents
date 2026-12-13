import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
The cumulative mass of primes at log p / log T with weights 1/p
has a uniform error by elementary Mertens bounds. A marked-subset
recurrence transfers this to k-element subsets with an additive
cutoff, including an explicit diagonal error. Only finitely many
cardinalities contribute to the signed product sum.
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

namespace RoughLimit396
open Finset Real Filter MertensWeighted396
open scoped Topology
noncomputable section

def band (u T : ℕ) : Finset ℕ :=
  (range (T+1)).filter fun p => p.Prime ∧ T < p^u

def point (T p : ℕ) : ℝ := log p / log T

def cutoff (u T : ℕ) : ℝ := exp ((1/(u:ℝ)) * log T)

def cap (u : ℕ) (y : ℝ) : ℝ := min 1 (max (1/(u:ℝ)) y)

def curve (u : ℕ) (y : ℝ) : ℝ := log (cap u y) - log (1/(u:ℝ))

def cdf (P : Finset ℕ) (x : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ p ∈ P, if x p ≤ y then (p:ℝ)⁻¹ else 0

private lemma range_slope {u : ℕ} (hu : 0 < u) :
    (0:ℝ) < 1/(u:ℝ) ∧ (1:ℝ)/(u:ℝ) ≤ 1 := by
  constructor
  · positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast hu : (1:ℝ) ≤ u) (by positivity)

lemma band_point_iff {u T p : ℕ} (hu : 0 < u) (hT : 1 < T) (hp : p.Prime) :
    T < p^u ↔ 1/(u:ℝ) < point T p := by
  have tp : 0 < (T:ℝ) := by positivity
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have lt : 0 < log T := log_pos (by exact_mod_cast hT)
  have up : 0 < (u:ℝ) := by positivity
  rw [point, div_lt_div_iff₀ up lt, one_mul, mul_comm, ←log_pow,
    log_lt_log_iff tp (by positivity)]
  exact_mod_cast Iff.rfl

lemma point_one_iff {T p : ℕ} (hT : 1 < T) (hp : p.Prime) :
    point T p ≤ 1 ↔ p ≤ T := by
  have tp : 0 < (T:ℝ) := by positivity
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have lt : 0 < log T := log_pos (by exact_mod_cast hT)
  rw [point, div_le_iff₀ lt, one_mul, log_le_log_iff pp tp]
  exact_mod_cast Iff.rfl

private lemma point_floor_iff {T p : ℕ} (hT : 1 < T) (hp : p.Prime) (y : ℝ) :
    p ≤ ⌊exp (y*log T)⌋₊ ↔ point T p ≤ y := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have lt : 0 < log T := log_pos (by exact_mod_cast hT)
  rw [Nat.le_floor_iff (exp_pos _).le, point, div_le_iff₀ lt, log_le_iff_le_exp pp]

private lemma cdf_eq_window {u T : ℕ} (hu : 0 < u) (hT : 1 < T) (y : ℝ) :
    cdf (band u T) (point T) y =
      primeRecipWindow ⌊cutoff u T⌋₊ ⌊exp (cap u y * log T)⌋₊ := by
  rw [cdf,←sum_filter,primeRecipWindow]
  refine sum_congr ?_ (by intros; rfl)
  ext p
  simp only [band,mem_filter,mem_range, Nat.lt_succ_iff, mem_Ioc]
  by_cases hp : p.Prime
  · rw [band_point_iff hu hT hp, ←point_one_iff hT hp, cutoff, ←not_le (a := p) (b := ⌊exp (1/(u:ℝ)*log T)⌋₊),
      point_floor_iff hT hp, point_floor_iff hT hp]
    simp only [hp,cap,le_min_iff,le_max_iff]
    grind
  · simp [hp]

lemma cdf_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u T : ℕ, 0 < u → 1 < T → 1 < ⌊cutoff u T⌋₊ →
    ∀ y : ℝ, |cdf (band u T) (point T) y - curve u y| ≤ C / log ⌊cutoff u T⌋₊ := by
  obtain ⟨C,hC,h⟩ := reciprocal_real_bound
  refine ⟨C,hC,?_⟩
  intro u T hu hT ha y
  obtain ⟨pa,ba⟩ := range_slope hu
  have ac : 1/(u:ℝ) ≤ cap u y := le_min ba (le_max_left _ _)
  have pc := pa.trans_le ac
  have lt : 0 < log T := log_pos (by exact_mod_cast hT)
  have bound := h (cutoff u T) (exp (cap u y * log T)) ha
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ac lt.le))
  rw [cdf_eq_window hu hT,curve]
  unfold cutoff at *
  rw [log_exp,log_exp,log_mul pc.ne' lt.ne',log_mul pa.ne' lt.ne',add_sub_add_right_eq_sub] at bound
  exact bound

lemma cutoff_grows {u : ℕ} (hu : 0 < u) :
    Tendsto (fun T : ℕ => ⌊cutoff u T⌋₊) atTop atTop := by
  have grow : Tendsto (fun T : ℕ => log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    (grow.const_mul_atTop (range_slope hu).1))

lemma atom_bound {u T : ℕ} (hu : 0 < u) (hT : 1 < T) (ha : 1 < ⌊cutoff u T⌋₊) :
    ∀ p ∈ band u T, (p:ℝ)⁻¹ ≤ (⌊cutoff u T⌋₊:ℝ)⁻¹ := by
  intro p hp
  obtain ⟨pr,large⟩ := (mem_filter.mp hp).2
  have h : ⌊cutoff u T⌋₊ < p := lt_of_not_ge fun e =>
    ((band_point_iff hu hT pr).mp large).not_ge ((point_floor_iff hT pr _).mp e)
  exact inv_anti₀ (by exact_mod_cast (show 0 < ⌊cutoff u T⌋₊ by omega)) (by exact_mod_cast h.le)

end
end RoughLimit396

/-! Weighted subset sums. A new element pays for each of the k+1
ways to mark an element of a larger subset. Repeated elements cause
an explicit error even at a moving cutoff. -/

namespace RoughLimit396
open Finset
noncomputable section

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹
def w (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p : ℝ)⁻¹
def tot (P : Finset ℕ) (k : ℕ) : ℝ := ∑ S ∈ P.powersetCard k, w S
def multi (P : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∑ S ∈ P.powersetCard k, if (∑ p ∈ S, x p) ≤ y then w S else 0

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P :=
  sum_nonneg fun _ _ => by positivity

theorem w_nonneg (S : Finset ℕ) : 0 ≤ w S :=
  prod_nonneg fun _ _ => by positivity

theorem tot_nonneg (P : Finset ℕ) (k : ℕ) : 0 ≤ tot P k :=
  sum_nonneg fun S _ => w_nonneg S

theorem multi_nonneg (P : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    0 ≤ multi P x k y := by
  apply sum_nonneg
  intro S _
  split
  · exact w_nonneg S
  · exact le_rfl

private theorem mark (P : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ) :
    (∑ p ∈ P, ∑ S ∈ (P.powersetCard k).filter (fun S => p ∉ S), f (insert p S)) =
      ((k:ℝ)+1) * ∑ T ∈ P.powersetCard (k+1), f T := by
  have aux (p : ℕ) (hp : p ∈ P) :
      (∑ S ∈ (P.powersetCard k).filter (fun S => p ∉ S), f (insert p S)) =
        ∑ T ∈ (P.powersetCard (k+1)).filter (fun T => p ∈ T), f T := by
    refine sum_bij' (fun S _ => insert p S) (fun T _ => T.erase p) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨sub, card, np⟩ : S ⊆ P ∧ S.card = k ∧ p ∉ S := by
        simpa [mem_powersetCard, and_assoc] using hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp sub,
        by rw [card_insert_of_notMem np, card]⟩, mem_insert_self ..⟩
    · intro T ht
      obtain ⟨h,pt⟩ := mem_filter.mp ht
      obtain ⟨sub,card⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub,
        by rw [card_erase_of_mem pt,card]; omega⟩,notMem_erase _ _⟩
    · intro S hs
      exact erase_insert (mem_filter.mp hs).2
    · intro T ht
      exact insert_erase (mem_filter.mp ht).2
    · exact fun _ _ => rfl
  rw [sum_congr rfl aux]
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  have eq : P.filter (fun p => p ∈ T) = T := by
    ext p
    exact mem_filter.trans ⟨fun z => z.2, fun h => ⟨sub h,h⟩⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card,Nat.cast_add,Nat.cast_one]

private theorem repeated (P : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    (∑ p ∈ P, (p:ℝ)⁻¹ * multi P x k (y - x p)) - ((k:ℝ)+1) * multi P x (k+1) y =
      ∑ S ∈ P.powersetCard k, ∑ p ∈ S, (p:ℝ)⁻¹ *
        (if (∑ i ∈ S, x i) ≤ y - x p then w S else 0) := by
  let g (p : ℕ) (S : Finset ℕ) : ℝ :=
    (p:ℝ)⁻¹ * (if (∑ i ∈ S, x i) ≤ y - x p then w S else 0)
  let f (T : Finset ℕ) : ℝ := if (∑ i ∈ T, x i) ≤ y then w T else 0
  have fresh (p : ℕ) (S : Finset ℕ) (h : p ∉ S) : g p S = f (insert p S) := by
    simp only [g, f, sum_insert h, w, prod_insert h, le_sub_iff_add_le, mul_ite, mul_zero]
    rw [add_comm (x p)]
  have split (p : ℕ) :
      (p:ℝ)⁻¹ * multi P x k (y-x p) =
        (∑ S ∈ P.powersetCard k, if p ∈ S then g p S else 0) +
          ∑ S ∈ (P.powersetCard k).filter (fun S => p ∉ S), f (insert p S) := by
    rw [multi, mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    change g p S = _
    by_cases h : p ∈ S
    · simp [h]
    · simp [h, fresh p S h]
  rw [sum_congr rfl (fun p _ => split p), sum_add_distrib, mark P k f]
  change _ + ((k:ℝ)+1)*multi P x (k+1) y - ((k:ℝ)+1)*multi P x (k+1) y = _
  rw [add_sub_cancel_right, sum_comm]
  refine sum_congr rfl fun S hs => ?_
  have sub := (mem_powersetCard.mp hs).1
  have eq : P.filter (fun p => p ∈ S) = S := by
    ext p
    exact mem_filter.trans ⟨fun z => z.2, fun h => ⟨sub h,h⟩⟩
  rw [← sum_filter,eq]

private theorem diag_nonneg (P : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    ((k:ℝ)+1) * multi P x (k+1) y ≤ ∑ p ∈ P, (p:ℝ)⁻¹ * multi P x k (y - x p) := by
  rw [← sub_nonneg, repeated]
  refine sum_nonneg fun S _ => sum_nonneg fun p _ => mul_nonneg (by positivity) ?_
  exact ite_nonneg (w_nonneg S) le_rfl

theorem diag_bound (P : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) (y d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ p ∈ P, (p:ℝ)⁻¹ ≤ d) :
    |(∑ p ∈ P, (p:ℝ)⁻¹ * multi P x k (y - x p)) - ((k:ℝ)+1) * multi P x (k+1) y|
      ≤ (k:ℝ) * d * tot P k := by
  rw [abs_of_nonneg (sub_nonneg.mpr (diag_nonneg P x k y)), repeated, tot, mul_sum]
  refine sum_le_sum fun S hs => ?_
  obtain ⟨sub,c⟩ := mem_powersetCard.mp hs
  calc
    _ ≤ ∑ _p ∈ S, d * w S := by
      refine sum_le_sum fun p hm => ?_
      split
      · exact mul_le_mul_of_nonneg_right (hp p (sub hm)) (w_nonneg S)
      · rw [mul_zero]
        exact mul_nonneg hd (w_nonneg S)
    _ = _ := by rw [sum_const, nsmul_eq_mul, c, mul_assoc]

theorem tot_bound (P : Finset ℕ) (k : ℕ) : tot P k ≤ mass P ^ k := by
  induction k with
  | zero => simp [tot, w]
  | succ k ih =>
    have e := diag_nonneg P (fun _ => 0) k 0
    simp only [multi, sum_const_zero, sub_zero, le_refl, ite_true, ← sum_mul] at e
    change ((k:ℝ)+1) * tot P (k+1) ≤ mass P * tot P k at e
    calc
      _ ≤ ((k:ℝ)+1) * tot P (k+1) :=
        le_mul_of_one_le_left (tot_nonneg P _) (by simp)
      _ ≤ mass P * tot P k := e
      _ ≤ mass P * mass P ^ k := mul_le_mul_of_nonneg_left ih (mass_nonneg P)
      _ = _ := (pow_succ' _ _).symm



end
end RoughLimit396

namespace RoughLimit396
open Finset Real Filter
open scoped Topology
noncomputable section

private def mix (P : Finset ℕ) (x : ℕ → ℝ) (Q : Finset ℕ)
    (z : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ P, (p:ℝ)⁻¹ * multi Q z k (y - x p)

private lemma mix_swap (P : Finset ℕ) (x : ℕ → ℝ) (Q : Finset ℕ)
    (z : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    mix P x Q z k y = ∑ S ∈ Q.powersetCard k, w S * cdf P x (y - ∑ q ∈ S, z q) := by
  unfold mix multi cdf
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun p _ => ?_
  have e : (∑ q ∈ S, z q) ≤ y - x p ↔ x p ≤ y - ∑ q ∈ S, z q := by constructor <;> intro h <;> linarith
  simp only [e]
  split <;> ring

private lemma weighted_shift {α : Type} (A : Finset α) (W f g : α → ℝ) (e : ℝ)
    (hw : ∀ i ∈ A, 0 ≤ W i) (h : ∀ i ∈ A, |f i - g i| ≤ e) :
    |(∑ i ∈ A, W i * f i) - ∑ i ∈ A, W i * g i| ≤ (∑ i ∈ A, W i) * e := by
  rw [←sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i hi
  rw [←mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

/-- A coefficient for uniform transfer from a one-prime distribution
function to k-element subsets with a moving sum cutoff. -/
def factor (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => M * factor M k + (2*(k:ℝ) + 1) * M^k

lemma factor_nn {M : ℝ} (hM : 0 ≤ M) (k : ℕ) : 0 ≤ factor M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [factor]; positivity

/-- No regularity of a limiting distribution is needed. -/
theorem compare_multi
    (P : Finset ℕ) (x : ℕ → ℝ) (Q : Finset ℕ) (z : ℕ → ℝ)
    (M d : ℝ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (mP : mass P ≤ M) (mQ : mass Q ≤ M)
    (pP : ∀ p ∈ P, (p:ℝ)⁻¹ ≤ d) (pQ : ∀ p ∈ Q, (p:ℝ)⁻¹ ≤ d)
    (hc : ∀ y, |cdf P x y - cdf Q z y| ≤ d) (k : ℕ) (y : ℝ) :
    |multi P x k y - multi Q z k y| ≤ factor M k * d := by
  induction k generalizing y with
  | zero => by_cases h : 0 ≤ y <;> simp [multi, factor, h]
  | succ k ih =>
    have tP := (tot_bound P k).trans (pow_le_pow_left₀ (mass_nonneg P) mP k)
    have tQ := (tot_bound Q k).trans (pow_le_pow_left₀ (mass_nonneg Q) mQ k)
    have left : |mix P x P x k y - ((k:ℝ)+1) * multi P x (k+1) y| ≤ k*d*M^k :=
      (diag_bound P x k y d hd pP).trans (mul_le_mul_of_nonneg_left tP (by positivity))
    have right : |mix Q z Q z k y - ((k:ℝ)+1) * multi Q z (k+1) y| ≤ k*d*M^k :=
      (diag_bound Q z k y d hd pQ).trans (mul_le_mul_of_nonneg_left tQ (by positivity))
    have h1 : |mix P x P x k y - mix P x Q z k y| ≤ M*(factor M k*d) := by
      exact (weighted_shift P (fun p => (p:ℝ)⁻¹) (fun p => multi P x k (y-x p))
        (fun p => multi Q z k (y-x p)) _ (fun p _ => by positivity)
        (fun p _ => ih (y-x p))).trans
        (mul_le_mul_of_nonneg_right mP (mul_nonneg (factor_nn hM k) hd))
    have h2 : |mix P x Q z k y - mix Q z Q z k y| ≤ M^k*d := by
      rw [mix_swap,mix_swap]
      exact (weighted_shift _ w (fun S => cdf P x (y-∑ q ∈ S,z q))
        (fun S => cdf Q z (y-∑ q ∈ S,z q)) _ (fun S _ => w_nonneg S)
        (fun S _ => hc _)).trans (mul_le_mul_of_nonneg_right tQ hd)
    have mult : |((k:ℝ)+1) * (multi P x (k+1) y - multi Q z (k+1) y)| ≤
        factor M (k+1) * d := by
      rw [abs_le] at left right h1 h2 ⊢
      rw [factor]
      constructor <;> linarith only [left,right,h1,h2]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)] at mult
    exact (le_mul_of_one_le_left (abs_nonneg _) (by simp : 1 ≤ (k:ℝ)+1)).trans mult

end
end RoughLimit396

namespace RoughLimit396
open Finset Real Filter
open scoped Topology
noncomputable section

private lemma prod_criterion {u T : ℕ} (hT : 1 < T) {S : Finset ℕ}
    (hS : S ⊆ band u T) :
    (∏ p ∈ S, p) ≤ T ↔ (∑ p ∈ S, point T p) ≤ 1 := by
  have pp (p : ℕ) (hp : p ∈ S) : 0 < (p:ℝ) := by
    exact_mod_cast (mem_filter.mp (hS hp)).2.1.pos
  have lt : 0 < log T := log_pos (by exact_mod_cast hT)
  simp only [point, ←sum_div, div_le_iff₀ lt, one_mul]
  rw [←log_prod (f := fun p : ℕ => (p:ℝ)) (fun p hp => (pp p hp).ne'),
    log_le_log_iff (prod_pos pp) (by positivity), ←Nat.cast_prod]
  exact_mod_cast Iff.rfl

private lemma size_control {u T : ℕ} (hu : 0 < u) (hT : 1 < T) {S : Finset ℕ}
    (hS : S ⊆ band u T) (hs : (∏ p ∈ S,p) ≤ T) : S.card ≤ u := by
  have r := (prod_criterion hT hS).mp hs
  have q : (∑ _ ∈ S, (1:ℝ)/u) ≤ (∑ p ∈ S, point T p) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,l⟩ := (mem_filter.mp (hS hp)).2
    exact ((band_point_iff hu hT pr).mp l).le
  have l := q.trans r
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity : 0 < (u:ℝ)), one_mul] at l
  exact_mod_cast l

lemma group_sum (u T : ℕ) (hu : 0 < u) (hT : 1 < T) :
    (∑ S ∈ (band u T).powerset.filter (fun S => (∏ p ∈ S,p) ≤ T),
      (-1:ℝ)^S.card / ((∏ p ∈ S,p : ℕ):ℝ)) =
    ∑ k ∈ range (u+1), (-1:ℝ)^k * multi (band u T) (point T) k 1 := by
  let P := band u T
  let D := P.powerset.filter (fun S => (∏ p ∈ S,p) ≤ T)
  have ok (S : Finset ℕ) (hS : S ∈ D) : S.card ∈ range (u+1) := by
    obtain ⟨sub, l⟩ := mem_filter.mp hS
    exact mem_range.mpr (Nat.lt_succ_of_le (size_control hu hT (mem_powerset.mp sub) l))
  rw [←sum_fiberwise_of_maps_to (g := Finset.card) ok]
  apply sum_congr rfl
  intro k hk
  rw [multi,←sum_filter,mul_sum]
  have sets : (D.filter fun S => S.card = k) =
      (P.powersetCard k).filter fun S => (∑ p ∈ S, point T p) ≤ 1 := by
    ext S
    simp only [D,mem_filter,mem_powerset,mem_powersetCard]
    by_cases h : S ⊆ P
    · rw [prod_criterion hT h]
      tauto
    · simp [h]
  rw [sets]
  apply sum_congr rfl
  intro S hS
  have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  rw [hc,div_eq_mul_inv,w,prod_inv_distrib,Nat.cast_prod]

end
end RoughLimit396

/-! Cauchy convergence of the reciprocal sum via weighted subsets. -/

namespace RoughLimit396
open Finset Real Filter
open scoped Topology
noncomputable section

lemma mass_from_cdf (u T : ℕ) (hT : 1 < T) :
    mass (band u T) = cdf (band u T) (point T) 1 := by
  unfold mass cdf
  apply sum_congr rfl
  intro p hp
  obtain ⟨r,pr,_⟩ := mem_filter.mp hp
  exact (if_pos ((point_one_iff hT pr).mpr (Nat.le_of_lt_succ (mem_range.mp r)))).symm

/-- The weighted cumulative mass on k-element subsets is Cauchy
for any sum threshold. -/
theorem subset_limit (u : ℕ) (hu : 0 < u) (k : ℕ) (y : ℝ) :
    ∃ b : ℝ, Tendsto (fun T : ℕ => multi (band u T) (point T) k y) atTop (𝓝 b) := by
  obtain ⟨C,hC,h⟩ := cdf_bound
  let M := |curve u 1| + 1
  have hM : 0 ≤ M := by unfold M; positivity
  let a (T : ℕ) : ℝ := ⌊cutoff u T⌋₊
  let E (T : ℕ) := C / log (a T) + (a T)⁻¹
  have ag : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.comp (cutoff_grows hu)
  have lg := tendsto_log_atTop.comp ag
  have eg : Tendsto E atTop (𝓝 0) := by
    have r : Tendsto (fun T => C / log (a T)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lg
    have gi : Tendsto (fun T => (a T)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ag
    simpa only [zero_add] using r.add gi
  have fg : Tendsto (fun T => factor M k * E T) atTop (𝓝 0) := by
    simpa using eg.const_mul (factor M k)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ev : ∀ᶠ T in atTop, 0 ≤ E T ∧ factor M k * E T < ε/2 ∧ mass (band u T) ≤ M ∧
      (∀ p ∈ band u T, (p:ℝ)⁻¹ ≤ E T) ∧
      (∀ z : ℝ, |cdf (band u T) (point T) z - curve u z| ≤ E T) := by
    filter_upwards [eventually_gt_atTop (1:ℕ), (cutoff_grows hu).eventually (eventually_gt_atTop 1),
      eg.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      fg.eventually (gt_mem_nhds (half_pos hε))] with T hT ha he hf
    have pa : 1 < a T := by unfold a; exact_mod_cast ha
    have ip : 0 ≤ (a T)⁻¹ := inv_nonneg.mpr (by linarith)
    have cp := div_nonneg hC (log_pos pa).le
    have B (z : ℝ) : |cdf (band u T) (point T) z - curve u z| ≤ E T :=
      (h u T hu hT ha z).trans (le_add_of_nonneg_right ip)
    refine ⟨add_nonneg cp ip,hf,?_,?_,B⟩
    · rw [mass_from_cdf u T hT]
      change E T < 1 at he
      unfold M
      linarith [(abs_le.mp (B 1)).2,le_abs_self (curve u 1)]
    · intro p hp
      exact (atom_bound hu hT ha p hp).trans (le_add_of_nonneg_left cp)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  refine ⟨N,?_⟩
  intro T hT U hU
  obtain ⟨eT,fT,mT,pT,cT⟩ := hN T hT
  obtain ⟨eU,fU,mU,pU,cU⟩ := hN U hU
  rw [Real.dist_eq]
  refine (compare_multi _ _ _ _ M (E T + E U) hM (add_nonneg eT eU) mT mU
    (fun p hp => (pT p hp).trans (le_add_of_nonneg_right eU))
    (fun p hp => (pU p hp).trans (le_add_of_nonneg_left eT)) ?_ k y).trans_lt ?_
  · intro z
    refine (abs_sub_le _ (curve u z) _).trans (add_le_add (cT z) ?_)
    rw [abs_sub_comm]
    exact cU z
  · rw [mul_add]
    linarith only [fT, fU]

end
end RoughLimit396

open Finset Filter RoughLimit396
open scoped Topology

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro u hu
  choose b hb using fun k : ℕ => subset_limit u hu k 1
  refine ⟨∑ k ∈ range (u+1), (-1:ℝ)^k * b k, ?_⟩
  have lim := tendsto_finsetSum (range (u+1)) (fun k _ => (hb k).const_mul ((-1:ℝ)^k))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with T hT
  exact (group_sum u T hu hT).symm
