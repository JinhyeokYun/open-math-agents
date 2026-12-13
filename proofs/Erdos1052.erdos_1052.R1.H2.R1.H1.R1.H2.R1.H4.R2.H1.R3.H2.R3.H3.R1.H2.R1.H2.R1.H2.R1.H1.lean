import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A sparse product obstruction for prime-index seeds.
The exponents on both sides may be arbitrarily large. There is no
restriction on the quotient of the product by the seed.

1. Use simultaneous approximation to attach a polynomial degree d to
   each term c * 2^u so that t*u + l*d is close to the same value.
2. Reduce exponents modulo 8*l, adjusting degrees and signs modulo
   X^(8*t) + 2^(8*l). A gap between degrees then gives a gap between
   binary exponents too wide for any carry. Divisibility at 1 now
   implies polynomial divisibility.
3. This polynomial is prime. Over a quadratic extension we adapt the
   norm induction from Mathlib.FieldTheory.KummerExtension to even
   degrees by using a square root of minus one. The quadratic step is
   protected by the degree of the eighth cyclotomic polynomial.
4. Evaluate the resulting divisibility of one factor at 1.
-/

open Polynomial IntermediateField AdjoinRoot
namespace Lift257
-- The norm induction of Mathlib's KummerExtension, with the sign
-- corrected using a fourth root of unity in the ground field.
theorem kummer_i {K : Type} [Field K] {n : ℕ} {a : K} (hn : 0 < n)
    (i : K) (hi : i^2 = -1) (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) :
    Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => omega
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have it : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    refine IH (Nat.pos_of_mul_pos_left hn) (algebraMap K _ i)
      (by rw [← map_pow,hi,map_neg,map_one]) ?_
    intro q hq hqn b hb
    have eq : (Algebra.norm K b)^q = (-1:K)^p * (-a) := by
      rw [← map_pow, hb, ← adjoin.powerBasis_gen it,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen,hx,hp.ne_zero.symm]
    have no := ha q hq (dvd_mul_of_dvd_right hqn p)
    by_cases h : p = 2
    · subst p
      simp at eq
      by_cases h : q = 2
      · subst q
        exact no (i*Algebra.norm K b) (by rw [mul_pow,hi,eq]; ring)
      · exact no (-Algebra.norm K b) (by rw [(hq.odd_of_ne_two h).neg_pow,eq,neg_neg])
    · exact no (Algebra.norm K b) (by simpa [(hp.odd_of_ne_two h).neg_pow] using eq)

lemma quartic : Irreducible ((X:ℚ[X])^4 + 1) := by
  have h := cyclotomic.irreducible_rat (show 0 < 2^(2+1) by decide)
  rw [cyclotomic_prime_pow_eq_geom_sum (n:=2) Nat.prime_two] at h
  simpa [Finset.sum_range_succ,add_comm] using h

lemma tower {K : Type} [Field K] [CharZero K] {l t : ℕ} (ht : 0 < t)
    (iq : Irreducible ((X:K[X])^4 + 1))
    (sq : Irreducible ((X:K[X])^2 - C (-(2^(8*l)))))
    (odd : ∀ p : ℕ, p.Prime → p ∣ 4*t → p ≠ 2 → ∀ a : K, a^p ≠ 2^(8*l)) :
    Irreducible ((X:K[X])^(4*t*2) - C (-(2^(8*l)))) := by
  apply X_pow_mul_sub_C_irreducible sq
  intro E _ _ x hx
  have ix : IsIntegral K x := not_not.mp fun h ↦ by
    simpa only [degree_zero, degree_X_pow_sub_C (show 0 < 2 by decide),
      WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
  let z := AdjoinSimple.gen K x
  have zz : z^2 = -(2^(8*l)) := by
    have h := minpoly.aeval K (AdjoinSimple.gen K x)
    rw [minpoly_gen K x,hx,map_sub,map_pow,aeval_X,aeval_C,map_neg,map_pow,sub_eq_zero] at h
    rw [map_ofNat] at h
    exact h
  apply kummer_i (by positivity) (z/2^(4*l))
  · rw [div_pow,zz,←pow_mul,show 4*l*2=8*l by omega,neg_div,div_self (pow_ne_zero _ (by norm_num))]
  intro p hp pd b hb
  by_cases h : p=2
  · subst p
    let _ := adjoin.finiteDimensional ix
    let y := b/2^(2*l)
    have form : y^4 = -1 := by
      unfold y
      rw [div_pow,←pow_mul,show 2*l*4=8*l by omega,show 4=2*2 by rfl,pow_mul,hb,zz,
        neg_div,div_self (pow_ne_zero _ (by norm_num))]
    have me := minpoly.eq_of_irreducible (x:=y) iq (by simp [form])
    have low := minpoly.natDegree_le (A:=K) y
    have mon : ((X:K[X])^4+1).Monic := by simpa using monic_X_pow_add_C (1:K) (show 4≠0 by decide)
    rw [mon.leadingCoeff,inv_one,map_one,mul_one] at me
    rw [← me,adjoin.finrank ix,hx,natDegree_X_pow_sub_C] at low
    have deg : ((X:K[X])^4+1).natDegree = 4 := by
      rw [← (map_one (C : K →+* K[X])), natDegree_X_pow_add_C]
    rw [deg] at low
    omega
  have eq : (Algebra.norm K b)^p = 2^(8*l) := by
    rw [←map_pow,hb,←adjoin.powerBasis_gen ix,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    rw [adjoin.powerBasis_gen,minpoly_gen,←(adjoin.powerBasis ix).finrank,adjoin.finrank ix,hx,natDegree_X_pow_sub_C,coeff_sub,coeff_X_pow,coeff_C]
    norm_num
  exact odd p hp pd h _ eq

theorem prime_form {l t : ℕ} (hl : l.Prime) (ht : 0 < t) (lt : t < l) :
    Prime ((X:ℤ[X])^(8*t) + C (2^(8*l))) := by
  apply Irreducible.prime
  apply (monic_X_pow_add_C _ (by positivity : 8*t ≠ 0)).irreducible_iff_irreducible_map_fraction_map
    (K:=ℚ) |>.mpr
  rw [Polynomial.map_add,Polynomial.map_pow,map_X,map_C,map_pow]
  rw [map_ofNat]
  rw [show 8*t = 4*t*2 by omega,← sub_neg_eq_add,← map_neg]
  refine tower ht quartic ?_ ?_
  · apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b
    exact ne_of_gt (lt_of_lt_of_le (by exact neg_neg_of_pos (by positivity)) (sq_nonneg b))
  intro p hp pd h b eq
  have val := congrArg (padicValRat 2) eq
  have two : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p:=2) (by decide)
  rw [padicValRat.pow,padicValRat.pow,two,mul_one] at val
  have div : p ∣ 8*l := Int.natCast_dvd_natCast.mp ⟨_,val.symm⟩
  have no : ¬p ∣ 2 := fun d => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  have pt := (hp.dvd_mul.mp pd).resolve_left (fun d => no (hp.dvd_of_dvd_pow (n:=2) d))
  have pl := (hp.dvd_mul.mp div).resolve_left (fun d => no (hp.dvd_of_dvd_pow (n:=3) d))
  rw [(Nat.prime_dvd_prime_iff_eq hp hl).mp pl] at pt
  exact (not_le.mpr lt) (Nat.le_of_dvd ht pt)

end Lift257

namespace Lift257
open Finset Polynomial

variable {ι : Type} {S : Finset ι} {c : ι → ℤ} {u d : ι → ℕ} {B m : ℕ}

lemma mass (hc : ∀ i ∈ S, |c i| ≤ (B:ℤ)) (h : ∀ i ∈ S, u i ≤ m) :
    |∑ i ∈ S, c i * (2:ℤ)^u i| ≤ (S.card:ℤ)*B*2^m := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 := sum_le_sum (s:=S) (f:=fun i => |c i * (2:ℤ)^u i|)
    (g:=fun _ => (B:ℤ)*2^m) (by
      intro i hi
      rw [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<2)]
      exact mul_le_mul (hc i hi) (pow_le_pow_right₀ (by decide) (h i hi))
        (by positivity) (by positivity))
  simpa [sum_const,nsmul_eq_mul,mul_assoc] using h1

theorem lift_zero (hc : ∀ i ∈ S, |c i| ≤ (B:ℤ))
    (gap : ∀ i ∈ S, ∀ j ∈ S, d i < d j → u j + (S.card*B+1) ≤ u i)
    (zero : ∑ i ∈ S, c i * (2:ℤ)^u i = 0) :
    ∑ i ∈ S, C (c i * (2:ℤ)^u i) * X^d i = (0:ℤ[X]) := by
  classical
  let f := fun i => c i * (2:ℤ)^u i
  have tails (k : ℕ) : ∑ i ∈ S.filter (fun i => k ≤ d i), f i = 0 := by
    let T := S.filter (fun i => k ≤ d i)
    change ∑ i ∈ T, f i = 0
    by_cases h : T.Nonempty
    · obtain ⟨j,hj,hi⟩ := exists_max_image T u h
      have a : T ⊆ S := filter_subset _ _
      let g := S.card*B+1
      have dv : (2:ℤ)^(u j+g) ∣ ∑ i ∈ S.filter (fun i => ¬ k ≤ d i), f i := by
        apply Finset.dvd_sum
        intro i iok
        obtain ⟨mem,nk⟩ := mem_filter.mp iok
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (gap i mem j (a hj)
          (lt_of_lt_of_le (not_le.mp nk) (mem_filter.mp hj).2))) _
      have eq : ∑ i ∈ T, f i = -∑ i ∈ S.filter (fun i => ¬ k ≤ d i), f i :=
        eq_neg_of_add_eq_zero_left ((sum_filter_add_sum_filter_not S (fun i => k ≤ d i) f).trans zero)
      have div : (2:ℤ)^(u j+g) ∣ ∑ i ∈ T, f i := eq.symm ▸ dvd_neg.mpr dv
      have sz : (T.card:ℤ)*B < 2^g := by
        exact_mod_cast (lt_of_le_of_lt (Nat.mul_le_mul_right B (card_le_card a))
          ((Nat.lt_succ_self (S.card*B)).trans g.lt_two_pow_self))
      have upper : |∑ i ∈ T, f i| < (2:ℤ)^(u j+g) := by
        rw [pow_add,mul_comm]
        exact (mass (fun i hi => hc i (a hi)) hi).trans_lt
          (mul_lt_mul_of_pos_right sz (by positivity))
      by_contra hn
      exact (not_le.mpr upper) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr div))
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  ext k
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  have eq : (∑ i ∈ S.filter (fun i => d i = k), f i) = 0 := by
    have g := sum_filter_add_sum_filter_not (S.filter (fun i => k ≤ d i)) (fun i => k+1 ≤ d i) f
    rw [filter_filter,filter_filter] at g
    simp only [show (fun i => k ≤ d i ∧ k+1 ≤ d i) = (fun i => k+1 ≤ d i) by funext i;apply propext;omega,
      show (fun i => k ≤ d i ∧ ¬ k+1 ≤ d i) = (fun i => d i=k) by funext i;apply propext;omega,
      tails k,tails (k+1),zero_add] at g
    exact g
  simpa [sum_filter,f,eq_comm] using eq
end Lift257

namespace Lift257
open Finset Polynomial
noncomputable def form (l t : ℕ) := (X:ℤ[X])^(8*t) + C (2^(8*l))
noncomputable def mon (b : ℤ) (u d : ℕ) := C (b*2^u) * (X:ℤ[X])^d
@[simp] lemma ev (b : ℤ) (u d : ℕ) : (mon b u d).eval 1 = b*2^u := by
  simp [mon]

lemma wrap (b : ℤ) (l t u d : ℕ) :
    form l t ∣ mon b u d -
      mon (b*(-1)^(u/(8*l))) (u%(8*l)) (d+8*t*(u/(8*l))) := by
  let y := (X:ℤ[X])^(8*t)
  let z := C ((2:ℤ)^(8*l))
  let k := u/(8*l)
  let r := u%(8*l)
  have dv : form l t ∣ z^k - (-y)^k := by
    have h := sub_dvd_pow_sub_pow z (-y) k
    rwa [sub_neg_eq_add,add_comm] at h
  have eq : mon b u d = mon b r d * z^k := by
    have e : 2^u = (2:ℤ)^r*(2^(8*l))^k := by
      rw [←pow_mul,←pow_add];exact congrArg (fun t => (2:ℤ)^t) (Nat.mod_add_div u (8*l)).symm
    unfold mon z
    rw [e,map_mul,map_mul,map_mul,map_pow _ _ k]
    ring
  have eq' : mon (b*(-1)^k) r (d+8*t*k) = mon b r d * (-y)^k := by
    unfold mon y
    rw [pow_add,pow_mul,map_mul,map_mul,map_pow,map_neg,map_one,neg_pow,map_mul]
    ring
  change form l t ∣ mon b u d - mon (b*(-1)^k) r (d+8*t*k)
  rw [eq,eq',← mul_sub]
  exact dvd_mul_of_dvd_right dv _

def close (l t K u d : ℕ) : Prop :=
  4*(t*u+l*d) < 4*(l*K)+l ∧ 4*(l*K) < 4*(t*u+l*d)+l

lemma wrapping {l t K u d : ℕ} (h : close l t K u d) :
    close l t K (u%(8*l)) (d+8*t*(u/(8*l))) := by
  unfold close at *
  have g : t*(u%(8*l))+l*(d+8*t*(u/(8*l))) = t*u+l*d := by
    calc
      _ = t*(u%(8*l)+8*l*(u/(8*l)))+l*d := by ring
      _ = _ := by rw [Nat.mod_add_div]
  rwa [g]

lemma spaced {l t K u v d e g : ℕ} (h : close l t K u d) (h' : close l t K v e)
    (cost : 2*(t*g) ≤ l) (ht : 0 < t) (de : d < e) : v+g ≤ u := by
  have a := Nat.mul_le_mul_left l (show d+1 ≤ e from de)
  rw [Nat.mul_add,mul_one] at a
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [Nat.mul_add]
  unfold close at *
  omega

end Lift257

namespace Lift257
open Finset Polynomial

variable {ι : Type} [Fintype ι] {l t K B : ℕ}

def cost (r B : ℕ) := (r+2)*((r+1)*B)+1

lemma normal (ht : 0 < t) (hK : 8*t ≤ K)
    (budget : 2*(t*cost (Fintype.card ι) B) ≤ l)
    (c : ι → ℤ) (u d : ι → ℕ) (hc : ∀ i, |c i| ≤ (B:ℤ))
    (hu : ∀ i, u i ≤ 8*l) (h : ∀ i, close l t K (u i) (d i))
    (dv : (2:ℤ)^(8*l)+1 ∣ ∑ i, c i * (2:ℤ)^u i) :
    form l t ∣ ∑ i, mon (c i) (u i) (d i) := by
  classical
  obtain ⟨v,hv⟩ := dv
  let r := Fintype.card ι
  let H := (r+1)*B
  have mv : |v| ≤ (H:ℤ) := by
    have bound := mass (S:=univ) (fun i _ => hc i) (fun i _ => hu i)
    rw [hv,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^(8*l)+1),card_univ] at bound
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^(8*l)+1 by positivity)
    refine bound.trans ?_
    change (r:ℤ)*B*2^(8*l) ≤ _
    unfold H
    push_cast
    nlinarith only [show 0 ≤ (r:ℤ)*B by positivity,show 0 ≤ (B:ℤ)*2^(8*l) by positivity,
      show (0:ℤ) ≤ B by positivity]
  let a : Option (Option ι) → ℤ
    | none => -v
    | some none => -v
    | some (some i) => c i
  let b : Option (Option ι) → ℕ
    | none => 0
    | some none => 8*l
    | some (some i) => u i
  let e : Option (Option ι) → ℕ
    | none => K
    | some none => K-8*t
    | some (some i) => d i
  have ha (i : Option (Option ι)) : |a i| ≤ (H:ℤ) := by
    match i with
    | none => exact (abs_neg v).le.trans mv
    | some none => exact (abs_neg v).le.trans mv
    | some (some i) =>
      exact (hc i).trans (by exact_mod_cast (show B ≤ H by unfold H; rw [Nat.add_mul,one_mul];omega))
  have lp : 0 < l := lt_of_lt_of_le (by unfold cost;positivity) budget
  have he (i : Option (Option ι)) : close l t K (b i) (e i) := by
    match i with
    | none => simp [b,e,close,lp]
    | some none =>
      have eq : t*(8*l)+l*(K-8*t)=l*K := by
        rw [show t*(8*l)=l*(8*t) by ring,←Nat.mul_add,Nat.add_sub_of_le hK]
      change close l t K (8*l) (K-8*t)
      simp [close,eq,lp]
    | some (some i) => exact h i
  have lift := lift_zero (S:=univ) (u:=b) (d:=e) (fun i _ => ha i)
    (fun i _ j _ hij => spaced (he i) (he j)
      (by simpa [cost,H,r,add_assoc] using budget) ht hij) (by
      rw [Fintype.sum_option,Fintype.sum_option]
      simp only [a,b,pow_zero,mul_one,hv]
      ring)
  rw [Fintype.sum_option,Fintype.sum_option] at lift
  change mon (-v) 0 K + (mon (-v) (8*l) (K-8*t) + ∑ i, mon (c i) (u i) (d i)) = 0 at lift
  use C v * X^(K-8*t)
  have eq : -(mon (-v) 0 K + mon (-v) (8*l) (K-8*t)) =
      form l t * (C v * X^(K-8*t)) := by
    unfold mon form
    rw [pow_zero,mul_one,map_mul,map_neg,show X^K = (X:ℤ[X])^(8*t)*X^(K-8*t) by rw [←pow_add,Nat.add_sub_of_le hK]]
    ring
  rw [←eq]
  exact eq_neg_of_add_eq_zero_right ((add_assoc _ _ _).trans lift)

end Lift257

namespace Lift257
open Finset Polynomial

theorem bring {ι : Type} [Fintype ι] {l t K B : ℕ} (ht : 0 < t) (hK : 8*t ≤ K)
    (budget : 2*(t*cost (Fintype.card ι) B) ≤ l)
    (c : ι → ℤ) (u d : ι → ℕ) (hc : ∀ i, |c i| ≤ (B:ℤ))
    (h : ∀ i, close l t K (u i) (d i))
    (dv : (2:ℤ)^(8*l)+1 ∣ ∑ i, c i * (2:ℤ)^u i) :
    form l t ∣ ∑ i, mon (c i) (u i) (d i) := by
  classical
  let a := fun i => c i * (-1)^(u i/(8*l))
  let b := fun i => u i%(8*l)
  let e := fun i => d i + 8*t*(u i/(8*l))
  have eq : form l t ∣ (∑ i, mon (c i) (u i) (d i)) - ∑ i, mon (a i) (b i) (e i) := by
    rw [←sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => wrap _ _ _ _ _)
  have sub := Polynomial.eval_dvd (x:=(1:ℤ)) eq
  simp only [form,eval_add,eval_pow,eval_X,one_pow,eval_C,eval_sub,eval_finsetSum,ev] at sub
  rw [add_comm 1] at sub
  have aa : ∀ i, |a i| ≤ (B:ℤ) := by
    intro i
    simpa [a,abs_mul,abs_pow] using hc i
  have lp : 0 < l := lt_of_lt_of_le (by unfold cost;positivity) budget
  have small := normal ht hK budget a b e aa
    (fun i => (Nat.mod_lt (u i) (by positivity : 0 < 8*l)).le)
    (fun i => wrapping (h i)) ((dvd_sub_right dv).mp sub)
  exact (dvd_sub_left small).mp eq

end Lift257

namespace Lift257
open Finset

def near (l t K u d : ℕ) : Prop :=
  8*(t*u+l*d) < 8*(l*K)+l ∧ 8*(l*K) < 8*(t*u+l*d)+l

lemma common {ι : Type} [Fintype ι] (u : ι → ℕ) {l : ℕ} (hl : 0 < l) :
    ∃ (t K : ℕ) (d : ι → ℕ), 0 < t ∧ t ≤ 8^Fintype.card ι ∧ 8*t ≤ K ∧
      ∀ i, near l t K (u i) (d i) := by
  classical
  let M := 8^Fintype.card ι
  let bin := fun n => (8*(n%l))/l
  have small (n : ℕ) : bin n < 8 :=
    (Nat.div_lt_iff_lt_mul hl).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hl) (by decide))
  let f : Fin (M+1) → ι → Fin 8 := fun a i => ⟨_,small (a.val * u i)⟩
  obtain ⟨x,y,hxy,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp [M])
  wlog h : x < y generalizing x y
  · exact this y x hxy.symm eq.symm (lt_of_le_of_ne (not_lt.mp h) hxy.symm)
  let a := x.val
  let b := y.val
  let t := b-a
  let K := 8*t + ∑ i, b*u i/l
  let d := fun i => K-(b*u i/l) + (a*u i/l)
  have ab : a < b := h
  have bm : b < 8^Fintype.card ι+1 := y.isLt
  refine ⟨t,K,d,by unfold t;omega,by unfold t;omega,Nat.le_add_right _ _,?_⟩
  intro i
  have e : bin (a*u i) = bin (b*u i) := congrArg Fin.val (congrFun eq i)
  have alo := Nat.div_mul_le_self (8*((a*u i)%l)) l
  have blo := Nat.div_mul_le_self (8*((b*u i)%l)) l
  have ahi := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (bin (a*u i)))
  have bhi := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (bin (b*u i)))
  change bin (a*u i) * l ≤ _ at alo
  change bin (b*u i) * l ≤ _ at blo
  rw [Nat.succ_mul (bin _) l,e] at ahi
  rw [Nat.succ_mul (bin _) l] at bhi
  rw [e] at alo
  have low : b*u i/l ≤ K :=
    (single_le_sum (f:=fun j => b*u j/l) (fun j _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
  have de : d i + b*u i/l = K + a*u i/l := by unfold d;omega
  have et : t*u i + l*d i + (a*u i)%l = l*K + (b*u i)%l := by
    have at' : t+a=b := Nat.sub_add_cancel ab.le
    have h1 := congrArg (fun z => z*u i) at'
    have h2 := congrArg (fun z => l*z) de
    simp only [Nat.add_mul,Nat.mul_add] at h1 h2
    have h3 := Nat.mod_add_div (a*u i) l
    have h4 := Nat.mod_add_div (b*u i) l
    linarith only [h1,h2,h3,h4]
  unfold near
  constructor <;> linarith only [et,alo,blo,ahi,bhi]

end Lift257

namespace Lift257
open Finset Polynomial

theorem sparse {k B l : ℕ} (hl : l.Prime)
    (bound : 2 * (8^(k+k) * ((k*k+2)*((k*k+1)*(B*B))+1)) ≤ l)
    (c e : Fin k → ℤ) (u v : Fin k → ℕ)
    (hc : ∀ i, |c i| ≤ (B:ℤ)) (he : ∀ i, |e i| ≤ (B:ℤ))
    (dv : (2:ℤ)^(8*l)+1 ∣ (∑ i, c i * 2^(u i)) * ∑ j, e j * 2^(v j)) :
    (2:ℤ)^(8*l)+1 ∣ ∑ i, c i * 2^(u i) ∨ (2:ℤ)^(8*l)+1 ∣ ∑ j, e j * 2^(v j) := by
  obtain ⟨t,K,d,ht,tm,hK,app⟩ := common (Sum.elim u v) hl.pos
  simp only [Fintype.card_sum,Fintype.card_fin] at tm
  let r := fun i => d (Sum.inl i)
  let s := fun j => d (Sum.inr j)
  have budget : 2*(t*cost (Fintype.card (Fin k × Fin k)) (B*B)) ≤ l := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ tm)).trans bound
  have tl : t < l := by
    have le : t ≤ t*cost (Fintype.card (Fin k × Fin k)) (B*B) :=
      Nat.le_mul_of_pos_right _ (by unfold cost;omega)
    omega
  let a := fun z : Fin k × Fin k => c z.1 * e z.2
  let b := fun z : Fin k × Fin k => u z.1 + v z.2
  let m := fun z : Fin k × Fin k => r z.1 + s z.2
  have ha (z) : |a z| ≤ ((B*B:ℕ):ℤ) := by
    unfold a
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul (hc _) (he _) (by positivity) (by positivity)
  have hm (z) : close l t (K+K) (b z) (m z) := by
    have x : near l t K (u z.1) (r z.1) := app (Sum.inl z.1)
    have y : near l t K (v z.2) (s z.2) := app (Sum.inr z.2)
    unfold near at x y
    unfold close b m
    simp only [Nat.mul_add]
    omega
  have multi : (2:ℤ)^(8*l)+1 ∣ ∑ z, a z * 2^(b z) := by
    rw [Fintype.sum_prod_type]
    convert dv using 1
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [a,b]
    rw [pow_add]
    ring
  have pr : Prime (form l t) := prime_form hl ht tl
  have whole := bring ht (hK.trans (Nat.le_add_right _ _)) budget a b m ha hm multi
  have eq : (∑ z, mon (a z) (b z) (m z)) =
      (∑ i, mon (c i) (u i) (r i)) * ∑ j, mon (e j) (v j) (s j) := by
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mon,a,b,m,pow_add,map_mul]
    ring
  rw [eq] at whole
  rcases pr.dvd_or_dvd whole with h|h
  · left
    have z := Polynomial.eval_dvd (x:=(1:ℤ)) h
    simp only [form,eval_add,eval_pow,eval_X,one_pow,eval_C,eval_finsetSum,ev] at z
    rwa [add_comm 1] at z
  · right
    have z := Polynomial.eval_dvd (x:=(1:ℤ)) h
    simp only [form,eval_add,eval_pow,eval_X,one_pow,eval_C,eval_finsetSum,ev] at z
    rwa [add_comm 1] at z

end Lift257

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro l hl k B bound m short x y hx hy dv
  obtain ⟨c,u,hc,rfl⟩ := hx
  obtain ⟨e,v,he,rfl⟩ := hy
  exact Lift257.sparse hl bound c e u v hc he dv
