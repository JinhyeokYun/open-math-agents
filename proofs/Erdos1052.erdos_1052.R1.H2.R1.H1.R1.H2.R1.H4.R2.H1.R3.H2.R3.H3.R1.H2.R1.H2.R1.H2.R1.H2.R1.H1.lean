import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Extend the sparse seed argument from the preceding step to shifted
binomials. For each prime p dividing the exponent, some odd prime has
valuation in the shift indivisible by p. Norm induction adapted from
Mathlib.FieldTheory.KummerExtension gives primality of the lifted form.
Simultaneous approximation controls binary carries even after wrapping
with the nonunit shift. For the seven successors the only square shift
is 225, which occurs at odd exponent. A single factor of 257 can be
absorbed into the coefficients, regardless of the product quotient.
-/

open Polynomial IntermediateField AdjoinRoot
namespace Shift257

-- Kummer norm induction after taking squares to remove signs.
theorem signfree {K : Type} [Field K] {n : ℕ} {a : K} (hn : 0 < n)
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, (b ^ p)^2 ≠ a^2) :
    Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => omega
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (fun b hb => ha p hp (dvd_mul_right _ _) b (by rw [hb])))
    intro E _ _ x hx
    have it : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    apply IH (Nat.pos_of_mul_pos_left hn)
    intro q hq hqn b hb
    apply ha q hq (dvd_mul_of_dvd_right hqn p) (Algebra.norm K b)
    rw [←map_pow,←map_pow,hb,map_pow,←adjoin.powerBasis_gen it,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx, hp.ne_zero.symm,mul_pow,←pow_mul,show p*2=2*p by omega]

theorem prime_form {l A t : ℕ} (ho : Odd A) (ht : 0 < t)
    (hs : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ l →
        ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬ p ∣ padicValNat q A) :
    Prime (C (A:ℤ) * (X:ℤ[X])^t + C (2^l)) := by
  have co := (Nat.coprime_two_left.mpr ho).symm.pow_right l
  have pr : (C (A:ℤ) * (X:ℤ[X])^t + C (2^l)).IsPrimitive := by
    intro z hz
    rw [C_dvd_iff_dvd_coeff] at hz
    have a : z ∣ (A:ℤ) := by simpa only [coeff_add,coeff_C_mul_X_pow,coeff_C,if_pos,if_neg,ht.ne',Ne.symm ht.ne',add_zero,zero_add,↓reduceIte] using hz t
    have b : z ∣ (2:ℤ)^l := by simpa only [coeff_add,coeff_C_mul_X_pow,coeff_C,if_pos,if_neg,ht.ne',Ne.symm ht.ne',add_zero,zero_add,↓reduceIte] using hz 0
    rw [Int.isUnit_iff_natAbs_eq]
    have da : z.natAbs ∣ A := by simpa using Int.natAbs_dvd_natAbs.mpr a
    have db : z.natAbs ∣ 2^l := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr b
    exact (co.of_dvd_left da).eq_one_of_dvd db
  apply Irreducible.prime
  apply (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=ℚ) pr).mpr
  have ha : 0 < A := by obtain ⟨k,hk⟩ := ho; omega
  have nn : (A:ℚ) ≠ 0 := by positivity
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_C,
    map_pow,map_ofNat,map_natCast]
  let z : ℚ := 2^l / A
  have eq : C (A:ℚ)*X^t + C ((2:ℚ)^l) = (X^t - C (-z)) * C (A:ℚ) := by
    rw [sub_mul,←map_mul,neg_mul,show z*(A:ℚ)=2^l from div_mul_cancel₀ _ nn,map_neg]
    ring
  rw [eq, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn))]
  apply signfree ht
  intro p hp pd b hb
  have val (q : ℕ) (hq : q.Prime) :
      (p:ℤ) ∣ (l:ℤ)*padicValRat q 2 - padicValNat q A := by
    let _ : Fact q.Prime := ⟨hq⟩
    have hv := congrArg (padicValRat q) hb
    unfold z at hv
    rw [padicValRat.pow,padicValRat.pow,padicValRat.pow,padicValRat.neg,
      padicValRat.div (by positivity) nn,padicValRat.pow,padicValRat.of_nat] at hv
    exact ⟨_,(Int.eq_of_mul_eq_mul_left (by norm_num : (2:ℤ)≠0)
       (by simpa using hv)).symm⟩
  have two : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p:=2) (by decide)
  have vl := val 2 Nat.prime_two
  rw [two,mul_one,padicValNat.eq_zero_of_not_dvd (by obtain ⟨k,hk⟩ := ho; omega),
    Nat.cast_zero,sub_zero] at vl
  obtain ⟨q,hq,ne,hnd⟩ := hs p hp pd (Int.natCast_dvd_natCast.mp vl)
  have na : ¬q ∣ 2 := fun d => ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d)
  have vq : padicValRat q 2 = 0 := by
    have h := padicValRat.of_nat (p:=q) (n:=2)
    simpa [padicValNat.eq_zero_of_not_dvd na] using h
  have nq := val q hq
  rw [vq,mul_zero,zero_sub,dvd_neg] at nq
  exact hnd (Int.natCast_dvd_natCast.mp nq)

end Shift257

namespace Shift257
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

theorem lift_zero {g : ℕ} (size : S.card*B < 2^g) (hc : ∀ i ∈ S, |c i| ≤ (B:ℤ))
    (gap : ∀ i ∈ S, ∀ j ∈ S, d i < d j → u j + g ≤ u i)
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
          size)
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
end Shift257

namespace Shift257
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

end Shift257

namespace Shift257
open Finset Polynomial
noncomputable def form (A l t : ℕ) := C (A:ℤ) * (X:ℤ[X])^t + C (2^l)
noncomputable def mon (b : ℤ) (u d : ℕ) := C (b*2^u) * (X:ℤ[X])^d
@[simp] lemma ev (b : ℤ) (u d : ℕ) : (mon b u d).eval 1 = b*2^u := by
  simp [mon]

lemma wrap (b : ℤ) (A l t u d : ℕ) :
    form A l t ∣ mon b u d -
      mon (b*(-(A:ℤ))^(u/l)) (u%l) (d+t*(u/l)) := by
  let y := C (A:ℤ) * (X:ℤ[X])^t
  let z := C ((2:ℤ)^l)
  let k := u/l
  let r := u%l
  have dv : form A l t ∣ z^k - (-y)^k := by
    have h := sub_dvd_pow_sub_pow z (-y) k
    rwa [sub_neg_eq_add,add_comm] at h
  have eq : mon b u d = mon b r d * z^k := by
    have e : 2^u = (2:ℤ)^r*(2^l)^k := by
      rw [←pow_mul,←pow_add];exact congrArg (fun t => (2:ℤ)^t) (Nat.mod_add_div u l).symm
    unfold mon z
    rw [e,map_mul,map_mul,map_mul,map_pow _ _ k]
    ring
  have eq' : mon (b*(-(A:ℤ))^k) r (d+t*k) = mon b r d * (-y)^k := by
    unfold mon y
    rw [pow_add,pow_mul,map_mul,map_mul,map_pow,←neg_mul,←map_neg,mul_pow,map_mul]
    ring
  change form A l t ∣ mon b u d - mon (b*(-(A:ℤ))^k) r (d+t*k)
  rw [eq,eq',← mul_sub]
  exact dvd_mul_of_dvd_right dv _

def close (l t K u d : ℕ) : Prop :=
  4*(t*u+l*d) < 4*(l*K)+l ∧ 4*(l*K) < 4*(t*u+l*d)+l

lemma wrapping {l t K u d : ℕ} (h : close l t K u d) :
    close l t K (u%l) (d+t*(u/l)) := by
  unfold close at *
  have g : t*(u%l)+l*(d+t*(u/l)) = t*u+l*d := by
    calc
      _ = t*(u%l+l*(u/l))+l*d := by ring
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

end Shift257

namespace Shift257
open Finset Polynomial

variable {ι : Type} [Fintype ι] {l t K B A g : ℕ}

lemma normal (ht : 0 < t) (hK : t ≤ K) (ha0 : 0 < A) (hg : 0 < g)
    (budget : 2*(t*g) ≤ l)
    (size : (Fintype.card ι+2)*((Fintype.card ι+1)*B*A) < 2^g)
    (c : ι → ℤ) (u d : ι → ℕ) (hc : ∀ i, |c i| ≤ (B:ℤ))
    (hu : ∀ i, u i ≤ l) (h : ∀ i, close l t K (u i) (d i))
    (dv : (2:ℤ)^l+A ∣ ∑ i, c i * (2:ℤ)^u i) :
    form A l t ∣ ∑ i, mon (c i) (u i) (d i) := by
  classical
  obtain ⟨v,hv⟩ := dv
  let r := Fintype.card ι
  let H := (r+1)*B*A
  have mv : |v| ≤ (((r+1)*B:ℕ):ℤ) := by
    have bound := mass (S:=univ) (fun i _ => hc i) (fun i _ => hu i)
    rw [hv,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^l+A),card_univ] at bound
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^l+A by positivity)
    refine bound.trans ?_
    change (r:ℤ)*B*2^(l) ≤ _
    push_cast
    nlinarith only [show 0 ≤ (r:ℤ)*B by positivity,show 0 ≤ (B:ℤ)*2^(l) by positivity,
      show 0 ≤ (r:ℤ)*B*A by positivity,show 0 ≤ (B:ℤ)*A by positivity]
  let a : Option (Option ι) → ℤ
    | none => -v*A
    | some none => -v
    | some (some i) => c i
  let b : Option (Option ι) → ℕ
    | none => 0
    | some none => l
    | some (some i) => u i
  let e : Option (Option ι) → ℕ
    | none => K
    | some none => K-t
    | some (some i) => d i
  have ha (i : Option (Option ι)) : |a i| ≤ (H:ℤ) := by
    match i with
    | none =>
      rw [show a none = -v*A from rfl,abs_mul,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right mv (Int.natCast_nonneg _)).trans (by simp [H])
    | some none =>
      exact (abs_neg v).le.trans (mv.trans (by exact_mod_cast Nat.le_mul_of_pos_right ((r+1)*B) ha0))
    | some (some i) =>
      exact (hc i).trans (by exact_mod_cast ((Nat.le_mul_of_pos_left B (Nat.succ_pos r)).trans
        (Nat.le_mul_of_pos_right _ ha0)))
  have lp : 0 < l := lt_of_lt_of_le (by positivity) budget
  have he (i : Option (Option ι)) : close l t K (b i) (e i) := by
    match i with
    | none => simp [b,e,close,lp]
    | some none =>
      have eq : t*(l)+l*(K-t)=l*K := by
        rw [show t*(l)=l*(t) by ring,←Nat.mul_add,Nat.add_sub_of_le hK]
      change close l t K (l) (K-t)
      simp [close,eq,lp]
    | some (some i) => exact h i
  have lift := lift_zero (S:=univ) (u:=b) (d:=e) (B:=H) (g:=g) (by simpa [H,r,add_assoc] using size) (fun i _ => ha i)
    (fun i _ j _ hij => spaced (he i) (he j)
      budget ht hij) (by
      rw [Fintype.sum_option,Fintype.sum_option]
      simp only [a,b,pow_zero,mul_one,hv]
      ring)
  rw [Fintype.sum_option,Fintype.sum_option] at lift
  change mon (-v*A) 0 K + (mon (-v) (l) (K-t) + ∑ i, mon (c i) (u i) (d i)) = 0 at lift
  use C v * X^(K-t)
  have eq : -(mon (-v*A) 0 K + mon (-v) (l) (K-t)) =
      form A l t * (C v * X^(K-t)) := by
    unfold mon form
    simp only [pow_zero,mul_one,map_mul,map_neg]
    rw [show X^K = (X:ℤ[X])^(t)*X^(K-t) by rw [←pow_add,Nat.add_sub_of_le hK]]
    ring
  rw [←eq]
  exact eq_neg_of_add_eq_zero_right ((add_assoc _ _ _).trans lift)

end Shift257

namespace Shift257
open Finset Polynomial

theorem bring {ι : Type} [Fintype ι] {l t K B g A s : ℕ} (ht : 0 < t) (hK : t ≤ K) (ha0 : 0 < A) (hg : 0 < g)
    (budget : 2*(t*g) ≤ l)
    (size : (Fintype.card ι+2)*((Fintype.card ι+1)*(B*A^s)*A) < 2^g)
    (c : ι → ℤ) (u d : ι → ℕ) (hc : ∀ i, |c i| ≤ (B:ℤ))
    (h : ∀ i, close l t K (u i) (d i))
    (hs : ∀ i, u i / l ≤ s)
    (dv : (2:ℤ)^l+A ∣ ∑ i, c i * (2:ℤ)^u i) :
    form A l t ∣ ∑ i, mon (c i) (u i) (d i) := by
  classical
  let a := fun i => c i * (-(A:ℤ))^(u i/(l))
  let b := fun i => u i%(l)
  let e := fun i => d i + t*(u i/(l))
  have eq : form A l t ∣ (∑ i, mon (c i) (u i) (d i)) - ∑ i, mon (a i) (b i) (e i) := by
    rw [←sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => wrap _ _ _ _ _ _)
  have sub := Polynomial.eval_dvd (x:=(1:ℤ)) eq
  simp only [form,eval_add,eval_pow,eval_X,eval_mul,one_pow,mul_one,eval_C,eval_sub,eval_finsetSum,ev] at sub
  rw [add_comm (A:ℤ)] at sub
  have aa (i) : |a i| ≤ ((B*A^s:ℕ):ℤ) := by
    unfold a
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul (hc i) (pow_le_pow_right₀ (by exact_mod_cast ha0 : (1:ℤ) ≤ A) (hs i))
      (by positivity) (by positivity)
  have lp : 0 < l := lt_of_lt_of_le (by positivity) budget
  have small := normal ht hK ha0 hg budget size a b e aa
    (fun i => (Nat.mod_lt (u i) (by positivity : 0 < l)).le)
    (fun i => wrapping (h i)) ((dvd_sub_right dv).mp sub)
  exact (dvd_sub_left small).mp eq

end Shift257

namespace Shift257
open Finset Polynomial

theorem sparse {k B l A g s : ℕ} (hl : 0 < l) (ho : Odd A)
    (hs : ∀ p : ℕ, p.Prime → p ∣ l → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬p ∣ padicValNat q A)
    (hg : 0 < g) (bound : 2*(8^(k+k)*g) ≤ l)
    (size : (k*k+2)*((k*k+1)*((B*B)*A^s)*A) < 2^g)
    (c e : Fin k → ℤ) (u v : Fin k → ℕ)
    (hc : ∀ i, |c i| ≤ (B:ℤ)) (he : ∀ i, |e i| ≤ (B:ℤ))
    (height : ∀ i j, (u i + v j) / l ≤ s)
    (dv : (2:ℤ)^l+A ∣ (∑ i, c i * 2^(u i)) * ∑ j, e j * 2^(v j)) :
    (2:ℤ)^l+A ∣ ∑ i, c i * 2^(u i) ∨ (2:ℤ)^l+A ∣ ∑ j, e j * 2^(v j) := by
  obtain ⟨t,K,d,ht,tm,hK,app⟩ := common (Sum.elim u v) hl
  simp only [Fintype.card_sum,Fintype.card_fin] at tm
  let r := fun i => d (Sum.inl i)
  let w := fun j => d (Sum.inr j)
  have budget : 2*(t*g) ≤ l :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ tm)).trans bound
  have ha0 : 0 < A := by obtain ⟨k,hk⟩ := ho; omega
  let a := fun z : Fin k × Fin k => c z.1 * e z.2
  let b := fun z : Fin k × Fin k => u z.1 + v z.2
  let m := fun z : Fin k × Fin k => r z.1 + w z.2
  have ha (z) : |a z| ≤ ((B*B:ℕ):ℤ) := by
    unfold a
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul (hc _) (he _) (by positivity) (by positivity)
  have hm (z) : close l t (K+K) (b z) (m z) := by
    have x : near l t K (u z.1) (r z.1) := app (Sum.inl z.1)
    have y : near l t K (v z.2) (w z.2) := app (Sum.inr z.2)
    unfold near at x y
    unfold close b m
    simp only [Nat.mul_add]
    omega
  have multi : (2:ℤ)^l+A ∣ ∑ z, a z * 2^(b z) := by
    rw [Fintype.sum_prod_type]
    convert dv using 1
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [a,b]
    rw [pow_add]
    ring
  have pr : Prime (form A l t) := prime_form ho ht (fun p hp _ pd => hs p hp pd)
  have whole := bring (s:=s) ht (le_trans (Nat.le_mul_of_pos_left t (show 0 < 8 by decide))
    (hK.trans (Nat.le_add_right _ _))) ha0 hg budget
    (by simpa [Fintype.card_prod] using size) a b m ha hm (fun z => height z.1 z.2) multi
  have eq : (∑ z, mon (a z) (b z) (m z)) =
      (∑ i, mon (c i) (u i) (r i)) * ∑ j, mon (e j) (v j) (w j) := by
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
    simp only [form,eval_add,eval_pow,eval_X,eval_mul,one_pow,mul_one,eval_C,eval_finsetSum,ev] at z
    rwa [add_comm (A:ℤ)] at z
  · right
    have z := Polynomial.eval_dvd (x:=(1:ℤ)) h
    simp only [form,eval_add,eval_pow,eval_X,eval_mul,one_pow,mul_one,eval_C,eval_finsetSum,ev] at z
    rwa [add_comm (A:ℤ)] at z

end Shift257

open Finset
namespace Shift257

theorem vp {q m k : ℕ} (hp : q.Prime) (hm : m ≠ 0)
    (h : q^k ∣ m) (hn : ¬ q^(k+1) ∣ m) : padicValNat q m = k := by
  let : Fact q.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le hm] at h hn
  omega

theorem val {l i : ℕ} (hi : 1 ≤ i) (hj : i ≤ 7) (hl : 0 < l) :
    Odd (257-2^(8-i):ℕ) ∧
    ∀ p : ℕ, p.Prime → p ∣ 8*l-i → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬p ∣ padicValNat q (257-2^(8-i)) := by
  refine ⟨by interval_cases i <;> decide, ?_⟩
  intro p hp hd
  have one (q : ℕ) (hq : q.Prime) (h : q ≠ 2) (he : padicValNat q (257-2^(8-i)) = 1) :
      ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬p ∣ padicValNat q (257-2^(8-i)) :=
    ⟨q,hq,h,by rw [he]; exact hp.not_dvd_one⟩
  interval_cases i
  · exact one 3 (by norm_num) (by decide) (vp (by norm_num) (by decide) (by decide) (by decide))
  · exact one 193 (by norm_num) (by decide) (vp (by norm_num) (by decide) (by decide) (by decide))
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [show padicValNat 3 (257-2^(8-3)) = 2 by exact vp (by norm_num) (by decide) (by decide) (by decide)]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    omega
  · exact one 241 (by norm_num) (by decide) (vp (by norm_num) (by decide) (by decide) (by decide))
  · exact one 3 (by norm_num) (by decide) (vp (by norm_num) (by decide) (by decide) (by decide))
  · exact one 11 (by norm_num) (by decide) (vp (by norm_num) (by decide) (by decide) (by decide))
  · exact one 3 (by norm_num) (by decide) (vp (by norm_num) (by decide) (by decide) (by decide))

end Shift257

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro l i k B g hl hi hj t a hg bound size S r x y hr hx hy hd
  obtain ⟨c,u,hc,hu,ex⟩ := hx
  obtain ⟨e,v,he,hv,ey⟩ := hy
  subst x y
  have ht : 0 < t := by unfold t; omega
  have hh (b j) : (u b + v j) / t ≤ 1 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ht]
    norm_num
    have := hu b
    have := hv j
    omega
  have h0 (b) : |257 * c b| ≤ ((257*B:ℕ):ℤ) := by
    rw [abs_mul, Nat.cast_mul]
    norm_num
    have := hc b
    omega
  have h1 (b) : |e b| ≤ ((257*B:ℕ):ℤ) := by
    exact (he _).trans (by push_cast; omega)
  have hin : (2:ℤ)^t+a ∣ (∑ b, (257 * c b) * 2^(u b)) * ∑ j, e j * 2^(v j) := by
    simp only [mul_assoc,← mul_sum]
    rw [← hr]
    exact mul_dvd_mul_left 257 hd
  obtain ⟨ho,hs⟩ := Shift257.val hi hj hl
  have z := Shift257.sparse ht ho hs hg bound
    (B:=257*B) (by simpa only [sq,pow_one] using size)
    (fun b => 257 * c b) e u v h0 h1 hh hin
  rw [← hr] at z
  rcases z with h | h
  · left
    simp only [mul_assoc,← mul_sum] at h
    exact (mul_dvd_mul_iff_left (by norm_num : (257:ℤ) ≠ 0)).mp h
  · exact Or.inr (dvd_trans (dvd_mul_left r 257) h)
