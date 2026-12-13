import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
The ordinary two-prime conclusion alone is related to Grechkoseeva,
arXiv:2504.04729, Theorem 2. We give a self-contained proof for the
physical squarefree shift. The signed primitive parts also detect when
three or four primes are needed, and we count a disjoint set of witnesses
outside both shifts.
-/

/- A coherent orientation of all Aurifeuillean factors along the odd divisor lattice.
The orientation comes from one fixed Gaussian integer for each sign. -/

namespace BinaryPrimitive
open Zsqrtd

def root (s : Bool) : GaussianInt := if s then ⟨1,1⟩ else ⟨-1,-1⟩

def side (s : Bool) (d : ℕ) : ℕ := ((root s ^ d - 1).norm).natAbs

theorem divide {d e : ℕ} (s : Bool) (h : d ∣ e) : side s d ∣ side s e := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨w,hw⟩ := sub_one_dvd_pow_sub_one (root s ^ d) m
  exact ⟨w.norm.natAbs, by unfold side; rw [pow_mul,hw,norm_mul,Int.natAbs_mul]⟩

theorem castSide (s : Bool) (d : ℕ) :
    (side s d : ℤ) = (2:ℤ)^d + 1 - 2*(root s ^ d).re := by
  have h : (root s ^ d).norm = (2:ℤ)^d := by
    change normMonoidHom (root s ^ d) = _
    rw [map_pow]
    have hn : normMonoidHom (root s) = 2 := by cases s <;> rfl
    rw [hn]
  unfold side
  rw [Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-1:ℤ) ≤ 0) _)]
  rw [← h, norm_def,norm_def,re_sub,im_sub,re_one,im_one]
  ring

theorem reSq (s : Bool) {d : ℕ} (hd : Odd d) :
    2 * (root s ^ d).re ^ 2 = (2:ℤ)^d := by
  obtain ⟨k,rfl⟩ := hd
  have hs : root s ^ 2 = (⟨0,2⟩ : GaussianInt) := by cases s <;> rfl
  suffices h : (root s ^ (2*k+1)).re ^ 2 = (2:ℤ)^(2*k) ∧
      (root s ^ (2*k+1)).im ^ 2 = (2:ℤ)^(2*k) by
    rw [h.1,pow_succ]; ring
  induction k with
  | zero => cases s <;> decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add,hs,re_mul,im_mul,
      show 2*(k+1)=2*k+2 by omega,pow_add (2:ℤ) (2*k) 2]
    constructor
    · change ((_ * (0:ℤ) + -1 * _ * 2)^2 : ℤ) = _
      nlinarith only [ih.2]
    · change ((_ * (2:ℤ) + _ * 0)^2 : ℤ) = _
      nlinarith only [ih.1]

theorem pair {d : ℕ} (hd : Odd d) : side true d * side false d = 4^d+1 := by
  have neg : root false = -root true := rfl
  apply Int.ofNat_inj.mp
  push_cast
  rw [castSide,castSide,neg,hd.neg_pow,re_neg,show (4:ℤ)^d = ((2:ℤ)^d)^2 by
      rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  nlinarith only [reSq true hd]

theorem compare {d : ℕ} (s : Bool) (h : Odd d) :
    (2:ℕ)^d ≤ 2*side s d ∧ side s d ≤ 4*2^d := by
  have h2 := reSq s h
  have h1 : (1:ℤ) ≤ (2:ℤ)^d := one_le_pow₀ (by norm_num)
  have bound : (2:ℤ)^d ≤ 2*(side s d:ℤ) ∧ (side s d:ℤ) ≤ 4*2^d := by
    rw [castSide]
    constructor
    · nlinarith only [h2,sq_nonneg ((root s^d).re-1)]
    · nlinarith only [h1,h2,sq_nonneg ((root s^d).re+1)]
  exact_mod_cast bound

end BinaryPrimitive

/- A Möbius estimate with an absolute error paid only on squarefree subindices. -/
namespace BinaryPrimitive
open Finset ArithmeticFunction
open scoped Classical

private theorem support_bound {d : ℕ} (hd : d≠0) :
    (d.divisors.filter Squarefree).card ≤ 2^d.primeFactors.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn Nat.primeFactors
  · intro q hq
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1) hd)
  · intro u hu v hv eq
    have h1 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hu).2
    have h2 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hv).2
    rw [←h1,←h2,eq]

private theorem room {d : ℕ} (big : 1<d)
    (rough : ∀ p : ℕ, Nat.Prime p → p∣d → 7≤p) :
    2*2^d.primeFactors.card < d.totient := by
  have hp : 0<d.primeFactors.card := by
    rw [card_pos,nonempty_iff_ne_empty,ne_eq,Nat.primeFactors_eq_empty]
    omega
  have low : 6^d.primeFactors.card ≤ ∏ p∈d.primeFactors, (p-1) := by
    rw [←prod_const]
    apply prod_le_prod'
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    have := rough p h.1 h.2.1
    omega
  have dv := Nat.prod_primeFactors_dvd d
  have zero : 0< ∏ p∈d.primeFactors, p := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have m : 0<d/(∏ p∈d.primeFactors, p) := Nat.div_pos (Nat.le_of_dvd (by omega) dv) zero
  rw [Nat.totient_eq_div_primeFactors_mul]
  refine lt_of_lt_of_le ?_ (low.trans (Nat.le_mul_of_pos_left _ m))
  rw [show 6=3*2 by decide,mul_pow]
  exact Nat.mul_lt_mul_of_pos_right ((by decide : 2<3).trans_le
    (show 3≤3^d.primeFactors.card by simpa using Nat.pow_le_pow_right (by decide : 0<3) hp)) (by positivity)

theorem mass {d : ℕ} (big : 1<d) (rough : ∀ p : ℕ, Nat.Prime p → p∣d → 7≤p)
    (f g : ℕ → ℝ) (h : ∀ e : ℕ, e∣d → (∑ t∈e.divisors, f t)=g e)
    (size : ∀ e : ℕ, e∣d → |g e-e*Real.log 2|≤2*Real.log 2) :
    0<f d := by
  have pos : 0<d := by omega
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  let t : ℕ → ℝ := fun e => g e - e*Real.log 2
  have inv : ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1:ℝ)*t x.2 =
      f d - d.totient * Real.log 2 := by
    have hyp : ∀ n > 0, n ∈ {x:ℕ | x∣d} →
        (∑ y∈n.divisors,(f y - y.totient * Real.log 2))=t n := by
      intro n _ hd
      unfold t
      rw [sum_sub_distrib,h n hd,←sum_mul,←Nat.cast_sum,Nat.sum_totient]
    exact (sum_eq_iff_sum_mul_moebius_eq_on
      (f:=fun y:ℕ => f y-y.totient*Real.log 2) (g:=t) {x:ℕ | x∣d}
      (fun _ _ uv vd => dvd_trans uv vd)).mp hyp d pos (dvd_refl d)
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i:ℝ)*t j)] at inv
  let P := d.divisors.filter Squarefree
  have abs : |f d-d.totient*Real.log 2| ≤ P.card*(2*Real.log 2) := by
    rw [←inv]
    have pick : ∑ e∈d.divisors, (moebius e:ℝ)*t (d/e) =
        ∑ e∈P, (moebius e:ℝ)*t (d/e) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro e em ne
      have no : ¬Squarefree e := fun he => ne (mem_filter.mpr ⟨em,he⟩)
      simp [moebius_eq_zero_of_not_squarefree no]
    rw [pick]
    calc
      _ ≤ ∑ e∈P, |(moebius e:ℝ)*t (d/e)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _e∈P, 2*Real.log 2 := by
        apply sum_le_sum
        intro e he
        have he1 := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
        have hm : |(moebius e:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (size _ (Nat.div_dvd_of_dvd he1))
      _ = _ := by simp
  have lt : 2*(P.card:ℝ) < d.totient := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (support_bound pos.ne')).trans_lt (room big rough)
  linarith only [(abs_le.mp abs).1,mul_lt_mul_of_pos_right lt lp]

end BinaryPrimitive

/- Recover both primitive parts by the order of -4. -/
namespace BinaryPrimitive
open Finset
open scoped Classical

noncomputable def period (p : ℕ) := orderOf (-4 : ZMod p)
noncomputable def primes (m : ℕ) (s : Bool) (d : ℕ) :=
  (side s m).primeFactors.filter fun p => period p=d
noncomputable def atom (m : ℕ) (s : Bool) (d : ℕ) :=
  ∏ p∈primes m s d,p

theorem odd_sub {m d : ℕ} (hm : Odd m) (hd : d∣m) : Odd d := by
  obtain ⟨k,rfl⟩ := hd
  exact (Nat.odd_mul.mp hm).1

theorem sidepos {m : ℕ} (s : Bool) (hm : Odd m) : 0<side s m := by
  have h := (compare s hm).1
  have : 0 < (2:ℕ)^m := by positivity
  omega

theorem order_character {d p : ℕ} (hd : Odd d) : period p ∣ d ↔ p ∣ 4^d+1 := by
  rw [period,orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hd.neg_pow]
  constructor <;> intro h <;> linear_combination -h

theorem side_dvd {d : ℕ} (s : Bool) (h : Odd d) : side s d ∣ 4^d+1 := by
  rw [←pair h]
  cases s
  · exact dvd_mul_left ..
  · exact dvd_mul_right ..

theorem apart {m p : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1)) (pr : p.Prime)
    (yes : p∣side true m) (no : p∣side false m) : False := by
  have dv := Nat.mul_dvd_mul yes no
  rw [pair hm] at dv
  exact Nat.squarefree_iff_prime_squarefree.mp sq _ pr dv

theorem in_slice {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1)) (s : Bool) (hd : d∣m) :
    (side s d).primeFactors = d.divisors.biUnion (primes m s) := by
  have odd := odd_sub hm hd
  ext p
  constructor
  · intro hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have dl := (order_character odd).mpr (dv.trans (side_dvd s odd))
    refine mem_biUnion.mpr ⟨period p,Nat.mem_divisors.mpr ⟨dl,by obtain ⟨k,hk⟩ := odd;omega⟩,?_⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,dv.trans (divide s hd),(sidepos s hm).ne'⟩,rfl⟩
  · intro hp
    obtain ⟨e,em,ep⟩ := mem_biUnion.mp hp
    obtain ⟨pm,eq⟩ := mem_filter.mp ep
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have per : period p∣d := eq.symm ▸ Nat.dvd_of_mem_divisors em
    have own := (order_character odd).mp per
    rw [←pair odd] at own
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,(sidepos s odd).ne'⟩
    rcases pr.dvd_mul.mp own with left|right
    · cases s
      · exact (apart hm sq pr (left.trans (divide true hd)) dv).elim
      · exact left
    · cases s
      · exact right
      · exact (apart hm sq pr dv (right.trans (divide false hd))).elim

theorem separate (m : ℕ) (s : Bool) (I : Finset ℕ) :
    (I : Set ℕ).PairwiseDisjoint (primes m s) := by
  intro e _ f _ ne
  rw [Function.onFun,Finset.disjoint_left]
  intro p hp hq
  exact ne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

theorem restore {m : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1)) (s : Bool) :
    ∀ d : ℕ, d∣m → ∏ e∈Nat.divisors d, atom m s e = side s d := by
  intro d hd
  have sd : Squarefree (side s d) :=
    sq.squarefree_of_dvd ((divide s hd).trans (side_dvd s hm))
  have f := Nat.prod_primeFactors_of_squarefree sd
  rw [in_slice hm sq s hd,prod_biUnion (separate m s _)] at f
  exact f

theorem atom_pos (m : ℕ) (s : Bool) (d : ℕ) : 0<atom m s d :=
  prod_pos fun _ pm => (Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1).pos

theorem exists_slice {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1)) (s : Bool) (hd : d∣m)
    (big : 1<d) (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) :
    1 ≤ (primes m s d).card := by
  have pos : 0 < Real.log (atom m s d) := by
    refine mass big (fun p pr dvd => rough _ pr (dvd.trans hd))
      (fun e => Real.log (atom m s e)) (fun e => Real.log (side s e)) ?_ ?_
    · intro e em
      rw [← restore hm sq s e (em.trans hd),Nat.cast_prod,Real.log_prod]
      exact fun t _ => by exact_mod_cast (atom_pos m s t).ne'
    · intro e em
      have ho := odd_sub hm (em.trans hd)
      have cp := (compare s ho)
      have sp := sidepos s ho
      have s' : (0:ℝ)<side s e := by exact_mod_cast sp
      have low := Real.log_le_log (by positivity : (0:ℝ)<2^e)
        (show (2:ℝ)^e≤2*(side s e:ℝ) by exact_mod_cast cp.1)
      have hi := Real.log_le_log s'
        (show (side s e:ℝ)≤(2:ℝ)^2*2^e by exact_mod_cast cp.2)
      rw [Real.log_mul (by norm_num) s'.ne',Real.log_pow] at low
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at hi
      norm_num at hi
      have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
      rw [abs_le]
      constructor <;> linarith
  by_contra! bad
  have eq := card_eq_zero.mp (show (primes m s d).card = 0 by omega)
  simp [atom,eq] at pos

end BinaryPrimitive

/- Pay for both sides independently, then pay again if one side has a forbidden singleton residue. -/
namespace BinaryPrimitive
open Finset
open scoped Classical

noncomputable def slice (m d : ℕ) :=
  (((4^m+1:ℕ).primeFactors.erase 5).filter fun p => period p=d)

theorem slice_in {m d : ℕ} (hm : Odd m) (s : Bool) (big : 1<d) :
    primes m s d ⊆ slice m d := by
  intro p hp
  obtain ⟨pm,e⟩ := mem_filter.mp hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
  have ne : p≠5 := by
    intro h
    subst p
    have per : period 5 ∣ 1 := (order_character (by decide : Odd 1)).mpr (by decide)
    rw [e] at per
    exact big.not_ge (Nat.le_of_dvd (by decide) per)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
    ⟨pr,dv.trans (side_dvd s hm),by positivity⟩⟩,e⟩

theorem separate_sum {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1)) (big : 1<d) :
    (primes m true d).card + (primes m false d).card ≤ (slice m d).card := by
  have dis : Disjoint (primes m true d) (primes m false d) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact apart hm sq pr dv (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).2.1
  rw [←card_union_of_disjoint dis]
  exact card_le_card (union_subset (slice_in hm true big) (slice_in hm false big))

theorem extra {m d : ℕ} (s : Bool) (hm : Odd m) (big : 1<d)
    (no : ∀ p : ℕ, Nat.Prime p → p≠5 → p∣4^m+1 → ¬5∣p+1)
    (hit : 5∣atom m s d+1) (one : 1 ≤ (primes m s d).card) :
    2 ≤ (primes m s d).card := by
  by_contra! few
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (primes m s d).card=1 by omega)
  have pm := slice_in hm s big (show p∈primes m s d by simp [hp])
  obtain ⟨ne,pp⟩ := mem_erase.mp (mem_filter.mp pm).1
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pp
  apply no p pr ne dv
  simpa [atom,hp] using hit

theorem gather {m : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p)
    (no : ∀ p : ℕ, Nat.Prime p → p≠5 → p∣4^m+1 → ¬5∣p+1)
    (good : ℕ → Prop) [DecidablePred good]
    (both : ℕ → Prop) [DecidablePred both]
    (double : ∀ d : ℕ, d∣m → both d → 5∣atom m true d+1 ∧ 5∣atom m false d+1)
    (charge : ∀ d : ℕ, d∣m → good d → 5∣atom m true d+1 ∨ 5∣atom m false d+1) :
    let W (d : ℕ) : ℕ := if both d then 4 else if good d then 3 else 2
    let D := m.divisors.erase 1
    (∀ d∈D, W d ≤ (slice m d).card) ∧
    (∑ d∈D,W d) ≤ ((4^m+1:ℕ).primeFactors.erase 5).card := by
  intro W D
  have price : ∀ d∈D, W d ≤ (slice m d).card := by
    intro d dm
    obtain ⟨ne,hd⟩ := mem_erase.mp dm
    have big : 1<d := by have := Nat.pos_of_mem_divisors hd;omega
    have dv := Nat.dvd_of_mem_divisors hd
    have L := exists_slice hm sq true dv big rough
    have R := exists_slice hm sq false dv big rough
    have tot := separate_sum hm sq big
    dsimp only [W]
    by_cases b : both d
    · rw [if_pos b]
      have l := extra true hm big no (double d dv b).1 L
      have r := extra false hm big no (double d dv b).2 R
      omega
    rw [if_neg b]
    by_cases h : good d
    · rw [if_pos h]
      rcases charge d dv h with a|a
      · have := extra true hm big no a L
        omega
      · have := extra false hm big no a R
        omega
    rw [if_neg h]
    omega
  have dis : (D : Set ℕ).PairwiseDisjoint (slice m) := by
    intro i _ j _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro p hp hq
    exact ne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have sub : D.biUnion (slice m) ⊆ (4^m+1:ℕ).primeFactors.erase 5 := by
    intro p hp
    obtain ⟨d,_,pd⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp pd).1
  refine ⟨price,le_trans ?_ (card_le_card sub)⟩
  rw [card_biUnion dis]
  exact sum_le_sum price

end BinaryPrimitive

/- Contact with the unique branch at five. Work on the two oriented norm
factors before combining the primitive prime layers. -/

namespace BinaryPrimitive
open Finset Zsqrtd

def useful (d : ℕ) : Prop :=
  (∃ x p : ℕ, d = x*p ∧ p.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ x → r=p) ∧
    (p%20=9 ∨ (p%20=7 ∧ x%4=1) ∨ (p%20=3 ∧ x%4=3))) ∨
  (∃ x p q : ℕ, d=x*p*q ∧ p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧
    (∀ r : ℕ, r.Prime → r ∣ x → r=p ∨ r=q))

theorem plusFour (d : ℕ) : side true (d+4) % 5 = side true d % 5 := by
  have cur := castSide true (d+4)
  have prev := castSide true d
  have r : root true ^ 4 = (⟨-4,0⟩ : GaussianInt) := rfl
  rw [pow_add,pow_add,r,re_mul] at cur
  change (side true (d+4) : ℤ) = (2:ℤ)^d * 16 + 1 -
    2*((root true ^ d).re * (-4) + -1 * (root true ^ d).im * 0) at cur
  omega

theorem plusFive {d : ℕ} (hd : Odd d) :
    side true d % 5 = d % 4 := by
  obtain ⟨j,rfl⟩ := hd
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 2
    · interval_cases j <;> decide
    have prev := ih (j-2) (by omega)
    rw [show 2*j+1 = 2*(j-2)+1+4 by omega, plusFour, prev]
    omega

theorem quarticFive (d : ℕ) (hd : Odd d) :
    (4^d+1) % 25 = (5*d) % 25 := by
  obtain ⟨j,rfl⟩ := hd
  have E : 4^(2*j+1) ≡ 10*j+4 [MOD 25] := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add]
      refine (ih.mul_right (4^2)).trans ?_
      rw [show (4:ℕ)^2 = 16 by decide]
      unfold Nat.ModEq
      omega
  rw [show 5*(2*j+1) = (10*j+4)+1 by ring]
  exact E.add_right 1

theorem primitiveFive (x p t : ℕ) (xo : Odd x) (po : Odd p) (nx : ¬ 5 ∣ x)
    (ht : t * side false x = side false (x*p)) :
    (t * (x*p%4)) % 5 = (p * (x%4)) % 5 := by
  have E : side true (x*p) * t * (4^x+1) = side true x * (4^(x*p)+1) := by
    rw [← pair xo,← pair (xo.mul po),← ht]
    ring
  have k := congrArg (· % 25) E
  rw [Nat.mul_mod,quarticFive x xo, ← Nat.mul_mod, Nat.mul_mod (side true x),
    quarticFive _ (xo.mul po), ← Nat.mul_mod] at k
  rw [show side true (x*p) * t * (5*x) = 5*(x*(t * side true (x*p))) by ring,
      show side true x * (5*(x*p)) = 5*(x*(p * side true x)) by ring,
      show 25=5*5 by rfl,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at k
  have ke := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) k
  have hx : Nat.Coprime x 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr nx).symm
  have he : (t * side true (x*p)) % 5 = (p * side true x) % 5 :=
    Nat.ModEq.cancel_left_of_coprime hx.symm (show x * (t * side true (x*p)) ≡ x * (p * side true x) [MOD 5] from ke)
  rw [Nat.mul_mod,Nat.mul_mod p,plusFive (xo.mul po),plusFive xo] at he
  rw [Nat.mul_mod, Nat.mul_mod p, Nat.mod_eq_of_lt (show x*p%4 < 5 by omega),
    Nat.mod_eq_of_lt (show x%4 < 5 by omega)]
  exact he

theorem properStep {n e : ℕ} (he : e ∈ n.divisors.erase n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ e*r ∣ n := by
  obtain ⟨ne,mem⟩ := mem_erase.mp he
  obtain ⟨k,rfl⟩ := (Nat.mem_divisors.mp mem).1
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro h
    simp [h] at ne)
  exact ⟨r,pr,dr.trans (dvd_mul_left k e),Nat.mul_dvd_mul_left e dr⟩

theorem properGrow {x r e : ℕ} (hr : r.Prime) (hx : e ∈ x.divisors) :
    e ∈ (x*r).divisors.erase (x*r) := by
  obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hx
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv
  have lt := Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.pos_of_ne_zero nz)
  exact mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr
    ⟨dv.trans (dvd_mul_right _ _),mul_ne_zero nz hr.ne_zero⟩⟩

theorem oneDivision (x p : ℕ) (hp : p.Prime)
    (hx : ∀ r : ℕ, r.Prime → r ∣ x → r = p) :
    (x*p).divisors.erase (x*p) = x.divisors := by
  refine Subset.antisymm (fun e he => ?_) (fun e he => properGrow hp he)
  obtain ⟨r,pr,dv,le⟩ := properStep he
  have eq := (pr.dvd_mul.mp dv).elim (hx r pr) (Nat.prime_dvd_prime_iff_eq pr hp).mp
  subst r
  have nz := (Nat.mem_divisors.mp (mem_erase.mp he).2).2
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos le,
    fun z => nz (by rw [z,zero_mul])⟩

theorem twoDivision (x p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hx : ∀ r : ℕ, r.Prime → r ∣ x → r=p ∨ r=q) :
    (x*p*q).divisors.erase (x*p*q) = (x*p).divisors ∪ (x*q).divisors := by
  refine Subset.antisymm (fun e he => ?_) (fun e he => ?_)
  · obtain ⟨r,pr,dv,le⟩ := properStep he
    have nz := (Nat.mem_divisors.mp (mem_erase.mp he).2).2
    have eq : r=p ∨ r=q := by
      rcases pr.dvd_mul.mp dv with h|h
      · exact (pr.dvd_mul.mp h).elim (hx r pr)
          (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq pr hp).mp h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr hq).mp h)
    rw [mem_union,Nat.mem_divisors,Nat.mem_divisors]
    rcases eq with rfl|rfl
    · rw [mul_right_comm x] at le nz
      exact Or.inr ⟨Nat.dvd_of_mul_dvd_mul_right pr.pos le,fun h => nz (by rw [h,zero_mul])⟩
    · exact Or.inl ⟨Nat.dvd_of_mul_dvd_mul_right pr.pos le,fun h => nz (by rw [h,zero_mul])⟩
  · rcases mem_union.mp he with hx|hx
    · exact properGrow hq hx
    · rw [mul_right_comm x]
      exact properGrow hp hx

theorem twoInter (x p q : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p≠q) :
    (x*p).divisors ∩ (x*q).divisors = x.divisors := by
  have co := (Nat.coprime_primes hp hq).mpr pq
  ext e
  rw [mem_inter,Nat.mem_divisors,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨a,u⟩,b,_⟩
    have h := Nat.dvd_gcd a b
    rw [Nat.gcd_mul_left, co.gcd_eq_one,mul_one] at h
    exact ⟨h,fun i => u (by rw [i,zero_mul])⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨h.trans (dvd_mul_right x p),mul_ne_zero k hp.ne_zero⟩,
      h.trans (dvd_mul_right x q),mul_ne_zero k hq.ne_zero⟩

theorem bonus (m : ℕ) (f g : ℕ → ℕ) (hm : Odd m)
    (hf : ∀ d : ℕ, d ∣ m → ∏ e ∈ Nat.divisors d, f e = side true d)
    (hg : ∀ d : ℕ, d ∣ m → ∏ e ∈ Nat.divisors d, g e = side false d)
    (d : ℕ) (hd : d ∣ m) (h : useful d) : 5 ∣ f d + 1 ∨ 5 ∣ g d + 1 := by
  have od := hm.of_dvd_nat hd
  have mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by
    have ho := Nat.odd_iff.mp od
    omega⟩
  rcases h with ⟨x,p,rfl,hp,hx,hp5⟩ | ⟨x,p,q,rfl,hp,hq,pq,p4,q4,hx⟩
  · right
    have xp := dvd_mul_right x p
    have xo := od.of_dvd_nat xp
    have po := od.of_dvd_nat (dvd_mul_left p x)
    have nx : ¬ 5 ∣ x := fun h5 => by
      have := hx 5 Nat.prime_five h5
      omega
    have h0 := mul_prod_erase _ g mem
    rw [oneDivision x p hp hx,hg x (xp.trans hd),hg _ hd] at h0
    have hk := primitiveFive x p (g (x*p)) xo po nx h0
    have odd := Nat.odd_iff.mp xo
    rw [Nat.mul_mod x p 4,Nat.mul_mod _ _ 5,Nat.mul_mod p _ 5] at hk
    have u : x%4=1 ∨ x%4=3 := by omega
    rcases hp5 with a|⟨a,_⟩|⟨a,_⟩
    · rw [show p%4=1 by omega, show p%5=4 by omega] at hk
      rcases u with b|b <;> rw [b] at hk <;> norm_num at hk <;> omega
    · rw [show p%4=3 by omega, show p%5=2 by omega,show x%4=1 by omega] at hk
      norm_num at hk
      omega
    · rw [show p%4=3 by omega, show p%5=3 by omega,show x%4=3 by omega] at hk
      norm_num at hk
      omega
  · left
    have dp := dvd_mul_right (x*p) q
    have dq : x*q ∣ x*p*q := by rw [mul_right_comm]; exact dvd_mul_right _ _
    have dx := (dvd_mul_right x p).trans dp
    have xo := od.of_dvd_nat dx
    have op := od.of_dvd_nat dp
    have oq := od.of_dvd_nat dq
    have hu := prod_union_inter (s₁ := (x*p).divisors) (s₂ := (x*q).divisors) (f := f)
    rw [← twoDivision x p q hp hq hx,twoInter x p q hp hq pq,
        hf x (dx.trans hd),hf (x*p) (dp.trans hd),hf (x*q) (dq.trans hd)] at hu
    have h0 := mul_prod_erase _ f mem
    rw [hf _ hd] at h0
    have rel : f (x*p*q) * (side true (x*p) * side true (x*q)) =
        side true (x*p*q) * side true x := by rw [← hu, ← mul_assoc, h0]
    have rr := congrArg (fun a : ℕ => a%5) rel
    change _ % 5 = _ % 5 at rr
    rw [Nat.mul_mod,Nat.mul_mod (side true (x*p)),Nat.mul_mod (side true (x*p*q)),
        plusFive op, plusFive oq, plusFive od, plusFive xo, Nat.mul_mod (x*p) q 4,
        Nat.mul_mod x p 4, Nat.mul_mod x q 4,p4,q4] at rr
    have odd := Nat.odd_iff.mp xo
    have u : x%4=1 ∨ x%4=3 := by omega
    rcases u with b|b <;> rw [b] at rr <;> norm_num at rr <;> omega

end BinaryPrimitive

/- When two distinct 3 mod 4 primes occur, the primitive product of both
orientations is 1 mod 5. Thus the obstruction applies on both sides. -/
namespace BinaryPrimitive
open Finset

def twice (d : ℕ) : Prop := ∃ x p q : ℕ, d=x*p*q ∧ p.Prime ∧ q.Prime ∧ p≠q ∧
    p%4=3 ∧ q%4=3 ∧ (∀ r : ℕ, r.Prime → r ∣ x → r=p ∨ r=q)

private theorem quotFive (t : ℕ) (ho : Odd t) :
    4^t+1 = 5*((4^t+1)/5) ∧ (4^t+1)/5 % 5 = t%5 := by
  have h := quarticFive t ho
  omega

private theorem invFour (a b : ℕ) (hc : a*b%5=1) (h : 5∣a+1 ∨ 5∣b+1) :
    5∣a+1 ∧ 5∣b+1 := by
  rw [Nat.mul_mod] at hc
  rcases h with h|h
  · rw [show a%5=4 by omega] at hc; omega
  · rw [show b%5=4 by omega] at hc; omega

theorem doubleBonus (m : ℕ) (f g : ℕ → ℕ) (hm : Odd m)
    (hf : ∀ d : ℕ, d ∣ m → ∏ e ∈ Nat.divisors d, f e = side true d)
    (hg : ∀ d : ℕ, d ∣ m → ∏ e ∈ Nat.divisors d, g e = side false d)
    (d : ℕ) (hd : d ∣ m) (h : twice d) : 5 ∣ f d + 1 ∧ 5 ∣ g d + 1 := by
  refine invFour _ _ ?_ (bonus m f g hm hf hg d hd (Or.inr h))
  let F := fun t => f t * g t
  let V := fun t : ℕ => (4^t+1)/5
  have full (t : ℕ) (dv : t ∣ m) : ∏ e ∈ t.divisors, F e = 5 * V t := by
    unfold F
    have ot := hm.of_dvd_nat dv
    rw [prod_mul_distrib,hf _ dv,hg _ dv,pair ot]
    exact (quotFive t ot).1
  have od := hm.of_dvd_nat hd
  have mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by
    have ho := Nat.odd_iff.mp od
    omega⟩
  obtain ⟨x,p,q,rfl,hp,hq,pq,p4,q4,hx⟩ := h
  have dp := dvd_mul_right (x*p) q
  have dq : x*q ∣ x*p*q := by rw [mul_right_comm]; exact dvd_mul_right _ _
  have dx := (dvd_mul_right x p).trans dp
  have hu := prod_union_inter (s₁ := (x*p).divisors) (s₂ := (x*q).divisors) (f := F)
  rw [← twoDivision x p q hp hq hx,twoInter x p q hp hq pq,
      full x (dx.trans hd),full (x*p) (dp.trans hd),full (x*q) (dq.trans hd)] at hu
  have h0 := mul_prod_erase _ F mem
  rw [full _ hd] at h0
  have eq : F (x*p*q) * (V (x*p) * V (x*q)) = V (x*p*q) * V x := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25)
    calc
      _ = F (x*p*q) * (5 * V (x*p) * (5 * V (x*q))) := by ring
      _ = _ := by rw [← hu, ← mul_assoc, h0]; ring
  have factor (t : ℕ) (ot : Odd t) : V t ≡ t [MOD 5] := (quotFive t ot).2
  have cp : Nat.Coprime 5 (x*p*q) := by
    apply Nat.prime_five.coprime_iff_not_dvd.mpr
    intro dv
    have pn : 5 ≠ p := by omega
    have qn : 5 ≠ q := by omega
    rcases Nat.prime_five.dvd_mul.mp dv with a|b
    · rcases Nat.prime_five.dvd_mul.mp a with c|e
      · exact (hx _ Nat.prime_five c).elim pn qn
      · exact pn ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp e)
    · exact qn ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp b)
  have co : Nat.Coprime 5 (x*p*(x*q)) := (cp.of_dvd_right dp).mul_right (cp.of_dvd_right dq)
  have rel : x*p*(x*q)*F (x*p*q) ≡ x*p*(x*q)*1 [MOD 5] := by
    rw [mul_comm _ (F _),mul_one]
    refine ((factor _ (od.of_dvd_nat dp)).symm.mul
        (factor _ (od.of_dvd_nat dq)).symm).mul_left _ |>.trans ?_
    rw [eq, show x*p*(x*q)=x*p*q*x by ring]
    exact (factor _ od).mul (factor _ (od.of_dvd_nat dx))
  exact Nat.ModEq.cancel_left_of_coprime co rel

end BinaryPrimitive

/-
We reuse the elementary binary support argument in our TwoBinaryRoots
file and the ordinary-child proof from our RootLeaves file. The latter
uses the auxiliary seed exponent 2 here, so the eleven-adic exponent
of the physical integer is unrestricted.
-/
namespace RootLeaves

private theorem lift121 (k u : ℕ) : ∃v : ℕ,121^(2^k*u)=1+(8*2^k)*v := by
  have lifted (i : ℕ) : ∃t : ℕ,121^(2^i)=1+(8*2^i)*t := by
    induction i with
    | zero => exact ⟨15,by decide⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t+4*2^i*t^2,?_⟩
      rw [pow_succ 2 i,pow_mul,ht]
      ring
  obtain ⟨t,ht⟩ := lifted k
  rw [pow_mul,ht]
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+t+(8*2^k)*w*t,?_⟩
    rw [pow_succ,hw]
    ring

private theorem seed_mod_four {p x e : ℕ} (hp : p.Prime) (p2 : p≠2) (e4 : e%4=2)
    (seed : p∣x^e+1) : p%4=1 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [show e=e/2*2 by omega,pow_mul] at seed
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at z
  have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left z)
  have oddP := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
  omega

private theorem powers_excluded {p h a b : ℕ} (hp : p.Prime) (four : p%4=1)
    (form : p+1=2*11^(2*h)) (ha : a%4=2) (hb : b%4=2)
    (seed : p∣2^a+1 ∨ p∣11^b+1) : False := by
  have hpos : h≠0 := by rintro rfl; norm_num at form; have := hp.two_le;omega
  have hpow : 11^2 ≤ 11^(2*h) := by
    apply Nat.pow_le_pow_right (by decide);omega
  have gt : 11<p := by norm_num at hpow;omega
  have div11 : 11∣p+1 := by
    rw [form]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : 2*h≠0)) _
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have nonsquare : ¬IsSquare ((11:ℕ):ZMod p) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=11) four (by decide)]
    rw [←ZMod.natCast_mod p 11,show p%11=10 by omega]
    decide +kernel
  have nz : ((11:ℕ):ZMod p)≠0 := fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) gt) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have neg : ((11:ℕ):ZMod p)^(p/2)= -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left (fun eq => nonsquare ((ZMod.euler_criterion p nz).mpr eq))
  obtain ⟨k,u,uodd,hu⟩ := Nat.exists_eq_two_pow_mul_odd hpos
  obtain ⟨s,hs⟩ := lift121 k u
  have eqpower : (11:ℕ)^(2*h)=121^h := by rw [pow_mul];norm_num
  have half : p/2=(8*2^k)*s := by rw [eqpower,hu,hs] at form;omega
  have kill {t m d : ℕ} (om : Odd m) (et : p/2*m=t*d) (order : (11:ZMod p)^t=1) : False := by
    have eq : (-1:ZMod p)=1 := calc
      _ = (((11:ℕ):ZMod p)^(p/2))^m := by rw [neg,om.neg_one_pow]
      _ = ((11:ZMod p)^t)^d := by norm_cast; rw [←pow_mul,et,pow_mul]
      _ = 1 := by rw [order,one_pow]
    have vanish : ((2:ℕ):ZMod p)=0 := by change (2:ZMod p)=0; linear_combination -eq
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff _ _).mp vanish)
  rcases seed with sa|sb
  · have z := (ZMod.natCast_eq_zero_iff _ _).mpr sa
    push_cast at z
    have n := eq_neg_of_add_eq_zero_left z
    have oa : (2:ZMod p)^(2*a)=1 := by rw [mul_comm,pow_mul,n];norm_num
    have base : (2:ZMod p)*(11:ZMod p)^(2*h)=1 := by
      have eq := congrArg (fun z : ℕ => (z:ZMod p)) form
      push_cast at eq
      simpa only [ZMod.natCast_self,zero_add] using eq.symm
    have order : (11:ZMod p)^(4*h*a)=1 := by
      have rel := congrArg (fun x : ZMod p => x^(2*a)) base
      change ((2:ZMod p)*11^(2*h))^(2*a)=1^(2*a) at rel
      rwa [mul_pow,oa,one_mul,←pow_mul,show 2*h*(2*a)=4*h*a by ring,one_pow] at rel
    let v := a/2
    have av : a=2*v := by dsimp [v];omega
    have vo : Odd v := Nat.odd_iff.mpr (by dsimp [v];omega)
    apply kill (d:=s) (uodd.mul vo) _ order
    rw [half,hu,av];ring
  · have z := (ZMod.natCast_eq_zero_iff _ _).mpr sb
    push_cast at z
    have n := eq_neg_of_add_eq_zero_left z
    have order : (11:ZMod p)^(2*b)=1 := by rw [mul_comm,pow_mul,n];norm_num
    let v := b/2
    have bv : b=2*v := by dsimp [v];omega
    have vo : Odd v := Nat.odd_iff.mpr (by dsimp [v];omega)
    apply kill (d:=2*2^k*s) vo _ order
    rw [half,bv];ring

theorem no_smooth_root {a b p e f : ℕ} (hp : p.Prime) (p2 : p≠2)
    (ha : a%4=2) (hb : b%4=2) (seed : p∣2^a+1 ∨ p∣11^b+1) :
    p+1≠2^e*11^f := by
  intro eq
  have four : p%4=1 := seed.elim (seed_mod_four hp p2 ha) (seed_mod_four hp p2 hb)
  have eone : e=1 := by
    cases e with
    | zero =>
      have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^f) from (by decide : Odd (11:ℕ)).pow)
      simp only [pow_zero,one_mul] at eq
      omega
    | succ e =>
      cases e with
      | zero => rfl
      | succ e =>
        have d4 : 4∣p+1 := by
          rw [eq,show 2^(e+2)=4*2^e by ring,mul_assoc]
          exact dvd_mul_right _ _
        omega
  rw [eone,pow_one] at eq
  have feven : f%2=0 := by
    by_contra bad
    have fprod : f=2*(f/2)+1 := by omega
    have red : (11^2:ℕ) ≡ 1 [MOD 3] := by decide
    have power := (red.pow (f/2)).mul_right 11
    rw [one_pow,one_mul,←pow_mul,←pow_succ,←fprod] at power
    have mod3 : 11^f%3=2 := power
    have dvd3 : 3∣p := by omega
    have three := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp dvd3
    omega
  exact powers_excluded (h:=f/2) hp four (by simpa only [show 2*(f/2)=f by omega] using eq) ha hb seed

/-- Each ordinary prime divisor of either seed has a child outside two and eleven. -/
theorem exists_ordinary_child {a b p : ℕ} (hp : p.Prime) (p2 : p≠2)
    (ha : a%4=2) (hb : b%4=2) (seed : p∣2^a+1 ∨ p∣11^b+1) :
    ∃q : ℕ,q.Prime ∧ q≠2 ∧ q≠11 ∧ q∣p+1 := by
  by_contra! absent
  have split (l : List ℕ) (h : ∀q∈l,q=2 ∨ q=11) : ∃e f : ℕ,l.prod=2^e*11^f := by
    induction l with
    | nil => exact ⟨0,0,by simp⟩
    | cons q l ih =>
      obtain ⟨e,f,eq⟩ := ih (fun s sm => h s (by simp [sm]))
      rcases h q (by simp) with rfl|rfl
      · refine ⟨e+1,f,?_⟩; rw [List.prod_cons,eq,pow_succ];ring
      · refine ⟨e,f+1,?_⟩; rw [List.prod_cons,eq,pow_succ];ring
  obtain ⟨e,f,eq⟩ := split (p+1).primeFactorsList (by
    intro q qm
    by_contra! bad
    exact absent q (Nat.prime_of_mem_primeFactorsList qm) bad.1 bad.2 (Nat.dvd_of_mem_primeFactorsList qm))
  rw [Nat.prod_primeFactorsList (Nat.succ_ne_zero p)] at eq
  exact no_smooth_root hp p2 ha hb seed eq

end RootLeaves

/- Distinct children and residue restrictions on direct binary roots. -/
namespace BinaryPrimitive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) :
    let P := (n.primeFactors.erase 2).filter (fun q => q∉({11}:Finset ℕ))
    (∀ q : ℕ, q.Prime → q∣2^padicValNat 2 n+1 → q∈P) ∧
    (∀ q∈P, ¬5∣q+1) ∧ (∀ q∈P, q≠3 → q≠5 → q%3=1) ∧
    (∀ p : ℕ, p.Prime → p≠2 → p≠11 → ∀ q∈P, p∣q+1 → p∈P) ∧
    (∀ p : ℕ, p.Prime → p≠2 → p≠11 → ∀ q∈P, ∀ r∈P, p∣q+1 → p∣r+1 → q=r) ∧
    (∀ q∈P, q≠5 → ¬3∣q+1) := by
  intro P
  let a:=padicValNat 2 n
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have m11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩
  obtain ⟨pp,bal⟩ := kernel_balance_one hn m11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨closed,seed,unique,once,_⟩ := facts pp
    (prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)) bal
  change a%4=2 at ha
  have odd2 : ¬2∣2^a+1 := by have d:2∣2^a:=dvd_pow_self _ (by omega); omega
  have odd11 : ¬11∣2^a+1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at z
    rw [show a=a/2+a/2 by omega,pow_add] at z
    exact (show ∀v:ZMod 11,v*v+1≠0 by decide) _ z
  have roots (q : ℕ) (pr : q.Prime) (hit : q∣2^a+1) : q∈P :=
    seed q pr (fun e => odd2 (e ▸ hit))
      (fun m => odd11 ((Finset.mem_singleton.mp m) ▸ hit)) hit
  have five : 5∣2^a+1 := by
    have e : 2^a ≡ 4 [MOD 5] := by
      rw [show a=4*(a/4)+2 by omega,pow_add,pow_mul]
      simpa only [one_pow,one_mul,show (2:ℕ)^2=4 by decide] using (((by decide : 2^4 ≡ 1 [MOD 5]).pow (a/4)).mul_right (4:ℕ))
    exact Nat.modEq_zero_iff_dvd.mp ((e.add_right 1).trans (by decide))
  have use5 := roots 5 (by decide) five
  have no (q : ℕ) (hq : q∈P) (ne : q≠5) (d : 3∣q+1) : False :=
    ne (unique 3 (by decide) (by decide) (by decide) q hq 5 use5 d (by decide))
  refine ⟨roots,once 5 (by decide) (by decide) (by decide) five,?_,?_,?_,no⟩
  · intro q hq ne ne5
    have z : ¬3∣q := fun d => ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3)
      (pp q hq).1).mp d).symm
    have t : ¬3∣q+1 := no q hq ne5
    clear * - z t
    omega
  · exact fun p hp h2 h11 => closed p hp h2 (by simpa using h11)
  · exact fun p hp h2 h11 => unique p hp h2 (by simpa using h11)

theorem prevent_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) :
    ∀ q : ℕ, q.Prime → q≠5 → q∣2^padicValNat 2 n+1 → ¬5∣q+1 := by
  intro q pr _ d
  obtain ⟨roots,five,_⟩ := support hn hu ha
  exact five q (roots q pr d)

theorem witnesses {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) {R : Finset ℕ}
    (hr : ∀ q∈R, Nat.Prime q ∧ q≠5 ∧ q∣2^padicValNat 2 n+1) :
    R.card ≤ (n.primeFactors.filter fun p => p≠2 ∧ p≠11 ∧
      ¬p∣(2^padicValNat 2 n+1)*(11^n.factorization 11+1)).card := by
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({11}:Finset ℕ))
  have roots := (support hn hu ha).1
  have mem (q : ℕ) (hq : q∈R) : q∈P := roots q (hr q hq).1 (hr q hq).2.2
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have m11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩
  obtain ⟨pp,bal⟩ := kernel_balance_one hn m11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨closed,_,un,spent,_,_,_,spent'⟩ := facts pp
    (prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)) bal
  have get (q : ℕ) (hq : q∈R) : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠11 ∧ p∣q+1 :=
    RootLeaves.exists_ordinary_child (b:=2) (hr q hq).1 (pp q (mem q hq)).2 ha
      (by decide) (.inl (hr q hq).2.2)
  choose! f hf using get
  refine card_le_card_of_injOn f ?_ ?_
  · intro q hq
    obtain ⟨fp,f2,f11,fd⟩ := hf q hq
    have nt : f q∉({11}:Finset ℕ) := by simpa using f11
    have m := closed _ fp f2 nt q (mem q hq) fd
    refine mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp m).1).2,f2,f11,?_⟩
    intro d
    rcases fp.dvd_mul.mp d with first|second
    · exact spent _ fp f2 nt first q (mem q hq) fd
    · exact spent' _ fp f2 nt (by rwa [add_comm]) q (mem q hq) fd
  · intro q hq v hv eq
    obtain ⟨fp,f2,f11,fd⟩ := hf q hq
    exact un _ fp f2 (by simpa using f11) q (mem q hq) v (mem v hv) fd
      (by rw [eq];exact (hf v hv).2.2.2)

end BinaryPrimitive

namespace BinaryPrimitive
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def single (d : ℕ) : Prop :=
  (∃ x p : ℕ, d = x*p ∧ p.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ x → r=p) ∧
    (p%20=9 ∨ (p%20=7 ∧ x%4=1) ∨ (p%20=3 ∧ x%4=3)))

theorem physical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) (ht : padicValNat 2 n % 20 ≠ 10) (h13 : ¬13∣n) :
    let a := padicValNat 2 n
    let m := a/2
    let W (d : ℕ) : ℕ := if twice d then 4 else if single d then 3 else 2
    let D := m.divisors.erase 1
    let P := (4^m+1:ℕ).primeFactors.erase 5
    (∀ d∈D, W d ≤ (slice m d).card) ∧
    (∑ d∈D,W d) ≤ P.card ∧
    P.card ≤ (n.primeFactors.filter fun p => p≠2 ∧ p≠11 ∧
      ¬p∣(2^a+1)*(11^n.factorization 11+1)).card := by
  intro a m W D P
  change a%4=2 at ha
  change a%20≠10 at ht
  have hm : Odd m := by rw [Nat.odd_iff]; omega
  have eq : 4^m = 2^a := by
    rw [show 4=(2:ℕ)^2 by decide,←pow_mul,show 2*m=a by omega]
  have sq : Squarefree (4^m+1) := by
    rw [eq]
    obtain ⟨d11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
    have m11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩
    obtain ⟨pp,bal⟩ := kernel_balance_one hn m11 (by decide) simples
    rw [Nat.factorization_def n Nat.prime_two] at bal
    obtain ⟨_,_,_,_,nosq,_⟩:=facts pp
      (prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)) bal
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr square
    have hit : p∣2^a+1 := (dvd_mul_right p p).trans square
    have pm := mem_filter.mp ((support hn hu ha).1 p pr hit)
    exact nosq p pr (mem_erase.mp pm.1).1 pm.2 square
  have rough (p : ℕ) (hp : Nat.Prime p) (dv : p∣m) : 7≤p := by
    by_contra! h
    have low := hp.two_le
    have h3 : p = 3 := by
      have h4 : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
      have h6 : p≠6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
      have h2 : p≠2 := by rintro rfl; omega
      have h5 : p≠5 := by rintro rfl; omega
      omega
    subst p
    have three : period 13 ∣ 3 := (order_character (by decide : Odd 3)).mpr (by decide)
    have hit : 13∣4^m+1 := (order_character hm).mp (three.trans dv)
    rw [eq] at hit
    have mem := (support hn hu ha).1 13 (by decide) hit
    exact h13 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1))
  have no (p : ℕ) (hp : Nat.Prime p) (ne : p≠5) (dv : p∣4^m+1) : ¬5∣p+1 := by
    rw [eq] at dv
    exact prevent_five hn hu ha p hp ne dv
  have pay := gather hm sq rough no single twice
    (doubleBonus m (atom m true) (atom m false) hm (restore hm sq true) (restore hm sq false))
    (fun d hd h => bonus m (atom m true) (atom m false) hm (restore hm sq true)
      (restore hm sq false) d hd (.inl h))
  refine ⟨pay.1,pay.2,witnesses hn hu ha (R:=P) ?_⟩
  intro q hq
  obtain ⟨ne,pm⟩ := mem_erase.mp hq
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
  rw [eq] at dv
  exact ⟨pr,ne,dv⟩

end BinaryPrimitive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu a ha ht h13
  exact BinaryPrimitive.physical hn hu ha ht h13
