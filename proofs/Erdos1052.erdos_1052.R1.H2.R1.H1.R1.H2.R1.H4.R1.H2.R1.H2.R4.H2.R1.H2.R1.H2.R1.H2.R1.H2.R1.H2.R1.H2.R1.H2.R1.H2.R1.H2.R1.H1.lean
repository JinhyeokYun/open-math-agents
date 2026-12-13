import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
This proof reuses the physical support, Gaussian factors and Moebius
argument developed for the preceding primitive-prime result. For the
classical two-prime result see Grechkoseeva, arXiv:2504.04729, Theorem 2.
The estimates below use no external theorem on primitive divisors.

The new quantities are valuations of a multiplicative map. Each
ordinary prime is charged via its shift. A multiplicative sign records
the information modulo twelve that survives the zero cost of 11.
Combining that sign with the residue modulo five yields a finite table.
A second table prices nonempty products in each primitive part. The
formulas for those prices use two different residue computations,
modulo eight and modulo five, on the same two oriented factors.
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

theorem residue {d : ℕ} (s : Bool) (_h : Odd d) (hd : 5 ≤ d) :
    side s d % 8 = 1 := by
  have r : root s ^ 4 = (⟨-4,0⟩ : GaussianInt) := by cases s <;> rfl
  have eq := castSide s d
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ d by omega)
  rw [hk,pow_add,pow_add,r,re_mul] at eq
  change (side s (4+k) : ℤ) = 16 * 2^k + 1 -
    2*(-4*(root s ^ k).re + -1 * 0 * (root s ^ k).im) at eq
  rw [hk]
  omega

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

end BinaryPrimitive

/- Modulo eight the arithmetic Möbius function is a multiplicative correction
to the second Gaussian factor via the square-zero element 4. -/
namespace ResidueCost
open Finset BinaryPrimitive ArithmeticFunction
open scoped Classical

private noncomputable def model (s : Bool) (d : ℕ) : ZMod 8 :=
  if s then 1 else 1 + 4 * (moebius d : ZMod 8)

private theorem model_product (s : Bool) (S : Finset ℕ) :
    (∏ d ∈ S, model s d) =
      if s then 1 else 1 + 4 * ((∑ d ∈ S, moebius d : ℤ) : ZMod 8) := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, Int.cast_add]
      have h44 : (4:ZMod 8)*4=0 := by decide
      simp only [model, Bool.false_eq_true, ↓reduceIte]
      linear_combination ((moebius a : ZMod 8) * ((∑ d ∈ S, moebius d : ℤ) : ZMod 8)) * h44
  · simp [model]

private theorem model_square (s : Bool) (d : ℕ) : (model s d)^2=1 := by
  have h8 : ∀ x : ZMod 8, (1+4*x)^2=1 := by decide
  cases s <;> simp [model,h8]

private theorem model_sum {m d : ℕ} (hm : Odd m)
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) (hd : d∣m) (s : Bool) :
    (∏ t ∈ d.divisors, model s t) = (side s d : ZMod 8) := by
  rw [model_product, ←coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases e : d=1
  · subst d
    cases s <;> decide
  have od := odd_sub hm hd
  have large := rough d.minFac (Nat.minFac_prime e) ((Nat.minFac_dvd d).trans hd)
  have dp := Nat.minFac_le (show 0<d by have := Nat.odd_iff.mp od; omega)
  have h := (ZMod.natCast_eq_natCast_iff' (side s d) 1 8).mpr (residue s od (by omega))
  rw [h, if_neg e]
  cases s <;> simp

private theorem recover_model {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) (hd : d∣m) (s : Bool) :
    (atom m s d : ZMod 8) = model s d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have od := Nat.odd_iff.mp (odd_sub hm hd)
    have mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
    have eq := model_sum hm rough hd s
    rw [←restore hm sq s d hd, Nat.cast_prod, ←mul_prod_erase _ _ mem,
      ←mul_prod_erase _ (fun t => (atom m s t : ZMod 8)) mem] at eq
    have same : (∏ t ∈ d.divisors.erase d, (atom m s t : ZMod 8)) =
        ∏ t ∈ d.divisors.erase d, model s t := by
      refine prod_congr rfl ?_
      intro t ht
      obtain ⟨ne,memt⟩ := mem_erase.mp ht
      have dv := Nat.dvd_of_mem_divisors memt
      exact ih t (lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv) ne) (dv.trans hd)
    rw [same] at eq
    have inv : (∏ t ∈ d.divisors.erase d, model s t)^2=1 := by
      rw [←Finset.prod_pow]
      exact prod_eq_one fun t _ => model_square s t
    have e := congrArg (fun z => z * ∏ t ∈ d.divisors.erase d, model s t) eq
    simpa only [mul_assoc, ←pow_two, inv, mul_one] using e.symm

theorem signs {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) (hd : d∣m) (_big : 1<d) :
    atom m true d%8=1 ∧ atom m false d%8=(if Squarefree d then 5 else 1) := by
  have h := recover_model hm sq rough hd false
  simp only [model, Bool.false_eq_true, ↓reduceIte] at h
  constructor
  · exact (ZMod.natCast_eq_natCast_iff' _ 1 8).mp (by
      rw [recover_model hm sq rough hd true]; rfl)
  · split
    next sf =>
      apply (ZMod.natCast_eq_natCast_iff' _ 5 8).mp
      have ab := abs_eq (show (0:ℤ) ≤ 1 by decide) |>.mp
        (abs_moebius_eq_one_of_squarefree sf)
      rw [h]
      rcases ab with h1|h1 <;> rw [h1] <;> decide
    next ns =>
      apply (ZMod.natCast_eq_natCast_iff' _ 1 8).mp
      rw [h,moebius_eq_zero_of_not_squarefree ns]
      decide

end ResidueCost

/- Evaluate the two residues whenever d has only one prime factor. -/
namespace ResidueCost
open Finset BinaryPrimitive

private theorem invert_five (a b c : ℕ) (hb : b=1 ∨ b=3)
    (e : a*b%5=c%5) : a%5=c*b^3%5 := by
  have h := Nat.ModEq.mul_right (b^3) (show a*b ≡ c [MOD 5] from e)
  change (a*b*b^3)%5=(c*b^3)%5 at h
  rw [←h]
  rcases hb with rfl|rfl <;> norm_num
  omega

private theorem prime_form {m x p : ℕ}
    (hm : Odd m) (sq : Squarefree (4^m+1)) (nx : ¬5∣x)
    (hd : x*p∣m) (hp : p.Prime) (hx : ∀ r : ℕ, r.Prime → r∣x → r=p) :
    atom m true (x*p)%5 = (x*p%4)*(x%4)^3%5 ∧
    atom m false (x*p)%5 = p*(x%4)*(x*p%4)^3%5 := by
  have od := odd_sub hm hd
  have xo := odd_sub od (dvd_mul_right x p)
  have po := odd_sub od (dvd_mul_left p x)
  have mem : x*p ∈ (x*p).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by
    have ho := Nat.odd_iff.mp od
    omega⟩
  have eq (s : Bool) : atom m s (x*p)*side s x = side s (x*p) := by
    have h0 := mul_prod_erase _ (atom m s) mem
    rw [oneDivision x p hp hx,restore hm sq s x ((dvd_mul_right x p).trans hd),
      restore hm sq s _ hd] at h0
    exact h0
  constructor
  · apply invert_five
    · have := Nat.odd_iff.mp xo
      omega
    · have h := congrArg (·%5) (eq true)
      change _%5=_%5 at h
      rw [Nat.mul_mod,plusFive xo,plusFive od] at h
      rw [Nat.mul_mod,Nat.mod_eq_of_lt (show x%4<5 by omega),
        Nat.mod_eq_of_lt (show x*p%4<5 by omega)]
      exact h
  · apply invert_five
    · have := Nat.odd_iff.mp od
      omega
    · exact primitiveFive x p _ xo po nx (eq false)

theorem primary {m d : ℕ}
    (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) (hd : d∣m)
    (big : 1<d) (one : d.primeFactors.card=1) :
    let p:=d.minFac
    let x:=d/p
    atom m true d%5 = (d%4)*(x%4)^3%5 ∧
    atom m false d%5 = p*(x%4)*(d%4)^3%5 := by
  intro p x
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have dv : p∣d := Nat.minFac_dvd d
  have eq : x*p=d := Nat.div_mul_cancel dv
  have sub : x∣m := dvd_trans (show x∣d from ⟨p,eq.symm⟩) hd
  have nx : ¬5∣x := fun h5 => by
    have := rough 5 Nat.prime_five (h5.trans sub)
    omega
  have hx (r : ℕ) (pr : r.Prime) (hit : r∣x) : r=p := by
    have rd := hit.trans (show x∣d from ⟨p,eq.symm⟩)
    have rm := Nat.mem_primeFactors.mpr ⟨pr,rd,by omega⟩
    have pm := Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩
    obtain ⟨q,qm⟩ := card_eq_one.mp one
    rw [qm,mem_singleton] at rm pm
    exact rm.trans pm.symm
  have form := prime_form hm sq nx (show x*p∣m by rw [eq];exact hd) hp hx
  rw [eq] at form
  exact form

end ResidueCost

/- The joint primitive contribution modulo five is supported on prime powers.
We first prove the divisor product identity in the naturals, then cancel
proper divisors in the residue field after removing the unique factor 5. -/
namespace ResidueCost
open Finset BinaryPrimitive

private def weight (m e : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, ∏ i ∈ Icc 1 (m.factorization p), if p^i=e then p else 1

private theorem weights {m d : ℕ} (hm : m≠0) (hd : d∣m) :
    (∏ e ∈ d.divisors, weight m e) = d := by
  have nz : d≠0 := by rintro rfl; simp_all
  have sub : d.primeFactors ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hd,hm⟩
  unfold weight
  rw [Finset.prod_comm]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization nz).symm
  refine Eq.trans ?_ (prod_subset sub (f:=fun p => p ^ d.factorization p) ?_).symm
  · refine prod_congr rfl ?_
    intro p pm
    have pr := Nat.prime_of_mem_primeFactors pm
    have le : d.factorization p ≤ m.factorization p := (Nat.factorization_le_iff_dvd nz hm).mpr hd p
    rw [Finset.prod_comm]
    simp only [Finset.prod_ite_eq,Nat.mem_divisors,nz,ne_eq,not_false_eq_true,and_true,
      pr.pow_dvd_iff_le_factorization nz]
    have eq : (Icc 1 (m.factorization p)).filter (fun i => i≤d.factorization p)
        = Icc 1 (d.factorization p) := by
      ext i
      rw [mem_filter,mem_Icc,mem_Icc]
      omega
    rw [←prod_filter,eq,prod_const,Nat.card_Icc]
    simp
  · intro p _ no
    have zero : d.factorization p = 0 := by
      by_contra h
      exact no (by simpa only [Nat.support_factorization] using
        (Finsupp.mem_support_iff.mpr h : p ∈ d.factorization.support))
    rw [zero,pow_zero]

private noncomputable def joint (m e : ℕ) : ℕ :=
  if e=1 then 1 else atom m true e * atom m false e

private theorem joints {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1))
    (hd : d∣m) : (∏ e ∈ d.divisors, joint m e) % 5 = d%5 := by
  have prod (u : ℕ) (du : u∣m) :
      ∏ e∈u.divisors, (atom m true e * atom m false e) = 4^u+1 := by
    rw [prod_mul_distrib,restore hm sq true u du,restore hm sq false u du,
      pair (odd_sub hm du)]
  have first := prod 1 (one_dvd _)
  simp at first
  have nz : d≠0 := by have := Nat.odd_iff.mp (odd_sub hm hd);omega
  have mem : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩
  have eq : 5*(∏ e∈d.divisors, joint m e) = 4^d+1 := by
    rw [←prod d hd,← mul_prod_erase _ _ mem,
      ←mul_prod_erase _ (fun e => atom m true e * atom m false e) mem,first]
    simp only [joint,↓reduceIte,one_mul]
    refine congrArg (5 * ·) (prod_congr rfl ?_)
    exact fun e he => if_neg (mem_erase.mp he).1
  have k := congrArg (·%25) eq
  rw [quarticFive d (odd_sub hm hd),show 25=5*5 by rfl,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at k
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<5) k

private theorem joint_weight {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) (hd : d∣m) :
    joint m d % 5 = weight m d % 5 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have odd := Nat.odd_iff.mp (odd_sub hm hd)
    have hn : m≠0 := by have := Nat.odd_iff.mp hm;omega
    have dm : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
    have eq := joints hm sq hd
    have fact := weights hn hd
    rw [←mul_prod_erase _ _ dm] at fact eq
    have nz : ¬5∣ ∏ e∈d.divisors.erase d,weight m e := by
      intro dvd
      have x := dvd_mul_of_dvd_right dvd (weight m d)
      rw [fact] at x
      have := rough 5 (by decide) (x.trans hd)
      omega
    have cmp : (∏ e∈d.divisors.erase d,joint m e) ≡
        (∏ e∈d.divisors.erase d,weight m e) [MOD 5] := by
      apply Nat.ModEq.prod
      intro e he
      obtain ⟨ne,de⟩ := mem_erase.mp he
      have dv := Nat.dvd_of_mem_divisors de
      exact ih e (lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv) ne) (dv.trans hd)
    have t := (cmp.mul_left (joint m d)).symm.trans
      (show joint m d * (∏ e∈d.divisors.erase d,joint m e) ≡ d [MOD 5] from eq)
    have endEq : d ≡ weight m d * (∏ e∈d.divisors.erase d,weight m e) [MOD 5] :=
      congrArg (·%5) fact.symm
    have w := t.trans endEq
    exact Nat.ModEq.cancel_right_of_coprime ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr nz) w

theorem mixed {m d : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) (hd : d∣m) (big : 1<d)
    (many : 1<d.primeFactors.card) : atom m true d * atom m false d % 5 = 1 := by
  have eq : weight m d = 1 := by
    refine prod_eq_one (fun p pm => prod_eq_one fun i hi => if_neg ?_)
    intro hp
    rw [←hp,Nat.primeFactors_pow p (by have := (mem_Icc.mp hi).1;omega),
      (Nat.prime_of_mem_primeFactors pm).primeFactors,card_singleton] at many
    omega
  simpa only [joint,if_neg (by omega : d≠1),eq] using joint_weight hm sq rough hd

end ResidueCost

/- Multiplicative bounds for valuation costs on a closed prime set. -/

namespace ResidueCost

def lam (s : Bool) (r : ℕ) : ℕ :=
  if s then if r=1 then 0 else if r=2 then 5 else 4
  else if r=1 then 4 else if r=2 then 3 else if r=3 then 2 else 6

def mu (s : Bool) (r : ℕ) : ℕ :=
  if s then if r=1 then 2 else if r=2 then 5 else if r=3 then 6 else 8
  else if r=1 then 5 else if r=2 then 7 else if r=3 then 4 else 10

def chi (x : ℕ) : Bool := decide (x%12=1 ∨ x%12=11)
def delta (x : ℕ) : Bool := decide (x%8=1)
def cost (F : ℕ →* ℕ) (x : ℕ) : ℕ := (F x).factorization 2

private theorem chi_prod {x y : ℕ} (x2 : x%2=1) (y2 : y%2=1)
    (x3 : x%3≠0) (y3 : y%3≠0) :
    chi (x*y) = (chi x == chi y) := by
  have check : ∀ a b : Fin 12, a.val%2=1 → b.val%2=1 → a.val%3≠0 → b.val%3≠0 →
      chi (a.val*b.val) = (chi a.val == chi b.val) := by decide +kernel
  have h := check ⟨x%12,by omega⟩ ⟨y%12,by omega⟩ (by dsimp;omega)
    (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  unfold chi at *
  simp only [Nat.mod_mod] at h
  rw [Nat.mul_mod]
  exact h

private theorem lam_prod (s t : Bool) {x y : ℕ} (x5 : x%5≠0) (y5 : y%5≠0) :
    lam (s == t) (x*y%5) ≤ lam s (x%5)+lam t (y%5) := by
  have h : ∀ u v : Bool, ∀ a b : Fin 5, a.val≠0 → b.val≠0 →
      lam (u == v) (a.val*b.val%5) ≤ lam u a.val+lam v b.val := by decide +kernel
  rw [Nat.mul_mod]
  exact h s t ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ x5 y5

private theorem mu_prod {x y : ℕ} (x4 : x%4=1) (y4 : y%4=1)
    (x5 : x%5≠0) (y5 : y%5≠0) :
    mu (delta (x*y)) (x*y%5) ≤ mu (delta x) (x%5)+mu (delta y) (y%5) := by
  have h : ∀ u v : Bool, ∀ a b : Fin 5, a.val≠0 → b.val≠0 →
      mu (u == v) (a.val*b.val%5) ≤ mu u a.val+mu v b.val := by decide +kernel
  have ds : delta (x*y) = (delta x == delta y) := by
    unfold delta
    rw [Nat.mul_mod]
    rcases (show x%8=1 ∨ x%8=5 by omega) with e|e <;>
      rcases (show y%8=1 ∨ y%8=5 by omega) with f|f <;> rw [e,f] <;> decide
  rw [ds,Nat.mul_mod]
  exact h _ _ ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ x5 y5

private theorem transition {r u y : ℕ} (odd : y%2=1) (u1 : 0<u)
    (eq : r+1=2^u*y) (r3 : r%3=1) (r5 : r%5=1 ∨ r%5=2 ∨ r%5=3)
    (y5 : y%5≠0) : lam (chi r) (r%5) ≤ u+lam (chi y) (y%5) := by
  have calcSign : chi r = decide (u=1) := by
    unfold chi
    by_cases hu : u=1
    · rw [hu] at eq
      norm_num at eq
      simp [hu,show r%12=1 by omega]
    have four : 4∣r+1 := eq.symm ▸ dvd_mul_of_dvd_left
      (show 2^2∣2^u from pow_dvd_pow 2 (by omega)) y
    simp [hu,show r%12≠1 by omega,show r%12≠11 by omega]
  rw [calcSign]
  by_cases big : 4 ≤ u
  · simp only [show u≠1 by omega,decide_false,lam,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> omega
  have h : ∀ i : Fin 4, ∀ a b : Fin 5, ∀ s : Bool, i.val>0 →
      1≤a.val → a.val≤3 → b.val≠0 → (a.val+1)%5=2^i.val*b.val%5 →
      lam (decide (i.val=1)) a.val ≤ i.val+lam s b.val := by decide +kernel
  refine h ⟨u,by omega⟩ ⟨r%5,by omega⟩ ⟨y%5,by omega⟩ (chi y) u1
    (by dsimp;omega) (by dsimp;omega) y5 ?_
  change (r%5+1)%5=2^u*(y%5)%5
  rw [Nat.mul_mod (2^u) (y%5),Nat.mod_mod,←Nat.mul_mod,←eq]
  omega

variable (F : ℕ →* ℕ) (f2 : F 2=2) (f11 : F 11=11)
  (step : ∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=F (p+1))

include f2 f11 step

theorem positive {x : ℕ} (hx : 0<x) : 0<F x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · simp [one]
    by_cases p : x.Prime
    · by_cases e2 : x=2
      · subst x; omega
      by_cases e11 : x=11
      · subst x; omega
      have odd := Nat.odd_iff.mp (p.odd_of_ne_two e2)
      rw [step x p e2 e11,show x+1=2*((x+1)/2) by omega,map_mul,f2]
      exact Nat.mul_pos (by decide) (ih _ (by omega) (by omega))
    obtain ⟨a,b,la,lb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤x)).mp p
    rw [map_mul]
    exact Nat.mul_pos (ih a la (Nat.pos_of_mul_pos_right hx))
      (ih b lb (Nat.pos_of_mul_pos_left hx))

theorem cost_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    cost F (x*y) = cost F x + cost F y := by
  unfold cost
  rw [map_mul,Nat.factorization_mul (positive F f2 f11 step hx).ne'
    (positive F f2 f11 step hy).ne',Finsupp.add_apply]

private theorem price {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h11 : p≠11)
    {u y : ℕ} (eq : p+1=2^u*y) : cost F p = u+cost F y := by
  have hy : 0<y := Nat.pos_of_mul_pos_left (show 0<2^u*y by omega)
  have h : cost F (2^u) = u := by
    unfold cost
    rw [map_pow,f2,Nat.factorization_pow_self Nat.prime_two]
  have lift : cost F p = cost F (2^u*y) := by unfold cost;rw [step p hp h2 h11,eq]
  rw [lift,cost_mul F f2 f11 step (by positivity) hy,h]

variable {T : Finset ℕ}
  (mem : ∀ r∈T, Nat.Prime r ∧ r≠2 ∧ r≠3 ∧ r≠5 ∧ r≠11 ∧ r%3=1 ∧ (r%5=1∨r%5=2∨r%5=3))
  (closed : ∀ r∈T,∀ q:ℕ,q.Prime→q≠2→q≠11→q∣r+1→q∈T)

include mem closed

private theorem ordinary {x : ℕ} (hx : 0<x)
    (supp : ∀ p : ℕ, p.Prime → p∣x → p=11 ∨ p∈T) :
    lam (chi x) (x%5) ≤ cost F x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have good (z : ℕ) (dz : z∣x) : z%2=1 ∧ z%3≠0 ∧ z%5≠0 := by
      have ex (p : ℕ) (hp : p.Prime) (small : p=2 ∨ p=3 ∨ p=5) : ¬ p∣z := by
        intro dv
        rcases supp p hp (dv.trans dz) with h|h
        · omega
        obtain ⟨_,h2,h3,h5,_⟩ := mem p h
        omega
      have a := ex 2 (by decide) (by decide)
      have b := ex 3 (by decide) (by decide)
      have c := ex 5 (by decide) (by decide)
      omega
    by_cases one : x=1
    · subst x; exact Nat.zero_le _
    by_cases pr : x.Prime
    · rcases supp x pr (dvd_refl x) with e|hxT
      · subst x; exact Nat.zero_le _
      obtain ⟨_,h2,_,_,h11,h3,h5⟩ := mem x hxT
      obtain ⟨u,y,oy,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
      have yo := Nat.odd_iff.mp oy
      have u1 : 0<u := by
        by_contra! h
        rw [show u=0 by omega,pow_zero,one_mul] at eq
        have := (good x (dvd_refl x)).1
        omega
      have dy : y∣x+1 := ⟨2^u, by rw [mul_comm,eq]⟩
      have recY : ∀ p : ℕ, p.Prime → p∣y → p=11 ∨ p∈T := by
        intro p hp pd
        by_cases e : p=11
        · exact Or.inl e
        exact Or.inr (closed x hxT p hp (by rintro rfl; omega) e (pd.trans dy))
      have y5 : y%5≠0 := by
        intro e
        rcases recY 5 (by decide) (Nat.dvd_of_mod_eq_zero e) with he|he
        · omega
        exact (mem 5 he).2.2.2.1 rfl
      have py : 0<y := Nat.pos_of_mul_pos_left (show 0<2^u*y by omega)
      have ls := Nat.mul_le_mul_right y (show 2≤2^u from Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤u by omega))
      rw [price F f2 f11 step pr h2 h11 eq]
      exact (transition yo u1 eq h3 h5 y5).trans (Nat.add_le_add_left
        (ih y (by have := pr.two_le; omega) py recY) _)
    obtain ⟨a,b,la,lb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤x)).mp pr
    have pa := Nat.pos_of_mul_pos_right hx
    have pb := Nat.pos_of_mul_pos_left hx
    have da := dvd_mul_right a b
    have db := dvd_mul_left b a
    obtain ⟨a2,a3,a5⟩ := good a da
    obtain ⟨b2,b3,b5⟩ := good b db
    rw [chi_prod a2 b2 a3 b3,cost_mul F f2 f11 step pa pb]
    exact (lam_prod _ _ a5 b5).trans (Nat.add_le_add
      (ih a la pa (fun p pp pd => supp p pp (pd.trans da)))
      (ih b lb pb (fun p pp pd => supp p pp (pd.trans db))))

private theorem rootPrice {r : ℕ} (hr : r∈T) (r4 : r%4=1)
    (child : ∃ q:ℕ,q.Prime ∧ q≠2 ∧ q≠11 ∧ q∣r+1) :
    mu (delta r) (r%5) ≤ cost F r := by
  obtain ⟨p,h2,_,_,h11,h3,h5⟩ := mem r hr
  let y := (r+1)/2
  have eq : r+1=2^1*y := by dsimp [y];omega
  have dy : y∣r+1 := ⟨2, by dsimp [y];omega⟩
  have py : 0<y := by dsimp [y];omega
  have bound := ordinary F f2 f11 step mem closed py (by
    intro q qp dv
    by_cases q11 : q=11
    · exact .inl q11
    exact .inr (closed r hr q qp (by rintro rfl;dsimp [y] at dv;omega) q11 (dv.trans dy)))
  have lower : 1 ≤ cost F y := by
    obtain ⟨q,qp,q2,q11,qd⟩ := child
    rw [eq,pow_one] at qd
    obtain ⟨z,hz⟩ := (qp.dvd_mul.mp qd).resolve_left
      (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
    have pz : 0<z := Nat.pos_of_mul_pos_left (hz ▸ py)
    have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    rw [hz,cost_mul F f2 f11 step qp.pos pz,
      price F f2 f11 step qp q2 q11 (show q+1=2^1*((q+1)/2) by omega)]
    omega
  have sign : chi y = delta r := by
    unfold chi delta
    dsimp [y]
    apply Bool.eq_iff_iff.mpr; simp; omega
  rw [sign] at bound
  rw [price F f2 f11 step p h2 h11 eq]
  have rem : y%5=((r%5+1)*3)%5 := by dsimp [y];omega
  rw [rem] at bound
  rcases h5 with e|e|e <;> rw [e] at bound ⊢ <;> cases sg : delta r <;>
    rw [sg] at bound <;> norm_num [mu,lam] at bound ⊢ <;> omega

theorem table {S : Finset ℕ}
    (ne : S.Nonempty) (sub : S⊆T)
    (roots : ∀ r∈S,r%4=1 ∧ ∃ q:ℕ,q.Prime ∧ q≠2 ∧ q≠11 ∧ q∣r+1) :
    mu (delta (∏ p∈S,p)) ((∏ p∈S,p)%5) ≤ cost F (∏ p∈S,p) := by
  suffices h : (∏ p∈S,p)%4=1 ∧ (∏ p∈S,p)%5≠0 ∧ 0<(∏ p∈S,p) ∧
      mu (delta (∏ p∈S,p)) ((∏ p∈S,p)%5) ≤ cost F (∏ p∈S,p) from h.2.2.2
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert p s hp ih =>
    have pm := sub (Finset.mem_insert_self p s)
    obtain ⟨p4,ch⟩ := roots p (Finset.mem_insert_self p s)
    have l := rootPrice F f2 f11 step mem closed pm p4 ch
    obtain ⟨pp,_,_,_,_,_,p5⟩ := mem p pm
    rw [Finset.prod_insert hp]
    by_cases e : s=∅
    · rw [e,Finset.prod_empty,mul_one]
      exact ⟨p4,by omega,pp.pos,l⟩
    obtain ⟨b4,b5,bp,bb⟩ := ih (Finset.nonempty_iff_ne_empty.mpr e)
      (fun q qh => sub (Finset.mem_insert_of_mem qh)) (fun q qh => roots q (Finset.mem_insert_of_mem qh))
    rw [cost_mul F f2 f11 step pp.pos bp]
    exact ⟨by rw [Nat.mul_mod,p4,b4],
      fun z => ((by decide : Nat.Prime 5).dvd_mul.mp (Nat.dvd_of_mod_eq_zero z)).elim
        (fun d => by omega) (fun d => b5 (Nat.mod_eq_zero_of_dvd d)),
      Nat.mul_pos pp.pos bp,
      (mu_prod p4 b4 (by omega) b5).trans (Nat.add_le_add l bb)⟩

end ResidueCost

/- Supporting ordinary primes and the input for the two residue tables. -/

namespace ResidueCost
open BinaryPrimitive
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem inputs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) (ht : padicValNat 2 n % 20 ≠ 10) (h13 : ¬13∣n) :
    let a := padicValNat 2 n
    let m := a/2
    Odd m ∧ 4^m=2^a ∧ Squarefree (4^m+1) ∧
      ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p := by
  intro a m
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
  exact ⟨hm,eq,sq,rough⟩

def forest (n : ℕ) :=
  ((n.primeFactors.erase 2).filter fun q => q∉({11}:Finset ℕ)).filter
    fun q => q≠3 ∧ q≠5

theorem stable {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) :
    (∀ r∈forest n, Nat.Prime r ∧ r≠2 ∧ r≠3 ∧ r≠5 ∧ r≠11 ∧
      r%3=1 ∧ (r%5=1 ∨ r%5=2 ∨ r%5=3)) ∧
    (∀ r∈forest n, ∀ q : ℕ, q.Prime → q≠2 → q≠11 → q∣r+1 → q∈forest n) := by
  obtain ⟨_,no5,three,closed,_,no3⟩ := support hn hu ha
  constructor
  · intro r hr
    obtain ⟨mem,r3,r5⟩ := mem_filter.mp hr
    obtain ⟨pm,ne⟩ := mem_filter.mp mem
    obtain ⟨r2,pm⟩ := mem_erase.mp pm
    have pr := Nat.prime_of_mem_primeFactors pm
    have hit : ¬5∣r := fun h => r5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five pr).mp h).symm
    exact ⟨pr,r2,r3,r5,by simpa using ne,three r mem r3 r5,by have := no5 r mem;omega⟩
  · intro r hr q pq q2 q11 hd
    obtain ⟨mem,_,r5⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨closed q pq q2 q11 r mem hd,?_,?_⟩
    · rintro rfl
      exact no3 r mem r5 hd
    · rintro rfl
      exact no5 r mem hd

theorem at_root {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=11)
    (ha : padicValNat 2 n % 4 = 2)
    (hp : p.Prime) (p5 : p≠5) (dv : p∣2^padicValNat 2 n+1) :
    p∈forest n ∧ p%4=1 ∧ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠11 ∧ q∣p+1 := by
  have mem := (support hn hu ha).1 p hp dv
  have p2 := (mem_erase.mp (mem_filter.mp mem).1).1
  have four : p%4=1 := by
    let _ : Fact (Nat.Prime p) := ⟨hp⟩
    rw [show padicValNat 2 n=padicValNat 2 n/2*2 by omega,pow_mul] at dv
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at z
    have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left z)
    have oddP := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
    omega
  exact ⟨mem_filter.mpr ⟨mem,by omega,p5⟩,four,
    RootLeaves.exists_ordinary_child (b:=2) hp p2 ha (by decide) (.inl dv)⟩

theorem side_roots {n m d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=11)
    (ha : padicValNat 2 n % 4 = 2) (hm : Odd m) (eq : 4^m=2^padicValNat 2 n)
    (s : Bool) (big : 1<d) :
    primes m s d ⊆ forest n ∧
    (∀ p∈primes m s d, p%4=1 ∧ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠11 ∧ q∣p+1) := by
  have own (p : ℕ) (h : p∈primes m s d) :
      p∈forest n ∧ p%4=1 ∧ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠11 ∧ q∣p+1 := by
    obtain ⟨pm,order⟩ := mem_filter.mp h
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have p5 : p≠5 := by
      rintro rfl
      have per : period 5 ∣ 1 := (order_character (by decide : Odd 1)).mpr (by decide)
      rw [order] at per
      exact big.not_ge (Nat.le_of_dvd (by decide) per)
    refine at_root hn hu ha pr p5 ?_
    rw [←eq]
    exact dv.trans (side_dvd s hm)
  exact ⟨fun {p} h => (own p h).1,fun p h => (own p h).2⟩

end ResidueCost

/- Convert nonempty primitive sides to a single cost on the physical shift. -/
namespace ResidueCost
open BinaryPrimitive Finset

noncomputable def score (m d : ℕ) :=
  mu (delta (atom m true d)) (atom m true d%5) +
    mu (delta (atom m false d)) (atom m false d%5)

private theorem restore_product {m : ℕ} (hm : Odd m) (sq : Squarefree (4^m+1)) :
    4^m+1 = 5*∏ d∈m.divisors.erase 1, atom m true d * atom m false d := by
  have t := restore hm sq true 1 (one_dvd m)
  have f := restore hm sq false 1 (one_dvd m)
  simp only [Nat.divisors_one,prod_singleton] at t f
  have mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m,by
    have odd := Nat.odd_iff.mp hm
    omega⟩
  have eq := mul_prod_erase m.divisors (fun d => atom m true d * atom m false d) mem
  rw [t,f,pair (by decide : Odd 1),prod_mul_distrib (s:=m.divisors),
    restore hm sq true _ (dvd_refl _),restore hm sq false _ (dvd_refl _),pair hm] at eq
  exact eq.symm

variable (F : ℕ →* ℕ) (f2 : F 2=2) (f11 : F 11=11)
  (step : ∀ p : ℕ, p.Prime → p≠2 → p≠11 → F p=F (p+1))
include f2 f11 step

private theorem prod_cost (m : ℕ) (D : Finset ℕ) :
    cost F (∏ d∈D, atom m true d * atom m false d) =
      ∑ d∈D, (cost F (atom m true d) + cost F (atom m false d)) := by
  induction D using Finset.induction_on with
  | empty => simp [cost]
  | @insert d D h ih =>
    have pos (i : ℕ) := Nat.mul_pos (atom_pos m true i) (atom_pos m false i)
    rw [prod_insert h,sum_insert h,cost_mul F f2 f11 step (pos d)
      (prod_pos (fun i _ => pos i)),ih,
      cost_mul F f2 f11 step (atom_pos m true d) (atom_pos m false d)]

theorem aggregate {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=11)
    (ha : padicValNat 2 n % 4 = 2) (hm : Odd m) (eq : 4^m=2^padicValNat 2 n)
    (sq : Squarefree (4^m+1)) (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p) :
    3 + ∑ d∈m.divisors.erase 1, score m d ≤ cost F (2^padicValNat 2 n+1) := by
  obtain ⟨valid,closed⟩ := stable hn hu ha
  have pay (s : Bool) (d : ℕ) (hd : d∣m) (big : 1<d) :
      mu (delta (atom m s d)) (atom m s d%5) ≤ cost F (atom m s d) := by
    have ne := card_pos.mp (exists_slice hm sq s hd big rough)
    obtain ⟨sub,roots⟩ := side_roots hn hu ha hm eq s big
    exact table F f2 f11 step valid closed ne sub roots
  have five : cost F 5=3 := by
    have h3 : F 3 = 4 := by
      rw [step 3 (by decide) (by decide) (by decide),show 3+1=2*2 by rfl,map_mul,f2]
    unfold cost
    rw [step 5 (by decide) (by decide) (by decide),show 5+1=2*3 by rfl,map_mul,f2,h3]
    rw [show 2*4=(2:ℕ)^3 by decide,Nat.factorization_pow_self Nat.prime_two]
  rw [←eq,restore_product hm sq,cost_mul F f2 f11 step (by decide : 0<5)
    (prod_pos (fun d _ => Nat.mul_pos (atom_pos m true d) (atom_pos m false d))),five,
    prod_cost F f2 f11 step]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro d h
  obtain ⟨ne,mem⟩ := mem_erase.mp h
  have hd := Nat.dvd_of_mem_divisors mem
  have big : 1<d := by have := Nat.pos_of_mem_divisors mem; omega
  exact Nat.add_le_add (pay true d hd big) (pay false d hd big)

end ResidueCost

/- Closed residue costs for every primitive layer. -/
namespace ResidueCost
open BinaryPrimitive Finset
open scoped Classical

noncomputable def tariff (d : ℕ) : ℕ :=
  if d.primeFactors.card=1 then
    let p:=d.minFac
    let x:=d/p%4
    mu true (d%4*x^3%5) + mu (if Squarefree d then false else true) (p*x*(d%4)^3%5)
  else if twice d then (if Squarefree d then 18 else 16)
  else if Squarefree d then 7 else 4

private theorem base (u v : ℕ) : 4 ≤ mu true u + mu true v := by
  simp only [mu,↓reduceIte]
  split_ifs <;> omega

private theorem multiple (u v : ℕ) (h : u*v%5=1) :
    7 ≤ mu true (u%5) + mu false (v%5) := by
  have absent : ¬ (u%5=1 ∧ v%5=3) := by
    rintro ⟨a,b⟩
    rw [Nat.mul_mod,a,b] at h
    contradiction
  simp only [mu,↓reduceIte,Bool.false_eq_true]
  split_ifs <;> omega

theorem evaluate {m d : ℕ}
    (hm : Odd m) (sq : Squarefree (4^m+1))
    (rough : ∀ p : ℕ, Nat.Prime p → p∣m → 7≤p)
    (hd : d∣m) (big : 1<d)
    (sign : atom m true d%8=1 ∧ atom m false d%8=(if Squarefree d then 5 else 1))
    (relation : 1<d.primeFactors.card → atom m true d * atom m false d % 5 = 1) :
    tariff d ≤ score m d := by
  have lp : delta (atom m true d)=true := by simp [delta,sign.1]
  have rp : delta (atom m false d)=(if Squarefree d then false else true) := by
    by_cases b : Squarefree d <;> simp [delta,sign.2,b]
  rw [tariff,score,lp,rp]
  by_cases one : d.primeFactors.card=1
  · obtain ⟨l,r⟩ := primary hm sq rough hd big one
    rw [if_pos one,l,r]
  rw [if_neg one]
  by_cases special : twice d
  · obtain ⟨l,r⟩ := doubleBonus m (atom m true) (atom m false) hm
      (restore hm sq true) (restore hm sq false) d hd special
    have fl : atom m true d%5=4 := by omega
    have fr : atom m false d%5=4 := by omega
    rw [if_pos special,fl,fr]
    by_cases b : Squarefree d <;> simp [b,mu]
  rw [if_neg special]
  by_cases b : Squarefree d
  · rw [if_pos b,if_pos b]
    have pos : 0<d.primeFactors.card := by
      rw [card_pos,nonempty_iff_ne_empty,ne_eq,Nat.primeFactors_eq_empty]
      omega
    exact multiple _ _ (relation (by omega))
  rw [if_neg b,if_neg b]
  exact base _ _

end ResidueCost

open Finset BinaryPrimitive ResidueCost

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu a ha ht h13 F f2 f11 step m D J M C Y U L B
  obtain ⟨hm,eq,sq,rough⟩ := inputs hn hu ha ht h13
  refine ⟨?_,aggregate F f2 f11 step hn hu ha hm eq sq rough⟩
  intro d dm
  obtain ⟨ne,mem⟩ := mem_erase.mp dm
  have hd := Nat.dvd_of_mem_divisors mem
  have big : 1<d := by have := Nat.pos_of_mem_divisors mem;omega
  exact evaluate hm sq rough hd big (signs hm sq rough hd big) (mixed hm sq rough hd big)
