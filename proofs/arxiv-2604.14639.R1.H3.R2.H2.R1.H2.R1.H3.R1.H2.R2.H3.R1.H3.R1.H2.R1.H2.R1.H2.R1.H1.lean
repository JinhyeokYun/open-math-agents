import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A large product of primes forced by one tie

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), unit weight.
Set M=3k+1, B=C(M,k+1), X equal to the prefix ending at k, and Y
equal to the difference of the two complete power sums at k+1 and k.
A tie implies B^l divides X Y with 0 < Y ≤ 2^((k+1)l).

Kummer's carries below k+2 can only occur at powers up to floor(M/4).
The remaining valuation at each prime is at most one after allowing
an extra factor two. Thus B divides 2 lcm(1,...,floor(M/4)) times
a squarefree product from the high carries.

Retain the primes in this product at which X is divisible by
p^(floor(l/20)+1). Every rejected prime consumes at least l-floor(l/20)
powers of p in Y. The elementary estimates below show that the product
retained is at least 2^(k/19), and still at least 2^(k/38) when k ≥ 18000
and the primes at most k+1 are discarded.

The elementary Lucas block identity from the preceding reduction is
included here. At each retained prime the column weights vanish outside
the remainder interval. All lower cutoffs beyond this remainder satisfy
the same prime power divisibility. Pairwise coprimality gives a single
product dividing each prefix.
-/

open Finset

namespace RowBlocks
variable {p j : ℕ} [Fact (Nat.Prime p)]

def col (p j n i : ℕ) := (n.choose i : ZMod p)^j

lemma lucas (p : ℕ) [Fact p.Prime] (j n i : ℕ) : col p j n i =
    col p j (n/p) (i/p) * col p j (n%p) (i%p) := by
  have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=i) (p:=p)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] at he
  unfold col
  rw [he, mul_pow, mul_comm]

lemma split (p : ℕ) [Fact p.Prime] {d t v : ℕ}
    (ht : t < p^d) (hv : v < p^d) (j a b : ℕ) :
    col p j (a*p^d+t) (b*p^d+v) = col p j a b * col p j t v := by
  have hp := (Fact.out : p.Prime).pos
  induction d generalizing t v with
  | zero =>
    rw [pow_zero] at ht hv
    simp [show t=0 by omega,show v=0 by omega,col]
  | succ d ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc,add_comm _ t,add_comm _ v,
      lucas p j,Nat.add_mul_div_right _ _ hp,Nat.add_mul_div_right _ _ hp,
      Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
      add_comm (t/p),add_comm (v/p)]
    rw [pow_succ] at ht hv
    rw [ih ((Nat.div_lt_iff_lt_mul hp).mpr ht) ((Nat.div_lt_iff_lt_mul hp).mpr hv),
      mul_assoc,←lucas]

end RowBlocks

/-! ## An elementary bound for the least common multiple -/

namespace Crowd

lemma cover_step {n m : ℕ} (hn : 1 ≤ n) (h₀ : m ≤ n) (h₁ : n ≤ 2*m) :
    Nat.lcmUpto n ∣ Nat.lcmUpto m * n.choose m := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero m) (Nat.choose_ne_zero h₀))]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero m) (Nat.choose_ne_zero h₀),
    Finsupp.coe_add,Pi.add_apply,Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp]
  by_cases he : p.log n ≤ p.log m
  · omega
  have h₂ : m < p^(p.log n) := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mp (by omega)
  have h₃ : p^(p.log n) ≤ n := Nat.pow_log_le_self p (by omega)
  have h₄ : 1 ≤ (n.choose m).factorization p := by
    rw [Nat.factorization_choose hp h₀ (lt_add_one (p.log n))]
    apply Finset.card_pos.mpr
    refine ⟨p.log n,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt h₂,Nat.mod_eq_of_lt (show n-m < p^(p.log n) by omega)]
    omega
  have h₅ : n < p^(p.log m+1+1) := by
    rw [pow_succ]
    have hu := Nat.lt_pow_succ_log_self hp.one_lt m
    exact (h₁.trans (Nat.mul_le_mul_right m hp.two_le)).trans_lt
      (by rw [Nat.mul_comm];exact Nat.mul_lt_mul_of_pos_right hu hp.pos)
  have h₆ := Nat.log_lt_of_lt_pow (show n ≠ 0 by omega) h₅
  omega

lemma lcm_cap (n : ℕ) : Nat.lcmUpto n ≤ 2^(2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [Nat.lcmUpto]
    by_cases h : n=0
    · subst n; norm_num [Nat.lcmUpto]
    let m := (n+2)/2
    have hm : m < n+1 := by unfold m;omega
    have hm' : n+1 ≤ 2*m := by unfold m;omega
    have hw : n+2*m ≤ 2*(n+1) := by unfold m;omega
    have he := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos m)
        (Nat.choose_pos hm.le)) (cover_step (by omega) hm.le hm')
    apply he.trans
    apply (Nat.mul_le_mul (ih m hm) (Nat.choose_succ_le_two_pow n m)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Crowd

/-! ## The boundary coefficient and the threshold -/

namespace Crowd

def B (k : ℕ) := (3*k+1).choose (k+1)

lemma jump (k : ℕ) :
    2*(k+2)*(2*k+1)*B (k+1)=3*(3*k+2)*(3*k+4)*B k := by
  have h₀ := Nat.add_one_mul_choose_eq (3*k+1) (k+1)
  have h₁ := Nat.choose_mul_succ_eq (3*k+2) (k+2)
  have h₂ := Nat.choose_mul_succ_eq (3*k+3) (k+2)
  rw [show 3*k+2+1-(k+2)=2*k+1 by omega] at h₁
  rw [show 3*k+3+1-(k+2)=2*(k+1) by omega] at h₂
  unfold B
  rw [show 3*(k+1)+1=3*k+4 by omega]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
  calc
    _ = ((3*k+4).choose (k+2) * (2*(k+1))) * (2*k+1)*(k+2) := by ring
    _ = ((3*k+3).choose (k+2) * (2*k+1)) * (3*k+4)*(k+2) := by rw [←h₂];ring
    _ = ((3*k+2).choose (k+2) * (k+2)) * (3*k+3)*(3*k+4) := by rw [←h₁];ring
    _ = _ := by rw [←h₀];ring

lemma B_square (k : ℕ) : 729^k ≤ 16^k*(k+1)*(B k)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let a := 2*(k+2)*(2*k+1)
    let c := 3*(3*k+2)*(3*k+4)
    have hc : 729*(k+1)*a^2 ≤ 16*(k+2)*c^2 := by
      unfold a c
      exact Nat.le.intro (k:=36*(k+2)*(171*k^2+261*k+94)) (by ring)
    have he : a*B (k+1)=c*B k := jump k
    have ha : 0 < a^2 := by unfold a;positivity
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [pow_succ 729,pow_succ 16]
    calc
      _ ≤ a^2*(16^k*(k+1)*(B k)^2*729) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = (16^k*(B k)^2)*(729*(k+1)*a^2) := by ring
      _ ≤ (16^k*(B k)^2)*(16*(k+2)*c^2) := Nat.mul_le_mul_left _ hc
      _ = 16^k*16*(k+2)*(c*B k)^2 := by ring
      _ = _ := by rw [←he]; ring

lemma spread_aux {k : ℕ} (hk : 41 ≤ k) : 2^97*(k+1)^19 ≤ 2^(5*k) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hh : (k+2)^19 ≤ (k+1)^19*2^5 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 7^19 by decide)
      rw [←mul_pow]
      calc
        _ ≤ (8*(k+1))^19 := Nat.pow_le_pow_left (by omega) _
        _ = 8^19*(k+1)^19 := mul_pow _ _ _
        _ ≤ (7^19*2^5)*(k+1)^19 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    rw [Nat.mul_succ,pow_add]
    exact (Nat.mul_le_mul_left _ hh).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ih)

end Crowd

/-! ## Converting the estimates to an exponential product -/

namespace Crowd

lemma convert19 {b a l k : ℕ} (hl : 1 ≤ l)
    (h : b^(l-l/20) ≤ a^(l-l/20)*(2^(k+1))^l) :
    b^19 ≤ a^19*2^(20*(k+1)) := by
  let e := l-l/20
  have he : 0 < e := by unfold e;omega
  apply (Nat.pow_le_pow_iff_left he.ne').mp
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 19 e,pow_mul,pow_mul]
  apply (Nat.pow_le_pow_left h 19).trans
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  rw [←pow_mul,←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hle : l*19 ≤ 20*e := by unfold e;omega
  calc
    _ = (k+1)*(l*19) := by ring
    _ ≤ (k+1)*(20*e) := Nat.mul_le_mul_left _ hle
    _ = _ := by ring

lemma spread {z a k : ℕ} (hk : 41 ≤ k)
    (ha : a^2 ≤ 2^(3*k+3)*z^2) (hb : (B k)^19 ≤ a^19*2^(20*(k+1))) :
    2^k ≤ z^19 := by
  have hu : (B k ^ 2)^19 ≤ 2^(97*(k+1))*(z^19)^2 := by
    calc
      _ = ((B k)^19)^2 := by rw [←pow_mul,←pow_mul]
      _ ≤ (a^19*2^(20*(k+1)))^2 := Nat.pow_le_pow_left hb _
      _ = (a^2)^19*2^(40*(k+1)) := by
        rw [mul_pow,←pow_mul,←pow_mul,←pow_mul];ring
      _ ≤ (2^(3*k+3)*z^2)^19*2^(40*(k+1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
      _ = _ := by
        rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_right_comm,←pow_add];ring
  have hv : 2^(180*k) ≤ 2^(173*k+97)*(k+1)^19*(z^19)^2 := by
    calc
      _ = (2^180)^k := pow_mul _ _ _
      _ ≤ (729^19)^k := Nat.pow_le_pow_left (by decide) _
      _ = (729^k)^19 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 19 k]
      _ ≤ (16^k*(k+1)*(B k)^2)^19 := Nat.pow_le_pow_left (B_square k) _
      _ = 2^(76*k)*(k+1)^19*(B k ^2)^19 := by
        rw [mul_pow,mul_pow,←pow_mul,show 16=2^4 by decide,←pow_mul];ring
      _ ≤ 2^(76*k)*(k+1)^19*(2^(97*(k+1))*(z^19)^2) := Nat.mul_le_mul_left _ hu
      _ = _ := by rw [←mul_assoc,mul_right_comm (2^(76*k)),←pow_add];ring
  have hw : 2^(173*k+97)*(k+1)^19 ≤ 2^(178*k) := by
    rw [pow_add,mul_assoc,show 178*k=173*k+5*k by ring,pow_add]
    exact Nat.mul_le_mul_left _ (spread_aux hk)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(178*k) by positivity)
  rw [←pow_mul,←pow_add,show 178*k+k*2=180*k by ring]
  exact hv.trans (Nat.mul_le_mul_right _ hw)

end Crowd

/-! ## The high carries in Kummer's formula -/

namespace Crowd

def bottom (k : ℕ) := 2*Nat.lcmUpto ((3*k+1)/4)

lemma carry_high {k q : ℕ} (hq : 3*k+1 < 4*q)
    (hc : q ≤ (k+1)%q+(2*k)%q) :
    k+1 < q ∧ (3*k+1)%q ≤ k := by
  have h₀ : 0 < q := by omega
  have hm := Nat.mod_lt (2*k) h₀
  have hk : k+1 < q := by
    by_contra hx
    by_cases he : q=k+1
    · rw [←he,Nat.mod_self] at hc
      omega
    rw [Nat.mod_eq_sub_mod (show q ≤ k+1 by omega),
      Nat.mod_eq_sub_mod (show q ≤ 2*k by omega),
      Nat.mod_eq_sub_mod (show q ≤ 2*k-q by omega)] at hc
    have ha := Nat.mod_le (k+1-q) q
    have hb := Nat.mod_le (2*k-q-q) q
    omega
  refine ⟨hk,?_⟩
  rw [show 3*k+1=k+1+2*k by omega,Nat.add_mod,Nat.mod_eq_of_lt hk]
  rw [Nat.mod_eq_of_lt hk] at hc
  rw [Nat.mod_eq_sub_mod hc]
  exact (Nat.mod_le _ _).trans (by omega)

lemma bottom_pos (k : ℕ) : 0 < bottom k := Nat.mul_pos (by decide) (Nat.lcmUpto_pos _)

lemma large_power {p k : ℕ} (hp : p.Prime)
    (hb : (bottom k).factorization p < (B k).factorization p) :
    ∃ d : ℕ, k+1 < p^d ∧ p^d ≤ 3*k+1 ∧ (3*k+1)%p^d ≤ k := by
  have ht : p.log ((3*k+1)/4) ≤ (bottom k).factorization p := by
    unfold bottom
    rw [Nat.factorization_mul (by decide) (Nat.lcmUpto_ne_zero _),
      Finsupp.coe_add,Pi.add_apply,Nat.factorization_lcmUpto _ hp]
    omega
  by_contra h
  apply Nat.not_lt_of_ge (le_trans _ ht) hb
  unfold B
  rw [Nat.factorization_choose hp (show k+1 ≤ 3*k+1 by omega) (lt_add_one _)]
  have he : (Ico 1 (p.log ((3*k+1)/4)+1)).card=p.log ((3*k+1)/4) := by simp
  conv_rhs => rw [← he]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi',hc⟩ := mem_filter.mp hi
  have hi := mem_Ico.mp hi'
  refine mem_Ico.mpr ⟨hi.1,?_⟩
  rw [show 3*k+1-(k+1)=2*k by omega] at hc
  by_contra hh
  have ha : (3*k+1)/4 < p^i := lt_of_not_ge fun hw =>
    hh (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hw))
  have hq := carry_high (show 3*k+1 < 4*p^i by omega) hc
  exact h ⟨i,hq.1,Nat.pow_le_of_le_log (by omega) (Nat.le_of_lt_succ hi.2),hq.2⟩

lemma top_cap {p k : ℕ} (hp : p.Prime) :
    (B k).factorization p ≤ (bottom k).factorization p + 1 := by
  unfold B bottom
  rw [Nat.factorization_mul (by decide) (Nat.lcmUpto_ne_zero _),
    Finsupp.coe_add,Pi.add_apply,Nat.factorization_lcmUpto _ hp]
  rcases hp.eq_two_or_odd with rfl|ho
  · rw [hp.factorization_self]
    apply Nat.factorization_choose_le_log.trans
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((3*k+1)/4)
    have hu : 3*k+1 < 2^((2:ℕ).log ((3*k+1)/4)+1+1+1) := by
      rw [pow_succ,pow_succ]
      omega
    have hh := Nat.log_lt_of_lt_pow (by omega : 3*k+1 ≠ 0) hu
    omega
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.factorization_choose hp (show k+1 ≤ 3*k+1 by omega) (lt_add_one _)]
  have he : (Ico 1 (p.log ((3*k+1)/4)+1)).card=p.log ((3*k+1)/4) := by simp
  refine le_trans (b:= (insert (p.log (3*k+1)) (Ico 1 (p.log ((3*k+1)/4)+1))).card)
    (Finset.card_le_card ?_) ((Finset.card_insert_le _ _).trans (by omega))
  intro i hi
  obtain ⟨hi',hc⟩ := mem_filter.mp hi
  have hi := mem_Ico.mp hi'
  by_cases hm : p^i ≤ (3*k+1)/4
  · exact mem_insert_of_mem (mem_Ico.mpr ⟨hi.1,Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le hp.one_lt hm)⟩)
  rw [show 3*k+1-(k+1)=2*k by omega] at hc
  have hq := carry_high (show 3*k+1 < 4*p^i by omega) hc
  have hx' : 3*k+1 < p^(i+1) := by
    rw [pow_succ]
    exact lt_of_lt_of_le (show 3*k+1 < p^i*3 by omega) (Nat.mul_le_mul_left _ hp₃)
  have hz := Nat.log_lt_of_lt_pow (by omega : 3*k+1 ≠ 0) hx'
  exact mem_insert.mpr (Or.inl (by omega))

end Crowd

/-! ## How much of the product can the complete sums absorb? -/

namespace Crowd

def marked (k l x : ℕ) := (B k).primeFactors.filter fun p =>
  (bottom k).factorization p < (B k).factorization p ∧ p^(l/20+1) ∣ x

lemma marked_prime {k l x p : ℕ} (hp : p ∈ marked k l x) : p.Prime :=
  (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1

lemma marked_pos (k l x : ℕ) : 0 < ∏ p ∈ marked k l x, p :=
  Finset.prod_pos fun _ hp => (marked_prime hp).pos

lemma base_pos (k : ℕ) : 0 < B k := Nat.choose_pos (by omega)

lemma demand {k l x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : B k ^ l ∣ x*y) :
    B k ^ (l-l/20) ∣ (bottom k * ∏ p ∈ marked k l x, p)^(l-l/20)*y := by
  let z := ∏ p ∈ marked k l x, p
  have hz : 0 < z := marked_pos k l x
  have ha : 0 < bottom k*z := Nat.mul_pos (bottom_pos k) hz
  have hb := base_pos k
  have ht := bottom_pos k
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hb.ne')
    (Nat.mul_ne_zero (pow_ne_zero _ ha.ne') hy.ne')]
  intro p hp
  rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') hy.ne',Nat.factorization_pow,Nat.factorization_pow,
    Nat.factorization_mul ht.ne' hz.ne']
  simp only [Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hu : (B k).factorization p ≤ (bottom k).factorization p + z.factorization p
  · exact le_trans (Nat.mul_le_mul_left _ hu) (Nat.le_add_right _ _)
  have ht' := top_cap (k:=k) hp
  have hz' : z.factorization p = 0 := by omega
  have hpow : x.factorization p < l/20+1 := by
    by_contra! hh
    have hm : p ∈ marked k l x := by
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,(hp.dvd_iff_one_le_factorization hb.ne').mpr (by omega),hb.ne'⟩,
        by omega,(hp.pow_dvd_iff_le_factorization hx.ne').mpr hh⟩
    have hpz : p ∣ z := dvd_prod_of_mem (fun p : ℕ => p) hm
    have hh' := (hp.dvd_iff_one_le_factorization hz.ne').mp hpz
    omega
  have hp' : p ∣ B k := (hp.dvd_iff_one_le_factorization hb.ne').mpr (by omega)
  have hxy := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hx hy).ne').mp
      ((pow_dvd_pow_of_dvd hp' l).trans h)
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.coe_add,Pi.add_apply] at hxy
  calc
    _ ≤ (l-l/20)*((bottom k).factorization p + 1) := Nat.mul_le_mul_left _ ht'
    _ = (l-l/20)*(bottom k).factorization p + (l-l/20) := by ring
    _ ≤ _ := by change _ ≤ (l-l/20)*((bottom k).factorization p + z.factorization p) + _
                rw [hz',Nat.add_zero]; omega

lemma marked_spread {k l x y : ℕ} (hk : 41 ≤ k) (hl : 1 ≤ l)
    (hx : 0 < x) (hy : 0 < y) (h : B k ^ l ∣ x*y)
    (h₀ : y ≤ (2^(k+1))^l) : 2^k ≤ (∏ p ∈ marked k l x, p)^19 := by
  have ha := Nat.mul_pos (bottom_pos k) (marked_pos k l x)
  have hd := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos ha) hy) (demand hx hy h)
  refine spread hk ?_ (convert19 hl (hd.trans (Nat.mul_le_mul_left _ h₀)))
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  unfold bottom
  have hh := Nat.mul_le_mul_left 2 (lcm_cap ((3*k+1)/4))
  apply (Nat.pow_le_pow_left hh 2).trans
  rw [←pow_succ',←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Crowd

/-! ## Removing the small primes -/

namespace Crowd

lemma small_le {k p d : ℕ} (hk : 18000 ≤ k) (hp : p.Prime)
    (hl : k+1 < p^d) (hu : p^d ≤ 3*k+1) (h : p ≤ k+1) : p ≤ k/76 := by
  have hd : 2 ≤ d := by
    by_contra! he
    have ht := Nat.pow_le_pow_right hp.pos (show d ≤ 1 by omega)
    rw [pow_one] at ht
    omega
  have hsq := (Nat.pow_le_pow_right hp.pos hd).trans hu
  by_contra! hh
  have h₀ := Nat.pow_le_pow_left (show k ≤ 76*p by omega) 2
  nlinarith [Nat.mul_le_mul_left k hk]

lemma small_prod {k l x : ℕ} (hk : 18000 ≤ k) :
    (∏ p ∈ marked k l x with ¬ k+1 < p, p) ^ 38 ≤ 2^k := by
  have hs : (marked k l x).filter (fun p => ¬ k+1 < p) ⊆ Nat.primesLE (k/76) := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have hu := marked_prime hp
    obtain ⟨d,hl,he,_⟩ := large_power hu (mem_filter.mp hp).2.1
    have hw := small_le hk hu hl he (by omega)
    simp [Nat.mem_primesLE,hu,hw]
  have hd : (∏ p ∈ marked k l x with ¬ k+1 < p, p) ∣ primorial (k/76) :=
    prod_dvd_prod_of_subset _ _ _ hs
  have ht := Nat.le_of_dvd (Nat.lcmUpto_pos _) (hd.trans (Nat.primorial_dvd_lcmUpto _))
  apply (Nat.pow_le_pow_left (ht.trans (lcm_cap _)) 38).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma long_product {k l x : ℕ} (hk : 18000 ≤ k)
    (hw : 2^k ≤ (∏ p ∈ marked k l x, p)^19) :
    2^k ≤ (∏ p ∈ marked k l x with k+1 < p, p)^38 := by
  have hh := Nat.pow_le_pow_left hw 2
  rw [←pow_mul _ 19 2,show 19*2=38 by decide,
    ←prod_filter_mul_prod_filter_not (s:=marked k l x) (p:=fun p => k+1 < p),
    mul_pow,pow_two] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  exact hh.trans (Nat.mul_le_mul_left _ (small_prod hk))

end Crowd

/-! ## The exact prefix and its reduction modulo a high prime power -/

namespace Crowd

def PS (n b l : ℕ) := ∑ i ∈ range (b+1), n.choose i ^ l

lemma PS_pos (n b l : ℕ) : 0 < PS n b l := by
  have hx := single_le_sum (f:=fun i => n.choose i ^ l) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show 0 < b+1 by omega))
  change 1 ≤ PS n b l
  simpa [PS] using hx

lemma PS_upper (n : ℕ) {l : ℕ} (hl : 1 ≤ l) : PS n n l ≤ (2^n)^l := by
  obtain ⟨r,rfl⟩ : ∃ r,l=r+1 := ⟨l-1,by omega⟩
  calc
    _ ≤ ∑ i ∈ range (n+1), (2^n)^r * n.choose i := by
      refine sum_le_sum fun i _ => ?_
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_two_pow n i) _)
    _ = _ := by rw [←mul_sum,Nat.sum_range_choose,pow_succ]

lemma eq_gap {k l : ℕ} (ht : PS (3*k+1) k l * PS (k+1) (k+1) l =
      PS (3*k+1) (k+1) l * PS k k l) :
    0 < PS (k+1) (k+1) l - PS k k l ∧
    B k ^ l ∣ PS (3*k+1) k l * (PS (k+1) (k+1) l - PS k k l) := by
  have h : PS (3*k+1) (k+1) l = PS (3*k+1) k l + B k ^ l :=
    sum_range_succ _ (k+1)
  rw [h,add_mul] at ht
  have hb : 0 < B k := Nat.choose_pos (by omega)
  have hp := Nat.mul_pos (Nat.pow_pos (n:=l) hb) (PS_pos k k l)
  refine ⟨?_,?_⟩
  · apply Nat.sub_pos_of_lt
    exact Nat.lt_of_mul_lt_mul_left (show PS (3*k+1) k l * PS k k l < PS (3*k+1) k l * PS (k+1) (k+1) l by rw [ht];omega)
  · rw [Nat.mul_sub,ht,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _

lemma project {k m t p d l : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    (ht : t ≤ k) (hk : k < p^d) (hm : m%p^d=t)
    (hx : p^(l/20+1) ∣ PS m k l) :
    p^(l/20+1) ∣ PS m t l ∧ p ∣ PS t t l := by
  let : Fact p.Prime := ⟨hp⟩
  have he : m=m/p^d*p^d+t := by rw [Nat.mul_comm,←hm,Nat.div_add_mod]
  have ha (i : ℕ) (hi : i ≤ k) :
      (m.choose i:ZMod p) = (t.choose i:ZMod p) := by
    have hb := RowBlocks.split p (d:=d) (ht.trans_lt hk) (hi.trans_lt hk) 1 (m/p^d) 0
    rw [←he] at hb
    simpa only [RowBlocks.col,zero_mul,zero_add,pow_one,Nat.choose_zero_right,
      Nat.cast_one,one_mul] using hb
  have hq : p^(l/20+1) ∣ PS m t l := by
    have hs : PS m k l = PS m t l +
        ∑ u ∈ range (k-t), m.choose (t+1+u)^l := by
      unfold PS
      rw [←sum_range_add,show t+1+(k-t)=k+1 by omega]
    rw [hs] at hx
    have hd : p^(l/20+1) ∣ ∑ u ∈ range (k-t), m.choose (t+1+u)^l := by
      refine dvd_sum fun u hu => ?_
      have hu' := mem_range.mp hu
      have hh : p ∣ m.choose (t+1+u) := by
        rw [←ZMod.natCast_eq_zero_iff,ha _ (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
      exact (pow_dvd_pow p (show l/20+1 ≤ l by omega)).trans (pow_dvd_pow_of_dvd hh l)
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hx hd
  refine ⟨hq,?_⟩
  have hp' := (dvd_pow_self p (show l/20+1 ≠ 0 by omega)).trans hq
  rw [←ZMod.natCast_eq_zero_iff] at hp' ⊢
  unfold PS at hp' ⊢
  simp only [Nat.cast_sum,Nat.cast_pow] at hp' ⊢
  refine Eq.trans (sum_congr rfl fun i hi => ?_) hp'
  exact congrArg (fun x : ZMod p => x^l) ((ha i (by have := mem_range.mp hi;omega)).symm)

end Crowd

/-! ## The same primes at every cutoff -/

namespace Crowd

def slot (k p : ℕ) := p^(p.log (3*k+1))
def offset (k p : ℕ) := (3*k+1) % slot k p

lemma effective {k p l x : ℕ} (hm : p ∈ marked k l x) :
    k+1 < slot k p ∧ slot k p ≤ 3*k+1 ∧ offset k p ≤ k ∧
    (k+1 < p → slot k p = p) := by
  have hp := marked_prime hm
  obtain ⟨d,hd,hq,hr⟩ := large_power hp (mem_filter.mp hm).2.1
  have he := Nat.le_log_of_pow_le hp.one_lt hq
  have ht := Nat.pow_log_le_self p (show 3*k+1 ≠ 0 by omega)
  have hw := Nat.pow_le_pow_right hp.pos he
  unfold offset slot
  refine ⟨hd.trans_le hw,ht,?_,?_⟩
  · by_cases hz : d = p.log (3*k+1)
    · rwa [hz] at hr
    have hb := Nat.pow_le_pow_right hp.pos (show d+1 ≤ p.log (3*k+1) by omega)
    rw [pow_succ] at hb
    have hh := Nat.mul_le_mul_left (p^d) hp.two_le
    rw [Nat.mod_eq_sub_mod ht]
    exact (Nat.mod_le _ _).trans (by omega)
  · intro h
    have ht' : 3*k+1 < p^2 := by nlinarith
    have h₂ := Nat.log_lt_of_lt_pow (by omega : 3*k+1 ≠ 0) ht'
    have h₁ : 0 < d := by by_contra! hh;rw [show d=0 by omega,pow_zero] at hd;omega
    rw [show p.log (3*k+1)=1 by omega,pow_one]

lemma simultaneous {F : Finset ℕ} {x e : ℕ}
    (h : ∀ p ∈ F, Nat.Prime p ∧ p^e ∣ x) : (∏ p ∈ F,p)^e ∣ x := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    have hu := h p (mem_insert_self p F)
    have hs : ∀ q ∈ F, Nat.Prime q ∧ q^e ∣ x := fun q hq => h q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ F,q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hu.1 (hs q hq).1).mpr (by intro he;apply hp;rwa [he])
    rw [prod_insert hp,mul_pow]
    exact ((hc.pow_left e).pow_right e).mul_dvd_of_dvd_of_dvd hu.2 (ih hs)

lemma extend_trunc {m t u p d l : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    (ht : t ≤ u) (hu : u < p^d) (hm : m%p^d=t)
    (hx : p^(l/20+1) ∣ PS m t l) : p^(l/20+1) ∣ PS m u l := by
  let : Fact p.Prime := ⟨hp⟩
  have he : m=m/p^d*p^d+t := by rw [Nat.mul_comm,←hm,Nat.div_add_mod]
  have hs : PS m u l = PS m t l +
      ∑ v ∈ range (u-t), m.choose (t+1+v)^l := by
    unfold PS
    rw [←sum_range_add,show t+1+(u-t)=u+1 by omega]
  rw [hs]
  apply dvd_add hx
  refine dvd_sum fun v hv => ?_
  have hv' := mem_range.mp hv
  have hh : p ∣ m.choose (t+1+v) := by
    rw [←ZMod.natCast_eq_zero_iff]
    have hb := RowBlocks.split p (d:=d) (ht.trans_lt hu) (show t+1+v < p^d by omega) 1 (m/p^d) 0
    rw [←he,Nat.zero_mul,Nat.zero_add] at hb
    simpa only [RowBlocks.col,pow_one,Nat.choose_eq_zero_of_lt (show t < t+1+v by omega),
      Nat.cast_zero,mul_zero] using hb
  exact (pow_dvd_pow p (show l/20+1 ≤ l by omega)).trans (pow_dvd_pow_of_dvd hh l)

theorem joint {k l : ℕ} (hk : 41 ≤ k) (hl : 1 ≤ l)
    (ht : PS (3*k+1) k l * PS (k+1) (k+1) l =
      PS (3*k+1) (k+1) l * PS k k l) :
    ∃ F : Finset ℕ, 2^k ≤ (∏ p ∈ F,p)^19 ∧
      (18000 ≤ k → 2^k ≤ (∏ p ∈ F with k+1 < p,p)^38) ∧
      (∀ p ∈ F, p.Prime ∧ k+1 < slot k p ∧ slot k p ≤ 3*k+1 ∧ offset k p ≤ k ∧
        (k+1 < p → slot k p=p) ∧ p ∣ PS (offset k p) (offset k p) l) ∧
      (∀ u ≤ k, (∏ p ∈ F with offset k p ≤ u,p)^(l/20+1) ∣ PS (3*k+1) u l) := by
  let x := PS (3*k+1) k l
  let F := marked k l x
  obtain ⟨hy,hd⟩ := eq_gap ht
  have hs : 2^k ≤ (∏ p ∈ F,p)^19 := marked_spread hk hl (PS_pos _ _ _) hy hd
    ((Nat.sub_le _ _).trans (PS_upper _ hl))
  have hp (p : ℕ) (hh : p ∈ F) :
      p^(l/20+1) ∣ PS (3*k+1) (offset k p) l ∧ p ∣ PS (offset k p) (offset k p) l := by
    have he := effective hh
    exact project (d:=p.log (3*k+1)) (marked_prime hh) hl he.2.2.1
      (Nat.lt_trans (Nat.lt_succ_self k) he.1) rfl (mem_filter.mp hh).2.2
  refine ⟨F,hs,fun h => long_product h hs,?_,?_⟩
  · intro p hh
    obtain ⟨hu,hv,hw,hz⟩ := effective hh
    exact ⟨marked_prime hh,hu,hv,hw,hz,(hp p hh).2⟩
  · intro u hu
    apply simultaneous
    intro p hh
    obtain ⟨hh,ht⟩ := mem_filter.mp hh
    have hb := (effective hh).1
    exact ⟨marked_prime hh,extend_trunc (d:=p.log (3*k+1)) (marked_prime hh) hl ht
      (Nat.lt_of_le_of_lt (show u ≤ k+1 by omega) hb) rfl (hp p hh).1⟩

end Crowd

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro l k
  exact Crowd.joint (k:=k) (l:=l)

