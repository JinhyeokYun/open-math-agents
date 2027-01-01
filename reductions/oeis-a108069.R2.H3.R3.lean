import OMAReductions.R_oeis_a108069_R2
import Mathlib

/-!
# A108069, four bounds for a triple of factorial products

Daniel Kane, Conjecture 3, https://cseweb.ucsd.edu/~dakane/Factorials.pdf
Problem and counting convention https://oeis.org/A108069

Extracted from our full proof in open-math-agents PR #407908. This reduction
combines @ordinarybob's R2 and our #405428, with ideas from our #405783.
The single-factor cases were solved in @AlexZander-666's batch #185820.
Credit to @wzwzwz9394 for the binary carry observation, @Dope-Trope
for the logarithmic comparison, and @NONO6202 for the cubic inequality
and finite sieving. Original sources and licenses are preserved in the
open-math-agents repository (Apache-2.0).
-/

namespace OMA.R_oeis_a108069_R2_H3_R3
open Finset

/-- The two nested equalities force a lower bound for the total
span, together with a logarithmic restriction on the first index.
No smoothness or divisibility condition is assumed here. -/
def H1 : Prop :=
  ∀ a b c u v w : ℕ, 0 < a → a < b → b < c → c ≤ u →
    u+2 ≤ v → v+2 ≤ w → w-v < b-a → v-u < c-b →
    b.descFactorial (b-a) = w.descFactorial (w-v) →
    c.descFactorial (c-b) = v.descFactorial (v-u) →
    256 ≤ c-a ∧ 4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3

/-- Prime windows push hypothetical coincidences to a large height
and force the two interval lengths to be close. -/
def H2 : Prop :=
  ∀ a c w H h : ℕ, 0 < a → H = c-a → 256 ≤ H → H ≤ 8500000 →
    0 < h → h ≤ H → c ≤ w-h → w < 2*c^(Nat.log 2 H+1) →
    4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ (H:ℝ)^3 →
    c.descFactorial H = w.descFactorial h →
    65536 < H ∧ 2520994705244 ≤ w ∧ (H ≤ 262144 → H ≤ h+30) ∧
      (262144 < H → H ≤ h+63 ∧ 40000000*H ≤ w)

/-- A packing inequality rules out collisions at the indicated
heights and length differences. No dyadic upper bound is needed. -/
def H3 : Prop :=
  ∀ a c u w : ℕ, 0 < a → 65536 < c-a → c-a ≤ 8500000 → c ≤ u →
    4 ≤ w-u → w-u+2 ≤ c-a →
    4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
    2520994705244 ≤ w → (c-a ≤ 262144 → c-a ≤ w-u+30) →
    (262144 < c-a → c-a ≤ w-u+63 ∧ 40000000*(c-a) ≤ w) →
    c.descFactorial (c-a) ≠ w.descFactorial (w-u)

/-- Above the finite windows the logarithmic and projection bounds
alone exclude equal products of separated intervals. -/
def H4 : Prop :=
  ∀ a c u w : ℕ, 0 < a → 8500000 < c-a → c ≤ u → 4 ≤ w-u → w-u+2 ≤ c-a →
    w < 2*u → w < 2*c^(Nat.log 2 (c-a)+1) →
    4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3 →
    c.descFactorial (c-a) ≠ w.descFactorial (w-u)

/-- In a block staying in one dyadic interval of width 2^(M+1), the
binomial part has no binary carry of order greater than M. -/
lemma carries_inside {lo top M : ℕ} (ord : lo ≤ top)
    (inside : lo / 2^(M+1) = top / 2^(M+1)) :
    (top.choose (top-lo)).factorization 2 ≤ M := by
  rw [Nat.factorization_choose Nat.prime_two (Nat.sub_le top lo)
    (Nat.lt_succ_self (Nat.log 2 top))]
  refine le_trans (Finset.card_le_card (t := Finset.Ico 1 (M+1)) ?_) (by simp)
  intro i hi
  obtain ⟨hi, carry⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, ?_⟩
  by_contra! high
  have same : lo / 2^i = top / 2^i := by
    have decomp : 2^i = 2^(M+1) * 2^(i-(M+1)) := by
      rw [← pow_add, Nat.add_sub_of_le high]
    rw [decomp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, inside]
  rw [show top-(top-lo)=lo by omega] at carry
  have divs := Nat.add_div (a := top-lo) (b := lo) (show 0 < 2^i by positivity)
  rw [Nat.sub_add_cancel ord, if_pos carry, same] at divs
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_left _ _))) divs

/-- Two adjacent blocks of total length shorter than a dyadic interval
cannot both meet a boundary of such intervals in their interiors or at
their right endpoint. -/
lemma one_inside {u v w L : ℕ} (uv : u ≤ v) (vw : v ≤ w)
    (small : w-u < L) :
    u / L = v / L ∨ v / L = w / L := by
  have pos : 0 < L := by omega
  have su := Nat.mod_lt u pos
  have dd := Nat.mod_add_div u L
  have endpt : w / L < u / L + 2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [add_mul, mul_comm (u/L) L]
    omega
  have a := Nat.div_le_div_right uv (c := L)
  have b := Nat.div_le_div_right vw (c := L)
  omega

/-- If an upper product contains d! as a divisor, its number of
factors cannot fall short of d by as much as twice the dyadic order. -/
lemma carry_excess {lo top d M : ℕ} (ord : lo ≤ top) (base : 2 ≤ M)
    (inside : lo / 2^(M+1) = top / 2^(M+1))
    (dv : d.factorial ∣ top.descFactorial (top-lo)) :
    d < top-lo + 2*M := by
  by_contra! large
  rw [Nat.descFactorial_eq_factorial_mul_choose] at dv
  have both := (Nat.factorial_mul_factorial_dvd_factorial_add (top-lo) (2*M)).trans
    ((Nat.factorial_dvd_factorial large).trans dv)
  have cut : (2*M).factorial ∣ top.choose (top-lo) :=
    (mul_dvd_mul_iff_left (Nat.factorial_ne_zero (top-lo))).mp both
  have k := Nat.factorization_le_factorization_of_dvd_right (a := 2) cut
    (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (Nat.sub_le _ _))
  rw [Nat.factorization_factorial_mul Nat.prime_two] at k
  have val := Nat.factorization_le_factorization_of_dvd_right (a := 2)
    (Nat.dvd_factorial (by decide : 0 < 2) base) (by decide) (Nat.factorial_ne_zero M)
  rw [Nat.prime_two.factorization_self] at val
  have upper := carries_inside ord inside
  omega

/-- The block avoiding the dyadic boundary yields a bound for the
larger indices that only needs one endpoint comparison. -/
lemma carry_height {u lo top low c d M : ℕ}
    (base : 2 ≤ M) (start : u ≤ lo) (len : lo + 2 ≤ top) (endpt : low ≤ c)
    (inside : lo / 2^(M+1) = top / 2^(M+1))
    (dv : d.factorial ∣ top.descFactorial (top-lo))
    (same : low.descFactorial d = top.descFactorial (top-lo))
    (cp : 0 < c) :
    u < c^(M+1) := by
  have lim := carry_excess (by omega : lo ≤ top) base inside dv
  have mh : d ≤ (M+1) * (top-lo) := by
    have p := Nat.mul_le_mul_left M (show 2 ≤ top-lo by omega)
    rw [add_mul, one_mul]
    omega
  have lb : (u+1)^(top-lo) ≤ (c^(M+1))^(top-lo) := by
    rw [← pow_mul]
    calc
      _ ≤ (top+1-(top-lo))^(top-lo) := Nat.pow_le_pow_left (by omega) _
      _ ≤ top.descFactorial (top-lo) := Nat.pow_sub_le_descFactorial _ _
      _ = low.descFactorial d := same.symm
      _ ≤ low^d := Nat.descFactorial_le_pow _ _
      _ ≤ c^d := Nat.pow_le_pow_left endpt _
      _ ≤ c^((M+1)*(top-lo)) := Nat.pow_le_pow_right cp mh
  by_contra! bad
  exact (not_lt_of_ge lb) (Nat.pow_lt_pow_left (show c^(M+1) < u+1 by omega)
    (show top-lo ≠ 0 by omega))

lemma telescope {x y z : ℕ} (h : x ≤ y) (k : y ≤ z) :
    y.descFactorial (y-x) * z.descFactorial (z-y) = z.descFactorial (z-x) := by
  have m := Nat.descFactorial_mul_descFactorial (n := z) (show z-y ≤ z-x by omega)
  rw [show z-(z-y)=y by omega, show z-x-(z-y)=y-x by omega] at m
  exact m

lemma cross {x y j k : ℕ} (h : x ≤ y) (g : j ≤ k)
    (equal : y.descFactorial (y-x) = k.descFactorial (k-j)) :
    x.factorial * k.factorial = y.factorial * j.factorial := by
  rw [← OMA.R_oeis_a108069_R2.block_mul g, ← OMA.R_oeis_a108069_R2.block_mul h, equal]
  ring

lemma block_last {n r : ℕ} (pos : 1 ≤ r) (size : r ≤ n) :
    n ≤ n.descFactorial r := by
  rw [← Nat.descFactorial_mul_descFactorial pos, Nat.descFactorial_one]
  exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (by omega))

lemma start_limit {a c : ℕ} (bound :
    4*((a:ℝ)+1)*Real.log ((a:ℝ)+1) ≤ ((c-a:ℕ):ℝ)^3) :
    a+1 ≤ max 1024 ((c-a)^3/24) := by
  by_cases small : a+1 ≤ 1024
  · exact le_max_of_le_left small
  have lower : (2:ℝ)^10 ≤ (a:ℝ)+1 := by
    exact_mod_cast (show 2^10 ≤ a+1 by norm_num; omega)
  have h := Real.log_le_log (by norm_num) lower
  rw [Real.log_pow] at h
  have num : 6 ≤ Real.log ((a:ℝ)+1) := by
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have t : ((a:ℝ)+1)*24 ≤ ((c-a:ℕ):ℝ)^3 := by
    linarith only [bound, mul_le_mul_of_nonneg_left num
      (show 0 ≤ (a:ℝ)+1 by positivity)]
  apply le_max_of_le_right
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
  exact_mod_cast t

lemma handle_small {b v : ℕ} (left : 7 < b) (right : b < 14)
    (old : 62+2 ≤ v) (young : v+2 ≤ 66)
    (short : 66-v < b-7) (other : v-62 < 14-b)
    (equal : b.descFactorial (b-7) = (66:ℕ).descFactorial (66-v)) : False := by
  have vv : v = 64 := by omega
  have bb : b = 10 ∨ b = 11 := by omega
  subst v
  rcases bb with rfl | rfl <;> revert equal <;> decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a108069_R2.H3 := by
  intro lower windows packing large a b c u v w ha ab bc cu uv vw ww sd se _det
    dv dv' _smooth _smooth' first second
  obtain ⟨low,cube⟩ := lower a b c u v w ha ab bc cu uv vw sd se first second
  have outer : c.descFactorial (c-a) = w.descFactorial (w-u) := by
    rw [← telescope ab.le bc.le, ← telescope (by omega : u ≤ v) (by omega),
      first, second, mul_comm]
  have gap : w-u+2 ≤ c-a := by omega
  have sh : 4 ≤ w-u := by omega
  let M := Nat.log 2 (c-a)
  have base : 2 ≤ M :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have smallH : w-u < 2^(M+1) :=
    lt_of_lt_of_le (by omega : w-u < c-a) (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have bound : u < c^(M+1) := by
    rcases one_inside (by omega : u ≤ v) (by omega : v ≤ w) smallH with early | late
    · exact carry_height base (le_refl _) uv (le_refl _) early dv' second (by omega)
    · exact carry_height base (by omega) vw bc.le late dv first (by omega)
  have top : w < 2*c^(Nat.log 2 (c-a)+1) :=
    lt_trans ww (Nat.mul_lt_mul_of_pos_left bound (by decide))
  by_cases cap : c-a ≤ 8500000
  · obtain ⟨en,wh,lag,tail⟩ :=
      windows a c w (c-a) (w-u) ha rfl low cap (by omega) (by omega)
        (by omega) top cube outer
    exact packing a c u w ha en cap cu sh gap cube wh lag tail outer
  exact large a c u w ha (lt_of_not_ge cap) cu sh gap ww top cube outer

end OMA.R_oeis_a108069_R2_H3_R3
