import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
We use the forest and dyadic size calculus from our earlier
periodic-path proof, with the modular Lucas certificates and
rotation inequality of our sparse-offset proof. Our local
Short257 calculation suggested testing all jumps of a short word.

Here the dyadic scales W,2W,...,2^129 W pay for every intermediate
cut for up to 2^130 repeats. For longer runs we extract the 257
factor from the rational fixed point or contradict the full
Mersenne obstruction. The Trail invariant stores only endpoints
already reached. Hence no primality of a future endpoint is needed.
-/
namespace Clip257
open Finset

theorem packed {α : Type*} (s : Finset α) (f : α → ℕ) (B : ℕ)
    (step : ∀ x ∈ s, f x ≤ B + ∑ y ∈ s with f y < f x, f y) :
    B + ∑ y ∈ s, f y ≤ B * 2^s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,top⟩ := s.exists_max_image f h
    have sub (x : α) (hx : x ∈ s) :
        (s.filter fun y => f y < f x) ⊆ s.erase a := by
      intro y hy
      obtain ⟨mem,lt⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun eq => (lt.trans_le (top x hx)).ne (congrArg f eq),mem⟩
    have old : B + ∑ y ∈ s.erase a, f y ≤ B * 2^(s.erase a).card := by
      apply ih _ (erase_ssubset ha)
      intro x hx
      have m := (mem_erase.mp hx).2
      have e : (s.erase a).filter (fun y => f y < f x) = s.filter (fun y => f y < f x) := by
        ext y
        exact ⟨fun q => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp q).1).2,(mem_filter.mp q).2⟩,
          fun q => mem_filter.mpr ⟨sub x m q,(mem_filter.mp q).2⟩⟩
      rw [e]
      exact step x m
    have extra := (step a ha).trans (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (sub a ha) (fun _ _ _ => Nat.zero_le _)) B)
    have ce : s.card = (s.erase a).card + 1 := by
      rw [card_erase_of_mem ha]
      have e := card_pos.mpr h
      omega
    rw [ce,pow_succ,←mul_assoc,←sum_erase_add _ _ ha]
    omega

end Clip257

namespace Pattern257
open Finset

def low (N a : ℕ) := if a < N then a else 0
def fee (N : ℕ) (s : List ℕ) := (s.map (low N)).sum

@[simp] theorem fee_append (N : ℕ) (s t : List ℕ) : fee N (s++t) = fee N s + fee N t := by
  simp [fee]

@[simp] theorem fee_cons (N a : ℕ) (s : List ℕ) :
    fee N (a :: s) = low N a + fee N s := by simp [fee]

/-- The numerator and denominator give a congruence after clearing.
    No condition on the parity of the denominator is necessary. -/
def Budget (x : ℤ) (C : ℕ) (s : List ℕ) : Prop :=
  ∀ N : ℕ, ∃ a b : ℤ, a ≡ x*b [ZMOD (2:ℤ)^N] ∧ ¬(257:ℤ) ∣ b ∧
    a.natAbs ≤ 2^(C+fee N s) ∧ b.natAbs ≤ 2^(C+fee N s)

variable {x y : ℤ} {C D m : ℕ} {s t : List ℕ}

theorem const (h : x.natAbs ≤ 2^C) : Budget x C [] := by
  intro N
  exact ⟨x,1,by simp,by decide,by simpa [fee] using h,by simp; exact one_le_pow₀ (by decide)⟩

theorem safe {b d : ℤ} (hb : ¬(257:ℤ) ∣ b) (hd : ¬(257:ℤ) ∣ d) :
    ¬ (257:ℤ) ∣ b*d := by
  intro e
  have pr : Prime (257:ℤ) := by norm_num
  exact (pr.dvd_or_dvd e).elim hb hd

theorem Budget.mul (f : Budget x C s) (g : Budget y D t) :
    Budget (x*y) (C+D) (s++t) := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  obtain ⟨c,d,cd,hd,hc,hd'⟩ := g N
  refine ⟨a*c,b*d,?_,safe hb hd,?_,?_⟩
  · convert ab.mul cd using 1
    ring
  · rw [Int.natAbs_mul,fee_append,add_add_add_comm,pow_add]
    exact Nat.mul_le_mul ha hc
  · rw [Int.natAbs_mul,fee_append,add_add_add_comm,pow_add]
    exact Nat.mul_le_mul hb' hd'

theorem Budget.sub (f : Budget x C s) (g : Budget y D t) :
    Budget (x-y) (C+D+1) (s++t) := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  obtain ⟨c,d,cd,hd,hc,hd'⟩ := g N
  have eq : 2^(C+D+1+fee N (s++t)) =
      2^(C+fee N s)*2^(D+fee N t)*(2:ℕ) := by
    rw [←pow_add,←pow_succ,fee_append];congr 1;omega
  refine ⟨a*d-c*b,b*d,?_,safe hb hd,?_,?_⟩
  · convert (ab.mul_right d).sub (cd.mul_right b) using 1
    ring
  · apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,mul_comm c.natAbs,eq,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul ha hd') (Nat.mul_le_mul hb' hc)
  · rw [Int.natAbs_mul,eq]
    exact (Nat.mul_le_mul hb' hd').trans (Nat.le_mul_of_pos_right _ (by decide))

theorem Budget.neg (f : Budget x C s) : Budget (-x) C s := by
  intro N
  obtain ⟨a,b,ab,hb,ha,hb'⟩ := f N
  exact ⟨-a,b,by simpa using ab.neg,hb,by simpa using ha,hb'⟩

theorem Budget.add (f : Budget x C s) (g : Budget y D t) :
    Budget (x+y) (C+D+1) (s++t) := by simpa using f.sub g.neg

theorem shift (m : ℕ) : Budget ((2:ℤ)^m) 0 [m] := by
  intro N
  by_cases h : m < N
  · exact ⟨2^m,1,by simp,by decide,by simp [fee, low, h,Int.natAbs_pow],by simp; exact one_le_pow₀ (by decide)⟩
  · refine ⟨0,1,?_,by decide,by simp,by simp; exact one_le_pow₀ (by decide)⟩
    rw [Int.modEq_iff_dvd,mul_one,sub_zero]
    exact pow_dvd_pow _ (le_of_not_gt h)

theorem Budget.scale (m : ℕ) (f : Budget x C s) : Budget ((2:ℤ)^m*x) C (m::s) := by
  simpa using (shift m).mul f

end Pattern257

namespace Pattern257
open Finset

theorem count (C D : ℕ) (s : List ℕ)
    (step : ∀ N ≤ D, N ≤ C + fee N s) :
    D ≤ C * 2^s.length := by
  let f := fun i : Fin s.length => min D (s.get i)
  have cut : ∀ N ≤ D, N ≤ C + ∑ i : Fin s.length with f i < N, f i := by
    intro N hn
    rw [sum_filter]
    have eq : ∀ i, (if f i < N then f i else 0) = low N (s.get i) := by
      intro i; unfold f low; split_ifs <;> omega
    simp_rw [eq]
    have cost : (∑ i : Fin s.length, low N (s.get i)) = fee N s := by
      rw [← List.sum_ofFn]
      change (List.ofFn (low N ∘ s.get)).sum = (s.map (low N)).sum
      rw [← List.map_ofFn, List.ofFn_get]
    rw [cost]
    exact step N hn
  have pay := Clip257.packed univ f C (fun i _ => cut _ (min_le_left ..))
  have last := le_trans (cut D le_rfl) (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (f:=f) (filter_subset _ _) (by intros;omega)) C)
  simpa using last.trans pay

theorem force {D C : ℕ} {s : List ℕ} {x : ℤ} (f : Budget x C s)
    (base : (2:ℤ)^D + 1 = 257*x) :
    (∀ N ≤ D, N ≤ 9 + C + fee N s) ∧ D ≤ (9+C)*2^s.length := by
  suffices h : ∀ N ≤ D, N ≤ 9 + C + fee N s from ⟨h,count (9+C) D s h⟩
  intro N hn
  obtain ⟨a,b,e,d,ha,hb⟩ := f N
  have ne : (257:ℤ)*a-b ≠ 0 := fun h => d ⟨a,(sub_eq_zero.mp h).symm⟩
  have dv : (2:ℤ)^N ∣ 257*a-b := by
    have hx : 257*x ≡ 1 [ZMOD (2:ℤ)^N] := by
      rw [←base,Int.modEq_iff_dvd]
      rw [show (1:ℤ) - (2^D + 1) = -(2^D) by ring]
      exact dvd_neg.mpr (pow_dvd_pow (2:ℤ) hn)
    have he : 257*a ≡ b [ZMOD (2:ℤ)^N] := by
      calc
        _ ≡ 257*(x*b) [ZMOD (2:ℤ)^N] := e.mul_left 257
        _ = (257*x)*b := (mul_assoc ..).symm
        _ ≡ 1*b [ZMOD (2:ℤ)^N] := hx.mul_right b
        _ = _ := one_mul _
    exact Int.modEq_iff_dvd.mp he.symm
  have lo : (2:ℕ)^N ≤ (257*a-b).natAbs := by
    have : (2:ℕ)^N ∣ (257*a-b).natAbs := by
      obtain ⟨k,hk⟩ := dv
      refine ⟨k.natAbs,?_⟩
      rw [hk,Int.natAbs_mul,Int.natAbs_pow]
      rfl
    exact Nat.le_of_dvd (by omega) this
  have up := Int.natAbs_sub_le (257*a) b
  rw [Int.natAbs_mul] at up
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [add_assoc,pow_add]
  norm_num at up ⊢
  omega

end Pattern257

namespace Pattern257

def run : List ℕ → ℤ → ℤ
  | [], x => x
  | j::js,x => 2^j * run js x - 1

def offset : List ℕ → ℤ
  | [] => 0
  | j::js => 2^j * offset js + 1

theorem formula (js : List ℕ) (x : ℤ) : run js x = 2^js.sum * x - offset js := by
  induction js with
  | nil => simp [run,offset]
  | cons a t ih => rw [run,ih,offset,List.sum_cons,pow_add]; ring

theorem periodic (js : List ℕ) (k : ℕ) (x : ℤ) :
    ((2:ℤ)^js.sum-1)*((run js)^[k] x) =
      2^(js.sum*k)*((2^js.sum-1)*x - offset js) + offset js := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',formula js, Nat.mul_succ, pow_add]
    linear_combination (2:ℤ)^js.sum * ih

theorem one : Budget 1 0 [] := const (by decide)

theorem offset_budget (js : List ℕ) : Budget (offset js) js.length js := by
  induction js with
  | nil => exact const (by decide)
  | cons a t ih => simpa [offset] using ((ih.scale a).add one)

variable {C D : ℕ} {x y : ℤ} {s t : List ℕ}

def Size (x : ℤ) (m b : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ m ∧ Budget x (m+9*b) s

theorem Budget.enlarge (f : Budget x C s) (h : C ≤ D) : Budget x D s := by
  intro N
  obtain ⟨a,b,e,hb,ha,hb'⟩ := f N
  have le : (2:ℕ)^(C+fee N s) ≤ 2^(D+fee N s) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h _)
  exact ⟨a,b,e,hb,ha.trans le,hb'.trans le⟩

variable {m b n c : ℕ}

theorem empty : Size 1 0 0 := ⟨[],by simp,one⟩

theorem Size.mul (f : Size x m b) (g : Size y n c) : Size (x*y) (m+n) (b+c) := by
  obtain ⟨s,hs,u⟩ := f
  obtain ⟨t,ht,v⟩ := g
  exact ⟨s++t,by simp;omega,(u.mul v).enlarge (by omega)⟩

theorem Size.row (f : Size x m b) (v k : ℕ) :
    Size ((2:ℤ)^v*(257^k*x)-1) (m+1) (b+k) := by
  obtain ⟨s,hs,u⟩ := f
  have h : Budget ((257:ℤ)^k) (9*k) [] := by
    apply const
    rw [Int.natAbs_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact ⟨_, by simpa using hs, (((h.mul u).scale v).sub one).enlarge (by omega)⟩

theorem Size.bound {D : ℕ} (f : Size x m b) (eq : (2:ℤ)^D+1 = 257*x) :
    D ≤ (9+m+9*b)*2^m := by
  obtain ⟨s,hs,u⟩ := f
  rw [add_assoc]
  exact (force u eq).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))

end Pattern257

namespace Pattern257

def jump (v : ℕ) (x : ℤ) := 2^v*x-1

variable {u : List ℕ} {v m b n : ℕ} {x : ℤ}

theorem Size.more (f : Size x m b) (h : m ≤ n) : Size x n b := by
  obtain ⟨s,hs,a⟩ := f
  exact ⟨s,hs.trans h,a.enlarge (by omega)⟩

theorem Size.initial (f : Size x m b) (js : List ℕ) :
    Size (run js x) (m+js.length) b := by
  induction js with
  | nil => simpa [run] using f
  | cons a t ih =>
    simpa [run,add_assoc] using ih.row a 0

end Pattern257

namespace Sparse257
open Finset
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)



set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p2328563701 : Nat.Prime 2328563701 := by
  apply prime_of_cert 2328563701 2 [2, 2, 3, 3, 3, 3, 5, 5, 23, 29, 431] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p535006138814359 : Nat.Prime 535006138814359 := by
  apply prime_of_cert 535006138814359 3 [2, 3, 149, 257, 2328563701] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p2328563701

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p9931 : Nat.Prime 9931 := by
  apply prime_of_cert 9931 10 [2, 3, 5, 331] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p119173 : Nat.Prime 119173 := by
  apply prime_of_cert 119173 2 [2, 2, 3, 9931] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p9931

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p7001 : Nat.Prime 7001 := by
  apply prime_of_cert 7001 3 [2, 2, 2, 5, 5, 5, 7] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p1050151 : Nat.Prime 1050151 := by
  apply prime_of_cert 1050151 7 [2, 3, 5, 5, 7001] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p7001

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p1155685395246619182673033 : Nat.Prime 1155685395246619182673033 := by
  apply prime_of_cert 1155685395246619182673033 5 [2, 2, 2, 3, 3, 19, 19, 47, 67, 257, 439, 119173, 1050151] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p119173
  · exact p1050151

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p3433 : Nat.Prime 3433 := by
  apply prime_of_cert 3433 5 [2, 2, 2, 3, 11, 13] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p6247 : Nat.Prime 6247 := by
  apply prime_of_cert 6247 5 [2, 3, 3, 347] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p691 : Nat.Prime 691 := by
  apply prime_of_cert 691 3 [2, 3, 5, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p251257 : Nat.Prime 251257 := by
  apply prime_of_cert 251257 7 [2, 2, 2, 3, 19, 19, 29] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p1913 : Nat.Prime 1913 := by
  apply prime_of_cert 1913 3 [2, 2, 2, 239] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p137737 : Nat.Prime 137737 := by
  apply prime_of_cert 137737 5 [2, 2, 2, 3, 3, 1913] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1913

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p171895777 : Nat.Prime 171895777 := by
  apply prime_of_cert 171895777 5 [2, 2, 2, 2, 2, 3, 13, 137737] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p137737

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p764248624543 : Nat.Prime 764248624543 := by
  apply prime_of_cert 764248624543 3 [2, 3, 3, 13, 19, 171895777] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p171895777

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p202251981553113810728084071 : Nat.Prime 202251981553113810728084071 := by
  apply prime_of_cert 202251981553113810728084071 3 [2, 3, 5, 11, 31, 149, 691, 251257, 764248624543] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p691
  · exact p251257
  · exact p764248624543

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem p374550598501810936581776630096313181393 : Nat.Prime 374550598501810936581776630096313181393 := by
  apply prime_of_cert 374550598501810936581776630096313181393 5 [2, 2, 2, 2, 3, 7, 257, 3433, 6247, 202251981553113810728084071] (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p3433
  · exact p6247
  · exact p202251981553113810728084071

def mass (L : List ℕ) : ℕ := (L.map fun a => 2^a).sum
def roll (m i : ℕ) (L : List ℕ) := (L.map fun a => (2:ℕ)^((i+a)%m)).sum

theorem orbitSum (m a : ℕ) :
    (∑ i ∈ range m, (2:ℕ)^((i+a)%m)) = 2^m-1 := by
  induction a with
  | zero =>
    have eq : (∑ i ∈ range m, (2:ℕ)^((i+0)%m)) = ∑ i ∈ range m, (2:ℕ)^i :=
      sum_congr rfl fun i hi => by rw [Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [eq]
    clear eq
    have geom : (∑ i ∈ range m, (2:ℕ)^i)+1=2^m := by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ,pow_succ]; omega
    omega
  | succ a ih =>
    let f := fun i => (2:ℕ)^((i+a)%m)
    have eq := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
    have close : f m = f 0 := by simp [f,Nat.add_mod]
    rw [close] at eq
    have e := Nat.add_right_cancel eq
    dsimp only [f] at e
    simp only [show ∀ i : ℕ, i+1+a=i+(a+1) by intro i;omega] at e
    exact e.trans ih

theorem total (m : ℕ) (L : List ℕ) :
    (∑ i ∈ range m, roll m i L) = L.length*(2^m-1) := by
  induction L with
  | nil => simp [roll]
  | cons a L ih =>
    simp only [roll,List.map_cons,List.sum_cons] at *
    rw [sum_add_distrib,orbitSum,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem mod_roll (m i : ℕ) (L : List ℕ) :
    (roll m i L : ZMod (2^m-1)) = 2^i * mass L := by
  have hm : (2:ZMod (2^m-1))^m = 1 := by
    have one : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
    have eq := (ZMod.natCast_eq_zero_iff (2^m-1) (2^m-1)).mpr (dvd_refl _)
    rw [Nat.cast_sub one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at eq
    exact eq
  induction L with
  | nil => simp [roll,mass]
  | cons a L ih =>
    have e : (2:ZMod (2^m-1))^(i+a) = 2^((i+a)%m) := by
      conv => lhs; arg 2; rw [← Nat.mod_add_div (i+a) m]
      rw [pow_add,pow_mul,hm,one_pow,mul_one]
    simp only [roll,mass,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at *
    rw [ih,←e,pow_add,mul_add]

theorem weight {m : ℕ} (hm : 0 < m) (L : List ℕ)
    (pos : 0 < mass L) (h : (2:ℕ)^m-1 ∣ mass L) : m ≤ L.length := by
  have low (i : ℕ) : 2^m-1 ≤ roll m i L := by
    have div : 2^m-1 ∣ roll m i L := by
      rw [←ZMod.natCast_eq_zero_iff,mod_roll,(ZMod.natCast_eq_zero_iff _ _).mpr h,mul_zero]
    apply Nat.le_of_dvd _ div
    cases L with
    | nil => simp [mass] at pos
    | cons a L => simp only [roll,List.map_cons,List.sum_cons]; positivity
  have est := Finset.sum_le_sum (s:=range m) (fun i _ => low i)
  rw [sum_const,card_range,smul_eq_mul,total] at est
  exact Nat.le_of_mul_le_mul_right est (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne'))

theorem mersenne (r : ∀ p : ℕ, p.Prime → p ∣ 2^257-1 → p ∣ b) :
    2^257-1 ∣ b := by
  have p := p535006138814359
  have q := p1155685395246619182673033
  have v := p374550598501810936581776630096313181393
  let P : ℕ := 535006138814359
  let Q : ℕ := 1155685395246619182673033
  let R : ℕ := 374550598501810936581776630096313181393
  have mul : 2^257-1=P*Q*R := by decide +kernel
  rw [mul]
  have pq : P.Coprime Q := by decide +kernel
  have qr : (P*Q).Coprime R := by decide +kernel
  exact qr.mul_dvd_of_dvd_of_dvd
    (pq.mul_dvd_of_dvd_of_dvd (r P p (by decide +kernel)) (r Q q (by decide +kernel)))
    (r R v (by decide +kernel))

theorem fixed_cap (g p : ℕ) (hp : p.Prime) (_ : p ∣ g) (d : p ∣ 2^257-1) :
    p ≤ 374550598501810936581776630096313181393 := by
  have prod : 2^257-1 = (535006138814359:ℕ) * 1155685395246619182673033 *
       374550598501810936581776630096313181393 := by decide +kernel
  rw [prod,hp.dvd_mul,hp.dvd_mul] at d
  rcases d with (d|d)|d
  · rw [(Nat.prime_dvd_prime_iff_eq hp p535006138814359).mp d]; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp p1155685395246619182673033).mp d]; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp p374550598501810936581776630096313181393).mp d]

end Sparse257

namespace RigidPeriod
open Nat
variable {g p r W t : ℕ}

lemma mod_order {a k : ℕ} : a ∣ 2^k - 1 ↔ orderOf (2 : ZMod a) ∣ k := by
  have pos : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub pos, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

theorem wieferich (hp : p.Prime) (ne : p ≠ 2) (hw : W ≠ 0)
    (h : p^2 ∣ 2^W - 1) (hn : ¬p ∣ W) : p^2 ∣ 2^(p-1)-1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have nd : ¬p ∣ 2 := fun e => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)
  have nz : (2:ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp nd)
  have n : p-1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have sm : p ∣ 2^(p-1)-1 := mod_order.mpr (ZMod.orderOf_dvd_card_sub_one nz)
  have e := padicValNat.pow_sub_pow (hp.odd_of_ne_two ne) (Nat.one_lt_two_pow n)
    sm (fun z => nd (hp.dvd_of_dvd_pow z)) hw
  rw [one_pow,← pow_mul, Nat.mul_comm (p-1) W,← Nat.factorization_def W hp,
      Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at e
  have d : p^2 ∣ 2^(W*(p-1))-1 := by
    rw [pow_mul]
    exact h.trans (by simpa using Nat.sub_dvd_pow_sub_pow (2^W) 1 (p-1))
  have a := ((padicValNat_dvd_iff 2 _).mp d).resolve_left
    (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (Nat.mul_ne_zero hw n)))
  exact (padicValNat_dvd_iff 2 _).mpr (.inr (e ▸ a))

variable {b : ℕ}

theorem translational (hp : p.Prime) (hpW : p ∣ 2^W-1)
    (q : ℕ → ℕ) (prime : ∀ i < 2*p, (q i).Prime)
    (inc : ∀ i j : ℕ, i < j → j < 2*p → q i < q j)
    (jump : ∀ i : ℕ, i+1 < 2*p → q (i+1)+b = 2^W*q i) : p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have z : (2 : ZMod p)^W = 1 := orderOf_dvd_iff_pow_eq_one.mp (mod_order.mp hpW)
  have cycle (i : ℕ) (hi : i < 2*p) :
      (q i : ZMod p) + i * (b:ZMod p) = q 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := congrArg (Nat.cast : ℕ → ZMod p) (jump i hi)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,z,one_mul] at h
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _),← add_assoc,h]
      exact ih (by omega)
  by_contra nb
  have nb' : (b:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp nb
  let i := ((q 0 : ZMod p)/b).val
  have hi : i < p := ZMod.val_lt _
  have eq : (i : ZMod p)*b = q 0 := by
    unfold i
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ nb']
  have eq' : ((i+p:ℕ):ZMod p)*b = q 0 := by
    rw [Nat.cast_add,ZMod.natCast_self,add_zero,eq]
  have prime_eq (j : ℕ) (hj : j < 2*p) (m : (j:ZMod p)*b = q 0) : p = q j := by
    have ej := cycle j hj
    rw [m, add_eq_right] at ej
    exact (Nat.prime_dvd_prime_iff_eq hp (prime j hj)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ej)
  have u := prime_eq i (by omega) eq
  have v := prime_eq (i+p) (by omega) eq'
  have w := inc i (i+p) (by omega) (by omega)
  omega

end RigidPeriod

/- Pricing an exact finite stretch by its length in bits. -/
namespace PeriodPrice
open Pattern257
def pads (W : ℕ) : ℕ → List ℕ
  | 0 => []
  | p+1 => W*2^p :: pads W p

@[simp] theorem pads_length (W p : ℕ) : (pads W p).length = p := by
  induction p <;> simp_all [pads]

lemma enough (W N p : ℕ) : min N (W*2^p) ≤ W+fee N (pads W p) := by
  induction p with
  | zero => simp [pads,fee]
  | succ p ih =>
    rw [pads,fee_cons,pow_succ,← Nat.mul_assoc]
    unfold low
    split <;> omega

lemma paid {N : ℕ} {w : List ℕ} (h : w.sum < N) : fee N w = w.sum := by
  induction w with
  | nil => simp [fee]
  | cons a t ih =>
    rw [List.sum_cons] at h ⊢
    rw [fee_cons,ih (by omega),low,if_pos (by omega)]

def Fits (z : ℤ) (W T p : ℕ) : Prop :=
  T ≤ W*2^p ∨ ∃ a b : ℤ, a ≡ z*b [ZMOD (2:ℤ)^T] ∧ ¬(257:ℤ) ∣ b ∧
    a.natAbs ≤ 2^W ∧ b.natAbs ≤ 2^W

variable {W T m b p : ℕ} {w s : List ℕ} {x y z : ℤ}

lemma choose (f : Fits z w.sum T p) (N : ℕ) (lo : w.sum < N) (hi : N ≤ T) :
    ∃ a d : ℤ, a ≡ z*d [ZMOD (2:ℤ)^N] ∧ ¬(257:ℤ) ∣ d ∧
    a.natAbs ≤ 2^(fee N w + fee N (pads w.sum p)) ∧
    d.natAbs ≤ 2^(fee N w + fee N (pads w.sum p)) := by
  rw [paid lo]
  rcases f with small | ⟨a,d,h,hd,ha,hd'⟩
  · have cost := enough w.sum N p
    rw [min_eq_left (hi.trans small)] at cost
    have pos : 0 < (2:ℤ)^N := by positivity
    refine ⟨z % (2:ℤ)^N,1,by simp [Int.ModEq],by decide,?_,?_⟩
    · have ub := Int.emod_lt_of_pos z pos
      have lb := Int.emod_nonneg z pos.ne'
      have le : (z % 2^N).natAbs ≤ ((2:ℤ)^N).natAbs := by omega
      rw [Int.natAbs_pow] at le
      exact le.trans (Nat.pow_le_pow_right (by decide) cost)
    · exact one_le_pow₀ (by decide)
  · have cap := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (Nat.le_add_right w.sum (fee N (pads w.sum p)))
    exact ⟨a,d,h.of_dvd (pow_dvd_pow _ hi),hd,ha.trans cap,hd'.trans cap⟩

lemma package (f : Size x m b) (fit : Fits z w.sum T p)
    (lowEq : -offset w ≡ z [ZMOD (2:ℤ)^w.sum])
    (highEq : z = 2^T*x-y) (yl : y.natAbs ≤ 2^T) :
    Size z (m+w.length+p+1) b := by
  obtain ⟨s,hs,hx⟩ := f
  refine ⟨T::(w++pads w.sum p++s),by simp;omega,?_⟩
  intro N
  simp only [fee_cons,fee_append]
  by_cases lower : N ≤ w.sum
  · obtain ⟨a,d,e,hd,ha,hd'⟩ := (offset_budget w).neg N
    have cap : (2:ℕ)^(w.length + fee N w) ≤
        2^(m+w.length+p+1+9*b+(low N T+(fee N w + fee N (pads w.sum p) + fee N s))) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨a,d,e.trans ((lowEq.of_dvd (pow_dvd_pow _ lower)).mul_right d),hd,
      ha.trans cap,hd'.trans cap⟩
  by_cases upper : N ≤ T
  · obtain ⟨a,d,e,hd,ha,hd'⟩ := choose fit N (by omega) upper
    have cap : (2:ℕ)^(fee N w + fee N (pads w.sum p)) ≤
        2^(m+w.length+p+1+9*b+(low N T+(fee N w + fee N (pads w.sum p) + fee N s))) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨a,d,e,hd,ha.trans cap,hd'.trans cap⟩
  · obtain ⟨a,d,e,hd,ha,hd'⟩ := hx N
    rw [low,if_pos (by omega)]
    refine ⟨2^T*a-y*d,d,?_,hd,?_,hd'.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · rw [highEq,sub_mul,mul_assoc]
      exact (e.mul_left _).sub (Int.ModEq.refl _)
    · apply (Int.natAbs_sub_le _ _).trans
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
      have ub := Nat.add_le_add (Nat.mul_le_mul (le_refl ((2:ℕ)^T)) ha) (Nat.mul_le_mul yl hd')
      rw [←mul_two,←pow_add,←pow_succ] at ub
      exact ub.trans (Nat.pow_le_pow_right (by decide) (by omega))

end PeriodPrice

/- The only long-orbit exception requires both a 257-period factor and a full Mersenne block. -/
namespace PeriodPrice
open Pattern257 Sparse257 RigidPeriod

variable {W b t : ℕ}

/-- The two height regimes are uniform in the number and size of jumps. -/
def Ready (W b p : ℕ) :=
  514 ≤ (2:ℕ)^p ∧
    (¬257 ∣ W ∨ (130 ≤ p ∧ ¬ (2:ℕ)^257-1 ∣ b))

theorem increasing (f : ℕ → ℕ) (pr : ∀ i<t, (f i).Prime)
    (step : ∀ i, i+1<t → f (i+1)+b=2^W*f i)
    (wp : W≠0) (small : b<2^W) :
    ∀ i j : ℕ, i<j → j<t → f i < f j := by
  intro i j hi hj
  induction j with
  | zero => omega
  | succ j ih =>
    have jumps := step j hj
    have bound := (pr j (by omega)).two_le
    have growth : f j+b < 2^W*f j := by
      have h := Nat.mul_le_mul_left (2^W-1) bound
      simp only [Nat.sub_mul,one_mul] at h
      have e := Nat.mul_le_mul_right (f j) (Nat.one_lt_two_pow wp).le
      rw [one_mul] at e
      have h0 := Nat.one_lt_two_pow wp
      omega
    have gt : f j < f (j+1) := by omega
    by_cases eq : i=j
    · exact eq.symm ▸ gt
    · exact (ih (by omega) (by omega)).trans gt

theorem reduce {p : ℕ} (f : ℕ → ℕ) (pr : ∀ i<t, (f i).Prime)
    (step : ∀ i, i+1<t → f (i+1)+b=2^W*f i)
    (wp : W≠0) (small : b<2^W) (ready : Ready W b p)
    (many : 2^p<t) :
    ∃ a d : ℕ, d*b=a*(2^W-1) ∧ ¬257 ∣ d ∧ a≤2^W ∧ d≤2^W := by
  have inc := increasing f pr step wp small
  have shift (q : ℕ) (hp : q.Prime) (qt : 2*q≤t) (div : q ∣ 2^W-1) :
      q ∣ b :=
    translational hp div f (fun i h => pr i (by omega))
      (fun i j lt h => inc i j lt (by omega)) (fun i h => step i (by omega))
  by_cases bad : 257 ∣ 2^W-1
  · obtain ⟨len,cond⟩ := ready
    have hp : Nat.Prime 257 := by decide +kernel
    have db := shift 257 hp (len.trans many.le) bad
    have nw : ¬257 ∣ W := by
      rcases cond with good | ⟨h130,nd⟩
      · exact good
      intro dw
      have sub : 2^257-1 ∣ 2^W-1 := by
        obtain ⟨n,rfl⟩ := dw
        rw [pow_mul]
        simpa using Nat.sub_dvd_pow_sub_pow ((2:ℕ)^257) 1 n
      apply nd
      apply Sparse257.mersenne
      intro q qp qM
      have maxq := fixed_cap 0 q qp (dvd_zero _) qM
      have cap := Nat.pow_le_pow_right (by decide : 0<2) h130
      have uq : 2*374550598501810936581776630096313181393 ≤ (2:ℕ)^130 := by decide +kernel
      exact shift q qp ((Nat.mul_le_mul_left 2 maxq).trans (uq.trans (cap.trans many.le))) (qM.trans sub)
    obtain ⟨d,hd⟩ := bad
    obtain ⟨a,ha⟩ := db
    have no : ¬257 ∣ d := by
      intro dv
      have sq : (257:ℕ)^2 ∣ 2^W-1 := by
        rw [hd,pow_two]
        exact Nat.mul_dvd_mul (dvd_refl _) dv
      exact (by decide +kernel : ¬ (257:ℕ)^2 ∣ 2^(257-1)-1)
        (wieferich hp (by decide) wp sq nw)
    have l1 : a ≤ b := ha.symm ▸ (Nat.le_mul_of_pos_left _ (by decide : 0<257))
    have l2 : d ≤ 2^W-1 := hd.symm ▸ (Nat.le_mul_of_pos_left _ (by decide : 0<257))
    exact ⟨a,d,by rw [hd,ha]; ring,no,l1.trans small.le,l2.trans (Nat.sub_le _ _)⟩
  · exact ⟨b,2^W-1,Nat.mul_comm _ _,bad,small.le,by omega⟩

end PeriodPrice

namespace PeriodPrice
variable {W b t : ℕ}

theorem orbit_fits {p : ℕ} (f : ℕ → ℕ) (pr : ∀ i<t, (f i).Prime)
    (step : ∀ i, i+1<t → f (i+1)+b=2^W*f i)
    (wp : W≠0) (small : b<2^W) (ready : Ready W b p)
    (x z : ℤ)
    (orbit : (2^W-1)*z=2^(W*t)*((2^W-1)*x-b)+b) :
    Fits z W (W*t) p := by
  by_cases few : t≤2^p
  · exact Or.inl (Nat.mul_le_mul_left _ few)
  obtain ⟨a,d,eq,ok,ab,db⟩ := reduce f pr step wp small ready (by omega)
  have eq' : (d:ℤ)*b = a*(2^W-1) := by
    have le : (1:ℕ)≤2^W := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast eq
  have pos : (1:ℤ)<2^W := by exact_mod_cast (Nat.one_lt_two_pow wp)
  have value : z*(d:ℤ)=a+2^(W*t)*(x*d-a) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr pos.ne')
    linear_combination (d:ℤ)*orbit+(1-2^(W*t))*eq'
  right
  refine ⟨a,d,?_,by exact_mod_cast ok,by simpa,by simpa⟩
  rw [Int.modEq_iff_dvd,value,add_sub_cancel_left]
  exact dvd_mul_right _ _

end PeriodPrice

/- A whole finite prime path can now be charged by its pattern, independently of the repeat count. -/
namespace PeriodPrice
open Pattern257

variable {w : List ℕ} {x : ℤ} {b p t m : ℕ}

theorem bounds (w : List ℕ) (pos : ∀ j ∈ w, 0 < j) :
    0 ≤ offset w ∧ offset w < (2:ℤ)^w.sum := by
  induction w with
  | nil => simp [offset]
  | cons a l ih =>
    obtain ⟨u,v⟩ := ih (fun j h => pos j (List.mem_cons_of_mem _ h))
    have two : 1 < (2:ℤ)^a := by exact_mod_cast Nat.one_lt_two_pow (pos a (by simp)).ne'
    rw [offset,List.sum_cons,pow_add]
    have h := mul_le_mul_of_nonneg_left (show offset l+1 ≤ (2:ℤ)^l.sum by omega) (le_trans (by decide : (0:ℤ)≤1) two.le)
    rw [mul_add,mul_one] at h
    exact ⟨by positivity,by omega⟩

theorem expand (w : List ℕ) (pos : ∀ j ∈ w, 0 < j) (x : ℤ) (t : ℕ) :
    ∃ y : ℤ, 0≤y ∧ y<2^(w.sum*t) ∧ (run w)^[t] x=2^(w.sum*t)*x-y := by
  obtain ⟨ub,vb⟩ := bounds w pos
  induction t with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨y,hy,vy,ey⟩ := ih
    refine ⟨2^w.sum*y+offset w,by positivity,?_,?_⟩
    · rw [Nat.mul_succ,pow_add,mul_comm ((2:ℤ)^(w.sum*t)) ((2:ℤ)^w.sum)]
      have h := mul_le_mul_of_nonneg_left (show y+1 ≤ (2:ℤ)^(w.sum*t) by omega)
        (by positivity : 0≤(2:ℤ)^w.sum)
      rw [mul_add,mul_one] at h
      omega
    · rw [Function.iterate_succ_apply',formula,ey,Nat.mul_succ,pow_add]
      ring

def primeRun (w : List ℕ) (x : ℤ) (t : ℕ) :=
  ∀ i<t, ((run w)^[i] x).toNat.Prime

theorem period (f : Size x m b) (pos : ∀ j ∈ w, 0 < j) (wp : w.sum≠0)
    (ready : Ready w.sum (offset w).toNat p) (pr : primeRun w x t) :
    Size ((run w)^[t] x) (m+w.length+p+1) b := by
  cases t with
  | zero => exact f.more (by omega)
  | succ t =>
    obtain ⟨y,hy,vy,ey⟩ := expand w pos x (t+1)
    have high : y.natAbs ≤ 2^(w.sum*(t+1)) := by
      have le : y.natAbs ≤ ((2:ℤ)^(w.sum*(t+1))).natAbs := by omega
      rw [Int.natAbs_pow] at le
      exact le
    have lowEq : -offset w ≡ (run w)^[t+1] x [ZMOD (2:ℤ)^w.sum] := by
      rw [Function.iterate_succ_apply',formula,Int.modEq_iff_dvd,sub_neg_eq_add,sub_add_cancel]
      exact dvd_mul_right _ _
    have bd := bounds w pos
    have nb : (↑(offset w).toNat : ℤ) = offset w := Int.toNat_of_nonneg bd.1
    have small : (offset w).toNat < 2^w.sum := by
      have z : (↑(offset w).toNat : ℤ)<2^w.sum := nb.symm ▸ bd.2
      exact_mod_cast z
    apply PeriodPrice.package f _ lowEq ey high
    let F := fun i => ((run w)^[i] x).toNat
    have eq (i) (hi:i<t+1) : (F i:ℤ)=(run w)^[i] x := by
      have posF := (pr i hi).pos
      exact Int.toNat_of_nonneg (by omega)
    have step (i : ℕ) (hi : i+1<t+1) :
        F (i+1)+(offset w).toNat = 2^w.sum * F i := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,eq (i+1) hi,eq i (by omega),nb,
        Function.iterate_succ_apply',formula,sub_add_cancel]
      rfl
    apply orbit_fits F pr step wp small ready x
    rw [nb]
    exact periodic w (t+1) x

end PeriodPrice

/- A run is evaluated retrospectively, so primality of future rows is never required. -/
namespace PeriodPrice
open Pattern257 Sparse257

variable {w s : List ℕ} {x : ℤ} {v m b : ℕ}

theorem massShift (a : ℕ) (l : List ℕ) :
    mass (l.map (a+·)) = 2^a * mass l := by
  induction l with
  | nil => simp [mass]
  | cons i t ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rw [pow_add,ih,mul_add]

theorem offsetMass (w : List ℕ) :
    ∃ l : List ℕ, l.length=w.length ∧ (mass l:ℤ) = offset w := by
  induction w with
  | nil => exact ⟨[],rfl,by simp [mass,offset]⟩
  | cons i t ih =>
    obtain ⟨l,len,eq⟩ := ih
    have a : mass (0::l.map (i+·)) = 1+2^i*mass l := by
      rw [←massShift]
      simp [mass]
    exact ⟨0::l.map (i+·),by simp [len],by rw [a,offset];push_cast;rw [eq];ring⟩

theorem short (n : w≠[]) (len : w.length<257) :
    Ready w.sum (offset w).toNat 130 := by
  refine ⟨by decide +kernel,Or.inr ⟨le_rfl,?_⟩⟩
  obtain ⟨l,len',eq⟩ := offsetMass w
  have pos : 0 < mass l := by
    cases l with
    | nil => exact (n (List.length_eq_zero_iff.mp len'.symm)).elim
    | cons i t => simp only [mass,List.map_cons,List.sum_cons]; positivity
  rw [←eq,Int.toNat_natCast]
  intro div
  exact (not_le_of_gt len) (len' ▸ weight (by decide : 0<257) l pos div)

def Trail (w : List ℕ) (y : ℤ) (cost b : ℕ) : Prop :=
  ∃ (p s : List ℕ) (x : ℤ) (t m : ℕ),
    w=s++p ∧ p≠[] ∧ Size x m b ∧ cost=m+2*(p++s).length+131 ∧
    (∀ j∈p++s, 0<j) ∧ (¬257 ∣ (p++s).sum ∨ (p++s).length<257) ∧ primeRun (p++s) x (t+1) ∧
    y=run s ((run (p++s))^[t] x)

theorem Trail.current (h : Trail w x m b) : Size x m b := by
  obtain ⟨p,s,x₀,t,m₀,_,pn,f,c,pos,len,pr,rfl⟩ := h
  have ne : p++s≠[] := by simp [pn]
  have wp : (p++s).sum ≠ 0 := by
    revert pos ne
    generalize p++s = u
    cases u with
    | nil => simp
    | cons i l =>
      intro a _
      have hi := a i (by simp)
      rw [List.sum_cons]
      omega
  have ok : Ready (p++s).sum (offset (p++s)).toNat 130 :=
    len.elim (fun good => ⟨by decide +kernel,Or.inl good⟩) (short ne)
  have g := period f pos wp ok (t:=t) (fun i hi => pr i (by omega))
  exact (g.initial s).more (by rw [c,List.length_append];omega)

theorem start (f : Size x m b) (pr : x.toNat.Prime)
    (pos : ∀ i∈w, 0 < i) (len : ¬257 ∣ w.sum ∨ w.length<257) (ne : w≠[]) :
    Trail w x (m+2*w.length+131) b := by
  refine ⟨w,[],x,0,m,rfl,ne,f,by simp,by simpa,by simpa,?_,rfl⟩
  intro i hi
  have h : i=0 := by omega
  subst i
  exact pr

theorem Trail.next (h : Trail (w++[v]) x m b) (q : (jump v x).toNat.Prime) :
    Trail (v::w) (jump v x) m b := by
  obtain ⟨p,s,x₀,t,m₀,e,pn,f,c,pos,len,pr,ex⟩ := h
  induction p using List.reverseRecOn with
  | nil => contradiction
  | append_singleton p a _ =>
    rw [←List.append_assoc] at e
    have ev : v=a := by simpa using congrArg List.getLast? e
    subst a
    have ew : w=s++p := List.append_cancel_right e
    subst w
    rw [List.append_assoc,List.singleton_append] at c pos len pr ex
    have eq : jump v x=run (v::s) ((run (p++v::s))^[t] x₀) := by rw [ex];rfl
    by_cases rem : p=[]
    · subst p
      simp only [List.nil_append] at c pos len pr eq
      rw [← Function.iterate_succ_apply' (run (v::s))] at eq
      refine ⟨v::s,[],x₀,t+1,m₀,by simp,by simp,f,by simpa using c,
        by simpa only [List.append_nil] using pos,by simpa only [List.append_nil] using len,?_,?_⟩
      · rw [List.append_nil]
        intro i hi
        by_cases lt : i<t+1
        · exact pr i lt
        · have h : i=t+1 := by omega
          rw [h,←eq]
          exact q
      · simpa [run] using eq
    · exact ⟨p,v::s,x₀,t,m₀,rfl,rem,f,c,pos,len,pr,eq⟩

end PeriodPrice

namespace PeriodPrice
open Pattern257
open Finset Classical

def v (y : ℕ) := (y+1).factorization 2
def b (y : ℕ) := (y+1).factorization 257

variable {I : ℕ → Finset ℕ} {S R : Finset ℕ} {L : ℕ → List ℕ}

def eligible (I : ℕ → Finset ℕ) (L : ℕ → List ℕ) (y : ℕ) :=
  b y = 0 ∧ (I y).card = 1 ∧ 0 ∉ v y :: L y ∧
    (¬257 ∣ v y + (L y).sum ∨ (L y).length<256)

noncomputable def price (I : ℕ → Finset ℕ) (L : ℕ → List ℕ) (y : ℕ) : ℕ :=
  if eligible I L y then
    if ∃ x ∈ I y, eligible I L x ∧ v x :: L x = L y ++ [v y] then 0
    else 133+2*(L y).length
  else 1

def ledger (I : ℕ → Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  (∑ x ∈ (I y).attach, if _h : x.val < y then ledger I f x.val else 0) + f y
termination_by y

theorem ledger_eq (f : ℕ → ℕ) {y : ℕ} (lt : ∀ x ∈ I y, x < y) :
    ledger I f y = (∑ x ∈ I y, ledger I f x) + f y := by
  rw [ledger]
  congr 1
  conv_rhs => rw [←sum_attach]
  exact sum_congr rfl fun x _ => dif_pos (lt x.val x.property)

theorem product (T : Finset ℕ) (m k : ℕ → ℕ) (h : ∀ x ∈ T, Size x (m x) (k x)) :
    Size (∏ x ∈ T,(x:ℤ)) (∑ x ∈ T,m x) (∑ x ∈ T,k x) := by
  induction T using Finset.induction_on with
  | empty => simpa using Pattern257.empty
  | insert x t hx ih =>
    rw [prod_insert hx,sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih fun y hy => h y (mem_insert_of_mem hy))

def account (I : ℕ → Finset ℕ) (L : ℕ → List ℕ) (y : ℕ) :=
  let m := ledger I (price I L) y
  let k := ledger I b y
  Size y m k ∧ (eligible I L y → Trail (v y :: L y) y m k)

theorem extend {y : ℕ} (py : y.Prime) (px : ∀ x∈ I y, x.Prime)
    (lt : ∀ x ∈ I y, x < y)
    (eq : y+1 = 2^(v y)*257^(b y)*(∏ x ∈ I y,x))
    (f : ∀ x ∈ I y, account I L x) : account I L y := by
  let m := ledger I (price I L)
  let k := ledger I b
  have equation : (y:ℤ) = (2:ℤ)^(v y)*(257^(b y)*(∏ x ∈ I y,(x:ℤ)))-1 := by
    apply eq_sub_of_add_eq
    rw [←mul_assoc]
    have cast := congrArg (Nat.castRingHom ℤ) eq
    rw [map_add,map_one,map_mul,map_mul,map_pow,map_pow,map_prod] at cast
    exact cast
  unfold account
  rw [ledger_eq (price I L) lt,ledger_eq b lt]
  by_cases a : eligible I L y
  · obtain ⟨x,hx⟩ := card_eq_one.mp a.2.1
    have fx := f x (by simp [hx])
    have step : (y:ℤ) = jump (v y) x := by simpa [a.1,hx,jump] using equation
    have prime : (jump (v y) x).toNat.Prime := by rw [←step,Int.toNat_natCast]; exact py
    have tr : Trail (v y :: L y) y (m x + price I L y) (k x) := by
      rw [step,price,if_pos a]
      split
      next h =>
        obtain ⟨z,hz,az,ez⟩ := h
        have zx : z=x := by simpa [hx] using hz
        subst z
        have prev := fx.2 az
        rw [ez] at prev
        exact prev.next prime
      next =>
        have ps : ∀ j ∈ L y ++ [v y], 0 < j := by
          intro j hj
          apply Nat.pos_of_ne_zero
          rintro rfl
          exact a.2.2.1 (by simpa [or_comm] using hj)
        have ok : ¬257 ∣ (L y ++ [v y]).sum ∨ (L y ++ [v y]).length<257 := by
          rcases a.2.2.2 with free | short
          · left
            simpa [Nat.add_comm] using free
          · right
            simp only [List.length_append,List.length_cons,List.length_nil]
            omega
        have xp : (x:ℤ).toNat.Prime := by rw [Int.toNat_natCast]; exact px x (by simp [hx])
        have tr := (start fx.1 xp ps ok (by simp)).next prime
        have eqm : m x+(133+2*(L y).length)=m x+2*(L y++[v y]).length+131 := by simp;omega
        rw [eqm]
        exact tr
    rw [hx,sum_singleton,sum_singleton,a.1,add_zero]
    exact ⟨tr.current,fun _ => tr⟩
  · refine ⟨?_,fun h => (a h).elim⟩
    have sz := product (I y) m k (fun x h => (f x h).1)
    have cost : price I L y=1 := if_neg a
    rw [cost]
    exact equation.symm ▸ sz.row (v y) (b y)

theorem total (rs : R ⊆ S) (inside : ∀ y ∈ S, I y ⊆ S)
    (below : ∀ y ∈ S, ∀ x ∈ I y, x < y)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (f : ℕ → ℕ) : (∑ x ∈ R, ledger I f x) = ∑ y ∈ S,f y := by
  have sep : (↑S : Set ℕ).PairwiseDisjoint I := by
    intro y hy z hz ne
    exact disjoint_left.mpr fun x hxy hxz => ne (own x y z hy hz hxy hxz)
  have dis : Disjoint R (S.biUnion I) := by
    apply disjoint_left.mpr
    intro x hr hm
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hm
    exact apart x hr y hy hxy
  have full : R ∪ S.biUnion I = S := by
    ext x
    rw [mem_union,mem_biUnion]
    exact ⟨fun h => h.elim (fun r => rs r) (fun ⟨y,hy,m⟩ => inside y hy m),cover x⟩
  have h : (∑ y ∈ S,ledger I f y) =
      ∑ y ∈ S,((∑ x ∈ I y,ledger I f x)+f y) :=
    sum_congr rfl (fun y hy => ledger_eq f (below y hy))
  rw [sum_add_distrib] at h
  conv_lhs at h => rw [←full,sum_union dis,sum_biUnion sep]
  omega

theorem restriction {D e : ℕ} (L : ℕ → List ℕ)
    (rs : R ⊆ S) (inside : ∀ y ∈ S, I y ⊆ S)
    (below : ∀ y ∈ S, ∀ x ∈ I y, x < y)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ y ∈ S, x ∈ I y)
    (apart : ∀ x ∈ R, ∀ y ∈ S, x ∉ I y)
    (own : ∀ x y z : ℕ, y ∈ S → z ∈ S → x ∈ I y → x ∈ I z → y=z)
    (prime : ∀ y ∈ S, y.Prime)
    (row : ∀ y ∈ S, y+1 = 2^(v y)*257^(b y)*(∏ x ∈ I y,x))
    (base : 2^D+1 = 257*(∏ x ∈ R,x))
    (limit : 1 + (∑ y ∈ S,b y) ≤ e) :
    let M := ∑ y ∈ S, price I L y
    D ≤ (M+9*e)*2^M := by
  have each (y : ℕ) (hy : y ∈ S) : account I L y := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      exact extend (prime y hy) (fun x hx => prime x (inside y hy hx)) (below y hy) (row y hy)
        (fun x hx => ih x (below y hy x hx) (inside y hy hx))
  have sz := product R (ledger I (price I L)) (ledger I b)
    (fun x hx => (each x (rs hx)).1)
  rw [total rs inside below cover apart own,total rs inside below cover apart own] at sz
  have eq : (2:ℤ)^D+1 = 257*(∏ x ∈ R,(x:ℤ)) := by
    simpa using congrArg (Nat.castRingHom ℤ) base
  exact (sz.bound eq).trans (Nat.mul_le_mul_right _ (by omega))

end PeriodPrice

namespace ClipPhysical
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)

def ordinary (n : ℕ) := (n.primeFactors.erase 2).erase 257

def Repeated (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257

structure System (P : Finset ℕ) (a e : ℕ) : Prop where
  pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)

def Side (P U : Finset ℕ) : Prop :=
  U ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, x ∣ y+1 → (x ∈ U ↔ y ∈ U)

noncomputable def fibre (P : Finset ℕ) (d : ℕ) := P.filter fun p =>
  ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p

theorem physical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : Repeated n) :
    System (ordinary n) (padicValNat 2 n) (n.factorization 257) := by
  have hz : Nat.Prime 257 := by norm_num
  have eq : ordinary n = (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ)) := by
    ext r
    simp only [ordinary,mem_erase,mem_filter,mem_singleton]
    exact and_comm
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two, ← eq] at bal
  refine ⟨?_,bal⟩
  intro p hp
  obtain ⟨h1,h⟩ := mem_erase.mp hp
  obtain ⟨h2,h⟩ := mem_erase.mp h
  exact ⟨(Nat.mem_primeFactors.mp h).1,h2,h1⟩

variable {P R U : Finset ℕ} {a e d : ℕ}

theorem source {x : ℕ} (h : x ∈ fibre P d) :
    x ∣ 2^(8*d)+1 ∨ ∃ y ∈ fibre P d, x ∣ y+1 := by
  obtain ⟨_,r,rp,rd,path⟩ := mem_filter.mp h
  cases path with
  | refl => exact Or.inl rd
  | @tail p _ prev edge =>
    exact Or.inr ⟨p,mem_filter.mpr ⟨edge.1,r,rp,rd,prev⟩,edge.2.2⟩

theorem into_fibre {x : ℕ} (hx : x ∈ P)
    (h : x ∣ 2^(8*d)+1 ∨ ∃ y ∈ fibre P d, x ∣ y+1) : x ∈ fibre P d := by
  rcases h with h|⟨p,hp,he⟩
  · exact mem_filter.mpr ⟨hx,x,hx,h,Relation.ReflTransGen.refl⟩
  obtain ⟨pp,r,rp,rd,path⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hx,r,rp,rd,path.tail ⟨pp,hx,he⟩⟩

theorem seed (ha : a%16 = 8) (hd : d ∣ a/8) :
    8*d%16 = 8 ∧ 8*d ∣ a ∧ 2^(8*d)+1 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have odd : Odd (d*k) := ⟨a/16,by omega⟩
  obtain ⟨⟨w,hw⟩,ok⟩ := Nat.odd_mul.mp odd
  have eq : a = 8*d*k := by rw [mul_assoc]; omega
  refine ⟨by omega, ⟨k,eq⟩, ?_⟩
  rw [eq, pow_mul (2:ℕ) (8*d) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(8*d)) 1

theorem System.sides (s : System P a e) (ha : a%16 = 8) (hd : d ∣ a/8) :
    Side P (fibre P d) ∧ Side P (P \ fibre P d) ∧ (2^(8*d)+1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(s.pr p hp).1,(s.pr p hp).2.1⟩
  obtain ⟨_,root,own,noshift,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) hz) s.bal
  obtain ⟨rd,da,dv⟩ := seed ha hd
  have not257 := exclude_seed_multiple (P:=P) ha
    (fun p hp h2 h257 => root p hp h2 (by simpa only [mem_singleton] using h257))
    (own 3 Nat.prime_three (by decide) (by decide))
  have h : Side P (fibre P d) := by
    refine ⟨filter_subset ..,?_⟩
    intro x hx y hy xy
    have prx := s.pr x hx
    have ne : x ∉ ({257}:Finset ℕ) := by simpa using prx.2.2
    constructor
    · intro m
      rcases source m with f|⟨p,mp,dp⟩
      · exact (noshift x prx.1 prx.2.1 ne (f.trans dv) y hy xy).elim
      have eq := own x prx.1 prx.2.1 ne p (mem_filter.mp mp).1 y hy dp xy
      rwa [← eq]
    · exact fun m => into_fibre hx (.inr ⟨y,m,xy⟩)
  refine ⟨h, ⟨sdiff_subset, ?_⟩,seed_valuation rd (fun e => not257 (e.trans da))⟩
  intro x hx y hy dxy
  simp only [mem_sdiff,hx,hy,true_and,h.2 x hx y hy dxy]

end ClipPhysical

/- Exact shape of every residual row and of every canonical subforest. -/
namespace ClipPhysical
open Finset Classical

variable {P U R : Finset ℕ} {a e d y : ℕ}

def rowWeight (p : ℕ) (T : Finset ℕ) := ∑ q ∈ T, (q+1).factorization p
noncomputable def charge (P : Finset ℕ) (d : ℕ) := 1 + rowWeight 257 (fibre P d)
def inputs (P : Finset ℕ) (y : ℕ) := P.filter fun q => q ∣ y+1
def heads (U : Finset ℕ) := U.filter fun q => ¬∃ p ∈ U, q ∣ p+1

lemma dyadic257 {Q : ℕ} (qpos : 0<Q) (hd : Q ∣ 2^(a+1)*257^e) :
    Q = 2^(Q.factorization 2)*257^(Q.factorization 257) ∧ Q.factorization 257 ≤ e := by
  have hz : Nat.Prime 257 := by norm_num
  have bound (p : ℕ) := (Nat.factorization_le_iff_dvd qpos.ne' (by positivity)).mpr hd p
  have f (u v p : ℕ) : (2^u*257^v).factorization p =
      (if 2=p then u else 0) + (if 257=p then v else 0) := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.prime_two.factorization_pow,hz.factorization_pow,Finsupp.single_apply,Finsupp.single_apply]
  constructor
  · refine Nat.eq_of_factorization_eq qpos.ne' (by positivity) ?_
    intro p
    specialize bound p
    rw [f] at bound ⊢
    by_cases a₂ : 2=p
    · subst p; simp
    by_cases a₇ : 257=p
    · subst p; simp
    simp [a₂,a₇] at bound ⊢
    exact bound
  · have h := bound 257
    rw [f, if_neg (show ¬(2:ℕ)=257 by decide), if_pos rfl, zero_add] at h
    exact h

/-- Any part of the exact balance has only the two permitted factors
    after dividing out its ordinary simple prime factors. -/
theorem System.piece (s : System P a e)
    (hp : 0<y) (part : y ∣ (2^a+1)*(1+257^e)*∏ q ∈ P, (q+1))
    (sub : U ⊆ P) (cut : ∀ q ∈ P, q ∣ y ↔ q ∈ U) :
    y = 2^(y.factorization 2)*257^(y.factorization 257)*(∏ q ∈ U,q) ∧
      y.factorization 257 ≤ e := by
  have subset : U ⊆ y.primeFactors := fun q h =>
    Nat.mem_primeFactors.mpr ⟨(s.pr q (sub h)).1,(cut q (sub h)).mpr h,hp.ne'⟩
  have div : (∏ q ∈ U,q) ∣ y :=
    (prod_dvd_prod_of_subset _ _ (fun q => q) subset).trans y.prod_primeFactors_dvd
  obtain ⟨Q,eq⟩ := div
  have dp : 0 < ∏ q ∈ U,q := prod_pos fun q h => (s.pr q (sub h)).1.pos
  have qp : 0 < Q := by
    by_contra! z
    rw [show Q=0 by omega,mul_zero] at eq
    omega
  have pay : Q ∣ 2^(a+1)*257^e*(∏ q ∈ P \ U,q) := by
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [← eq,mul_left_comm, mul_comm (∏ q ∈ U,q),prod_sdiff sub, ← s.bal]
    exact part
  have cop : Nat.Coprime Q (∏ q ∈ P \ U,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨h,out⟩ := mem_sdiff.mp hq
    apply ((s.pr q h).1.coprime_iff_not_dvd.mpr _).symm
    intro hd
    apply out ((cut q h).mp _)
    rw [eq]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨rep,bound⟩ := dyadic257 qp (cop.dvd_of_dvd_mul_right pay)
  have same (p : ℕ) (pr : Nat.Prime p) (pp : p=2 ∨ p=257) :
      y.factorization p = Q.factorization p := by
    have nd : ¬ p ∣ (∏ q ∈ U,q) := by
      intro h
      obtain ⟨q,m,div⟩ := (pr.prime.dvd_finsetProd_iff (fun q => q)).mp h
      obtain ⟨pq,b,c⟩ := s.pr q (sub m)
      have hqp := ((Nat.prime_dvd_prime_iff_eq pr pq).mp div).symm
      rcases pp with rfl | rfl
      · exact b hqp
      · exact c hqp
    rw [eq,Nat.factorization_mul dp.ne' qp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  rw [same 2 Nat.prime_two (.inl rfl),same 257 (by norm_num) (.inr rfl)]
  exact ⟨by rw [←rep,eq,mul_comm],bound⟩

theorem System.row (s : System P a e) (hy : y ∈ P) :
    y+1 = 2^((y+1).factorization 2)*257^((y+1).factorization 257)*
       (∏ q ∈ inputs P y,q) ∧ 1 ≤ (y+1).factorization 2 := by
  have part := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q+1) hy) ((2^a+1)*(1+257^e))
  have cut (q : ℕ) (h : q ∈ P) : q ∣ y+1 ↔ q ∈ inputs P y := by simp [inputs,h]
  refine ⟨(s.piece (Nat.succ_pos y) part (filter_subset ..) cut).1,
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero y)).mp ?_⟩
  obtain ⟨w,hw⟩ := (s.pr y hy).1.odd_of_ne_two (s.pr y hy).2.1
  omega

theorem System.closed (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    (2^(8*d)+1)*(∏ q ∈ fibre P d,(q+1)) =
      2^(rowWeight 2 (fibre P d))*257^(charge P d)*(∏ q ∈ fibre P d,q) ∧ charge P d ≤ e := by
  have sub : fibre P d ⊆ P := filter_subset _ _
  have part := mul_dvd_mul (dvd_mul_of_dvd_left (seed ha hd).2.2 (1+257^e))
    (prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have cut : ∀ q ∈ P, q ∣ (2^(8*d)+1)*(∏ p ∈ fibre P d,(p+1)) ↔ q ∈ fibre P d := by
    intro q h
    rw [(s.pr q h).1.dvd_mul,(s.pr q h).1.prime.dvd_finsetProd_iff]
    exact ⟨into_fibre h,source⟩
  have np : (∏ p ∈ fibre P d,(p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have nd : ¬2 ∣ 2^(8*d)+1 := by
    have h : 2 ∣ 2^(8*d) := dvd_pow_self _ (by have := (seed ha hd).1; omega)
    omega
  have pay := s.piece (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero np)) part sub cut
  rw [Nat.factorization_mul (by positivity) np,Finsupp.add_apply,Finsupp.add_apply,
    (s.sides ha hd).2.2,Nat.factorization_eq_zero_of_not_dvd nd,zero_add,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at pay
  exact pay

end ClipPhysical

namespace ClipPhysical
open Finset Classical PeriodPrice
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

variable {P : Finset ℕ} {a e d : ℕ}

def roots (P : Finset ℕ) (d : ℕ) := P.filter fun x => x ∣ 2^(8*d)+1

theorem rooted (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) :
    2^(8*d)+1 = 257 * ∏ x ∈ roots P d,x := by
  have part := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (seed ha hd).2.2 (1+257^e)) (∏ x ∈ P,(x+1))
  have cut : ∀ x ∈ P, x ∣ 2^(8*d)+1 ↔ x ∈ roots P d := by
    intro x hx; simp [roots,hx]
  have rep := (s.piece (Nat.succ_pos _) part (show roots P d ⊆ P from filter_subset ..) cut).1
  have nd : ¬ 2 ∣ 2^(8*d)+1 := by
    have h : 2 ∣ 2^(8*d) := dvd_pow_self _ (by have := (seed ha hd).1; omega)
    omega
  rw [(s.sides ha hd).2.2,Nat.factorization_eq_zero_of_not_dvd nd,pow_zero,pow_one,one_mul] at rep
  exact rep

theorem physical_rule (s : System P a e) (ha : a%16=8) (hd : d ∣ a/8) (L : ℕ → List ℕ) :
    let M := ∑ y ∈ fibre P d, price (inputs P) L y
    8*d ≤ (M+9*e)*2^M := by
  let S := fibre P d
  let R := roots P d
  let I := inputs P
  have sub : S ⊆ P := filter_subset ..
  have rs : R ⊆ S := fun x h =>
    into_fibre (mem_filter.mp h).1 (.inl (mem_filter.mp h).2)
  have big (y : ℕ) (hy : y ∈ S) : 2 < y :=
    lt_of_le_of_ne (s.pr _ (sub hy)).1.two_le (s.pr _ (sub hy)).2.1.symm
  have inside (y : ℕ) (hy : y ∈ S) : I y ⊆ S := by
    intro x hx
    exact into_fibre (mem_filter.mp hx).1 (.inr ⟨y,hy,(mem_filter.mp hx).2⟩)
  have below : ∀ y ∈ S, ∀ x ∈ I y, x < y := by
    intro y hy x hx
    have xs := inside y hy hx
    obtain ⟨r,hr⟩ := (s.pr x (sub xs)).1.odd_of_ne_two (s.pr x (sub xs)).2.1
    obtain ⟨t,ht⟩ := (s.pr y (sub hy)).1.odd_of_ne_two (s.pr y (sub hy)).2.1
    have dv : x ∣ y+1 := (mem_filter.mp hx).2
    have le := Nat.le_of_dvd (Nat.succ_pos y) dv
    have ne : x ≠ y := by
      rintro rfl
      have := Nat.le_of_dvd (show 0<1 by decide) ((Nat.dvd_add_right (dvd_refl x)).mp dv)
      have := big _ xs
      omega
    omega
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(s.pr p m).1,(s.pr p m).2.1⟩
  obtain ⟨_,_,unique,no,_⟩ :=
    facts pr (prime_dvd_prime_pow (e:=e) (show Nat.Prime 257 by norm_num)) s.bal
  refine restriction L rs inside below ?_ ?_ ?_ (fun y hy => (s.pr y (sub hy)).1)
    (fun y hy => (s.row (sub hy)).1) (rooted s ha hd) (s.closed ha hd).2
  · intro x hx
    rcases source hx with h|⟨y,hy,dv⟩
    · exact .inl (mem_filter.mpr ⟨sub hx,h⟩)
    · exact .inr ⟨y,hy,mem_filter.mpr ⟨sub hx,dv⟩⟩
  · intro x hx y hy hm
    obtain ⟨xp,xd⟩ := mem_filter.mp hx
    obtain ⟨px,x2,xz⟩ := s.pr x xp
    exact no x px x2 (by simpa using xz) (xd.trans (seed ha hd).2.2) y (sub hy)
      (mem_filter.mp hm).2
  · intro x y z hy hz h1 h2
    obtain ⟨xp,xd⟩ := mem_filter.mp h1
    obtain ⟨px,x2,xz⟩ := s.pr x xp
    exact unique x px x2 (by simpa using xz) y (sub hy) z (sub hz) xd (mem_filter.mp h2).2

end ClipPhysical
open ClipPhysical PeriodPrice Finset

theorem ClipPhysical.same_price (P Q : Prop) (d d' : Decidable P) (e e' : Decidable Q) (j : ℕ) :
    @ite ℕ P d (@ite ℕ Q e 0 j) 1 = @ite ℕ P d' (@ite ℕ Q e' 0 j) 1 := by
  rw [Subsingleton.elim d d',Subsingleton.elim e e']

set_option maxRecDepth 3000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn hs ha d hd L
  have h := physical_rule (physical hn hs) ha hd L
  dsimp only [price, eligible, v, b, fibre, inputs, ordinary] at h ⊢
  convert h using 2 <;> congr 2 <;> funext y <;> apply same_price
