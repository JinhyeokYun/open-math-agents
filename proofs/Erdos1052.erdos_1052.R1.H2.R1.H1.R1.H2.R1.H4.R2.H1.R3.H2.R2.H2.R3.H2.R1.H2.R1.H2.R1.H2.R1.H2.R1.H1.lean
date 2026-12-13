import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Rotating a sum of k powers modulo 2^m-1 shows that a positive
multiple needs at least m terms. We use m = 257 and certify its
Mersenne factorization by a modular Lucas test. The ceiling
recurrence first forces 257 to divide the period, then forces
the offset to contain all three prime factors of 2^257-1.
The modular Lucas helper follows our BinaryDiagcert. The orbit
translation, prime-power lifting and path conversion use the
corresponding arguments of our preceding RigidPeriod step.
-/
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

section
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

end

theorem no_sparse_four {a b g W B : ℕ} (hw : W ≠ 0) (h : g ∣ 2^W-1)
    (cop : g.Coprime a) (off : b*g = a*(2^W-1))
    (base : 257 ≤ B)
    (cap : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ 2^257-1 → p ≤ B)
    (L : List ℕ) (sum : mass L = b) (few : L.length < 257) (pos : 0 < b)
    (f : ℕ → ℕ) (prime : ∀ i < 2*B, (f i).Prime)
    (inc : ∀ i j : ℕ, i < j → j < 2*B → f i < f j)
    (jump : ∀ i : ℕ, i+1 < 2*B → f (i+1)+b = 2^W*f i) :
    ¬257 ∣ g := by
  intro bad
  have shift (p : ℕ) (pp : p.Prime) (pg : p ∣ g) (le : p ≤ B) : p ∣ b :=
    translational pp (pg.trans h) f (fun i hi => prime i (by omega))
      (fun i j lt hj => inc i j lt (by omega)) (fun i hi => jump i (by omega))
  have pp : Nat.Prime 257 := by decide +kernel
  have pb := shift 257 pp bad base
  have aa : 257^2 ∣ 2^W-1 := by
    apply ((cop.coprime_dvd_left bad).pow_left 2).dvd_of_dvd_mul_left
    rw [←off,pow_two]
    exact Nat.mul_dvd_mul pb bad
  have dw : 257 ∣ W := by
    by_contra nw
    exact (by decide +kernel : ¬ (257:ℕ)^2 ∣ 2^(257-1)-1)
      (wieferich pp (by decide) hw aa nw)
  have sub : 2^257-1 ∣ 2^W-1 := by
    obtain ⟨t,ht⟩ := dw
    rw [ht,pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow ((2:ℕ)^257) 1 t
  have div : 2^257-1 ∣ b := by
    apply mersenne
    intro p hp dp
    by_cases pg : p ∣ g
    · exact shift p hp pg (cap p hp pg dp)
    · have d : p ∣ b*g := by rw [off]; exact dvd_mul_of_dvd_right (dp.trans sub) _
      exact (hp.dvd_mul.mp d).resolve_right pg
  rw [←sum] at div pos
  exact (not_le_of_gt few) (weight (by decide : 0 < 257) L pos div)

theorem forced {P : Finset ℕ} {z K : ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (supply : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 257 → ∀ p ∈ P, t ∣ p+1 → t ∈ P)
    (start : z ∈ P) (big : 257*2^K < z)
    (bad : ∃ k ≤ K, ∃ x : ℕ, Odd x ∧ z ≤ 2^k*x ∧ 2^k*x < z + 2^k ∧ ¬x.Prime) :
    ∃ y ∈ P, ∃ x : ℕ,
      Relation.ReflTransGen (fun i j : ℕ => i ∈ P ∧ j ∈ P ∧ j ∣ i+1) z y ∧
      Odd x ∧ (∃ v : ℕ, y+1=2^v*x) ∧ 257 < x ∧ z ≤ 2^K*x ∧ ¬x.Prime := by
  let good := fun x : ℕ => x ∈ P ∧
    Relation.ReflTransGen (fun i j : ℕ => i ∈ P ∧ j ∈ P ∧ j ∣ i+1) z x
  let pending := fun x : ℕ => ∃ y v : ℕ, good y ∧ y+1=2^v*x
  by_contra no
  have settle (k : ℕ) (hk : k ≤ K) (x : ℕ) (lo : z ≤ 2^k*x)
      (odd : Odd x) (h : good x ∨ pending x) : good x := by
    rcases h with gx | ⟨y,v,gy,eq⟩
    · exact gx
    have le := lo.trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) hk))
    have gt : 257 < x := by
      by_contra! small
      have m := Nat.mul_le_mul_left (2^K) small
      rw [mul_comm (2^K) 257] at m
      omega
    have px : x.Prime := by
      by_contra nx
      exact no ⟨y,gy.1,x,gy.2,odd,⟨v,eq⟩,gt,le,nx⟩
    have div : x ∣ y+1 := ⟨2^v,eq.trans (mul_comm ..)⟩
    have hx := supply x px (by omega) (by omega) y gy.1 div
    exact ⟨hx,gy.2.tail ⟨gy.1,hx,div⟩⟩
  have step (k : ℕ) : k ≤ K → ∀ x : ℕ, z ≤ 2^k*x → 2^k*x < z + 2^k →
      good x ∨ pending x := by
    induction k with
    | zero =>
      intro _ x lo hi
      simp only [pow_zero,one_mul] at lo hi
      have h : x = z := by omega
      subst x
      exact .inl ⟨start,.refl⟩
    | succ k ih =>
      intro hk x lo hi
      rw [pow_succ,mul_assoc] at lo hi
      have kp : k ≤ K := by omega
      by_cases small : 2^k*(2*x) < z+2^k
      · rcases ih kp (2*x) lo small with g | ⟨y,v,gy,eq⟩
        · obtain ⟨px,nx⟩ := pr _ g.1
          obtain ⟨w,hw⟩ := px.odd_of_ne_two nx
          omega
        · exact .inr ⟨y,v+1,gy,by rw [eq,pow_succ,mul_assoc]⟩
      · have pos : 0 < x := by
          by_contra! h
          rw [show x=0 by omega,mul_zero,mul_zero] at lo
          omega
        let y := 2*x-1
        have ey : y+1=2*x := by unfold y;omega
        have m : 2^k*y + 2^k = 2^k*(2*x) := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,ey]
        have yl : z ≤ 2^k*y := by omega
        have yh : 2^k*y < z+2^k := by omega
        have gy := settle k kp y yl ⟨x-1,by omega⟩ (ih kp y yl yh)
        exact .inr ⟨y,1,gy,by simpa using ey⟩
  obtain ⟨k,hk,x,odd,lo,hi,nx⟩ := bad
  exact nx (pr x (settle k hk x lo odd (step k hk x lo hi)).1).1

theorem sparse_ceiling {B g W a b z t : ℕ}
    (hg : g ≠ 0) (hw : W ≠ 0) (h : g ∣ 2^W - 1)
    (cop : g.Coprime a) (off : b*g = a*(2^W-1)) (oa : Odd a) (ag : a < g)
    (base : 257 ≤ B) (cap : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ 2^257-1 → p ≤ B)
    (L : List ℕ) (sum : Sparse257.mass L = b) (few : L.length < 257)
    (bad : 257 ∣ g) (pos : 0 < t)
    (eq : g*z = a+2^(W*(2*B))*t) :
    ∃ k ≤ W*(2*B), ∃ x : ℕ, Odd x ∧ z ≤ 2^k*x ∧ 2^k*x < z+2^k ∧ ¬x.Prime := by
  let m : ℕ := 2^W
  have pm : 1 < m := Nat.one_lt_two_pow hw
  have mp : 0 < m := by omega
  have gp : 0 < g := by omega
  rw [pow_mul] at eq
  change g*z = a+m^(2*B)*t at eq
  have md : m ≡ 1 [MOD g] := by
    have d := (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
    rw [Nat.sub_add_cancel (show 1 ≤ 2^W from pm.le),zero_add] at d
    exact d
  have md' (i : ℕ) : a + m^i*t ≡ a+t [MOD g] := by
    simpa only [one_pow,one_mul] using ((md.pow i).mul_right t).add_left a
  have dg : a+t ≡ 0 [MOD g] :=
    (md' (2*B)).symm.trans (Nat.modEq_zero_iff_dvd.mpr ⟨z,eq.symm⟩)
  let f := fun i : ℕ => (a+m^(i+1)*t)/g
  have val (i : ℕ) : g * f i = a + m^(i+1)*t :=
    Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp ((md' (i+1)).trans dg))
  have inc (i j : ℕ) (ij : i < j) (_ : j < 2*B) : f i < f j := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [val,val]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right pm (by omega)) pos) _
  have step (i : ℕ) (_ : i+1 < 2*B) : f (i+1)+b = 2^W*f i := by
    apply Nat.eq_of_mul_eq_mul_left gp
    change g*(f (i+1)+b) = g*(m*f i)
    rw [mul_add,val,mul_left_comm g m,val,mul_comm g b,off,pow_succ m (i+1)]
    change a+m^(i+1)*m*t+a*(m-1) = m*(a+m^(i+1)*t)
    have hm := congrArg (fun x : ℕ => a*x) (Nat.sub_add_cancel pm.le)
    rw [mul_add,mul_one] at hm
    rw [mul_add m,mul_comm m a,←hm]
    ring
  by_contra impossible
  have bp : 0 < b := by
    have ap : 0 < a := by rcases oa with ⟨u,hu⟩; omega
    have hp : 0 < b*g := by rw [off]; exact Nat.mul_pos ap (Nat.sub_pos_of_lt pm)
    exact Nat.pos_of_mul_pos_right hp
  refine Sparse257.no_sparse_four hw h cop off base cap L sum few bp f ?_ inc step bad
  intro i hi
  by_contra np
  let j := 2*B-(i+1)
  have len : 2*B = j+(i+1) := by unfold j; omega
  have ee : g*z = a + m^j*(m^(i+1)*t) := by
    rw [eq,len,pow_add,mul_assoc]
  have id : g*(m^j*f i)+a = g*z+m^j*a := by
    rw [mul_left_comm g (m^j),val,ee]
    ring
  have po : 0 < m^j := Nat.pow_pos mp
  have le : z ≤ m^j*f i := by
    apply Nat.le_of_mul_le_mul_left _ gp
    have u : a ≤ m^j*a := Nat.le_mul_of_pos_left _ po
    omega
  have lt : m^j*f i < z+m^j := by
    have u := Nat.mul_lt_mul_of_pos_left ag po
    rw [mul_comm (m^j) g] at u
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [mul_add]
    omega
  have odd : Odd (f i) := by
    have ev : 2 ∣ m^(i+1)*t := dvd_mul_of_dvd_left
      (dvd_pow (dvd_pow_self 2 hw) (by omega)) t
    have e := val i
    rcases oa with ⟨u,eu⟩
    by_contra no
    have ft : 2 ∣ f i := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no)
    have ff := dvd_mul_of_dvd_right ft g
    omega
  apply impossible
  refine ⟨W*j,Nat.mul_le_mul_left _ (by omega),f i,odd,?_,?_,np⟩ <;> rw [pow_mul]
  · exact le
  · exact lt

end Sparse257

open Sparse257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hs _P _path z hz B g W a t bad hg hw h cop oa ag base cap L off few pos eq big
  let P := (n.primeFactors.erase 2).erase 257
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    obtain ⟨u,v⟩ := mem_erase.mp hp
    obtain ⟨d,e⟩ := mem_erase.mp v
    exact ⟨(Nat.mem_primeFactors.mp e).1,d,u⟩
  have pz : Nat.Prime 257 := by norm_num
  have sets : P = (n.primeFactors.erase 2).filter (fun u => u ∉ ({257}:Finset ℕ)) := by
    ext u; simp only [P,mem_erase,mem_filter,mem_singleton]; exact and_comm
  obtain ⟨hnz,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨pz,hnz,hn.2.ne'⟩) (by norm_num) simple
  rw [←sets] at bal
  have raw : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(pr p m).1,(pr p m).2.1⟩
  obtain ⟨supply,_⟩ := facts raw (prime_dvd_prime_pow (e:=n.factorization 257) pz) bal
  exact Sparse257.forced raw (fun u pu nu nz =>
    supply u pu nu (by simpa only [mem_singleton] using nz)) hz big
    (Sparse257.sparse_ceiling hg hw h cop off oa ag base cap L rfl few bad pos eq)
