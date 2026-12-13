import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3

-- Credit: @JinhyeokYun
/-!
Start from two separate ordinary factors of the seed quotient, with
remaining cofactor 1 modulo 2^51. This includes every two-factor
quotient. The conclusion forces a further split inside one of the two
trees, in its leading 51 binary positions. The earlier R2 by @ryouiki
allows the initial pair of ordinary factors as an alternative by itself.
We reuse its prime_factor_order proof for the orders of the roots.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1
open Finset Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 11*2^51 < q → 11*2^51 < r →
    q%16 = 1 → r%16 = 1 → 257*q*r ≡ 1 [MOD 2^51] →
    ∃ z ∈ ({q,r} : Finset ℕ), ∃ y x : ℕ,
      Relation.ReflTransGen (fun p t : ℕ => p.Prime ∧ Odd t ∧ ∃ v : ℕ, p+1 = 2^v*t) z y ∧
      y.Prime ∧ Odd x ∧ (∃ v : ℕ, y+1 = 2^v*x) ∧ z ≤ 2^51*x ∧ ¬x.Prime

def H2 : Prop :=
  ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 8 → 1 < d →
      let P := (n.primeFactors.erase 2).erase 257
      let T := P.filter fun q => ∃ r ∈ P, r ∣ 2^(8*d)+1 ∧
        Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r q
      let K := 1 + ∑ q ∈ T, (q+1).factorization 257
      9 ≤ K ∧ K ≤ n.factorization 257 ∧ K < d ∧
        ∀ j : ℕ, 2^j ≤ 257^K → 257^K < 2^(j+1) →
          let R := (257:ℚ)^K/2^j
          ¬ ((257/256 ≤ R ∧ R ≤ (257/256)^2) ∨ ((257/256)^3 ≤ R ∧ R ≤ (257/256)^8))) →
    ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    (∀ q ∈ P, ∀ r ∈ P, q ≠ r → ∀ c : ℕ,
      257*q*r*c = 256^l+1 → c%2^51=1 →
      ∃ z ∈ ({q,r} : Finset ℕ), ∃ y ∈ P, ∃ x : ℕ,
        Relation.ReflTransGen (fun p t : ℕ => p ∈ P ∧ t ∈ P ∧ t ∣ p+1) z y ∧
        Odd x ∧ (∃ v : ℕ, y+1 = 2^v*x) ∧ 257 < x ∧ z ≤ 2^51*x ∧ ¬x.Prime) →
    l ≤ L

theorem prime_factor_order {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hne : r ≠ 257)
    (hd : r ∣ 256^l+1) : orderOf (2 : ZMod r) = 16*l ∧ 16*l ∣ r-1 := by
  have hlpos := hl.pos
  have hlarge : 2 < r := by
    by_contra! h
    have : r = 2 := le_antisymm h hr.two_le
    subst r
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne'
    rw [pow_succ] at hd
    omega
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (2 < r) := ⟨hlarge⟩
  let x : ZMod r := 2
  have hcast := (ZMod.natCast_eq_zero_iff (256^l+1) r).mpr hd
  push_cast at hcast
  have hneg : (256 : ZMod r)^l = -1 := add_eq_zero_iff_eq_neg.mp hcast
  have hx8 : x^8 = 256 := by norm_num [x]
  have h8 : (x^l)^8 = -1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, hx8]
    exact hneg
  have h16 : (x^l)^16 = 1 := by
    rw [show (16 : ℕ) = 8*2 by decide, pow_mul, h8]
    norm_num
  have hord : orderOf (x^l) = 16 :=
    orderOf_eq_prime_pow (p := 2) (n := 3) (h8 ▸ ZMod.neg_one_ne_one) h16
  have hd₁ : 16 ∣ orderOf x := hord ▸ (orderOf_pow_dvd (x := x) l)
  have hd₂ : orderOf x ∣ 16*l := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, h16]
  obtain ⟨k, hk⟩ := hd₁
  have hkdiv : k ∣ l := by
    rw [hk] at hd₂
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) hd₂
  have hnot : k ≠ 1 := by
    intro hk1
    have hp16 := pow_orderOf_eq_one x
    rw [hk, hk1, mul_one] at hp16
    have hs : (256 : ZMod r)^2 = 1 := by
      rw [←hx8, ←pow_mul]
      exact hp16
    rcases sq_eq_one_iff.mp hs with h | h
    · rw [h, one_pow] at hneg
      exact ZMod.neg_one_ne_one hneg.symm
    · have hzero : ((257 : ℕ) : ZMod r) = 0 := by
        calc
          ((257 : ℕ) : ZMod r) = (256 : ZMod r)+1 := by norm_num
          _ = 0 := by rw [h]; simp
      have hdr := (ZMod.natCast_eq_zero_iff 257 r).mp hzero
      exact hne ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257)).mp hdr)
  have horder : orderOf x = 16*l := hk.trans (by rw [((Nat.dvd_prime hl).mp hkdiv).resolve_left hnot])
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hlpos.ne', zero_pow (by decide : 16 ≠ 0)] at h16
    exact zero_ne_one h16
  exact ⟨horder, horder ▸ ZMod.orderOf_dvd_card_sub_one hx⟩

private theorem physical_path {P : Finset ℕ} {z y : ℕ}
    (start : z ∈ P)
    (supply : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 257 → ∀ p ∈ P, t ∣ p+1 → t ∈ P)
    (path : Relation.ReflTransGen (fun p t : ℕ => p.Prime ∧ Odd t ∧ ∃ v : ℕ, p+1 = 2^v*t) z y)
    (pr : y.Prime) (lt : 257 < y) :
    y ∈ P ∧ Relation.ReflTransGen (fun p t : ℕ => p ∈ P ∧ t ∈ P ∧ t ∣ p+1) z y := by
  induction path with
  | refl => exact ⟨start,.refl⟩
  | @tail p t _ edge ih =>
    obtain ⟨pp,ot,v,eq⟩ := edge
    have dvd : t ∣ p+1 := ⟨2^v,by rw [eq,mul_comm]⟩
    have sz := Nat.le_of_dvd (Nat.succ_pos _) dvd
    have op := pp.odd_of_ne_two (by omega)
    obtain ⟨a,ea⟩ := ot
    obtain ⟨b,eb⟩ := op
    obtain ⟨pm,prev⟩ := ih pp (by omega)
    have tm := supply t pr (by omega) (by omega) _ pm dvd
    exact ⟨tm,prev.tail ⟨pm,tm,dvd⟩⟩

private theorem bound_root {l q : ℕ} (hl : l.Prime) (big : 2^60 < l) (pr : q.Prime)
    (ne : q ≠ 257) (dv : q ∣ 256^l+1) : 257*2^51 < q ∧ q%16 = 1 := by
  have div := (prime_factor_order hl pr ne dv).2
  have pos := pr.two_le
  have low := Nat.le_of_dvd (show 0 < q-1 by omega) div
  have d : 16 ∣ q-1 := dvd_trans (dvd_mul_right 16 l) div
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3.H2 := by
  intro fg g E
  obtain ⟨L,hL⟩ := g E
  refine ⟨max L (2^60), ?_⟩
  intro n hn hs ha even low price l hl hd
  by_cases small : l ≤ 2^60
  · exact small.trans (le_max_right ..)
  have high : 2^60 < l := by omega
  refine le_trans (hL n hn hs ha even low price l hl hd ?_) (le_max_left ..)
  let P := (n.primeFactors.erase 2).erase 257
  intro q hq r hr _ c eq hc
  have pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    obtain ⟨a,b⟩ := mem_erase.mp hp
    obtain ⟨d,e⟩ := mem_erase.mp b
    exact ⟨(Nat.mem_primeFactors.mp e).1,d,a⟩
  have pq := pr _ hq
  have pp := pr _ hr
  obtain ⟨qb,qm⟩ := bound_root hl high pq.1 pq.2.2 (by
    rw [←eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  obtain ⟨rb,rm⟩ := bound_root hl high pp.1 pp.2.2 (by
    rw [←eq]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have mod : 257*q*r ≡ 1 [MOD 2^51] := by
    have h : c ≡ 1 [MOD 2^51] := hc
    have hv : 2^51 ∣ 256^l := by
      rw [show (256:ℕ) = 2^8 by decide,←pow_mul]
      exact pow_dvd_pow _ (by omega)
    have m := h.mul_left (257*q*r)
    rw [eq,mul_one] at m
    exact m.symm.trans (by simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hv).add_right 1)
  obtain ⟨z,hz,y,x,path,py,ox,⟨v,hv⟩,zx,npx⟩ :=
    fg q r pq.1 pp.1 (by omega) (by omega) qm rm mod
  have start : z ∈ P := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have xl : 257 < x := by
    simp only [mem_insert,mem_singleton] at hz
    omega
  have yl : 257 < y := by
    have le := Nat.le_of_dvd (Nat.succ_pos y) (show x ∣ y+1 by rw [hv]; exact dvd_mul_left ..)
    obtain ⟨u,hu⟩ := ox
    omega
  have pz : Nat.Prime 257 := by norm_num
  have sets : P = (n.primeFactors.erase 2).filter (fun u => u ∉ ({257}:Finset ℕ)) := by
    ext u; simp only [P,mem_erase,mem_filter,mem_singleton]; exact and_comm
  obtain ⟨hnz,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨pz,hnz,hn.2.ne'⟩) (by norm_num) simple
  rw [←sets] at bal
  have raw : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p m => ⟨(pr p m).1,(pr p m).2.1⟩
  obtain ⟨supply,_⟩ := facts raw (prime_dvd_prime_pow (e:=n.factorization 257) pz) bal
  obtain ⟨ym,reach⟩ := physical_path start (fun t pt nt nz =>
    supply t pt nt (by simpa only [mem_singleton] using nz)) path py yl
  exact ⟨z,hz,y,ym,x,reach,ox,⟨v,hv⟩,xl,zx,npx⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1
