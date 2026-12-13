import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1_H2_R1

/-!
# Two primitive primes in every odd binary prime-power layer

The two Aurifeuillean factors of the new layer are coprime. Both exceed the
entire old layer. Consequently each shares a prime with the geometric
quotient, whose prime divisors have the required exact order.
-/

namespace TwinBinaryPrimeDivisors
open Finset
private theorem twin {q : ℕ} (hq : q.Prime) (big : 5<q) (i : ℕ) :
    ∃ p r : ℕ, p≠r ∧ p.Prime ∧ r.Prime ∧
      p ∣ 4^(q^(i+1))+1 ∧ r ∣ 4^(q^(i+1))+1 ∧
      orderOf (-4:ZMod p)=q^(i+1) ∧ orderOf (-4:ZMod r)=q^(i+1) := by
  classical
  let y : ℕ := 4^(q^i)
  have oddQ := hq.odd_of_ne_two (by omega)
  let D := (y^q+1)/(y+1)
  have mul : D*(y+1)=y^q+1 := Nat.div_mul_cancel (by simpa using oddQ.nat_add_dvd_pow_add_pow y 1)
  have link : 4^(q^(i+1))=y^q := by rw [pow_succ,pow_mul]
  have fresh {p : ℕ} (hp : p.Prime) (hd : p∣D) : ¬ p ∣ y+1 := by
    intro old
    have sumEq : (D:ℤ) = ∑ j ∈ range q, (-(y:ℤ))^j := by
      have geom := geom_sum_mul (-(y:ℤ)) q
      rw [oddQ.neg_pow] at geom
      have castMul : (D:ℤ)*((y:ℤ)+1)=(y:ℤ)^q+1 := by exact_mod_cast mul
      apply mul_right_cancel₀ (by positivity : (y:ℤ)+1≠0)
      linear_combination castMul + geom
    have geom := congrArg (fun z : ℤ => (z:ZMod p)) sumEq
    push_cast at geom
    have oldz := (ZMod.natCast_eq_zero_iff (y+1) p).mpr old
    have negy : -(y:ZMod p)=1 := by push_cast at oldz; linear_combination -oldz
    have dz := (ZMod.natCast_eq_zero_iff D p).mpr hd
    rw [geom,negy] at dz
    simp at dz
    have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp dz)
    subst p
    let _ : Fact q.Prime := ⟨hq⟩
    have bad : (5:ZMod q)=0 := by
      push_cast at oldz
      have yy : (y:ZMod q)=4 := by simp [y,ZMod.pow_card_pow]
      rw [yy] at oldz
      exact_mod_cast oldz
    have dq := (ZMod.natCast_eq_zero_iff 5 q).mp bad
    exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by decide) dq)

  have powerOrder {p : ℕ} (hseed : p ∣ 4^(q^(i+1))+1) (fr : ¬p∣y+1) :
      orderOf (-4:ZMod p)=q^(i+1) := by
    have test (k : ℕ) : (-4:ZMod p)^(q^k)=1 ↔ p∣4^(q^k)+1 := by
      rw [(show Odd (q^k) from oddQ.pow).neg_pow,←ZMod.natCast_eq_zero_iff]
      push_cast
      constructor <;> intro h <;> linear_combination -h
    exact Nat.eq_prime_pow_of_dvd_least_prime_pow hq
      (fun h => fr ((test i).mp (orderOf_dvd_iff_pow_eq_one.mp h)))
      (orderOf_dvd_iff_pow_eq_one.mpr ((test (i+1)).mpr hseed))
  obtain ⟨k,hk⟩ := oddQ.pow (n:=i+1)
  have havePower : q^(i+1)=2*k+1 := by omega
  have qi := pow_pos hq.pos i
  have growth : 2*(q^i)<k := by
    have h := Nat.mul_le_mul_left (q^i) (show 6≤q by omega)
    rw [←pow_succ] at h
    omega
  let u := 2^k
  obtain ⟨v,hv⟩ : ∃ v : ℕ, u=v+1 := ⟨u-1,by have h : 0 < u := pow_pos (by decide) _; omega⟩
  have y_lt : y < u := by
    change 4^(q^i)<2^k
    rw [show 4=(2:ℕ)^2 by decide,←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) growth
  have y_pos : 0<y := pow_pos (by decide) _
  let L := 2*v*v+2*v+1
  let R := 2*v*v+6*v+5
  have leftBig : y+1<L := by dsimp [L]; nlinarith only [y_lt,hv,y_pos,Nat.zero_le (v*v)]
  have rightBig : y+1<R := by dsimp [L,R] at *; omega
  have pair : 4^(q^(i+1))+1=L*R := by
    have factorPower : (4:ℕ)^(2*k+1)=4*(2^k)^4 := calc
      4^(2*k+1) = 2^(2*(2*k+1)) := by rw [pow_mul]; norm_num
      _ = 2^(4*k+2) := by congr 1; omega
      _ = 4*(2^k)^4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.two_pow_four_mul_add_two k
    rw [havePower,factorPower]
    change 4*u^4+1=L*R
    rw [hv]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.aurif_identity v
  have get (c : ℕ) (large : y+1<c) (dvd : c∣4^(q^(i+1))+1) :
      ∃ p : ℕ, p.Prime ∧ p∣c ∧ p∣4^(q^(i+1))+1 ∧ orderOf (-4:ZMod p)=q^(i+1) := by
    have mdiv : c∣D*(y+1) := by rwa [mul,←link]
    have nocop : ¬ c.Coprime D := by
      intro cop
      exact (Nat.not_le_of_gt large) (Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left mdiv))
    obtain ⟨p,hp,pC,pD⟩ := Nat.Prime.not_coprime_iff_dvd.mp nocop
    have pSeed := pC.trans dvd
    exact ⟨p,hp,pC,pSeed,powerOrder pSeed (fresh hp pD)⟩
  obtain ⟨p,hp,pL,pSeed,oP⟩ := get L leftBig (pair ▸ dvd_mul_right L R)
  obtain ⟨r,hr,rR,rSeed,oR⟩ := get R rightBig (pair ▸ dvd_mul_left R L)
  refine ⟨p,r,?_,hp,hr,pSeed,rSeed,oP,oR⟩
  rintro rfl
  have diff : p ∣ 4*2^k := by
    have eq : R=L+4*2^k := by change R=L+4*u; rw [hv]; dsimp [L,R]; ring
    rw [eq] at rR
    exact (Nat.dvd_add_iff_right pL).mpr rR
  have two : p∣2 := by
    have d : p∣2^(2+k) := by simpa [pow_add] using diff
    exact hp.dvd_of_dvd_pow d
  have pEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two
  subst p
  have eq : L=2*(v*v+v)+1 := by dsimp [L]; ring
  rw [eq] at pL
  omega

end TwinBinaryPrimeDivisors

open TwinBinaryPrimeDivisors in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1_H2_R1.H1 := fun _ hq big i => twin hq big i
