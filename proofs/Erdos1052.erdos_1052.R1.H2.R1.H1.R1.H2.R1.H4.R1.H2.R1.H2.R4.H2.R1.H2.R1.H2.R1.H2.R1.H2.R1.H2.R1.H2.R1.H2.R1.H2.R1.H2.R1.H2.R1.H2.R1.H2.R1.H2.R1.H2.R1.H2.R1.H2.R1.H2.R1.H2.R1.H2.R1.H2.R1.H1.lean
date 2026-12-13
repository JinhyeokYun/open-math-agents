import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/- A common finite-field obstruction for the two physical exponents. -/

namespace ForbiddenOrders1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one five_dvd_two_pow_add_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem lift {q z d e : ℕ} (src : q ∣ z^(2*d)+1) (form : e%4=2)
    (dd : d ∣ e/2) : q ∣ z^e+1 := by
  obtain ⟨k,rep⟩ := dd
  have ko : Odd k := (Nat.odd_mul.mp (show Odd (d*k) by
    rw [←rep]
    exact Nat.odd_iff.mpr (by omega))).2
  have exp : e=(2*d)*k := by rw [Nat.mul_assoc,←rep]; omega
  have inc : z^(2*d)+1 ∣ z^e+1 := by
    rw [exp,pow_mul z (2*d) k]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (z^(2*d)) 1
  exact src.trans inc

private theorem divide {d q h z : ℕ} [Fact q.Prime] (shape : q = 4*h*d+1)
    (nz : (z : ZMod q) ≠ 0) (ns : ¬IsSquare (z : ZMod q))
    (root : ∃ w : ZMod q, w^h=z) : q ∣ z^(2*d)+1 := by
  obtain ⟨w,hw⟩ := root
  have hn : h ≠ 0 := by
    intro e
    have qp := (Fact.out : q.Prime).one_lt
    simp [e] at shape
    omega
  have wn : w ≠ 0 := by
    intro e
    apply nz
    rw [←hw,e,zero_pow hn]
  have sq : ((z : ZMod q)^(2*d))^2=1 := by
    rw [←hw,←pow_mul,←pow_mul,show h*(2*d*2)=q-1 by rw [shape,Nat.add_sub_cancel];ring]
    simpa using FiniteField.pow_card_sub_one_eq_one w wn
  have ne : (z : ZMod q)^(2*d) ≠ 1 := by
    intro e
    apply ns
    apply (ZMod.euler_criterion q nz).mpr
    have s : q/2=2*d*h := by
      rw [show q=2*(2*d*h)+1 by rw [shape];ring]
      omega
    rw [s,pow_mul,e,one_pow]
  have neg := (sq_eq_one_iff.mp sq).resolve_left ne
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [neg,neg_add_cancel]

private theorem forbid_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) (qp : q.Prime) (size : 11<q) (five : 5 ∣ q+1) :
    ¬q ∣ 2^padicValNat 2 n+1 ∧ ¬q ∣ 11^(n.factorization 11)+1 := by
  have neq : q ≠ 2 := by omega
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have m11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩
  obtain ⟨pp,bal⟩ := kernel_balance_one hn m11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  have own := facts pp
    (prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)) bal
  have stop := own.2.2.2.1 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha) q
  have n11 : q ∉ ({11} : Finset ℕ) := fun e => (ne_of_gt size) (Finset.mem_singleton.mp e)
  constructor
  · exact fun e => stop (own.2.1 q qp neq n11 e) five
  · intro e
    rw [Nat.add_comm _ 1] at e
    exact stop (own.2.2.2.2.2.2.1 q qp neq n11 e) five

theorem physical {n d q h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) (hb : n.factorization 11 % 4 = 2)
    (qp : q.Prime) (shape : q=4*h*d+1) (two : q%8=5)
    (eleven : q%11=10) (five : 5 ∣ q+1)
    (root2 : ∃ w : ZMod q, w^h=2) (root11 : ∃ w : ZMod q, w^h=11) :
    ¬d ∣ padicValNat 2 n / 2 ∧ ¬d ∣ n.factorization 11 / 2 := by
  let _ : Fact q.Prime := ⟨qp⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have size : 11<q := by omega
  have n2 : ¬IsSquare (2:ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : q≠2)]
    omega
  have n11 : ¬IsSquare ((11:ℕ):ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=11) (by omega)
      (by decide),←ZMod.natCast_mod q 11,eleven]
    decide +kernel
  have nonzero (z:ℕ) (zp:0<z) (zq:z<q) : (z:ZMod q) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt zp zq ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have a := divide (z:=2) shape (nonzero _ (by decide) (by omega))
    (by simpa using n2) (by simpa using root2)
  have b := divide (z:=11) shape (nonzero _ (by decide) size)
    n11 (by simpa using root11)
  have stop := forbid_seed hn hu ha qp size five
  exact ⟨fun e => stop.1 (lift a ha e), fun e => stop.2 (lift b hb e)⟩

end ForbiddenOrders1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n d q h
  exact ForbiddenOrders1052.physical (n:=n) (d:=d) (q:=q) (h:=h)
