import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/- Joint closure of ordinary primes and two divisor layers. -/

namespace OrderClosure
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def ordinary (p : ℕ) := p.Prime ∧ p ≠ 2 ∧ p ≠ 11

def bulk (n : ℕ) := (n.primeFactors.erase 2).erase 11

theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) :
    let a := padicValNat 2 n
    let b := n.factorization 11
    (2^a+1)*(11^b+1)*(∏ p∈bulk n,(p+1)) = 2*n ∧
    2^(a+1)*11^b*(∏ p∈bulk n,p) = 2*n := by
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have d2 := two_dvd_of_isUnitaryPerfect hn
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩
  have m11 := mem_erase.mpr ⟨(by decide : (11:ℕ)≠2),
    Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩⟩
  have u := prod_eq_two_mul hn
  have v := prod_primeFactors_pow_self hn.2.ne'
  rw [← mul_prod_erase _ _ m2,← mul_prod_erase _ _ m11,
      Nat.factorization_def n Nat.prime_two] at u v
  have one (q) (hq:q∈bulk n) : n.factorization q = 1 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hq
    exact simple q (mem_of_mem_erase h) (ne_of_mem_erase h) ne
  have oneU : (∏ q∈bulk n,(1+q^n.factorization q)) = ∏ q∈bulk n,(q+1) :=
    prod_congr rfl (fun q h => by rw [one q h,pow_one,add_comm])
  have oneV : (∏ q∈bulk n,q^n.factorization q) = ∏ q∈bulk n,q :=
    prod_congr rfl (fun q h => by rw [one q h,pow_one])
  unfold bulk at oneU oneV
  rw [oneU] at u
  rw [oneV] at v
  dsimp only
  unfold bulk
  constructor
  · rw [←u];ring
  · rw [pow_succ]
    exact (by nlinarith only [v])

theorem close {n A B : ℕ} (P:Finset ℕ)
    (all:∀ x:ℕ,ordinary x → x∣n → x∈P)
    (pp:∀ x∈P,0<x)
    (supply:A*(∏ p∈P,(p+1))=2*n)
    (total:B*(∏ p∈P,p)=2*n)
    (S:Finset ℕ) (tested:∀ q∈S, ordinary q ∧ q∣A*(∏ p∈S,(p+1))) :
    A*(∏ p∈S,(p+1)) ∣ 2*n ∧ A*(∏ p∈S,(p+1)) ≤ B*(∏ p∈S,p) := by
  have sub : S⊆P := by
    by_contra h
    obtain ⟨q,hq,mx⟩ := exists_max_image (S \ P) id (sdiff_nonempty.mpr h)
    obtain ⟨sq,miss⟩ := mem_sdiff.mp hq
    obtain ⟨oq,d⟩ := tested q sq
    suffices q∣A*(∏ p∈P,(p+1)) by
      rw [supply] at this
      exact miss (all q oq ((oq.1.dvd_mul.mp this).resolve_left
        (fun bad => oq.2.1 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_two).mp bad))))
    rcases oq.1.dvd_mul.mp d with da|db
    · exact dvd_mul_of_dvd_left da _
    obtain ⟨p,sp,hp⟩ := (Prime.dvd_finsetProd_iff oq.1.prime _).mp db
    have pm : p∈P := by
      by_contra no
      have low : p≤q := mx p (mem_sdiff.mpr ⟨sp,no⟩)
      have o := (tested p sp).1
      have high := two_mul_le oq.1 oq.2.1 o.1 o.2.1 hp
      have big := oq.1.two_le
      omega
    exact dvd_mul_of_dvd_right (hp.trans (dvd_prod_of_mem (fun p => p+1) pm)) _
  constructor
  · rw [←supply]
    exact mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ sub)
  · have extra : (∏ p∈P \ S,p) ≤ ∏ p∈P \ S,(p+1) :=
      prod_le_prod' (fun p _ => Nat.le_succ p)
    have pos : 0<∏ p∈P \ S,p :=
      prod_pos (fun p hp => pp p (mem_sdiff.mp hp).1)
    apply le_of_mul_le_mul_right _ pos
    calc
      _ ≤ A*(∏ p∈S,(p+1))*(∏ p∈P \ S,(p+1)) := Nat.mul_le_mul_left _ extra
      _ = 2*n := by rw [mul_assoc,←prod_union disjoint_sdiff_self_right,union_sdiff_of_subset sub,supply]
      _ = _ := by rw [mul_assoc B,←prod_union disjoint_sdiff_self_right,union_sdiff_of_subset sub,total]

theorem layer {d a : ℕ} (z : ℕ) (ha:a%4=2) (da:d∣a/2) :
    (z^2)^d+1 ∣ z^a+1 := by
  obtain ⟨k,rep⟩ := da
  have ko := (Nat.odd_mul.mp (show Odd (d*k) by
    rw [←rep]
    exact Nat.odd_iff.mpr (by omega))).2
  have exp : a=(2*d)*k := by rw [Nat.mul_assoc,←rep]; omega
  rw [exp,←pow_mul,pow_mul z (2*d) k]
  simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (z^(2*d)) 1

theorem physical :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p : ℕ,p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11) →
  let a:=padicValNat 2 n
  let b:=n.factorization 11
  let O (x:ℕ):=x.Prime∧x≠2∧x≠11
  a%4=2→b%4=2→∀ d e:ℕ,d∣a/2→e∣b/2→∀ S:Finset ℕ,
  let Z:=∏ p∈S,(p+1)
  let Y:=(4^d+1)*(121^e+1)*Z
  let U:=(2^a+1)*(11^b+1)*Z
  (∀ q∈S,O q∧q∣Y)→
  U∣2*n ∧ U≤2^(a+1)*11^b*(∏ q∈S,q) ∧
  ∀ r:ℕ,O r→¬r^2∣Y := by
  intro n hn hu a b O ha hb d e da eb S Z Y U valid
  obtain ⟨lhs,rhs⟩ := supply hn hu
  have inc : Y∣U := mul_dvd_mul (mul_dvd_mul (layer 2 ha da) (layer 11 hb eb)) (dvd_refl Z)
  have all (q:ℕ) (oq:ordinary q) (div:q∣n) : q∈bulk n :=
    mem_erase.mpr ⟨oq.2.2,mem_erase.mpr ⟨oq.2.1,Nat.mem_primeFactors.mpr ⟨oq.1,div,hn.2.ne'⟩⟩⟩
  have positive (q:ℕ) (mq:q∈bulk n) : 0<q :=
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mq))).pos
  have test (q) (hq:q∈S) : ordinary q ∧ q∣U :=
    ⟨(valid q hq).1,(valid q hq).2.trans inc⟩
  obtain ⟨dvd,upper⟩ := close (bulk n) all positive lhs rhs S test
  refine ⟨dvd,upper,?_⟩
  rintro r ⟨pr,n2,n11⟩ twice
  have cp : Nat.Coprime r 2 := (Nat.coprime_primes pr Nat.prime_two).mpr n2
  have forced : r^2∣n := (cp.pow_left 2).dvd_of_dvd_mul_left (twice.trans (inc.trans dvd))
  exact n11 ((hu r).mp ⟨pr,n2,forced⟩)

end OrderClosure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OrderClosure.physical
