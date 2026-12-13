import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A root q above a marked vertex has q+B=A times 11^v with
0<B<A. Dividing b by v and using the two adjacent quotients gives
two positive multiples of q. Their product controls 11^(v^2) by
A^(2b). Lift the marked vertex to a root along its actual path,
then multiply using the unitary balance and apply Cauchy Schwarz
only on the roots at which a positive mark was selected.
-/

namespace Descendant

theorem divide {q A B b v h r s : ℕ} (root : q ∣ 11^b + 1)
    (repr : q+B=A*11^v) (lo : b=v*h+r) (hi : v=r+s) :
    q ∣ A^h+B^h*11^r ∧ q ∣ A^(h+1)*11^s+B^(h+1) := by
  have seed := (ZMod.natCast_eq_zero_iff _ _).mpr root
  have mark := congrArg (fun w:ℕ => (w:ZMod q)) repr
  push_cast at seed mark
  rw [ZMod.natCast_self,zero_add] at mark
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [mark,mul_pow,←pow_mul,mul_assoc,←pow_add,←lo]
    linear_combination (A:ZMod q)^h * seed
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [mark,mul_pow,←pow_mul,show v*(h+1)=b+s by nlinarith,pow_add]
    linear_combination ((A:ZMod q)^(h+1)*11^s) * seed

theorem heights {A B X Y Z h q : ℕ} (ha : 2 ≤ A) (hb : B < A)
    (hx : 11 ≤ X) (hy : Y=1 ∨ 11≤Y) (hz : 11 ≤ Z) (hh : 0 < h)
    (eq : X=Y*Z) (repr : q+B=A*X)
    (lo : q ≤ A^h+B^h*Y) (hi : q ≤ A^(h+1)*Z+B^(h+1)) :
    X ≤ A^(2*h) := by
  have lead : 10*A*X ≤ 11*q := by nlinarith only [repr,hb,Nat.mul_le_mul_left A hx]
  have L : q ≤ A^h * (1+Y) := by
    rw [mul_add,mul_one]
    exact lo.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb.le _)) _)
  have R : q ≤ A^(h+1) * (1+Z) := by
    rw [mul_add,mul_one,add_comm]
    exact hi.trans (Nat.add_le_add_left (Nat.pow_le_pow_left hb.le _) _)
  have ap : 0 < A := by omega
  have xp : 0 < X := by omega
  rcases hy with e|e
  · rw [e] at L
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10*A by positivity)
    have ht : 2 ≤ A^h := ha.trans (Nat.le_self_pow (by omega) _)
    rw [two_mul, pow_add]
    nlinarith only [lead,L,Nat.mul_le_mul_left (A^h) (Nat.mul_le_mul ha ht)]
  have wl : 11*q ≤ 12*(A^h*Y) := by
    nlinarith only [L,Nat.mul_le_mul_left (A^h) e]
  have wr : 11*q ≤ 12*(A^(h+1)*Z) := by
    nlinarith only [R,Nat.mul_le_mul_left (A^(h+1)) hz]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*A*A*X by positivity)
  have both := Nat.mul_le_mul (lead.trans wl) (lead.trans wr)
  rw [pow_succ] at both
  rw [two_mul,pow_add]
  have same : 12*(A^h*Y)*(12*(A^h*A*Z))=144*A^h*A^h*A*X := by rw [eq]; ring
  rw [same] at both
  nlinarith only [both,Nat.mul_le_mul_right (A^h*A^h*A*X) ha,Nat.zero_le (A^h*A^h*A*X)]

theorem core {q A B b v : ℕ} (_bp : 0 < b) (vp : 0 < v)
    (root : q ∣ 11^b+1) (repr : q+B=A*11^v) (ha : 2 ≤ A) (hb : B < A) :
    11^(v*v) ≤ A^(2*b) := by
  have xp : 11 ≤ 11^v := Nat.le_self_pow vp.ne' _
  have bv : v ≤ b := by
    by_contra! lt
    have le := Nat.pow_le_pow_right (by decide : 0<11) lt.le
    have sm := Nat.le_of_dvd (by positivity) root
    have two := Nat.mul_le_mul_right (11^v) ha
    have many := Nat.mul_le_mul_left A xp
    nlinarith only [le,sm,repr,hb,two,many,xp]
  let h := b/v
  let r := b%v
  let s := v-r
  have lo : b=v*h+r := (Nat.div_add_mod b v).symm
  have small : r<v := Nat.mod_lt b vp
  have hi : v=r+s := by unfold s;omega
  have hh : 0 < h := Nat.div_pos bv vp
  have y : (11:ℕ)^r=1 ∨ 11≤11^r := by
    by_cases e : r=0
    · exact Or.inl (by simp [e])
    exact Or.inr (Nat.le_self_pow e _)
  have z : 11 ≤ 11^s := Nat.le_self_pow (by omega) _
  obtain ⟨d1,d2⟩ := divide root repr lo hi
  have bound := heights ha hb xp y z hh (by rw [← pow_add,←hi]) repr
    (Nat.le_of_dvd (by positivity) d1) (Nat.le_of_dvd (by positivity) d2)
  rw [pow_mul]
  refine (Nat.pow_le_pow_left bound v).trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith only [lo,Nat.zero_le r])

end Descendant

namespace Descendant
variable (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
include f2 f11 step

theorem ge {n:ℕ} (hn : 0 < n) : n ≤ F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · simp [one]
    by_cases p : n.Prime
    · by_cases e2 : n=2
      · subst n; omega
      by_cases e11 : n=11
      · subst n; omega
      have odd := Nat.odd_iff.mp (p.odd_of_ne_two e2)
      rw [step n p e2 e11,show n+1=2*((n+1)/2) by omega,map_mul,f2]
      have h := ih ((n+1)/2) (by omega) (by omega)
      omega
    obtain ⟨a,b,la,lb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤n)).mp p
    rw [map_mul]
    exact Nat.mul_le_mul (ih a la (Nat.pos_of_mul_pos_right hn))
      (ih b lb (Nat.pos_of_mul_pos_left hn))

def child (y z : ℕ) : Prop := y.Prime ∧ y≠2 ∧ y≠11 ∧ z∣y+1 ∧ z<y

theorem lift {q x v : ℕ} (px : x.Prime) (n2 : x≠2) (n11 : x≠11) (mark : 11^v∣x+1)
    (path : Relation.ReflTransGen child q x) :
    ∃ A B:ℕ, 2≤A ∧ B<A ∧ q+B=A*11^v ∧ A*11^v ≤ F q := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨A,e⟩ := mark
    have ha : 2 ≤ A := by
      have po := px.pos
      have odd := Nat.odd_iff.mp (px.odd_of_ne_two n2)
      have ov := Nat.odd_iff.mp (show Odd ((11:ℕ)^v) from (by decide : Odd (11:ℕ)).pow)
      by_contra! h
      interval_cases A <;> simp at e; omega
    rw [mul_comm] at e
    refine ⟨A,1,ha,ha,e,?_⟩
    rw [←e,step x px n2 n11]
    exact ge F f2 f11 step (by omega)
  | @head y z edge _ ih =>
    obtain ⟨pp,p2,p11,div,lt⟩ := edge
    obtain ⟨c,eq⟩ := div
    have hc : 2 ≤ c := by
      by_contra! h
      interval_cases c <;> simp at eq; omega
    obtain ⟨A,B,ha,hb,repr,ub⟩ := ih
    refine ⟨c*A,c*B+1,?_,?_,?_,?_⟩
    · nlinarith only [Nat.mul_le_mul hc ha]
    · nlinarith only [Nat.mul_le_mul_left c hb,hc]
    · nlinarith only [eq,congrArg (c*·) repr]
    · rw [step y pp p2 p11,eq,map_mul,mul_assoc,mul_comm (F z)]
      exact Nat.mul_le_mul (ge F f2 f11 step (by omega)) ub

end Descendant

/- Charge all distinct odd roots to the unique repeated odd prime.
The unitary balance is the one used in our Physical11 argument. -/
namespace Descendant
open Finset

private def ordinary (n:ℕ):Finset ℕ:=(n.primeFactors.erase 2).filter (fun w=>w∉({11}:Finset ℕ))
private theorem balance {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hu:∀p:ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11):
    let a:=padicValNat 2 n
    let b:=n.factorization 11
    let P:=ordinary n
    0<b ∧ (∀p∈P,p.Prime ∧ p≠2 ∧ p≠11) ∧
      (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p):=by
  intro a b P
  obtain ⟨hit,simples⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hu
  have m11:=Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,hit,hn.2.ne'⟩
  obtain ⟨hp,bal⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn m11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact ⟨(show Nat.Prime 11 by decide).factorization_pos_of_dvd hn.2.ne' hit,
    fun p pm=>⟨(hp p pm).1,(hp p pm).2,by simpa only [mem_singleton] using (mem_filter.mp pm).2⟩,bal⟩

theorem forest {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (step : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) :
    let b := n.factorization 11
    let R := (11^b+1:ℕ).primeFactors.erase 2
    (∏ q ∈ R, F q) ≤ 11^b := by
  intro b R
  obtain ⟨_,pr,bal⟩ := balance hn hu
  let P := ordinary n
  let a := padicValNat 2 n
  have eq := congrArg F bal
  rw [map_mul,map_mul F (2^(a+1)*11^b),map_mul F (2^(a+1)),map_pow,map_pow,
    f2,f11,map_prod,map_prod] at eq
  have same : (∏ p ∈ P,F (p+1)) = ∏ p ∈ P,F p := prod_congr rfl
    (fun p pm => (step p (pr p pm).1 (pr p pm).2.1 (pr p pm).2.2).symm)
  rw [same] at eq
  have pos : 0 < ∏ p ∈ P,F p := prod_pos
    (fun p pm => (pr p pm).1.pos.trans_le (ge F f2 f11 step (pr p pm).1.pos))
  have final := Nat.eq_of_mul_eq_mul_right pos eq
  rw [map_mul,Nat.add_comm 1 (11^b),pow_succ] at final
  have h2 : 2 ∈ (11^b+1:ℕ).primeFactors := by
    have h := Nat.odd_iff.mp (show Odd ((11:ℕ)^b) from (by decide : Odd (11:ℕ)).pow)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,show 2 ∣ 11^b+1 by omega,Nat.succ_ne_zero _⟩
  have dvd : 2 * (∏ q ∈ R, q) ∣ 11^b+1 := by
    unfold R
    rw [mul_prod_erase _ (fun q : ℕ => q) h2]
    exact Nat.prod_primeFactors_dvd _
  have ub : 2*(∏ q ∈ R, F q) ≤ F (11^b+1) := by
    have pd : 0 < F (11^b+1) := lt_of_lt_of_le (by positivity) (ge F f2 f11 step (by positivity))
    obtain ⟨d,hd⟩ := dvd
    have h := congrArg F hd
    rw [map_mul,map_mul,f2,map_prod] at h
    exact Nat.le_of_dvd pd ⟨F d,h⟩
  have la : 2^a ≤ F (2^a+1) := (Nat.le_succ _).trans (ge F f2 f11 step (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^a*2)
  calc
    _ = 2^a * (2 * ∏ q ∈ R, F q) := by ring
    _ ≤ F (2^a+1) * F (11^b+1) := Nat.mul_le_mul la ub
    _ = _ := final

end Descendant

namespace Descendant
open Finset

def marked (q v : ℕ) : Prop := v=0 ∨ ∃ x:ℕ, x.Prime ∧ x≠2 ∧ x≠11 ∧
    11^v∣x+1 ∧ Relation.ReflTransGen child q x

theorem local_bound (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {b q v : ℕ} (bp : 0 < b) (qp : q.Prime) (root : q ∣ 11^b+1)
    (mark : marked q v) : 11^(v^2+2*b*v) ≤ F q ^ (2*b) := by
  by_cases zv : v=0
  · rw [zv]
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,pow_zero]
    exact Nat.succ_le_of_lt (pow_pos (qp.pos.trans_le (ge F f2 f11 step qp.pos)) _)
  obtain ⟨x,xp,x2,x11,dv,path⟩ := mark.resolve_left zv
  obtain ⟨A,B,ha,hb,repr,ub⟩ := lift F f2 f11 step xp x2 x11 dv path
  have h := core bp (Nat.pos_of_ne_zero zv) root repr ha hb
  rw [sq,pow_add,Nat.mul_comm (2*b) v,pow_mul 11 v (2*b)]
  exact (Nat.mul_le_mul_right ((11^v)^(2*b)) h).trans
    ((mul_pow A (11^v) (2*b)).symm.le.trans (Nat.pow_le_pow_left ub _))

theorem reserve {R : Finset ℕ} {v : ℕ → ℕ} {b : ℕ}
    (bp : 0 < b)
    (bound : (∑ q∈R, v q ^2) + 2*b*(∑ q∈R, v q) ≤ 2*b*b) :
    b ≤ 2*((R.filter fun q => v q≠0).card+1)*(b-∑ q∈R, v q) := by
  let S:=R.filter fun q => v q≠0
  let M:=∑ q∈R, v q
  let g:=b-M
  have mb : M ≤ b := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left _ _) bound)
    (by positivity : 0 < 2*b)
  have hsum : M=∑ q∈S,v q := by
    unfold S M
    exact (sum_subset (filter_subset _ _) (by
      intro x hr hs
      by_contra h
      exact hs (mem_filter.mpr ⟨hr,h⟩))).symm
  have vb : M^2 ≤ S.card*(∑ q∈R,v q^2) := by
    rw [hsum]
    exact le_trans (sq_sum_le_card_mul_sum_sq)
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  have iden : M+g=b := Nat.add_sub_of_le mb
  have sqsum : (∑ q∈R,v q^2)≤2*b*g := by
    have zz : 2*b*M+(∑ q∈R,v q^2) ≤ 2*b*M+2*b*g := by
      rw [←Nat.mul_add,iden,Nat.add_comm]
      exact bound
    exact Nat.le_of_add_le_add_left zz
  have t := vb.trans (Nat.mul_le_mul_left _ sqsum)
  apply Nat.le_of_mul_le_mul_left _ bp
  change b*b ≤ b*(2*(S.card+1)*g)
  nlinarith only [t,congrArg (b*·) iden,congrArg (M*·) iden,congrArg (g*·) iden,
    Nat.zero_le (g*g)]

theorem sum_bound (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {b : ℕ} (bp : 0 < b) (R : Finset ℕ) (v : ℕ → ℕ)
    (roots : ∀ q ∈ R, q.Prime ∧ q∣11^b+1)
    (cost : (∏ q ∈ R,F q) ≤ 11^b) (marks : ∀ q∈R,marked q (v q)) :
    (∑ q∈R, v q ^2) + 2*b*(∑ q∈R, v q) ≤ 2*b*b := by
  have each (q) (hq : q∈R) := local_bound F f2 f11 step bp (roots q hq).1
    (roots q hq).2 (marks q hq)
  have all := prod_le_prod' each
  rw [prod_pow_eq_pow_sum, sum_add_distrib, ← mul_sum, prod_pow] at all
  have final := all.trans (Nat.pow_le_pow_left cost (2*b))
  rw [←pow_mul,Nat.mul_comm b (2*b)] at final
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 11)).mp final

end Descendant

open Finset Descendant

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu b bp F f2 f11 step R v choices M r
  have roots (q) (mem : q∈R) : Nat.Prime q ∧ q∣11^b+1 := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp mem).2
    exact ⟨pr,dv⟩
  have marks : ∀ q∈R, marked q (v q) := choices
  have all := sum_bound F f2 f11 step bp R v roots (forest hn hu F f2 f11 step) marks
  have loss : b ≤ 2*(r+1)*(b-M) := reserve bp all
  refine ⟨?_,all,loss,?_⟩
  · intro q hq
    exact local_bound F f2 f11 step bp (roots q hq).1 (roots q hq).2 (marks q hq)
  · intro j hit
    exact loss.trans (Nat.mul_le_mul_left _ (by omega))
