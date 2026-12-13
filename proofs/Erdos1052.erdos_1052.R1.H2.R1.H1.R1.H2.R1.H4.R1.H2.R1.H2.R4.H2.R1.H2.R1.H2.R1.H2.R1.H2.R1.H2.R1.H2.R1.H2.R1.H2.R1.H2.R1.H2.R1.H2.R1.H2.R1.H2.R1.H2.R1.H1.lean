import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Extend the two-quotient argument for 11^b+1 to 11^b+C.
At an arbitrary center x below q, a path gives q+B=A*x with
B<A and A*F(x) at most F(q). Thus 11^b+C=D*(x+1) for a common
C at most 2D. The sum of the chosen valuations is at most b,
so the factor D in the budget pays for its contribution to
the translation. The remaining factor 2 is absorbed using
4 at most 11. None of the estimates require bounded depth.
-/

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

namespace ShiftCuts

theorem divide {q A B b v h r s C : ℕ} (root : q ∣ 11^b + C)
    (repr : q+B=A*11^v) (lo : b=v*h+r) (hi : v=r+s) :
    q ∣ C*A^h+B^h*11^r ∧ q ∣ C*A^(h+1)*11^s+B^(h+1) := by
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

theorem heights {A B X Y Z h q C : ℕ} (ha : 2 ≤ A) (hb : B < A) (hc : 0 < C)
    (hx : 11 ≤ X) (hy : Y=1 ∨ 11≤Y) (hz : 11 ≤ Z) (hh : 0 < h)
    (eq : X=Y*Z) (repr : q+B=A*X)
    (lo : q ≤ C*A^h+B^h*Y) (hi : q ≤ C*A^(h+1)*Z+B^(h+1)) :
    X ≤ A^(2*h)*C^2 := by
  have lead : 10*A*X ≤ 11*q := by nlinarith only [repr,hb,Nat.mul_le_mul_left A hx]
  have L : q ≤ C*A^h * (1+Y) := by
    rw [mul_add,mul_one]
    exact lo.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left hb.le _).trans (Nat.le_mul_of_pos_left _ hc))) _)
  have R : q ≤ C*A^(h+1) * (1+Z) := by
    rw [mul_add,mul_one,add_comm]
    exact hi.trans (Nat.add_le_add_left
      ((Nat.pow_le_pow_left hb.le _).trans (Nat.le_mul_of_pos_left _ hc)) _)
  have ap : 0 < A := by omega
  have xp : 0 < X := by omega
  rcases hy with e|e
  · rw [e] at L
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10*A by positivity)
    have ht : 2 ≤ C*A^h := ha.trans ((Nat.le_self_pow hh.ne' _).trans
      (Nat.le_mul_of_pos_left _ hc))
    rw [two_mul,pow_add,sq C]
    nlinarith only [lead,L,Nat.mul_le_mul_left (C*A^h) (Nat.mul_le_mul ha ht)]
  have wl : 11*q ≤ 12*(C*A^h*Y) := by
    nlinarith only [L,Nat.mul_le_mul_left (C*A^h) e]
  have wr : 11*q ≤ 12*(C*A^(h+1)*Z) := by
    nlinarith only [R,Nat.mul_le_mul_left (C*A^(h+1)) hz]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*A*A*X by positivity)
  have both := Nat.mul_le_mul (lead.trans wl) (lead.trans wr)
  rw [pow_succ] at both
  rw [two_mul,pow_add]
  have same : 12*(C*A^h*Y)*(12*(C*(A^h*A)*Z))=144*A^h*A^h*A*X*C^2 := by rw [eq]; ring
  rw [same] at both
  nlinarith only [both,Nat.mul_le_mul_right (A^h*A^h*A*X*C^2) ha,Nat.zero_le (A^h*A^h*A*X*C^2)]

theorem core {q A B b v C : ℕ} (vp : 0 < v) (bv : v≤b) (cp : 0<C)
    (root : q ∣ 11^b+C) (repr : q+B=A*11^v) (ha : 2 ≤ A) (hb : B < A) :
    11^(v*v) ≤ A^(2*b) * C^(2*v) := by
  have xp : 11 ≤ 11^v := Nat.le_self_pow vp.ne' _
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
  have bound := heights ha hb cp xp y z hh (by rw [← pow_add,←hi]) repr
    (Nat.le_of_dvd (by positivity) d1) (Nat.le_of_dvd (by positivity) d2)
  rw [pow_mul]
  refine (Nat.pow_le_pow_left bound v).trans ?_
  rw [mul_pow,←pow_mul,←pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by nlinarith only [lo,Nat.zero_le r]))

end ShiftCuts

namespace ShiftCuts
open Descendant Finset

def marked (q v : ℕ) : Prop := v=0 ∨ ∃ x:ℕ, x.Prime ∧ x≠2 ∧ x≠11 ∧
    11^v∣x+1 ∧ Relation.ReflTransGen child q x

variable (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
include f2 f11 step

theorem paid {q v : ℕ} (qp : q.Prime) (pick : marked q v) : 11^v ≤ F q := by
  rcases pick with zv|⟨x,xp,x2,x11,dv,route⟩
  · rw [zv,pow_zero]
    exact qp.pos.trans_le (Descendant.ge F f2 f11 step qp.pos)
  obtain ⟨A,_,ha,_,_,ub⟩ := lift F f2 f11 step xp x2 x11 dv route
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < A)).trans ub

theorem priced {b q v C : ℕ} (qp : q.Prime) (cp : 0 < C)
    (root : q ∣ 11^b+C) (pick : marked q v) (small : v ≤ b) :
    11^(v^2+2*b*v) ≤ (F q)^(2*b) * C^(2*v) := by
  by_cases zv : v=0
  · rw [zv]
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,pow_zero,mul_one]
    exact Nat.succ_le_of_lt (pow_pos (qp.pos.trans_le (Descendant.ge F f2 f11 step qp.pos)) _)
  obtain ⟨x,xp,x2,x11,dv,route⟩ := pick.resolve_left zv
  obtain ⟨A,B,ha,hb,repr,ub⟩ := lift F f2 f11 step xp x2 x11 dv route
  have h := core (Nat.pos_of_ne_zero zv) small cp root repr ha hb
  rw [sq,pow_add,Nat.mul_comm (2*b) v,pow_mul 11 v (2*b)]
  calc
    _ ≤ A^(2*b)*C^(2*v)*(11^v)^(2*b) := Nat.mul_le_mul_right _ h
    _ = (A*11^v)^(2*b)*C^(2*v) := by rw [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ub _)

theorem pack {b C D w : ℕ} {S : Finset ℕ} {v:ℕ→ℕ}
    (cp : 0 < C) (dp : 2 ≤ D) (up : C≤2*D)
    (roots : ∀ y∈S,y.Prime ∧ y∣11^b+C)
    (cost : D*(11^w*∏ y∈S,F y) ≤ 11^b)
    (marks : ∀ y∈S,marked y (v y)) :
    w+(∑ y∈S,v y)<b ∧
    (∑ y∈S,v y^2)+2*b*(w+∑ y∈S,v y) ≤ 2*b*b + ∑ y∈S,v y := by
  have sizes : 11^(∑ y∈S,v y) ≤ ∏ y∈S,F y := by
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun y hy => paid F f2 f11 step (roots y hy).1 (marks y hy))
  have strict : w+(∑ y∈S,v y)<b := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 11)).mp
    rw [pow_add]
    have g : 0 < 11^w*11^(∑ y∈S,v y) := by positivity
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left g dp)
      ((Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ sizes)).trans cost)
  refine ⟨strict,?_⟩
  have each (y) (hy:y∈S) := priced F f2 f11 step (roots y hy).1 cp (roots y hy).2
    (marks y hy) (le_trans (single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) hy)
      (by omega : (∑ y∈S,v y) ≤ b))
  have all := prod_le_prod' each
  rw [prod_pow_eq_pow_sum,sum_add_distrib,←mul_sum,prod_mul_distrib,prod_pow,
    prod_pow_eq_pow_sum,←mul_sum] at all
  let M:=∑ y∈S,v y
  let L:=∑ y∈S,v y^2
  have shift : C^(2*M)≤11^M*D^(2*b) := by
    refine (Nat.pow_le_pow_left up _).trans ?_
    rw [mul_pow,pow_mul 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^2≤11) _)
      (Nat.pow_le_pow_right (by omega) (by unfold M;omega))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 11)).mp
  calc
    _ = 11^(L+2*b*M)*(11^w)^(2*b) := by
      rw [←pow_mul,←pow_add]
      unfold L M
      congr 1
      ring
    _ ≤ ((∏ y∈S,F y)^(2*b)*(11^M*D^(2*b)))*(11^w)^(2*b) :=
      Nat.mul_le_mul_right _ (all.trans (Nat.mul_le_mul_left _ shift))
    _ = (D*(11^w*∏ y∈S,F y))^(2*b)*11^M := by rw [mul_pow D,mul_pow (11^w)];ring
    _ ≤ (11^b)^(2*b)*11^M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cost _)
    _ = _ := by rw [←pow_mul,←pow_add,Nat.mul_comm b (2*b)]

end ShiftCuts

namespace ShiftCuts
open Descendant Finset

variable (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
include f2 f11 step

theorem path {q x : ℕ} (route : Relation.ReflTransGen child q x) :
    ∃ A B:ℕ, 1≤A ∧ B<A ∧ q+B=A*x ∧ A * F x ≤ F q := by
  induction route using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1,0,by decide,by decide,by simp,by simp⟩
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
      exact Nat.mul_le_mul (Descendant.ge F f2 f11 step (by omega)) ub

theorem parent {b q x : ℕ} (p : q.Prime) (n2 : q≠2)
    (root : q ∣ 11^b+1) (route : Relation.ReflTransGen child q x)
    (total : F (11^b+1) ≤ 2*11^b) :
    F q ≤ 11^b ∧
    ∃ C D:ℕ, 0<C ∧ 2≤D ∧ C≤2*D ∧ 11^b+C=D*(x+1) ∧ D*F x≤2*11^b := by
  obtain ⟨g,eq⟩ := root
  have gp : 2 ≤ g := by
    have odd := Nat.odd_iff.mp (p.odd_of_ne_two n2)
    have ov := Nat.odd_iff.mp (show Odd ((11:ℕ)^b) from (by decide : Odd (11:ℕ)).pow)
    by_contra! h
    interval_cases g <;> simp at eq; omega
  have first : g*F q ≤ 2*11^b := by
    rw [eq,map_mul,mul_comm (F q)] at total
    exact le_trans (Nat.mul_le_mul_right _ (Descendant.ge F f2 f11 step (by omega))) total
  obtain ⟨A,B,ap,bp,rep,paid⟩ := path F f2 f11 step route
  refine ⟨Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ gp).trans first) (by decide),
    1+g*(A+B),g*A,by omega,?_,?_,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul gp ap]
  · nlinarith only [Nat.mul_le_mul_left g bp,gp]
  · nlinarith only [congrArg (g*·) rep,eq]
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left g paid).trans first

theorem center {b q x w : ℕ} (bpos : 0 < b) (p : q.Prime) (root : q ∣ 11^b + 1)
    (route : Relation.ReflTransGen child q x) (px : x.Prime) (nx : x≠2) (sx : x≠11)
    (mark : 11^w∣x+1) (bound : F q ≤ 11^b) : 4*w ≤ 3*b := by
  have sel : marked q w := Or.inr ⟨x,px,nx,sx,mark,route⟩
  have small := (Nat.pow_le_pow_iff_right (by decide : 1 < 11)).mp
    ((paid F f2 f11 step p sel).trans bound)
  have h := priced F f2 f11 step p (by decide : 0 < 1) root sel small
  rw [one_pow,mul_one] at h
  replace h := h.trans (Nat.pow_le_pow_left bound _)
  rw [←pow_mul] at h
  have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 11)).mp h
  by_contra! gt
  nlinarith only [h',Nat.pow_le_pow_left gt.le 2,Nat.mul_le_mul_left b gt.le,
    Nat.mul_pos bpos bpos]

end ShiftCuts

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

theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (step : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1)) :
    let b := n.factorization 11
    F (11^b+1) ≤ 2*11^b := by
  intro b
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
  have la : 2^a ≤ F (2^a+1) := (Nat.le_succ _).trans (ge F f2 f11 step (by positivity))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^a)
  calc
    _ ≤ F (2^a+1) * F (11^b+1) := Nat.mul_le_mul_right _ la
    _ = _ := by rw [final];ring

theorem charge (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {b D x w : ℕ} {S : Finset ℕ} (px : x.Prime) (nx : x≠2) (sx : x≠11)
    (mark : 11^w∣x+1) (mem : ∀ y∈S,y.Prime ∧ y≠2 ∧ y≠11 ∧ y∣x+1)
    (bound : D*F x ≤ 2*11^b) :
    D*(11^w*∏ y∈S,F y) ≤ 11^b := by
  have subset : S ⊆ (x+1).primeFactors := fun y hy =>
    Nat.mem_primeFactors.mpr ⟨(mem y hy).1,(mem y hy).2.2.2,Nat.succ_ne_zero _⟩
  have div : (∏ y∈S,y) ∣ x+1 :=
    (prod_dvd_prod_of_subset _ _ (fun y => y) subset).trans (x+1).prod_primeFactors_dvd
  have cop : Nat.Coprime (2*11^w) (∏ y∈S,y) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro y hy
    obtain ⟨pr,n2,n11,_⟩ := mem y hy
    apply (pr.coprime_iff_not_dvd.mpr _).symm
    intro hit
    rcases pr.dvd_mul.mp hit with h|h
    · exact n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    · exact n11 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp
        (pr.dvd_of_dvd_pow h))
  have dx : 2 ∣ x+1 := by
    have h := Nat.odd_iff.mp (px.odd_of_ne_two nx)
    omega
  have pair : 2*11^w ∣ x+1 :=
    ((by decide : Nat.Coprime 2 11).pow_right w).mul_dvd_of_dvd_of_dvd dx mark
  obtain ⟨d,hd⟩ := cop.mul_dvd_of_dvd_of_dvd pair div
  have h := congrArg F hd
  rw [map_mul,map_mul,map_mul,f2,map_pow,f11,map_prod] at h
  have le : 2*11^w*(∏ y∈S,F y) ≤ F x := by
    rw [step x px nx sx]
    exact Nat.le_of_dvd ((Nat.succ_pos x).trans_le (ge F f2 f11 step (Nat.succ_pos x))) ⟨F d,h⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = D*(2*11^w*(∏ y∈S,F y)) := by ring
    _ ≤ D*F x := Nat.mul_le_mul_left _ le
    _ ≤ _ := bound

end Descendant

namespace ShiftCuts
open Finset

theorem finish {S : Finset ℕ} {v : ℕ → ℕ} {b w : ℕ}
    (wp : 4*w ≤ 3*b) (sm : w+(∑ y∈S,v y)<b)
    (sq : (∑ y∈S,v y^2)+2*b*(w+∑ y∈S,v y) ≤ 2*b*b + ∑ y∈S,v y) :
    b ≤ (48*S.card+8)*(b-(w+∑ y∈S,v y)) := by
  let M:=∑ y∈S,v y
  let E:=b-(w+M)
  let J:=∑ y∈S,v y^2
  change J+2*b*(w+M) ≤ 2*b*b+M at sq
  change w+M<b at sm
  have ep : 1 ≤ E := by unfold E;omega
  have bp : 0 < b := by omega
  have eq : w+M+E=b := Nat.add_sub_of_le sm.le
  have cost : J ≤ 3*b*E := by
    nlinarith only [sq,congrArg (b*·) eq, Nat.mul_le_mul_left b ep,show M ≤ b by omega]
  have cap : M^2 ≤ S.card*(3*b*E) := le_trans sq_sum_le_card_mul_sum_sq
    (Nat.mul_le_mul_left _ cost)
  have low : b ≤ 4*M+4*E := by omega
  have aux : b*b ≤ 16*M^2+8*b*E := by
    suffices (b:ℤ)*b ≤ 16*(M:ℤ)^2+8*b*E by exact_mod_cast this
    have cast : (b:ℤ) ≤ 4*M+4*E := by exact_mod_cast low
    nlinarith only [mul_le_mul_of_nonneg_left cast (by positivity : (0:ℤ) ≤ b),
      sq_nonneg ((b:ℤ)-4*M)]
  apply Nat.le_of_mul_le_mul_left _ bp
  change b*b ≤ b*((48*S.card+8)*E)
  nlinarith only [cap,aux]

end ShiftCuts

open Finset Descendant ShiftCuts

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu b bp F f2 f11 step R O L K q qr x w route ord mark S v selected M
  obtain ⟨n2,qm⟩ := mem_erase.mp qr
  obtain ⟨p,root,_⟩ := Nat.mem_primeFactors.mp qm
  obtain ⟨xp,x2,x11⟩ := ord
  have total := Descendant.budget hn hu F f2 f11 step
  obtain ⟨cap,C,D,cp,dp,up,eq,pay⟩ := ShiftCuts.parent F f2 f11 step p n2 root route total
  have cw := ShiftCuts.center F f2 f11 step bp p root route xp x2 x11 mark cap
  have members (y) (hy:y∈S) : y.Prime ∧ y≠2 ∧ y≠11 ∧ y∣x+1 := by
    obtain ⟨⟨py,y2,y11⟩,dv,_⟩ := selected y hy
    exact ⟨py,y2,y11,dv⟩
  have roots (y) (hy:y∈S) : y.Prime ∧ y ∣ 11^b+C := by
    obtain ⟨py,_,_,dv⟩ := members y hy
    rw [eq]
    exact ⟨py,dvd_mul_of_dvd_right dv D⟩
  have marks (y) (hy:y∈S) : marked y (v y) := by
    rcases (selected y hy).2.2 with z|⟨a,⟨pr,n2,n11⟩,dv,path⟩
    · exact Or.inl z
    exact Or.inr ⟨a,pr,n2,n11,dv,path⟩
  have cost := Descendant.charge F f2 f11 step xp x2 x11 mark members pay
  obtain ⟨sm,sq⟩ := ShiftCuts.pack F f2 f11 step cp dp up roots cost marks
  exact ⟨sm,sq,ShiftCuts.finish cw sm sq⟩
