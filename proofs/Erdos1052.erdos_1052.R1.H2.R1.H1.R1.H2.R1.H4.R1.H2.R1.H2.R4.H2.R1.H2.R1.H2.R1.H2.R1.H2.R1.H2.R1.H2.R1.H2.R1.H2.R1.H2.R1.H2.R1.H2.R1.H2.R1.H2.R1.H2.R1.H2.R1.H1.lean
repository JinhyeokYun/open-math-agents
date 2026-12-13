import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Write 11^b+C=D*(x+1) at the center, 0<C<2D. For a mark w there,
11^w divides C. Apply the two quotient inequalities to child primes
at exponent b-w and shift T=C/11^w. The factor four saved by the
local height bound absorbs the factor two in 11^w*T < 2*D.
All ordinary children contribute to the center's terminal weight,
including those with no selected descendant. Only positive choices
enter the cardinality in Cauchy-Schwarz.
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

end Descendant

namespace CenterBudget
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
    ∃ C D:ℕ, 0<C ∧ 2≤D ∧ C<2*D ∧ 11^b+C=D*(x+1) ∧ D*F x≤2*11^b := by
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

end CenterBudget

namespace CenterBudget
open Descendant Finset

def marked (q v : ℕ) : Prop := v=0 ∨ ∃ x:ℕ, x.Prime ∧ x≠2 ∧ x≠11 ∧
    11^v∣x+1 ∧ Relation.ReflTransGen child q x

variable (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
include f11 step

theorem markDiv {q v : ℕ} (pick : marked q v) : 11^v ∣ F q := by
  rcases pick with zv|⟨x,xp,x2,x11,dv,route⟩
  · rw [zv,pow_zero];exact one_dvd _
  induction route using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [step x xp x2 x11]
    simpa only [map_pow,f11] using (map_dvd F dv)
  | @head y z edge _ ih =>
    obtain ⟨p,n2,n11,div,_⟩ := edge
    rw [step y p n2 n11]
    exact ih.trans (map_dvd F div)

end CenterBudget

namespace CenterBudget

theorem weighted {b x w C D f : ℕ}
    (h : 0 < f) (cp : 0 < C) (shift : C < 2*D)
    (balance : 11^b+C = D*(x+1)) (mark : 11^w ∣ x+1)
    (wp : w ≤ b) (bound : D*f ≤ 2*11^b) :
    11^w * f < 4*11^b ∧ w + f.factorization 11 ≤ b ∧
    (4*11^(f.factorization 11) ≤ f → w + f.factorization 11 < b) := by
  have hs : 11^w ∣ 11^b + C := by
    rw [balance]
    exact dvd_mul_of_dvd_right mark D
  have hc : 11^w ∣ C := by
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hs (pow_dvd_pow 11 wp)
  have top : 11^w * f < 4*11^b := by
    calc
      _ < 2*D*f := Nat.mul_lt_mul_of_pos_right ((Nat.le_of_dvd cp hc).trans_lt shift) h
      _ ≤ _ := by rw [mul_assoc]; omega
  refine ⟨top, ?_, ?_⟩
  · have hf : 11^(f.factorization 11) ≤ f := Nat.le_of_dvd h (Nat.ordProj_dvd f 11)
    by_contra! bad
    have low : 11^(b+1) ≤ 11^w * f := by
      calc
        _ ≤ 11^(w + f.factorization 11) := Nat.pow_le_pow_right (by decide) bad
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hf
    rw [pow_succ] at low
    omega
  · intro hf
    by_contra! bad
    have low : 4*11^b ≤ 11^w * f := by
      calc
        _ ≤ 4*11^(w + f.factorization 11) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) bad)
        _ ≤ _ := by rw [pow_add, mul_left_comm]; exact Nat.mul_le_mul_left _ hf
    exact top.not_ge low

end CenterBudget

namespace CenterBudget
open Finset Descendant

theorem collect (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {x w:ℕ} {S:Finset ℕ} {v:ℕ→ℕ}
    (px : x.Prime) (nx : x≠2) (sx : x≠11) (mark : 11^w∣x+1)
    (mem : ∀ y∈S,y.Prime ∧ y≠2 ∧ y≠11 ∧ y∣x+1)
    (each : ∀ y∈S,11^(v y)∣F y) :
    2*11^w*(∏ y∈S,F y) ≤ F x ∧
    w+(∑ y∈S,v y) ≤ (F x).factorization 11 ∧
    (S.Nonempty → 4*11^((F x).factorization 11) ≤ F x) := by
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
  have pos : 0 < F x := px.pos.trans_le (Descendant.ge F f2 f11 step px.pos)
  have all : 2*11^w*(∏ y∈S,F y) ∣ F x := by
    rw [step x px nx sx]
    exact ⟨F d,h⟩
  refine ⟨Nat.le_of_dvd pos all, ?_, ?_⟩
  · apply ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization pos.ne').mp
    rw [pow_add, ← prod_pow_eq_pow_sum]
    apply dvd_trans _ all
    exact mul_dvd_mul (dvd_mul_left _ _) (prod_dvd_prod_of_dvd _ _ each)
  · rintro ⟨y,hy⟩
    obtain ⟨py,ny,sy,_⟩ := mem y hy
    have dy : 2 ∣ y+1 := by
      have odd := Nat.odd_iff.mp (py.odd_of_ne_two ny)
      omega
    obtain ⟨l,hl⟩ := dy
    have fy : 2 ∣ F y := by
      rw [step y py ny sy, hl, map_mul, f2]
      exact dvd_mul_right 2 _
    have dd : 2 ∣ ∏ z∈S,F z := fy.trans (dvd_prod_of_mem (fun z => F z) hy)
    have four : 4 ∣ F x :=
      (show 2*2 ∣ 2*11^w*(∏ z∈S,F z) from mul_dvd_mul (dvd_mul_right 2 _) dd).trans all
    exact Nat.le_of_dvd pos (((by decide : Nat.Coprime 4 11).pow_right _).mul_dvd_of_dvd_of_dvd
      four (Nat.ordProj_dvd (F x) 11))

end CenterBudget

namespace CenterBudget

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

private theorem coeff {A B : ℕ} (ha : 2 ≤ A) (hb : B < A) :
    48*(A^2+11*B^2) ≤ 100*A^3 ∧ 44*(A^2+B^2) ≤ 40*A^3 := by
  by_cases e : A=2
  · subst A
    interval_cases B <;> decide
  obtain ⟨z,hz⟩ : ∃ z : ℕ, A = 3 + z := ⟨A-3,by omega⟩
  subst A
  have b2 := Nat.pow_le_pow_left (show B ≤ 2+z by omega) 2
  constructor <;> nlinarith only [b2,Nat.zero_le z,Nat.zero_le (z^3),Nat.zero_le (z^2)]

theorem heights {A B X Y Z h q C : ℕ} (ha : 2 ≤ A) (hb : B < A) (hc : 0 < C)
    (hx : 11 ≤ X) (hy : Y=1 ∨ 11≤Y) (hz : 11 ≤ Z) (hh : 0 < h)
    (eq : X=Y*Z) (repr : q+B=A*X)
    (lo : q ≤ C*A^h+B^h*Y) (hi : q ≤ C*A^(h+1)*Z+B^(h+1)) :
    4*X ≤ A^(2*h)*C^2 := by
  have lead : 10*A*X ≤ 11*q := by nlinarith only [repr,hb,Nat.mul_le_mul_left A hx]
  have ap : 0 < A := by omega
  have xp : 0 < X := by omega
  have yp : 0 < Y := by omega
  have zy : 11*Y ≤ X := by nlinarith only [eq,Nat.mul_le_mul_left Y hz]
  by_cases one : h=1
  · rw [one,pow_one] at lo
    have small : 9*X ≤ 11*C := by
      apply Nat.le_of_mul_le_mul_left _ ap
      nlinarith only [lead,lo,Nat.mul_le_mul_right Y hb.le,Nat.mul_le_mul_left A zy]
    rw [one,mul_one]
    have hc2 : 2 ≤ C := by omega
    nlinarith only [small,Nat.pow_le_pow_left ha 2,Nat.mul_le_mul (Nat.pow_le_pow_left ha 2)
      (Nat.mul_le_mul_left C hc2),Nat.zero_le C]
  obtain ⟨k,hk⟩ : ∃ k:ℕ,h=2+k := ⟨h-2,by omega⟩
  have decay : A^2*B^h≤B^2*A^h := by
    rw [hk,pow_add,pow_add]
    calc
      _ ≤ A^2*(B^2*A^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb.le _))
      _ = _ := by ring
  have wl : 10*A^3*X ≤ C*A^h*(11*A^2+11*B^2*Y) := by
    nlinarith only [Nat.mul_le_mul_left (A^2) lead,Nat.mul_le_mul_left (A^2) lo,
      Nat.mul_le_mul_right Y (decay.trans (Nat.le_mul_of_pos_left _ hc))]
  have co := coeff ha hb
  rcases hy with e|e
  · rw [e] at wl
    have h4 : 4 ≤ C*A^h :=
      (Nat.pow_le_pow_left ha 2).trans ((Nat.pow_le_pow_right ap (show 2≤h by omega)).trans
        (Nat.le_mul_of_pos_left _ hc))
    apply Nat.le_of_mul_le_mul_left _ (show 0<10*A^3 by positivity)
    rw [two_mul,pow_add,sq C]
    nlinarith only [wl,Nat.mul_le_mul_left (C*A^h) co.2,
      Nat.mul_le_mul_left (A^3*(C*A^h)) h4]
  have lo2 : 10*A^3*X ≤ (A^2+11*B^2)*(C*A^h*Y) := by
    nlinarith only [wl,Nat.mul_le_mul_left (C*A^h*A^2) e]
  have hi2 : 10*A*X ≤ 12*(C*A^(h+1)*Z) := by
    nlinarith only [lead,hi,Nat.mul_le_mul_left (C*A^(h+1)) hz,
      (Nat.pow_le_pow_left hb.le (h+1)).trans (Nat.le_mul_of_pos_left _ hc)]
  rw [pow_succ] at hi2
  apply Nat.le_of_mul_le_mul_left _ (show 0<100*A^4*X by positivity)
  rw [two_mul,pow_add,sq C]
  have both := Nat.mul_le_mul lo2 hi2
  have same : (A^2+11*B^2)*(C*A^h*Y)*(12*(C*(A^h*A)*Z)) =
      12*(A^2+11*B^2)*(C^2*A^h*A^h*A*X) := by rw [eq];ring
  rw [same] at both
  nlinarith only [both,Nat.mul_le_mul_right (C^2*A^h*A^h*A*X) co.1]

theorem core {q A B b v C : ℕ} (vp : 0 < v) (bv : v≤b) (cp : 0<C)
    (root : q ∣ 11^b+C) (repr : q+B=A*11^v) (ha : 2 ≤ A) (hb : B < A) :
    4^v*11^(v*v) ≤ A^(2*b) * C^(2*v) := by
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
  rw [pow_mul,←mul_pow]
  refine (Nat.pow_le_pow_left bound v).trans ?_
  rw [mul_pow,←pow_mul,←pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by nlinarith only [lo,Nat.zero_le r]))

end CenterBudget

namespace CenterBudget
open Descendant Finset

variable (F:ℕ →* ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
include f2 f11 step

theorem priced {b q v C : ℕ} (qp : q.Prime) (cp : 0 < C)
    (root : q ∣ 11^b+C) (pick : marked q v) (small : v ≤ b) :
    4^v*11^(v^2+2*b*v) ≤ (F q)^(2*b) * C^(2*v) := by
  by_cases zv : v=0
  · rw [zv]
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,pow_zero,mul_one]
    exact Nat.succ_le_of_lt (pow_pos (qp.pos.trans_le (Descendant.ge F f2 f11 step qp.pos)) _)
  obtain ⟨x,xp,x2,x11,dv,route⟩ := pick.resolve_left zv
  obtain ⟨A,B,ha,hb,repr,ub⟩ := lift F f2 f11 step xp x2 x11 dv route
  have h := core (Nat.pos_of_ne_zero zv) small cp root repr ha hb
  rw [sq,pow_add,Nat.mul_comm (2*b) v,pow_mul 11 v (2*b),←mul_assoc]
  calc
    _ ≤ A^(2*b)*C^(2*v)*(11^v)^(2*b) := Nat.mul_le_mul_right _ h
    _ = (A*11^v)^(2*b)*C^(2*v) := by rw [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ub _)

theorem pack {B T D w : ℕ} {S : Finset ℕ} {v:ℕ→ℕ}
    (tp : 0 < T) (dp : 2 ≤ D) (up : 11^w*T≤2*D)
    (roots : ∀ y∈S,y.Prime ∧ y∣11^B+T)
    (cost : D*(∏ y∈S,F y) ≤ 11^B)
    (marks : ∀ y∈S,marked y (v y))
    (sm : (∑ y∈S,v y)≤B) :
    (∑ y∈S,v y^2)+2*w*(∑ y∈S,v y) ≤ 2*B*(B-∑ y∈S,v y) := by
  have each (y) (hy:y∈S) := priced F f2 f11 step (roots y hy).1 tp (roots y hy).2
    (marks y hy) (le_trans (single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) hy) sm)
  have all := prod_le_prod' each
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_add_distrib,←mul_sum,
    prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum,←mul_sum] at all
  let M:=∑ y∈S,v y
  let J:=∑ y∈S,v y^2
  change M ≤ B at sm
  have scale : (11^w*T)^(2*M) ≤ 4^M*D^(2*B) := by
    refine (Nat.pow_le_pow_left up _).trans ?_
    rw [mul_pow,pow_mul 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<D) (Nat.mul_le_mul_left 2 sm))
  have paid : J+2*w*M+2*B*M ≤ 2*B*B := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 11)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0<4^M by positivity)
    calc
      _ = 4^M*11^(J+2*B*M)*(11^w)^(2*M) := by
        rw [mul_assoc (4^M),←pow_mul,←pow_add]
        congr 2; ring
      _ ≤ ((∏ y∈S,F y)^(2*B)*T^(2*M))*(11^w)^(2*M) := Nat.mul_le_mul_right _ all
      _ = (∏ y∈S,F y)^(2*B)*(11^w*T)^(2*M) := by rw [mul_pow (11^w)];ring
      _ ≤ (∏ y∈S,F y)^(2*B)*(4^M*D^(2*B)) := Nat.mul_le_mul_left _ scale
      _ = 4^M*(D*(∏ y∈S,F y))^(2*B) := by rw [mul_pow D];ring
      _ ≤ 4^M*(11^B)^(2*B) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost _)
      _ = _ := by rw [←pow_mul,Nat.mul_comm B (2*B)]
  change J+2*w*M ≤ 2*B*(B-M)
  rw [Nat.mul_sub]
  omega

end CenterBudget

namespace CenterBudget
open Finset

theorem finish {S : Finset ℕ} {v : ℕ → ℕ} {b w : ℕ}
    (sm : w+(∑ y∈S,v y)<b)
    (small : w≤b-(w+∑ y∈S,v y))
    (sq : (∑ y∈S,v y^2)+2*w*(∑ y∈S,v y) ≤ 2*(b-w)*(b-(w+∑ y∈S,v y))) :
    let r:=(S.filter fun y=>v y≠0).card
    b+(r-1)*w ≤ 2*(r+1)*(b-(w+∑ y∈S,v y)) := by
  intro r
  let R:=S.filter fun y=>v y≠0
  let B:=b-w
  let M:=∑ y∈S,v y
  let E:=b-(w+M)
  let J:=∑ y∈S,v y^2
  change w+M<b at sm
  change w ≤ E at small
  change J+2*w*M ≤ 2*B*E at sq
  change b+(r-1)*w≤ 2*(r+1)*E
  have bp : 0<B := by unfold B;omega
  have eq : M+E=B := by unfold E B; omega
  have be : B+w=b := by unfold B;omega
  have m1 : M=∑ y∈R,v y := by
    exact (sum_subset (filter_subset _ _) (fun y hy ny => by
      simpa only [mem_filter,hy,true_and,not_not] using ny)).symm
  have cap : M^2 ≤ r*J := by
    rw [m1]
    apply le_trans sq_sum_le_card_mul_sum_sq
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  by_cases zero : r=0
  · have mr : M=0 := by nlinarith only [cap,congrArg (·*J) zero]
    rw [zero]
    simp only [Nat.zero_sub,zero_mul,add_zero,zero_add,mul_one]
    omega
  have re : 1≤r := by omega
  have ca : b+(r-1)*w=B+r*w := by
    have hh := congrArg (·*w) (show r-1+1=r by omega)
    rw [add_mul,one_mul] at hh;omega
  rw [ca]
  by_cases big : E ≤ M
  · apply Nat.le_of_mul_le_mul_left _ bp
    have diff : B*B≤M^2+2*B*E := by
      rw [←eq]
      nlinarith only [Nat.zero_le (E^2)]
    have cost : B*(r*w)≤r*(2*w*M) := by
      nlinarith only [Nat.mul_le_mul_left (r*w) (show B≤2*M by omega)]
    nlinarith only [cap,diff,cost,Nat.mul_le_mul_left r sq]
  · nlinarith only [show B≤2*E by omega,Nat.mul_le_mul_left r small, Nat.zero_le (r*E)]

end CenterBudget

open Finset Descendant CenterBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu b bp F f2 f11 step R O L K q qr x w route ord mark Z
  obtain ⟨n2,qm⟩ := mem_erase.mp qr
  obtain ⟨p,root,_⟩ := Nat.mem_primeFactors.mp qm
  obtain ⟨xp,x2,x11⟩ := ord
  have total := Descendant.budget hn hu F f2 f11 step
  obtain ⟨_,C,D,cp,dp,up,eq,pay⟩ := CenterBudget.parent F f2 f11 step p n2 root route total
  have fx := Descendant.ge F f2 f11 step xp.pos
  have pos : 0<F x := xp.pos.trans_le fx
  have wp : w≤b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<11)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
    have low : 11^w ≤ F x := by
      rw [step x xp x2 x11]
      exact (Nat.le_of_dvd (Nat.succ_pos _) mark).trans (Descendant.ge F f2 f11 step (by omega))
    exact (Nat.mul_le_mul dp low).trans pay
  obtain ⟨top,full,strict⟩ := weighted pos cp up eq mark wp pay
  change w+Z≤b at full
  refine ⟨top,full,?_⟩
  intro S v selected M r E
  have members (y) (hy:y∈S) : y.Prime ∧ y≠2 ∧ y≠11 ∧ y∣x+1 := by
    obtain ⟨⟨py,y2,y11⟩,dv,_⟩ := selected y hy
    exact ⟨py,y2,y11,dv⟩
  have marks (y) (hy:y∈S) : marked y (v y) := by
    rcases (selected y hy).2.2 with z|⟨a,⟨pr,n2,n11⟩,dv,path⟩
    · exact Or.inl z
    exact Or.inr ⟨a,pr,n2,n11,dv,path⟩
  obtain ⟨prod,all,bonus⟩ := collect F f2 f11 step xp x2 x11 mark members
    (fun y hy => markDiv F f11 step (marks y hy))
  change w+M≤Z at all
  have tighter : S.Nonempty → w+Z<b := fun ne => strict (bonus ne)
  have small : w+M<b := by
    by_cases ne : S.Nonempty
    · exact lt_of_le_of_lt (by omega : w+M≤w+Z) (tighter ne)
    have zm : M=0 := by unfold M;rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    omega
  refine ⟨by unfold E;omega,all,tighter,?_⟩
  let B:=b-w
  have idb : w+B=b := Nat.add_sub_of_le wp
  have shifted : 11^w∣C := by
    have div : 11^w∣11^b+C := by rw [eq];exact dvd_mul_of_dvd_right mark _
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub div (pow_dvd_pow 11 wp)
  obtain ⟨T,tc⟩ := shifted
  have tp : 0<T := by
    rw [tc] at cp
    exact Nat.pos_of_mul_pos_left cp
  have roots (y) (hy:y∈S) : y.Prime ∧ y ∣ 11^B+T := by
    obtain ⟨py,_,ny,dy⟩ := members y hy
    have hit : y∣11^w*(11^B+T) := by
      rw [mul_add,←tc,←pow_add,idb,eq]
      exact dvd_mul_of_dvd_right dy _
    refine ⟨py,?_⟩
    exact (py.dvd_mul.mp hit).resolve_left (fun h => ny
      ((Nat.prime_dvd_prime_iff_eq py (by decide : Nat.Prime 11)).mp (py.dvd_of_dvd_pow h)))
  have cost : D*(∏ y∈S,F y)≤11^B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*11^w by positivity)
    calc
      _ = D*(2*11^w*(∏ y∈S,F y)) := by ring
      _ ≤ D*F x := Nat.mul_le_mul_left _ prod
      _ ≤ 2*11^b := pay
      _ = _ := by rw [mul_assoc,←pow_add,idb]
  have upT : 11^w*T ≤ 2*D := by rw [←tc];exact up.le
  have sq := pack F f2 f11 step tp dp upT roots cost marks (by change M≤B;omega)
  rw [show B-M=E by unfold E B;omega] at sq
  exact ⟨sq,CenterBudget.finish (S:=S) (v:=v) small (by change w≤E;unfold E;omega) sq⟩
