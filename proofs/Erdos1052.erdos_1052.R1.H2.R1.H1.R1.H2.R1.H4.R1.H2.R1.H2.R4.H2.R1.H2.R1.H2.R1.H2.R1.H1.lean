import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
The balanced remainder is between -5 and 5. Normalizing each column
preserves a bound by the signed length even in the presence of carries.
This gives computable tests for all digit depths without expanding the
prime forest. Disjoint factors can use different tests. The final budget
is obtained from the physical unitary-perfect identity.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
namespace PhysicalMassCollision
open Finset

def ordinary (n:ℕ):Finset ℕ:=(n.primeFactors.erase 2).filter (fun w=>w∉({11}:Finset ℕ))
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

end PhysicalMassCollision

namespace SeedOwnership1052
open Finset
private theorem small_factor {p q : ℕ} (hp : p.Prime) (p2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  have qp := Nat.prime_of_mem_primeFactorsList hq
  have qd := Nat.dvd_of_mem_primeFactorsList hq
  have qle := Nat.le_of_dvd (Nat.succ_pos p) qd
  have non : q ≠ p+1 := by
    intro h
    have e := hp.eq_two_or_odd.resolve_left p2
    have := qp.eq_two_or_odd
    have := hp.two_le
    omega
  have qp' : q ≠ p := by
    intro h
    subst q
    have one : p ∣ 1 := by simpa using (Nat.dvd_add_right (dvd_refl p)).mp qd
    exact hp.not_dvd_one one
  omega

private def baseWeight (p : ℕ) : ℕ :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    ((p+1).primeFactorsList.attach.map (fun q => baseWeight q.val)).prod
  else p
termination_by p
decreasing_by exact small_factor _h.1 _h.2.1 q.property

private def weight (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n.primeFactorsList.map baseWeight).prod

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = baseWeight p := by
  simp [weight,hp.ne_zero,Nat.primeFactorsList_prime hp]

private theorem weight_mul (a b : ℕ) : weight (a*b) = weight a * weight b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [weight]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [weight]
  simp only [weight, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map baseWeight).prod_eq

def W : ℕ →* ℕ where
  toFun := weight
  map_one' := by simp [weight]
  map_mul' := weight_mul

private theorem ordinary {p : ℕ} (h : p.Prime) (h2 : p≠2) (h11 : p≠11) : W p = W (p+1) := by
  change weight p = weight (p+1)
  rw [weight_prime h]
  conv_lhs => rw [baseWeight]
  simp [h,h2,h11,weight]

private theorem weight2 : W 2 = 2 := by
  change weight 2 = 2
  rw [weight_prime Nat.prime_two]
  conv_lhs => rw [baseWeight]
  simp

private theorem weight11 : W 11 = 11 := by
  change weight 11 = 11
  rw [weight_prime (by decide)]
  conv_lhs => rw [baseWeight]
  simp

theorem prime_weight {p:ℕ} (pr:p.Prime) (p2:p≠2) (p11:p≠11):W p=W (p+1):=ordinary pr p2 p11
theorem two_weight:W 2=2:=weight2
theorem eleven_weight:W 11=11:=weight11

theorem weight_ge {n : ℕ} (hn : n ≠ 0) : n ≤ W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · simp [one]
    by_cases pr : n.Prime
    · by_cases two : n = 2
      · simp [two,two_weight]
      by_cases eleven : n = 11
      · simp [eleven,eleven_weight]
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two two)
      let k := (n+1)/2
      have eq : n+1=2*k := by unfold k;omega
      rw [prime_weight pr two eleven,eq,map_mul,two_weight]
      have := ih k (by unfold k;omega) (by unfold k;omega)
      omega
    obtain ⟨x,y,xs,ys,xy⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have xp : x≠0 := by intro z;rw [z,zero_mul] at xy;omega
    have yp : y≠0 := by intro z;rw [z,mul_zero] at xy;omega
    rw [←xy,map_mul]
    exact Nat.mul_le_mul (ih x xs xp) (ih y ys yp)

end SeedOwnership1052

namespace SeedOwnership1052

theorem determined (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (rule : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1))
    {x : ℕ} (hx : x ≠ 0) : F x = W x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · simp [one]
    by_cases pr : x.Prime
    · by_cases two : x = 2
      · simp [two,two_weight,f2]
      by_cases eleven : x = 11
      · simp [eleven,eleven_weight,f11]
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two two)
      let k := (x+1)/2
      have eq : x+1=2*k := by unfold k;omega
      rw [rule x pr two eleven,prime_weight pr two eleven,eq,map_mul,map_mul,f2,two_weight,
        ih k (by unfold k;omega) (by unfold k;omega)]
    obtain ⟨y,z,ys,zs,yz⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have yp : y≠0 := by intro q;rw [q,zero_mul] at yz;omega
    have zp : z≠0 := by intro q;rw [q,mul_zero] at yz;omega
    rw [←yz,map_mul,map_mul,ih y ys yp,ih z zs zp]

end SeedOwnership1052

namespace ThresholdRepresentative
open Finset SeedOwnership1052

noncomputable def dyads (n:ℕ):ℕ:=(W n).factorization 2

theorem dyads_mul {x y:ℕ} (xp:0<x) (yp:0<y):dyads (x*y)=dyads x+dyads y:=by
  dsimp [dyads]
  rw [map_mul,Nat.factorization_mul (xp.trans_le (weight_ge xp.ne')).ne' (yp.trans_le (weight_ge yp.ne')).ne']
  rfl

private theorem step_dyads {p k:ℕ} (pr:p.Prime) (n2:p≠2) (n11:p≠11)
    (form:p+1=2*k) (kp:0<k):dyads p=1+dyads k:=by
  change (W p).factorization 2=_
  rw [prime_weight pr n2 n11,form]
  exact (dyads_mul (by decide : 0<2) kp).trans (by rw [dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two])

end ThresholdRepresentative

namespace ElevenSparseDigits
open ThresholdRepresentative SeedOwnership1052

abbrev Digit := Bool × ℕ
def value (d:Digit):ℤ := if d.1 then -(11:ℤ)^d.2 else (11:ℤ)^d.2
def total (l:List Digit):ℤ := (l.map value).sum
private def combine (d e:Digit):Digit := (d.1 != e.1,d.2+e.2)

private theorem val_combine (d e:Digit):value (combine d e)=value d*value e:=by
  rcases d with ⟨s,i⟩;rcases e with ⟨t,j⟩
  cases s <;> cases t <;> simp [value,combine,pow_add]

private theorem append (l h:List Digit):total (l++h)=total l+total h:=by simp [total]

private theorem scalar (d:Digit) (l:List Digit):total (l.map (combine d))=value d*total l:=by
  induction l with
  | nil=>simp [total]
  | cons e l ih=>
    change value (combine d e)+total (l.map (combine d))=value d*(value e+total l)
    rw [val_combine,ih,mul_add]

private theorem product (l h:List Digit):
    let out:=l.flatMap fun d=>h.map (combine d)
    total out=total l*total h ∧ out.length=l.length*h.length:=by
  induction l with
  | nil=>simp [total]
  | cons d l ih=>
    constructor
    · simp only [List.flatMap_cons,append,scalar,ih.1]
      change value d*total h+total l*total h=(value d+total l)*total h
      ring
    · simp [ih.2,Nat.add_mul,Nat.add_comm]

theorem representation (x:ℕ) (xp:0<x):∃l:List Digit,total l=x ∧ l.length≤3^(dyads x):=by
  induction x using Nat.strong_induction_on with
  | h x ih=>
    by_cases one:x=1
    · subst x;exact ⟨[(false,0)],by decide,by simp [dyads]⟩
    by_cases pp:x.Prime
    · by_cases two:x=2
      · subst x;exact ⟨[(false,0),(false,0)],by decide,by simp [dyads,two_weight,Nat.prime_two.factorization_self]⟩
      by_cases el:x=11
      · subst x;exact ⟨[(false,1)],by decide,by simp [dyads,eleven_weight,(show Nat.Prime 11 by decide).factorization]⟩
      let k:=(x+1)/2
      have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two two)
      have eq:x+1=2*k:=by dsimp [k];omega
      have kp:0<k:=by omega
      obtain ⟨l,ev,al⟩:=ih k (by dsimp [k];omega) kp
      refine ⟨(true,0)::(l++l),?_,?_⟩
      · change -1+total (l++l)=x
        rw [append,ev];omega
      · rw [List.length_cons,List.length_append,ThresholdRepresentative.step_dyads pp two el eq kp,pow_add,pow_one]
        have pos:0<3^(dyads k):=by positivity
        omega
    · obtain ⟨u,v,ul,vl,uv⟩:=(Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have up:0<u:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,zero_mul] at uv;omega
      have vp:0<v:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at uv;omega
      obtain ⟨l,le,lc⟩:=ih u ul up
      obtain ⟨h,he,hc⟩:=ih v vl vp
      refine ⟨l.flatMap (fun d=>h.map (combine d)),?_,?_⟩
      · rw [(product l h).1,le,he,←Nat.cast_mul,uv]
      · rw [(product l h).2,←uv,dyads_mul up vp,pow_add]
        exact Nat.mul_le_mul lc hc

private theorem peel (l:List Digit):∃h:List Digit,∃z:ℤ,∃t:ℕ,
    total l=z+11*total h ∧ |z|≤t ∧ h.length+t=l.length:=by
  induction l with
  | nil=>exact ⟨[],0,0,by decide,by decide,rfl⟩
  | cons d l ih=>
    obtain ⟨h,z,t,ev,cap,count⟩:=ih
    obtain ⟨s,e⟩:=d
    cases e with
    | zero=>
      refine ⟨h,value (s,0)+z,t+1,?_,?_,?_⟩
      · change value (s,0)+total l=_;rw [ev];ring
      · have unit:|value (s,0)|=1:=by cases s <;> decide
        have z':=abs_add_le (value (s,0)) z
        rw [unit] at z';push_cast;omega
      · simp only [List.length_cons];omega
    | succ e=>
      refine ⟨(s,e)::h,z,t,?_,cap,?_⟩
      · change value (s,e+1)+total l=z+11*(value (s,e)+total h)
        have shift:value (s,e+1)=11*value (s,e):=by cases s <;> simp [value,pow_succ] <;> ring
        rw [shift,ev];ring
      · simp only [List.length_cons];omega

end ElevenSparseDigits

namespace Carry11
open ElevenSparseDigits ThresholdRepresentative

theorem signed (x : ℕ) (xp : 0 < x) (odd : Odd x) (no : ¬11 ∣ x) :
    ∃ c : ℤ, ∃ l : List Digit, |c|=1 ∧ (x:ℤ)=c+2*total l ∧
      2*l.length+1 ≤ 3^(dyads x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · subst x
      exact ⟨1,[],by decide,by decide,by simp [dyads]⟩
    obtain ⟨q,pr,y,hx⟩ := Nat.exists_prime_and_dvd one
    have qd : q ∣ x := ⟨y,hx⟩
    have yd : y ∣ x := ⟨q,hx.trans (mul_comm _ _)⟩
    have yp : 0 < y := Nat.pos_of_mul_pos_left (hx ▸ xp)
    have yl : y < x := by rw [hx];exact lt_mul_of_one_lt_left yp pr.one_lt
    have q2 : q ≠ 2 := fun h => odd.not_two_dvd_nat (h ▸ qd)
    have q11 : q ≠ 11 := fun h => no (h ▸ qd)
    have oq := Nat.odd_iff.mp (pr.odd_of_ne_two q2)
    let u := (q+1)/2
    have uu : q+1=2*u := by unfold u;omega
    have up : 0 < u := by omega
    obtain ⟨c,l,unit,eq,lo⟩ := ih y yl yp (odd.of_dvd_nat yd) (fun dv => no (dv.trans yd))
    obtain ⟨h,e,b⟩ := representation (u*y) (Nat.mul_pos up yp)
    refine ⟨-c,h ++ l.map (ElevenSparseDigits.combine (true,0)),by rwa [abs_neg],?_,?_⟩
    · have rel : x+y=2*(u*y) := by rw [hx,←mul_assoc,←uu,add_mul,one_mul]
      have er : (x:ℤ)+y=2*((u*y:ℕ):ℤ) := by exact_mod_cast rel
      rw [ElevenSparseDigits.append,ElevenSparseDigits.scalar,e,show value (true,0) = -1 by decide]
      omega
    · rw [hx,dyads_mul pr.pos yp,ThresholdRepresentative.step_dyads pr q2 q11 uu up,
        show 1 + dyads u + dyads y = dyads u + dyads y + 1 by omega,pow_succ,
        List.length_append,List.length_map]
      rw [dyads_mul up yp] at b
      have a : 3^dyads y ≤ 3^(dyads u + dyads y) :=
        pow_le_pow_right₀ (by decide) (by omega)
      omega

end Carry11

namespace BalancedCut
open Finset SeedOwnership1052 ThresholdRepresentative ElevenSparseDigits

def digits : ℕ → ℤ → ℕ := Nat.rec (motive := fun _ => ℤ → ℕ)
  (fun _ => 0) (fun _ prev x => ((x+5)%11-5).natAbs + prev ((x+5)/11))

def test (k x c : ℕ) : Prop :=
  c = 0 ∨ 3^(c-1) < digits k x ∨
    (Odd x ∧ ¬ 11 ∣ x ∧ 3^(c-1) < 1 + 2 *
      min (digits k (((x:ℤ)-1)/2)) (digits k (((x:ℤ)+1)/2))) ∨
    (x.Prime ∧ x ≠ 2 ∧ x ≠ 11 ∧ 3^(c-1) < 3 * digits k (((x:ℤ)+1)/2))

private theorem move (z : ℤ) :
    ((z+5)%11-5).natAbs + ((z+5)/11).natAbs ≤ z.natAbs := by
  by_cases h : (z+5)/11 = 0
  · omega
  rcases lt_or_gt_of_ne h with h|h <;> omega

private theorem columns (k : ℕ) (c : ℤ) (l : List Digit) :
    digits k (c + total l) ≤ c.natAbs + l.length := by
  induction k generalizing c l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨h,z,t,ev,cap,count⟩ := ElevenSparseDigits.peel l
    have rem : (c+total l+5)%11 = (c+z+5)%11 := by omega
    have quotient : (c+total l+5)/11 = (c+z+5)/11 + total h := by omega
    change ((c+total l+5)%11-5).natAbs + digits k ((c+total l+5)/11) ≤ _
    rw [rem,quotient]
    have up := ih ((c+z+5)/11) h
    have low := move (c+z)
    have bound : (c+z).natAbs ≤ c.natAbs+t := by
      rw [←Int.ofNat_le,Int.natCast_natAbs,Int.natCast_add,Int.natCast_natAbs]
      exact (abs_add_le c z).trans (add_le_add le_rfl cap)
    omega

private theorem digits_len (k : ℕ) (l : List Digit) :
    digits k (total l) ≤ l.length := by
  simpa using columns k 0 l

private theorem direct (k x : ℕ) (xp : 0 < x) : digits k x ≤ 3^dyads x := by
  obtain ⟨l,e,b⟩ := representation x xp
  rw [←e]
  exact (digits_len k l).trans b

private theorem price (k x c : ℕ) (xp : 0 < x) (ok : test k x c) : c ≤ dyads x := by
  by_contra! miss
  have toll : 3^dyads x ≤ 3^(c-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases ok with h|h|⟨odd,no,h⟩|⟨pr,n2,n11,h⟩
  · omega
  · exact (not_lt.mpr (direct k x xp)) (toll.trans_lt h)
  · obtain ⟨s,l,unit,e,b⟩ := Carry11.signed x xp odd no
    have hi := digits_len k l
    rcases le_total 0 s with positive|negative
    · rw [abs_of_nonneg positive] at unit
      have p : ((x:ℤ)-1)/2=total l := by omega
      rw [p] at h
      omega
    · rw [abs_of_nonpos negative] at unit
      have p : ((x:ℤ)+1)/2=total l := by omega
      rw [p] at h
      omega
  · let u := (x+1)/2
    have := Nat.odd_iff.mp (pr.odd_of_ne_two n2)
    have eq : x+1=2*u := by dsimp [u];omega
    have up : 0<u := by omega
    rw [ThresholdRepresentative.step_dyads pr n2 n11 eq up,pow_add,pow_one] at toll
    rw [show ((x:ℤ)+1)/2=(u:ℤ) by omega] at h
    have bound := direct k u up
    omega

private theorem sum_cost (s : Finset ℕ) (x : ℕ → ℕ) (xp : ∀ i ∈ s, 0 < x i) :
    dyads (∏ i ∈ s, x i) = ∑ i ∈ s, dyads (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [dyads]
  | insert i s im ih =>
    have other : ∀ j ∈ s, 0 < x j := fun j jm => xp _ (mem_insert_of_mem jm)
    rw [prod_insert im,sum_insert im,dyads_mul (xp i (mem_insert_self _ _)) (prod_pos other),ih other]

private theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) :
    dyads ((2^padicValNat 2 n+1)*(1+11^n.factorization 11))=padicValNat 2 n+1 := by
  obtain ⟨_,pr,bal⟩ := PhysicalMassCollision.balance hn hu
  let P := PhysicalMassCollision.ordinary n
  let a := padicValNat 2 n
  let b := n.factorization 11
  have eq := congrArg W bal
  rw [map_mul,map_mul W (2^(a+1)*11^b),map_mul W (2^(a+1)),map_pow,map_pow,
    two_weight,eleven_weight,map_prod,map_prod] at eq
  have same : (∏ p ∈ P,W (p+1)) = ∏ p ∈ P,W p := prod_congr rfl
    (fun p pm => (prime_weight (pr p pm).1 (pr p pm).2.1 (pr p pm).2.2).symm)
  rw [same] at eq
  have pos : 0 < ∏ p ∈ P,W p := prod_pos
    (fun p pm => (pr p pm).1.pos.trans_le (weight_ge (pr p pm).1.ne_zero))
  have final := Nat.eq_of_mul_eq_mul_right pos eq
  unfold dyads
  rw [final,Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow,Nat.factorization_pow]
  simp [Nat.prime_two.factorization,(show Nat.Prime 11 by decide).factorization,a]

end BalancedCut

open BalancedCut ThresholdRepresentative SeedOwnership1052 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu F f2 f11 rule
  change ∀ (s : Finset ℕ) (x k c : ℕ → ℕ) (r : ℕ),
    r * ∏ u ∈ s, x u = (2^padicValNat 2 n + 1)*(1 + 11^n.factorization 11) →
    (∀ u ∈ s, test (k u) (x u) (c u)) →
    (F r).factorization 2 + ∑ u ∈ s, c u ≤ padicValNat 2 n + 1
  intro s x k c r parts good
  have whole : 0 < r * ∏ u ∈ s, x u := by rw [parts];positivity
  have rp : 0 < r := Nat.pos_of_mul_pos_right whole
  have sp : 0 < ∏ u ∈ s, x u := Nat.pos_of_mul_pos_left whole
  have xp : ∀ u ∈ s, 0 < x u := by
    intro u um
    exact Nat.pos_of_dvd_of_pos (dvd_prod_of_mem x um) sp
  have total := BalancedCut.budget hn hu
  rw [←parts,dyads_mul rp sp,BalancedCut.sum_cost s x xp] at total
  rw [determined F f2 f11 rule rp.ne',←total]
  exact Nat.add_le_add_left (sum_le_sum
    (fun u um => BalancedCut.price _ _ _ (xp u um) (good u um))) _
