import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A signed-digit obstruction on every repeated prime-power layer.

Write F for a block and t for its dyadic cost. Split an odd F coprime
to eleven as a sign plus twice a sum of signed powers of eleven, using
at most (3^t-1)/2 terms. The first nonconstant term of F at eleven has
degree d >= 2*p^k when p^(k+1) divides the index, and its coefficient
is a sign up to degree 2*d-1. After peeling off d digits and subtracting
this sign, each of the next d zero digits forces an odd nonzero carry.
Summing the digit costs gives 10*d <= 3^t+1.

The earlier cutoff and cyclotomic estimates are included so that all
admissible choices may be made simultaneously on disjoint physical
blocks of the same integer.
-/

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

private def visitsBase (t p : ℕ) : ℕ :=
  if h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    (if p=t then 1 else 0) + ((p+1).primeFactorsList.attach.map (fun q => visitsBase t q.val)).sum
  else 0
termination_by p
decreasing_by exact small_factor h.1 h.2.1 q.property

def V (t n : ℕ) : ℕ := (n.primeFactorsList.map (visitsBase t)).sum

private theorem Vone (t : ℕ) : V t 1=0 := by simp [V]

private theorem Vmul (t : ℕ) {x y : ℕ} (hx : x≠0) (hy : y≠0) : V t (x*y)=V t x+V t y := by
  simpa [V] using ((Nat.perm_primeFactorsList_mul hx hy).map (visitsBase t)).sum_eq

private theorem Vprime (t : ℕ) {p : ℕ} (pr : p.Prime) : V t p=visitsBase t p := by simp [V,Nat.primeFactorsList_prime pr]

private theorem Vtwo (t : ℕ) : V t 2=0 := by
  rw [Vprime t Nat.prime_two]; conv_lhs => rw [visitsBase]
  simp

private theorem Veleven (t : ℕ) : V t 11=0 := by
  rw [Vprime t (by decide)]; conv_lhs => rw [visitsBase]
  simp

private theorem Vordinary (t : ℕ) {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p11 : p≠11) :
    V t p=(if p=t then 1 else 0)+V t (p+1) := by
  rw [Vprime t pr]; conv_lhs => rw [visitsBase]
  simp [pr,p2,p11,V]

private theorem Vpow (t : ℕ) {x : ℕ} (hx : x≠0) (a : ℕ) : V t (x^a)=a*V t x := by
  induction a with
  | zero => simp [Vone]
  | succ e ih => rw [pow_succ,Vmul t (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem Vprod (t : ℕ) (P : Finset ℕ) (f : ℕ→ℕ) (h : ∀p∈P,0<f p) : V t (∏p∈P,f p)=∑p∈P,V t (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [Vone]
  | insert i P im ih =>
    have good : ∀ p∈P,0<f p := fun p pm => h p (Finset.mem_insert_of_mem pm)
    rw [Finset.prod_insert im,Finset.sum_insert im,Vmul t (h i (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos good).ne',ih good]

private theorem visits_partition {P : Finset ℕ} {a b : ℕ} (t : ℕ)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠11)
    (balance : (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p)) :
    V t (2^a+1)+V t (1+11^b) = if t∈P then 1 else 0 := by
  have pp : ∀p∈P,0<p := fun p pm => (hp p pm).1.pos
  have pn : ∀p∈P,0<p+1 := fun p _ => Nat.succ_pos p
  have eq := congrArg (V t) balance
  rw [Vmul t (mul_ne_zero (by positivity) (by positivity)) (Finset.prod_pos pn).ne',
    Vmul t (mul_ne_zero (by positivity) (by positivity)) (Finset.prod_pos pp).ne',
    Vmul t (by positivity) (by positivity), Vmul t (by positivity) (by positivity),
    Vprod t P _ pn,Vprod t P _ pp,Vpow t (by decide) (a+1),Vpow t (by decide) b,Vtwo,Veleven] at eq
  have terms : (∑p∈P,V t p)=(if t∈P then 1 else 0)+∑p∈P,V t (p+1) := by
    calc (∑p∈P,V t p) = ∑p∈P, ((if p=t then 1 else 0)+V t (p+1)) :=
          Finset.sum_congr rfl (fun p pm => Vordinary t (hp p pm).1 (hp p pm).2.1 (hp p pm).2.2)
         _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [terms] at eq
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
theorem owners_add (p:ℕ) {u v:ℕ} (up:u≠0) (vp:v≠0):V p (u*v)=V p u+V p v:=Vmul p up vp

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

namespace PhysicalMassCollision
open Finset SeedOwnership1052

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

namespace ThresholdRepresentative
open Finset SeedOwnership1052

noncomputable def dyads (n:ℕ):ℕ:=(W n).factorization 2
noncomputable def mass (F:Finset ℕ) (n:ℕ):ℕ:=
  n.factorization 11+∑p∈F,((p+1).factorization 11)*V p n

theorem dyads_mul {x y:ℕ} (xp:0<x) (yp:0<y):dyads (x*y)=dyads x+dyads y:=by
  dsimp [dyads]
  rw [map_mul,Nat.factorization_mul (xp.trans_le (weight_ge xp.ne')).ne' (yp.trans_le (weight_ge yp.ne')).ne']
  rfl

private theorem mass_mul (F:Finset ℕ) {x y:ℕ} (xp:0<x) (yp:0<y):mass F (x*y)=mass F x+mass F y:=by
  simp only [mass,Nat.factorization_mul xp.ne' yp.ne',Finsupp.add_apply,owners_add _ xp.ne' yp.ne',
    Nat.mul_add,sum_add_distrib]
  omega

theorem bounded_with (P:Finset ℕ) (t:ℕ) (u:ℕ→ℕ) (u2:u 2=1)
    (um:∀{x y:ℕ},0<x → 0<y → u (x*y)=u x+u y)
    (step:∀{p k:ℕ},p.Prime → p≠2 → p≠11 → (p+1).factorization 11<t → p+1=2*k → 0<k → u p=1+u k):
    let F:=P.filter (fun p=>(p+1).factorization 11<t)
    ∀n:ℕ,0<n → (∀p∉P,V p n=0) → ∃z:ℤ,(z:ZMod (11^t))=(n:ZMod (11^t)) ∧ z%2=(n:ℤ)%2 ∧
      |z|≤(3:ℤ)^(u n)*11^(mass F n):=by
  classical
  intro F
  have m2:mass F 2=0:=by simp [mass,SeedOwnership1052.Vtwo,Nat.prime_two.factorization]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro pos good
    by_cases one:n=1
    · subst n;exact ⟨1,by norm_num,by decide,by simpa [mass,SeedOwnership1052.Vone] using (one_le_pow₀ (show (1:ℤ)≤3 by decide) (n:=u 1))⟩
    by_cases pp:n.Prime
    · by_cases two:n=2
      · subst n;exact ⟨2,by norm_num,by decide,by rw [u2,m2];norm_num⟩
      by_cases ele:n=11
      · subst n
        refine ⟨11,by norm_num,by decide,?_⟩
        have m11:mass F 11=1:=by simp [mass,SeedOwnership1052.Veleven,(show Nat.Prime 11 by decide).factorization_self]
        rw [m11,pow_one];norm_num;exact one_le_pow₀ (by norm_num)
      by_cases large:t≤(n+1).factorization 11
      · have hit:11^t∣n+1:=((show Nat.Prime 11 by decide).pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr large
        have eq:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
        push_cast at eq
        refine ⟨-1,by push_cast;linear_combination -eq,by have := Nat.odd_iff.mp (pp.odd_of_ne_two two);omega,?_⟩
        have dy:1≤(3:ℤ)^u n:=one_le_pow₀ (by norm_num)
        have e:1≤(11:ℤ)^mass F n:=one_le_pow₀ (by norm_num)
        simpa using (mul_le_mul dy e (by decide) (by positivity))
      let k:=(n+1)/2
      have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two two)
      have form:n+1=2*k:=by dsimp [k];omega
      have kp:0<k:=by omega
      have rep (p:ℕ):V p n=(if n=p then 1 else 0)+V p k:=by
        rw [SeedOwnership1052.Vordinary p pp two ele,form,owners_add _ (by decide) kp.ne',SeedOwnership1052.Vtwo,zero_add]
      have ng:n∈P:=by by_contra h;have zero:=good n h;rw [rep,if_pos rfl] at zero;omega
      have entry:n∈F:=mem_filter.mpr ⟨ng,by omega⟩
      have next (p:ℕ) (pm:p∉P):V p k=0:=by have z:=good p pm;rw [rep] at z;omega
      obtain ⟨z,modz,_,size⟩:=ih k (by dsimp [k];omega) kp next
      have uk:u n=1+u k:=step pp two ele (by omega) form kp
      have val:(n+1).factorization 11=k.factorization 11:=by
        rw [form,Nat.factorization_mul (by decide) kp.ne',Finsupp.add_apply]
        simp [Nat.prime_two.factorization]
      have s:mass F n=mass F k:=by
        simp only [mass,pp.factorization,Finsupp.single_eq_of_ne (Ne.symm ele),zero_add,rep,Nat.mul_add,sum_add_distrib]
        have add:(∑p∈F,(p+1).factorization 11*(if n=p then 1 else 0))=(n+1).factorization 11:=by
          simp [mul_ite,entry]
        rw [add,val]
      have grow:1≤(3:ℤ)^u k*11^mass F k:=by
        have l:1≤(3:ℤ)^u k:=one_le_pow₀ (by norm_num)
        have r:1≤(11:ℤ)^mass F k:=one_le_pow₀ (by norm_num)
        simpa using (mul_le_mul l r (by decide) (by positivity))
      refine ⟨2*z-1,?_,by omega,?_⟩
      · have eq:=congrArg (fun x:ℕ=>(x:ZMod (11^t))) form
        push_cast at eq ⊢
        rw [modz];linear_combination -eq
      · have bound:=abs_sub_le (2*z) 0 1
        rw [sub_zero,zero_sub,abs_neg,abs_one,abs_mul,show |(2:ℤ)|=2 by decide] at bound
        rw [uk,s,pow_add,pow_one];nlinarith only [bound,size,grow]
    · obtain ⟨x,y,xs,ys,xy⟩:=(Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have xp:0<x:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,zero_mul] at xy;omega
      have yp:0<y:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at xy;omega
      have outside (p:ℕ) (pm:p∉P):V p x=0 ∧ V p y=0:=by
        have rate:=good p pm;rw [←xy,owners_add _ xp.ne' yp.ne'] at rate;omega
      obtain ⟨u,uc,uo,ub⟩:=ih x xs xp (fun p pm=>(outside p pm).1)
      obtain ⟨v,vc,vo,vb⟩:=ih y ys yp (fun p pm=>(outside p pm).2)
      refine ⟨u*v,by push_cast;rw [uc,vc,←Nat.cast_mul,xy],?_,?_⟩
      · rw [←xy,Nat.cast_mul,Int.mul_emod,uo,vo,←Int.mul_emod]
      rw [←xy,abs_mul,um xp yp,mass_mul F xp yp,pow_add,pow_add]
      nlinarith only [mul_le_mul ub vb (abs_nonneg _) (by positivity)]

end ThresholdRepresentative

namespace ThresholdRepresentative
open Finset SeedOwnership1052

def seen (H:Finset ℕ) (n:ℕ):ℕ:=∑p∈H,V p n

theorem seen_mul (H:Finset ℕ) {x y:ℕ} (xp:0<x) (yp:0<y):seen H (x*y)=seen H x+seen H y:=by
  simp [seen,owners_add _ xp.ne' yp.ne',sum_add_distrib]

private theorem step_seen (H:Finset ℕ) {p k:ℕ} (pr:p.Prime) (n2:p≠2) (n11:p≠11)
    (form:p+1=2*k) (kp:0<k):seen H p=(if p∈H then 1 else 0)+seen H k:=by
  classical
  simp only [seen,SeedOwnership1052.Vordinary _ pr n2 n11,form,owners_add _ (by decide : 2≠0) kp.ne',
    SeedOwnership1052.Vtwo,zero_add,sum_add_distrib]
  simp

private theorem step_dyads {p k:ℕ} (pr:p.Prime) (n2:p≠2) (n11:p≠11)
    (form:p+1=2*k) (kp:0<k):dyads p=1+dyads k:=by
  change (W p).factorization 2=_
  rw [prime_weight pr n2 n11,form]
  exact (dyads_mul (by decide : 0<2) kp).trans (by rw [dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two])

theorem seen_le (H:Finset ℕ) (n:ℕ) (np:0<n):seen H n≤dyads n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases one:n=1
    · subst n;simp [seen,SeedOwnership1052.Vone]
    by_cases pp:n.Prime
    · by_cases two:n=2
      · subst n;simp [seen,SeedOwnership1052.Vtwo]
      by_cases el:n=11
      · subst n;simp [seen,SeedOwnership1052.Veleven]
      let k:=(n+1)/2
      have od:=Nat.odd_iff.mp (pp.odd_of_ne_two two)
      have eq:n+1=2*k:=by dsimp [k];omega
      have kp:0<k:=by omega
      have smaller:=ih k (by dsimp [k];omega) kp
      rw [step_seen H pp two el eq kp,step_dyads pp two el eq kp]
      split_ifs <;> omega
    · obtain ⟨x,y,xs,ys,xy⟩:=(Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have xp:0<x:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,zero_mul] at xy;omega
      have yp:0<y:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at xy;omega
      rw [←xy,seen_mul H xp yp,dyads_mul xp yp]
      exact Nat.add_le_add (ih x xs xp) (ih y ys yp)

theorem saved (P:Finset ℕ) (t:ℕ):
    let F:=P.filter (fun p=>(p+1).factorization 11<t)
    let H:=P.filter (fun p=>t≤(p+1).factorization 11)
    ∀n:ℕ,0<n → (∀p∉P,V p n=0) → ∃z:ℤ,(z:ZMod (11^t))=(n:ZMod (11^t)) ∧ z%2=(n:ℤ)%2 ∧
      |z|≤(3:ℤ)^(dyads n-seen H n)*11^(mass F n):=by
  classical
  intro F H
  let u (x:ℕ):=dyads x-seen H x
  have two:u 2=1:=by simp [u,dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two,seen,SeedOwnership1052.Vtwo]
  apply bounded_with P t u two
  · intro x y xp yp
    dsimp [u];rw [seen_mul H xp yp,dyads_mul xp yp]
    have xh:=seen_le H x xp
    have yh:=seen_le H y yp
    omega
  · intro p k pp p2 p11 low eq kp
    dsimp [u];rw [step_seen H pp p2 p11 eq kp,step_dyads pp p2 p11 eq kp]
    have not:p∉H:=fun h=>Nat.not_le_of_lt low (mem_filter.mp h).2
    rw [if_neg not,zero_add]
    have bound:=seen_le H k kp
    omega

end ThresholdRepresentative

namespace ElevenRootSurplus
open Finset ThresholdRepresentative SeedOwnership1052

private theorem tight_step (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p11 : p≠11)
    (tight : seen S p=dyads p) :
    p∈S ∧ seen S ((p+1)/2)=dyads ((p+1)/2) := by
  let k := (p+1)/2
  have od := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
  have eq : p+1=2*k := by dsimp [k]; omega
  have kp : 0<k := by omega
  have le := seen_le S k kp
  rw [ThresholdRepresentative.step_seen S hp p2 p11 eq kp,
      ThresholdRepresentative.step_dyads hp p2 p11 eq kp] at tight
  split_ifs at tight with h
  · exact ⟨h,by change seen S k=dyads k; omega⟩
  · omega

theorem tight_residues (S : Finset ℕ) (x : ℕ) (xp : 0<x) (tight : seen S x=dyads x) :
    x%120=1 ∨ x%120=11 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · subst x; decide
    by_cases pr : x.Prime
    · by_cases two : x=2
      · subst x
        simp [seen,SeedOwnership1052.Vtwo,dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two] at tight
      by_cases eleven : x=11
      · subst x; decide
      let k := (x+1)/2
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two two)
      have eq : x+1=2*k := by dsimp [k]; omega
      have kp : 0<k := by omega
      rcases ih k (by dsimp [k];omega) kp (tight_step S pr two eleven tight).2 with a|b
      · left; omega
      · have dvd : 3∣x := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dvd
        omega
    · obtain ⟨u,v,ul,vl,uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
      have up : 0<u := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at uv; omega
      have vp : 0<v := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at uv; omega
      rw [←uv,seen_mul S up vp,dyads_mul up vp] at tight
      have lu := seen_le S u up
      have lv := seen_le S v vp
      rcases ih u ul up (by omega) with a|a <;> rcases ih v vl vp (by omega) with b|b <;>
        rw [←uv,Nat.mul_mod,a,b] <;> decide

theorem tight_prime (S : Finset ℕ) {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p11 : p≠11)
    (tight : seen S p=dyads p) : p∈S ∧ p%240=1 := by
  obtain ⟨mem,eq⟩ := tight_step S pr p2 p11 tight
  refine ⟨mem,?_⟩
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two p2)
  rcases tight_residues S ((p+1)/2) (by omega) eq with a|b
  · omega
  · have dvd : 3∣p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dvd
    omega

private theorem no_root {p b : ℕ} (pr : p.Prime) (pay : 11∣p+1) (eff : p%8=1)
    (hb : b%4=2) (root : p∣11^b+1) : False := by
  let _ : Fact p.Prime := ⟨pr⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ps : p%4=1 := by omega
  have ns : ¬ IsSquare ((11:ℕ):ZMod p) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=11) ps (by decide)]
    rw [←ZMod.natCast_mod p 11,show p%11=10 by omega]
    decide +kernel
  have nz : ((11:ℕ):ZMod p)≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  have neg := (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left (fun h=> ns ((ZMod.euler_criterion p nz).mpr h))
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr root
  push_cast at zero
  have endp := eq_neg_of_add_eq_zero_left zero
  have loop : (11:ZMod p)^(2*b)=1 := by rw [mul_comm,pow_mul,endp]; norm_num
  have odd : Odd (b/2) := Nat.odd_iff.mpr (by omega)
  have ex : p/2*(b/2)=(2*b)*(p/8) := by
    have e : p/2=4*(p/8) := by omega
    have f : b=2*(b/2) := by omega
    conv_rhs => rw [f]
    rw [e]; ring
  have impossible : (-1:ZMod p)=1 := calc
    _ = (((11:ℕ):ZMod p)^(p/2))^(b/2) := by rw [neg,odd.neg_one_pow]
    _ = ((11:ZMod p)^(2*b))^(p/8) := by norm_cast; rw [←pow_mul,ex,pow_mul]
    _ = 1 := by rw [loop,one_pow]
  have vanish : ((2:ℕ):ZMod p)=0 := by change (2:ZMod p)=0; linear_combination -impossible
  have pd := (ZMod.natCast_eq_zero_iff _ _).mp vanish
  have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp pd
  omega

theorem root_cost (S : Finset ℕ) (pays : ∀w∈S, 11∣w+1) {q b : ℕ}
    (qp : q.Prime) (q2 : q≠2) (hb : b%4=2) (root : q∣11^b+1) :
    seen S q+1≤dyads q := by
  have q11 : q≠11 := by
    rintro rfl
    have e : 11∣11^b := dvd_pow_self _ (by omega)
    omega
  by_contra! denied
  have le := seen_le S q qp.pos
  obtain ⟨mem,res⟩ := tight_prime S qp q2 q11 (by omega)
  exact no_root qp (pays q mem) (by omega) hb root

end ElevenRootSurplus

namespace ElevenOrderBlocks
open Finset SeedOwnership1052

def seed (m:ℕ):ℕ:=121^m+1
noncomputable def block (m d:ℕ):ℕ:=∏q∈(seed m).primeFactors.filter (fun q=>orderOf (-121:ZMod q)=d),q

theorem positive (m d:ℕ):0<block m d:=prod_pos (fun _ qm=>(Nat.prime_of_mem_primeFactors (mem_filter.mp qm).1).pos)

private theorem ord {q d:ℕ} (od:Odd d):orderOf (-121:ZMod q)∣d ↔ q∣seed d:=by
  rw [orderOf_dvd_iff_pow_eq_one,od.neg_pow,seed,←ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

theorem nested {m t:ℕ} (ko:Odd m):seed t∣seed (t*m):=by
  simpa only [seed,pow_mul,one_pow] using ko.nat_add_dvd_pow_add_pow (x:=121^t) (y:=1)

theorem split {m t:ℕ} (mo:Odd m) (sq:Squarefree (seed m)) (tm:t∣m):
    (∏e∈t.divisors,block m e)=seed t:=by
  classical
  obtain ⟨k,eq⟩:=tm
  have od:=Nat.odd_mul.mp (eq ▸ mo)
  have into:seed t∣seed m:=eq ▸ nested od.2
  let f (q:ℕ):=orderOf (-121:ZMod q)
  have fibers:(seed m).primeFactors.filter (fun q=>f q∈t.divisors)=(seed t).primeFactors:=by
    ext p;constructor
    · intro pm;obtain ⟨pf,fd⟩:=mem_filter.mp pm
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pf,(ord od.1).mp (Nat.mem_divisors.mp fd).1,Nat.succ_ne_zero _⟩
    · intro pm;obtain ⟨pp,pd,_⟩:=Nat.mem_primeFactors.mp pm
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pd.trans into,Nat.succ_ne_zero _⟩,
        Nat.mem_divisors.mpr ⟨(ord od.1).mpr pd,od.1.pos.ne'⟩⟩
  change (∏e∈t.divisors,∏q∈(seed m).primeFactors.filter (fun q=>f q=e),q)=seed t
  rw [prod_fiberwise_eq_prod_filter,fibers,Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd into)]

theorem layer {m p k:ℕ} (mo:Odd m) (sq:Squarefree (seed m)) (pp:p.Prime) (hit:p^(k+1)∣m):
    seed (p^k)*block m (p^(k+1))=seed (p^(k+1)):=by
  have n0:=(split mo sq ((pow_dvd_pow p (Nat.le_succ k)).trans hit))
  have n1:=split mo sq hit
  rw [Nat.prod_divisors_prime_pow pp] at n0 n1
  rw [prod_range_succ,n0] at n1
  exact n1

end ElevenOrderBlocks

namespace ElevenRootSurplus
open Finset SeedOwnership1052 ThresholdRepresentative

noncomputable def excess (S : Finset ℕ) (x : ℕ) := dyads x - seen S x

theorem excess_mul (S : Finset ℕ) {x y : ℕ} (xp : 0<x) (yp : 0<y) :
    excess S (x*y)=excess S x+excess S y := by
  rw [excess,dyads_mul xp yp,seen_mul S xp yp]
  have a:=seen_le S x xp
  have b:=seen_le S y yp
  dsimp [excess]
  omega

private theorem excess_dvd (S : Finset ℕ) {x y : ℕ} (yp:0<y) (dv:x∣y):excess S x≤excess S y:=by
  obtain ⟨z,rfl⟩:=dv
  rw [excess_mul S (Nat.pos_of_mul_pos_right yp) (Nat.pos_of_mul_pos_left yp)]
  omega

end ElevenRootSurplus

namespace DoubleExponentCardinality
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one S_sq five_dvd_two_pow_add_one prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open Polynomial
private theorem factor_at {M m d : ℕ} (hd : d∣m) (lt : d < m) :
    ((M:ℤ)^d-1)*((cyclotomic m ℤ).eval (M:ℤ)) ∣ (M:ℤ)^m-1 := by
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨hd,lt⟩)
  simpa using map_dvd (evalRingHom (M:ℤ)) h

private theorem primitive_squarefree {M m : ℕ} (big : 4≤M) (odd : Odd m) (mm : 1 < m)
    (sf : Squarefree (M^m+1)) : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣M^m+1 ∧ orderOf (-(M:ZMod p))=m := by
  classical
  let C := (cyclotomic (2*m) ℤ).eval (M:ℤ)
  let B := M^m
  have bg : 1 < B := Nat.one_lt_pow (by omega) (by omega)
  have cg := sub_one_lt_natAbs_cyclotomic_eval (q:=M) (n:=2*m) (by omega) (by omega)
  have cl : 2 < C.natAbs := by dsimp [C]; omega
  have natB : (B:ℤ)=(M:ℤ)^m := by simp [B]
  have fac := factor_at (M:=M) (m:=2*m) (d:=m) (dvd_mul_left m 2) (by omega)
  have facEq : (M:ℤ)^(2*m)-1=((B:ℤ)-1)*((B:ℤ)+1) := by rw [natB,Nat.mul_comm 2 m,pow_mul]; ring
  have old : ((B:ℤ)-1)≠0 := by omega
  change ((M:ℤ)^m-1)*C ∣ (M:ℤ)^(2*m)-1 at fac
  rw [←natB,facEq] at fac
  obtain ⟨w,hw⟩ := fac
  have cdz : C∣(B:ℤ)+1 := ⟨w,mul_left_cancel₀ old (by simpa [mul_assoc] using hw)⟩
  have cd : C.natAbs∣B+1 := by
    have z : C∣((B+1:ℕ):ℤ) := by exact_mod_cast cdz
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z
  have oddprime : ∃ p∈C.natAbs.primeFactors, p≠2 := by
    by_contra! fail
    have sub : C.natAbs.primeFactors⊆{2} := by intro p hp; exact mem_singleton.mpr (fail p hp)
    have dv := Finset.prod_dvd_prod_of_subset C.natAbs.primeFactors {2} (fun x => x) sub
    rw [Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd cd)] at dv
    have lim := Nat.le_of_dvd (by decide : 0<2) (by simpa using dv : C.natAbs∣2)
    omega
  obtain ⟨p,pm,ne⟩ := oddprime
  have pp := Nat.prime_of_mem_primeFactors pm
  have pc := Nat.dvd_of_mem_primeFactors pm
  have pd := pc.trans cd
  have test (j : ℕ) (od : Odd j) : (-(M:ZMod p))^j=1 ↔ p∣M^j+1 := by
    rw [od.neg_pow,←ZMod.natCast_eq_zero_iff]; push_cast
    constructor <;> intro h <;> linear_combination -h
  let k := orderOf (-(M:ZMod p))
  have km : k∣m := orderOf_dvd_iff_pow_eq_one.mpr ((test m odd).mpr pd)
  refine ⟨p,pp,ne,pd,?_⟩
  change k=m
  by_contra unequal
  have lt : k < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) km) unequal
  have small := (test k (odd.of_dvd_nat km)).mp (pow_orderOf_eq_one _)
  have smallz : (p:ℤ)∣(M:ℤ)^k+1 := by exact_mod_cast small
  have fact2 := factor_at (M:=M) (mul_dvd_mul_left 2 km) (by omega : 2*k < 2*m)
  have lp : (p:ℤ)∣(M:ℤ)^(2*k)-1 := by
    have eq : (M:ℤ)^(2*k)-1=((M:ℤ)^k-1)*((M:ℤ)^k+1) := by rw [Nat.mul_comm 2 k,pow_mul]; ring
    rw [eq]; exact smallz.mul_left _
  have pcz : (p:ℤ)∣C := Int.natAbs_dvd_natAbs.mp (by simpa using pc)
  have two := (mul_dvd_mul lp pcz).trans fact2
  rw [facEq] at two
  have nb : ((B-1:ℕ):ℤ)=(B:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1≤B)]; norm_num
  rw [←nb] at two
  have powdiv : p^2∣(B-1)*(B+1) := by simpa [pow_two] using (show p*p∣(B-1)*(B+1) by exact_mod_cast two)
  have no : ¬p∣B-1 := by
    intro h
    have div := Nat.dvd_sub pd h
    have p2 : p∣2 := by simpa [show B+1-(B-1)=2 by omega] using div
    exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp p2)
  have cop := (pp.coprime_iff_not_dvd.mpr no).pow_left 2
  exact (Nat.squarefree_iff_prime_squarefree.mp sf) p pp (by simpa [pow_two] using cop.dvd_of_dvd_mul_left powdiv)

private theorem seeds_sf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n%4=2)
    (he : n.factorization 11%4=2) : Squarefree (2^padicValNat 2 n+1) ∧ Squarefree (11^(n.factorization 11)+1) := by
  let a := padicValNat 2 n
  let b := n.factorization 11
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  have roots := prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)
  have ae : a=(a/2)*2 := by dsimp [a]; omega
  have be : b=(b/2)*2 := by dsimp [b]; omega
  have bp : 0<b := by dsimp [b]; omega
  have ap : 0<a := by dsimp [a]; omega
  have nod (c : ℕ) : ¬11∣c^2+1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff (c^2+1) 11).mpr h
    push_cast at z
    have S : (c:ZMod 11)^2=-1 := by linear_combination z
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one S) (by decide)
  have noB : ¬11∣2^a+1 := by rw [ae,pow_mul]; apply nod
  have noE : ¬11∣11^b+1 := by rw [be,pow_mul]; apply nod
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    change p*p∣2^a+1 at sq
    have pr := (dvd_mul_right p p).trans sq
    have two : p≠2 := by
      rintro rfl
      have e : 2∣2^a := dvd_pow_self 2 ap.ne'
      omega
    have ne11 : p∉({11}:Finset ℕ) := fun h => noB (mem_singleton.mp h ▸ pr)
    exact S_sq hP roots E pp two ne11 ((sq.mul_right _).mul_right _)
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    change p*p∣11^b+1 at sq
    have pr := (dvd_mul_right p p).trans sq
    have two : p≠2 := by
      rintro rfl
      have mod4 : (11^b)%4=1 := by rw [be,Nat.mul_comm,pow_mul,Nat.pow_mod]; norm_num
      omega
    have ne11 : p∉({11}:Finset ℕ) := fun h => noE (mem_singleton.mp h ▸ pr)
    have sq' : p*p∣1+11^n.factorization 11 := by simpa [add_comm,b] using sq
    exact S_sq hP roots E pp two ne11 ((sq'.mul_left _).mul_right _)

private theorem lift_square_seed {M a k : ℕ} (ha : a%4=2) (kd : k∣a/2) :
    (M^2)^k+1∣M^a+1 := by
  obtain ⟨w,hw⟩ := kd
  have ow := (Nat.odd_mul.mp (show Odd (k*w) by rw [←hw]; exact Nat.odd_iff.mpr (by omega))).2
  have ae : a=2*(k*w) := by omega
  simpa [ae,pow_mul] using ow.nat_add_dvd_pow_add_pow ((M^2)^k) 1

end DoubleExponentCardinality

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

namespace Clip257
open Finset

theorem cap {D C : ℕ} (T H : Finset ℕ) (g h : ℕ → ℕ)
    (step : ∀ N ≤ D, N ≤ C + (∑ x ∈ T, if g x < N then g x else 0) +
      (∑ x ∈ H, if h x < N then h x else 0)) :
    D ≤ C * 2^(T.card + H.card) := by
  let s := T.disjSum H
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim g h
  let f := fun x => min D (w x)
  have cut : ∀ N ≤ D, N ≤ C + ∑ x ∈ s with f x < N, f x := by
    intro N hn
    rw [sum_filter]
    have eq : ∀ x, (if f x < N then f x else 0) = if w x < N then w x else 0 := by
      intro x; unfold f; split_ifs <;> omega
    simp_rw [eq]
    unfold s
    rw [sum_disjSum,← add_assoc]
    exact step N hn
  have pay := packed s f C (fun x _ => cut _ (min_le_left ..))
  have last := le_trans (cut D le_rfl) (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (f:=f) (filter_subset _ _) (by intros;omega)) C)
  have sc : s.card = T.card + H.card := card_disjSum ..
  rw [←sc]
  exact last.trans pay

end Clip257

namespace Exponent11
open Finset

def Prefix (A F : ℤ) (α D : ℕ) : Prop :=
  |A| ≤ 2*11^α ∧ ∀ N : ℕ, 0 < N → N ≤ D →
  ∃ c : ℤ, (c : ZMod (11^N)) = (↑(A*F) : ZMod (11^N)) ∧
    |c| ≤ 11^(N-1) ∧ ¬ A ∣ c

end Exponent11

namespace Exponent11
open Finset

private theorem terms {x : ℤ} (hx : 1 ≤ x) (h : ℕ) (hp : 0 < h) :
    ∃ c : ℤ, (x+1)*c=1-(-x)^h ∧ |c| ≤ x^(h-1) := by
  have d : x+1 ∣ 1-(-x)^h := by
    obtain ⟨c,hc⟩ := sub_dvd_pow_sub_pow (-x) 1 h
    rw [one_pow] at hc
    exact ⟨c,by linear_combination -hc⟩
  obtain ⟨c,hc⟩ := d
  refine ⟨c,hc.symm,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < x+1 by omega)
  calc
    _ = |(x+1)*c| := by rw [abs_mul,abs_of_pos (show 0 < x+1 by omega)]
    _ ≤ |(1:ℤ)|+|(-x)^h| := by rw [←hc];exact abs_sub _ _
    _ = 1+x^(h-1)*x := by
      rw [abs_one,abs_pow,abs_neg,abs_of_pos (show 0 < x by omega)]
      congr 1
      rw [←pow_succ, Nat.sub_add_cancel hp]
    _ ≤ _ := by nlinarith only [one_le_pow₀ hx (n:=h-1)]

private theorem nonzero {X : ℤ} {A p q h : ℕ}
    (big : 0 < X+1) (small : X+1 < A)
    (base : (X+1)*A=1-(-X)^q)
    (cop : q.Coprime (p*h)) {c : ℤ} (e : (X^p+1)*c=1-(-X)^(p*h)) :
    ¬ (A:ℤ) ∣ c := by
  intro bad
  have van : ((A:ℤ) : ZMod A) = 0 := by simp
  have fst : ((-X:ℤ) : ZMod A)^q = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod A) base
    rw [Int.cast_mul,van,mul_zero,Int.cast_sub,Int.cast_one,Int.cast_pow] at h
    exact (sub_eq_zero.mp h.symm).symm
  have snd : ((-X:ℤ) : ZMod A)^(p*h) = 1 := by
    have z : (c : ZMod A) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr bad
    have h := congrArg (Int.cast : ℤ → ZMod A) e
    rw [Int.cast_mul,z,mul_zero,Int.cast_sub,Int.cast_one,Int.cast_pow] at h
    exact (sub_eq_zero.mp h.symm).symm
  have one := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one fst) (orderOf_dvd_of_pow_eq_one snd)
  rw [cop.gcd_eq_one] at one
  have eq := orderOf_dvd_iff_pow_eq_one.mp one
  rw [pow_one,Int.cast_neg] at eq
  have zz : ((↑(X+1)) : ZMod A) = 0 := by
    rw [Int.cast_add,Int.cast_one,←eq,add_neg_cancel]
  exact (not_le.mpr small) (Int.le_of_dvd big ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zz))

private theorem prefix_eq {R : Type} [CommRing R] {y z w : R} {q h : ℕ}
    (d : h ≤ q) (zero : (-y)^h = 0)
    (l : (y+1)*z=1-(-y)^h) (r : (y+1)*w=1-(-y)^q) :
    z = w := by
  have zq : (-y)^q = 0 := by
    rw [←Nat.add_sub_of_le d, pow_add,zero,zero_mul]
  rw [zero] at l
  rw [zq] at r
  have step : (-y)*(z-w)=z-w := by linear_combination r-l
  have step' (k : ℕ) : (-y)^k*(z-w)=z-w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,mul_assoc,step,ih]
  have eq := step' h
  rw [zero,zero_mul] at eq
  exact sub_eq_zero.mp eq.symm

theorem prefixPair {A p q D : ℕ} {F : ℤ} (p0 : 0 < p) (qpr : Nat.Prime q)
    (cop : q.Coprime p) (po : Odd p) (qo : Odd q) (D0 : 2 ≤ D)
    (base : ((11:ℤ)^D+1)*A=((11:ℤ)^D)^q+1)
    (corner : (((11:ℤ)^D)^p+1)*(A*F)=(((11:ℤ)^D)^p)^q+1) :
    Prefix A F (D*(q-1)) (p*(D*(q-1))) := by
  let X : ℤ := (11:ℤ)^D
  change (X+1)*A=X^q+1 at base
  change (X^p+1)*(A*F)=(X^p)^q+1 at corner
  have lo : (121:ℤ) ≤ X := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 11) D0
  have q3 : 3 ≤ q := by have := qpr.two_le; have := Nat.odd_iff.mp qo; omega
  have u : X+1 < A := by
    have large := pow_le_pow_right₀ (by omega : (1:ℤ) ≤ X) q3
    have basic : (X+1)*(X+1) < X^3+1 := by
      nlinarith only [lo,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg X),sq_nonneg (X-1)]
    exact lt_of_mul_lt_mul_left (a:=X+1) (by rw [base];omega) (by omega)
  constructor
  · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ A),pow_mul]
    change (A:ℤ) ≤ 2*X^(q-1)
    have xq : X^q=X^(q-1)*X := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]
    rw [xq] at base
    apply le_of_mul_le_mul_left _ (show 0 < X+1 by omega)
    nlinarith only [base, one_le_pow₀ (by omega : (1:ℤ) ≤ X) (n:=q-1),
      mul_nonneg (by omega : 0 ≤ X) (by positivity : 0 ≤ X^(q-1))]
  intro N N0 Nr
  let k := (N-1)/(D*p)+1
  have dp : 0 < D*p := Nat.mul_pos (by omega) p0
  have k0 : 0 < k := Nat.succ_pos _
  have kn : D*p*(k-1) ≤ N-1 := by
    unfold k; rw [Nat.add_sub_cancel];exact Nat.mul_div_le _ _
  have nk : N ≤ D*p*k := by
    unfold k
    have h := Nat.lt_mul_div_succ (N-1) dp
    omega
  have kq : k < q := by
    have l : D*p*(k-1) < D*p*(q-1) :=
      calc
        _ ≤ N-1 := kn
        _ < N := by omega
        _ ≤ _ := by simpa only [mul_assoc,mul_left_comm,mul_comm] using Nr
    have := Nat.lt_of_mul_lt_mul_left l
    omega
  obtain ⟨c,e,b⟩ := terms (one_le_pow₀ (by omega : (1:ℤ) ≤ X) (n:=p)) k k0
  refine ⟨c,?_,?_,?_⟩
  · have z : (-(↑(X^p) : ZMod (11^N)))^k = 0 := by
      have e : ((↑(X^p) : ZMod (11^N)))^k = 0 := by
        rw [←Int.cast_pow]
        have dvd : (11:ℤ)^N ∣ (X^p)^k := by
          unfold X
          rw [←pow_mul,←pow_mul]
          exact pow_dvd_pow 11 (by rwa [←mul_assoc])
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        exact_mod_cast dvd
      rw [neg_pow,e,mul_zero]
    apply prefix_eq kq.le z
    · have hw := congrArg (Int.cast : ℤ → ZMod (11^N)) e
      rwa [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_one,
        Int.cast_pow (-_), Int.cast_neg] at hw
    · rw [qo.neg_pow,sub_neg_eq_add,add_comm (1:ZMod (11^N))]
      have hw := congrArg (Int.cast : ℤ → ZMod (11^N)) corner
      rwa [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_add,Int.cast_one,Int.cast_pow (X^p)] at hw
  · apply b.trans
    unfold X
    rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ (by decide) (by rwa [←mul_assoc])
  · apply nonzero (by omega : 0 < X+1) u (q:=q) (p:=p) (h:=k)
    · rw [qo.neg_pow,sub_neg_eq_add,add_comm (1:ℤ)];exact base
    · exact cop.mul_right (qpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt k0 kq))
    · rw [pow_mul,po.neg_pow];exact e

theorem prefixSingle {p D : ℕ} {F : ℤ}
    (base : ((11:ℤ)^D+1)*F=11^(p*D)+1) :
    Prefix ((11:ℤ)^D+1) F D (p*D) := by
  have lo : (1:ℤ) ≤ 11^D := one_le_pow₀ (by decide)
  constructor
  · rw [abs_of_pos (by omega : 0 < (11:ℤ)^D+1)];omega
  intro N _ le
  refine ⟨1,?_,?_,?_⟩
  · have h : (↑((11:ℤ)^(p*D)) : ZMod (11^N)) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact_mod_cast (pow_dvd_pow (11:ℤ) le)
    rw [base,Int.cast_add,h,zero_add]
  · rw [abs_one]; exact one_le_pow₀ (by decide)
  · exact fun bad => by have := Int.le_of_dvd (by decide : (0:ℤ) < 1) bad; omega

end Exponent11

/- Disjoint costs on all prime-power and mixed two-prime order layers of the eleven seed. -/

namespace HighOrder11
open Finset Polynomial ElevenOrderBlocks
open scoped Pointwise

theorem seed_factors {h : ℕ} (odd : Odd h) :
    ∏ d ∈ h.divisors, (cyclotomic (2*d) ℤ).eval 121 = (seed h : ℤ) := by
  have cp : Nat.Coprime 2 h := Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  have self (j : ℕ) (pos : 0 < j) :
      (∏ d ∈ j.divisors, (cyclotomic d ℤ).eval 121) = (121:ℤ)^j-1 := by
    have e := congrArg (eval (121:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one pos ℤ)
    rwa [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at e
  have all := self (2*h) (Nat.mul_pos (by decide) odd.pos)
  rw [Nat.divisors_mul,Finset.mul_def,Finset.prod_image
    (fun u hu v hv huv => cp.mul_injOn_divisors hu hv huv),Finset.prod_product,
    Nat.prime_two.divisors,prod_insert (by decide : 1 ∉ ({2} : Finset ℕ)),prod_singleton] at all
  simp only [one_mul] at all
  rw [self h odd.pos, mul_comm 2 h,pow_mul] at all
  have ne : (121:ℤ)^h - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by decide : (1:ℤ) < 121) odd.pos.ne').ne'
  apply mul_left_cancel₀ ne
  rw [all]
  unfold seed
  push_cast
  ring

theorem block_eq {m : ℕ} (mo : Odd m) (sq : Squarefree (seed m))
    {h : ℕ} (hd : h ∣ m) :
    (block m h : ℤ) = (cyclotomic (2*h) ℤ).eval 121 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have odd := Odd.of_dvd_nat mo hd
    have hm : h ∈ h.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,odd.pos.ne'⟩
    have prod : (∏ d ∈ h.divisors, (block m d : ℤ)) =
        ∏ d ∈ h.divisors, (cyclotomic (2*d) ℤ).eval 121 := by
      rw [seed_factors odd,← Nat.cast_prod,ElevenOrderBlocks.split mo sq hd]
    rw [←prod_erase_mul _ _ hm,←prod_erase_mul h.divisors
      (fun d => (cyclotomic (2*d) ℤ).eval 121) hm] at prod
    have rest : (∏ d ∈ h.divisors.erase h, (cyclotomic (2*d) ℤ).eval 121) =
        ∏ d ∈ h.divisors.erase h, (block m d : ℤ) := by
      apply prod_congr rfl
      intro d dm
      obtain ⟨ne,hv⟩ := mem_erase.mp dm
      have dh := (Nat.mem_divisors.mp hv).1
      exact (ih d (lt_of_le_of_ne (Nat.le_of_dvd odd.pos dh) ne) (dh.trans hd)).symm
    rw [rest] at prod
    apply mul_left_cancel₀ _ prod
    exact (Finset.prod_pos (fun d _ => (show (0:ℤ)<block m d by exact_mod_cast positive m d))).ne'

end HighOrder11

namespace Exponent11
open Finset

def Width (A F : ℤ) (α P δ : ℕ) : Prop :=
  |A| ≤ 2*11^α ∧ ∀ N : ℕ, δ < N → N ≤ P →
  ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ N ≤ m+δ ∧
  ∃ c : ℤ, (c : ZMod (11^m)) = (↑(A*F) : ZMod (11^m)) ∧
    |c| ≤ 11^(m-1) ∧ ¬ A ∣ c

theorem widen {A F : ℤ} {α P : ℕ} (pre : Prefix A F α P) :
    Width A F α P 0 :=
  ⟨pre.1,fun N hp le => ⟨N,hp,le_rfl,le_rfl,pre.2 N hp le⟩⟩

theorem at_one {A F : ℤ} {α N M : ℕ} (ha : |A| ≤ 2*11^α) {c : ℤ}
    (hc : (c : ZMod (11^N)) = (↑(A*F) : ZMod (11^N)))
    (sc : |c| ≤ 11^(N-1)) (nd : ¬ A ∣ c)
    (hn : 0 < N) {z : ℤ}
    (hz : (z : ZMod (11^N)) = (F : ZMod (11^N))) (sz : |z| ≤ 11^M) :
    N ≤ α + M := by
  have cong : (↑(A*z-c) : ZMod (11^N)) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, hz, hc, Int.cast_mul, sub_self]
  have dv : (11:ℤ)^N ∣ A*z-c := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cong
  have nz : A*z-c ≠ 0 := by
    intro e
    exact nd ⟨z, (sub_eq_zero.mp e).symm⟩
  have ad : (11:ℤ)^N ∣ |A*z-c| := by
    rcases le_total 0 (A*z-c) with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]
  have low := Int.le_of_dvd (abs_pos.mpr nz) ad
  have bound : |A*z-c| ≤ (2*11^α)*11^M + 11^(N-1) := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul ha sz (abs_nonneg _) (by positivity)) sc
  by_contra! bad
  have high : (11:ℤ)^(α+M) ≤ 11^(N-1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [mul_assoc, ← pow_add] at bound
  rw [show N = N-1+1 by omega, pow_succ] at low
  have hp : (0:ℤ) < 11^(N-1) := by positivity
  linarith

def Flexible (F : ℤ) (α L δ : ℕ) : Prop :=
  ∀ N : ℕ, δ < N → N ≤ L → ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ N ≤ m+δ ∧
    ∀ z : ℤ, (z : ZMod (11^m)) = (F : ZMod (11^m)) →
    z%2 = F%2 → ∀ M : ℕ, |z| ≤ 11^M → m ≤ α+M

theorem ofWidth {A F : ℤ} {α L δ : ℕ} (pre : Width A F α L δ) :
    Flexible F α L δ := by
  intro N hN lN
  obtain ⟨m,mp,mn,nm,c,hc,sc,nd⟩ := pre.2 N hN lN
  exact ⟨m,mp,mn,nm,fun _ hz _ _ sz => at_one pre.1 hc sc nd mp hz sz⟩

theorem cost_more {F : ℤ} {α p δ t : ℕ} (ha : δ+2 ≤ α) (pre : Flexible F α (p*α) δ)
    (S : Finset ℕ) (v : ℕ → ℕ) (hs : S.card < t)
    (rep : ∀ N : ℕ, 0 < N → N ≤ p*α →
      ∃ z : ℤ, (z : ZMod (11^N)) = (F : ZMod (11^N)) ∧ z%2 = F%2 ∧
        |z| ≤ 11^((t-S.card) + ∑ x ∈ S, if v x < N then v x+1 else 0)) :
    p < 2^t := by
  have step : ∀ N ≤ p*α+1, N ≤ α+δ+(t-S.card)+1 +
      (∑ x ∈ S, if v x+1 < N then v x+1 else 0) +
      (∑ x ∈ (∅ : Finset ℕ), if x < N then x else 0) := by
    intro N le
    rw [sum_empty, add_zero]
    by_cases hN : N ≤ δ+1
    · omega
    obtain ⟨m,m0,mn,nm,atM⟩ := pre (N-1) (by omega) (by omega)
    obtain ⟨z,hz,par,sz⟩ := rep m m0 (by omega)
    have h := atM z hz par _ sz
    have cmp : (∑ x ∈ S, if v x < m then v x+1 else 0) ≤
        ∑ x ∈ S, if v x+1 < N then v x+1 else 0 := by
      apply sum_le_sum
      intro x _
      split_ifs <;>omega
    omega
  have bound := Clip257.cap S ∅ (fun x => v x + 1) (fun x => x) step
  rw [card_empty,add_zero] at bound
  have pay (r : ℕ) (hr : 1 ≤ r) : α+δ+r+1 ≤ α*2^r := by
    induction r, hr using Nat.le_induction with
    | base => simp;omega
    | succ r hr ih => rw [pow_succ,←mul_assoc];omega
  have fin := bound.trans (Nat.mul_le_mul_right _ (pay (t-S.card) (by omega)))
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hs.le] at fin
  exact lt_of_not_ge fun bad => by
    have := Nat.mul_le_mul_left α bad
    rw [mul_comm α p] at this
    omega

end Exponent11

namespace HighOrder11
open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def den (U : Finset ℕ) : ℤ[X] := ∏ j ∈ U, (X^j-1)

theorem inversion (n : ℕ) :
    ∃ U V : Finset ℕ, (∀ i ∈ U, 0 < i) ∧ (∀ i ∈ V, 0 < i) ∧
      den U * cyclotomic n ℤ = den V := by
  let U := n.divisors.filter fun i => μ (n/i) = -1
  let V := n.divisors.filter fun i => μ (n/i) = 1
  refine ⟨U,V,fun i h => Nat.pos_of_mem_divisors (mem_filter.mp h).1,
    fun i h => Nat.pos_of_mem_divisors (mem_filter.mp h).1,?_⟩
  let f := algebraMap ℤ[X] (RatFunc ℤ)
  apply IsFractionRing.injective ℤ[X] (RatFunc ℤ)
  unfold den U V
  rw [_root_.map_mul,_root_.map_prod,_root_.map_prod,cyclotomic_eq_prod_X_pow_sub_one_pow_moebius,
    Nat.prod_divisorsAntidiagonal' (fun i j => f (X^j-1) ^ μ i),prod_filter,prod_filter,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have ip := Nat.pos_of_mem_divisors hi
  have nz : f (X^i-1) ≠ 0 := by
    rw [show f = algebraMap ℤ[X] (RatFunc ℤ) from rfl,Ne,IsFractionRing.to_map_eq_zero_iff]
    exact (monic_X_pow_sub_C (1:ℤ) ip.ne').ne_zero
  change (if μ (n/i) = -1 then f (X^i-1) else 1) * f (X^i-1) ^ μ (n/i) =
    if μ (n/i) = 1 then f (X^i-1) else 1
  rcases moebius_eq_or (n/i) with h|h|h <;> simp [h]
  apply mul_inv_cancel₀
  simpa using nz

theorem reverse_den {U : Finset ℕ} (pos : ∀ i ∈ U, 0 < i) :
    (den U).reverse = ∏ i ∈ U, (1-(X:ℤ[X])^i) := by
  unfold den
  induction U using Finset.induction_on with
  | empty => simp [reverse,reflect_one]
  | insert i U hi ih =>
    have ip := pos i (mem_insert_self ..)
    rw [prod_insert hi,prod_insert hi,reverse_mul_of_domain,ih (fun j hj => pos j (mem_insert_of_mem hj))]
    have deg : ((X:ℤ[X])^i-1).natDegree=i := by
      simpa using natDegree_X_pow_sub_C (R:=ℤ) (n:=i) (r:=1)
    rw [reverse,deg,reflect_sub,reflect_one,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]

theorem rev_zero {U : Finset ℕ} (pos : ∀ i ∈ U, 0 < i) :
    (den U).reverse.coeff 0 = 1 := by
  rw [reverse_den pos,coeff_zero_eq_eval_zero,eval_prod]
  exact prod_eq_one (fun i hi => by simp [(pos i hi).ne'])

theorem rev_bound {U : Finset ℕ} (pos : ∀ i ∈ U, 0 < i) (j : ℕ) :
    |(den U).reverse.coeff j| ≤ 2^j := by
  rw [reverse_den pos,prod_sub,finsetSum_coeff]
  let S := U.powerset.filter fun T => ∑ i ∈ T, i = j
  have sub : S ⊆ (Icc 1 j).powerset := by
    intro T ht
    obtain ⟨mem,eq⟩ := mem_filter.mp ht
    apply mem_powerset.mpr
    intro i hi
    refine mem_Icc.mpr ⟨pos i (mem_powerset.mp mem hi),?_⟩
    exact eq ▸ single_le_sum (f:=fun x : ℕ => x) (fun x _ => Nat.zero_le _) hi
  have cc : S.card ≤ 2^j := by
    simpa [card_powerset,Nat.card_Icc] using card_le_card sub
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ T ∈ U.powerset, if ∑ i ∈ T, i = j then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro T _
      rw [prod_const_one,mul_one,prod_pow_eq_pow_sum]
      rw [show (-1:ℤ[X])^T.card=C ((-1:ℤ)^T.card) by simp,coeff_C_mul,coeff_X_pow]
      split_ifs <;> simp only [abs_pow,abs_neg,abs_one,one_pow,mul_one,
        mul_zero,abs_zero,le_refl] <;> omega
    _ = S.card := by rw [← sum_filter];simp [S]
    _ ≤ 2^j := by exact_mod_cast cc

end HighOrder11

namespace HighOrder11
open Polynomial Finset

theorem upper (n j : ℕ) :
    |(cyclotomic n ℤ).reverse.coeff j| ≤ 4^j := by
  obtain ⟨U,V,pu,pv,eq⟩ := inversion n
  have er := congrArg Polynomial.reverse eq
  rw [reverse_mul_of_domain] at er
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have e := congrArg (fun f : ℤ[X] => f.coeff j) er
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
      rev_zero pu,one_mul,Nat.sub_zero] at e
    have z := abs_sub ((den V).reverse.coeff j) (∑ i ∈ range j,
      (den U).reverse.coeff (i+1) * (cyclotomic n ℤ).reverse.coeff (j-(i+1)))
    have z' := eq_sub_of_add_eq' e
    rw [←z'] at z
    apply z.trans
    apply le_trans (add_le_add (rev_bound pv j) (Finset.abs_sum_le_sum_abs _ _))
    calc
      _ ≤ (2:ℤ)^j + ∑ i ∈ range j, 2*(2^i*4^(j-1-i)) := by
        apply add_le_add le_rfl
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        rw [abs_mul,show j-(i+1)=j-1-i by omega,←mul_assoc,←pow_succ']
        exact mul_le_mul (rev_bound pu _) (ih _ (by omega)) (abs_nonneg _) (by positivity)
      _ ≤ 4^j := by
        rw [←mul_sum]
        have z := (Commute.all (2:ℤ) 4).geom_sum₂_mul j
        linarith

theorem high_coefficient {n i : ℕ} (lo : i ≤ (cyclotomic n ℤ).natDegree) :
    |(cyclotomic n ℤ).coeff i| ≤ 4^((cyclotomic n ℤ).natDegree-i) := by
  have h := upper n ((cyclotomic n ℤ).natDegree-i)
  rwa [coeff_reverse,revAt_le (Nat.sub_le _ _), Nat.sub_sub_self lo] at h

theorem initial {n k : ℕ} {x : ℤ} (big : 121 ≤ x) (le : k ≤ (cyclotomic n ℤ).natDegree) :
    10*|∑ i ∈ range k, (cyclotomic n ℤ).coeff i * x^i| ≤
      x^(cyclotomic n ℤ).natDegree := by
  let h := (cyclotomic n ℤ).natDegree
  have bd : |∑ i ∈ range k, (cyclotomic n ℤ).coeff i * x^i| ≤
      ∑ i ∈ range h, x^i * 4^(h-1-i)*4 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono le)
      (fun i _ _ => abs_nonneg _))
    apply sum_le_sum
    intro i hi
    have hr : i < h := mem_range.mp hi
    rw [abs_mul,abs_pow,abs_of_nonneg (by omega : 0 ≤ x),mul_assoc,←pow_succ,
      show h-1-i+1=h-i by omega,mul_comm]
    exact mul_le_mul_of_nonneg_left (high_coefficient hr.le) (pow_nonneg (by omega : 0 ≤ x) i)
  rw [←sum_mul] at bd
  have z := (Commute.all x 4).geom_sum₂_mul h
  have pos : 0 ≤ ∑ i ∈ range h, x^i * 4^(h-1-i) := by
    exact sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (by omega) i) (by positivity))
  change _ ≤ x^h
  nlinarith only [bd,z,mul_nonneg (show 0 ≤ x-4-40 by omega) pos,
    show (0:ℤ) ≤ 4^h by positivity]

end HighOrder11

namespace HighOrder11
open Polynomial Finset

def lead (f : ℤ[X]) (k : ℕ) (x : ℤ) : ℤ := ∑ i ∈ range k, f.coeff i * x^i

theorem constant_rem {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    (↑(lead (cyclotomic n ℤ) k 121) : ZMod 121) = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold lead
  rw [sum_range_succ',Int.cast_add,cyclotomic_coeff_zero _ hn,pow_zero,Int.cast_sum]
  have eq (i : ℕ) : (↑((cyclotomic n ℤ).coeff (i+1) * 121^(i+1)) : ZMod 121) = 0 := by
    rw [Int.cast_mul,Int.cast_pow,show (↑(121:ℤ) : ZMod 121) = 0 by decide,
      zero_pow (Nat.succ_ne_zero _),mul_zero]
  simp [eq]

theorem estimate (n : ℕ) :
    let f := cyclotomic n ℤ
    let M := (121:ℤ)^f.natDegree
    M ≤ 2 * f.eval 121 ∧ |f.eval 121| ≤ 2*M := by
  intro f M
  have eq : f.eval 121 = lead f f.natDegree 121 + M := by
    rw [eval_eq_sum_range,sum_range_succ,show f.coeff f.natDegree=1 from
      (cyclotomic.monic n ℤ),one_mul]
    rfl
  have lo : 10*|lead f f.natDegree 121| ≤ M := initial (by decide) le_rfl
  have lo' := le_abs_self (lead f f.natDegree 121)
  have lo'' := neg_le_abs (lead f f.natDegree 121)
  have pos := abs_nonneg (lead f f.natDegree 121)
  exact ⟨by omega,abs_le.mpr (by constructor <;> omega)⟩

theorem lead_nondiv {n k p : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (kl : k ≤ (cyclotomic n ℤ).natDegree)
    (fix : n ∣ p-1) (pp : 0 < p) :
    ¬ (cyclotomic n ℤ).eval 121 ∣ lead (cyclotomic n ℤ) k (121^p) := by
  let f := cyclotomic n ℤ
  let A := f.eval 121
  have d : A ∣ (121:ℤ)^n-1 := by
    have h := map_dvd (evalRingHom (121:ℤ)) (cyclotomic.dvd_X_pow_sub_one n ℤ)
    simpa [A,f] using h
  let m := A.natAbs
  have dd : (m:ℤ) ∣ (121:ℤ)^n-1 := by
    dsimp [m]
    rw [Int.natCast_natAbs]
    rcases le_total 0 A with hp|hp
    · rwa [abs_of_nonneg hp]
    · rwa [abs_of_nonpos hp,neg_dvd]
  have y : (↑(121:ℤ) : ZMod m)^n=1 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dd
    rwa [Int.cast_sub,Int.cast_pow,Int.cast_one,sub_eq_zero] at z
  have power : (↑((121:ℤ)^p) : ZMod m) = (↑(121:ℤ) : ZMod m) := by
    obtain ⟨t,et⟩ := fix
    rw [Int.cast_pow,show p=n*t+1 by omega,pow_succ,pow_mul,y,one_pow,one_mul]
  have trans : (↑(lead f k (121^p)) : ZMod m) = (↑(lead f k 121) : ZMod m) := by
    unfold lead
    rw [Int.cast_sum,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul,Int.cast_pow ((121:ℤ)^p),power,Int.cast_mul,Int.cast_pow]
  intro bad
  have lift : (m:ℤ) ∣ lead f k (121^p) := by
    unfold m
    rw [Int.natCast_natAbs]
    rcases le_total 0 A with hp|hp
    · rwa [abs_of_nonneg hp]
    · rwa [abs_of_nonpos hp,neg_dvd]
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr lift
  rw [trans] at zero
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have nz : lead f k 121 ≠ 0 := by
    intro e
    have c : (↑(lead f k 121) : ZMod 121) = 1 := constant_rem hn hk
    rw [e,Int.cast_zero] at c
    exact (by decide : (0 : ZMod 121) ≠ 1) c
  have ad : (m:ℤ) ∣ |lead f k 121| := by
    rcases le_total 0 (lead f k 121) with a|a
    · rwa [abs_of_nonneg a]
    · rwa [abs_of_nonpos a,dvd_neg]
  have dist := Int.le_of_dvd (abs_pos.mpr nz) ad
  have up : 10*|lead f k 121| ≤ (121:ℤ)^f.natDegree := initial (by decide) kl
  have lo : (121:ℤ)^f.natDegree ≤ 2*A := (estimate n).1
  unfold m at dist
  rw [Int.natCast_natAbs] at dist
  have := abs_pos.mpr nz
  have := le_abs_self A
  omega

theorem sparse_size {n p k : ℕ} (pp : 1 ≤ p) (hk : 0 < k)
    (kl : k ≤ (cyclotomic n ℤ).natDegree) :
    |lead (cyclotomic n ℤ) k (121^p)| ≤ 11^((cyclotomic n ℤ).natDegree+2*p*(k-1)) := by
  let f := cyclotomic n ℤ
  have ph := (Commute.all ((121:ℤ)^p) 1).geom_sum₂_mul k
  simp only [one_pow,mul_one] at ph
  have xp : (2:ℤ) ≤ 121^p := (show (2:ℤ) ≤ 121^1 by decide).trans (pow_le_pow_right₀ (by decide) pp)
  have last : ((121:ℤ)^p)^k = ((121:ℤ)^p)^(k-1)*121^p := by
    rw [←pow_succ,Nat.sub_add_cancel hk]
  have total : (∑ i ∈ range k, ((121:ℤ)^p)^i) ≤ 2*((121:ℤ)^p)^(k-1) := by
    rw [last] at ph
    apply le_of_mul_le_mul_right _ (show 0 < (121:ℤ)^p-1 by omega)
    nlinarith only [ph,mul_nonneg (show (0:ℤ) ≤ ((121:ℤ)^p)^(k-1) by positivity)
      (show 0 ≤ (121:ℤ)^p-2 by omega)]
  have big := hk.trans_le kl
  have grow : (4:ℤ)^f.natDegree * 2 ≤ 11^f.natDegree := calc
    (4:ℤ)^f.natDegree * 2 ≤ (4:ℤ)^f.natDegree * 2^f.natDegree := by
      exact mul_le_mul_of_nonneg_left ((show (2:ℤ)=2^1 by decide).le.trans
        (pow_le_pow_right₀ (by decide) big)) (by positivity)
    _ ≤ (11:ℤ)^f.natDegree := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by decide) (by decide) _
  unfold lead
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range k, 4^f.natDegree * ((121:ℤ)^p)^i := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℤ)<121^p)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (high_coefficient ((mem_range.mp hi).le.trans kl)).trans
        (pow_le_pow_right₀ (by decide) (Nat.sub_le _ _))
    _ ≤ _ := by
      rw [←mul_sum,pow_add,pow_mul _ (2*p),pow_mul _ 2 p,show (11:ℤ)^2=121 by decide]
      apply le_trans (mul_le_mul_of_nonneg_left total (by positivity))
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right grow (by positivity)

end HighOrder11

namespace HighOrder11
open Polynomial Finset Exponent11

theorem lead_cong {p k m : ℕ} (f : ℤ[X]) (le : k ≤ f.natDegree)
    (mk : m ≤ 2*p*k) :
    (↑(lead f k (121^p)) : ZMod (11^m)) = (↑(f.eval (121^p)) : ZMod (11^m)) := by
  unfold lead
  rw [eval_eq_sum_range,Int.cast_sum,Int.cast_sum]
  apply sum_subset (range_mono (le.trans (Nat.le_succ _)))
  intro i _ ni
  rw [Int.cast_mul]
  suffices h : (↑(((121:ℤ)^p)^i) : ZMod (11^m)) = 0 by rw [h,mul_zero]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  have ki : k ≤ i := Nat.le_of_not_lt (fun lt => ni (mem_range.mpr lt))
  rw [show (121:ℤ)=11^2 by decide,←pow_mul,←pow_mul]
  norm_cast
  exact pow_dvd_pow 11 (by simpa only [mul_assoc] using mk.trans (Nat.mul_le_mul_left (2*p) ki))

theorem wide {n p : ℕ} (hn : 2 < n) (pp : p.Prime) (fix : n ∣ p-1) :
    let f := cyclotomic n ℤ
    let r := f.natDegree
    2 ≤ r ∧ Width (f.eval 121) ((cyclotomic (n*p) ℤ).eval 121) (2*r) (p*(2*r)) r := by
  intro f r
  have rlo : 2 ≤ r := by
    unfold r f
    rw [natDegree_cyclotomic]
    by_contra! h
    have d := Nat.dvd_two_of_totient_le_one (by omega : 0 < n) (by omega)
    exact (not_le.mpr hn) (Nat.le_of_dvd (by decide) d)
  have rle : r ≤ n := by unfold r f;rw [natDegree_cyclotomic];exact n.totient_le
  have p2 := pp.two_le
  have np := Nat.le_of_dvd (by omega : 0 < p-1) fix
  have eq : f.eval 121 * (cyclotomic (n*p) ℤ).eval 121 = f.eval (121^p) := by
    have nod : ¬p ∣ n := fun h => by have := Nat.le_of_dvd (by omega : 0<n) h;omega
    have e := congrArg (eval (121:ℤ)) (cyclotomic_expand_eq_cyclotomic_mul pp nod ℤ)
    rw [expand_eval,eval_mul,mul_comm] at e
    exact e.symm
  refine ⟨rlo,?_,?_⟩
  · rw [pow_mul,show (11:ℤ)^2=121 by decide]
    exact (estimate n).2
  intro N low high
  let k := (N-r-1)/(2*p)+1
  let m := min N (2*p*k)
  have k0 : 0 < k := Nat.succ_pos _
  have lo : 2*p*(k-1) ≤ N-r-1 := by
    unfold k
    rw [Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  have hi : N-r-1 < 2*p*k := Nat.lt_mul_div_succ _ (by omega)
  have kl : k ≤ r := by
    have : 2*p*(k-1) < 2*p*r := by
      rw [show 2*p*r=p*(2*r) by ring]
      omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have room : r + 2*p*(k-1) < m := by
    have hd : 2*p*k = 2*p*(k-1)+2*p := by rw [←Nat.mul_succ,show (k-1).succ=k by omega]
    unfold m;omega
  refine ⟨m,by omega,min_le_left ..,by unfold m;omega,lead f k (121^p),?_,?_,?_⟩
  · rw [eq]
    exact lead_cong f kl (min_le_right ..)
  · exact (sparse_size pp.pos k0 kl).trans (pow_le_pow_right₀ (by decide)
      (Nat.le_sub_one_of_lt room))
  · exact lead_nondiv (by omega : 2 ≤ n) k0 kl fix pp.pos

end HighOrder11

namespace Exponent11
open Finset SeedOwnership1052 ThresholdRepresentative ElevenRootSurplus

theorem physical {n F α p δ : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z = 11)
    (hb : n.factorization 11 % 4 = 2)
    (fp : 1 < F) (fd : F ∣ 11^(n.factorization 11)+1)
    (ha : δ+2 ≤ α) (pre : Flexible F α (p*α) δ) :
    p < 2^(dyads F) := by
  classical
  let v := fun x : ℕ => (x+1).factorization 11
  let U := (PhysicalMassCollision.ordinary n).filter (fun y => V y F = 1)
  let S := U.filter (fun y => 0 < v y)
  have pos : 0 < F := by omega
  have pay (x : ℕ) (hx : x ∈ S) : 11 ∣ x+1 := by
    have hi : 0 < (x+1).factorization 11 := (mem_filter.mp hx).2
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_dvd bad] at hi;omega
  obtain ⟨q,qp,qf⟩ := Nat.exists_prime_and_dvd fp.ne'
  have hi : seen S q + 1 ≤ dyads q := by
    by_cases e : q = 2
    · simp [e,seen,SeedOwnership1052.Vtwo,dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two]
    · exact root_cost S pay qp e hb (qf.trans fd)
  have size : S.card < dyads F := by
    have h := ElevenRootSurplus.excess_dvd S pos qf
    have tot : seen S F = S.card := by
      have flag (x : ℕ) (hx : x ∈ S) : V x F = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      simpa [seen] using (sum_congr (s₁:=S) (s₂:=S) rfl flag)
    rw [excess,excess,tot] at h
    omega
  apply cost_more ha pre S v size
  intro N N0 _
  obtain ⟨bp,pr,bal⟩ := PhysicalMassCollision.balance hn hu
  have outside (x : ℕ) (xm : x ∉ U) : V x F = 0 := by
    have vv := SeedOwnership1052.visits_partition x pr bal
    have div : F ∣ 1+11^(n.factorization 11) := by rw [add_comm];exact fd
    obtain ⟨y,ey⟩ := div
    have yp : 0 < y := Nat.pos_of_mul_pos_left (ey ▸ Nat.add_pos_left (by decide : 0 < 1) _)
    rw [ey,owners_add _ pos.ne' yp.ne'] at vv
    by_cases om : x ∈ PhysicalMassCollision.ordinary n
    · rw [if_pos om] at vv
      have : V x F ≠ 1 := fun e => xm (mem_filter.mpr ⟨om,e⟩)
      omega
    · rw [if_neg om] at vv
      omega
  let H := U.filter (fun x => N ≤ v x)
  let G := U.filter (fun x => v x < N)
  let B := S.filter (fun x => v x < N)
  obtain ⟨z,cong,par,sz⟩ := saved U N F pos outside
  change |z| ≤ (3:ℤ)^(dyads F - seen H F)*11^mass G F at sz
  have count : seen H F = H.card := by
    have flag (x : ℕ) (hx : x ∈ H) : V x F = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
    simpa [seen] using (sum_congr (s₁:=H) (s₂:=H) rfl flag)
  have paid : H.card + B.card = S.card := by
    have eq : H = S.filter (fun x => ¬ v x < N) := by
      ext x
      simp only [H,S,mem_filter,not_lt]
      exact ⟨fun h => ⟨⟨h.1,N0.trans_le h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [eq,add_comm]
    exact card_filter_add_card_filter_not ..
  have zero : F.factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro bad
    have hit := bad.trans fd
    have d : 11 ∣ 11^(n.factorization 11) := dvd_pow_self _ bp.ne'
    omega)
  have massG : mass G F = ∑ x ∈ B, v x := by
    rw [mass,zero,zero_add]
    have eq : B = G.filter (fun x => 0 < v x) := by
      ext x; simp only [B,G,S,mem_filter]; tauto
    rw [eq]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    have h : V x F = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
    rw [h,mul_one]
    change v x = _
    split_ifs <;> omega
  refine ⟨z,by simpa using cong,par,?_⟩
  rw [count,massG] at sz
  have eq : (∑ x ∈ S, if v x < N then v x+1 else 0) = (∑ x ∈ B, v x) + B.card := by
    rw [←sum_filter,sum_add_distrib];simp [B]
  rw [eq,show dyads F - S.card + ((∑ x ∈ B, v x) + B.card) =
    (dyads F - H.card) + ∑ x ∈ B, v x by omega,pow_add]
  apply sz.trans
  gcongr
  all_goals norm_num

end Exponent11

namespace Exponent11
open Finset ElevenOrderBlocks
open scoped Pointwise

theorem column {m u q j : ℕ} (mo : Odd m) (sq : Squarefree (seed m)) (qp : q.Prime)
    (cop : u.Coprime q) (hit : u*q^(j+1) ∣ m) :
    seed (u*q^j)*(∏ e ∈ u.divisors, block m (e*q^(j+1))) = seed (u*q^(j+1)) := by
  have aux (i : ℕ) (hi : i ≤ j+1) :
      seed (u*q^i)=∏ e ∈ u.divisors, ∏ k ∈ range (i+1), block m (e*q^k) := by
    have hcop : u.Coprime (q^i) := cop.pow_right i
    rw [←split mo sq ((mul_dvd_mul_left u (pow_dvd_pow q hi)).trans hit),
      Nat.divisors_mul, Finset.mul_def, Finset.prod_image (fun u hu v hv huv =>
      hcop.mul_injOn_divisors hu hv huv), Finset.prod_product]
    exact prod_congr rfl (fun e _ => Nat.prod_divisors_prime_pow qp)
  rw [aux j (Nat.le_succ _),aux (j+1) le_rfl,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  conv_rhs => rw [prod_range_succ]

theorem rectangle {m p q i j : ℕ} (mo : Odd m) (sq : Squarefree (seed m))
    (pp : p.Prime) (qp : q.Prime) (cop : p.Coprime q) (hit : p^(i+1)*q^(j+1) ∣ m) :
    ∃ A : ℕ, let X := 121^(p^i*q^j)
             (X+1)*A = X^q+1 ∧
             (X^p+1)*(A * block m (p^(i+1)*q^(j+1))) = (X^p)^q+1 := by
  have prv := column mo sq qp (cop.pow_left i)
    ((mul_dvd_mul_right (pow_dvd_pow p (Nat.le_succ i)) (q^(j+1))).trans hit)
  have nxt := column mo sq qp (cop.pow_left (i+1)) hit
  rw [Nat.prod_divisors_prime_pow pp] at prv nxt
  rw [prod_range_succ] at nxt
  refine ⟨∏ s ∈ range (i+1), block m (p^s * q^(j+1)),?_,?_⟩
  · rw [←pow_mul,mul_assoc,←pow_succ]
    exact prv
  · have e : (121^(p^i*q^j))^p = 121^(p^(i+1)*q^j) := by
      rw [←pow_mul,pow_succ];congr 1;ring
    rw [e,←pow_mul, Nat.mul_assoc (p^(i+1)) (q^j) q,←pow_succ q]
    exact nxt

end Exponent11

/- The first digit block in every cyclotomic factor, including repeated orders. -/

namespace AllPrice11
open Polynomial

noncomputable def value (h D : ℕ) : ℤ := (cyclotomic (2*h) ℤ).eval (11^D)

theorem flat {h D N : ℕ} (hp : 0 < h) (le : N ≤ D) :
    (↑(value h D) : ZMod (11^N)) = 1 := by
  let f := Int.castRingHom (ZMod (11^N))
  have z : f (11^D) = 0 := by
    change (↑((11:ℤ)^D) : ZMod (11^N)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast (pow_dvd_pow (11:ℤ) le)
  change f ((cyclotomic (2*h) ℤ).eval (11^D)) = 1
  rw [←eval_map_apply,z,←coeff_zero_eq_eval_zero,coeff_map,
    cyclotomic_coeff_zero _ (by omega),map_one]

theorem equal_step {p h : ℕ} (pr : p.Prime) (div : p ∣ h) (D : ℕ) :
    value (h*p) D = value h (D*p) := by
  have e := cyclotomic_expand_eq_cyclotomic pr (div.mul_left 2) ℤ
  unfold value
  rw [←mul_assoc,←e,expand_eval,←pow_mul]

theorem distinct_step {p h : ℕ} (pr : p.Prime) (po : p ≠ 2)
    (nod : ¬p ∣ h) (D : ℕ) :
    value (h*p) D * value h D = value h (D*p) := by
  have no : ¬p ∣ 2*h := by
    intro bad
    exact po ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
      ((pr.dvd_mul.mp bad).resolve_right nod))
  have e := cyclotomic_expand_eq_cyclotomic_mul pr no ℤ
  unfold value
  rw [←mul_assoc,←eval_mul,←e,expand_eval,←pow_mul]

theorem square_step {h q D N : ℕ} (odd : Odd h) (sq : Squarefree h)
    (small : ∀ p : ℕ, p.Prime → p ∣ h → q ≤ p) (le : N ≤ D*q) :
    (↑(value h D) : ZMod (11^N)) = ↑((11:ℤ)^D+1) ∨
      (↑(value h D) : ZMod (11^N)) * ↑((11:ℤ)^D+1) = 1 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases one : h = 1
    · left;simp [one,value,cyclotomic_two]
    obtain ⟨p,pr,hit⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨u,hu⟩ := hit
    have hp := odd.pos
    have up : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hp)
    have lo : u < h := by rw [hu];exact lt_mul_of_one_lt_left up pr.one_lt
    have he : h = u*p := hu.trans (mul_comm p u)
    have d : u ∣ h := ⟨p,he⟩
    have pd : p ∣ h := ⟨u,hu⟩
    have ne : p ≠ 2 := fun eq => odd.not_two_dvd_nat (eq ▸ pd)
    have no : ¬ p ∣ u := fun div => (Nat.squarefree_iff_prime_squarefree.mp sq p pr)
      (hu.symm ▸ mul_dvd_mul_left p div)
    have e := distinct_step pr ne no D
    rw [←he] at e
    have con : (↑(value h D) : ZMod (11^N)) * ↑(value u D) = 1 := by
      rw [←Int.cast_mul,e]
      exact flat up (le.trans (Nat.mul_le_mul_left D (small p pr pd)))
    rcases ih u lo (odd.of_dvd_nat d) (sq.squarefree_of_dvd d)
      (fun z zp zd => small z zp (zd.trans d)) with c|c
    · right; rwa [←c]
    · left
      calc
        _ = (↑(value h D) : ZMod (11^N)) * (↑(value u D) * ↑((11:ℤ)^D+1)) := by rw [c,mul_one]
        _ = _ := by rw [←mul_assoc,con,one_mul]

theorem first {h q : ℕ} (odd : Odd h)
    (small : ∀ p : ℕ, p.Prime → p ∣ h → q ≤ p) (D : ℕ) (lo : 2 ≤ D) :
    ∃ d ≥ 2, ∀ N ≤ d*q,
      (↑(value h D) : ZMod (11^N)) = ↑((11:ℤ)^d+1) ∨
      (↑(value h D) : ZMod (11^N)) * ↑((11:ℤ)^d+1) = 1 := by
  induction h using Nat.strong_induction_on generalizing D with
  | h h ih =>
    by_cases sq : Squarefree h
    · exact ⟨D,lo,fun _ le => square_step odd sq small le⟩
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,pr,p2⟩ := sq
    obtain ⟨v,he⟩ := p2
    let u := p*v
    have hu : h = u*p := by rw [he];unfold u;ring
    have up : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ odd.pos)
    have d : u ∣ h := ⟨p,hu⟩
    have lt : u < h := by rw [hu];exact lt_mul_of_one_lt_right up pr.one_lt
    rw [hu,equal_step pr (dvd_mul_right p v)]
    exact ih u lt (odd.of_dvd_nat d) (fun z zp zd => small z zp (zd.trans d))
      (D*p) (lo.trans (Nat.le_mul_of_pos_right _ pr.pos))

theorem peel {p e : ℕ} (pr : p.Prime) (k D : ℕ) :
    value (e*p^(k+1)) D = value (e*p) (D*p^k) := by
  induction k generalizing D with
  | zero => simp
  | succ k ih =>
    have hit : p ∣ e*p^(k+1) := (dvd_pow_self _ (Nat.succ_ne_zero _)).mul_left _
    rw [pow_succ p (k+1),←mul_assoc,equal_step pr hit,ih,pow_succ',mul_assoc]

end AllPrice11

namespace AllPrice11
open Polynomial Finset HighOrder11 Exponent11 ElevenOrderBlocks

def Rate (F : ℤ) (α L : ℕ) : Prop :=
  ∀ N M : ℕ, 0 < N → N ≤ L → ∀ z : ℤ,
    (z : ZMod (11^N)) = (F : ZMod (11^N)) → z%2 = 1 →
    |z| ≤ 11^M → N ≤ α+M

theorem inverse_step {u F : ℤ} {α N M : ℕ} (sz : |u| ≤ 2*11^α)
    (lo : 1 < u) (eq : (F : ZMod (11^N)) * (u : ZMod (11^N)) = 1)
    (np : 0 < N) {z : ℤ} (hz : (z : ZMod (11^N)) = F) (b : |z| ≤ 11^M) :
    N ≤ α+M := by
  apply at_one sz (c:=1) _ _ _ np hz b
  · rw [Int.cast_one,Int.cast_mul,mul_comm,eq]
  · simp only [abs_one];exact one_le_pow₀ (by decide)
  · exact fun bad => (not_le.mpr lo) (Int.le_of_dvd (by decide : (0:ℤ)<1) bad)

theorem even_step {d N M : ℕ} (np : 0 < N) {z : ℤ} (odd : z%2 = 1)
    (eq : (z : ZMod (11^N)) = ↑((11:ℤ)^d+1)) (b : |z| ≤ 11^M) :
    N ≤ d+M := by
  have od := (show Odd (11:ℤ) by decide).pow (n:=d)
  have e : (11:ℤ)^d%2 = 1 := Int.odd_iff.mp od
  have nz : z-(11^d+1) ≠ 0 := by omega
  have dv : (11:ℤ)^N ∣ z-(11^d+1) := by
    have h : (↑(z-(11^d+1)) : ZMod (11^N)) = 0 := by rw [Int.cast_sub,eq,sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have ad : (11:ℤ)^N ∣ |z-(11^d+1)| := by
    rcases le_total 0 (z-(11^d+1)) with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]
  have lo := Int.le_of_dvd (abs_pos.mpr nz) ad
  by_contra! bad
  have dm : (11:ℤ)^d ≤ 11^(N-1) := pow_le_pow_right₀ (by decide) (by omega)
  have mm : (11:ℤ)^M ≤ 11^(N-1) := pow_le_pow_right₀ (by decide) (by omega)
  have h := abs_sub z (11^d+1)
  rw [abs_of_pos (show (0:ℤ) < 11^d+1 by positivity)] at h
  rw [show N = N-1+1 by omega,pow_succ] at lo
  have p : (0:ℤ) < 11^(N-1) := by positivity
  omega

theorem minRate {h q : ℕ} (o : Odd h) (small : ∀ p : ℕ, p.Prime → p ∣ h → q ≤ p) :
    ∃ α ≥ 2, Rate (value h 2) α (α*q) := by
  obtain ⟨d,lo,hf⟩ := first o small 2 le_rfl
  refine ⟨d,lo,?_⟩
  intro N M pos le z eq odd size
  rcases hf N le with direct|rev
  · exact even_step pos odd (eq.trans direct) size
  · have u : (0:ℤ)<11^d := by positivity
    exact inverse_step (by rw [abs_of_pos (by omega : 0<(11:ℤ)^d+1)];omega)
      (by omega) rev pos eq size

theorem bounds {e D : ℕ} (ep : Odd e) (lo : 2 ≤ D) :
    1 < value e D ∧ |value e D| ≤ 2*11^(D*e.totient) := by
  let f := cyclotomic (2*e) ℤ
  let x := (11:ℤ)^D
  have big : 121 ≤ x := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 11) lo
  have de : f.natDegree = e.totient := by
    rw [show f = cyclotomic (2*e) ℤ from rfl,natDegree_cyclotomic,Nat.totient_two_mul_of_odd ep]
  have bg : 121 ≤ x^f.natDegree := by
    have ep' : 1 ≤ e.totient := Nat.totient_pos.mpr ep.pos
    rw [de]
    exact big.trans ((pow_one x).symm.le.trans (pow_le_pow_right₀ (by omega) ep'))
  have h := initial (n:=2*e) big le_rfl
  have rel : f.eval x = (∑ i ∈ range f.natDegree, f.coeff i * x^i)+x^f.natDegree := by
    rw [eval_eq_sum_range,sum_range_succ, show f.coeff f.natDegree = 1 from cyclotomic.monic _ ℤ,
      one_mul]
  rw [pow_mul,←de]
  change 1 < f.eval x ∧ |f.eval x| ≤ 2*x^f.natDegree
  set y := ∑ i ∈ range f.natDegree, f.coeff i * x^i
  have yy : 10*|y| ≤ x^f.natDegree := h
  have := le_abs_self y
  have := neg_le_abs y
  constructor
  · omega
  · exact abs_le.mpr (by constructor <;> omega)

theorem maxRate {h p k e : ℕ} (odd : Odd h) (pr : p.Prime)
    (nod : ¬p ∣ e) (eq : h=e*p^(k+1)) :
    ∃ D ≥ 2, Rate (value h 2) (D*e.totient) (D*p) := by
  have ep : Odd e := odd.of_dvd_nat ⟨_,eq⟩
  have po : p ≠ 2 := by
    intro he
    have hit : p ∣ h := by rw [eq];exact (dvd_pow_self _ (Nat.succ_ne_zero _)).mul_left _
    exact odd.not_two_dvd_nat (he ▸ hit)
  let D := 2*p^k
  have lo : 2 ≤ D := Nat.le_mul_of_pos_right _ (pow_pos pr.pos _)
  refine ⟨D,lo,?_⟩
  rw [eq,peel pr]
  intro N M np le z hz _ b
  obtain ⟨gt,size⟩ := bounds ep lo
  apply inverse_step size gt _ np hz b
  rw [←Int.cast_mul,distinct_step pr po nod]
  exact flat ep.pos le

theorem oddBlock {m h : ℕ} (hne : h ≠ 1) : block m h % 2 = 1 := by
  by_contra fail
  have hit : 2 ∣ block m h := by omega
  obtain ⟨q,qm,qd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hit
  obtain ⟨qm,em⟩ := mem_filter.mp qm
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors qm)).mp qd
  rw [←eq,show (-121:ZMod 2)=1 by decide,orderOf_one] at em
  exact hne em.symm

end AllPrice11

namespace AllPrice11
open Exponent11

theorem ofRate {F : ℕ} {α L T : ℕ} (pre : Rate F α L) (le : T ≤ L)
    (odd : F%2 = 1) : Flexible F α T 0 := by
  intro N hN lN
  refine ⟨N,hN,le_rfl,le_rfl,?_⟩
  intro z hz zo M sz
  exact pre N M hN (lN.trans le) z hz (by omega) sz

end AllPrice11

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

private theorem cost (k:ℕ) (c:ℤ) (oc:Odd c) (l:List Digit) (dv:(11:ℤ)^k∣c+2*total l):
    10*(k:ℤ)+1≤|c|+2*(l.length:ℤ):=by
  induction k generalizing c l with
  | zero=>
    have cn:c≠0:=by obtain ⟨t,h⟩:=oc;omega
    have cs:=abs_pos.mpr cn
    have nl:=Int.natCast_nonneg l.length
    push_cast;omega
  | succ k ih=>
    obtain ⟨h,z,t,ev,cap,count⟩:=peel l
    obtain ⟨w,power⟩:=dv
    let c':=(11:ℤ)^k*w-2*total h
    have c0:c+2*z=11*c':=by dsimp [c'];rw [ev,pow_succ] at power;linarith
    have o':Odd c':=by obtain ⟨y,cy⟩:=oc; exact ⟨c'/2,by omega⟩
    have hp:(11:ℤ)^k∣c'+2*total h:=⟨w,by dsimp [c'];ring⟩
    have previous:=ih c' o' h hp
    have nz:c'≠0:=by obtain ⟨y,cy⟩:=o';omega
    have cp:=abs_pos.mpr nz
    have bound:=abs_add_le c (2*z)
    rw [c0,abs_mul,abs_mul] at bound
    norm_num only [abs_of_pos (by decide : (0:ℤ)<11),abs_of_pos (by decide : (0:ℤ)<2)] at bound
    have sums:(h.length:ℤ)+(t:ℤ)=l.length:=by exact_mod_cast count
    push_cast;omega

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

theorem compress (d : ℕ) (c w : ℤ) (l : List Digit)
    (eq : c+2*total l = 11^d*w) :
    ∃ v : ℤ, ∃ h : List Digit, w=v+2*total h ∧ c%2=v%2 ∧
      |v|+2*(h.length:ℤ) ≤ |c|+2*(l.length:ℤ) := by
  induction d generalizing c l with
  | zero =>
    rw [pow_zero,one_mul] at eq
    exact ⟨c,l,eq.symm,rfl,le_rfl⟩
  | succ d ih =>
    obtain ⟨h,z,t,ev,cap,count⟩ := ElevenSparseDigits.peel l
    let u := 11^d*w-2*total h
    have rel : c+2*z=11*u := by dsimp [u];rw [ev,pow_succ] at eq;linarith
    obtain ⟨v,L,rep,par,bound⟩ := ih u h (by dsimp [u];ring)
    refine ⟨v,L,rep,by omega,?_⟩
    have a := abs_add_le c (2*z)
    rw [rel,abs_mul,abs_mul] at a
    norm_num only [abs_of_pos (by decide : (0:ℤ)<11),abs_of_pos (by decide : (0:ℤ)<2)] at a
    have sums : (h.length:ℤ)+(t:ℤ)=l.length := by exact_mod_cast count
    have := abs_nonneg u
    omega

theorem charge {x d : ℕ} (xp : 0 < x) (odd : Odd x) (no : ¬11 ∣ x) {s : ℤ}
    (sn : |s|=1) (eq : (11:ℤ)^(d*2) ∣ (x:ℤ)-(1+s*11^d)) :
    10*d ≤ 3^(dyads x)+1 := by
  obtain ⟨c,l,unit,rep,lo⟩ := signed x xp odd no
  obtain ⟨w,hw⟩ := eq
  rw [mul_two,pow_add] at hw
  have rel : (c-1)+2*total l = 11^d*(s+11^d*w) := by rw [←add_sub_right_comm,←rep];linarith
  obtain ⟨v,h,eq,par,bound⟩ := compress d (c-1) _ l rel
  have small := abs_sub v s
  rw [sn] at small
  have hs : Odd (v-s) := by
    rcases le_total 0 c with e|e
    · rw [abs_of_nonneg e] at unit
      rcases le_total 0 s with f|f
      · rw [abs_of_nonneg f] at sn;exact ⟨(v-s)/2,by omega⟩
      · rw [abs_of_nonpos f] at sn;exact ⟨(v-s)/2,by omega⟩
    · rw [abs_of_nonpos e] at unit
      rcases le_total 0 s with f|f
      · rw [abs_of_nonneg f] at sn;exact ⟨(v-s)/2,by omega⟩
      · rw [abs_of_nonpos f] at sn;exact ⟨(v-s)/2,by omega⟩
  have fee := ElevenSparseDigits.cost d (v-s) hs h ⟨w,by linarith⟩
  have boundc := abs_sub c 1
  rw [unit,abs_one] at boundc
  omega

end Carry11

namespace Carry11
open AllPrice11 ThresholdRepresentative ElevenOrderBlocks

theorem first_large {h q : ℕ} (odd : Odd h)
    (small : ∀ p : ℕ, p.Prime → p ∣ h → q ≤ p) (D : ℕ) (lo : 2 ≤ D) :
    ∃ d ≥ D, ∀ N ≤ d*q,
      (↑(value h D) : ZMod (11^N)) = ↑((11:ℤ)^d+1) ∨
      (↑(value h D) : ZMod (11^N)) * ↑((11:ℤ)^d+1) = 1 := by
  induction h using Nat.strong_induction_on generalizing D with
  | h h ih =>
    by_cases sq : Squarefree h
    · exact ⟨D,le_rfl,fun _ le => square_step odd sq small le⟩
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,pr,p2⟩ := sq
    obtain ⟨v,he⟩ := p2
    let u := p*v
    have hu : h = u*p := by rw [he];unfold u;ring
    have up : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ odd.pos)
    have d : u ∣ h := ⟨p,hu⟩
    have lt : u < h := by rw [hu];exact lt_mul_of_one_lt_right up pr.one_lt
    rw [hu,equal_step pr (dvd_mul_right p v)]
    obtain ⟨d,lb,ok⟩ := ih u lt (odd.of_dvd_nat d) (fun z zp zd => small z zp (zd.trans d))
      (D*p) (lo.trans (Nat.le_mul_of_pos_right _ pr.pos))
    exact ⟨d,(Nat.le_mul_of_pos_right D pr.pos).trans lb,ok⟩

theorem price {h e p k x : ℕ} (od : Odd h) (pr : p.Prime) (eq : h=e*p^(k+1))
    (xp : 0 < x) (odd : Odd x) (no : ¬11 ∣ x) (id : value h 2 = (x:ℤ)) :
    20*p^k ≤ 3^(dyads x)+1 := by
  have div : e*p ∣ h := by rw [eq,pow_succ',←mul_assoc];exact dvd_mul_right _ _
  have low : 2 ≤ 2*p^k := Nat.le_mul_of_pos_right _ (pow_pos pr.pos _)
  obtain ⟨d,lo,hh⟩ := first_large (od.of_dvd_nat div) (q:=2)
    (fun _ pp _ => pp.two_le) _ low
  rw [eq,peel pr] at id
  have pre := hh (d*2) le_rfl
  rw [id] at pre
  let Z := ZMod (11^(d*2))
  let u : Z := ↑((11:ℤ)^d)
  have nz : u*u=0 := by
    unfold u Z
    rw [←Int.cast_mul,←pow_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [mul_two]
    exact_mod_cast dvd_refl ((11:ℤ)^(d+d))
  have he : ∃ s : ℤ, |s| = 1 ∧ (x:Z) = 1 + (s:Z)*u := by
    rcases pre with a|a
    · refine ⟨1,by decide,?_⟩
      rw [Int.cast_add,Int.cast_one,Int.cast_natCast] at a
      rw [Int.cast_one,one_mul,add_comm];exact a
    · refine ⟨-1,by decide,?_⟩
      rw [Int.cast_add,Int.cast_one,Int.cast_natCast] at a
      have b : (x:Z)*(u+1)=1 := a
      have c : (u+1)*(1-u)=1 := by linear_combination -nz
      rw [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg]
      calc
        _ = (x:Z)*((u+1)*(1-u)) := by rw [c,mul_one]
        _ = 1-u := by rw [←mul_assoc,b,one_mul]
  obtain ⟨s,sn,hs⟩ := he
  have fee : 10*d ≤ 3^(dyads x)+1 := by
    apply charge xp odd no sn
    have hd : (↑((x:ℤ)-(1+s*11^d)) : ZMod (11^(d*2))) = 0 := by
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_add,Int.cast_one,Int.cast_mul]
      exact sub_eq_zero.mpr hs
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  omega

end Carry11

namespace Exponent11
open Finset SeedOwnership1052 ThresholdRepresentative ElevenOrderBlocks

def Price (h w : ℕ) : Prop :=
  (∃ p k : ℕ, p.Prime ∧ p^(k+1) ∣ h ∧ 3^w+1 ≤ 20*p^k) ∨
  w = 1 ∨ ∃ q : ℕ, w = q.log2 + 1 ∧
    ((q.Prime ∧
      ((∃ i : ℕ, h = q^(i+1) ∨ ∃ p j : ℕ, p.Prime ∧ p < q ∧ h = q^(i+1)*p^(j+1)) ∨
       (∃ e : ℕ, 1 < e ∧ h = e*q ∧ 2*e ∣ q-1) ∨
       (∀ p : ℕ, p.Prime → p ∣ h → q ≤ p))) ∨
     ∃ p e k : ℕ, p.Prime ∧ ¬p ∣ e ∧ h = e*p^(k+1) ∧ q = p / e.totient)

private theorem dyadProduct {s : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ x, 0 < f x) :
    dyads (∏ x ∈ s, f x) = ∑ x ∈ s, dyads (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [dyads]
  | insert a s am ih =>
    rw [prod_insert am,sum_insert am,dyads_mul (hf a) (prod_pos (fun x _ => hf x)),ih]

theorem physical_sum {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z = 11)
    (ha : padicValNat 2 n % 4 = 2) (hb : n.factorization 11 % 4 = 2) :
    let m := n.factorization 11 / 2
    let i := dyads (2^(padicValNat 2 n)+1)
    ∀ w : ℕ → ℕ, (∀ h ∈ m.divisors.erase 1, Price h (w h)) →
      i + 6 + ∑ h ∈ m.divisors.erase 1, w h ≤ padicValNat 2 n := by
  classical
  intro m i w prices
  let b := n.factorization 11
  let B := 11^b+1
  have half : 2*m=b := by dsimp [m,b];omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m,b];omega)
  have src : seed m=B := by rw [seed,show 121=11^2 by decide,←pow_mul,half]
  have sf : Squarefree B := (DoubleExponentCardinality.seeds_sf hn hu ha hb).2
  have ss : Squarefree (seed m) := src ▸ sf
  obtain ⟨_,pr,bal⟩ := PhysicalMassCollision.balance hn hu
  have full : i + dyads B = padicValNat 2 n + 1 := by
    let P := PhysicalMassCollision.ordinary n
    have pi : 0 < ∏ x ∈ P, W x :=
      prod_pos fun x hx => (pr x hx).1.pos.trans_le (weight_ge (pr x hx).1.ne_zero)
    have e : (∏ x ∈ P, W (x+1)) = ∏ x ∈ P, W x :=
      prod_congr rfl fun x hx => (prime_weight (pr x hx).1 (pr x hx).2.1 (pr x hx).2.2).symm
    have eq := congrArg W bal
    rw [map_mul,map_mul,map_prod,map_mul,map_mul,map_prod,map_pow,map_pow,
      two_weight,eleven_weight] at eq
    rw [e] at eq
    have z := Nat.eq_of_mul_eq_mul_right pi eq
    change dyads (2^padicValNat 2 n+1) + dyads (11^b+1) = _
    rw [Nat.add_comm (11^b) 1,←dyads_mul (by positivity) (by positivity)]
    unfold dyads
    rw [map_mul,z,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]
    simp
  have prod := ElevenOrderBlocks.split mo ss (dvd_refl m)
  rw [src] at prod
  have first : block m 1=122 := by
    have z := ElevenOrderBlocks.split mo ss (one_dvd m)
    simpa [seed] using z
  have base : dyads (block m 1)=7 := by
    have w31 : W 31=32 := by
      rw [prime_weight (by decide : Nat.Prime 31) (by decide) (by decide),
        show 31+1=2^5 by decide,map_pow,two_weight];decide
    have w61 : W 61=64 := by
      rw [prime_weight (by decide : Nat.Prime 61) (by decide) (by decide),
        show 61+1=2*31 by decide,map_mul,two_weight,w31]
    have ww : W 122=128 := by rw [show 122=2*61 by decide,map_mul,two_weight,w61]
    rw [first,dyads,ww,show 128=2^7 by decide,Nat.factorization_pow_self (by decide)]
  rw [←prod, dyadProduct _ (positive m),
    ←add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd m,mo.pos.ne'⟩),base] at full
  have each (h : ℕ) (hm : h ∈ m.divisors.erase 1) : w h ≤ dyads (block m h) := by
    obtain ⟨hne,hdiv⟩ := mem_erase.mp hm
    obtain ⟨hd,_⟩ := Nat.mem_divisors.mp hdiv
    have od := Odd.of_dvd_nat mo hd
    have lift := DoubleExponentCardinality.lift_square_seed (M:=11) hb hd
    obtain ⟨z,zp,_,small,order⟩ := DoubleExponentCardinality.primitive_squarefree (M:=121)
      (by decide) od (by have := od.pos;omega) (sf.squarefree_of_dvd lift)
    have root := small.trans lift
    have zm : z ∈ (seed m).primeFactors.filter (fun z => orderOf (-121:ZMod z)=h) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨zp,src ▸ root,ss.ne_zero⟩,order⟩
    have div : z ∣ block m h := Finset.dvd_prod_of_mem id zm
    have gt := zp.one_lt.trans_le (Nat.le_of_dvd (positive m h) div)
    have fd : block m h ∣ 11^(n.factorization 11)+1 := by
      change _ ∣ B
      rw [←prod];exact dvd_prod_of_mem _ hdiv
    have oddBlock := AllPrice11.oddBlock (m:=m) hne
    have identity : AllPrice11.value h 2 = ↑(block m h) := by
      unfold AllPrice11.value
      rw [show (11:ℤ)^2=121 by decide]
      exact (HighOrder11.block_eq mo ss hd).symm
    rcases prices h hm with ⟨p,k,pr,⟨e,he⟩,pay⟩|one|⟨p,price,⟨pp,⟨k,single|⟨q,j,qp,lt,pair⟩⟩|⟨e,el,he,fix⟩|small⟩|⟨q,e,k,qp,nod,hq,eq⟩⟩
    · have no : ¬11 ∣ block m h := by
        intro bad
        have big : 0 < n.factorization 11 := by omega
        have hit := dvd_pow_self 11 big.ne'
        have wrong := (Nat.dvd_add_right hit).mp (bad.trans fd)
        norm_num at wrong
      have eq : h=e*p^(k+1) := he.trans (mul_comm _ _)
      have bound := Carry11.price od pr eq (positive m h) (Nat.odd_iff.mpr oddBlock) no identity
      exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (by omega)
    · rw [one]
      have := ElevenRootSurplus.excess_dvd ∅ (positive m h) div
      have zz : 1 ≤ dyads z := by
        by_cases hh : z = 2
        · simp [hh,dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two]
        · simpa [seen] using ElevenRootSurplus.root_cost ∅ (by simp) zp hh hb root
      simpa [ElevenRootSurplus.excess,seen] using
        (show 1 ≤ ElevenRootSurplus.excess ∅ (block m h) from
          le_trans (by simpa [ElevenRootSurplus.excess,seen] using zz) this)
    · have l := ElevenOrderBlocks.layer mo ss pp (k:=k) (single ▸ hd)
      have e : ((11:ℤ)^(2*p^k)+1)*block m h = 11^(p*(2*p^k))+1 := by
        rw [single, show p*(2*p^k)=2*p^(k+1) by rw [pow_succ];ring]
        rw [pow_mul,pow_mul (11:ℤ) 2 (p^(k+1)),show (11:ℤ)^2=121 by decide]
        unfold seed at l
        exact_mod_cast l
      have h0 : 2 ≤ 2*p^k := Nat.le_mul_of_pos_right _ (pow_pos pp.pos k)
      have bound := physical hn hu hb gt fd (δ:=0) h0 (ofWidth (widen (prefixSingle e)))
      rw [price]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le pp.ne_zero).trans_lt bound)
    · have cop : p.Coprime q := (Nat.coprime_primes pp qp).mpr lt.ne'
      obtain ⟨A,base,corner⟩ := rectangle mo ss pp qp cop (i:=k) (j:=j) (pair ▸ hd)
      rw [←pair] at corner
      let D := 2*(p^k*q^j)
      have dlo : 2 ≤ D := Nat.le_mul_of_pos_right _ (mul_pos (pow_pos pp.pos _) (pow_pos qp.pos _))
      have odds := Nat.odd_mul.mp (show Odd (p^(k+1)*q^(j+1)) by rwa [←pair])
      have po : Odd p := Odd.of_dvd_nat odds.1 (dvd_pow_self _ (Nat.succ_ne_zero _))
      have qo : Odd q := Odd.of_dvd_nat odds.2 (dvd_pow_self _ (Nat.succ_ne_zero _))
      have lo : 2 ≤ D*(q-1) := dlo.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt qp.one_lt))
      have pre : Prefix A (block m h) (D*(q-1)) (p*(D*(q-1))) := by
        apply prefixPair pp.pos qp cop.symm po qo dlo
        · unfold D
          rw [pow_mul,show (11:ℤ)^2=121 by decide]
          exact_mod_cast base
        · unfold D
          rw [pow_mul,show (11:ℤ)^2=121 by decide]
          exact_mod_cast corner
      have bound := physical hn hu hb gt fd (δ:=0) lo (ofWidth (widen pre))
      rw [price]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le pp.ne_zero).trans_lt bound)
    · obtain ⟨base,pre⟩ := HighOrder11.wide (by omega : 2 < 2*e) pp fix
      have bw := HighOrder11.block_eq mo ss hd
      conv_rhs at bw => rw [he,←mul_assoc]
      rw [←bw] at pre
      let u := (Polynomial.cyclotomic (2*e) ℤ).natDegree
      have bound := physical (α:=2*u) (δ:=u) (p:=p) hn hu hb gt fd (by omega) (ofWidth pre)
      rw [price]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le pp.ne_zero).trans_lt bound)
    · obtain ⟨a,lo,pre⟩ := AllPrice11.minRate od small
      rw [identity] at pre
      have bound := physical (α:=a) (δ:=0) (p:=p) hn hu hb gt fd lo
        (AllPrice11.ofRate pre (mul_comm _ _).le oddBlock)
      rw [price]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le pp.ne_zero).trans_lt bound)
    · obtain ⟨a,lo,pre⟩ := AllPrice11.maxRate od qp nod hq
      rw [identity] at pre
      have ep : 0 < e := Nat.pos_of_mul_pos_right (hq ▸ od.pos)
      have ap : 2 ≤ a*e.totient := lo.trans (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr ep))
      have et : p*(a*e.totient) ≤ a*q := by
        rw [eq,mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      have bound := physical (α:=a*e.totient) (δ:=0) (p:=p) hn hu hb gt fd ap
        (AllPrice11.ofRate pre et oddBlock)
      rw [price]
      by_cases pn : p = 0
      · rw [pn,show Nat.log2 0=0 by decide]
        have lo := ElevenRootSurplus.excess_dvd ∅ (positive m h) div
        have zz : 1 ≤ dyads z := by
          by_cases hh : z = 2
          · simp [hh,dyads,two_weight,Nat.Prime.factorization_self Nat.prime_two]
          · simpa [seen] using ElevenRootSurplus.root_cost ∅ (by simp) zp hh hb root
        simpa [ElevenRootSurplus.excess,seen] using
          (show 1 ≤ ElevenRootSurplus.excess ∅ (block m h) from
            le_trans (by simpa [ElevenRootSurplus.excess,seen] using zz) lo)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.log2_self_le pn).trans_lt bound)
  have bound := sum_le_sum each
  omega

end Exponent11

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu ha hb F f2 f11 rule w prices
  rw [SeedOwnership1052.determined F f2 f11 rule (Nat.succ_ne_zero _)]
  exact Exponent11.physical_sum hn hu ha hb w prices
