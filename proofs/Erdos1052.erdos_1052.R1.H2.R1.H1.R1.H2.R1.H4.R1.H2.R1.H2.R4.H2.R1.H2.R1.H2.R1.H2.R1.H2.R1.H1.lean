import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
At a cut t, discard all signed terms with exponent at least t.
Twice the remaining sum differs from 1 by an odd multiple of 11^t.
The signed length and the largest remaining exponent bound this
nonzero multiple. Counting intervals gives the physical estimate.
-/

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

end ElevenSparseDigits

namespace SupportGap
open Finset SeedOwnership1052 ThresholdRepresentative ElevenSparseDigits
open scoped Pointwise

private def row (p : ℕ) : Finset ℕ :=
  if h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    insert 0 (((p+1).primeFactorsList.attach.map (fun q => row q.val)).sum)
  else {if p=11 then 1 else 0}
termination_by p
decreasing_by exact SeedOwnership1052.small_factor h.1 h.2.1 q.property

def S (x : ℕ) : Finset ℕ := (x.primeFactorsList.map row).sum

theorem one : S 1 = {0} := by
  rw [S,Nat.primeFactorsList_one,List.map_nil,List.sum_nil]
  rfl

theorem prime {p : ℕ} (pr : p.Prime) : S p = row p := by
  simp [S,Nat.primeFactorsList_prime pr]

theorem two : S 2 = {0} := by
  rw [prime Nat.prime_two]
  conv_lhs => rw [row]
  simp

theorem eleven : S 11 = {1} := by
  rw [prime (by decide)]
  conv_lhs => rw [row]
  simp

theorem mul {x y : ℕ} (xp : 0<x) (yp : 0<y) : S (x*y)=S x + S y := by
  simpa [S] using ((Nat.perm_primeFactorsList_mul xp.ne' yp.ne').map row).sum_eq

theorem step {p : ℕ} (pr : p.Prime) (n2 : p≠2) (n11 : p≠11) :
    S p = insert 0 (S (p+1)) := by
  rw [prime pr]
  conv_lhs => rw [row]
  simp [S,pr,n2,n11]

theorem part {p k : ℕ} (pr : p.Prime) (n2 : p≠2) (n11 : p≠11)
    (eq : p+1=2*k) (kp : 0<k) : S p = insert 0 (S k) := by
  rw [step pr n2 n11,eq,mul (by decide : 0<2) kp,two]
  change insert 0 (0 + S k) = _
  rw [zero_add]

theorem zero (x : ℕ) (xp : 0<x) : 0 ∈ S x ↔ ¬11 ∣ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases xo : x=1
    · subst x
      rw [one];decide
    by_cases pr : x.Prime
    · by_cases el : x=11
      · subst x
        rw [eleven];decide
      have no : ¬11 ∣ x := fun h => el ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp h).symm
      by_cases tx : x=2
      · subst x
        rw [two];decide
      simp [step pr tx el,no]
    obtain ⟨u,v,ul,vl,uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have up : 0<u := Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
    have vp : 0<v := Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
    rw [←uv,mul up vp,Finset.mem_add,(show Nat.Prime 11 by decide).dvd_mul]
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e
      exact not_or.mpr ⟨(ih _ ul up).mp ha,(ih _ vl vp).mp hb⟩
    · intro no
      exact ⟨0,(ih _ ul up).mpr (not_or.mp no).1,0,(ih _ vl vp).mpr (not_or.mp no).2,rfl⟩

theorem representation (x:ℕ) (xp:0<x) :
    ∃ l : List Digit, total l=x ∧ l.length≤3^(dyads x) ∧ ∀ a ∈ l, a.2 ∈ S x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases xo:x=1
    · subst x;exact ⟨[(false,0)],by decide,by simp [dyads],by simp [one]⟩
    by_cases pp:x.Prime
    · by_cases tx:x=2
      · subst x
        exact ⟨[(false,0),(false,0)],by decide,
          by simp [dyads,two_weight,Nat.prime_two.factorization_self],by simp [two]⟩
      by_cases el:x=11
      · subst x
        exact ⟨[(false,1)],by decide,
          by simp [dyads,eleven_weight,(show Nat.Prime 11 by decide).factorization],by simp [eleven]⟩
      let k:=(x+1)/2
      have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two tx)
      have eq:x+1=2*k:=by dsimp [k];omega
      have kp:0<k:=by omega
      obtain ⟨l,ev,al,sup⟩:=ih k (by dsimp [k];omega) kp
      refine ⟨(true,0)::(l++l),?_,?_,?_⟩
      · change -1+total (l++l)=x
        rw [ElevenSparseDigits.append,ev];omega
      · rw [List.length_cons,List.length_append,ThresholdRepresentative.step_dyads pp tx el eq kp,pow_add,pow_one]
        have pos:0<3^(dyads k):=by positivity
        omega
      · intro a am
        rw [part pp tx el eq kp]
        rcases List.mem_cons.mp am with rfl|rest
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (sup a ((List.mem_append.mp rest).elim id id))
    · obtain ⟨u,v,ul,vl,uv⟩:=(Nat.not_prime_iff_exists_mul_eq (by omega)).mp pp
      have up:0<u:=Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
      have vp:0<v:=Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
      obtain ⟨l,le,lc,ls⟩:=ih u ul up
      obtain ⟨h,he,hc,hs⟩:=ih v vl vp
      refine ⟨l.flatMap (fun d=>h.map (ElevenSparseDigits.combine d)),?_,?_,?_⟩
      · rw [(ElevenSparseDigits.product l h).1,le,he,←Nat.cast_mul,uv]
      · rw [(ElevenSparseDigits.product l h).2,←uv,dyads_mul up vp,pow_add]
        exact Nat.mul_le_mul lc hc
      · intro a am
        obtain ⟨d,dl,dm⟩ := List.mem_flatMap.mp am
        obtain ⟨f,fh,rfl⟩ := List.mem_map.mp dm
        rw [←uv,mul up vp,Finset.mem_add]
        exact ⟨d.2,ls d dl,f.2,hs f fh,rfl⟩

end SupportGap

namespace SupportGap
open Finset SeedOwnership1052 ThresholdRepresentative ElevenSparseDigits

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

private theorem below (l : List Digit) (u t : ℕ)
    (head : ∀ a ∈ l, a.2<t → a.2≤u) :
    ∃ z : ℤ, (11:ℤ)^t ∣ total l - z ∧ |z| ≤ (l.length:ℤ)*11^u := by
  induction l with
  | nil => exact ⟨0,by simp [total],by simp⟩
  | cons a l ih =>
    obtain ⟨z,dv,mag⟩ := ih (fun b bm => head b (List.mem_cons_of_mem _ bm))
    have len : ((a::l).length:ℤ)*11^u=(l.length:ℤ)*11^u+11^u := by
      simp [add_mul]
    rw [len]
    change ∃ w : ℤ, (11:ℤ)^t ∣ value a+total l-w ∧ _
    by_cases lt : a.2<t
    · refine ⟨value a+z,by simpa only [add_sub_add_left_eq_sub] using dv,?_⟩
      have cost : |value a| ≤ (11:ℤ)^u := by
        have bound : (11:ℤ)^a.2 ≤ 11^u :=
          pow_le_pow_right₀ (by decide) (head a (List.mem_cons_self ..) lt)
        unfold value
        split_ifs <;> simpa [abs_of_nonneg (show (0:ℤ)≤11^a.2 by positivity)] using bound
      exact (abs_add_le _ _).trans ((add_le_add cost mag).trans_eq (add_comm _ _))
    · have high : (11:ℤ)^t ∣ value a := by
        have bound := pow_dvd_pow (11:ℤ) (le_of_not_gt lt)
        unfold value
        split_ifs
        · exact dvd_neg.mpr bound
        · exact bound
      exact ⟨z,by rw [add_sub_assoc];exact dvd_add high dv,
        mag.trans (le_add_of_nonneg_right (by positivity))⟩

private theorem half_bound {t d u : ℕ} (ut : u<t) (mag : 11^t ≤ 1+2*3^d*11^u) :
    2*(t-u) ≤ d := by
  have cap : 11^(t-u) ≤ 3^(d+1) := by
    by_contra! big
    have bad := Nat.mul_lt_mul_of_pos_right big (show 0<11^u by positivity)
    rw [←pow_add,Nat.sub_add_cancel ut.le,pow_succ 3 d] at bad
    nlinarith only [mag,bad,show 0<3^d*11^u by positivity]
  have sq := Nat.pow_le_pow_left cap 2
  rw [←pow_mul,show (t-u)*2 = 2*(t-u) by omega,←pow_mul,mul_comm (d+1),pow_mul 3 2 (d+1)] at sq
  have strict : (3^2:ℕ)^(d+1)<11^(d+1) := Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero d)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<11)).mp (sq.trans_lt strict)
  omega

private theorem gap {e X t : ℕ} (xp : 0<X) (eq : 2*X=11^e+1) (tp : 0<t) (te : t≤e) :
    ∃ u ∈ S X, u<t ∧ 11^t ≤ 1+2*3^(dyads X)*11^u ∧ 2*(t-u) ≤ dyads X := by
  have no : ¬11 ∣ X := by
    intro dv
    have div := dv.trans (dvd_mul_left X 2)
    rw [eq] at div
    have : 11 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self _ (by omega : e≠0))).mp div
    omega
  let B := (S X).filter (· < t)
  have nz : B.Nonempty := ⟨0,mem_filter.mpr ⟨(zero X xp).mpr no,tp⟩⟩
  let u := B.max' nz
  have um := mem_filter.mp (show u ∈ B from B.max'_mem nz)
  obtain ⟨l,ev,len,supp⟩ := representation X xp
  obtain ⟨z,dv,mag⟩ := below l u t
    (fun a am at' => le_max' B _ (mem_filter.mpr ⟨supp a am,at'⟩))
  have full : (11:ℤ)^t ∣ 2*z-1 := by
    have rel : 2*total l=11^e+1 := by rw [ev];exact_mod_cast eq
    rw [show 2*z-1=(11:ℤ)^e-2*(total l-z) by linarith]
    exact dvd_sub (pow_dvd_pow _ te) (dvd_mul_of_dvd_right dv _)
  have lim := Int.le_of_dvd (abs_pos.mpr (show 2*z-1≠0 by omega)) ((dvd_abs _ _).mpr full)
  have ab := abs_sub_le (2*z) 0 1
  rw [sub_zero,zero_sub,abs_neg,abs_one,abs_mul,show |(2:ℤ)|=2 by decide] at ab
  have cap : 11^t ≤ 1+2*3^(dyads X)*11^u := by
    have bound : (l.length:ℤ)*11^u ≤ 3^(dyads X)*11^u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)
    zify
    linarith
  exact ⟨u,um.1,um.2,cap,half_bound um.2 cap⟩

private theorem count {e d : ℕ} {T : Finset ℕ}
    (give : ∀ t : ℕ, 0<t → t≤e → ∃ u ∈ T, u<t ∧ 2*(t-u)≤d) :
    2*e≤d*T.card := by
  have sub : Ioc 0 e ⊆ T.biUnion (fun u => Ioc u (u+d/2)) := by
    intro t tm
    obtain ⟨tl,tr⟩ := mem_Ioc.mp tm
    obtain ⟨u,um,ut,r⟩ := give t tl tr
    exact mem_biUnion.mpr ⟨u,um,mem_Ioc.mpr ⟨ut,by omega⟩⟩
  have cost := (card_le_card sub).trans card_biUnion_le
  simp only [Nat.card_Ioc,Nat.sub_zero,Nat.add_sub_cancel_left,sum_const,smul_eq_mul] at cost
  calc
    2*e ≤ 2*(T.card*(d/2)) := Nat.mul_le_mul_left _ cost
    _ = (2*(d/2))*T.card := by ring
    _ ≤ d*T.card := Nat.mul_le_mul_right _ (by omega)

private theorem total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    {e X : ℕ} (div : 11^e+1 ∣ 11^n.factorization 11+1) (eq : 2*X=11^e+1)
    (xp : 0<X) : dyads (2^padicValNat 2 n+1)+dyads X ≤ padicValNat 2 n := by
  obtain ⟨r,hr⟩ := div
  have rp : 0<r := Nat.pos_of_mul_pos_left (show 0 < (11^e+1)*r by rw [←hr];positivity)
  have all := budget hn hu
  rw [Nat.add_comm 1 (11^n.factorization 11),hr,←eq,dyads_mul (by positivity) (by positivity),
    dyads_mul (by positivity) rp,dyads_mul (by decide : 0<2) xp,
    show dyads 2=1 by simp [dyads,two_weight,Nat.prime_two.factorization_self]] at all
  omega

end SupportGap

open SeedOwnership1052 ThresholdRepresentative

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu F f2 f11 rule
  refine ⟨SupportGap.S,SupportGap.one,SupportGap.two,SupportGap.eleven,
    fun _ _ xp yp => SupportGap.mul xp yp,fun _ => SupportGap.step,SupportGap.zero,?_⟩
  intro e div X d
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^e) from (by decide : Odd (11:ℕ)).pow)
  have eq : 2*X=11^e+1 := by unfold X;omega
  have xp : 0<X := Nat.pos_of_mul_pos_left (show 0<2*X by rw [eq];positivity)
  have fee : d = dyads X := by unfold d dyads;rw [determined F f2 f11 rule xp.ne']
  rw [fee,determined F f2 f11 rule (Nat.succ_ne_zero _)]
  refine ⟨SupportGap.total hn hu div eq xp,fun _ => SupportGap.gap xp eq,SupportGap.count ?_⟩
  intro t tp te
  obtain ⟨u,um,ut,_,h⟩ := SupportGap.gap xp eq tp te
  exact ⟨u,um,ut,h⟩

