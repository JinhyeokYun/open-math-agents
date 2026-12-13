import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Expand a marked prime of the form 2*121^t-1 into its two choices 0,2*t.
Store the prime in a multiset so the two seeds can be added and all
intermediate terms cancelled without losing multiplicities. The support
is covered by translates indexed by the subset sums of these choices.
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

namespace PureSums
open Finset SeedOwnership1052 ThresholdRepresentative
open scoped Pointwise

section
variable {G : Type} [AddCancelCommMonoid G] (f : ℕ → G)

private noncomputable def row (p : ℕ) : G :=
  if _h : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 then
    f p + ((p+1).primeFactorsList.attach.map (fun q => row q.val)).sum
  else 0
termination_by p
decreasing_by exact SeedOwnership1052.small_factor _h.1 _h.2.1 q.property

noncomputable def cost (x : ℕ) := (x.primeFactorsList.map (row f)).sum

private theorem single {p : ℕ} (pr : p.Prime) : cost f p = row f p := by
  simp [cost,Nat.primeFactorsList_prime pr]

private theorem two : cost f 2 = 0 := by
  rw [single f Nat.prime_two]
  conv_lhs => rw [row]
  simp

private theorem eleven : cost f 11 = 0 := by
  rw [single f (by decide)]
  conv_lhs => rw [row]
  simp

private theorem step {p : ℕ} (pr : p.Prime) (n2 : p≠2) (n11 : p≠11) :
    cost f p = f p + cost f (p+1) := by
  rw [single f pr]
  conv_lhs => rw [row]
  simp [cost,pr,n2,n11]

private theorem mul {x y : ℕ} (xp : 0<x) (yp : 0<y) : cost f (x*y)=cost f x+cost f y := by
  simpa [cost] using ((Nat.perm_primeFactorsList_mul xp.ne' yp.ne').map (row f)).sum_eq

private theorem powers {x : ℕ} (xp : 0<x) (h : cost f x = 0) (m : ℕ) : cost f (x^m)=0 := by
  induction m with
  | zero => simp [cost]
  | succ m ih => rw [pow_succ,mul f (pow_pos xp _) xp,h,ih,zero_add]

private theorem cost_prod (P : Finset ℕ) (g : ℕ → ℕ) (pos : ∀ p ∈ P, 0<g p) :
    cost f (∏ p ∈ P, g p) = ∑ p ∈ P, cost f (g p) := by
  induction P using Finset.induction_on with
  | empty => simp [cost]
  | insert p P pm ih =>
    have ok : ∀ q ∈ P, 0<g q := fun q qm => pos _ (mem_insert_of_mem qm)
    rw [prod_insert pm,sum_insert pm,mul f (pos p (mem_insert_self _ _)) (prod_pos ok),ih ok]

theorem physical {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11)
    (xp : 0<X) (eq : 2*X=11^n.factorization 11+1) :
    cost f (2^padicValNat 2 n+1) + cost f X = ∑ p ∈ PhysicalMassCollision.ordinary n, f p := by
  obtain ⟨_,pr,bal⟩ := PhysicalMassCollision.balance hn hu
  let P := PhysicalMassCollision.ordinary n
  have ppos : ∀ p ∈ P, 0<p := fun p pm => (pr p pm).1.pos
  have spos : ∀ p ∈ P, 0<p+1 := fun _ _ => Nat.succ_pos _
  rw [Nat.add_comm 1 (11^n.factorization 11),←eq] at bal
  have bill := congrArg (cost f) bal
  rw [mul f (by positivity) (prod_pos spos),mul f (by positivity) (prod_pos ppos),
    mul f (by positivity) (by positivity),mul f (by positivity) (by positivity),
    mul f (by positivity) (by positivity),cost_prod f P _ spos,cost_prod f P _ ppos,two,
    powers f (by decide : 0<2) (two f),powers f (by decide : 0<11) (eleven f)] at bill
  have rows : (∑ p ∈ P, cost f p) = (∑ p ∈ P, f p) + ∑ p ∈ P, cost f (p+1) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun p pm => step f (pr p pm).1 (pr p pm).2.1 (pr p pm).2.2
  rw [rows,zero_add,zero_add,zero_add] at bill
  exact add_right_cancel bill

end

noncomputable def value (p : ℕ) : ℕ := ((p+1)/2).factorization 11
noncomputable def token (p : ℕ) : ℕ :=
  if p+1 = 2*121^(((p+1)/2).factorization 11/2) then 1 else 0

noncomputable def bill (E : Finset ℕ) (p : ℕ) := if p∈E then 0 else token p
noncomputable def record (E : Finset ℕ) (p : ℕ) : Multiset ℕ :=
  if p∈E then {value p} else 0

private def sums (M : Multiset ℕ) : Finset ℕ := (M.map fun v => ({0,v} : Finset ℕ)).sum

private theorem combine (M N : Multiset ℕ) : sums (M+N) = sums M+sums N := by
  simp [sums]

private theorem empty_choice (M : Multiset ℕ) : 0∈sums M := by
  induction M using Multiset.induction_on with
  | empty => simp [sums]
  | @cons a M ih =>
    rw [←Multiset.singleton_add,combine]
    exact Finset.mem_add.mpr ⟨0,by simp [sums],0,ih,rfl⟩

private theorem sums_filter (E P : Finset ℕ) :
    sums (∑ p ∈ P, record E p) = ∑ p ∈ P.filter (·∈E), ({0,value p} : Finset ℕ) := by
  rw [sum_filter]
  induction P using Finset.induction_on with
  | empty => simp [sums]
  | insert p P pm ih =>
    rw [sum_insert pm,sum_insert pm,combine,ih]
    by_cases mem : p∈E <;> simp [sums,record,mem]

private theorem totals {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11)
    (xp : 0<X) (eq : 2*X=11^n.factorization 11+1)
    (E : Finset ℕ) :
    cost (bill E) X ≤ ((n.primeFactors.filter fun p => p+1 = 2*121^(value p/2)) \ E).card ∧
    sums (cost (record E) X) ⊆ ∑ p ∈ E, ({0,value p} : Finset ℕ) := by
  let P := PhysicalMassCollision.ordinary n
  constructor
  · have h := physical (bill E) hn hu xp eq
    apply (show cost (bill E) X ≤ ∑ p ∈ P, bill E p by unfold P;omega).trans
    have count : (∑ p ∈ P, bill E p) =
        (P.filter fun p => p+1 = 2*121^(value p/2) ∧ p∉E).card := by
      let D := P.filter fun p => p+1 = 2*121^(value p/2) ∧ p∉E
      have total : D.card = ∑ _p∈D, (1:ℕ) := by simp
      rw [total]
      unfold D
      rw [sum_filter]
      apply sum_congr rfl
      intro p pm
      by_cases ep : p∈E <;> simp [bill,token,value,ep]
    rw [count]
    apply card_le_card
    intro p pm
    obtain ⟨hp,r,hp'⟩ := mem_filter.mp pm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hp).1,r⟩,hp'⟩
  · have h := congrArg sums (physical (record E) hn hu xp eq)
    rw [combine,sums_filter] at h
    intro x xm
    have hm : x ∈ ∑ p ∈ P.filter (·∈E), ({0,value p} : Finset ℕ) := by
      rw [←h]
      exact Finset.mem_add.mpr ⟨0,empty_choice _,x,xm,zero_add x⟩
    have sub : P.filter (·∈E) ⊆ E := fun _ hp => (mem_filter.mp hp).2
    rw [←sum_sdiff sub]
    have zero : 0 ∈ ∑ p ∈ E \ P.filter (·∈E), ({0,value p} : Finset ℕ) := by
      generalize E \ P.filter (·∈E) = V
      induction V using Finset.induction_on with
      | empty => simp
      | insert p V pm ih =>
        rw [sum_insert pm]
        exact Finset.mem_add.mpr ⟨0,by simp,0,ih,rfl⟩
    exact Finset.mem_add.mpr ⟨0,zero,x,hm,zero_add x⟩

private theorem only_eleven {x : ℕ} (xp : 0<x) (zero : dyads x=0) :
    ∃ v : ℕ, x=11^v := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · exact ⟨0,by simpa using one⟩
    by_cases p : x.Prime
    · by_cases t : x=2
      · subst x;simp [dyads,two_weight,Nat.prime_two.factorization_self] at zero
      by_cases e : x=11
      · exact ⟨1,by simpa using e⟩
      let k := (x+1)/2
      have odd := Nat.odd_iff.mp (p.odd_of_ne_two t)
      have eq : x+1=2*k := by unfold k;omega
      rw [ThresholdRepresentative.step_dyads p t e eq (by omega)] at zero
      omega
    obtain ⟨u,v,ul,vl,uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp p
    have up : 0<u := Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
    have vp : 0<v := Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
    rw [←uv,dyads_mul up vp] at zero
    obtain ⟨i,hi⟩ := ih u ul up (by omega)
    obtain ⟨j,hj⟩ := ih v vl vp (by omega)
    exact ⟨i+j,by rw [pow_add,←hi,←hj,uv]⟩

private theorem fee {p k : ℕ} (pr : p.Prime) (form : p+1=2*k) (kp : 0<k)
    (zero : dyads k=0) : token p = 1 := by
  obtain ⟨v,hv⟩ := only_eleven kp zero
  have even : v%2=0 := by
    by_contra bad
    have pow : 11^v%3=2 := by
      have con := ((show (11:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (v/2)).mul_right 11
      rw [one_pow,one_mul,←pow_mul,←pow_succ,show 2*(v/2)+1=v by omega] at con
      exact con
    have p3 : 3∣p := by rw [Nat.dvd_iff_mod_eq_zero];omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp p3
    have big := Nat.pow_le_pow_right (by decide : 0<11) (show 1≤v by omega)
    rw [pow_one] at big
    omega
  have fac : ((p+1)/2).factorization 11 = v := by
    rw [show (p+1)/2=k by omega,hv,Nat.factorization_pow]
    simp [(show Nat.Prime 11 by decide).factorization]
  unfold token
  rw [fac,show (121:ℕ)=11^2 by decide,←pow_mul,show 2*(v/2)=v by omega,←hv,if_pos form]

private theorem grow {s d c : ℕ} (cap : s^3≤3^d) (floor : 1≤d+c) :
    (s+1)^3 ≤ 3^(1+d+c) := by
  by_cases small : s≤2
  · by_cases tiny : s≤1
    · have one := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤1+d+c by omega)
      exact (Nat.pow_le_pow_left (show s+1≤2 by omega) 3).trans ((by decide : (2:ℕ)^3≤3^2).trans one)
    have eq : s=2 := by omega
    have large : 2≤d := by
      by_contra! bad
      have x := cap.trans (Nat.pow_le_pow_right (by decide : 0<3) (show d≤1 by omega))
      rw [eq] at x
      exact absurd x (by decide)
    rw [eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have first : (s+1)^3 ≤ 3*s^3 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ s by omega)
    nlinarith [Nat.zero_le (z^3),Nat.zero_le (z^2)]
  exact first.trans ((Nat.mul_le_mul_left 3 cap).trans (by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)))

private theorem rank (E : Finset ℕ)
    (pure : ∀ p ∈ E, p+1=2*121^(value p/2))
    (S : ℕ → Finset ℕ) (one : S 1 = {0}) (t : S 2 = {0}) (l : S 11 = {1})
    (sm : ∀ x y : ℕ, 0 < x → 0 < y → S (x*y) = Finset.image₂ (· + ·) (S x) (S y))
    (ss : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → S p = insert 0 (S (p+1)))
    (x : ℕ) (xp : 0<x) : ∃ T : Finset ℕ,
    T.card^3 ≤ 3^(dyads x+cost (bill E) x) ∧ S x ⊆ T + sums (cost (record E) x) := by
  have simple (U V : Finset ℕ) (vz : 0∈V) : U ⊆ U+V := by
    intro y hy
    exact Finset.mem_add.mpr ⟨y,hy,0,vz,add_zero y⟩
  have base (u y : ℕ) (h : S u={y}) : ∃ T : Finset ℕ,
      T.card^3 ≤ 3^(dyads u+cost (bill E) u) ∧ S u ⊆ T + sums (cost (record E) u) := by
    refine ⟨S u,?_,simple _ _ (empty_choice _)⟩
    rw [h,card_singleton,one_pow]
    exact Nat.succ_le_of_lt (by positivity)
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases xo : x=1
    · subst x;exact base _ _ one
    by_cases pr : x.Prime
    · by_cases tx : x=2
      · subst x;exact base _ _ t
      by_cases el : x=11
      · subst x;exact base _ _ l
      let k := (x+1)/2
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two tx)
      have eq : x+1=2*k := by unfold k;omega
      have kp : 0<k := by omega
      have kl : k<x := by have := pr.two_le;omega
      have sh : S x = insert 0 (S k) := by
        rw [ss x pr tx el,eq,sm 2 k (by decide) kp,t]
        simp
      by_cases ex : x∈E
      · have even : ∃ j : ℕ, k=11^j := by
          refine ⟨2*(value x/2),?_⟩
          rw [pow_mul]
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (eq.symm.trans (pure x ex))
        obtain ⟨j,hj⟩ := even
        have vj : value x=j := by
          change k.factorization 11 = j
          rw [hj,Nat.factorization_pow]
          simp [(show Nat.Prime 11 by decide).factorization]
        have pk (i : ℕ) : S (11^i)={i} := by
          induction i with
          | zero => simpa using one
          | succ i hi =>
            rw [pow_succ,sm _ _ (by positivity) (by decide),l,hi]
            simp
        refine ⟨{0},?_,?_⟩
        · rw [card_singleton,one_pow]
          exact Nat.succ_le_of_lt (by positivity)
        rw [sh,hj,pk,step (record E) pr tx el,combine,show ({0}:Finset ℕ)=0 from rfl,zero_add]
        have recx : sums (record E x) = {0,j} := by simp [sums,record,ex,vj]
        rw [recx]
        exact simple _ _ (empty_choice _)
      obtain ⟨T,cap,cover⟩ := ih k kl kp
      have floor : 1 ≤ dyads k + cost (bill E) k + bill E x := by
        by_cases dz : dyads k=0
        · rw [bill,if_neg ex,fee pr eq kp dz];omega
        omega
      refine ⟨insert 0 T,?_,?_⟩
      · rw [ThresholdRepresentative.step_dyads pr tx el eq kp,step (bill E) pr tx el,eq,
          mul _ (by decide : 0<2) kp,two,
          show 1+dyads k+(bill E x+(0+cost (bill E) k))=1+(dyads k+cost (bill E) k)+bill E x by omega]
        exact (Nat.pow_le_pow_left (card_insert_le ..) _).trans (grow cap floor)
      rw [sh,step (record E) pr tx el,eq,mul _ (by decide : 0<2) kp,two,
        show record E x=0 by simp [record,ex],zero_add,zero_add]
      intro y hy
      rcases mem_insert.mp hy with rfl|hm
      · exact Finset.mem_add.mpr ⟨0,by simp,0,empty_choice _,rfl⟩
      obtain ⟨u,hu,v,hv,e⟩ := Finset.mem_add.mp (cover hm)
      exact Finset.mem_add.mpr ⟨u,mem_insert_of_mem hu,v,hv,e⟩
    obtain ⟨u,v,ul,vl,uv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
    have up : 0<u := Nat.pos_of_mul_pos_right (uv.symm ▸ xp)
    have vp : 0<v := Nat.pos_of_mul_pos_left (uv.symm ▸ xp)
    obtain ⟨A,ac,ah⟩ := ih u ul up
    obtain ⟨B,bc,bh⟩ := ih v vl vp
    refine ⟨A+B,?_,?_⟩
    · rw [←uv,dyads_mul up vp,mul _ up vp,
        show dyads u+dyads v+(cost (bill E) u+cost (bill E) v)=
          dyads u+cost (bill E) u+(dyads v+cost (bill E) v) by omega,pow_add]
      apply le_trans (Nat.pow_le_pow_left (card_image₂_le (f := (· + ·)) A B) 3)
      rw [mul_pow]
      exact Nat.mul_le_mul ac bc
    rw [←uv,sm u v up vp,mul _ up vp,combine,add_add_add_comm A B]
    intro y hy
    obtain ⟨p,hp,q,hq,e⟩ := mem_image₂.mp hy
    exact Finset.mem_add.mpr ⟨p,ah hp,q,bh hq,e⟩

end PureSums

open SeedOwnership1052 ThresholdRepresentative PureSums Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu F f2 f11 rule S one t l sm ss X v P E sub R
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^n.factorization 11) from (by decide : Odd (11:ℕ)).pow)
  have eq : 2*X=11^n.factorization 11+1 := by unfold X;omega
  have xp : 0<X := Nat.pos_of_mul_pos_left (show 0<2*X by rw [eq];positivity)
  obtain ⟨T,cap,cover⟩ := PureSums.rank E (fun _ hp => (mem_filter.mp (sub hp)).2) S one t l sm ss X xp
  obtain ⟨pay,part⟩ := PureSums.totals hn hu xp eq E
  have count : (S X).card ≤ T.card * R.card :=
    (card_le_card cover).trans ((card_image₂_le ..).trans (Nat.mul_le_mul_left _ (card_le_card part)))
  rw [determined F f2 f11 rule xp.ne']
  apply le_trans (Nat.pow_le_pow_left count 3)
  rw [Nat.mul_comm T.card,mul_pow]
  exact Nat.mul_le_mul_left _ (cap.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left pay _)))

