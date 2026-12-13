import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
For S an antichain, construct a signed value by replacing every
chosen prime by -1. At a prime on a selected path, its local
power of eleven pays for the decrease in the residual threshold.
For a product, split the antichain between the two factors.
The extra unit in the absolute bound for a nonempty selection
absorbs every subtraction, independently of the path length.
Finally subtract 1 after doubling the signed value. This yields
a nonzero odd multiple of the required power of eleven.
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

namespace Frontier
open Finset

def ordinary (x : ℕ) : Prop := x.Prime ∧ x≠2 ∧ x≠11

def weight (x : ℕ) : ℕ := (x+1).factorization 11

def link (a c : ℕ × ℕ) : Prop :=
  ordinary a.1 ∧ ordinary c.1 ∧ c.1∣a.1+1 ∧ c.1<a.1 ∧ c.2=a.2-weight a.1

abbrev route := Relation.ReflTransGen link

def available (n t z : ℕ) : Prop :=
  ordinary z ∧ ∃ q:ℕ, ordinary q ∧ q ∣ n ∧ ∃ k ≤ weight z, route (q,t) (z,k)

def separate (S : Finset ℕ) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ i j:ℕ, route (x,i) (y,j) → x=y

theorem descends {a c:ℕ×ℕ} (h : route a c) : c.1 ≤ a.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact e.2.2.2.1.le.trans ih

theorem location {p t z : ℕ} (pp:p.Prime) (a:available p t z) :
    ordinary p ∧ ∃ k≤weight z, route (p,t) (z,k) := by
  obtain ⟨_,q,oq,div,r⟩ := a
  obtain rfl := (Nat.prime_dvd_prime_iff_eq oq.1 pp).mp div
  exact ⟨oq,r⟩

theorem cut {S : Finset ℕ} {p t:ℕ} (pp:p.Prime) (sep:separate S)
    (atp : ∀ z∈S,available p t z) (pm:p∈S) :
    S={p} ∧ 11^t ∣ p+1 := by
  refine ⟨?_,?_⟩
  · apply eq_singleton_iff_unique_mem.mpr
    refine ⟨pm,?_⟩
    intro z zm
    obtain ⟨_,k,_,r⟩ := location pp (atp z zm)
    exact (sep p pm z zm _ _ r).symm
  · obtain ⟨_,k,h,r⟩ := location pp (atp p pm)
    rcases r.cases_head with e|⟨a,edge,tail⟩
    · have same : t=k := congrArg Prod.snd e
      rw [same]
      exact (pow_dvd_pow 11 h).trans (Nat.ordProj_dvd (p+1) 11)
    exact ((show p≤a.1 from descends tail).not_gt edge.2.2.2.1).elim

theorem children {S : Finset ℕ} {p t:ℕ} (pp:p.Prime) (ne:S.Nonempty)
    (atp : ∀ z∈S,available p t z) (pm:p∉S) :
    ordinary p ∧ ∃ u:ℕ,0<u ∧ u<p ∧ p+1=2*11^(weight p)*u ∧
      ∀ z∈S,available u (t-weight p) z := by
  obtain ⟨y,ym⟩ := ne
  have op := (location pp (atp y ym)).1
  have even : 2∣p+1 := by
    have h := Nat.odd_iff.mp (pp.odd_of_ne_two op.2.1)
    omega
  obtain ⟨u,eq⟩ := ((by decide : Nat.Coprime 2 11).pow_right (weight p)).mul_dvd_of_dvd_of_dvd
    even (Nat.ordProj_dvd (p+1) 11)
  have up := Nat.pos_of_mul_pos_left (show 0<2*11^(weight p)*u by rw [←eq];omega)
  have bound : 2*u≤p+1 := by
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  have p2 := pp.two_le
  refine ⟨op,u,up,by omega,eq,?_⟩
  intro z zm
  obtain ⟨_,k,small,r⟩ := location pp (atp z zm)
  rcases r.cases_head with e|⟨⟨q,i⟩,edge,tail⟩
  · have same : p=z := congrArg Prod.fst e
    exact (pm (same ▸ zm)).elim
  obtain ⟨_,oq,dv,_,ei⟩ := edge
  change ordinary q at oq
  change q∣p+1 at dv
  change i=t-weight p at ei
  subst i
  refine ⟨(atp z zm).1,q,oq,?_,k,small,tail⟩
  rw [eq] at dv
  refine (oq.1.dvd_mul.mp dv).resolve_left ?_
  intro bad
  rcases oq.1.dvd_mul.mp bad with a|a
  · exact oq.2.1 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_two).mp a)
  · exact oq.2.2 ((Nat.prime_dvd_prime_iff_eq oq.1 (by decide : Nat.Prime 11)).mp
      (oq.1.dvd_of_dvd_pow a))

end Frontier

namespace Frontier
open Finset

def extra (S : Finset ℕ) : ℕ := if S.Nonempty then 1 else 0

def value (F:ℕ→*ℕ) (n t:ℕ) (S:Finset ℕ) : Prop :=
  ∃ z:ℤ, (11:ℤ)^t ∣ z-n ∧ 0<z.natAbs+extra S ∧
   (z.natAbs+extra S)*(∏ x∈S,F x) ≤ 2^S.card*F n

theorem blank (F:ℕ→*ℕ) {n:ℕ} (t:ℕ) (np:0<n) (ge:n≤F n) :
    value F n t ∅ := by
  refine ⟨n,by simp,by simpa [extra] using np,?_⟩
  simpa [extra] using ge

theorem stop (F:ℕ→*ℕ) {p t:ℕ} (div:11^t∣p+1) : value F p t {p} := by
  refine ⟨-1,?_,by simp [extra],?_⟩
  · have h : (11:ℤ)^t∣(p:ℤ)+1 := by exact_mod_cast div
    rw [show -1-(p:ℤ) = -((p:ℤ)+1) by ring]
    exact dvd_neg.mpr h
  · simp [extra]

private theorem extraProd {A B:Finset ℕ} {x y:ℕ}
    (xp : 0<x+extra A) (yp : 0<y+extra B) :
    x*y+extra (A∪B) ≤ (x+extra A)*(y+extra B) := by
  by_cases a:A.Nonempty <;> by_cases b:B.Nonempty <;>
    simp only [extra,union_nonempty,a,b,or_false,false_or,true_or,if_true,if_false] at xp yp ⊢ <;> nlinarith

theorem combine (F:ℕ→*ℕ) {a b t:ℕ} {A B:Finset ℕ} (dis: Disjoint A B)
    (va:value F a t A) (vb:value F b t B) : value F (a*b) t (A∪B) := by
  obtain ⟨x,dx,xp,xs⟩ := va
  obtain ⟨y,dy,yp,ys⟩ := vb
  refine ⟨x*y,?_,?_,?_⟩
  · push_cast
    rw [show x*y-(a:ℤ)*b=(x-a)*y+a*(y-b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left dx y) (dvd_mul_of_dvd_right dy a)
  · rw [Int.natAbs_mul]
    by_cases ne : (A∪B).Nonempty
    · simp [extra,ne]
    rw [extra,if_neg ne,add_zero]
    rw [union_nonempty,not_or] at ne
    simp only [extra,if_neg ne.1,if_neg ne.2,add_zero] at xp yp
    exact Nat.mul_pos xp yp
  · rw [Int.natAbs_mul, prod_union dis, card_union_of_disjoint dis, pow_add, map_mul]
    refine (Nat.mul_le_mul_right _ (extraProd xp yp)).trans ?_
    rw [mul_mul_mul_comm (x.natAbs+extra A),mul_mul_mul_comm (2^A.card)]
    exact Nat.mul_le_mul xs ys

theorem expand (F:ℕ→*ℕ) {x t u w:ℕ} {S:Finset ℕ} (ne:S.Nonempty)
    (eq:x+1=2*11^w*u) (paid:F x=2*11^w*F u)
    (sub:value F u (t-w) S) : value F x t S := by
  obtain ⟨z,dz,_,zs⟩ := sub
  have mpos : 2≤2*11^w := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨(2*11^w:ℕ)*z-1,?_,by simp [extra,ne],?_⟩
  · have eq' : (x:ℤ)+1=(2*11^w:ℕ)*(u:ℤ) := by exact_mod_cast eq
    rw [show ((2*11^w:ℕ):ℤ)*z-1-x=((2*11^w:ℕ):ℤ)*(z-u) by
      linear_combination -eq']
    push_cast
    have base : (11:ℤ)^t ∣ 11^w*11^(t-w) := by
      rw [←pow_add]
      exact pow_dvd_pow _ (by omega)
    exact base.trans (mul_dvd_mul (dvd_mul_left _ _) dz)
  · rw [paid]
    have h := Int.natAbs_sub_le (((2*11^w:ℕ):ℤ)*z) 1
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at h
    have low : (((2*11^w:ℕ):ℤ)*z-1).natAbs+extra S ≤ 2*11^w*(z.natAbs+extra S) := by
      rw [extra,if_pos ne,mul_add,mul_one]
      omega
    refine (Nat.mul_le_mul_right _ low).trans ?_
    rw [mul_assoc, mul_left_comm (2^S.card)]
    exact Nat.mul_le_mul_left _ zs

end Frontier

namespace Frontier
open Finset

theorem assemble (F:ℕ→*ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {n t:ℕ} {S:Finset ℕ} (pos:0<n) (sep:separate S)
    (av:∀ z∈S,available n t z) : value F n t S := by
  classical
  induction n using Nat.strong_induction_on generalizing t S with
  | h n ih =>
    by_cases ne:S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact blank F _ pos (Descendant.ge F f2 f11 step pos)
    have big : 2≤n := by
      obtain ⟨z,zm⟩ := ne
      obtain ⟨_,q,oq,dv,_⟩ := av z zm
      exact oq.1.two_le.trans (Nat.le_of_dvd pos dv)
    by_cases pn:n.Prime
    · by_cases here:n∈S
      · obtain ⟨eq,dv⟩ := cut pn sep av here
        rw [eq]
        exact stop F dv
      obtain ⟨on,u,up,lt,eq,sub⟩ := children pn ne av here
      exact expand F ne eq (by rw [step n pn on.2.1 on.2.2,eq,map_mul,map_mul,map_pow,f2,f11])
        (ih u lt up sep sub)
    obtain ⟨a,b,al,bl,eq⟩ := (Nat.not_prime_iff_exists_mul_eq big).mp pn
    have ap := Nat.pos_of_mul_pos_right (show 0<a*b by omega)
    have bp := Nat.pos_of_mul_pos_left (show 0<a*b by omega)
    let A:=S.filter (fun z=>available a t z)
    let B:=S \ A
    have sa : A⊆S := filter_subset _ _
    have sb : B⊆S := sdiff_subset
    have ua : A∪B=S := union_sdiff_of_subset sa
    have ia : value F a t A :=
      ih a al ap (fun x hx y hy => sep x (sa hx) y (sa hy))
        (fun z zm => (mem_filter.mp zm).2)
    have ib : value F b t B := by
      apply ih b bl bp (fun x hx y hy => sep x (sb hx) y (sb hy))
      intro z zm
      obtain ⟨hz,miss⟩ := mem_sdiff.mp zm
      obtain ⟨zo,q,oq,dv,h⟩ := av z hz
      rw [←eq] at dv
      refine ⟨zo,q,oq,(oq.1.dvd_mul.mp dv).resolve_left ?_,h⟩
      exact fun bad => miss (mem_filter.mpr ⟨hz,zo,q,oq,bad,h⟩)
    rw [←eq,←ua]
    exact combine F disjoint_sdiff_self_right ia ib

theorem final {F:ℕ →* ℕ} {X b t:ℕ} {S:Finset ℕ} (pp:0<∏ z∈S,F z)
    (eq:11^b+1=2*X) (small:t≤b) (v:value F X t S) (budget:F X≤11^b) :
    11^t*(∏ z∈S,F z)<2^(S.card+1)*11^b := by
  obtain ⟨x,dx,_,pay⟩ := v
  by_cases ne : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,prod_empty,mul_one,card_empty]
    exact (Nat.pow_le_pow_right (by decide : 0<11) small).trans_lt
      (lt_mul_of_one_lt_left (by positivity) (by decide))
  rw [extra,if_pos ne] at pay
  have di : (11:ℤ)^t∣2*x-1 := by
    have hx : (11:ℤ)^b+1=2*(X:ℤ) := by exact_mod_cast eq
    rw [show 2*x-1=2*(x-X)+(11:ℤ)^b by linear_combination -hx]
    exact dvd_add (dvd_mul_of_dvd_right dx _) (pow_dvd_pow 11 small)
  have lb : 11^t≤(2*x-1).natAbs := by
    have s : 0<(2*x-1).natAbs := Int.natAbs_pos.mpr (by omega)
    apply Nat.le_of_dvd s
    simpa only [Int.natAbs_pow,show Int.natAbs 11 = 11 by decide] using Int.natAbs_dvd_natAbs.mpr di
  have ub : (2*x-1).natAbs<2*(x.natAbs+1) := by omega
  calc
    _ < (2*(x.natAbs+1))*(∏ z∈S,F z) := Nat.mul_lt_mul_of_pos_right (lb.trans_lt ub) pp
    _ ≤ 2*(2^S.card*F X) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ pay
    _ ≤ _ := by rw [pow_succ',mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ budget)

end Frontier

namespace Frontier
open Finset

theorem terminal (F : ℕ →* ℕ) (f2 : F 2=2) (f11 : F 11=11)
    (step : ∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {S : Finset ℕ} {t b : ℕ} (os : ∀ z∈S,z.Prime ∧ z≠2 ∧ z≠11)
    (top : 11^t*(∏ z∈S,F z)<2^(S.card+1)*11^b) :
    let Z:=∑ z∈S,(F z).factorization 11
    t+Z≤b ∧ ((∃ z∈S,4∣F z) → t+Z<b) := by
  intro Z
  let u := fun z => 2*11^((F z).factorization 11)
  have low : ∀ z∈S, u z ≤ F z ∧ (4 ∣ F z → 2*u z ≤ F z) := by
    intro z hz
    obtain ⟨p,ne,nz⟩ := os z hz
    have pos := p.pos.trans_le (Descendant.ge F f2 f11 step p.pos)
    have dy : 2 ∣ z+1 := by
      have := Nat.odd_iff.mp (p.odd_of_ne_two ne)
      omega
    obtain ⟨r,hr⟩ := dy
    have two : 2 ∣ F z := by
      rw [step z p ne nz, hr, map_mul, f2]
      exact dvd_mul_right _ _
    constructor
    · exact Nat.le_of_dvd pos (((by decide : Nat.Coprime 2 11).pow_right _).mul_dvd_of_dvd_of_dvd
        two (Nat.ordProj_dvd (F z) 11))
    · intro four
      unfold u
      rw [← mul_assoc]
      exact Nat.le_of_dvd pos (((by decide : Nat.Coprime 4 11).pow_right _).mul_dvd_of_dvd_of_dvd
        four (Nat.ordProj_dvd (F z) 11))
  have estimate : ∀ T ⊆ S, ∏ z∈T,u z ≤ ∏ z∈T,F z :=
    fun T h => prod_le_prod' (fun z hz => (low z (h hz)).1)
  have eq : 11^t*(∏ z∈S,u z) = 2^S.card * 11^(t+Z) := by
    unfold u Z
    rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, pow_add]
    ring
  constructor
  · have h := lt_of_le_of_lt (Nat.mul_le_mul_left (11^t) (estimate S (Subset.refl _))) top
    rw [eq, pow_succ] at h
    by_contra! bad
    have hh := Nat.pow_le_pow_right (by decide : 0<11) (show b+1≤t+Z by omega)
    rw [pow_succ] at hh
    nlinarith only [h,Nat.mul_le_mul_left (2^S.card) hh,
      show 0 ≤ 2^S.card*11^b from Nat.zero_le _]
  · rintro ⟨z,hz,h4⟩
    have extra : 2*(∏ z∈S,u z) ≤ ∏ z∈S,F z := by
      rw [← mul_prod_erase S u hz, ← mul_prod_erase S (fun a => F a) hz, ← mul_assoc]
      exact Nat.mul_le_mul ((low z hz).2 h4) (estimate _ (erase_subset _ _))
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left (11^t) extra) top
    rw [mul_left_comm, eq, pow_succ, mul_comm (2^S.card) 2, mul_assoc 2 (2^S.card)] at h
    by_contra! bad
    exact (not_le.mpr h) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<11) bad)))

end Frontier

open Finset Frontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu b bp F f2 f11 step R O W L S t small selected sep Z
  have total := Descendant.budget hn hu F f2 f11 step
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^b) from (by decide : Odd (11:ℕ)).pow)
  obtain ⟨X,eq⟩ : 2∣11^b+1 := by omega
  have xp := Nat.pos_of_mul_pos_left (show 0<2*X by rw [←eq];exact Nat.succ_pos _)
  have budget : F X≤11^b := by
    change F (11^b+1)≤2*11^b at total
    rw [eq,map_mul,f2] at total
    omega
  have av : ∀ z∈S,available X t z := by
    intro z zm
    obtain ⟨oz,q,qm,k,km,reach⟩ := selected z zm
    obtain ⟨n2,qm⟩ := mem_erase.mp qm
    obtain ⟨p,dv,_⟩ := Nat.mem_primeFactors.mp qm
    have n11 : q≠11 := by
      intro h
      subst q
      have bad : 11 ∣ 1 := by
        have h := Nat.dvd_sub dv (show 11 ∣ 11^b from dvd_pow_self 11 bp.ne')
        simp at h
      exact (by decide : ¬(11:ℕ) ∣ 1) bad
    rw [eq] at dv
    have qx := (p.dvd_mul.mp dv).resolve_left
      (fun h => n2 ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp h))
    exact ⟨oz,q,⟨p,n2,n11⟩,qx,k,km,reach⟩
  have witness := assemble F f2 f11 step xp (show separate S from sep) av
  have pp : 0<∏ z∈S,F z := prod_pos (fun z zm =>
    (selected z zm).1.1.pos.trans_le (Descendant.ge F f2 f11 step (selected z zm).1.1.pos))
  have top := Frontier.final pp eq small witness budget
  exact ⟨top,terminal F f2 f11 step (fun z zm => (selected z zm).1) top⟩
