import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
The signed replacement at a nonempty antichain carries an extra
half unit, restored to one unit whenever branches merge or an
unselected factor enters. Only a unary step x maps to 2*x-1 can
keep the weaker bound. A positive mark starts at -1 modulo 11.
The ninth such step would be divisible by 11, contradicting
ordinary primality. Thus 1023/512 per selection replaces 2.
The cofactor inequality transfers the full proof to every layer
11^e+1 dividing 11^b+1.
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

namespace PositiveFrontier
open Finset Frontier

def weightOf (F:ℕ→*ℕ) (S:Finset ℕ) := 512^S.card*(∏ z∈S,F z)
def cap (F:ℕ→*ℕ) (x:ℕ) (S:Finset ℕ) := 1023^S.card * F x

def weak (F:ℕ→*ℕ) (x:ℕ) (S:Finset ℕ) (a:ℕ) : Prop :=
  S.card=1 ∧ ∃ k:ℕ,k≤8 ∧ (∃ j:ℕ,x+2^(k+1)=11*j+1) ∧
    F x=2^k*(∏ z∈S,F z) ∧ a+1≤2*2^k

def price (F:ℕ→*ℕ) (x:ℕ) (S:Finset ℕ) (a:ℕ) : Prop :=
  (a+1)*weightOf F S ≤ cap F x S ∨ weak F x S a

def value (F:ℕ→*ℕ) (n t:ℕ) (S:Finset ℕ) : Prop :=
  ∃ z:ℤ, (11:ℤ)^t∣z-n ∧ 0<z.natAbs ∧
    (S.Nonempty → price F n S z.natAbs) ∧
    (¬S.Nonempty → z.natAbs=n ∧ n≤F n)

theorem slack {F:ℕ→*ℕ} {n a:ℕ} {S:Finset ℕ} (h:price F n S a) :
    (2*a+1)*weightOf F S ≤ 2*cap F n S := by
  rcases h with h|⟨one,k,ks,_,eq,sz⟩
  · nlinarith only [h,Nat.zero_le (weightOf F S)]
  have kp : 2^k≤256 := Nat.pow_le_pow_right (by decide : 0<2) ks
  rw [weightOf,cap,one,pow_one,pow_one,eq]
  have z : (2*a+1)*512 ≤ 2*1023*2^k := by omega
  nlinarith only [Nat.mul_le_mul_right (∏ z∈S,F z) z]

theorem share {F:ℕ→*ℕ} {n a:ℕ} {S:Finset ℕ}
    (pos:S.Nonempty → price F n S a)
    (neg:¬S.Nonempty → a=n ∧ n≤F n) :
    (2*a+(if S.Nonempty then 1 else 0))*weightOf F S ≤ 2*cap F n S := by
  by_cases ne:S.Nonempty
  · rw [if_pos ne]
    exact slack (pos ne)
  obtain ⟨e,h⟩ := neg ne
  rw [if_neg ne,weightOf,cap,not_nonempty_iff_eq_empty.mp ne]
  simpa [e] using Nat.mul_le_mul_left 2 h

theorem grow {F:ℕ→*ℕ} {x u w a b:ℕ} {S:Finset ℕ}
    (ox:ordinary x) (eq:x+1=2*11^w*u) (paid:F x=2*11^w*F u)
    (up:b≤2*11^w*a+1) (h:price F u S a) : price F x S b := by
  by_cases wz:w=0
  case neg =>
    left
    have p4 : 4≤2*11^w := by
      have hh := Nat.le_self_pow wz 11
      omega
    have low : 2*(b+1) ≤ 2*11^w*(2*a+1) := by nlinarith only [up,p4]
    have capx : cap F x S=2*11^w*cap F u S := by unfold cap; rw [paid];ring
    rw [capx]
    nlinarith only [Nat.mul_le_mul_right (weightOf F S) low,Nat.mul_le_mul_left (2*11^w) (slack h)]
  rw [wz,pow_zero,mul_one] at eq paid up
  rcases h with strong|⟨one,k,ks,⟨j,jh⟩,base,sz⟩
  · left
    have capx : cap F x S=2*cap F u S := by unfold cap; rw [paid];ring
    rw [capx]
    nlinarith only [Nat.mul_le_mul_right (weightOf F S) up,strong]
  have next : x+2^(k+1+1)=11*(2*j)+1 := by rw [pow_succ 2 (k+1)];omega
  have ok : k+1≤8 := by
    by_contra! bad
    have hk : k=8 := by omega
    rw [hk] at next
    norm_num at next
    have hit : 11∣x := by omega
    exact ox.2.2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ox.1).mp hit).symm
  exact Or.inr ⟨one,k+1,ok,⟨2*j,next⟩,by rw [paid,base,pow_succ'];ring,
    by rw [pow_succ'];omega⟩

end PositiveFrontier

namespace PositiveFrontier
open Finset Frontier

theorem blank (F:ℕ→*ℕ) {n:ℕ} (t:ℕ) (np:0<n) (ge:n≤F n) :
    value F n t ∅ := by
  exact ⟨n,by simp,by simpa using np,by simp,fun _ => ⟨by simp,ge⟩⟩

theorem stop (F:ℕ→*ℕ) {p t:ℕ} (div:11^t∣p+1) (hit:11∣p+1) :
    value F p t {p} := by
  refine ⟨-1,?_,by simp,fun _ => Or.inr ?_,by simp⟩
  · have h : (11:ℤ)^t∣(p:ℤ)+1 := by exact_mod_cast div
    rw [show -1-(p:ℤ) = -((p:ℤ)+1) by ring]
    exact dvd_neg.mpr h
  · obtain ⟨j,eq⟩ := hit
    exact ⟨by simp,0,by decide,⟨j,by norm_num;omega⟩,by simp,by decide⟩

private theorem merge {a b x y:ℕ} {A B:Finset ℕ} (ap:2≤a) (bp:2≤b)
    (ne:(A∪B).Nonempty) (xp:0<x) (yp:0<y) (xa:¬A.Nonempty→x=a)
    (yb:¬B.Nonempty→y=b) :
    4*(x*y+1)≤(2*x+(if A.Nonempty then 1 else 0))*(2*y+(if B.Nonempty then 1 else 0)) := by
  rw [union_nonempty] at ne
  by_cases u:A.Nonempty <;> by_cases v:B.Nonempty
  · rw [if_pos u,if_pos v]
    nlinarith only [xp,yp]
  · rw [if_pos u,if_neg v]
    nlinarith only [yb v,bp]
  · rw [if_neg u,if_pos v]
    nlinarith only [xa u,ap]
  · exact (ne.elim u v).elim

theorem combine (F:ℕ→*ℕ) {a b t:ℕ} {A B:Finset ℕ} (dis:Disjoint A B)
    (ap:2≤a) (bp:2≤b) (ne:(A∪B).Nonempty)
    (va:value F a t A) (vb:value F b t B) : value F (a*b) t (A∪B) := by
  obtain ⟨x,dx,xp,xs,xf⟩ := va
  obtain ⟨y,dy,yp,ys,yf⟩ := vb
  refine ⟨x*y,?_,by rw [Int.natAbs_mul]; exact Nat.mul_pos xp yp,fun _=>Or.inl ?_,
    fun no => (no ne).elim⟩
  · push_cast
    rw [show x*y-(a:ℤ)*b=(x-a)*y+a*(y-b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left dx y) (dvd_mul_of_dvd_right dy a)
  · have eq1 : weightOf F (A∪B) = weightOf F A*weightOf F B := by
      unfold weightOf
      rw [prod_union dis,card_union_of_disjoint dis,pow_add]
      ring
    have eq2 : cap F (a*b) (A∪B)=cap F a A*cap F b B := by
      unfold cap
      rw [map_mul,card_union_of_disjoint dis,pow_add]
      ring
    rw [Int.natAbs_mul,eq1,eq2]
    have low := merge ap bp ne xp yp (fun h => (xf h).1) (fun h => (yf h).1)
    have high := Nat.mul_le_mul (share xs xf) (share ys yf)
    nlinarith only [Nat.mul_le_mul_right (weightOf F A*weightOf F B) low,high]

theorem expand (F:ℕ→*ℕ) {x t u w:ℕ} {S:Finset ℕ} (ne:S.Nonempty) (ox:ordinary x)
    (eq:x+1=2*11^w*u) (paid:F x=2*11^w*F u)
    (sub:value F u (t-w) S) : value F x t S := by
  obtain ⟨z,dz,_,zs,_⟩ := sub
  refine ⟨(2*11^w:ℕ)*z-1,?_,?_,fun _=>?_,fun no => (no ne).elim⟩
  · have eq' : (x:ℤ)+1=(2*11^w:ℕ)*(u:ℤ) := by exact_mod_cast eq
    rw [show ((2*11^w:ℕ):ℤ)*z-1-x=((2*11^w:ℕ):ℤ)*(z-u) by
      linear_combination -eq']
    push_cast
    have base : (11:ℤ)^t ∣ 11^w*11^(t-w) := by
      rw [←pow_add]
      exact pow_dvd_pow _ (by omega)
    exact base.trans (mul_dvd_mul (dvd_mul_left _ _) dz)
  · apply Int.natAbs_pos.mpr
    push_cast
    intro bad
    have hh : (2:ℤ) ∣ 2*11^w*z := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [show 2*11^w*z=(1:ℤ) by linarith only [bad]] at hh
    exact (by decide : ¬(2:ℤ) ∣ 1) hh
  · have h := Int.natAbs_sub_le (((2*11^w:ℕ):ℤ)*z) 1
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at h
    exact grow ox eq paid h (zs ne)

end PositiveFrontier

namespace PositiveFrontier
open Finset Frontier

theorem assemble (F:ℕ→*ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {n t:ℕ} {S:Finset ℕ} (pos:0<n) (sep:separate S)
    (av:∀ z∈S,available n t z) (marks:∀ z∈S,11∣z+1) : value F n t S := by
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
        exact stop F dv (marks n here)
      obtain ⟨on,u,up,lt,eq,sub⟩ := children pn ne av here
      exact expand F ne on eq (by rw [step n pn on.2.1 on.2.2,eq,map_mul,map_mul,map_pow,f2,f11])
        (ih u lt up sep sub marks)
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
        (fun z zm => (mem_filter.mp zm).2) (fun z zm => marks z (sa zm))
    have ib : value F b t B := by
      apply ih b bl bp (fun x hx y hy => sep x (sb hx) y (sb hy))
      case marks => exact fun z zm => marks z (sb zm)
      intro z zm
      obtain ⟨hz,miss⟩ := mem_sdiff.mp zm
      obtain ⟨zo,q,oq,dv,h⟩ := av z hz
      rw [←eq] at dv
      refine ⟨zo,q,oq,(oq.1.dvd_mul.mp dv).resolve_left ?_,h⟩
      exact fun bad => miss (mem_filter.mpr ⟨hz,zo,q,oq,bad,h⟩)
    have a2 : 2≤a := by
      by_contra! bad
      rw [show a=1 by omega,one_mul] at eq
      omega
    have b2 : 2≤b := by
      by_contra! bad
      rw [show b=1 by omega,mul_one] at eq
      omega
    rw [←eq,←ua]
    exact combine F disjoint_sdiff_self_right a2 b2 (by rw [ua];exact ne) ia ib

theorem final {F:ℕ →* ℕ} {X b t:ℕ} {S:Finset ℕ}
    (eq:11^b+1=2*X) (small:t≤b) (v:value F X t S) (budget:F X<11^b) :
    11^t*512^S.card*(∏ z∈S,F z)<2*1023^S.card*11^b := by
  obtain ⟨x,dx,_,pay,_⟩ := v
  by_cases ne : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,prod_empty,mul_one,card_empty,pow_zero,pow_zero,mul_one,mul_one]
    exact (Nat.pow_le_pow_right (by decide : 0<11) small).trans_lt
      (lt_mul_of_one_lt_left (by positivity) (by decide))
  have fee := slack (pay ne)
  have di : (11:ℤ)^t∣2*x-1 := by
    have hx : (11:ℤ)^b+1=2*(X:ℤ) := by exact_mod_cast eq
    rw [show 2*x-1=2*(x-X)+(11:ℤ)^b by linear_combination -hx]
    exact dvd_add (dvd_mul_of_dvd_right dx _) (pow_dvd_pow 11 small)
  have lb : 11^t≤(2*x-1).natAbs := by
    have s : 0<(2*x-1).natAbs := Int.natAbs_pos.mpr (by omega)
    apply Nat.le_of_dvd s
    simpa only [Int.natAbs_pow,show Int.natAbs 11 = 11 by decide] using Int.natAbs_dvd_natAbs.mpr di
  have ub : (2*x-1).natAbs ≤ 2*x.natAbs+1 := by omega
  calc
    _ = 11^t * weightOf F S := by rw [weightOf,mul_assoc]
    _ ≤ (2*x.natAbs+1)*weightOf F S := Nat.mul_le_mul_right _ (lb.trans ub)
    _ ≤ 2*cap F X S := fee
    _ = 2*1023^S.card*F X := by rw [cap,mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_left budget (by positivity)

end PositiveFrontier

namespace PositiveFrontier

theorem tight (F:ℕ→*ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {X b e:ℕ} (ep:0<e) (eq:11^e+1=2*X) (dv:11^e+1∣11^b+1)
    (total:F (11^b+1) ≤ 2*11^b) : F X < 11^e := by
  have big : 11≤11^e := Nat.le_self_pow ep.ne' _
  have xp : 1<X := by omega
  have cap : F X < 2*X := by
    obtain ⟨Y,hy⟩ := dv
    have yp := Nat.pos_of_mul_pos_left (show 0<(11^e+1)*Y by rw [←hy];omega)
    suffices F X*Y < 2*X*Y by exact Nat.lt_of_mul_lt_mul_right this
    have heat := total.trans_lt (show 2*11^b<2*(11^b+1) by omega)
    rw [hy,eq,map_mul,map_mul,f2] at heat
    nlinarith only [heat,Nat.mul_le_mul_left (F X) (Descendant.ge F f2 f11 step yp)]
  have not11 : ¬11∣X := by
    intro hit
    have hh : 11∣11^e+1 := by rw [eq]; exact dvd_mul_of_dvd_right hit _
    have bad := Nat.dvd_sub hh (dvd_pow_self 11 ep.ne')
    simp at bad
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd xp.ne'
  have ne : p≠11 := fun h=>not11 (h ▸ pd)
  have even : 2∣F p := by
    by_cases two:p=2
    · rw [two,f2]
    have dy : 2∣p+1 := by
      have oo := Nat.odd_iff.mp (pr.odd_of_ne_two two)
      omega
    rw [step p pr two ne,←f2]
    exact map_dvd F dy
  have evenX := even.trans (map_dvd F pd)
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^e) from (by decide : Odd (11:ℕ)).pow)
  omega

end PositiveFrontier

namespace PositiveFrontier
open Finset

theorem power (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (step : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1))
    {S : Finset ℕ} {t e : ℕ} (os : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ≠ 11)
    (top : 11^t*512^S.card*(∏ z∈S,F z) < 2*1023^S.card*11^e) :
    1024^S.card*11^(t+∑ z∈S,(F z).factorization 11) < 2*1023^S.card*11^e := by
  have low : ∀ z∈S, 2*11^((F z).factorization 11) ≤ F z := by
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
    exact Nat.le_of_dvd pos (((by decide : Nat.Coprime 2 11).pow_right _).mul_dvd_of_dvd_of_dvd
      two (Nat.ordProj_dvd (F z) 11))
  have est : (∏ z∈S, 2*11^((F z).factorization 11)) ≤ ∏ z∈S,F z :=
    prod_le_prod' low
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum] at est
  refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt (Nat.mul_le_mul_left _ est) top)
  rw [show (1024:ℕ) = 512 * 2 by decide, mul_pow, pow_add]
  ring

end PositiveFrontier

namespace PositiveFrontier

theorem bernoulliNat (a n : ℕ) :
    (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    calc
      _ ≤ (a+(n+1))*(a^n*a) + n*a^n := Nat.le_add_right _ _
      _ = _ := by ring

theorem ratioBlocks {a n s : ℕ} (ha : 0 < a) (hs : a*n ≤ s) :
    2^n*a^s ≤ (a+1)^s := by
  have block : 2*a^a ≤ (a+1)^a := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = (a+a)*a^a := by ring
      _ ≤ _ := bernoulliNat a a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left block n)
    (Nat.pow_le_pow_left (Nat.le_succ a) j)

theorem saving {s T e : ℕ} (h : 1024^s*11^T < 2*1023^s*11^e) :
    T ≤ e ∧ ∀ k : ℕ, 1023*(4*k+1) ≤ s → T+k < e := by
  constructor
  · by_contra! bad
    have lb := Nat.pow_le_pow_right (by decide : 0 < 11) (show e+1 ≤ T by omega)
    rw [pow_succ] at lb
    apply (not_le.mpr h)
    calc
      _ = 1023^s*(11^e*2) := by ring
      _ ≤ 1024^s*11^T := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        ((Nat.mul_le_mul_left _ (by decide : 2 ≤ 11)).trans lb)
  · intro k hk
    by_contra! bad
    have pow : 2*11^k ≤ 2^(4*k+1) := by
      rw [pow_succ, pow_mul, mul_comm]
      exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (by decide) k)
    have lower : 2*11^k*1023^s ≤ 1024^s :=
      (Nat.mul_le_mul_right _ pow).trans (ratioBlocks (by decide) hk)
    apply (not_le.mpr h)
    calc
      _ ≤ 2*1023^s*11^(T+k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bad)
      _ = 2*11^k*1023^s*11^T := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ lower

end PositiveFrontier

open Finset Frontier PositiveFrontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu b _bp F f2 f11 step e ep div R O W L S t small selected sep Z marks
  have total := Descendant.budget hn hu F f2 f11 step
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^e) from (by decide : Odd (11:ℕ)).pow)
  obtain ⟨X,eq⟩ : 2∣11^e+1 := by omega
  have xp := Nat.pos_of_mul_pos_left (show 0<2*X by rw [←eq];exact Nat.succ_pos _)
  have budget := tight F f2 f11 step ep eq div total
  have av : ∀ z∈S,available X t z := by
    intro z zm
    obtain ⟨oz,q,qm,k,km,reach⟩ := selected z zm
    obtain ⟨n2,qm⟩ := mem_erase.mp qm
    obtain ⟨p,dv,_⟩ := Nat.mem_primeFactors.mp qm
    have n11 : q≠11 := by
      intro h
      subst q
      have bad : 11 ∣ 1 := by
        have h := Nat.dvd_sub dv (show 11 ∣ 11^e from dvd_pow_self 11 ep.ne')
        simp at h
      exact (by decide : ¬(11:ℕ) ∣ 1) bad
    rw [eq] at dv
    have qx := (p.dvd_mul.mp dv).resolve_left
      (fun h => n2 ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp h))
    exact ⟨oz,q,⟨p,n2,n11⟩,qx,k,km,reach⟩
  have witness := assemble F f2 f11 step xp (show separate S from sep) av marks
  have top := PositiveFrontier.final eq small witness budget
  have bill := PositiveFrontier.power F f2 f11 step (fun z zm => (selected z zm).1) top
  exact ⟨top,bill,saving bill⟩
