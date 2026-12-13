import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/- Bound the product of selected ordinary primes directly. -/

namespace Actual
variable (f : ℕ → ℕ)
open Finset

def ordinary (x : ℕ) : Prop := x.Prime ∧ x≠2 ∧ x≠11

def weight (x : ℕ) : ℕ := (x+1).factorization 11

def link (a c : ℕ × ℕ) : Prop :=
  ordinary a.1 ∧ ordinary c.1 ∧ c.1∣a.1+1 ∧ c.1<a.1 ∧ c.2=a.2-weight a.1

abbrev route := Relation.ReflTransGen link

def available (n t z : ℕ) : Prop :=
  f z ≤ z ∧ ordinary z ∧ ∃ q:ℕ, ordinary q ∧ q ∣ n ∧ ∃ k ≤ weight z, (k=0 ∨ 2*f z < z) ∧ route (q,t) (z,k)

def separate (S : Finset ℕ) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ i j:ℕ, route (x,i) (y,j) → x=y

theorem descends {a c:ℕ×ℕ} (h : route a c) : c.1 ≤ a.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact e.2.2.2.1.le.trans ih

theorem location {p t z : ℕ} (pp:p.Prime) (a:available f p t z) :
    ordinary p ∧ ∃ k≤weight z, (k=0 ∨ 2*f z < z) ∧ route (p,t) (z,k) := by
  obtain ⟨_,_,q,oq,div,r⟩ := a
  obtain rfl := (Nat.prime_dvd_prime_iff_eq oq.1 pp).mp div
  exact ⟨oq,r⟩

theorem cut {S : Finset ℕ} {p t:ℕ} (pp:p.Prime) (sep:separate S)
    (atp : ∀ z∈S,available f p t z) (pm:p∈S) :
    S={p} ∧ 11^t ∣ p+1 ∧ (t=0 ∨ 2*f p<p) := by
  refine ⟨?_,?_⟩
  · apply eq_singleton_iff_unique_mem.mpr
    refine ⟨pm,?_⟩
    intro z zm
    obtain ⟨_,k,_,_,r⟩ := location f pp (atp z zm)
    exact (sep p pm z zm _ _ r).symm
  · obtain ⟨_,k,h,cost,r⟩ := location f pp (atp p pm)
    rcases r.cases_head with e|⟨a,edge,tail⟩
    · have same : t=k := congrArg Prod.snd e
      rw [same]
      exact ⟨(pow_dvd_pow 11 h).trans (Nat.ordProj_dvd (p+1) 11),cost⟩
    exact ((show p≤a.1 from descends tail).not_gt edge.2.2.2.1).elim

theorem children {S : Finset ℕ} {p t:ℕ} (pp:p.Prime) (ne:S.Nonempty)
    (atp : ∀ z∈S,available f p t z) (pm:p∉S) :
    ordinary p ∧ ∃ u:ℕ,0<u ∧ u<p ∧ p+1=2*11^(weight p)*u ∧
      ∀ z∈S,available f u (t-weight p) z := by
  obtain ⟨y,ym⟩ := ne
  have op := (location f pp (atp y ym)).1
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
  obtain ⟨_,k,small,cost,r⟩ := location f pp (atp z zm)
  rcases r.cases_head with e|⟨⟨q,i⟩,edge,tail⟩
  · have same : p=z := congrArg Prod.fst e
    exact (pm (same ▸ zm)).elim
  obtain ⟨_,oq,dv,_,ei⟩ := edge
  change ordinary q at oq
  change q∣p+1 at dv
  change i=t-weight p at ei
  subst i
  refine ⟨(atp z zm).1,(atp z zm).2.1,q,oq,?_,k,small,cost,tail⟩
  rw [eq] at dv
  refine (oq.1.dvd_mul.mp dv).resolve_left ?_
  intro bad
  rcases oq.1.dvd_mul.mp bad with a|a
  · exact oq.2.1 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_two).mp a)
  · exact oq.2.2 ((Nat.prime_dvd_prime_iff_eq oq.1 (by decide : Nat.Prime 11)).mp
      (oq.1.dvd_of_dvd_pow a))


def value (n t : ℕ) (S : Finset ℕ) : Prop :=
  ∃ z:ℤ, (11:ℤ)^t∣z-n ∧
    (S.Nonempty → (z.natAbs+1)*(∏ p∈S,f p)+1≤n) ∧ (¬S.Nonempty → z.natAbs=n)

theorem blank (n t : ℕ) : value f n t ∅ :=
  ⟨n,by simp,by simp,by simp⟩

theorem stop {n t : ℕ} {S : Finset ℕ} (ne:S.Nonempty) (div:11^t∣n+1)
    (paid:2*(∏ z∈S,f z)+1≤n) : value f n t S := by
  refine ⟨(-1:ℤ),?_,fun _ => ?_,fun no => (no ne).elim⟩
  · have h : (11:ℤ)^t∣(n:ℤ)+1 := by exact_mod_cast div
    rw [show -1-(n:ℤ) = -((n:ℤ)+1) by ring]
    exact dvd_neg.mpr h
  · exact paid

theorem combine {a b t:ℕ} {A B:Finset ℕ} (dis:Disjoint A B)
    (ap:0<a) (bp:0<b) (va:value f a t A) (vb:value f b t B) :
    value f (a*b) t (A∪B) := by
  obtain ⟨x,dx,xs,xf⟩ := va
  obtain ⟨y,dy,ys,yf⟩ := vb
  refine ⟨x*y,?_,?_,?_⟩
  · push_cast
    rw [show x*y-(a:ℤ)*b=(x-a)*y+a*(y-b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left dx y) (dvd_mul_of_dvd_right dy a)
  · intro ne
    rw [Int.natAbs_mul,prod_union dis]
    by_cases u:A.Nonempty
    · by_cases v:B.Nonempty
      · exact le_trans (by ring_nf; omega) (Nat.mul_le_mul (xs u) (ys v))
      · rw [yf v,not_nonempty_iff_eq_empty.mp v,prod_empty,mul_one]
        have l := Nat.mul_le_mul_right b (xs u)
        nlinarith only [l,bp,Nat.mul_le_mul_left (∏ p∈A,f p) (show 1≤b from bp)]
    · have v := (union_nonempty.mp ne).resolve_left u
      rw [xf u,not_nonempty_iff_eq_empty.mp u,prod_empty,one_mul]
      have l := Nat.mul_le_mul_left a (ys v)
      nlinarith only [l,ap,Nat.mul_le_mul_left (∏ p∈B,f p) (show 1≤a from ap)]
  · intro no
    rw [Int.natAbs_mul,xf (fun h => no (union_nonempty.mpr (.inl h))),
      yf (fun h => no (union_nonempty.mpr (.inr h)))]

theorem expand {x t u w:ℕ} {S:Finset ℕ} (ne:S.Nonempty)
    (eq:x+1=2*11^w*u) (sub:value f u (t-w) S) : value f x t S := by
  obtain ⟨z,dz,zs,_⟩ := sub
  refine ⟨(2*11^w:ℕ)*z-1,?_,fun _=>?_,fun no => (no ne).elim⟩
  · have eq' : (x:ℤ)+1=(2*11^w:ℕ)*(u:ℤ) := by exact_mod_cast eq
    rw [show ((2*11^w:ℕ):ℤ)*z-1-x=((2*11^w:ℕ):ℤ)*(z-u) by
      linear_combination -eq']
    push_cast
    have base : (11:ℤ)^t ∣ 11^w*11^(t-w) := by
      rw [←pow_add]
      exact pow_dvd_pow _ (by omega)
    exact base.trans (mul_dvd_mul (dvd_mul_left _ _) dz)

  · have h := Int.natAbs_sub_le (((2*11^w:ℕ):ℤ)*z) 1
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at h
    have m : 2≤2*11^w := Nat.le_mul_of_pos_right _ (by positivity)
    have hr := Nat.mul_le_mul_left (2*11^w) (zs ne)
    have v := Nat.mul_le_mul_right (∏ p∈S,f p) h
    nlinarith only [hr, v, m, eq, Nat.mul_le_mul_right (∏ p∈S,f p) m]

theorem assemble {n t:ℕ} {S:Finset ℕ} (pos:0<n) (sep:separate S)
    (av:∀ z∈S,available f n t z) : (∏ p∈S,f p)≤n ∧ (0<t → value f n t S) := by
  classical
  induction n using Nat.strong_induction_on generalizing t S with
  | h n ih =>
    by_cases ne:S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne,prod_empty]
      exact ⟨pos,fun _ => blank f _ _⟩
    have big : 2≤n := by
      obtain ⟨z,zm⟩ := ne
      obtain ⟨_,_,q,oq,dv,_⟩ := av z zm
      exact oq.1.two_le.trans (Nat.le_of_dvd pos dv)
    by_cases pn:n.Prime
    · by_cases here:n∈S
      · obtain ⟨eq,dv,caseN⟩ := cut f pn sep av here
        rw [eq,prod_singleton]
        exact ⟨(av n here).1,fun tp => stop f (singleton_nonempty _) dv
          (by rw [prod_singleton]; omega)⟩
      obtain ⟨_,u,up,lt,eq,sub⟩ := children f pn ne av here
      obtain ⟨size,smaller⟩ := ih u lt up sep sub
      refine ⟨size.trans lt.le,?_⟩
      intro tp
      by_cases first : t≤weight n
      · apply stop f ne ((pow_dvd_pow 11 first).trans (Nat.ordProj_dvd (n+1) 11))
        have high := Nat.mul_le_mul_right u (Nat.le_self_pow
          (show weight n≠0 by omega) 11)
        nlinarith only [up,high,eq,size]
      exact expand f ne eq (smaller (by omega))
    obtain ⟨a,b,al,bl,eq⟩ := (Nat.not_prime_iff_exists_mul_eq big).mp pn
    have ap := Nat.pos_of_mul_pos_right (show 0<a*b by omega)
    have bp := Nat.pos_of_mul_pos_left (show 0<a*b by omega)
    let A:=S.filter (fun z=>available f a t z)
    let B:=S \ A
    have sa : A⊆S := filter_subset _ _
    have sb : B⊆S := sdiff_subset
    have ua : A∪B=S := union_sdiff_of_subset sa
    have ia : (∏ p∈A,f p)≤a ∧ (0<t → value f a t A) :=
      ih a al ap (fun x hx y hy => sep x (sa hx) y (sa hy))
        (fun z zm => (mem_filter.mp zm).2)
    have ib : (∏ p∈B,f p)≤b ∧ (0<t → value f b t B) := by
      apply ih b bl bp (fun x hx y hy => sep x (sb hx) y (sb hy))
      intro z zm
      obtain ⟨hz,miss⟩ := mem_sdiff.mp zm
      obtain ⟨cost,zo,q,oq,dv,h⟩ := av z hz
      rw [←eq] at dv
      refine ⟨cost,zo,q,oq,(oq.1.dvd_mul.mp dv).resolve_left ?_,h⟩
      exact fun bad => miss (mem_filter.mpr ⟨hz,cost,zo,q,oq,bad,h⟩)

    rw [←eq,←ua]
    exact ⟨by rw [prod_union disjoint_sdiff_self_right];exact Nat.mul_le_mul ia.1 ib.1,
      fun tp => combine f disjoint_sdiff_self_right ap bp (ia.2 tp) (ib.2 tp)⟩

theorem result :
∀ e:ℕ,0<e→
let R:=(11^e+1:ℕ).primeFactors.erase 2
let O (x:ℕ):=x.Prime∧x≠2∧x≠11
let W (x:ℕ):=(x+1).factorization 11
let L:=Relation.ReflTransGen (fun a c:ℕ×ℕ=>
O a.1∧O c.1∧c.1∣a.1+1∧c.1<a.1∧c.2=a.2-W a.1)
∀ S:Finset ℕ,∀ t:ℕ,t≤e→
∀ f:ℕ→ℕ,
(∀ z∈S,f z≤z∧O z∧∃ q∈R,∃ k≤W z,(k=0∨2*f z<z)∧L (q,t) (z,k))→
(∀ x∈S,∀ y∈S,∀ i j:ℕ,L (x,i) (y,j)→x=y)→
S.Nonempty→
(11^t+1)*(∏ z∈S,f z)+(if t=0 then 0 else 2)≤11^e+1 := by
  intro e ep R O W L S t small f selected sep ne
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^e) from (by decide : Odd (11:ℕ)).pow)
  obtain ⟨X,eq⟩ : 2∣11^e+1 := by omega
  have xp := Nat.pos_of_mul_pos_left (show 0<2*X by rw [←eq];exact Nat.succ_pos _)
  have av : ∀ z∈S,available f X t z := by
    intro z zm
    obtain ⟨cost,oz,q,qm,k,km,ok,reach⟩ := selected z zm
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
    exact ⟨cost,oz,q,⟨p,n2,n11⟩,qx,k,km,ok,reach⟩

  obtain ⟨size,witness⟩ := assemble f xp (show separate S from sep) av
  by_cases tz : t=0
  · rw [if_pos tz, tz, pow_zero]
    omega
  rw [if_neg tz]
  obtain ⟨x,dx,pay,_⟩ := witness (by omega)
  have di : (11:ℤ)^t∣2*x-1 := by
    have hx : (11:ℤ)^e+1=2*(X:ℤ) := by exact_mod_cast eq
    rw [show 2*x-1=2*(x-X)+(11:ℤ)^e by linear_combination -hx]
    exact dvd_add (dvd_mul_of_dvd_right dx _) (pow_dvd_pow 11 small)
  have lb : 11^t≤(2*x-1).natAbs := by
    have s : 0<(2*x-1).natAbs := Int.natAbs_pos.mpr (by omega)
    apply Nat.le_of_dvd s
    simpa only [Int.natAbs_pow,show Int.natAbs 11 = 11 by decide] using Int.natAbs_dvd_natAbs.mpr di
  have ub : (2*x-1).natAbs ≤ 2*x.natAbs+1 := by omega

  have gb := Nat.mul_le_mul_right (∏ z∈S,f z) (lb.trans ub)
  nlinarith only [eq,gb,pay ne]

end Actual

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := Actual.result
