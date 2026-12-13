import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Take any nonempty antichain of ordinary primes, with arbitrary
local marks and any common threshold. We induct simultaneously on
actual sizes and a signed substitute at positive residual threshold.
At the first crossing replace by -1, charging earlier crossings
against the size of the entire child product. A single selected
vertex at the crossing may have only one dyadic factor. Its unary
ancestors have bounded length by primality, retaining an additive
margin in every case. No bound from a previous cut is assumed.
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

namespace StrictFrontier
open Frontier Finset

def H (F:ℕ→*ℕ) (S:Finset ℕ) : ℕ := ∏ z∈S,11^((F z).factorization 11)

def unfunded (S:Finset ℕ) := (S.filter fun z => ¬11∣z+1).card

def P (S:Finset ℕ) := 1025^S.card * 73^(unfunded S)
def Q (S:Finset ℕ) := 1024^S.card * 40^(unfunded S)

theorem factors {A B:Finset ℕ} (dis:Disjoint A B) :
    P (A∪B)=P A*P B ∧ Q (A∪B)=Q A*Q B := by
  have eu : unfunded (A∪B)=unfunded A+unfunded B := by
    unfold unfunded
    rw [filter_union,card_union_of_disjoint
      (dis.mono (filter_subset _ _) (filter_subset _ _))]
  unfold P Q
  rw [eu,card_union_of_disjoint dis]
  simp only [pow_add]
  constructor <;> ring

theorem paidOne {n:ℕ} (hit:11∣n+1) : P {n}=1025 ∧ Q {n}=1024 := by
  simp [P,Q,unfunded,hit]

def raw (F:ℕ→*ℕ) (x:ℕ) (S:Finset ℕ) (a:ℕ) : Prop :=
  P S*((a+1)*H F S+1) ≤ Q S*x

def chain (F:ℕ→*ℕ) (x:ℕ) (S:Finset ℕ) (a:ℕ) : Prop :=
  (P S=1025 ∧ Q S=1024) ∧ 11∣H F S ∧ ∃ k A:ℕ,k≤8 ∧ A+1=2^(k+1) ∧
    x+A=(A+1)*H F S ∧ a≤A ∧ ((H F S=121 ∧ k=0) ∨ 1771561≤H F S)

def price (F:ℕ→*ℕ) (x:ℕ) (S:Finset ℕ) (a:ℕ) : Prop :=
  raw F x S a ∨ chain F x S a

def value (F:ℕ→*ℕ) (n t:ℕ) (S:Finset ℕ) : Prop :=
  ∃ z:ℤ, (11:ℤ)^t∣z-n ∧ 0<z.natAbs ∧
    (S.Nonempty → price F n S z.natAbs) ∧
    (¬S.Nonempty → z.natAbs=n)

theorem slack {F:ℕ→*ℕ} {n a:ℕ} {S:Finset ℕ} (h:price F n S a) :
    P S*((2*a+1)*H F S+1) ≤ 2*Q S*n := by
  rcases h with h|⟨one,_,k,A,ks,eq,idn,small,casesH⟩
  · unfold raw at h
    nlinarith only [h,Nat.zero_le (P S*H F S), Nat.zero_le (P S)]
  rw [one.1,one.2]
  rcases casesH with ⟨hh,zero⟩|hh
  · rw [zero] at eq
    norm_num at eq
    rw [hh] at idn ⊢
    omega
  have bound : A+1≤512 := eq.trans_le (Nat.pow_le_pow_right
    (by decide : 0<2) (show k+1≤9 by omega))
  nlinarith only [idn,hh,bound,Nat.mul_le_mul_right (H F S) small,
    Nat.mul_le_mul_right (H F S) bound]

private theorem forward {S:Finset ℕ} {X u a b m K:ℕ} (eq:X+1=m*u) (up:b ≤ m*a+1)
    (h:P S*(m*a*K+2*K+2) ≤ Q S*m*u) :
    P S*((b+1)*K+1) ≤ Q S*X := by
  have c : Q S ≤ P S := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.pow_le_pow_left (by decide) _)
  have big := Nat.mul_le_mul_left (P S*K) up
  nlinarith only [c,big,h,congrArg (Q S*·) eq]

theorem grow {F:ℕ→*ℕ} {x u w a b:ℕ} {S:Finset ℕ}
    (ox:ordinary x) (eq:x+1=2*11^w*u)
    (up:b≤2*11^w*a+1) (h:price F u S a) : price F x S b := by
  by_cases wz:w=0
  case neg =>
    left
    apply forward eq up
    have p4 : 4≤2*11^w := by
      have hh := Nat.le_self_pow wz 11
      omega
    have h4 := Nat.mul_le_mul_left (P S*(H F S+1)) p4
    nlinarith only [h4,Nat.mul_le_mul_left (2*11^w) (slack h)]
  rw [wz,pow_zero,mul_one] at eq up
  rcases h with strong|⟨one,dv,k,A,ks,eqA,repr,small,casesH⟩
  · left
    apply forward eq up
    unfold raw at strong
    nlinarith only [strong]
  have hb : 1771561≤H F S := by
    rcases casesH with ⟨hh,hk⟩|hh
    · rw [hk] at eqA
      norm_num at eqA
      rw [hh] at repr
      have ox' := ox.1
      rw [show x=481 by omega] at ox'
      exact ((by decide : ¬(13=1 ∨ 13=481)) ((Nat.dvd_prime ox').mp (by decide))).elim
    exact hh
  have next : x+(2*A+1)=(2*A+1+1)*H F S := by nlinarith only [eq,repr]
  have ok : k+1≤8 := by
    by_contra! bad
    have hk : k=8 := by omega
    rw [hk] at eqA
    norm_num at eqA
    have hit : 11∣x := by
      have h1 : 11∣x+(2*A+1) := by rw [next];exact dvd_mul_of_dvd_right dv _
      omega
    exact ox.2.2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ox.1).mp hit).symm
  exact Or.inr ⟨one,dv,k+1,2*A+1,ok,by rw [pow_succ 2 (k+1),←eqA];omega,next,
    by omega,Or.inr hb⟩

end StrictFrontier

namespace StrictFrontier
open Finset Frontier

theorem blank (F:ℕ→*ℕ) {n:ℕ} (t:ℕ) (np:0<n) :
    value F n t ∅ := by
  exact ⟨n,by simp,by simpa using np,by simp,fun _ => by simp⟩

def leaf (F:ℕ→*ℕ) (p:ℕ) : Prop :=
  p+1=2*H F {p} ∧ 11∣H F {p} ∧ (H F {p}=121 ∨ 1771561≤H F {p})

theorem stop (F:ℕ→*ℕ) {p t:ℕ} (div:11^t∣p+1) (hit:leaf F p) :
    value F p t {p} := by
  refine ⟨-1,?_,by simp,fun _ => Or.inr ?_,by simp⟩
  · have h : (11:ℤ)^t∣(p:ℤ)+1 := by exact_mod_cast div
    rw [show -1-(p:ℤ) = -((p:ℤ)+1) by ring]
    exact dvd_neg.mpr h
  · refine ⟨paidOne (by rw [hit.1]; exact dvd_mul_of_dvd_right hit.2.1 _),hit.2.1,0,1,by decide,by decide,hit.1,by decide,?_⟩
    exact hit.2.2.imp_left (fun h => ⟨h,rfl⟩)

private theorem merge {a b h k:ℕ} (ap:0<a) (bp:0<b) (hp:0<h) (kp:0<k) :
    4*((a*b+1)*(h*k)+1) ≤ ((2*a+1)*h+1)*((2*b+1)*k+1) := by
  have h1 : 1≤a := ap
  have h2 : 1≤b := bp
  nlinarith only [Nat.mul_le_mul_right (h*k) h1,Nat.mul_le_mul_right (h*k) h2,
    Nat.mul_le_mul_right h h1,Nat.mul_le_mul_right k h2,hp,kp,Nat.zero_le (h*k)]

private theorem single {F:ℕ→*ℕ} {a b x:ℕ} {A:Finset ℕ}
    (bp:2≤b) (paid:price F a A x) : raw F (a*b) A (x*b) := by
  unfold raw
  have low := Nat.mul_le_mul_left (P A*(H F A+1)) bp
  nlinarith only [low,Nat.mul_le_mul_right b (slack paid)]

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
  · rw [Int.natAbs_mul]
    by_cases u:A.Nonempty
    · by_cases v:B.Nonempty
      · have hp : 0<H F A := by unfold H; positivity
        have kp : 0<H F B := by unfold H; positivity
        have h := merge xp yp hp kp
        have eq : H F (A∪B)=H F A*H F B := prod_union dis
        rw [raw,eq,(factors dis).1,(factors dis).2]
        nlinarith only [Nat.mul_le_mul_left (P A*P B) h,
          Nat.mul_le_mul (slack (xs u)) (slack (ys v))]
      · rw [yf v,not_nonempty_iff_eq_empty.mp v,union_empty]
        exact single bp (xs u)
    · have v := (union_nonempty.mp ne).resolve_left u
      rw [xf u,not_nonempty_iff_eq_empty.mp u,empty_union,mul_comm a b,mul_comm a]
      exact single ap (ys v)

theorem expand (F:ℕ→*ℕ) {x t u w:ℕ} {S:Finset ℕ} (ne:S.Nonempty) (ox:ordinary x)
    (eq:x+1=2*11^w*u)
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
    exact grow ox eq h (zs ne)

end StrictFrontier

namespace StrictFrontier

theorem pure (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (step : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1))
    {p : ℕ} (pp : p.Prime) (n2 : p ≠ 2) (n11 : p ≠ 11)
    (hit : 11 ∣ p+1) (no : ¬4 ∣ F p) :
    let H := 11^((F p).factorization 11)
    p+1 = 2*H ∧ 11 ∣ H ∧ (H = 121 ∨ 1771561 ≤ H) := by
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two n2)
  obtain ⟨u, hu⟩ : 2 ∣ p+1 := by omega
  have fp : F p = 2*F u := by rw [step p pp n2 n11, hu, map_mul, f2]
  have un : u ≠ 0 := by omega
  have up : u = 11 ^ u.primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd un ?_
    intro q pq qd
    by_contra ne
    have even : 2 ∣ F q := by
      by_cases e : q = 2
      · rw [e, f2]
      have := Nat.odd_iff.mp (pq.odd_of_ne_two e)
      obtain ⟨r, er⟩ : 2 ∣ q+1 := by omega
      rw [step q pq e ne, er, map_mul, f2]
      exact dvd_mul_right _ _
    have fu : 2 ∣ F u := by
      obtain ⟨z, hz⟩ := qd
      rw [hz, map_mul]
      exact dvd_mul_of_dvd_left even _
    omega
  have ff : F u = u := by
    conv => lhs; rw [up, map_pow, f11]
    exact up.symm
  rw [ff] at fp
  have val : (F p).factorization 11 = u.primeFactorsList.length := by
    rw [fp, Nat.factorization_mul (by decide) un, Finsupp.add_apply,
        show (2:ℕ).factorization 11 = 0 by
          rw [Nat.prime_two.factorization]; simp, zero_add]
    conv => lhs; rw [up, Nat.factorization_pow_self (by decide)]
  dsimp only
  rw [val, ← up]
  refine ⟨hu, by omega, ?_⟩
  set w := u.primeFactorsList.length
  by_cases big : 6 ≤ w
  · right
    rw [up]
    exact (Nat.pow_le_pow_right (by decide : 0 < 11) big : 11^6 ≤ 11^w)
  rw [up] at hu ⊢
  have hp : p = 2 * 11^w - 1 := by omega
  rw [hp] at pp
  interval_cases w <;> first | decide | norm_num at pp

end StrictFrontier

namespace StrictFrontier

theorem lower_aux (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (step : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1))
    {n : ℕ} (hn : 0 < n) :
    let h := 11^((F n).factorization 11)
    h ≤ n ∧ (2 ∣ F n → 11*h ≤ 6*n) := by
  have mul : ∀ a b : ℕ, 0 < a → 0 < b →
      11^((F (a*b)).factorization 11) =
        11^((F a).factorization 11) * 11^((F b).factorization 11) := by
    intro a b ha hb
    have x := ha.trans_le (Descendant.ge F f2 f11 step ha)
    have y := hb.trans_le (Descendant.ge F f2 f11 step hb)
    rw [map_mul, Nat.factorization_mul x.ne' y.ne', Finsupp.add_apply, pow_add]
  dsimp only
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · simp [one]
    by_cases pn : n.Prime
    · by_cases t : n = 2
      · rw [t, f2, Nat.prime_two.factorization]
        norm_num
      by_cases e : n = 11
      · rw [e, f11, (show Nat.Prime 11 by decide).factorization_self]
        decide
      have odd := Nat.odd_iff.mp (pn.odd_of_ne_two t)
      obtain ⟨m, hm⟩ : 2 ∣ n+1 := by omega
      have pm : 0 < m := by omega
      have eq : 11^((F n).factorization 11) = 11^((F m).factorization 11) := by
        rw [step n pn t e, hm, mul 2 m (by decide) pm, f2, Nat.prime_two.factorization]
        norm_num
      rw [eq]
      have lim := (ih m (by omega) pm).1
      have split : 11^((F m).factorization 11) = 1 ∨ 11 ≤ 11^((F m).factorization 11) := by
        cases (F m).factorization 11 with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr (Nat.le_self_pow (by omega) _)
      omega
    obtain ⟨a,b,la,lb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp pn
    have pa := Nat.pos_of_mul_pos_right hn
    have pb := Nat.pos_of_mul_pos_left hn
    obtain ⟨ca,ta⟩ := ih a la pa
    obtain ⟨cb,tb⟩ := ih b lb pb
    rw [mul a b pa pb, map_mul]
    refine ⟨Nat.mul_le_mul ca cb, fun he => ?_⟩
    rcases Nat.prime_two.dvd_mul.mp he with ha|hb
    · rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (ta ha) cb
    · rw [mul_left_comm 11, mul_left_comm 6]
      exact Nat.mul_le_mul ca (tb hb)

theorem lower (F : ℕ →* ℕ) (f2 : F 2 = 2) (f11 : F 11 = 11)
    (step : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → F p = F (p+1))
    {p : ℕ} (pp : p.Prime) (n2 : p ≠ 2) (n11 : p ≠ 11) :
    let h := 11^((F p).factorization 11)
    3*h ≤ 2*p ∧ (4 ∣ F p → 3*h ≤ p) := by
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two n2)
  obtain ⟨u, hu⟩ : 2 ∣ p+1 := by omega
  have hu0 : 0 < u := by omega
  have fu := hu0.trans_le (Descendant.ge F f2 f11 step hu0)
  have fp : F p = 2*F u := by rw [step p pp n2 n11, hu, map_mul, f2]
  have ev : 2 ∣ F p := by rw [fp]; exact dvd_mul_right _ _
  have bound := (lower_aux F f2 f11 step pp.pos).2 ev
  refine ⟨by omega, ?_⟩
  intro four
  have even : 2 ∣ F u := by omega
  have b := (lower_aux F f2 f11 step hu0).2 even
  rw [fp, Nat.factorization_mul (by decide) fu.ne', Finsupp.add_apply,
    show (2:ℕ).factorization 11 = 0 by rw [Nat.prime_two.factorization]; simp, zero_add]
  have m : 0 < 11^((F u).factorization 11) := by positivity
  omega

end StrictFrontier

namespace StrictFrontier
open Finset Frontier

def enoughSize (F:ℕ→*ℕ) (n:ℕ) (S:Finset ℕ) : Prop :=
  P S * H F S ≤ Q S * n

theorem joined {F:ℕ→*ℕ} {A B:Finset ℕ} {a b:ℕ} (dis:Disjoint A B)
    (left:enoughSize F a A) (right:enoughSize F b B) : enoughSize F (a*b) (A∪B) := by
  have eq : H F (A∪B)=H F A*H F B := prod_union dis
  rw [enoughSize,eq,(factors dis).1,(factors dis).2]
  unfold enoughSize at left right
  nlinarith only [Nat.mul_le_mul left right]

private theorem replaceAt {F:ℕ→*ℕ} {n t:ℕ} {S:Finset ℕ} (ne:S.Nonempty)
    (div:11^t∣n+1) (bound:raw F n S 1) : value F n t S := by
  refine ⟨(-1:ℤ),?_,by simp,fun _ => Or.inl (by simpa using bound),fun no => (no ne).elim⟩
  have h : (11:ℤ)^t∣(n:ℤ)+1 := by exact_mod_cast div
  rw [show -1-(n:ℤ) = -((n:ℤ)+1) by ring]
  exact dvd_neg.mpr h

private theorem earlier {F:ℕ→*ℕ} {n t u:ℕ} {S:Finset ℕ}
    (ne:S.Nonempty) (up:0<u) (eq:n+1=2*11^(weight n)*u)
    (fee:enoughSize F u S) (tp:0<t) (hit:t≤weight n) : value F n t S := by
  have dv := (pow_dvd_pow 11 hit).trans (Nat.ordProj_dvd (n+1) 11)
  apply replaceAt ne dv
  have high := Nat.mul_le_mul_right u (Nat.le_self_pow
    (show weight n≠0 by omega) 11)
  have bound : 3*u ≤ n := by nlinarith only [up,high,eq]
  have hp : 1 ≤ H F S := by
    suffices 0<H F S from this
    unfold H; positivity
  unfold raw
  unfold enoughSize at fee
  nlinarith only [fee,Nat.mul_le_mul_left (P S) hp,
    Nat.mul_le_mul_left (Q S) bound]

theorem assemble (F:ℕ→*ℕ) (f2:F 2=2) (f11:F 11=11)
    (step:∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1))
    {n t:ℕ} {S:Finset ℕ} (pos:0<n) (sep:separate S)
    (av:∀ z∈S,available n t z) : enoughSize F n S ∧ (0<t → value F n t S) := by
  classical
  induction n using Nat.strong_induction_on generalizing t S with
  | h n ih =>
    by_cases ne:S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨by simpa [enoughSize,H,P,Q,unfunded] using (show 1≤n from pos),fun _ => blank F _ pos⟩
    have big : 2≤n := by
      obtain ⟨z,zm⟩ := ne
      obtain ⟨_,q,oq,dv,_⟩ := av z zm
      exact oq.1.two_le.trans (Nat.le_of_dvd pos dv)
    by_cases pn:n.Prime
    · by_cases here:n∈S
      · obtain ⟨eq,dv⟩ := cut pn sep av here
        obtain ⟨pr,n2,n11⟩ := (av n here).1
        obtain ⟨size,den⟩ := lower F f2 f11 step pr n2 n11
        rw [eq]
        refine ⟨?_,?_⟩
        · have odd := Nat.odd_iff.mp (pr.odd_of_ne_two n2)
          obtain ⟨u,hu⟩ : 2∣n+1 := by omega
          have ev : 2∣F n := by rw [step n pr n2 n11,hu,map_mul,f2];exact dvd_mul_right _ _
          have bnd := (lower_aux F f2 f11 step pr.pos).2 ev
          rw [enoughSize,H,prod_singleton]
          by_cases hit:11∣n+1
          · rw [(paidOne hit).1,(paidOne hit).2];omega
          have hu' : unfunded {n}=1 := by
            unfold unfunded
            rw [filter_eq_self.mpr (by
              intro z hz
              rw [mem_singleton.mp hz]
              exact hit),card_singleton]
          rw [P,Q,hu',card_singleton,pow_one,pow_one,pow_one,pow_one]
          omega
        intro tp
        have hit : 11∣n+1 := (dvd_pow_self _ tp.ne').trans dv
        by_cases four : 4∣F n
        · apply replaceAt (singleton_nonempty _) dv
          rw [raw,H,prod_singleton,(paidOne hit).1,(paidOne hit).2]
          have more := den four
          have nn := Nat.le_of_dvd (Nat.succ_pos _) hit
          omega
        apply stop F dv
        simpa only [leaf,H,prod_singleton] using StrictFrontier.pure F f2 f11 step pr n2 n11 hit four
      obtain ⟨on,u,up,lt,eq,sub⟩ := children pn ne av here
      obtain ⟨size,smaller⟩ := ih u lt up sep sub
      refine ⟨le_trans size (Nat.mul_le_mul_left _ lt.le),?_⟩
      intro tp
      by_cases first : t≤weight n
      · exact earlier ne up eq size tp first
      exact expand F ne on eq (smaller (by omega))
    obtain ⟨a,b,al,bl,eq⟩ := (Nat.not_prime_iff_exists_mul_eq big).mp pn
    have ap := Nat.pos_of_mul_pos_right (show 0<a*b by omega)
    have bp := Nat.pos_of_mul_pos_left (show 0<a*b by omega)
    let A:=S.filter (fun z=>available a t z)
    let B:=S \ A
    have sa : A⊆S := filter_subset _ _
    have sb : B⊆S := sdiff_subset
    have ua : A∪B=S := union_sdiff_of_subset sa
    have ia : enoughSize F a A ∧ (0<t → value F a t A) :=
      ih a al ap (fun x hx y hy => sep x (sa hx) y (sa hy))
        (fun z zm => (mem_filter.mp zm).2)
    have ib : enoughSize F b B ∧ (0<t → value F b t B) := by
      apply ih b bl bp (fun x hx y hy => sep x (sb hx) y (sb hy))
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
    exact ⟨joined disjoint_sdiff_self_right ia.1 ib.1, fun tp =>
      combine F disjoint_sdiff_self_right a2 b2 (by rw [ua];exact ne) (ia.2 tp) (ib.2 tp)⟩

theorem final {F:ℕ →* ℕ} {X b t:ℕ} {S:Finset ℕ}
    (eq:11^b+1=2*X) (small:t≤b) (v:value F X t S) (ne:S.Nonempty) :
    P S*11^(t+∑ z∈S,(F z).factorization 11)<Q S*11^b := by
  obtain ⟨x,dx,_,pay,_⟩ := v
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
  have growth : Q S<P S := by
    unfold Q P
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by decide : (1024:ℕ)<1025) (card_pos.mpr ne).ne') (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  have matchH : H F S=11^(∑ z∈S,(F z).factorization 11) := by rw [H,prod_pow_eq_pow_sum]
  rw [pow_add,←matchH]
  have val := Nat.mul_le_mul_left (P S*H F S) (lb.trans ub)
  nlinarith only [growth,val,fee,congrArg (Q S*·) eq]

end StrictFrontier

namespace StrictFrontier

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

theorem saving {s u T e:ℕ} (h:1025^s*73^u*11^T < 1024^s*40^u*11^e) :
    T<e ∧ ∀ k l:ℕ,4096*k ≤ s → 4*l ≤ u → T+k+l<e := by
  have all (k l:ℕ) (hk:4096*k ≤ s) (hl:4*l ≤ u): T+k+l<e := by
    have fee : 11^k*1024^s ≤ 1025^s := by
      have p : 11^k ≤ 2^(4*k) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) k
      exact (Nat.mul_le_mul_right _ p).trans (ratioBlocks (a:=1024) (n:=4*k) (by decide) (by omega))
    have add : 11^l*40^u ≤ 73^u := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [pow_add,pow_add,pow_mul,pow_mul,←mul_assoc,←mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    by_contra! bad
    apply h.not_ge
    calc
      _ ≤ 1024^s*40^u*11^(T+k+l) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bad)
      _ = (11^k*1024^s)*(11^l*40^u)*11^T := by rw [pow_add,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul fee add)
  exact ⟨by simpa using all 0 0 (by simp) (by simp),all⟩

end StrictFrontier

open Finset Frontier StrictFrontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro e ep F f2 f11 step R O W L S t small selected sep Z ne u
  suffices strict : 1025^S.card*73^u*11^(t+Z)<1024^S.card*40^u*11^e from ⟨strict,saving strict⟩
  have odd := Nat.odd_iff.mp (show Odd ((11:ℕ)^e) from (by decide : Odd (11:ℕ)).pow)
  obtain ⟨X,eq⟩ : 2∣11^e+1 := by omega
  have xp := Nat.pos_of_mul_pos_left (show 0<2*X by rw [←eq];exact Nat.succ_pos _)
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
  obtain ⟨size,witness⟩ := assemble F f2 f11 step xp (show separate S from sep) av
  by_cases tp : 0<t
  · exact StrictFrontier.final eq small (witness tp) ne
  rw [show t=0 by omega,zero_add]
  unfold enoughSize H P Q at size
  rw [prod_pow_eq_pow_sum] at size
  have large := Nat.le_self_pow ep.ne' 11
  exact lt_of_le_of_lt size (Nat.mul_lt_mul_of_pos_left (by omega : X<11^e) (by positivity))
