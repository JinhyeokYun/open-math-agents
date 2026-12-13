import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun

namespace ComparableFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def ordinary (p : ℕ) := p.Prime ∧ p ≠ 2 ∧ p ≠ 11

def bulk (n : ℕ) := (n.primeFactors.erase 2).erase 11

theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) :
    let a := padicValNat 2 n
    let b := n.factorization 11
    (2^a+1)*(11^b+1)*(∏ p∈bulk n,(p+1)) = 2*n ∧
    2^(a+1)*11^b*(∏ p∈bulk n,p) = 2*n := by
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have d2 := two_dvd_of_isUnitaryPerfect hn
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩
  have m11 := mem_erase.mpr ⟨(by decide : (11:ℕ)≠2),
    Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,d11,hn.2.ne'⟩⟩
  have u := prod_eq_two_mul hn
  have v := prod_primeFactors_pow_self hn.2.ne'
  rw [← mul_prod_erase _ _ m2,← mul_prod_erase _ _ m11,
      Nat.factorization_def n Nat.prime_two] at u v
  have one (q) (hq:q∈bulk n) : n.factorization q = 1 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hq
    exact simple q (mem_of_mem_erase h) (ne_of_mem_erase h) ne
  have oneU : (∏ q∈bulk n,(1+q^n.factorization q)) = ∏ q∈bulk n,(q+1) :=
    prod_congr rfl (fun q h => by rw [one q h,pow_one,add_comm])
  have oneV : (∏ q∈bulk n,q^n.factorization q) = ∏ q∈bulk n,q :=
    prod_congr rfl (fun q h => by rw [one q h,pow_one])
  unfold bulk at oneU oneV
  rw [oneU] at u
  rw [oneV] at v
  dsimp only
  unfold bulk
  constructor
  · rw [←u];ring
  · rw [pow_succ]
    exact (by nlinarith only [v])

end ComparableFrontier

/- The two forced seeds and the obstruction at exponent 14 modulo 16. -/

namespace ComparableFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_prime_mod3 five_dvd_two_pow_add_one)

theorem obstruction {a : ℕ} (h : a%16=14) :
    ∃ p, ordinary p ∧ p≠5 ∧ p∣2^a+1 ∧ 3∣p+1 := by
  let k:=a/16
  let x:=2^(4*k+3)
  have hx : x%15=8 := by
    unfold x
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  let u:=2*x^2+1-2*x
  have hle : 2*x≤2*x^2+1 := by nlinarith [Nat.le_self_pow (by decide : 2≠0) x]
  have eq : u + 2*x=2*x^2+1 := Nat.sub_add_cancel hle
  have eu : u%15=8 := by
    have sq : x^2%15=4 := by rw [Nat.pow_mod,hx]
    omega
  have du : u ∣ 2^a+1 := by
    refine ⟨2*x^2+1+2*x,?_⟩
    rw [show a=(4*k+3)*4+2 by unfold k;omega, pow_add,pow_mul]
    change x^4*2^2+1=u*_
    have t:=congrArg (fun v => v*(2*x^2+1+2*x)) eq
    nlinarith only [t]
  obtain ⟨p,pp,d,m⟩ := exists_prime_mod3 u (by omega)
  have da := d.trans du
  refine ⟨p,⟨pp,?_,?_⟩,?_,da,by omega⟩
  · rintro rfl
    have ev := dvd_mul_of_dvd_left (dvd_refl 2) (2^(a-1))
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤a)] at ev
    omega
  · rintro rfl
    rw [show a=a/2*2 by omega,pow_mul,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod] at da
    have hx':=Nat.mod_lt (2^(a/2)) (by decide : 0<11)
    generalize 2^(a/2)%11=y at da hx'
    interval_cases y <;> norm_num at da
  · rintro rfl
    omega

theorem small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (ha : padicValNat 2 n % 4 = 2) (hb : n.factorization 11 % 4 = 2) :
    10 ≤ padicValNat 2 n ∧ padicValNat 2 n % 16 ≠ 14 := by
  let a:=padicValNat 2 n
  let b:=n.factorization 11
  change a%4=2 at ha
  change b%4=2 at hb
  have u := (supply hn hu).1
  change (2^a+1)*(11^b+1)*(∏ p ∈ bulk n, (p+1)) = 2*n at u
  have d2 : 2^a+1∣2*n := u ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have d11 : 11^b+1∣2*n := u ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ds (s : Finset ℕ) (hs : s⊆bulk n) : (∏ p∈s, (p+1))∣2*n := by
    rw [←u]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset _ _ _ hs) _
  have mem (p) (op:ordinary p) (dp:p∣2*n) : p∈bulk n := by
    have dn := (op.1.dvd_mul.mp dp).resolve_left
      (fun z=>op.2.1 ((Nat.prime_dvd_prime_iff_eq op.1 Nat.prime_two).mp z))
    exact mem_erase.mpr ⟨op.2.2,mem_erase.mpr ⟨op.2.1,Nat.mem_primeFactors.mpr ⟨op.1,dn,hn.2.ne'⟩⟩⟩
  have m5 := mem 5 (by unfold ordinary;decide) ((five_dvd_two_pow_add_one ha).trans d2)
  constructor
  · have d : 61∣11^b+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,show b=4*(b/4)+2 by omega,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
      norm_num
    have m61:=mem 61 (by unfold ordinary;decide) (d.trans d11)
    have dx := ds {5,61} (by simp [insert_subset_iff,m5,m61])
    have m3 := mem 3 (by unfold ordinary;decide) (dvd_trans (by decide) dx)
    have m31 := mem 31 (by unfold ordinary;decide) (dvd_trans (by decide) dx)
    have dp:=ds {3,5,31,61} (by simp [insert_subset_iff,m3,m5,m31,m61])
    have d9 : 2^9∣2*n := dvd_trans (by decide) dp
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle := (padicValNat_dvd_iff_le (mul_ne_zero (by decide) hn.2.ne')).mp d9
    rw [padicValNat.mul (by norm_num) hn.2.ne', padicValNat_self] at hle
    unfold a at ha
    omega
  · intro h
    obtain ⟨p,op,ne,dd,t⟩ := obstruction h
    have mp := mem p op (dd.trans d2)
    have dx:=ds {p,5} (by simp [insert_subset_iff,mp,m5])
    rw [prod_pair ne] at dx
    have d9 : 3^2∣2*n := (pow_two 3).symm ▸ dvd_trans (Nat.mul_dvd_mul t (by decide : 3∣5+1)) dx
    have dn : 3^2∣n := (by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left d9
    exact (by decide : (3:ℕ)≠11) ((hu 3).mp ⟨by decide,by decide,dn⟩)

end ComparableFrontier

/- Comparing the two physical products. -/
namespace ComparableFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
private theorem close {n A B : ℕ} (P:Finset ℕ)
    (all:∀ x:ℕ,ordinary x → x∣n → x∈P)
    (pp:∀ x∈P,0<x)
    (supply:A*(∏ p∈P,(p+1))=2*n)
    (total:B*(∏ p∈P,p)=2*n)
    (S:Finset ℕ) (tested:∀ q∈S, ordinary q ∧ q∣A*(∏ p∈S,(p+1))) :
    A*(∏ p∈S,(p+1)) ∣ 2*n ∧ A*(∏ p∈S,(p+1)) ≤ B*(∏ p∈S,p) := by
  have sub : S⊆P := by
    by_contra h
    obtain ⟨q,hq,mx⟩ := exists_max_image (S \ P) id (sdiff_nonempty.mpr h)
    obtain ⟨sq,miss⟩ := mem_sdiff.mp hq
    obtain ⟨oq,d⟩ := tested q sq
    suffices q∣A*(∏ p∈P,(p+1)) by
      rw [supply] at this
      exact miss (all q oq ((oq.1.dvd_mul.mp this).resolve_left
        (fun bad => oq.2.1 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_two).mp bad))))
    rcases oq.1.dvd_mul.mp d with da|db
    · exact dvd_mul_of_dvd_left da _
    obtain ⟨p,sp,hp⟩ := (Prime.dvd_finsetProd_iff oq.1.prime _).mp db
    have pm : p∈P := by
      by_contra no
      have low : p≤q := mx p (mem_sdiff.mpr ⟨sp,no⟩)
      have o := (tested p sp).1
      have high := two_mul_le oq.1 oq.2.1 o.1 o.2.1 hp
      have big := oq.1.two_le
      omega
    exact dvd_mul_of_dvd_right (hp.trans (dvd_prod_of_mem (fun p => p+1) pm)) _
  constructor
  · rw [←supply]
    exact mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ sub)
  · have extra : (∏ p∈P \ S,p) ≤ ∏ p∈P \ S,(p+1) :=
      prod_le_prod' (fun p _ => Nat.le_succ p)
    have pos : 0<∏ p∈P \ S,p :=
      prod_pos (fun p hp => pp p (mem_sdiff.mp hp).1)
    apply le_of_mul_le_mul_right _ pos
    calc
      _ ≤ A*(∏ p∈S,(p+1))*(∏ p∈P \ S,(p+1)) := Nat.mul_le_mul_left _ extra
      _ = 2*n := by rw [mul_assoc,←prod_union disjoint_sdiff_self_right,union_sdiff_of_subset sub,supply]
      _ = _ := by rw [mul_assoc B,←prod_union disjoint_sdiff_self_right,union_sdiff_of_subset sub,total]

set_option maxHeartbeats 800000 in
theorem comp {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Erdos1052.IsUnitaryPerfect m)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (hv : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p=11)
    (be : m.factorization 11 = n.factorization 11)
    (ha : padicValNat 2 n % 4 = 2) (hc : padicValNat 2 m % 4 = 2)
    (adv : padicValNat 2 n ∣ padicValNat 2 m) (lt : padicValNat 2 n < padicValNat 2 m) :
    let a:=padicValNat 2 n
    let c:=padicValNat 2 m
    let S:=m.primeFactors \ n.primeFactors
    3*a≤c ∧ (∀ p∈S,p.Prime ∧ p≠2 ∧ p≠11) ∧
    (∏ p∈S,(p+1)) ∣ 2^c*(∏ p∈S,p) ∧
    (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p) := by
  intro a c S
  obtain ⟨ua,va⟩ := supply hn hu
  obtain ⟨uc,vc⟩ := supply hm hv
  rw [be] at uc vc
  have co (q:ℕ) (h:q∈bulk m) : ordinary q := by
    obtain ⟨n11,hq⟩ := mem_erase.mp h
    obtain ⟨n2,hqq⟩ := mem_erase.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hqq,n2,n11⟩
  have tr (p:ℕ) (h:p∈S) : p.Prime ∧ p≠2 ∧ p≠11 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    refine ⟨Nat.prime_of_mem_primeFactors h1,?_,?_⟩
    · rintro rfl
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩)
    · rintro rfl
      have h11 := (hu 11).mpr rfl
      exact h2 (Nat.mem_primeFactors.mpr ⟨h11.1,(dvd_pow_self 11 (by decide : 2 ≠ 0)).trans h11.2.2,hn.2.ne'⟩)
  obtain ⟨k,eq⟩ := adv
  change c=a*k at eq
  change a%4=2 at ha
  change c%4=2 at hc
  change a<c at lt
  have ko : Odd k := by
    apply Nat.odd_iff.mpr
    rw [eq,Nat.mul_mod,ha] at hc
    omega
  have gap : 3*a≤c := by
    have lb : 2≤k := by
      by_contra! h
      have eqk : k=0 ∨ k=1 := by omega
      rcases eqk with rfl|rfl <;> simp at eq <;> omega
    have lb' : 3≤k := by have := Nat.odd_iff.mp ko; omega
    rw [eq,mul_comm a]
    exact Nat.mul_le_mul_right _ lb'
  have dvd : 2^a+1∣2^c+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^a) 1
  have all (q:ℕ) (oq:ordinary q) (div:q∣m) : q∈bulk m :=
    mem_erase.mpr ⟨oq.2.2,mem_erase.mpr ⟨oq.2.1,Nat.mem_primeFactors.mpr ⟨oq.1,div,hm.2.ne'⟩⟩⟩
  have inc : 2*n ∣ (2^c+1)*(11^n.factorization 11+1)*(∏ p∈bulk n,(p+1)) := by
    rw [←ua]
    exact mul_dvd_mul (mul_dvd_mul dvd (dvd_refl _)) (dvd_refl _)
  have tst (q:ℕ) (h:q∈bulk n) : ordinary q ∧
      q∣(2^c+1)*(11^n.factorization 11+1)*(∏ p∈bulk n,(p+1)) := by
    obtain ⟨n11,hq⟩ := mem_erase.mp h
    obtain ⟨n2,hqq⟩ := mem_erase.mp hq
    exact ⟨⟨Nat.prime_of_mem_primeFactors hqq,n2,n11⟩,
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqq) 2).trans inc⟩
  have div := (close (bulk m) all (fun q h=> (co q h).1.pos) uc vc (bulk n) tst).1
  have nm : n∣m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (inc.trans div)
  have union : bulk n ∪ S = bulk m := by
    ext p
    constructor
    · intro hp
      rcases mem_union.mp hp with h|h
      · obtain ⟨n11,hq⟩ := mem_erase.mp h
        obtain ⟨n2,hqq⟩ := mem_erase.mp hq
        exact all p ⟨Nat.prime_of_mem_primeFactors hqq,n2,n11⟩
          ((Nat.dvd_of_mem_primeFactors hqq).trans nm)
      · exact all p (tr p h) (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
    · intro hp
      have oq := co p hp
      by_cases h:p∈n.primeFactors
      · exact mem_union_left _ (mem_erase.mpr ⟨oq.2.2,mem_erase.mpr ⟨oq.2.1,h⟩⟩)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_of_mem_erase (mem_of_mem_erase hp),h⟩)
  have disj : Disjoint (bulk n) S := disjoint_left.mpr fun _ x y =>
    (mem_sdiff.mp y).2 (mem_of_mem_erase (mem_of_mem_erase x))
  rw [←union,prod_union disj] at uc vc
  refine ⟨gap,tr,?_⟩
  let F := ∏ p∈S,(p+1)
  let G := ∏ p∈S,p
  have bal : (2^c+1)*2^a*F=(2^a+1)*2^c*G := by
    apply Nat.mul_left_cancel (by have := hn.2; omega : 0<2*n)
    calc
      _ = (2*m)*(2^a+1)*2^a := by
        rw [←ua,←uc]
        unfold a c F
        ring
      _ = _ := by
        rw [←vc,←va,pow_succ 2 (padicValNat 2 n),pow_succ 2 (padicValNat 2 m)]
        unfold a c G
        ring
  refine ⟨?_,bal⟩
  obtain ⟨w,hw⟩:=dvd
  rw [hw] at bal
  have rem : w*2^a*F=2^c*G := Nat.mul_left_cancel (by positivity : 0<2^a+1) (by
    rw [←mul_assoc,←mul_assoc,bal,mul_assoc])
  change F∣2^c*G
  rw [←rem]
  exact dvd_mul_left F _
end ComparableFrontier

/- Precise forest on the new vertices. -/
namespace ComparableFrontier
open Finset

set_option maxHeartbeats 600000 in
theorem forest {a c : ℕ} {S : Finset ℕ} (ha:10≤a) (lt:a<c)
    (ps : ∀ p∈S,p.Prime ∧ p≠2 ∧ p≠11)
    (dvd : (∏ p∈S,(p+1)) ∣ 2^c*(∏ p∈S,p))
    (bal : (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p)) :
    S.Nonempty ∧
    (∀ p∈S,p.Prime ∧ 2^a<p ∧ p%3=1 ∧
      (∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈S) ∧
      ((∀ q∈S,¬q∣p+1)→∃ v:ℕ,v.Prime∧a<v∧p+1=2^v)) ∧
    (∀ q∈S,¬q^2∣∏ p∈S,(p+1)) ∧
    (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p) := by
  have strict : 2^a*(∏ p∈S,(p+1)) < (2^a+1)*(∏ p∈S,p) := by
    apply lt_of_mul_lt_mul_left (a := 2^c)
    case a0 => exact Nat.zero_le _
    have pos : 0<∏ p∈S,(p+1) := prod_pos (fun p _ => by omega)
    calc
      _ < (2^c+1)*2^a*(∏ p∈S,(p+1)) := by
        rw [mul_assoc (2^c+1)]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ = _ := by rw [bal]; ring
  have big (p) (h:p∈S) : 2^a<p := by
    have low : (∏ q∈S.erase p,q) ≤ ∏ q∈S.erase p,(q+1) :=
      prod_le_prod' fun q _ => Nat.le_succ q
    have weak := strict
    rw [←mul_prod_erase _ (fun z => z+1) h,←mul_prod_erase _ (fun z => z) h] at weak
    have better := lt_of_le_of_lt (Nat.mul_le_mul_left (2^a)
      (Nat.mul_le_mul_left (p+1) low)) weak
    by_contra! bad
    apply better.not_ge
    rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have all (p) (h:p∈S) (q:ℕ) (pr:q.Prime) (n2:q≠2) (d:q∣p+1) : q∈S := by
    have u := d.trans ((dvd_prod_of_mem (fun p=>p+1) h).trans dvd)
    rcases pr.dvd_mul.mp u with t|t
    · exact (n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        (pr.dvd_of_dvd_pow t))).elim
    obtain ⟨r,m,di⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp t
    exact ((Nat.prime_dvd_prime_iff_eq pr (ps r m).1).mp di).symm ▸ m
  have tiny : 3≤2^a :=
    le_trans (by decide:3≤2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_,?_,?_,bal⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty,prod_empty,mul_one,mul_one] at bal
    have := Nat.pow_lt_pow_right (by decide : 1<2) lt
    nlinarith
  · intro p hp
    have pr := (ps p hp).1
    have large := big p hp
    refine ⟨pr,large,?_,all p hp,?_⟩
    · by_contra bad
      rcases (show p%3=0∨(p+1)%3=0 by omega) with h|h
      · have := (Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) pr).mp
          (Nat.dvd_of_mod_eq_zero h)
        omega
      have := big 3 (all p hp 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h))
      omega
    · intro leaf
      have cp : Nat.Coprime (p+1) (∏ q∈S,q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          ((ps q hq).1.coprime_iff_not_dvd.mpr (leaf q hq)).symm
      have d := cp.dvd_of_dvd_mul_right ((dvd_prod_of_mem (fun p=>p+1) hp).trans dvd)
      obtain ⟨v,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      refine ⟨v,Nat.Prime.of_mersenne ?_,?_,e⟩
      · change Nat.Prime (2^v-1)
        rw [←e,Nat.add_sub_cancel]
        exact pr
      · by_contra! bad
        have := Nat.pow_le_pow_right (by decide:0<2) bad
        omega
  · intro q hq twice
    have pr := (ps q hq).1
    have cp := (Nat.coprime_primes pr Nat.prime_two).mpr (ps q hq).2.1
    have div := ((cp.pow_left 2).pow_right c).dvd_of_dvd_mul_left (twice.trans dvd)
    rw [pow_two,←mul_prod_erase _ (fun z => z) hq] at div
    have d := Nat.dvd_of_mul_dvd_mul_left pr.pos div
    obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp d
    exact (ne_of_mem_erase hp) ((Nat.prime_dvd_prime_iff_eq pr
      (ps p (mem_of_mem_erase hp)).1).mp dv).symm

end ComparableFrontier


namespace ComparableFrontier
open Finset Erdos1052

theorem physical :
  ∀ n m:ℕ, IsUnitaryPerfect n → IsUnitaryPerfect m →
  (∀ p:ℕ,p.Prime∧p≠2∧p^2∣n↔p=11) →
  (∀ p:ℕ,p.Prime∧p≠2∧p^2∣m↔p=11) →
  let a:=padicValNat 2 n
  let c:=padicValNat 2 m
  let b:=n.factorization 11
  m.factorization 11=b → b%4=2 → a%4=2 → c%4=2 → a∣c → a<c →
  let S:=m.primeFactors \ n.primeFactors
  10≤a ∧ a%16≠14 ∧ 3*a≤c ∧ S.Nonempty ∧
  (∀ p∈S,p.Prime ∧ 2^a<p ∧ p%3=1 ∧
    (∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈S) ∧
    ((∀ q∈S,¬q∣p+1)→∃ v:ℕ,v.Prime∧a<v∧p+1=2^v)) ∧
  (∀ q∈S,¬q^2∣∏ p∈S,(p+1)) ∧
  (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p) := by
  intro n m hn hm hu hv a c b eq hb ha hc adv lt S
  obtain ⟨lo,res⟩ := small hn hu ha hb
  obtain ⟨gap,states,dvd,bal⟩ := comp hn hm hu hv eq ha hc adv lt
  exact ⟨lo,res,gap,forest lo lt states dvd bal⟩

end ComparableFrontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := ComparableFrontier.physical
