import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Four simultaneous CRT rotations force a split in the ordinary
descendants. For g=257s with s>1 and ord_s(16) odd, six periods
suffice. This test allows nonminimal periods, arbitrary prime
factors in s and unrestricted word length. It is available
with B=3 in H2 alongside all earlier tests.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Classical

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    let P := (n.primeFactors.erase 2).erase 257
    let Z := Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1)
    ∀ z ∈ P, ∀ g W a t D : ℕ, 257 < g → 257 ∣ g → W ≠ 0 → g ∣ 2^W-1 →
      g.Coprime a → a < g → Odd a → (∃ j : ℕ, Odd j ∧ g/257 ∣ 16^j-1) →
      W ∣ D → W*6 ≤ D → g*z = a + 2^D*t → 257*2^D < z →
      ∃ y ∈ P, ∃ x : ℕ, Z z y ∧ Odd x ∧ (∃ v : ℕ, y+1=2^v*x) ∧
        257 < x ∧ z ≤ 2^D*x ∧ ¬x.Prime

def H2 : Prop :=
 ∀E:ℕ,∃U:ℕ,∀n:ℕ,Erdos1052.IsUnitaryPerfect n→
 (∀p,p.Prime∧p≠2∧p^2∣n↔p=257)→
 let f:=Nat.factorization
 let e:=f n 257
 let a:=padicValNat 2 n
 a%16=8→Even e→e≤E→
 let P:=(n.primeFactors.erase 2).erase 257
 let Z:=Relation.ReflTransGen (fun x y=>x∈P∧y∈P∧y∣x+1)
 let I:=fun y:ℕ=>P.filter fun x=>x∣y+1
 let v:=fun y:ℕ=>f (y+1) 2
 let b:=fun y:ℕ=>f (y+1) 257
 let u:=fun y:ℕ=>f (y-1) 2
 (∀d,d∣a/8→
 let S:=P.filter fun q=>∃r∈P,r∣2^(8*d)+1∧Z r q
 let B:=S.filter fun y=>¬(v y=1∧b y=0∧(I y).card=1)
 let H:=B.filter fun y=>2≤v y
 let T:=(P.filter fun q=>q∣2^(8*d)+1)∪B.biUnion I
 let K:=∑y∈B,b y
 let C:=10+4*B.card+9*K
 (1<d→let J:=1+∑q∈S,b q
 9≤J∧J≤e∧J<d∧∀j,2^j≤257^J→257^J<2^(j+1)→
 let R:=(257:ℚ)^J/2^j
 ¬((257/256≤R∧R≤(257/256)^2)∨((257/256)^3≤R∧R≤(257/256)^8)))∧(K+1≤e∧B.card≤2*(H.card+K)∧(∀N≤8*d,N≤C+(∑x∈T,if u x<N then u x else 0)+
 ∑y∈H,if v y<N then v y else 0)∧8*d≤C*2^(B.card+H.card))∧
 (∀U h:ℕ→ℕ,(∀y∈S,U y=v y∨b y=0∧(I y).card=1∧v y<U y∧∀x∈I y,U y=v y+U x)→
 let C:=S.filter fun x=>¬∃y∈S,x∈I y∧v y<U y
 (∀y∈C,∃a d:ℤ,¬257∣d∧a.natAbs≤2^h y∧d.natAbs≤2^h y∧a≡y*d [ZMOD 2^U y])→8*d≤(C.card+9*e+∑y∈C,h y)*2^C.card)∧
 ∀L:ℕ→List ℕ,∀i:Bool,let A:=fun y=>b y=0∧(I y).card=1∧(if i then 0∉v y::L y∧(¬257∣v y+(L y).sum∨(L y).length<256) else ¬16∣v y+(L y).sum)
 let M:=∑y∈S,if A y then
 if ∃x∈I y,A x∧v x::L x=L y++[v y] then 0 else if i then 133+2*(L y).length else 3+3*(L y).length
 else 1
 8*d≤(M+9*e)*2^M)→
 ∀l:ℕ,l.Prime→l∣a/8→
 let Q:=fun z i=>∃y∈P,∃x,Z z y∧Odd x∧(∃v,y+1=2^v*x)∧257<x∧z≤2^i*x∧¬x.Prime
 (∀q∈P,∀r∈P,q≠r→
 ∀c,257*q*r*c=256^l+1→c%2^51=1→∃z∈({q,r}:Finset ℕ),Q z 51)→
 (∀z∈P,∀B g W a t:ℕ,257∣g→ g≠0→ W≠0→ g∣2^W-1→ g.Coprime a→Odd a→a< g→
 let D:=W*max 1 (2*B)
 (257∣W∧(∀p∈g.primeFactors,¬257∣p-1)∨3≤B∧257< g∧(∃h:ℕ,Odd h∧g/257∣16^h-1)∨0<B∧((∀i:ℕ,i≠0→ g∣2^i-1→ W≤ i)∧(∀p∈g.primeFactors,p≤B)∧(∀p∈g.primeFactors,257<p→ p^2∣2^(p-1)-1→ p=1093∨p=3511)∨257≤B∧(∀p∈g.primeFactors,p∣2^257-1→ p≤B)∧∃L:List ℕ,(L.map fun j=>2^j).sum*g=a*(2^W-1)∧L.length<257))→0<t→ g*z=a+2^D*t→257*2^D<z→Q z D)→l≤U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro quartet bound E
  obtain ⟨U,f⟩ := bound E
  refine ⟨U,?_⟩
  intro n hn hs _f _e _a ha he hE _P _Z _I _v _b _u cost l pl ld _Q pair old
  refine f n hn hs ha he hE cost l pl ld pair ?_
  intro z hz B g W a t seed hg hw h cop oa ag D test pos eq big
  have mem (p : ℕ) (pp : Nat.Prime p) (pg : p∣g) := Nat.mem_primeFactors.mpr ⟨pp,pg,hg⟩
  rcases test with prior | ⟨b,lg,m⟩ | ⟨bp,test⟩
  · exact old z hz B g W a t seed hg hw h cop oa ag (.inl prior) pos eq big
  · exact quartet n hn hs z hz g W a t D lg seed hw h cop ag oa m (dvd_mul_right _ _)
      (Nat.mul_le_mul_left W (by omega)) eq big
  · refine old z hz B g W a t seed hg hw h cop oa ag (.inr ⟨bp,?_⟩) pos eq big
    rcases test with ⟨least,lim,sq⟩ | ⟨large,lim,short⟩
    · exact .inl ⟨least,fun p pp pg => lim p (mem p pp pg),fun p pp pg => sq p (mem p pp pg)⟩
    · exact .inr ⟨large,fun p pp pg => lim p (mem p pp pg),short⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
