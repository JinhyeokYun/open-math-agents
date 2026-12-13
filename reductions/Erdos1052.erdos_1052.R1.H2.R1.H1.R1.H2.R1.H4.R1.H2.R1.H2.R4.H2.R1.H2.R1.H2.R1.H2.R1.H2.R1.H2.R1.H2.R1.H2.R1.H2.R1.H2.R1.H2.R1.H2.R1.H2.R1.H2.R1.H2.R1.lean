import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
A cut may be chosen at any ordinary vertex in an eleven tree.
Keep the valuation at that vertex and independently select one
descendant in each of any number of its child trees. The child
roots divide a common translated power of eleven. The translation
has a cost, but the product of their terminal weights has a matching
saving. Cancelling the common factor gives a bound independent of
depth and of the size of the cofactor of the original prime root.
This also covers a prime half-exponent and a single large root.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ n:ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime∧p≠2∧p^2∣n↔p=11) →
  let b:=n.factorization 11
  0 < b →
  ∀ F:ℕ→* ℕ, F 2=2 → F 11=11 →
  (∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1)) →
  let R:=(11^b+1:ℕ).primeFactors.erase 2
  let O (x:ℕ):=x.Prime∧x≠2∧x≠11
  let L:=Relation.ReflTransGen (fun y z:ℕ=>y.Prime∧y≠2∧y≠11∧z∣y+1∧z<y)
  let K (q t:ℕ):=t=0∨∃ x:ℕ,O x∧11^t∣x+1∧L q x
  ∀ q∈R,∀ x w:ℕ,L q x→O x→11^w∣x+1→
  ∀ S:Finset ℕ,∀ v:ℕ→ℕ,(∀ y∈S,O y∧y∣x+1∧K y (v y))→
  let M:=∑ y∈S,v y
  w+M<b∧(∑ y∈S,v y^2)+2*b*(w+M)≤2*b*b+M∧b≤(48*S.card+8)*(b-(w+M))

def H2 : Prop :=
∃ A:ℕ, ∀ n:ℕ, Erdos1052.IsUnitaryPerfect n→
 (∀ p, p.Prime∧p≠2∧p^2∣n↔p=11)→
 let a:=padicValNat 2 n
 let b:=n.factorization 11
 6≤b→b%4=2→
 a%4=2→a%20≠10→
 a%28≠14→7∣n→¬ 13∣n→
 ∀ F:ℕ→* ℕ, F 2=2→F 11=11→
 (∀ p:ℕ, p.Prime→p≠2→p≠11→F p=F (p+1))→
 let i:=(F (2^a+1)).factorization 2
 (∀ w:ℕ→ℕ, (∀ h∈(b/2).divisors.erase 1,
  (∃ p k:ℕ, p.Prime∧p^(k+1)∣h∧3^(w h)+1≤20*p^k)∨
   w h=1∨∃ q:ℕ, w h=q.log2+1∧
     ((q.Prime∧
       ((∃ i:ℕ, h=q^(i+1)∨∃ p j:ℕ, p.Prime∧p<q∧h=q^(i+1)*p^(j+1))∨
       (∃ e:ℕ, 1<e∧h=e*q∧2*e∣q-1)∨
       (∀ p:ℕ, p.Prime→p∣h→q≤p)))∨
      ∃ p e k:ℕ, p.Prime∧¬p∣e∧h=e*p^(k+1)∧q=p/e.totient))→
   i+6 +
     ∑ h∈(b/2).divisors.erase 1, w h≤a)→
 (let m:=a/2
  let J (d:ℕ):Prop:=∃ x p q:ℕ,d=x*p*q∧p.Prime∧q.Prime∧p≠q∧p%4=3∧q%4=3∧
    (∀ r:ℕ,r.Prime → r ∣ x → r=p∨r=q)
  let M (s:Bool) (r:ℕ):ℕ:=
    if s then if r=1 then 2 else if r=2 then 5 else if r=3 then 6 else 8
    else if r=1 then 5 else if r=2 then 7 else if r=3 then 4 else 10
  let C (d:ℕ):ℕ:=
    if d.primeFactors.card=1 then
      let p:=d.minFac
      let x:=d/p%4
      M true (d%4*x^3%5)+M (if Squarefree d then false else true) (p*x*(d%4)^3%5)
    else if J d then (if Squarefree d then 18 else 16)
    else if Squarefree d then 7 else 4
  3+∑ d∈m.divisors.erase 1,C d≤ i)→
 (let m:=b/2
  let T:=a-i-6
  let Q:=m.divisors.card
  (∀ X L:ℕ,0<X→m.primeFactors.card*Q*X^2≤L^2→m^(Q*X)≤2^(4*T*L)))→
 (let R:=(11^b+1:ℕ).primeFactors.erase 2
  let O (x:ℕ):=x.Prime∧x≠2∧x≠11
  let L:=Relation.ReflTransGen (fun y z:ℕ=>y.Prime∧y≠2∧y≠11∧z∣y+1∧z<y)
  let K (q t:ℕ):=t=0∨∃ x:ℕ,O x∧11^t∣x+1∧L q x
  (∀ v:ℕ→ℕ,(∀ q∈R,K q (v q))→
  let M:=∑ q∈R,v q
  let r:=(R.filter fun q=>v q≠0).card
  (∑ q∈R,v q^2)+2*b*M≤2*b*b∧b≤2*(r+1)*(b-M))∧
  ∀ q∈R,∀ x w:ℕ,L q x→O x→11^w∣x+1→
  ∀ S:Finset ℕ,∀ v:ℕ→ℕ,(∀ y∈S,O y∧y∣x+1∧K y (v y))→
  let M:=∑ y∈S,v y
  w+M<b∧(∑ y∈S,v y^2)+2*b*(w+M)≤2*b*b+M∧b≤(48*S.card+8)*(b-(w+M)))→
 a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule i prices _sums counts power roots
  refine hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices counts.2 power ?_
  intro R O L K
  refine ⟨?_,estimate n hn hu (by omega) F f2 f11 rule⟩
  intro v hv
  refine roots v ?_
  intro q hq
  rcases hv q hq with z|⟨x,⟨p,n2,n11⟩,dv,route⟩
  · exact Or.inl z
  · exact Or.inr ⟨x,p,n2,n11,dv,route⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
