import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Select any antichain S in the ordinary forest of 11^b+1.
W is the local eleven valuation. Each descent subtracts W from
the remaining threshold t, with saturation at zero. The threshold
can be reached by the whole path, even if no single mark is large.
Replace every selected prime by -1 in the integer expansion.
The replacements preserve the value modulo 11^t. A strict
estimate on the absolute value charges the complete terminal
weights of all selected subtrees at once.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let W (x:ℕ):=(x+1).factorization 11
  let L:=Relation.ReflTransGen (fun a c:ℕ×ℕ=>
    O a.1∧O c.1∧c.1∣a.1+1∧c.1<a.1∧c.2=a.2-W a.1)
  ∀ S:Finset ℕ,∀ t:ℕ,t≤b→
  (∀ z∈S,O z∧∃ q∈R,∃ k≤W z,L (q,t) (z,k))→
  (∀ x∈S,∀ y∈S,∀ i j:ℕ,L (x,i) (y,j)→x=y)→
  let Z:=∑ z∈S,(F z).factorization 11
  11^t*(∏ z∈S,F z)<2^(S.card+1)*11^b∧
  t+Z≤b∧((∃ z∈S,4∣F z)→t+Z<b)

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
let Z:=(F x).factorization 11
11^w*F x<4*11^b∧w+Z≤b∧
∀ S:Finset ℕ,∀ v:ℕ→ℕ,(∀ y∈S,O y∧y∣x+1∧K y (v y))→
let M:=∑ y∈S,v y
let r:=(S.filter fun y=>v y≠0).card
let E:=b-(w+M)
0<E∧w+M≤Z∧(S.Nonempty→w+Z<b)∧
(∑ y∈S,v y^2)+2*w*M≤2*(b-w)*E∧b+(r-1)*w≤2*(r+1)*E)→ (
  let R:=(11^b+1:ℕ).primeFactors.erase 2
  let O (x:ℕ):=x.Prime∧x≠2∧x≠11
  let W (x:ℕ):=(x+1).factorization 11
  let L:=Relation.ReflTransGen (fun a c:ℕ×ℕ=>
    O a.1∧O c.1∧c.1∣a.1+1∧c.1<a.1∧c.2=a.2-W a.1)
  ∀ S:Finset ℕ,∀ t:ℕ,t≤b→
  (∀ z∈S,O z∧∃ q∈R,∃ k≤W z,L (q,t) (z,k))→
  (∀ x∈S,∀ y∈S,∀ i j:ℕ,L (x,i) (y,j)→x=y)→
  let Z:=∑ z∈S,(F z).factorization 11
  11^t*(∏ z∈S,F z)<2^(S.card+1)*11^b∧
  t+Z≤b∧((∃ z∈S,4∣F z)→t+Z<b))→
 a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule i prices _counts power roots
  exact hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices power roots
    (estimate n hn hu (by omega) F f2 f11 rule)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
