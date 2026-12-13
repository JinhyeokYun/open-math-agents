import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
An antichain of positive marks in any divisor layer now pays
a loss growing with its size, including when all its vertices
are leaves of dyadic cost one. In the signed expansion a loss
can be delayed only by successive steps x maps to 2*x-1.
After nine such steps from a positive mark the prime would
be divisible by eleven. This caps the delay independently of
the depth of the tree and allows a strict saving per selection.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ n:ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime∧p≠2∧p^2∣n↔p=11) →
  let b:=n.factorization 11
  0 < b →
  ∀ F:ℕ→* ℕ, F 2=2 → F 11=11 →
  (∀ p:ℕ,p.Prime→p≠2→p≠11→F p=F (p+1)) →
  ∀ e:ℕ,0<e→11^e+1∣11^b+1→
  let R:=(11^e+1:ℕ).primeFactors.erase 2
  let O (x:ℕ):=x.Prime∧x≠2∧x≠11
  let W (x:ℕ):=(x+1).factorization 11
  let L:=Relation.ReflTransGen (fun a c:ℕ×ℕ=>
    O a.1∧O c.1∧c.1∣a.1+1∧c.1<a.1∧c.2=a.2-W a.1)
  ∀ S:Finset ℕ,∀ t:ℕ,t≤e→
  (∀ z∈S,O z∧∃ q∈R,∃ k≤W z,L (q,t) (z,k))→
  (∀ x∈S,∀ y∈S,∀ i j:ℕ,L (x,i) (y,j)→x=y)→
  let Z:=∑ z∈S,(F z).factorization 11
  (∀ z∈S,11∣z+1)→
  11^t*512^S.card*(∏z∈S,F z)<2*1023^S.card*11^e∧
  1024^S.card*11^(t+Z)<2*1023^S.card*11^e∧
  t+Z≤e∧∀ k:ℕ,1023*(4*k+1)≤S.card→t+Z+k<e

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
  ∀ e:ℕ,0<e→11^e+1∣11^b+1→
  let R:=(11^e+1:ℕ).primeFactors.erase 2
  let O (x:ℕ):=x.Prime∧x≠2∧x≠11
  let W (x:ℕ):=(x+1).factorization 11
  let L:=Relation.ReflTransGen (fun a c:ℕ×ℕ=>
    O a.1∧O c.1∧c.1∣a.1+1∧c.1<a.1∧c.2=a.2-W a.1)
  ∀ S:Finset ℕ,∀ t:ℕ,t≤e→
  (∀ z∈S,O z∧∃ q∈R,∃ k≤W z,L (q,t) (z,k))→
  (∀ x∈S,∀ y∈S,∀ i j:ℕ,L (x,i) (y,j)→x=y)→
  let Z:=∑ z∈S,(F z).factorization 11
  (e=b→11^t*(∏ z∈S,F z)<2^(S.card+1)*11^b∧
  t+Z≤b∧((∃ z∈S,4∣F z)→t+Z<b))∧
  ((∀ z∈S,11∣z+1)→
  11^t*512^S.card*(∏z∈S,F z)<2*1023^S.card*11^e∧
  1024^S.card*11^(t+Z)<2*1023^S.card*11^e∧
  t+Z≤e∧∀ k:ℕ,1023*(4*k+1)≤S.card→t+Z+k<e))→
 a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule i prices power roots old
  refine hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices power roots ?_
  intro e ep div R O W L S t small sel sep Z
  refine ⟨?_,estimate n hn hu (by omega) F f2 f11 rule e ep div S t small sel sep⟩
  intro eq
  subst e
  exact old S t small sel sep

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
