import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @JinhyeokYun
/-
The dyadic cost d on the eleven side controls the actual exponent b.
For every sufficiently large d the base is 771/500. The second bound
uses any cutoff on the costs of whole subtrees. It gives a subexponential
bound on sequences where the proportion above that cutoff tends to zero
as the cutoff increases. The residue retains the constraints on divisors
and roots, and uses the actual bound in place of the family of cut tests.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
open Finset Relation Erdos1052
open scoped Pointwise Classical

def H1 : Prop :=
∃ (N:ℕ) (C:ℕ→ℕ→ℕ),∀ n:ℕ,IsUnitaryPerfect n→
(∀ p:ℕ,p.Prime∧p≠2∧p^2∣n↔p=11)→
let a:=padicValNat 2 n
let b:=n.factorization 11
∀ F:ℕ→* ℕ,F 2=2→F 11=11→
(∀ p:ℕ,p.Prime∧p≠2∧p≠11→F p=F (p+1))→
let d:=a-(F (2^a+1)).factorization 2
(N≤d→b*500^d≤771^d)∧
∃ Q⊆(n.primeFactors.erase 2).erase 11,Q.card≤d∧
let u:=∑p∈Q,(p+1).factorization 11
(11^b+1)*(∏p∈Q,(p+1))=2^(d+1)*11^u*(∏p∈Q,p)∧u≤b∧
2^d≤11^(b-u)∧11^(b-u)≤2^(d+1)∧
∀ K L:ℕ,let R:=(Q.filter fun p=>K<(F p).factorization 2).card
b≤C K L*(d+1)*(L+3)^(d/(L+1)+R)

def H2 : Prop :=
∀ (N:ℕ) (C:ℕ→ℕ→ℕ),
let P n:=IsUnitaryPerfect n∧(∀ p,p.Prime∧p≠2∧p^2∣n↔p=11)
let V:=padicValNat 2
∃ A,∀ n,P n→
let a:=V n
let b:=n.factorization 11
(∀ m,P m→m.factorization 11=b→V m%4=2→V m∣a→a≤V m)→6≤b→b%4=2→a%4=2→a%20≠10→a%28≠14→7∣n→¬13∣n→
let O (x:ℕ):=x.Prime∧x≠2∧x≠11
(∀ S,let Y:=(2^a+1)*(11^b+1)*∏q∈S,(q+1)
(∀ q∈S,O q∧q∣Y)→Y∣2*n∧Y≤2^(a+1)*11^b*∏q∈S,q)→∀ F:ℕ→* ℕ, F 2=2→F 11=11→(∀ p,O p→F p=F (p+1))→
let i:=(F (2^a+1)).factorization 2
(∀ w:ℕ→ℕ, (∀ h∈(b/2).divisors.erase 1,(∃ p k:ℕ,p.Prime∧p^(k+1)∣h∧3^(w h)+1≤20*p^k)∨w h=1∨∃ q:ℕ,w h=q.log2+1∧((q.Prime∧((∃ i:ℕ,h=q^(i+1)∨∃ p j:ℕ,p.Prime∧p<q∧h=q^(i+1)*p^(j+1))∨(∃ e:ℕ,1<e∧h=e*q∧2*e∣q-1)∨(∀ p:ℕ,p.Prime→p∣h→q≤p)))∨∃ p e k:ℕ,p.Prime∧¬p∣e∧h=e*p^(k+1)∧q=p/e.totient))→i+6 +
∑h∈(b/2).divisors.erase 1,w h≤a)→(let m:=b/2
let T:=a-i-6
let Q:=m.divisors.card
(∀ X L,0<X→m.primeFactors.card*Q*X^2≤L^2→m^(Q*X)≤2^(4*T*L)))→(let R:=(11^b+1:ℕ).primeFactors.erase 2
let L:=ReflTransGen (fun y z:ℕ=>y.Prime∧y≠2∧y≠11∧z∣y+1∧z<y)
let K (q t:ℕ):=t=0∨∃ x:ℕ,O x∧11^t∣x+1∧L q x
(∀ v:ℕ→ℕ,(∀ q∈R,K q (v q))→
let M:=∑q∈R,v q
let r:=(R.filter fun q=>v q≠0).card
(∑q∈R,v q^2)+2*b*M≤2*b*b∧b≤2*(r+1)*(b-M))∧∀ q∈R,∀ x w,L q x→O x→11^w∣x+1→
let Z:=(F x).factorization 11
11^w*F x<4*11^b∧w+Z≤b∧∀ S,∀ v:ℕ→ℕ,(∀ y∈S,O y∧y∣x+1∧K y (v y))→
let M:=∑y∈S,v y
let r:=(S.filter fun y=>v y≠0).card
let E:=b-(w+M)
0<E∧w+M≤Z∧(S.Nonempty→w+Z<b)∧(∑y∈S,v y^2)+2*w*M≤2*(b-w)*E∧b+(r-1)*w≤2*(r+1)*E)→
(let d:=a-i
(N≤d→b*500^d≤771^d)∧
∃ Q⊆(n.primeFactors.erase 2).erase 11,Q.card≤d∧
let u:=∑p∈Q,(p+1).factorization 11
(11^b+1)*(∏p∈Q,(p+1))=2^(d+1)*11^u*(∏p∈Q,p)∧u≤b∧
2^d≤11^(b-u)∧11^(b-u)≤2^(d+1)∧
∀ K L:ℕ,let R:=(Q.filter fun p=>K<(F p).factorization 2).card
b≤C K L*(d+1)*(L+3)^(d/(L+1)+R))→a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro growth residual _W
  obtain ⟨N,C,g⟩ := growth
  obtain ⟨A,hA⟩ := residual N C
  refine ⟨A,?_⟩
  intro n hn a b hm h6 hb ha ht hs h7 h13 O closure F two eleven step i price divisors roots _
  exact hA n hn hm h6 hb ha ht hs h7 h13 closure F two eleven step price divisors roots
    (g n hn.1 hn.2 F two eleven step)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
