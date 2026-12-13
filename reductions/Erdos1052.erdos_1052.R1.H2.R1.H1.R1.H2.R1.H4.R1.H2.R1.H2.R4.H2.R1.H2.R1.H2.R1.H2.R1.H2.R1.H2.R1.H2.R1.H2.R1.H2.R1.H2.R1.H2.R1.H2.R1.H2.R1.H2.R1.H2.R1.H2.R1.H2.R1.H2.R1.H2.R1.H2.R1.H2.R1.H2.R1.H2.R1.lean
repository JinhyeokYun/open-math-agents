import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
At the same exponent of 11, a larger multiple of the binary
exponent would have to add a forest on entirely new primes.
The first step derives the shift support and the exact balance.
The second is a dyadic obstruction for such a forest.
The last step needs a bound only on divisibility-minimal exponents.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Relation Erdos1052
open scoped Pointwise Classical

def H1 : Prop :=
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
  (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p)

def H2 : Prop :=
  ∀ a c:ℕ, 10≤a → a%4=2 → a%16≠14 → 3*a≤c →
  ∀ S:Finset ℕ, ¬(S.Nonempty ∧
  (∀ p∈S,p.Prime ∧ 2^a<p ∧ p%3=1 ∧
    (∀ q:ℕ,q.Prime→q≠2→q∣p+1→q∈S) ∧
    ((∀ q∈S,¬q∣p+1)→∃ v:ℕ,v.Prime∧a<v∧p+1=2^v)) ∧
  (∀ q∈S,¬q^2∣∏ p∈S,(p+1)) ∧
  (2^c+1)*2^a*(∏ p∈S,(p+1))=(2^a+1)*2^c*(∏ p∈S,p))

def H3 : Prop :=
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
0<E∧w+M≤Z∧(S.Nonempty→w+Z<b)∧(∑y∈S,v y^2)+2*w*M≤2*(b-w)*E∧b+(r-1)*w≤2*(r+1)*E)→ (∀ e:ℕ,0<e→11^e+1∣11^b+1→
let R:=(11^e+1:ℕ).primeFactors.erase 2
let W (x:ℕ):=(x+1).factorization 11
let L:=ReflTransGen (fun a c:ℕ×ℕ=>
O a.1∧O c.1∧c.1∣a.1+1∧c.1<a.1∧c.2=a.2-W a.1)
∀ S,∀ t,t≤e→∀ f:ℕ→ℕ,(∀ z∈S,f z≤z∧O z∧∃ q∈R,∃ k≤W z,(k=0∨2*f z<z)∧L (q,t) (z,k))→(∀ x∈S,∀ y∈S,∀ i j,L (x,i) (y,j)→x=y)→S.Nonempty→
let Z:=∑z∈S,(F z).factorization 11
(e=b→11^t*(∏z∈S,F z)<2^(S.card+1)*11^b)∧((∀ z∈S,11∣z+1)→11^t*512^S.card*(∏z∈S,F z)<2*1023^S.card*11^e)∧
let u:=(S.filter fun z=>¬11∣z+1).card
1025^S.card*73^u*11^(t+Z)<1024^S.card*40^u*11^e∧(11^t+1)*(∏z∈S,f z)+(if t=0 then 0 else 2)≤11^e+1)→a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro physical obstruction bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13
  refine hA n ⟨hn,hu⟩ ?_ h6 hb ha ht hs h7 h13
  intro m hm eq hd dvd
  by_contra! lt
  obtain ⟨lo,mod3,gap,forest⟩ := physical m n hm.1 hn hm.2 hu eq.symm
    (by rw [eq];exact hb) hd ha dvd lt
  exact obstruction _ _ lo hd mod3 gap _ forest

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
