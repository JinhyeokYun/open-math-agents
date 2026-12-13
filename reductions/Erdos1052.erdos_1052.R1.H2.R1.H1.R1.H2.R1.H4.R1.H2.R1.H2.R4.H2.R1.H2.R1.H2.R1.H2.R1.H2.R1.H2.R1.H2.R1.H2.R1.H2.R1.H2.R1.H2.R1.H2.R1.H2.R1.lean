import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun
/-
Optimize the ordered split for the physical half-exponent m=b/2,
including arbitrary prime multiplicities. Write R for the number of
distinct prime factors of m and Q for its divisor count. The resulting
integer inequality tests every rational L/X at least sqrt(R Q), so
the real upper bound for log base two of m is 4 T sqrt(R/Q). This
bound involves only global invariants of m. No prior choice of a cut
or condition on the distribution of multiplicities is needed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Pointwise Classical

def H1 : Prop :=
  ∀ m T:ℕ, 1 < m →
  (∀ U V:ℕ,m=U*V→(∀ p∈U.primeFactors,∀ q∈V.primeFactors,p<q)→
  let D:=U.divisors.card
  let H:=V.divisors.card
  let K:=∑ p∈V.primeFactors,V.factorization p
  let Q:=m.divisors.card
  let r:=U.primeFactors.card
  U^H≤2^T∧V^(2*D)≤2^(2*T)*U^(K*D)∧m^(2*D*H)≤2^((2*H+D*(2+K))*T)∧
  ((∀ q∈U.primeFactors,∃ p:ℕ,p.Prime∧p^2∣m∧q≤p)→
    U^Q≤3^(6*T*r)∧m^(2*D*Q)≤2^(2*T*Q)*3^(6*T*r*(D*(2+K))))) →
  let Q:=m.divisors.card
  ∀ X L:ℕ,0<X→m.primeFactors.card*Q*X^2≤L^2→m^(Q*X)≤2^(4*T*L)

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
 (let d:=a-i
  let v (p:ℕ):=((p+1)/2).factorization 11
  let P:=n.primeFactors.filter fun p=>p+1=2*121^(v p/2)
  ∀ E⊆P,(2*b)^3≤(d*(∑ p∈E,({0,v p}:Finset ℕ)).card)^3*3^(d+(P\E).card))→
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
  let P:=(4^m+1:ℕ).primeFactors.erase 5
  P.card≤(n.primeFactors.filter fun p=>p≠2∧p≠11∧¬p∣(2^a+1)*(11^b+1)).card∧
  3+∑ d∈m.divisors.erase 1,C d≤ i)→
 (let m:=b/2
  let T:=a-i-6
  let Q:=m.divisors.card
  (∀ X L:ℕ,0<X→m.primeFactors.card*Q*X^2≤L^2→m^(Q*X)≤2^(4*T*L))∧
  (∀ U V:ℕ,m=U*V→(∀ p∈U.primeFactors,∀ q∈V.primeFactors,p<q)→
  let D:=U.divisors.card
  let H:=V.divisors.card
  let K:=∑ p∈V.primeFactors,V.factorization p
  let r:=U.primeFactors.card
  U^H≤2^T∧V^(2*D)≤2^(2*T)*U^(K*D)∧
  ((∀ q∈U.primeFactors,∃ p:ℕ,p.Prime∧p^2∣m∧q≤p)→
    U^Q≤3^(6*T*r))))→
 a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro estimate bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,?_⟩
  intro n hn hu a b h6 hb ha ht hs h7 h13 F f2 f11 rule i prices sums counts splits
  refine hA n hn hu h6 hb ha ht hs h7 h13 F f2 f11 rule prices sums counts ?_
  refine ⟨estimate (b/2) (a-i-6) (by omega) splits,?_⟩
  intro U V eq sep
  obtain ⟨lo,hi,_,pow⟩ := splits U V eq sep
  exact ⟨lo,hi,fun cover => (pow cover).1⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
